import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s34671 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3522881) (lf 548875) (lf 548875)) (node (lf 59926403964941) (lf 13422362648) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871749) (lf 9371846811632964010042) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 127554489745446) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624270987) (lf 3277173) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 6863008537417445982238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 9371954912317672259668) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138960) (lf 8560172060188781084734) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10330573028832560971784) (lf 13087637548) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115691405495) (lf 9371900844932887904296) (lf 106115691405495) (lf 106115691405495)) (node (lf 1827019) (lf 101164197019656) (lf 1827019) (lf 1827019)) (lf 8523833459)) (node (node (lf 125905692565637) (lf 1080971125435793466) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302181895) (lf 138551351017536) (lf 5302181895) (lf 5302181895)) (node (lf 1876069) (lf 10738630676) (lf 1876069) (lf 1876069)) (lf 3260675))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819193999) (lf 927843783054671896) (lf 12819193999) (lf 12819193999)) (node (lf 114912858300559) (lf 8265042170506912530496) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873069) (lf 7674728333653995716650) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113810124955787) (lf 3506559) (lf 113810124955787) (lf 113810124955787)) (node (lf 33539064487979) (lf 8855301933377975222302) (lf 33539064487979) (lf 33539064487979)) (node (lf 680007) (lf 122608164274236) (lf 680007) (lf 680007)) (lf 16846348531)) (node (node (lf 10805797013) (lf 12215148598) (lf 10805797013) (lf 10805797013)) (node (lf 9371810785588751548574) (lf 7600878308063751618604) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8389369933) (lf 8560226073697495678984) (lf 8389369933) (lf 8389369933)) (lf 68727329366077)) (node (node (lf 15503646887) (lf 1080973869248479299) (lf 15503646887) (lf 15503646887)) (node (lf 99135754491495030974873608) (lf 131955220676686) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15906676901) (lf 12349341752) (lf 15906676901) (lf 15906676901)) (lf 3178773))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 133602945163411) (lf 1008919572671741976) (lf 133602945163411) (lf 133602945163411)) (node (lf 62128917192783) (lf 9372026958916594040896) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368015970476) (lf 107764756545596) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1543675923) (lf 139651063988248) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 94569274638376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023647) (lf 14161674320) (lf 2023647) (lf 2023647)) (lf 139104664461525)) (node (node (lf 10551960982613777399822) (lf 15033172003) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1597507) (lf 9298086849239174463532) (lf 1597507) (lf 1597507)) (node (lf 1827023) (lf 846770192460890124) (lf 1827023) (lf 1827023)) (lf 14093884496544902529118)) (node (node (lf 10920940896786378440712) (lf 1135030262339436640) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 119311039013001) (lf 7822257256844736544822) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 882808891795603516) (lf 16577781927) (lf 16577781927)) (lf 3260709))) (node (node (node (lf 40134926082057) (lf 3342697) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015777091763) (lf 7379472335485979164702) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573321) (lf 9371873843126332932172) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114734831) (lf 129756331606096) (lf 17114734831) (lf 17114734831))) (node (node (lf 1677910023) (lf 1008913529518686238) (lf 1677910023) (lf 1677910023)) (node (lf 16980091067) (lf 7600896320263237877800) (lf 16980091067) (lf 16980091067)) (node (lf 1843417) (lf 78074452492296) (lf 1843417) (lf 1843417)) (lf 2023669)) (node (node (lf 123158188531870) (lf 878307492667850806) (lf 123158188531870) (lf 123158188531870)) (node (lf 112713432342661) (lf 139650191573046) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 1062953972912341004) (lf 1892581) (lf 1892581)) (lf 2089201)) (node (node (lf 10994736881380184383522) (lf 11274616856) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15772278987) (lf 8855364996966898057270) (lf 15772278987) (lf 15772278987)) (node (lf 15638241481) (lf 103365099356196) (lf 15638241481) (lf 15638241481)) (lf 3211577)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 59927477723149) (lf 15033171992) (lf 59927477723149) (lf 59927477723149)) (node (lf 8707854109071898132676) (lf 8855364999165921312826) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 101166478721066) (lf 15772246187) (lf 15772246187))) (node (node (lf 3020005387) (lf 3219847) (lf 3020005387) (lf 3020005387)) (node (lf 31339772715033) (lf 9371765731446508404766) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974726248130400632852) (lf 9372081019704308629600) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 8707908152260916215888) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3959676955) (lf 837764092583575587) (lf 3959676955) (lf 3959676955)) (node (lf 106115691372703) (lf 105564659515436) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056403) (lf 114358336749576) (lf 2056403) (lf 2056403)) (lf 8255266875)) (node (node (lf 1026913085091496068) (lf 918841539252813888) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503843527) (lf 123158724870216) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 103364025614356) (lf 7047258149) (lf 7047258149)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3359055) (lf 1409392645) (lf 1409392645)) (node (lf 16040386703) (lf 1144016568389681176) (lf 16040386703) (lf 16040386703)) (node (lf 8191291231262545068174) (lf 8265060184905422045248) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 104465550524466) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892837519) (lf 138551552344099) (lf 13892837519) (lf 13892837519)) (node (lf 94905178124558541550665754) (lf 8855337962174994251806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 581655) (lf 14161313828) (lf 581655) (lf 581655)) (lf 2007157)) (node (node (lf 14832378005) (lf 12483584058) (lf 14832378005) (lf 14832378005)) (node (lf 1441187619047702584) (lf 9371765739143089799212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843421) (lf 846754799297871884) (lf 1843421) (lf 1843421)) (lf 14020088513050138345532)) (node (node (lf 1384489) (lf 927853686511222860) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 131955623329876) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 13959954512) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473689))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 1089971177395601554) (lf 1080987063388209176) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843418185) (lf 8855355999663247949896) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574827) (lf 130854501072956) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013723795) (lf 878296495940796446) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 109962437656616) (lf 1548349) (lf 1548349)) (node (lf 2023575) (lf 15839420524) (lf 2023575) (lf 2023575)) (lf 8523800679)) (node (node (lf 88521357582479) (lf 16107462768) (lf 88521357582479) (lf 88521357582479)) (node (lf 1614019) (lf 9371900847131911159852) (lf 1614019) (lf 1614019)) (node (lf 53332555800657) (lf 12348489740) (lf 53332555800657) (lf 53332555800657)) (lf 115457101795695841518534718)) (node (node (lf 101716168335497) (lf 1144052852273938467) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560226109437932765320) (lf 9371783759039157452854) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129454227529) (lf 1071964474192019524) (lf 62129454227529) (lf 62129454227529)) (lf 3326247))) (node (node (node (lf 109960357789828) (lf 3211631) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015777091751) (lf 9371720695450234617886) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353737) (lf 9298239989218691383372) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 130857453863016) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671546515) (lf 1144021518340046878) (lf 10671546515) (lf 10671546515)) (node (lf 1135012671898730668) (lf 7379562412976084877352) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 761883) (lf 10738532360) (lf 761883) (lf 761883)) (lf 2023609)) (node (node (lf 417827) (lf 1008913531129298998) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 113262180548666) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 846764700405825550) (lf 1876131) (lf 1876131)) (lf 2072817)) (node (node (lf 15772000427) (lf 11543085080) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 9371954895824997842998) (lf 1679437) (lf 1679437)) (node (lf 16175145129) (lf 127554355527716) (lf 16175145129) (lf 16175145129)) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 103365704237220) (lf 837769590141796376) (lf 103365704237220) (lf 103365704237220)) (node (lf 1062970472097464516) (lf 8855392020763685584954) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792478765) (lf 114360618450986) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5167751181) (lf 3473789) (lf 5167751181) (lf 5167751181)) (node (lf 12953526455) (lf 8264979101420431556638) (lf 12953526455) (lf 12953526455)) (node (lf 134704470204565) (lf 1728524) (lf 134704470204565) (lf 134704470204565)) (lf 16175177937)) (node (node (lf 1269907) (lf 918841537910636588) (lf 1269907) (lf 1269907)) (node (lf 140200551866551) (lf 116559775957036) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056347) (lf 8560117987306438590472) (lf 2056347) (lf 2056347)) (lf 16980598971)) (node (node (lf 10847144904496058220550) (lf 1135012670153392192) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 113263388508236) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 8707800032884510294036) (lf 7852564549) (lf 7852564549)) (lf 3293453))) (node (node (node (lf 11074084997) (lf 3539279) (lf 11074084997) (lf 11074084997)) (node (lf 130853293572238) (lf 1135012667535654936) (lf 130853293572238) (lf 130853293572238)) (node (lf 1712209) (lf 7822347334334842257472) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 130853829984306) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5435940873) (lf 107214597963800) (lf 5435940873) (lf 5435940873)) (node (lf 103916399583387) (lf 9298086841542593069086) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827033) (lf 14966669354) (lf 1827033) (lf 1827033)) (lf 1675403390463279188)) (node (node (lf 120957017735316) (lf 12886237248) (lf 120957017735316) (lf 120957017735316)) (node (lf 175926223011896) (lf 8855274919476792344620) (lf 175926223011896) (lf 175926223011896)) (node (lf 16980353229) (lf 1310732) (lf 16980353229) (lf 16980353229)) (lf 16980598973)) (node (node (lf 31338833174537) (lf 1135019269370642508) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 138553498501216) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 16375873652) (lf 7449927751) (lf 7449927751)) (lf 3408159))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34638441930803) (lf 1144052852273938456) (lf 34638441930803) (lf 34638441930803)) (node (lf 7583965261) (lf 8855446071655795523656) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574799) (lf 127556100358206) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46730922074117) (lf 13087522846) (lf 46730922074117) (lf 46730922074117)) (node (lf 68723839311917) (lf 123156577386536) (lf 68723839311917) (lf 68723839311917)) (node (lf 5973385241) (lf 1062965524495695952) (lf 5973385241) (lf 5973385241)) (lf 2089207)) (node (node (lf 8191075032088930599054) (lf 16912449603) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412161093) (lf 105565330604086) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 13959299084) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 17114783983)) (node (node (lf 828755251310133384) (lf 819741997224149016) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1663051) (lf 8265006136212335362102) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 91270471270436) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3244331))) (node (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 135802102669479) (lf 109961766567966) (lf 135802102669479) (lf 135802102669479)) (node (lf 1080987069898670284) (lf 8855392031758801862734) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974385) (lf 7231979464182001549372) (lf 1974385) (lf 1974385))) (node (node (lf 12282159239) (lf 918841537642201128) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956091) (lf 9298023796645367906344) (lf 69823350956091) (lf 69823350956091)) (node (lf 614427) (lf 1062937482117349384) (lf 614427) (lf 614427)) (lf 1908953)) (node (node (lf 1466531) (lf 1144021519950659638) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 138550948364346) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 103363622961166) (lf 1892515) (lf 1892515)) (lf 1974497)) (node (node (lf 15772115115) (lf 927836086473162776) (lf 15772115115) (lf 15772115115)) (node (lf 59928551661581) (lf 7822284280641524072506) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 8560226089090658467876) (lf 7449976939) (lf 7449976939)) (lf 3277117)))) (node (node (node (node (lf 1335435) (lf 3244363) (lf 1335435) (lf 1335435)) (node (lf 129754989961380) (lf 1144014369366392856) (lf 129754989961380) (lf 129754989961380)) (node (lf 100948774286038799349235726) (lf 9298239979323086733370) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 134151828045866) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2080497671) (lf 3383707) (lf 2080497671) (lf 2080497671)) (node (lf 1531963) (lf 7527136360068471586846) (lf 1531963) (lf 1531963)) (node (lf 9003002017000365523092) (lf 1004417075643023374) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 111830139851395719213236274)) (node (node (lf 10671579275) (lf 1144008871808172067) (lf 10671579275) (lf 10671579275)) (node (lf 12819292319) (lf 139649520484396) (lf 12819292319) (lf 12819292319)) (node (lf 6510321741) (lf 7231979435594699227144) (lf 6510321741) (lf 6510321741)) (lf 16846315707)) (node (node (lf 15503532199) (lf 927851487487967304) (lf 15503532199) (lf 15503532199)) (node (lf 57729259970569) (lf 138552156323916) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 801734202898137130) (lf 15638241477) (lf 15638241477)) (lf 3440913))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 1008918473160097816) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 9371873836529263165504) (lf 5436465229) (lf 5436465229)) (node (lf 139104127393965) (lf 114361557975096) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 149538950201356) (lf 112163272884248) (lf 149538950201356) (lf 149538950201356)) (node (lf 102816351084699) (lf 9371954882630858309662) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728711) (lf 12617244732) (lf 1728711) (lf 1728711)) (lf 139104664576213)) (node (node (lf 120958896832660) (lf 13691543628) (lf 120958896832660) (lf 120958896832660)) (node (lf 12953559225) (lf 9371846803936382615596) (lf 12953559225) (lf 12953559225)) (node (lf 778319) (lf 846766893925957644) (lf 778319) (lf 778319)) (lf 139104127525053)) (node (node (lf 57728185999397) (lf 1135023667417153620) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906181) (lf 139654889193596) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 882806692772347960) (lf 15638257863) (lf 15638257863)) (lf 3522847))) (node (node (node (lf 40133852209157) (lf 3309923) (lf 40133852209157) (lf 40133852209157)) (node (lf 93696104730989123407855654) (lf 9371702681051725103134) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7584096337) (lf 9372081006510169096264) (lf 7584096337) (lf 7584096337)) (node (lf 13503584176538450182222) (lf 114362363281476) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14295408773) (lf 878307491057238046) (lf 14295408773) (lf 14295408773)) (node (lf 12953559227) (lf 6863008542915004121128) (lf 12953559227) (lf 12953559227)) (node (lf 15101272277) (lf 846751500762972168) (lf 15101272277) (lf 15101272277)) (lf 16577880247)) (node (node (lf 8191210140077751713934) (lf 17046683715) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 116560447045686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101206689) (lf 16375513100) (lf 15101206689) (lf 15101206689)) (lf 9408965512754617893054)) (node (node (lf 1044936279962468488) (lf 918821190502694936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 99740291179273090748661770) (lf 8265060179407863906358) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257865) (lf 7010528450110397169700) (lf 15638257865) (lf 15638257865)) (lf 3359031))) (node (node (node (lf 2885804043) (lf 3506545) (lf 2885804043) (lf 2885804043)) (node (lf 9076653869361651925158) (lf 123155906297886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745107) (lf 9298239990318203011150) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 8781532987974186729532) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330428896601853558792) (lf 1144021519011135528) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638576148511) (lf 9298077839840896450600) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810643) (lf 6789140484234552836104) (lf 1810643) (lf 1810643)) (lf 2056315)) (node (node (lf 10773348923200854310916) (lf 918841538850160698) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5302198343) (lf 113262583201856) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 7674692289463813898254) (lf 1990851) (lf 1990851)) (lf 3162371)) (node (node (lf 24741897609229) (lf 1135001672419213336) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 9371810782835944980538) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 101166210285606) (lf 16040960235) (lf 16040960235)) (lf 3408193))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 13690830872) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323589) (lf 8855355991966666555450) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 8560226090190170095654) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3252619) (lf 11476885643) (lf 11476885643)) (node (lf 1515577) (lf 7084369466302363254814) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 9372026969911710318676) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792527921232) (lf 8560226103384309628990) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1269787) (lf 819749693805658147) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 9372080988917983051816) (lf 12953575611) (lf 12953575611)) (node (lf 2056415) (lf 103363220307976) (lf 2056415) (lf 2056415)) (lf 8523833451)) (node (node (lf 774711505958748292) (lf 1135014320964337722) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893181639) (lf 139650862661696) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 846764700808478740) (lf 7315726437) (lf 7315726437)) (lf 3285391))) (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 16040583339) (lf 954865381221548056) (lf 16040583339) (lf 16040583339)) (node (lf 114912858267791) (lf 8855337980866691924032) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639757) (lf 8560226092389193351210) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13892706443) (lf 3539327) (lf 13892706443) (lf 13892706443)) (node (lf 67624059232307) (lf 9298023791147809767454) (lf 67624059232307) (lf 67624059232307)) (node (lf 974931) (lf 116012436684880) (lf 974931) (lf 974931)) (lf 16577880243)) (node (node (lf 12684894363) (lf 12214362166) (lf 12684894363) (lf 12684894363)) (node (lf 1581121) (lf 7822239236948668891180) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 8707800026287440527368) (lf 15101305045) (lf 15101305045)) (lf 14020088513050675347548)) (node (node (lf 15503515783) (lf 1080973874818842696) (lf 15503515783) (lf 15503515783)) (node (lf 99135754527527676485877768) (lf 138552290541646) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 12617777212) (lf 16443547845) (lf 16443547845)) (lf 3375385))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 133603213598867) (lf 1080977167783411736) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510223439) (lf 9372081002112122585152) (lf 6510223439) (lf 6510223439)) (node (lf 9298226494919463764140) (lf 114361826410556) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 878294296917508126) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 100066832859176) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826967) (lf 14966980688) (lf 1826967) (lf 1826967)) (lf 1135041812513980628)) (node (node (lf 10551960982613777367054) (lf 15033720928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 9371873825534146887724) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 855777391849848844) (lf 2089183) (lf 2089183)) (lf 14093884496544902398014)) (node (node (lf 10920940896786378424328) (lf 1135030264486920288) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128107132035209) (lf 8264979114614571089974) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 936852087324147772) (lf 15503777959) (lf 15503777959)) (lf 3326245))) (node (node (node (lf 110512261111943) (lf 3178861) (lf 110512261111943) (lf 110512261111943)) (node (lf 101717107957927) (lf 7822194193255813709854) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178595529) (lf 8855446073854818779212) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194319) (lf 130855843250256) (lf 16175194319) (lf 16175194319))) (node (node (lf 3691192343) (lf 1080971123556745246) (lf 3691192343) (lf 3691192343)) (node (lf 12953559213) (lf 7822257249148155150376) (lf 12953559213) (lf 12953559213)) (node (lf 1777865) (lf 6936615357632695353352) (lf 1777865) (lf 1777865)) (lf 16577896681)) (node (node (lf 303139) (lf 900827140072210486) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 105565599039546) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 1062963868517138444) (lf 1925349) (lf 1925349)) (lf 2089185)) (node (node (lf 10994736873683535806474) (lf 837761893560287256) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893197963) (lf 9298086854736732602422) (lf 13893197963) (lf 13893197963)) (node (lf 15638241449) (lf 104464611000356) (lf 15638241449) (lf 15638241449)) (lf 3227961)))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856010252) (lf 16107044888) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 990906280989769924) (lf 9298086856935755857978) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1941613) (lf 103365502009386) (lf 1941613) (lf 1941613))) (node (node (lf 5167489035) (lf 3375485) (lf 5167489035) (lf 5167489035)) (node (lf 35737953443865) (lf 7084387480700872769566) (lf 35737953443865) (lf 35737953443865)) (node (lf 134704738771141) (lf 9372081028500401651824) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194321) (lf 8781713142954398154832) (lf 16175194321) (lf 16175194321))) (node (node (lf 3959644179) (lf 837764099630121004) (lf 3959644179) (lf 3959644179)) (node (lf 12953575583) (lf 109962706092076) (lf 12953575583) (lf 12953575583)) (node (lf 1728667) (lf 127552476479496) (lf 1728667) (lf 1728667)) (lf 17114833147)) (node (node (lf 1026915284114751620) (lf 954870336271843392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893165191) (lf 131954818023496) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 104463537258516) (lf 7852630117) (lf 7852630117)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3408207) (lf 4630683653) (lf 4630683653)) (node (lf 16040583311) (lf 900825483422728216) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125297806) (lf 8855355995265201438784) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823917) (lf 114361155321906) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927828394254614662) (lf 107212987154456) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 94905178124558541550600218) (lf 8855355976573503766558) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 974871) (lf 14966620196) (lf 974871) (lf 974871)) (lf 68727329415253)) (node (node (lf 14832607393) (lf 12482797626) (lf 14832607393) (lf 14832607393)) (node (lf 1441187619047702584) (lf 7379535393577343860780) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832804045) (lf 855761998686830604) (lf 14832804045) (lf 14832804045)) (lf 14020088509751603462204)) (node (node (lf 31338833174565) (lf 954875284275494988) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 138552693194836) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 15570567272) (lf 1892455) (lf 1892455)) (lf 3490073))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376418857106) (lf 1135030259721961496) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5436448841) (lf 8855365006862502707272) (lf 5436448841) (lf 5436448841)) (node (lf 62129856929871) (lf 134153036005436) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7748434236364146507923) (lf 10603487262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026797) (lf 112161460944936) (lf 35738222026797) (lf 35738222026797)) (node (lf 9076798002143725928598) (lf 15973736558) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523800631)) (node (node (lf 105014166282391) (lf 16107724912) (lf 105014166282391) (lf 105014166282391)) (node (lf 1630403) (lf 9298167914032467279916) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 12616957964) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114816759)) (node (node (lf 101716168319113) (lf 1144052852273938499) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262138234951729288) (lf 7527136373262611120182) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 1062963872007028816) (lf 62129453998121) (lf 62129453998121)) (lf 3424553))) (node (node (node (lf 900812293645844612) (lf 3244399) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105015777091735) (lf 100066161770526) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855446076609906966728) (lf 9372026965513663807564) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040911055) (lf 130857722298476) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159251) (lf 13087604776) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 7527136365566029725736) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 855771899257929736) (lf 680011) (lf 680011)) (lf 2007273)) (node (node (lf 1351843) (lf 1080963977066709046) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 116560715481146) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 936836692953399310) (lf 1925351) (lf 1925351)) (lf 2072801)) (node (node (lf 102815948431499) (lf 819749693805658136) (lf 102815948431499) (lf 102815948431499)) (node (lf 42336231399437) (lf 9372080996614564446262) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789159081) (lf 129753378816036) (lf 132506789159081) (lf 132506789159081)) (lf 3506491)))) (node (node (node (node (lf 1335431) (lf 3424585) (lf 1335431) (lf 1335431)) (node (lf 129753983303844) (lf 918834384642424856) (lf 129753983303844) (lf 129753983303844)) (node (lf 1062970472298815684) (lf 9371900854828492554298) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68727060930661) (lf 127554758180906) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887797121270128132100) (lf 3506557) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12416639145) (lf 8855274911780210950174) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834406084) (lf 1826828) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16175145169)) (node (node (lf 1269899) (lf 927848737165393964) (lf 1269899) (lf 1269899)) (node (lf 12819325087) (lf 123156845821996) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956932425629850) (lf 7231970428395444469768) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114816755)) (node (node (lf 10847144912192639614982) (lf 1135014321366990912) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 116561923440716) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 11007164452) (lf 7852564517) (lf 7852564517)) (lf 3162383))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 130854635782286) (lf 1144019866924613656) (lf 130854635782286) (lf 130854635782286)) (node (lf 44535523156041) (lf 8265069192104676802624) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127590605) (lf 103366441533496) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5435924489) (lf 107214866432024) (lf 5435924489) (lf 5435924489)) (node (lf 138001394393259) (lf 8265096195010743402526) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777863) (lf 14966784056) (lf 1777863) (lf 1777863)) (lf 1675407238955302996)) (node (node (lf 990895282853200020) (lf 12885450816) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12953575613) (lf 9297996777246626889772) (lf 12953575613) (lf 12953575613)) (node (lf 1810637) (lf 129753110380556) (lf 1810637) (lf 1810637)) (lf 16980549869)) (node (node (lf 57728185999399) (lf 1144026468625399884) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311039013061) (lf 139653010145376) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927719) (lf 846774597218435122) (lf 7449927719) (lf 7449927719)) (lf 3440927))) (node (node (node (lf 1122313) (lf 3195235) (lf 1122313) (lf 1122313)) (node (lf 31339772796967) (lf 92369580261406) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192777) (lf 9298167929425630068808) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324303) (lf 129755123646526) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1243006692703223812) (lf 819744752982736926) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1423172670715281452) (lf 131952670539816) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6510288969) (lf 1098994321514725456) (lf 6510288969) (lf 6510288969)) (lf 2023655)) (node (node (lf 8191210140627843104918) (lf 16913031292) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 109963377180726) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315920) (lf 15570108428) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 17114718399)) (node (node (lf 1044936279962468516) (lf 837756396002066456) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5302231115) (lf 9298023804341949300790) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960348811304) (lf 7674593222366639472676) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3326251))) (node (node (node (lf 1006739467) (lf 3441009) (lf 1006739467) (lf 1006739467)) (node (lf 135802505322675) (lf 112160789856286) (lf 135802505322675) (lf 135802505322675)) (node (lf 1080987069898670280) (lf 9298113889528636407886) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 7674701321951836094524) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 819742003734659206) (lf 954870334661230632) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356211743) (lf 9371810772940340330536) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007643) (lf 1071944681372106760) (lf 1007643) (lf 1007643)) (lf 1908921)) (node (node (lf 1351717) (lf 864793393975787578) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 139650460008506) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 104463134605326) (lf 1990891) (lf 1990891)) (lf 1974465)) (node (node (lf 8633913990596238000266) (lf 954857684640038936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114947140) (lf 8265006138411358617658) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8255299691) (lf 8707800041680603316260) (lf 8255299691) (lf 8255299691)) (lf 3309885)))) (node (node (node (node (lf 1597579) (lf 3342667) (lf 1597579) (lf 1597579)) (node (lf 12819194023) (lf 864793387331960856) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929465358) (lf 9372026955618059157562) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792429645) (lf 7674692304856976687146) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5301854223) (lf 3408255) (lf 5301854223) (lf 5301854223)) (node (lf 34638710399027) (lf 7600923336363444011038) (lf 34638710399027) (lf 34638710399027)) (node (lf 729159) (lf 122606956314666) (lf 729159) (lf 729159)) (lf 16577896691)) (node (node (lf 12550660251) (lf 1144008871808360492) (lf 12550660251) (lf 12550660251)) (node (lf 17114325175) (lf 6863008545114027376684) (lf 17114325175) (lf 17114325175)) (node (lf 8389402717) (lf 7674701293364533772296) (lf 8389402717) (lf 8389402717)) (lf 16846250171)) (node (node (lf 100616656707719) (lf 954873085252239432) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874249) (lf 139651667968076) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 846770199171924010) (lf 15638241445) (lf 15638241445)) (lf 3457297))) (node (node (node (lf 882795696851320965) (lf 3490135) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 11289920815357025861650) (lf 1080976068271767576) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53331750412361) (lf 9298113881832055013440) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167116) (lf 127555697705016) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 149538950201352) (lf 116561319460888) (lf 149538950201352) (lf 149538950201352)) (node (lf 138001260109995) (lf 9298239963929923944478) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023635) (lf 14966816828) (lf 2023635) (lf 2023635)) (lf 16980549861)) (node (node (lf 1302559) (lf 13691805772) (lf 1302559) (lf 1302559)) (node (lf 12953559201) (lf 8855355984270085161004) (lf 12953559201) (lf 12953559201)) (node (lf 1040479) (lf 855774093314916364) (lf 1040479) (lf 1040479)) (lf 9335178535360133824700)) (node (node (lf 57727112224777) (lf 1144030864524427348) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502109321) (lf 7084387493895012302902) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 1062950677867495480) (lf 15638257831) (lf 15638257831)) (lf 3178789))) (node (node (node (lf 2751668233) (lf 3342691) (lf 2751668233) (lf 2751668233)) (node (lf 93696104730989123407855638) (lf 94568603549726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858317001) (lf 8265069198701746569292) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194347) (lf 127556503011396) (lf 16175194347) (lf 16175194347))) (node (node (lf 116558232961156) (lf 900827138461597726) (lf 116558232961156) (lf 116558232961156)) (node (lf 139101174472891) (lf 7084369471799921393704) (lf 139101174472891) (lf 139101174472891)) (node (lf 14564368585) (lf 855758700151930888) (lf 14564368585) (lf 14564368585)) (lf 17114783975)) (node (node (lf 12953329823) (lf 17047249022) (lf 12953329823) (lf 12953329823)) (node (lf 97926681115943859833552900) (lf 123157516910646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8302034753247350751392) (lf 936852081955274764) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 2089213)) (node (node (lf 1044936279962452104) (lf 927828389891653656) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13893214411) (lf 9298077847537477845046) (lf 13893214411) (lf 13893214411)) (node (lf 15638257833) (lf 8707628904894762926116) (lf 15638257833) (lf 15638257833)) (lf 3424567))) (node (node (node (lf 5033287691) (lf 3391859) (lf 5033287691) (lf 5033287691)) (node (lf 9076653869361651925142) (lf 131951999451166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728707) (lf 9372026966613175435342) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992464) (lf 8560226102284798001212) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10330573011789929414664) (lf 11543085091) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705591) (lf 9371864816135868874792) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810635) (lf 91268592222216) (lf 1810635) (lf 1810635)) (lf 8523849851)) (node (node (lf 95119098552453) (lf 954870335869190202) (lf 95119098552453) (lf 95119098552453)) (node (lf 6912811079) (lf 116561118134336) (lf 6912811079) (lf 6912811079)) (node (lf 1990819) (lf 7674701296663068655630) (lf 1990819) (lf 1990819)) (lf 3195139)) (node (node (lf 59926403964965) (lf 12214255640) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114897932) (lf 7600959380553625829434) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 103365233573926) (lf 16846266603) (lf 16846266603)) (lf 3440961))))) (node (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 59927477723173) (lf 13825064984) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960662733) (lf 9298077849736501100602) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943787) (lf 8707800042780114944038) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3449251) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558569) (lf 8264961087021922041886) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632900) (lf 9372081013107238862932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 8707800055974254477374) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080595987) (lf 819749694678155308) (lf 2080595987) (lf 2080595987)) (node (lf 106115691405471) (lf 100067101294636) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826971) (lf 104462731952136) (lf 1826971) (lf 1826971)) (lf 8523833403)) (node (node (lf 1026915284316102818) (lf 1144021520219095098) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15503794375) (lf 112163608428616) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 1062937482922655764) (lf 7852597349) (lf 7852597349)) (lf 3293443))) (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (node (lf 16040419471) (lf 1080966172666970136) (lf 16040419471) (lf 16040419471)) (node (lf 131405666967695) (lf 9298059838636526469184) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639725) (lf 8707800044979138199594) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671480967) (lf 107212987195422) (lf 10671480967) (lf 10671480967)) (node (lf 67624059232299) (lf 9371810767442782191646) (lf 67624059232299) (lf 67624059232299)) (node (lf 778263) (lf 122609506451536) (lf 778263) (lf 778263)) (lf 16846315699)) (node (node (lf 12684845205) (lf 13087719478) (lf 12684845205) (lf 12684845205)) (node (lf 35738356260921) (lf 8264961094718503436332) (lf 35738356260921) (lf 35738356260921)) (node (lf 15101305037) (lf 765690004797243404) (lf 15101305037) (lf 15101305037)) (lf 14020088513050675347516)) (node (node (lf 127005875298439) (lf 1135017070347386952) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485861384) (lf 139651802185806) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 12751994942) (lf 16443547813) (lf 16443547813)) (lf 3408153))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (node (lf 837769598262853778) (lf 1135020364117164056) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7583965263) (lf 7600977402648716738632) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007367613317292) (lf 127555966140476) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10403094675) (lf 774706000279396382) (lf 10403094675) (lf 10403094675)) (node (lf 9224218816401005428890) (lf 102265856147496) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2023623) (lf 15570985064) (lf 2023623) (lf 2023623)) (lf 2023543)) (node (node (lf 86441664369572064459407374) (lf 15033172035) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 8265096202707324796972) (lf 581699) (lf 581699)) (node (lf 1826975) (lf 936842186350477324) (lf 1826975) (lf 1826975)) (lf 14093884496544365527102)) (node (node (lf 92919941079177) (lf 1144037463741677664) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 8855274924974350483510) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 1062952876890751036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162407))) (node (node (node (lf 110512261111941) (lf 3195245) (lf 110512261111941) (lf 110512261111941)) (node (lf 101717107957911) (lf 8855211861385427648542) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 9298167931624653324364) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718443) (lf 134154378182736) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080563219) (lf 1134996726899245086) (lf 2080563219) (lf 2080563219)) (node (lf 16980123837) (lf 8855274917277769089064) (lf 16980123837) (lf 16980123837)) (node (lf 761931) (lf 7010402333927667777544) (lf 761931) (lf 761931)) (lf 16577896633)) (node (node (lf 319523) (lf 918841538581725238) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 109963645616186) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 738678309348737038) (lf 1990885) (lf 1990885)) (lf 2089153)) (node (node (lf 12550774955) (lf 864783491727163416) (lf 12550774955) (lf 12550774955)) (node (lf 15772246155) (lf 9298113876334496874550) (lf 15772246155) (lf 15772246155)) (node (lf 128108474212521) (lf 107763145932836) (lf 128108474212521) (lf 128108474212521)) (lf 3277113)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 16912449560) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027697860) (lf 9371873833230728282170) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727060930667) (lf 104465013653546) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42334217674763) (lf 3391869) (lf 42334217674763) (lf 42334217674763)) (node (lf 1405158271937331240) (lf 7379535385880762466334) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 119311307415701) (lf 14161084424) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175177961) (lf 9003074071839315427408) (lf 16175177961) (lf 16175177961))) (node (node (lf 3959644171) (lf 837764093187670060) (lf 3959644171) (lf 3959644171)) (node (lf 12819325111) (lf 112161729380396) (lf 12819325111) (lf 12819325111)) (node (lf 2056395) (lf 129751499767816) (lf 2056395) (lf 2056395)) (lf 16980599027)) (node (node (lf 1368103) (lf 1008913531800387648) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 138551887888456) (lf 15503777927) (lf 15503777927)) (node (lf 7315693637) (lf 114359142055956) (lf 7315693637) (lf 7315693637)) (lf 3178765))) (node (node (node (lf 4630814725) (lf 3440975) (lf 4630814725) (lf 4630814725)) (node (lf 104465014505614) (lf 918839882200645656) (lf 104465014505614) (lf 104465014505614)) (node (lf 8781650092566125265038) (lf 9298077853035035983936) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091597) (lf 127555295051826) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1006739465) (lf 1335320) (lf 1006739465) (lf 1006739465)) (node (lf 103916399648939) (lf 9298077834343338311710) (lf 103916399648939) (lf 103916399648939)) (node (lf 103367511432038938879508502) (lf 14966636582) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 68727329300565)) (node (node (lf 14832607381) (lf 13087752250) (lf 14832607381) (lf 14832607381)) (node (lf 175926223028284) (lf 7527109346167288709164) (lf 175926223028284) (lf 175926223028284)) (node (lf 16980353237) (lf 1062927584632881164) (lf 16980353237) (lf 16980353237)) (lf 16980599029)) (node (node (lf 22542605918217) (lf 1008918479804039244) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 139652204838996) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 15839002732) (lf 7449944167) (lf 7449944167)) (lf 3522841))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 8929061901273685835922) (lf 1144037459110920216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192781) (lf 9298086864632337252424) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574823) (lf 107764890763326) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220629) (lf 10940039198) (lf 1220629) (lf 1220629)) (node (lf 68723839311931) (lf 113260972589096) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510288981) (lf 950373883201585212) (lf 6510288981) (lf 6510288981)) (lf 7986798647)) (node (node (lf 105014166282383) (lf 16912449571) (lf 105014166282383) (lf 105014166282383)) (node (lf 1663171) (lf 9372080991117006307372) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 12751192076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114816751)) (node (node (lf 128105521160357) (lf 1144052856904466556) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769480) (lf 7600923349557583544374) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960349040680) (lf 1098992669026058320) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162411))) (node (node (node (lf 109962438189190) (lf 3285391) (lf 109962438189190) (lf 109962438189190)) (node (lf 135802505339063) (lf 102265185058846) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008921229322191048) (lf 9372081008709192351820) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114718415) (lf 134156257230956) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671546503) (lf 837761900606865448) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244535) (lf 7600923341861002149928) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007699) (lf 882793497022201864) (lf 1007699) (lf 1007699)) (lf 2007257)) (node (node (lf 1368227) (lf 1080971125167358006) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 123157785346106) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1062937482520002574) (lf 1990887) (lf 1990887)) (lf 2072769)) (node (node (lf 129205167038635) (lf 837764092583575576) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 7527136375461634375738) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638012073) (lf 8707709969688055742500) (lf 15638012073) (lf 15638012073)) (lf 3178813)))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 1597575) (lf 1597575)) (node (lf 129754989961386) (lf 927841584031383576) (lf 129754989961386) (lf 129754989961386)) (node (lf 1695823) (lf 9298167921729048674362) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 129753781469226) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 12953526441) (lf 9297996769550045495326) (lf 12953526441) (lf 12953526441)) (node (lf 8117540287063797563540) (lf 127557509644300) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1085498367919587536)) (node (node (lf 1532059) (lf 1008913530458210348) (lf 1532059) (lf 1532059)) (node (lf 17114325179) (lf 131952938975276) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 7674692286165279014920) (lf 1810525) (lf 1810525)) (lf 17114816747)) (node (node (lf 12282306727) (lf 1144021520621748288) (lf 12282306727) (lf 12282306727)) (node (lf 44535120437257) (lf 123158993305676) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 11141382182) (lf 6778560549) (lf 6778560549)) (lf 3375377))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 130854635749518) (lf 1135017065582231576) (lf 130854635749518) (lf 130854635749518)) (node (lf 53331750412365) (lf 8855365002464456196160) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590573) (lf 104465953177656) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 149534520999944) (lf 107215269134360) (lf 149534520999944) (lf 149534520999944)) (node (lf 105015911211163) (lf 9298113863140357341214) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023641) (lf 12617146428) (lf 2023641) (lf 2023641)) (lf 16980549875)) (node (node (lf 120958896832666) (lf 13087801408) (lf 120958896832666) (lf 120958896832666)) (node (lf 12953575609) (lf 9371783753541599313964) (lf 12953575609) (lf 12953575609)) (node (lf 2072797) (lf 765702099425329164) (lf 2072797) (lf 2072797)) (lf 16980484317)) (node (node (lf 57727112241161) (lf 1008922877850550356) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 138554572243056) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 855781796473192498) (lf 16040927463) (lf 16040927463)) (lf 3473695))) (node (node (node (lf 1677795335) (lf 3228003) (lf 1677795335) (lf 1677795335)) (node (lf 34638441930791) (lf 7084306415907579953182) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510223433) (lf 9298239987019668127816) (lf 6510223433) (lf 6510223433)) (node (lf 69826438291535) (lf 130854635290686) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182981044251920580612) (lf 878301993499017246) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1423205656064114732) (lf 138549740404776) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 6510288921) (lf 765686706262343688) (lf 6510288921) (lf 6510288921)) (lf 2023607)) (node (node (lf 8191210140627843104910) (lf 17046683683) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734412128261) (lf 112162400469046) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101272273) (lf 15838576652) (lf 15101272273) (lf 15101272273)) (lf 140204578889919)) (node (node (lf 1044928033423917192) (lf 864777994168942616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7181295691) (lf 9371810780636921724982) (lf 7181295691) (lf 7181295691)) (node (lf 13282160193960214593576) (lf 93469494558756) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3391789))) (node (node (node (lf 2885787659) (lf 3457393) (lf 2885787659) (lf 2885787659)) (node (lf 100617327796375) (lf 113260301500446) (lf 100617327796375) (lf 100617327796375)) (node (lf 1080987069898653896) (lf 8855446074954330406990) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946257) (lf 7674728343549600366652) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759301641) (lf 1008913530189774888) (lf 31337759301641) (lf 31337759301641)) (node (lf 69823350956087) (lf 9298059825442386935848) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608356753915930) (lf 1098966279136378888) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1777849)) (node (node (lf 10773096719422698307588) (lf 878307492936286266) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8412670172895966150788) (lf 109964048269376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 114358739402766) (lf 1925315) (lf 1925315)) (lf 1843393)) (node (node (lf 1417261) (lf 1008900880973791256) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 8855301948771138011194) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960523) (lf 93469628776486) (lf 7449960523) (lf 7449960523)) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3375437) (lf 1335443) (lf 1335443)) (node (lf 11476983951) (lf 900822184887795736) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929432590) (lf 9372080998813587701818) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 8707709972986590625834) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593097067773902854) (lf 3441023) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 34638710399019) (lf 7822284265248361283614) (lf 34638710399019) (lf 34638710399019)) (node (lf 974937) (lf 1728672) (lf 974937) (lf 974937)) (lf 16846332147)) (node (node (lf 12550627475) (lf 1144021519279570988) (lf 12550627475) (lf 12550627475)) (node (lf 140200551833759) (lf 7379517379178834346028) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241820749) (lf 8560145008904202862600) (lf 6241820749) (lf 6241820749)) (lf 9372081034555501134010)) (node (node (lf 127005875314855) (lf 1008916280780783688) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877828) (lf 116562057658446) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 855777398426681386) (lf 16443613413) (lf 16443613413)) (lf 3490065))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 102816619585683) (lf 1135019264605519896) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434569) (lf 8855446067257749012544) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368016167084) (lf 129754720993336) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 149538950184968) (lf 131954482479128) (lf 149538950184968) (lf 149538950184968)) (node (lf 7010609527555859234970) (lf 9372026940224896368670) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728663) (lf 14161526846) (lf 1728663) (lf 1728663)) (lf 16980549845)) (node (node (lf 10551960965571011592206) (lf 13826023502) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953526433) (lf 9371864818334892130348) (lf 12953526433) (lf 12953526433)) (node (lf 778271) (lf 1062939679260966924) (lf 778271) (lf 778271)) (lf 2089087)) (node (node (lf 57728185999369) (lf 1144030866671910996) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 7379535399074901999670) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 1098979474886524984) (lf 16577847527) (lf 16577847527)) (lf 3195173))) (node (node (node (lf 4899151881) (lf 3178857) (lf 4899151881) (lf 4899151881)) (node (lf 93696104730989123407757334) (lf 6715389548831227346974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085573325) (lf 8855365009061525962828) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 129755526299716) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 918841536971112478) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 7084387486198430908456) (lf 12685107373) (lf 12685107373)) (node (lf 1777877) (lf 720654014831771656) (lf 1777877) (lf 1777877)) (lf 17114783927)) (node (node (lf 15100813471) (lf 878304194132918326) (lf 15100813471) (lf 15100813471)) (node (lf 117111747322053) (lf 131953610063926) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 1062952873400696844) (lf 843877) (lf 843877)) (lf 17114833137)) (node (node (lf 1400875) (lf 1134993975837704216) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 9371864823832450269238) (lf 15772262603) (lf 15772262603)) (node (lf 128108608430249) (lf 97867541135396) (lf 128108608430249) (lf 128108608430249)) (lf 3506487))) (node (node (node (lf 10403045515) (lf 3178869) (lf 10403045515) (lf 10403045515)) (node (lf 9076626847213796245654) (lf 138549069316126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990867) (lf 9372081009808703979598) (lf 1990867) (lf 1990867)) (node (lf 1657386792662171752) (lf 8707800054874742849596) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10330573028832560988180) (lf 11544059948) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823216705567) (lf 8265069178910537269288) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056413) (lf 93467615510536) (lf 2056413) (lf 2056413)) (lf 8389615731)) (node (node (lf 125905692598437) (lf 1008913531397734458) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528711) (lf 123158187999296) (lf 4899528711) (lf 4899528711)) (node (lf 1597603) (lf 8707800029585975410702) (lf 1597603) (lf 1597603)) (lf 3227907)) (node (node (lf 33538124898317) (lf 12482723864) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724082885) (lf 8855337977568157040698) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 104464745218086) (lf 15906726091) (lf 15906726091)) (lf 3473729))))) (node (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 14227767320) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 9371864826031473524794) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250155) (lf 97867943788586) (lf 16846250155) (lf 16846250155))) (node (node (lf 909820593553129611) (lf 3187075) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 35737953558553) (lf 9297978755151535980574) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762089264516544363790356) (lf 9298240000213807661152) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194349) (lf 8707800059272789360708) (lf 16175194349) (lf 16175194349))) (node (node (lf 2080595979) (lf 878301994438541356) (lf 2080595979) (lf 2080595979)) (node (lf 12953575607) (lf 102266124582956) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 107761266884616) (lf 1728715) (lf 1728715)) (lf 8255332411)) (node (node (lf 8412490009117514285188) (lf 900827140743299136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 113263120072776) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 93468420816916) (lf 7047258181) (lf 7047258181)) (lf 3326211))) (node (node (node (lf 4630585349) (lf 3539277) (lf 4630585349) (lf 4630585349)) (node (lf 12819161231) (lf 1135009369000722456) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125297862) (lf 7600977398250670227520) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307900154029) (lf 101167015591986) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13892706439) (lf 107214597963811) (lf 13892706439) (lf 13892706439)) (node (lf 34638576115755) (lf 7527172388865490616350) (lf 34638576115755) (lf 34638576115755)) (node (lf 974919) (lf 130856850292846) (lf 974919) (lf 974919)) (lf 9224480056519836713138)) (node (node (lf 12684894357) (lf 12482723875) (lf 12684894357) (lf 12684894357)) (node (lf 1441187619047702584) (lf 9297978762848117375020) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980386013) (lf 9529573388) (lf 16980386013) (lf 16980386013)) (lf 14020088513050675216444)) (node (node (lf 8486322021408760414342) (lf 1144024269602144328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614661) (lf 123159530176596) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 13154648132) (lf 15369543845) (lf 15369543845)) (lf 3424537))) (node (node (node (lf 10134610055) (lf 3440993) (lf 10134610055) (lf 10134610055)) (node (lf 1089973376620322978) (lf 1135023662652096536) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53331750395977) (lf 8265060189303468556360) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 129754989428796) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 774706001822973982) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 105564391079976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1630359) (lf 15571083368) (lf 1630359) (lf 1630359)) (lf 8523800691)) (node (node (lf 88521357615247) (lf 15033983072) (lf 88521357615247) (lf 88521357615247)) (node (lf 614467) (lf 9298113870836938735660) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 1062942977795899404) (lf 1843297) (lf 1843297)) (lf 14093884494345342271550)) (node (node (lf 128104447402149) (lf 1135039060579942512) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 9297996782744185028662) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 1098981673909780540) (lf 1908841) (lf 1908841)) (lf 3211559))) (node (node (node (lf 92368171745412) (lf 3162479) (lf 92368171745412) (lf 92368171745412)) (node (lf 135802102669491) (lf 9297933719155262193694) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178579145) (lf 9371954907919625748556) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040943823) (lf 129757942218856) (lf 16040943823) (lf 16040943823))) (node (node (lf 3691241495) (lf 1135014319085289502) (lf 3691241495) (lf 3691241495)) (node (lf 16980091053) (lf 9371783751342576058408) (lf 16980091053) (lf 16980091053)) (node (lf 1007709) (lf 720657313366704136) (lf 1007709) (lf 1007709)) (lf 2023657)) (node (node (lf 352291) (lf 954870335600754742) (lf 352291) (lf 352291)) (node (lf 125907571875973) (lf 112162668904506) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876163) (lf 10738581518) (lf 1876163) (lf 1876163)) (lf 17114734785)) (node (node (lf 11611234443) (lf 1134999473395925016) (lf 11611234443) (lf 11611234443)) (node (lf 8634004080183119200394) (lf 9298167919530025418806) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145161) (lf 114360215797796) (lf 16175145161) (lf 16175145161)) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 130304812884133) (lf 17046683672) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472298815690) (lf 8265096210403906191418) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129722712109) (lf 107763548586026) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5167489029) (lf 3416479) (lf 5167489029) (lf 5167489029)) (node (lf 106115288719529) (lf 7822257243650597011486) (lf 106115288719529) (lf 106115288719529)) (node (lf 134704738771093) (lf 14966390792) (lf 134704738771093) (lf 134704738771093)) (lf 132507057856721)) (node (node (lf 1302683) (lf 878304193461829676) (lf 1302683) (lf 1302683)) (node (lf 105015911309471) (lf 113261241024556) (lf 105015911309471) (lf 105015911309471)) (node (lf 1663131) (lf 130851011411976) (lf 1663131) (lf 1663131)) (lf 16980599019)) (node (node (lf 10847144912192706764834) (lf 1080971125838446656) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8486430125394151096454) (lf 139651399532616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 129752305074196) (lf 7315693605) (lf 7315693605)) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3457359) (lf 10000343173) (lf 10000343173)) (node (lf 130854635782310) (lf 927847081589604376) (lf 130854635782310) (lf 130854635782310)) (node (lf 8781650092016033906830) (lf 9371864829330008408128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091565) (lf 129754318340146) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5435940877) (lf 1597464) (lf 5435940877) (lf 5435940877)) (node (lf 138001394393267) (lf 9371864810638310735902) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777875) (lf 14161362986) (lf 1777875) (lf 1777875)) (lf 1675407238955417700)) (node (node (lf 103364831690900) (lf 12885426211) (lf 103364831690900) (lf 103364831690900)) (node (lf 175926223028280) (lf 7600896322462261133356) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810645) (lf 9932275724) (lf 1810645) (lf 1810645)) (lf 16980599021)) (node (node (lf 57727112241189) (lf 1080976073842098252) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 131956428636256) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 15973220462) (lf 7047274535) (lf 7047274535)) (lf 3359007))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 1135039055815114776) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 8265096218100487585864) (lf 6510223437) (lf 6510223437)) (node (lf 62129856897103) (lf 114361960628286) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 46730922074131) (lf 10603749406) (lf 46730922074131) (lf 46730922074131)) (node (lf 68723570860077) (lf 116559507521576) (lf 68723570860077) (lf 68723570860077)) (node (lf 5973385289) (lf 1044951125986181200) (lf 5973385289) (lf 5973385289)) (lf 2023667)) (node (node (lf 105014031999119) (lf 16912769148) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 102266795671606) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 13153894412) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17114816703)) (node (node (lf 128104447385737) (lf 10603446296) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443753096) (lf 7822284278442500816950) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 1071986464424575084) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195179))) (node (node (node (lf 109962438189188) (lf 3375473) (lf 109962438189188) (lf 109962438189188)) (node (lf 101717107859607) (lf 105563719991326) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080978823360118984) (lf 8265096221399022469198) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9372026984762366017742) (lf 8707800052675719594040) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282224791) (lf 900827139132686376) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244511) (lf 8265006128515753967656) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007691) (lf 936836692550746120) (lf 1007691) (lf 1007691)) (lf 2007225)) (node (node (lf 1400995) (lf 1135014320695902262) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 131953878499386) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 7674611224670521081870) (lf 1892547) (lf 1892547)) (lf 16980517089)) (node (node (lf 12550758539) (lf 918828887084204056) (lf 12550758539) (lf 12550758539)) (node (lf 51132458639373) (lf 7600923351756606799930) (lf 51132458639373) (lf 51132458639373)) (node (lf 8855486620552901755048) (lf 8707718976887310499876) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244349)))) (node (node (node (node (lf 1204363) (lf 3490121) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674276) (lf 1008906378532012056) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465414) (lf 9371954898024021098554) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930605) (lf 130853293113386) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2080497675) (lf 3359103) (lf 2080497675) (lf 2080497675)) (node (lf 105565532897448) (lf 9371783745845017919518) (lf 105565532897448) (lf 105565532897448)) (node (lf 9003002018649834406036) (lf 122606285078542) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7852679219)) (node (node (lf 10671579283) (lf 1080971124496269356) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866527) (lf 138550008840236) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321749) (lf 8560136001704948105224) (lf 6510321749) (lf 6510321749)) (lf 17114816699)) (node (node (lf 11342766215) (lf 918844288233209928) (lf 11342766215) (lf 11342766215)) (node (lf 48933166948361) (lf 131955086458956) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 11409817642) (lf 15906709733) (lf 15906709733)) (lf 3408145))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176328683662) (lf 927853678659469336) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843434573) (lf 9298086860234290741312) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307497500845) (lf 107764488110136) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225023080049508360) (lf 109964249595928) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 138001528610987) (lf 9298167906335885885470) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777815) (lf 14161510460) (lf 1777815) (lf 1777815)) (lf 16443662549)) (node (node (lf 120958896783508) (lf 13423370312) (lf 120958896783508) (lf 120958896783508)) (node (lf 12953575585) (lf 9298059827641410191404) (lf 12953575585) (lf 12953575585)) (node (lf 794719) (lf 11006148620) (lf 794719) (lf 794719)) (lf 16980484285)) (node (node (lf 31338833158153) (lf 1080980471888609364) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455598217) (lf 139654083887216) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 846777895753318456) (lf 16577798375) (lf 16577798375)) (lf 3490079))) (node (node (node (lf 1677795333) (lf 3260771) (lf 1677795333) (lf 1677795333)) (node (lf 93694038668630720082395158) (lf 9297915704756752678942) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7583965257) (lf 9372026963314640552008) (lf 7583965257) (lf 7583965257)) (node (lf 13503521126143666995278) (lf 134153170223166) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14295408787) (lf 878304192522305566) (lf 14295408787) (lf 14295408787)) (node (lf 106115557187757) (lf 139649252048936) (lf 106115557187757) (lf 106115557187757)) (node (lf 5973286937) (lf 9126903816) (lf 5973286937) (lf 5973286937)) (lf 17114783987)) (node (node (lf 8191210140627843072142) (lf 17046986878) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681079912863791333380) (lf 113261912113206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101272225) (lf 15972810764) (lf 15101272225) (lf 15101272225)) (lf 140204578824383)) (node (node (lf 8560118005452542083208) (lf 900806791724777496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302214667) (lf 9298059833138968330294) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404841) (lf 6936741473815424745508) (lf 132506789404841) (lf 132506789404841)) (lf 3162419))) (node (node (node (lf 5033271307) (lf 3482023) (lf 5033271307) (lf 5033271307)) (node (lf 7010591510958326464662) (lf 116558836432926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 696403) (lf 9298167932724164952142) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 8560172059089269456956) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31337759285257) (lf 1135014319756378152) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956063) (lf 8855355982071061905448) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827037) (lf 90169080578056) (lf 1827037) (lf 1827037)) (lf 1108019664322756792)) (node (node (lf 10773348923201055662114) (lf 900827140340645946) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1630279) (lf 112163071557696) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 129751902421006) (lf 1925283) (lf 1925283)) (lf 1144052859925168320)) (node (node (lf 33538124898341) (lf 1080958476085461016) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827885064449117683724) (lf 9298023806540972556346) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960491) (lf 97867675353126) (lf 7449960491) (lf 7449960491)) (lf 3375425)))) (node (node (node (node (lf 1597587) (lf 3391821) (lf 1597587) (lf 1597587)) (node (lf 16040419495) (lf 918836583665713176) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644899552838074382) (lf 7527172407557188288576) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016382146554406048989228) (lf 8707718980185845383210) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671480971) (lf 3473791) (lf 10671480971) (lf 10671480971)) (node (lf 34638710399003) (lf 8265006123018195828766) (lf 34638710399003) (lf 34638710399003)) (node (lf 729111) (lf 1826976) (lf 729111) (lf 729111)) (lf 16443662515)) (node (node (lf 12550627467) (lf 12214255651) (lf 12550627467) (lf 12550627467)) (node (lf 17114325151) (lf 7527091331768779194412) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 7674728314962298044424) (lf 8389369941) (lf 8389369941)) (lf 2072701)) (node (node (lf 12282290311) (lf 1080973869248479267) (lf 12282290311) (lf 12282290311)) (node (lf 99135164195684672269221896) (lf 123159127523406) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 11946688562) (lf 15906676933) (lf 15906676933)) (lf 3522833))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 133603213631667) (lf 1144026463994478616) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465225) (lf 9298239982621621616704) (lf 5436465225) (lf 5436465225)) (node (lf 8855504637150434525356) (lf 104466221613116) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1204243) (lf 138551552344088) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 9372080983420424912926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827015) (lf 13959323728) (lf 1827015) (lf 1827015)) (lf 16443547861)) (node (node (lf 10551960982613777399830) (lf 14228676692) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 869299194305118368) (lf 8855364991469339918380) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1843423) (lf 11408850956) (lf 1843423) (lf 1843423)) (lf 69826975227967)) (node (node (lf 10920724715757726105608) (lf 1080987068958376032) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 128107668971721) (lf 7600896327959819272246) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 855787294031331388) (lf 16040911047) (lf 16040911047)) (lf 3227941))) (node (node (node (lf 4899282953) (lf 3211625) (lf 4899282953) (lf 4899282953)) (node (lf 93696104730988573316399126) (lf 6862963501421172195358) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 132505178595533) (lf 9298086866831360507980) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194343) (lf 127557308317776) (lf 16175194343) (lf 16175194343))) (node (node (lf 2080579607) (lf 954870333990141982) (lf 2080579607) (lf 2080579607)) (node (lf 139100906021037) (lf 7379535391378320605224) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272265) (lf 6272532570977943535624) (lf 15101272265) (lf 15101272265)) (lf 16577781943)) (node (node (lf 15101075617) (lf 864791194952532022) (lf 15101075617) (lf 15101075617)) (node (lf 125907840344261) (lf 138550679928886) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 936853181466918924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17114833121)) (node (node (lf 10994520700901422022666) (lf 1144001175226662936) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13758980235) (lf 8265069186607118663734) (lf 13758980235) (lf 13758980235)) (node (lf 16175145189) (lf 101166076067876) (lf 16175145189) (lf 16175145189)) (lf 3178809))) (node (node (node (lf 11476787339) (lf 3228021) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651826838) (lf 139648580960286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728659) (lf 9298167936022699835476) (lf 1728659) (lf 1728659)) (node (lf 1657386792662171728) (lf 7674728344649111994430) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10330573028832560988168) (lf 11543273516) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823216672799) (lf 9298086847040151207976) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810587) (lf 7674611221371986198536) (lf 1810587) (lf 1810587)) (lf 8389615675)) (node (node (lf 125905424130181) (lf 1080966176089964602) (lf 125905424130181) (lf 125905424130181)) (node (lf 6912860231) (lf 131954281152576) (lf 6912860231) (lf 6912860231)) (node (lf 8929278100447367282850) (lf 8781587005880947834894) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3252619)) (node (node (lf 59927477723179) (lf 12885426200) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306155323595) (lf 9298059835337991585850) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 114360350015526) (lf 15906726059) (lf 15906726059)) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p34671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f76188811b1d6a3f627edc2fd1d5f14ec7574f638a763d8a7ecc54501de046c0ac4fc587b6144a13cc5370a361bec7e2427784ee132413c4eaf9d5e04fa7ebc4fd09fe0b027b3c5451ecd3f56166832a9fa704fc7a3832e9fa33d141964fcf8ce61c8a77bc4791ded1fa644787e8906f22643ec46db913220dc25646d78dae1b6c2bf4fcd9ef60cba77ac4791de93f2e2798f6a9003200c4004fc9913e20be43b882e9f8f017407f4ead8a7a0bfc7564fc58e863dd42a74fbb8a7e05747dd4f699daa3da27e1c30105b20cfa184c10f0611152e26984530a953f0623e85129ed30c3416082c3047e3da27dfc4551f7b01746844fbb81de0c6474e4fb9813e00827dbc6fb1ed53ed625480fa9f17017407d4ead8df63ab474d484b89a611542a644978a5a125a3d7c7f70ffe226442687af10963e2c09f4f659eca037c427813f0f73200c3dc4fb384b61f6e44287da9f6303f47d7c8471f5b22143d34fab8da61b3c2bf4fa98a523e727a7c8991e9d3ab67568f6a911b223c44687289f4f1fdc3ff8899109a1ebc425813f09d2153a7d2c8990fb2096a7d1c2f51ec33d847b84f459e8a225a43fc88310fd3a8e2a283131d453e067c087ae9ef31c54389857e8f6f1edc7bc832c9f43150c38b83170eb13e7e23c852b092d3e7623c84969f3714cc09b4f9986ba124a7cbc0e71ead3e563fb832c9f27165c31e4f9188f2124a7c7c84d10953e36063824480df037c7ab406d80da00140374f8b893e153a7c4c6b70d7e3e1e33286690afd3e1602e839e9f071bfc16687269eff14ec7bf4f819132210a7a7c53b1e9d0c262a2830901de054a7bfc54f108622647a7c7af112e3d3a7a8c53b1ea13df674f832b1ef7212c7bcc84d0ffd3dde37d8e9f1ed63dd64218f739132225a7b8c53b0d960bd43a14f6f90863a7a7b6c6ef067d3dae29d86cb05fe1d0a7b4c1f10afd3d9e18780ef1d453d9626a854e9ec71d0c7b0c89711321fdc1954f5f85ee14f47a8c51b1e863d44446849d111e21142a74f5d87060f327adcecb0e4d3d66447888c9eaf14f41778109027d3d567658e9e9ea711dc26684890baa3a7a7a8c53b0df63d0c3a1888d111e226a7a7c13f09561d0a765cecb11193d3604d80ba9e9711e435f86030afd1aee35a86bb0afd3d2642687b69e8f1ebc7a2c8990fed3d0e37d872687cb0f9428946458a7e19127a0c4db0a5e125275dc52b06ba12522e1c3e31d7517062e185c10995013e0b685c3009d1eae42687aa8f2321043c880929e7f020c2894f0f82e23c3a3f8c04709951f8643687f08f7b1ef444487e09e7b1b5479dc4e30bda1bda79cc0db1e6f14bc09a4f3582e21a94124480d908220323dfc7c50f7505e60b1817885ab1efc44187ef05a93cce1c283cc9e6316bc2e84f2f96c60bf45374f2d870e0082795c34309060d620bbc16302ed3ca617782ed14d53c9e26d84ca9e4b058c2c48178809f013c0d34ed3806e3b4a791c5f90c79047608f811d00413c8618182bc9e3f1a1c31e47798ef2000a3bdc77b00053c762d0863c86b70d0c2c8848306b53a460b58e90880f101c20085128faf221c3eb47ad81fe1e2e3c587ac9e371434207418982d6166c0c44f198b423c5e0b581889e2b012c265437586920dd2789c04f0995202e405888190da22023c1c80b0f0622043584f118b4a06160b581848f8f157c3e3888910a53c3e0638ef28f8b221c3e2486382d600e42d3818890b7218c30f47898abe1e2442d4f0d8c763c2e2fd85fd0a253c260968512834b15fc01081a50afe008436f8f0781e209fa3e7c7c711121f3a782c1150581062e0b5818a9e070d2401c85a706e13c061a480390b4e0dca0c7c165031d3bfe0b5859b03091f3643e88870f99104e2ff863e881b104c27d840c9dfb0d241ba80210a660f7c2074efb906604da77cc8410f213bde26d8ef58a5e125a404c88310113bce34f824a830705ac0c14ef182d600e42d3818690ab182404281f28eff1dfc42a855e8c8b148c26c855a8c8319042b186449ddf1e54776c8990f5d3bae7758eed189210e46254eed88a211146224eeb88ae112c21f8c5c9dd300f42d781909dcf12c42578ee5822602142894ee38102144a40ac87710293b8629f847909b2132a76fc53f08ba0f6c2144151821e054276ec5411d793b6e1dc83a909953b66301866e9daf0b1476ac71b0e3215fa1e7cea902b2046608c802087930f3c25983c89da70d2424885a306e93b460b585a70315180e30186010a253b3e1f085130c0210ba419c111022600822eac8450ba7223c419455d8baa15742e94ecd8232021a765c88f10893b261e983f49d8f0f8c2174ec58a86132c3a585128eab150c26587550a25129625584a50e853b0e2a0838307b6116c2144ec183ca08ca16fc71103ca0b7c1614ebf8a7e118475ec38308593aee1c1853f08c210a275cc7110e753ade1ed84089d6b150c36e87170eb23ace11282c29d6333ec68081b31a153abe3a18ead8f6e213445042bf8dbe15fa158c2b1010607ca15ec2bf0a220af2755c5ad0bee195a754c0e9022e0562753c17d0bca074a319c6230c6615fa752c6250c6a15fa751c11b02a53a861798e9a9d3f14dc26685170a9d3a7608781529d37039c09f4e998a32113c1fa4e978a6e116426a85529d2b146429b844f1d2713542a54e91806a062a747c0c70491) (ReplayFast.packedGroup 6 0x3f243a050c781be026c07d90c59f5a424a861c813074943062948134a17f11a429484df0ab542f608790bb81de0c640a950b990260e7a7dac3a50746120c7da5025812e026481250b787f213bc39150b58fc21e02859c4a901fd42c62868410a15f067436f85c4a15b00cc034436389b61afc1b18f90a1571b7418e8758a15302540ac50a78bda178c1b8505b8212416a852c03f00d1428e06f886581362192850c82f0f69427e37d8740a13b0c64827509b89de1d0284cc4f30e853f2e0f782c29d371e8c411ceed1ee6187e7e58e9a8b9f17c42c185cf0c3e208c42f50978236056284ac02f00d1424e3d9882d10c9424630987229ed70bfc83d8f6aa11f137424b86bd019a3e4407d834f211b12a41cf508b8c1619fa844c28304fd421e1ef840aa10b0de420c50838b9a20e442f508180660dba83fc59d0c7941f61ee8512910b03c4442507b91423d240a150199f320d7480c50798cc610aa2eac5d5090941de4218eed027941d67ba854ea0e7121c2e988450a9941c60748020a0df1bec3a1506d8c2a19fa835c4d50aa541a625b8150a0cf138c2f690410795419617c813ea0c7171c37b50618b460dc282fc3db084d417627085290ab5416e38282f91d5d41661e98418a0af13c420c505581d2032a829c785107541460ca8234a09f065413f4f0783363c1a826c19503b1412e3bc87a0a093412407f4ed180723b42824cfad108e154a823ceed208b210c2a9504387a6105a820c4c50ded40fe2778728a07b0f4481dc60b081d40963bc87dea03f065413b501587fe144a7d3c651082d3d4e2f683c886fb01cc1be877d0f1d3d2e36a86f69dfb0e0c1e24ee98512407a767c6a90e453ad6017803309292266078888f808a132a444c3691f21221e30a8682910b03ac0104883886e185443dc3f3082e20a440e48778e3e4052436c0371df9219e35b8f4a90cb14e4812449388f2124a430c5371f4d1ebe29b87ae879f15141e748598a2e3d4a42bc5411d9d214e1868eb4909714dc425484d836a3ba20a0c53d0281154e29b8552847705a411d419182ca06420c9c1650325078e0b381e283bf059c0ef41e182ce07821abc34306ad0d661a18358883314e420c448988ee1222242c4770909154629b85508e8714ec3a141458a7a051209ec53d0279050e29e81428e8b14ec3a247418a761d023a4c53b0e91107e29c841e883b14e420e44178a72105a20dc539083505d60b181749033213440c479d909a1e7240bc84d102d1df6441877c8fc7220c3f14839911220e23bdc8890ef5201e444880690472224432481f90ee208a3cdc8770f3512b644284ac8f9722143e54699911e1a6240dc88f10351fd6447881e8fab223c3ea44f5913213d23f3c8990fcd1e1e3fa878690a31fd4430480f8fea203a3f2c86d0fc920f6443883c8ef3221c3bc483f910e219a3c9c8870f251a6643d86988abf215c2af483d90a2157a41dc8590abd20e6429855e89eb20f427a481b907e13d2256c8390959206641d84ac87b320641ec478790360f62001c78700051e063c080028efb1df40014fdb8e0a04247ed454b8a6e152a81cc0e7027f14f409f503789aa153629b854c9f33136c2958f988e8f14ec3a34ea18a7a3a827fec4631ff93e360b88f8c9e8311e47a0435b80560d6a79ec2931e7905462a281509de705c47794ec78a823b1a1b6c34906d90dce1a483728d4f11f435342b182de0ac2065c47f0195061e0b58186834f05b40d3455b8a7e156a24cc4790931125623c849487cf0d341f3436f86920dba1b8c34906e110a62a08428871f0d2c1c741f382de07ca215c5410855109e2a08426885b1504216442f8a8210ba3acc5430eb1092e0b8824a849b05c4126424982e20922122c1710489091e0b882469d1f05c474741578a8a055a74ec5451d39054e2a2815282ab15140aa500f89be403a7ecc30f1fb10c260ad830890ab05bc42a4ea98a8a3aa281ac361081540ce019840aa063138c2f386f6a05f0334098502d821e40ae077831902b315140ac5029870a132a813c351073d409609e84f10831408e1e983f2a043004406d501f81c63a4e26a853701fe3ebc749501d89aa1eb474f501b87b6103a3d6c7ad109d4066399840ca02f15041c184caa02b1cf437d87770e4e179c35486f6a0270c3c808c0ef04f5403e29f852508ca156a412c84d104920d641a88928a9f14dc2a7500d8a7a037c09f4ff188763fc2805c3af00d940267d680fe9e8b3d1419750078e1e1c342bf500589fe400e288873a9027221440950019f5e03e27ffc4d701fd1e9e3d388850ff60caa7fec6631d79225e44c853b112e1d0a7fdc7050a760bec36587429eff3dfc7fcc49f093a3aba75ec54501523af2243c477090d124e2498f9906c618fa7fbc05f01793f4e29e8fd29feb141c2654ff390de1a027f8c3790745125e26e84969fdf1af4588484186a20e723c2c00310821e127b2c53d1ec93fb606f80fc9d3714f417f8e9a906b213441a4803817a1e7e401879e9fd70a2c4f44829913220a2080c5b50cdd03e6080849f01f13fa67d687fa892f11e424b4f9988f23e6275dc4791d753f9e4278801066121d643b88749fcb06b468044978d7a125a6fecd051bfa06b46f147d98fb222647f1c7f7065d3f8610e827e9d6338040de8eb09e8f0bbc06f832b1e8e3d5a7efcf590ff1)) (q (ReplayFast.packedGroup 6 0x2ea534c07f0041298e32383db14c302a421749f98f12015400149f38bfe3c7248dd0a10839246674f890d9046210a484c45f085524167478136920700cc1ba48ff869a144a47dc77313ed231e02f80ba918b213c3cf80ba868b2c241a287731629221e06681369013145c2a647f39f023a7a1a2cb0902be2c243b6834516250df62418fce868b0d144f443538b8e1a021a2cb0910120d144f9835316220a440ad84b7096a19c474f88471092204c43a876508b20df4530805d060e09fc0ca8ac100da172c68483a50d0611d48a3847286fb116474f884910ea213c3cf88471f5a204c4218eed0a2e11dc25b84b50966037c44388c500ba03ec06880cf060e09fc1be8b33168a2d321beceed118a11641be8b45121a24240ca87f286fb20a422c80df1dda231443285370ce2246c48c8b351686042437f813d09ea02541e8819508522b0423a83e906f9231659c8b451655221e06f84b7096a0c0413f8b0b162e23ec47f805d01f6065406880cf0fe72b042e5888686a72c240ad83531d2e210c7768f730eca298a1a9cb0902b6202429b89f308ee145c74f8843108a211c7b98f5910263eb43b284590fe601744818a67118a231c8968a6901c63fec37d86cb203a1b6c13c874106f6094432483530d561ab47da883d0ce61fb4169872892073a7c4218eed1ee62c243b28903227e2c9a481cb090eca240c5824887910e0df2481cf7716311fce5308b1d166e3ddc59c478789fa144409b4699899205621a2c80913e60d144f4455f833e00821a2d141068a2c44584815b0abe296a1bec05d0b9644cc1d180bb06fa02f22afce9f108a211c7d680df08b2213c3cf88131eb21fd44218eed0a2e093c29b8b0905221b542af8699168a2cac599890d12123be234cc0df10523bb423b8b39169a246c48c8b3500ba219408486ff01f6451409e84f50e46034406790b5012e026430687868abf1b5458482911d3e21144238fad08b2204c7ac87f510863bb428b8b3d16120a6436a829101be116474f884f0f3e211c7d68813108a3d642e98517049e2c2c02e901d01f64514068848506a21fcc1698f43162d0d16584815b1d2e210c7768f7314c60d1452d435388ee3d642e984850e4e1a641a9911905a50d1674b88431dda037c1a28ee91ee63bb430f8b35021241921a2c0df16123a5c42184590a2e27e423b88471f5a204c4228f590ba61fd47b988291dda14dc48286c50db60d148a18b2712062ca458e86fb00ba21941bd8741203a03ec590864901a2033c2af90b5090a1c8c58f9147869e182c3f2c53307b610422afc6ab0d5a3ed42af85cb0fca0a328a1c61f1631241614c80df0a2e3a5c427879f108e3eb440988451eb21fd44218f731dda116459e861f164e240c4828b1d1df31bec02e901d01f6451406880cf216a1c9c16987f38fde1fcc3f18ef922852cf608a8b0905b2037c59c8b4d1236246402e80fb019a03440679145216a3e6c59e51458d52418c7da5143a2660a328a0c765161120262718808a27f187c5a647dd8fba1f6c7a490dd913a187a404d0dd101144f60ca8ac0a26f042417e87051efd43763b68b08969306540e94b2380ca00822f2c5dd0bca15fa531cb491646187c5314ee996522d1458d49f985063ba414a8ac090132c4458b8b0913e627e44f48b1316123a7c22c8843108a2124776887502b6296c89e8b0510120cec86e480981be174c47d88ff0a3e0e444048485091204f401580cf012a026c89b8b0f1d862c3289ecf7722771d9458c480d907620341ab5135800e44d289cc717058144de3fa8f59216944d62998efaa267016c05d80bd00e6024a870c09b21c2106a86ec6d50d523cf437b8ac121ba016c3908d030786390a404c4f302122022898c13d225f040c09b50b58c2a1cac39184f309de1bfc09e83f905a601cc04c90b49dd3016c7498ee901be44b60ad8a5c94d3056c534512b89e20fe2866c1f105852d2e04d813c968f14cc28948099eb2174c28f848509121c9c391802b05a6185430987ef10120d5a5a2c109219927d61ee8533081527ce4fa89f309aa2d124fac4d1099a27d2592c615161927e64fc8459162527e614a8ac105220a0c5a389f90a3e0a0c0ad8b4b13d62974592805b01be3a4a5a5c51f225627a24fccb2713f22d2c071805b203944ae589912980b63ba2893c80f0f852d1e4f98b4716462d1402d851b1dd144962cf8370a2470e3c265505b81ce416a890c09b2109447e37f84f4a23b1b2c256889ca1d743ac09e511b8716029c76f51198efe1fba88bc3df082144567c7854ea2271e7c44a51118e2e1d62887c383084d443627783f8a217224c884cf8f0aa1441e1e984f4a20b143c207510381360502880c379208543fe28b84cd088e0d4483950fd82b243ee04f80a5004141e622f83db20f121961bc8864a1f342c439d4eb788be3ada42dc83d10b543de0cb8050a1eb08fc35350f38d9641ba3c3c787000543c62f1857ea1df169c1ba50ed905e2122875c4a9083143a621a9042a1cf0be40849038a1cb1944871c41d083612a4870c4f10279437e1c18470a1bb171c34150db9ee620a437d86510e82129c20e50d98bf218fa86bc04303a5435618e8152a1a7143439d50d1905e227c3a350cf8c8e1d02866c2fd2019432e3528e8e906b121441a8722903314ec07186cb103222843a050c9882e) (q (ReplayFast.packedGroup 6 0x473e1e991cea48b1b4426552438e0a46ea920c2cd22dd48fe6d283251b4148f626a84d1136948ee2998134a47314d409a523789ba467a70ec6cb1c3948d691a86150c3a245a91ac9af0c2e2442919c533245548c6175833ea45f13642918f909227244c48e8651122d48b638e8512a4570d241a68410a453150488152278212489617e92238e864886255813e9d27016c749521f82e634e41028d3c856b0ad4289521d83f638f2881c535069a11ec59ec1150e22144a4d4c2fd220526662188b39167a26a421a8447133126a64d4843b132d2cf61a4834d1679486e272841aa4331c2c2a1834d08f614d408785128c5b0d241a685310c5a104267dccfb1a1637a40d68e0096730d241a58b38a42f137490ac52f0929484e26e849496872d0c09f521181de09fa907c98906a2262a906c9b3134e0d444de506d88a241b277ec4631df9482e2918494a4130654186827ea40f12441b950f18bb643c2395c5b50c0215fa392c72509ce1caa902c6170cfd480e7ba8ffaa403139c2798f6495b71ee445187448cbf2bcc52a82ff15b5196e32f865b0afd47fe0b8816f058909663658258909b059442651fd82de07cc2ba8020a3f7146489b51f99fce3a7a0f0c5f703c132ae6498cab040632ea8fbc109201947d62f48776a3e7166c0e791f18062061a8f1c5050a0644b27bbc1e903ce068c8f181a693a7288c4e98f77145132ce1e986fb2375323e6598cab036e323a0d1c56f03460082663ccab191e06ec66351ef808600fc118455f83ce157a64bc09b192d47768ee8aa497770bf45dd4cad996632ac0d58caca3db010c0d351eb995a323c0d68caaa0b71b2c82d446b872211aa8f4c51b226d2a0617b82f505e22a028f3c5430a7e1ccc3bb51e58a0a140c2a1854522320c828f1c0150afd478617e8af2a3bf0bfc17d8a8aa3b700f48ed51dd85f22fe2573c2f715cd476e2d98190a3b319c48e551d78c4e15fa8eac5510aa6139424d841890131334404425f90a21f2212cc0e705fe1f7412f425784b212ac12b51d3837634028e8c4e300d5473e1bc843b08314736170919a9897312c624843b18b93116226844108a63112625c435088e312a8e5c5f90c75472626e852d0d7a3e4232ec65d0712109a8e3c52b07b6117c3148369081102860508ecca38b0ddc323842ea3870ef42cc803306e54706269843b0a990316062807d004146fe269919ca37b134c2a94f81893612a42a68f81027d46ee220865123721d0424e84a70a9a43b420b51b9913e22844178f8f082e126c2a650d18ca23e9c36590d0a36f14bc0984e1d89a6114c7744e079a9637841038e469bdb178c37b4ddb806616641de83709baf17fc2d0820d0c7d357643a88489a8f14b4298837499f7351c0dd81af19f5351e7038cf69a8339146a982031bd134e66a38d5d1a8207ec69c4d5d8402375a6a3cd5d1bda07e470e4d3d9a7a07f41018dda9a7b351c0fb8d3ca36b1e7c4274b43899a2d0a6ebc2071bad389e7138e35054e3822703c1b51ba137767038e2f03f637728d9c5a1030946c62278459147546be0ad918ca35b106c8d5c4e50a9942d62f590b4a35314642a651a78a3211342a6480f901e0d628d2c16d02d607528d1c035007212528d0c05d171d467e2978f90921b24342a74b25a33e185c592519f9732186458b514ba29621128cec51b0a99466e08a8134a31713bc20b415782ae143c263842e9f7303a48c58e9d021e055406c80ed1f71466627e84ff0585465e0cc85c4a32b11cc75d8470a3273aa48c98159079e143c1c58428a327131c076842907c600828c8c42d0856131c28781589d77136c75d518f8bfa0f9a09cc52f01b204e28c6c10f0269432e16190cb05793cde4198f36823303a40ab815501da04628c5c52f021e04c2097c12f09fe04e28c4c6ff0e4d454e22a9152a30f13542a751858e0a3ba26cfcd9f1b460a846cb5183823605528c0c4b7098e0f2a3f9c7f3207145fe3658278a2fb1b2c12d512782b645f282ad12706ad045e08b9054a2fb14d48be40e981d23a728bec2e522f7043c099517983ca0af28bbc711058145d63288746a2e7038c06f8a6aa0e303b48384fa788920f4c1bc8fa6a2e305ec010513385ae44ca8b7c6150dfe1ca28b6c0a902a945ae02983c6923704441f38512828b246c0a25169822204ca863c379218d459e0f9822522cb1c543ac51638c3a1ca28abd16322ae2d828b1d16316e60be453f516385f60bfc5365157a2ae2d3a8b0d16122c6382c1018d3ea2c707dc0fc8d4aa2c3378469b81fd1ba9457e06180f29c33392c6ac81fd1c3140860029020a2bb00d48adc5a503154566003801701b5455e17e8a6aa2ab00dc1ba515380ba3a4a863c05d218d0efe273854e875b0efc1d684caa2a316e42db84caa29f19bc118514da29a10a2244c517091145361158426a2971fd41fc514988b6102a8a3c6cb1dd33ba42a651459f623a528a1c0e301f9450653e8b5f05fe2ee289fcfaf0a9d121e1a8848680f301e40ef5133860644b60f282c2a233079416241ed83da15fa7d9c6cb1f66227285ac38308c60f32832c4590aa13f3e08a91389e3b0d9406c8f409df3240c1e24ee9912e210a5a1cf8110112cf6298862d08112ce627185e707892cde32a883a96673d643d84b29847e1b0a58fc00700d1203e407800289eb0fac27a4b1d80b6) (ReplayFast.packedGroup 6 0x18ce319873aa70f039c1798142a70b05c40b68280952f0bdc54b53839aba1a02600c2ef05ee30029c0c3251b454dfe91f8dbea6fb05c40b782bca6f700d4957537996ce3b0c5b4537786f210cc1cf53758092069a9b9c59f0b3a3e42418c8310f7204f29b8c59f0c794dbe17c8f64a6db15ac31e4bfb97f6114c21d8c0897f72fec2208bfca06714cc287903310654dae2878134a6d315dc31e5367896e4d3a9b2c2cf0e514d8e1ae840a8fe3012c3f84f658a363d92945c51b25154d8617980e71fa54d7e41e887ca6bb3bbc05d533b8e2e4cea3d0c8010659034e3d080d2a6b704244d4535985a20cb29abc59502f14d4e1b59352911b22343fc530d87e64c34391535586ca4d4e75a91a300751ede3db813ea20310cc88053519f0e4c429a7c1950dba0c6c13f534da04242529a5c4b90a254d261ae83c8a5ff0d7475d922725fd4d1e28f8f829f9f0c547e751df8a4a11748ef905ea68b11742ad5343822a144a9a0d0b9108d4bfe78e92ff24e94cfe318840ea67b146c2a7533b8cc24c4299cc61d012244348b1533783ca084a82cc43520b14cd617782f3169d2eee17f8bbaa6430f4c990413385ba04ca999c3d324f14cc61869050a65f0b7409b43118dba0c44888532b8a6a4caa996c30d24c94cae08a82e1026d458e29082d122c53ae61708eb8a6331144048931924f14ca67ef832a8c1318241f353279daa144a992c0990ef14c8e3239110a64310e420c512188960f4c890531f84ca132a7d4c4d91f514c7626f838308c20f1a796c34b1e594c6e22580bca16f1fd47ac90b6a63302e4413c79f104d4c5e3ca80ba9df311841c184df1df249f298ac59f0b2e0f12989c7fb065d4c4636e831b0eb149e622880910c320fe2250c53d07a6026c21c9279027a1284987c81b0f614c361a786a9245d4c2e3a68512a61317ac34a53078df61bfc5fc525587a649527d2c2391f494c163fc84f311194c0e2878136a603044c28952ff910a4b6a97ec507085d4bee2e081a6a59b1584966514f82da453a916c5790aea0d3491652f9885e1a2c21452f784fe09dc36c824aa1df00e487752f586de00dc09752f3806a3c5a978c09101711f763ee82ff04b54bbe088824c99eb03dc67a52ed806a4aca975c0c704954ba636f86d91d494b9e86b806303b54b961c5846ea5c7044c0f952e189b23ea4830920aa5bf0edc75a8370a5bb18640488d54a5b70e1c79352d990aa144a60bc5ff03e52fa60b5816f04210fee17282e30c810fde1fb84e507f52f0e5e182fd05f22fa25e1cc1705fe2f0a925d24b11214b5e968859f0a261c6c31d52d5852a0cfa969c1150e2e0b0a968c59f0bfa18ea967c5ff0c754b362b5863aa59700d406d52c9896a12dc13d469d8d3a1c72963c19703a94b1604d84189b7700fc0334d859b76361407b8cf0a5870654960c27704fe03ac12552bf833e09fa95ec0df169512c62588512a577065411652b98aca15cc31d48d58a7a235295bc38707994ad621a91a8a56716840c552b183d60b0a0cec19d03b14abe2d28f16a55b14bc24ccef7093143763d990dca5570e2c21752a98a5e144a953c54107063c9a952c1e5045d4a8e0538020a5431c8c3058218a1af435c0ed529f80ba2f5a929c46324a51886310857ea1af435c034529d88c61a5294dc307067d157e11a855f046544ae895900ca533187404883f8a23f118c88f514581c645124b6c30916b925ae4b5896d0041437e1e590df07914a5e2cf91549007213c22788028bab111c1a885d50a994a562869293885610bc1c18474a52316748b2d1cb22ca18ea24ccf0309314a3e22791a8a51b0a3c826513181be0334898449389b6124a945cfed25133ebc8c35287896a12dc9045285822a0b7409a4bc981be3f6a54bc2f305de2f22540ca8115122a5a941c2cd1e8d4a0629082cd248249fe7ef832ca4fb137c2308f5ca4f736fc2ac8e72907320e4434527987a6026c09e90a1083136869368da0a4ef3f7c198511985ce045438891189d1b36c42ac8e649d0f36b42ac8e609cfb3a346c884831d0d371673e8dc4a21b139c886527581ae036401052738c2a1c92938cda30ab2390a937c2cd05962c5a73ec5591cf949b62ac8e38a4d7186430e8c18a4d30fc472c5267862a1c5c932c11505ba44b28a7c57102de15dc8a75263822604d2930c1f30ac6062a92fc34b08f6132a48dc01708fe246a6acc6190cfd34be6ac84831a5d0fb66a483ed1c71497627e851102610f8e08983e3010d496e0b8816d04f9496625d847d049609f2725c5350a221cc409a4d899c82392c2418d889c9b120c726525785ee0bc45364a8985de2a2292ac4770a3a206a88fc663221d2356084911e91a7234c46a802091cb23944738020a3070c4c8c152538cc63b72928c4df08c2156a8efc4b30ab5121e28e848695130bb41788a88a2df14848b7516780fe459a7b5c0e71ed5068e0b681a298970bd48ef4c45988a312a8e9c02f00cd0f660dc91d2868f0d1c1ec52078b46481a927c6fb1ee14936020915e81430f8c05051cd8a6a4732913c533210d435607790d4a0e7133428b9072a4171364905518b8ca2462c3a247eb8df60bdc7bf42a985521fac3f48f491136489a2a5c54b08a62124925c8750d053c9e23c8f26a49301141d5838e90f70f4c43d488387a6148444152478236151438885310a25)))) (q (q (ReplayFast.packedGroup 6 0x50ee09e809b17494b16a1f855309aa2872912c1091ee63bb43829224a147039c85150a18136110ca1d855309d2139424d814121424b12418c49f1061514627485509063026c418841aa89f0d3c30593d0a89b19b4a18544b909221d4902485f8136110ca1d855105d6210c3ac8eed1052191c42f544990462d423d0c7a1109d511e411941aa88b0de48d55443a38600cc1b985a30ded3d3e17b8f4ea88305040a184f3094950fe22a91bca87b110c82b543b8886154482b8842a8731a4c346840ca86f18c4233840ea86b045416e8f9aa86718c40f282dd04293ec67d88552a8630c54888542f88824812a16c28320c5225e44b87f6a8573bb47b987450e8e13cc91054298d3e509e2d286c290c30bdc3fb87ff10c23dcc7c783bf0949509614186f6a8470a4c37b502585264092a10c5cb0a95507e10a8f19042150267679408a83b0d3c91b541b90861542a0cc01f001a036aa0bc0c7259550567d88e96a82743c40ed541183320762a07cfaf01f550368ae92ed0e75502e2ce86c2a8131c6438d90f11daa1b4c37b5407869248daa02c5ed2519500e37d8728a80311fc23e8248a7ff00c48ad4285850a0cba8c5c747094e462a9fec5e9052d4fee7c7933c8c3f187c09d93f98a8e0c8c0b053f78bd24132945c7a31f5a3bb4423928aa7eb0f6c955461f8c3e4fce2a3813b0eca05829f8c05b27e14fbe22c9128a7873e3c7a4928ba30e4716274900c9d5f135406f82ff0d96243490084e91d5d187e30f813b21c3151c3b68160a1471b2c757487789c621da812c6d50bd24a1c37b4f9f89ba3e7a327c4d52515187e9f4861f0276151c0b085330c9e283450788af1416146c22c85511086211c42788491dda20a4409879f10ea439450283db204a27848458a0109a64712812c3db0a821b54148830105b204542999287032a3c1c9fa827703a6076437b823f0062169403493630d85193e81288471f5a210c4148eed09aa037c16c830126fa045432784592146442402d90e121ca2b5a884c533110d4386029805d00b623ac5668ac909c64ec41c1845b0cd60f1c1af8f68a147211c7d680df05b20454299888706024df4029805d251a176c2f185ed126e3da2327c2d9022a14cc32793f315a5193e16c81150a66221c029805d251a17b45c5461fa7d2187c5068a0f13f6282c28d8fb708b2192e88488a08c3f04ec2a3816106064fa416c81150a66037c26a902510862114423861f1dda20a42e98fad17722d845db851b08b244a456b8295110e2d8422c851b22522b5c4ad895512b2014c02b805d00aa2e3c27185ed03b2065c9fb8bad0c962e9476182292761192e22c84d501be026c87090a3027a193c3258377020e04141e58785069e4fbc9e153f7a6fa045475d927503de432a812c4d51d2e4cf45da461f89aa037c09d854702c20b6408a85331086211c77688291ee63eb430f8b5d08b243945ab902515864fce02d8886a04b0f6c2a089251246247c4238fad01be0c0c16c81150a6606a49fa93f716b24fcc07f80fb22620a3406880cf20494fce029805d16a6138c9f953f78a664d8c5a9805d110f221c07d405980b2034407d53f5a6fa176c2f18ed5219a3f029f9c38308b60f328e2c05f0b9602ec34083a3012a47129f8c28901fd4fbe35586ad107544c606f88471f5a210c7769130a7db026c9f5c4d501be211c7d688431dda016c89853e98276151c3b98160a7cf026c7b5505790523bb404d8143028212a482b53e581be050a9f1c4d526794f860668ef6a7bf120c72c512b9dda1fd489553dda26e2ee29edd26516114f6630e83f8a7af0f7c04348ff88f623fa9eac51b0e514f4e22c85529847115422c8c22a7a3104420683db08e54f3e28d8f42a79b0f6c21553cb8c721cea869c40d081e1244869532f822a4cba9e4c2cf0c2e4f1e37f851b267a4f167658728a787145c242534b87b64d2c21753658dfe185c9b24be188b2110c5f051c785a20cc2484c3db1211197623c854107b6117c32e91c69f8b15047e250eb90523bb427984ef21d54f061ed911ea6c70f6c22d9362a093115402e9048a1cb026c87252a381464a8a9dfc533277d400e299863920063e6a580c6470cfd2b8e5718b4516014efe2878410a77b131402853b9819a41ca42fd3b921c1201e403885ea1c3110c87050e38136438a9ddc88504fd422e1ed845b2762103c323908aa77312a420e5131a26203ea9dbc6170d054ed629986370432169c2085033a06604da9d9c29d1c214ec61ed845b221d4ebe02e80baa75b0f6c22f840ea3571ed4776882f108646ac20c53ab81be283a9ccc50d081e119c288850d273204da993c4430a3215344218eed10524e9a8e3d1c7264d3f062bf8ed51f814ea6274854ca74f0f4c9d2c09b21d54d8e2999362a68304f487084e91052210c81b51ad8f6a3bb4417884323594c0e981840a9c0708f40654df188764d048e04d219a4237c40d68e02a7470e242654fcb8b8e19ea416c11d1f960082276c4491f4e19441e98379105a432427684aca74306540e8539f8b3e0dd28ffc11523fd4e762728416a737014c0ec53998822481e01b9206a72f0b2c1965395840e36b29c9c7af06594186229855295cf0bbc5734495892a41847ce50e986f246f4421882921d14e461868ec0a71f218c10c538da22a1ffa9c5c2ef05ee2dca9c4c0350305) (ReplayFast.packedGroup 6 0x18548a58550a6a346d405c533f83be1f3c0c752d19e3208540c152c58d3e091a920c53307b6117c99f51ad821e14d40ad82e5026946ae2278455170946868d082210421468601a8f1904420852850c44315b1381e70390a0a2d7127c25483a29d67046c38b8eb31f4103d626b84a901ea0e8a898c4db26a91f1e32487c6994b181c0f94ca39946329428951238a8a043c47f51098956225a883c6d50526482287ac8291ee61d22872d2130d85438e0188188a19f043c0aa4e07a19e35541018e06a19f08141038d4aa14337ac69b82091c0d426e2e09122a11f1b2c12e504b85ae0cfa06ad04b01a9411e4148eed274940d628c844f0aa13fe6437887910523e3c2a8855309ca126c20b4fd58a7214648834fb588f211f43614c3d88aa4eba418c6dd0eb11d2620e841b094e426a20fc44315c6210ca2888308283050c0a084a9095613c4279841f1f921d22572c84315c9308e0ae8e9c86af0e641ab4c219846308422b8c3c9f030bd47e8924e9eef0bb47ea4f379fce419263dc10905de0502604c2f7181131e676193b1045208ac13f4c718a6618e4173873a98ab3de49a84c118bc217647bc4c0d82121c147fc855298133dcc7769440978b2f1417e82ef18712f165f782f718192efe5fc865117e92b960a18141093e4ea2571c8291dda438a570c7b5235a20bc24d841c906315442a984e510612b6628d8550952f0bdc540c4431447415c42190a093974fcc02c49c98a364d92444c6bf09ba22224d4d04723ed25fe54b8a808913133424448ed8db243d2267c40125a1121e267848690d314b4847486582da3dda3f5c4d71f691f7e28d87ea8f1b04e479b477b887e21923bcc521248119669b8840a8c1f01b4684460185fa042404d844313523e048d5454b89a6152a2fac35d1e3a3aec26d9227019a035c796916b01f5172e25387488a97115404d944480b34fa447680590a96283c9f488ed00b2152c08480df0b9617d474b88431dda04f404d80951d862e922facc831d3e210c776813d012a026c7618c7a8b97037c0849363176e3a5c4218eed2875152e89b870505fa489428d8517108642842a58a0726c60d748e48a448a974f0c74b88a10e8a191c9d88c7118f20dee35e8f9880b3016409d854702c24fa4476897f141d016609d854702c21db409d854702c24fa4476897f1446180456c810901be13542a988431dda04f404c80970136439c4248875109e1e7c4238fad10260c8c1f491a101fe03ec2fa8c591396272464280590a2e033c3bc877b0f1a1f7c434828d0b9602f41d186810a96024c1bd860f0cb117d609d854702c24fa4476897f1446180456c810901be13542a988431dda04f404d88451eb20c8c28d86ff26ca0d1417184d50aa62eb44ac89550be92b664bf8bb69447116422a8c568c032edc3b6853314460f6c2a0810901be13542a988431dda04f404a91f705d6211c7d688451eb211e430f8ad9024e048c7cf85130d3a1804303823295b347dc17590e709aa037c8d080ff01f60a0c0668f9f177214cc28d86ff26ca2d849c78b18944713542a988431dda514a4bfd137244a146c421943f12fe1db451a497fa44a210ca1f91370a363a5c3b68c5491db4fa430f8ae316e6187c2998ae111da288c5128e9f08b2210c4248eed105221d4872908b144123b6570813b0a8e058430f85331d5e23b42188459219e26044bf8bc518220f6c76193b105221b5474f8647108650ac17580a3045209fc81a888491db3abc26a80df0276151c0b0861f0aa6210c7768f7315ca3b0c9d880950c8e04f427987410d8a0cec4218eed01be3b0c04a814305d6116c1c193b109aa138c299913127d6014c1e383cd06920d842f68ad911da0a44051822927752b9630f833b1d5e13542a98843177e20a4776853315ca43945b44ae589aa302404d93ed22622b94029940495c304ec2a381610c3e4d8c1ae8ebb1f32472406690cf15c228945108a270136146c86d941aa19f11642218c0895c33abc26a80df0aa6210c4238eed10522efc7d680fb00a6016c86790e5280a2b82867cae50dd64a32571c61f16e6187c57189fc97f7172c05d83a3012a433a571c13b0a8e05843b68ae295bf016c56f4ae38c3e2dc430f8bfb27d2516496288451eb204ec2a381610646146c37d8ae305920b8c39483450c2e2dba571c6fb01be135430f93e928b24b144238fad17f621145b2805d0a6604ec2a381611086208c5a786d505223bb4a2a8b6907b6212443a88131eb23dcc8988095219e0e8c1cf85c715c60c1c5a4928d1e0e00c40344ae381be135402e80fb069e1bec28d861f28b2151c57184830e46182c9df9108a19f0ddc25390cf085d2b8e02e853318222b8c2e583a5289e1a0a2fac4770a36135406f884910ea213c3cf88471f5a211429983e90a7a03ec89880cf01a2025c04c87790efa1e3488480bd0206024c40d92050bea0d1a992c09726492fee30f93e916e6187c5fd89fca71f1b5435486b70e464b043058195271e10425fdc61f28b24b1442188230276151c0b08bfb28ae2d3aa2cc45908aa2ff2a2bc6d50522150426a80df108e3eb440984dd08f2187c299833706762d9402e80fb019a3e7c90986b706920d3c1b592c1073e05b41bb84cb01e23bea5fdc0df17f62da4a2ac8291dda43944328bfc977f20a47768bc521ca2efaa29c10901be)) (q (ReplayFast.packedGroup 6 0x14fc881525f8a7e138492f50e3839e438aa6dc30502b63db2a6cc6d529af1514077925ea9ab142428184ca9fe3134c7f854d39a9a07e470654d1a6a21532a67c2d90579306e1778c1a8c4318ac31054cd9e163e4a441c37906a2220a15fc69f258a3bcc960801f057d532e7c78ad8a9934cf424e906ea98f13548bf45b382ca16cc3c454c58a623f12a61c65120854266220865121315306071805d09ae0a1c989d31301fd3f8e17a918b1fc552fe3b58b16a97b226475a8066a97702a483c54b982ba296aa5bc1ab1c7520b68ff882ca96b156472754b3918a154aa58c05321bd52be17a82849edf52647b754ad85ea208c1438fe29f2b48947ca54a5888a52928c5cf7310521944222918aa957137477a54a98eea2c22a52c2f702812d3621b86150df6500c3288749a086222a0a0c6510e92026c0a04b418df60b341788fd0964f02a48c14a67961627a4a5287750ed619c4807864109be14a42ad843124a22c34a5494a7161214a42ad8431168252ac59390bd14ce037c04d81430ec61d245a654ab850e0cbc3fb8f730ec62d3432886cb0e8d52a658494a929561d8c5a654ab85ea0bdc59390bd14cd52a626f900f0a522c3433886410ab610c4a53c6151d0d3f467e88744a94b42fc58a54a38616433a84ec0ef0daa42727c5c4d71f15431604d843f06f2037c8628fc6a137468c8ad4f1382da05ac0e949038b46240a572cf132135152e04d854b287a2b92a50ce391bce06ac6ff4357819a04ba013c02706ad3ffe00a801f01e6497a6fbc0611ffd37d66fa8dfb054237daa4fc50b02694fc601780daa55b01b467d526f89aa44a607193f08cbb14ac32e50e582b60c2c7dc4faf889e44a2571c09b15c64c5a788d26f160d3aae06691429b633ebc8a146858b2e1a1431e4d8189c2156a42ec0f719d91cde39b885c909b07d476841918c16526a01ec5af007a064241fcae714a51efe3df91da900f00cc89248058d9e092239cc5730d851cde3e2884c86b7168474892ac86b3526c0fa8d971a6207e46c9835b06b200e4959435983ea07f46d181f91b2616847488d8100521ce4320864306b236c46d384830a5e02445c943598ae619c4788915b0d8606a401c80310bd212046d38ce91b56161c1cc83590abb201c2ae448b9d22122a1adcd3103f2364c0fa85a11d2204c439b86410c8615cc2fc8daf06b6122e8ad86c321ca122c8d1435b9a6207e46c981f5256636c469881f91b2607d42d08e910ce2360400280390062369c674809128b602cc1ad8d671b522014a2b868f107e10547558daa8e6f34c40fe87371b4552761c88068a93734c46d682011b2d45ae8b58fc6a43720a490d504f8daa413aa4cc2f728551d263dc88a30f6a20bc04d86510e91525e44d87b10e0a12947ab54959b2a364c0d68ce8a9270bdca158fe2a92302a45cf548f893a03fa4fcc05713f1523684a8130a91749d424b5489a0e2132aa43c2f7244a0b347ca548582120b343db5483812218741fb548186f210fc20e547f8e0a1d1294cc3d32531426684c8808a8fb46d4463547b8a2e146c5d554798236144a7f4cfe901f151de1a7839ea8eb01a468454738a4a117420554718bda374aa37c6d11e754e9e21c93a6a6ef0d449bb546d9e76218a989cfad26251e763ce87fea75304247b25285a6ca10a280bc4e3202d43e629993a89c4314c431c90f89ba7138c1e64d218a664a123e6c53326d610422e6c17102da09da1abc58706ad01e6150869700f21f34357425f84be374c0da8d2084bf05cc0dd8d208323064412f85cc99ff38841cc8cfea8d7165c31d534b8a8214cc9a55469863e02a43ac850d0a2210bc2638158a8cf47d437b5001a002153a79fc8550bfe3cfc0f9546588e23e64239546394fa0b34536546182e205bc163545f88fa092a86ac10f21a90e761f98673073951763a9823082670454099545b9a6202b467454598a424a62a2bc07d021e02aaa2ad4551b2537561008dd4a6db15849b654559b2e07e4698545382da05bc1185451819a135c8a145b78b6e454476d944f89ba0dca958c021023a4ac20a2c379087e026c0a25445888a2b8aa20c651088a1bec836886f208720a47b99043094e1d02a1dc2910daa09eaa0dc4d504f14d162929344a80b4fec44953ff8616056c19f53f39d9646a2154c70502120bf415442df82360b7a9f6c19516924ffc0ec535fa71a0cb288ac49d22291ac69af86b0a69f0a4c9a753eba0fa15fa16fc31305bd4fa622e93cca77705747b34f778a3613549c68f76a13343d442148618fee21843d78f73093a42629d2c0ef18454e0618982c0a6ff0c649d24fa3850e3e8a606cc0d244a210a93fc0c301b51a6634c8758a47f0bdca158f949fab49fc3bc4df189a60de46f84f2b8a463ad49704db7886a46a47ea8842901b0d0c4064d9da6fe48fc9c08db6901716444054c1198221d626cdc1f50c7d202e2418f2b10161aca3c1c4830f063caa153cd3d1b7e0a6c1538d9a9a7b0a6c1508d9c809f16ec02781a7009a132a69cc00f000e019a69acd391a7a08240ff8d349eef0a1c7bb5143850e450a7e3c4d71f8d4ea617191aea2db0c2c8b653a581de02a49c7c10f02b14bd61f4848106a24bd467647dd8d961f729b8d36521be11d29b2c4e309c211d29aac00726a9412e181904aa6c7194487a535580fe507a8a5c3d3086a) (q (ReplayFast.packedGroup 6 0x2d0c00a801b0156135449e84430aea15bc59c866f040a187c47488e327a619444218ff91ee6332c5a1861f11d219442998115088600341a6847b003e006c00a91030a2622ac37c92051ad623249c888d2840b15d45a38b430ade2ce43378533022a005400d80ab127a00341a6847b0ace3484653809b15c2325c48991030a2618f46b68191056635a4102818b1ac9329e22188e911c623243288ff9194e481488188e69ad7194436587409a7b151c079893d072211cc45983910886003400a805d28e934d62218349214234d259cc467167134d64048983239225ea5a3c0f312592d0629592129183079418a87170af2007c5a0443b917e10ec45888c110863dcc9274b438e2e150c1a6847b022a2d1a570c0df0136110c57093409683092416349b7929619444ad49ab8e0a0bc44d1c6511fa126668d390ed22010e762208809108e204c42287f50a2e134c1bc83d306a20e7487448ef850e3f1a45dc09502a11026077938e81e703cc2048934916b017402d88ee88131d9420448ab80b2239a2eac4cd0ba9229e45f805d134918066df8d3d1b69172e04d87050b95102649e80f3114e256c2048601128d172e22285ca8c03110c28d91370c96234449a830912491026453894712b6254c49e80f30692003400f91c901b6102445a88bb099a145c30091271155102626a801f001a0d248e480db127a110c38280f31332262c89388df02120bf49ad80df01364c9c82b85cb108610224ccc4d50a2e180449a912711a123d608492bc91e7210c95a451d8a42147447948e5a43e34d2470d4d31bc5230e1a6847b024a3c22325c64b1ff522f61a4800d003e006c00a88df23922392453c0f30eea24d2250c0df0941172e3dc88a30f6a20bc32882fd0b961072079c0f3115d229617894e8887747042a888b70862110459c88bc883311a459c44098692472420489af083226aa204c3492392102220cc9991685102649e801b002a110c04d854b139602ac4048d6b1336119c4db40f3881224f420c843b12b60bc445380f302123d944a340f391ea0a2c14186ff059a3e8c07982f10682229447088c309aa4cf413c8f511086211c25586c90d8e1aa47b988131f5a3cf43a294e911b6194c4718ff1032a17a49cd48f585e20b3437f928306563d8c47087ff093a4fea453c419081224f421d88a712b503ce006801f0036005407988d30d8a2f22453c771290e238c3288b40887715e420482990aea106438f871d059a24f489185150a5214bc299923d087627144de89b31eee4cf421a8971109e53643cf84e329da269c9068f7d21fe03dc6f8443b881215e414c857508321c7c38e91230a5e14a429982cd0dfe0d24178843b136a26b47d1896929b2138c4ce8351063242f40958e7088770bc42bc82990aea1c7c38e91230a5e14a491e82cd0f424cf220cc93d08120a642ba857929ae497c38282f10876239c38e810f22461454294852f0a6648f44e189b913623a7c21a83d31086451c774882912de129c18c841901de42a221dd4d7087623423c5c29327ed10ee1a491c924be0bc449e876b247a1e2c451884f1ff653a421d88a712d2267427194d8914f0d248e48e9f29c6154a21dc34923921dac91e893d114e10ec2a948a787221dac49e8969087e44723c5c78b127a0d248e4925f05e2539c47a88a713363a7c4218f7329d21da44d148a7927a0bc421d911d114d3fc61bc843b1fe1229e1788705069247243b5923d0876154c4218f730e861b1c3a286530caa1294a748ffb108e204c1bc8341114e01747f8cff101fe0e7c2c3828b210544763b5800d002a0c64034805d29dd23d692f94e70692472449e876b247a0bc429c800d002a23cc4ce847706f244744b488f5063201a421f94ef9a361da423948f58ed60184a7588f4a23b038c88e8ffaa9cf0d248e4876b247a138ca6c894706924724178893d0ed2539c4508f8f1d3e154c22089b6a9cf3feca748b5ca4bf535c20488e9139a497c3b589c51d3e213c400879f29cd53b608782eb05da25c407794d902b2138c04a89a7118e23e4a75c2932139539e204876b138a043ca7382eb05da25c407794d902b2138c04a8c3d134d539e204832f05060a1c1458971213a23e2a6bc93d08120bbc0378eed0f72210c451948529ae539ca7489c51d3e26f2a74c7050ca21d12a73c06f1dda210ca4294d7247a251c74f85531372538e4cc89b6a9af24f4204895b00de1ee445182ef0e0a1d14328876b29ad53863b8894aa9af1dc44e35485869247244a9525f869226f48e489cc91e70d244e191c91369102647984092023037c17794848813102446840f3801a007c00d801501e6497c80888d31eee2382808c2cd05de04247a38f65050e25a2479c75b12a51026368893d001a00543b194e1081248644e1896f29ae138c0348761134a110c02e84731a111026a7087630532251c80882cd11e6147c37f8e9f108a3d64394860b29c21d8c368800d002a1d84a7194d709c601a42398409188a342479b805d134510261a4834d0a661022a71cf3716b9404614186d1063e15e400f824b20222492a70c76329c248644a948f3a9c61b443ad8763137226d491e82cd1eee4cf44b3884f29ae200437a909d11e653961458330a9c71d8c36884dd29ae0d248e48953124a53867bb894691ff14fc294811511fd537e36a925ea9bb) (ReplayFast.packedGroup 6 0x260a459c98505e614fc23d871f249e22847a48529245a040c81c48b189c214fc3688ffe883308143b182050a7e24f445888b329ba22fc14388a9218a271c20c89a49167440c4e648b192b6493c4508f4905e6039c49e809b0285081610289468877081421d89468adf02446b1443b82ba10ec2b7876312b515be39e876b09c2536449e85750ade5384338866f116225bc45488be9163003400a94411166403c0348651088a0d246e48cf3116a22c445b82f50732462c7f948b580ba22a44b148b391722594454c2871fc510ee21d87750ee21384a6c80f3127a15d42b7856712ea25844c7844502ba1dac4c988ff0df21c5c4ca866f1ad6194444f8875240a2c2469089890c7618546e7443b840a26340ad820501e625f43b289c5127a22a421d8651116522a63b285750ade1dcc337443b860a046c0aa80951ece1d944e2843b122a22a4459c773137d22a61a6847b088a43d443792051ab2270c92389ac887715bc00a904b16864a921a9c519288d0d060dc8cf685b7134c880882911e5081610280f3127a006c00a82db01560d041a9843b0ec2191c49e8443083e237447388e90df61c0a21dc4430876239c3b089cd0ee6264c17b8a22887710ec454876111d122a6459851b08862a0456c88450fea22a2459c761136522a61759299115222cc1798c970ec224749c88970916725d45849267132922a63b28233130a079448e443b8a3622a4221843b14462b6417582f7108a1fd445988b5046607943b98974916b4a643b98b089167110c51182f70ee6262221dc5750ace237446b843b1192190c30e80911a5922a6221809b11ba235c47387610a3223a437d87030c8e10ec4649299103e22443b9916311b11c0e28c83d32372410c3a08843093a153221dc1e5001a007c00d8015272208cc46982eb21e622847c790a086a71da41a0c93d0886151c1a4834b08e20d0438f843b0136237447188bd0eb60e7440488e911b6212432884e3078a21d41a9443b8682151c2388015003602ac49e844301e615d42b78c9908761d6c3378d7f0ca2440c4c2443ba20626021a0c43b0a8e11c400a801b015624f422180f30aea159c31d83410e061b4438b88a91afa22cc47189af0a32217a459c4431166288c20f82eb264522ce46e861511cd22a6221809b11ba238c47394310c8e3fe483647038a8e1dda21dc54708e2005400d80ab127a1db43b2843b0136237447188e91672239a21dc4431ae90d062b385750c7625e44c188d71302026c30a8d7c85b7081449e843b1166046c46083410ee61c0c388811b060a0b6c16182c10af2007c12486d501de3f641488fe08e07110c4e689b1138e0f4c28c865123763fe46ac86f922662c5a1a0c205116610ec2a283412206264a1a0c205116615148818205118222cc21d893d0886151c1a089cd115226c41e985190aa2210c422884f10523dcc3fa88010eee19c445a896f0d960bd47b88747050a1c04381865511ee0c4c2f48e512106161c2c183f2918322cc21d893d0886151c1a4834b0da21d843ad8fa108e2271c4d888bf0c8e13544cc8ff90d0226942e384e3078922ce079843b13061da42a380f3069200341a5801508e2230221dc54701e60d24006834b002a10ec23888b3118334f44bb84e3078e0f142f6806691671c7c2b38575087618ec2a38471127a110c4598f671b9648d447c87770236230247cc2d71b861c8482586ef1b9922ce0ad88b30876146c49e8989131e2ce48a5899501221c5c18f93da91671c7c21d8547127a110c19190a1108a21243fa8f5910ea22cc99c87770da23e84933864720da245a459c71f135e1ddc3688fa124ce191c902891088771dcc49a871f127a03cc3b988b30a36110c3b08551108620a445a88471f5a3dcc1a4834b12ba10ec26a890712e2038c1438faf1f8e03fc47c89a700a617a45a3c4e30795241e221851b0aa221143fa9299109e1e7c4218f7310520d241a5856f002a1bec9279043120e191c0f28313046608bc04a81a7239e17a44b184e30796014c05d495d9366493c4b248b5927a110c2a3800d0af2159c00a94d91fb2137427186c3012a11b403490251a1222d445c91cf116d22ce4bc89751a6a210c4238f7310263eb45a3897b099a329c4ae94d909c622cc4bb805d26ed329e9278c978ec226125a3c34909ba14bca6c88b32426257426a8eaa96870a540d34b398a3232ca455c86f24090816457893d08862d1c1a484d5040a22ac2998b4322461be459c84dd1f222d04a6c80cd194e154c4218c971ee6269c4b18f71130d329e16c94da992f211c7d68f8b01c6249259cc205168e135449e8443126e2ce47ec80950aa6213c3cf8c3c967324f41bc8b47040a14e4a1f8b430a6613545708925108e3eb442180e31f8e2ce4143847713152ce607182870db61b2c4ca4ae182360b640ad813491572d1c10284e316725364570834d08f6491c26a893d088615d42b385331686056c2a9884710923eb443a8c97286a22aa64bc53306920d3406684110c16325c65386510cfd329e5ae9143131d325e4b8914313292b861028b39069a11ec5a392470aea159c2998d21115718f49154205802a006c055893d168e00345a1820500d222ac26a8ca701362b8464b8cdd0c8e440c02e88b5134a269c28d890d2662258a653c8db1227017467448ab968e187c4684205968e))))) (q (q (q (ReplayFast.packedGroup 6 0xb02784c45701753ba6286850f22653b6e43786829d6719dc72248c18ca22302758d22515653aae912884327a6127c24e8fda8d630bc416686b08f431e8483249bd89fa143420549bb937a26ec0104e71885e03ca71ec467261138eea6588929c6f110487a4e298c4e07a410a4e1f8da21d6270ec42f098e425a70ac45924090cae17a84d506563e8c273938c9c273dac12c8095031a08b2358c6fb0a3613547a8933d04f2210c42286c70d923dcc7ac87452806162c2f886b09c173dc41438f449c130a2c02d8e01865a3d8c3fd84ab093a402240cc21904224dcc96744eba19213ac40c481d8ca21bec290861507a6410c40e888b261937be17e94e892d3468c4b492af093137ae0b781711e4137a62bb85691e3d378e2a28249048a500435294789bb305bc8b0821111f937560dc81b100623c626e8c4472379373e26a900083ef38446f381f71c8537368af802f25f633ea25ac4b3096a17126e5c4fb09fe021a65dce131aa607f47224cb19c82353c0fe8e0e8b77071c2dd93749787196c1174ab986960d3421380f2952338cc6a482091c792a165e18a8515220bec55c465b8cc603cc32d45398a724952649ccbb192607f46584db384820a0208cd0fb023134fe6d98dde9a6f3abc56b42079b264e5469841fba1363e420fcc1f903f6081c6ea41fb9a6e07ec69f4dc9838e3bfa6d9d21d1c11366619d8dac9aff045416148c588b2231474b4d6d88b24d4474b4d6988b21a0a34dc7130d361d626b2c5190c95358e437867e95ef0af479a82c2944714c49e5460188b2113c57b42a78c020a9c511829d1b31358629584dd1f21350e31c853127a106de71d81b71bd1216e2c5885a9a7b146c3bc844d221534ee17d917e9a6b3a5406f90769a5f1c5c16341f99bd638540fc8d549a5b0cb43fb87ff19ef3dcc7c794c885630ac496c420199ee34b46ec82011a7534b610381fb1a8533de6b08def03f2387a679c1271d39337629a8eb899a703bc18c90fc999712ec3018faa92bb135c4098fad21660e7a2e7c31712b9095633985ce84a709541298e2899671ad43534ca78c72260264cc5991db6513c2654c978a563f12623c4dd0995303637d8f6a84d709ac2654bbb8a62102a5a1c5a1041e3a42524c5ab13f1288e1538db293e705b40b7822e938f11349f9916e851f0a3c96149c582124dba4e1cecb0e4526fe794933514d926de2bf81a1258126ce17782f3178d196632c8640936311fca2f49afa45203ca4d6c61524961de24cad22120dd263e18990fc8f231c14178832b1ec644543ff407380e61e424c6c3b721012616668872119a5260e2c98178839b07340c4498180664e7a4bec39100d925e62cb868f0bdd25de02180668963142c27c8136895f12bc25849718a66103a4b7c52b081d25ae4b5896f1a7e07fc6a5496f84120804705496b9aaa38540fe8e4692d33c0c9bd8f908f9f115422c8c488bef11e495442b79812210a0f1c45108b2311a03ac5f700ea476c3e781e2856b0adc15a49658eee1bac39d49639a5e353a4b0cd491bbe07e4704495d823644e249ec095271d218617b8860901700ac405491d862e3aca48bc2ef1819245626b9048916f148445b443b89ae10ea488c5191f5d152e21f854a920f136479545d58a321752474c47f11d1239e00d88e68d0b08344f9451d8a321472304c5f90d0902160428608911314ac44448778ee621da2afd4530abd21a626b8868834b17340d244ed8a7613b2296c52d21a523fe27e939891f313548a248f3800a4b9a476c52127b11f7607387dc88f711ec91648e9897a4962473c0192269238e269906091af13547f648d385ce400a464c2f7177523063a08fc929011e0ea3e884a8b1f042428d82cd272514560d0827e87db1c6447643c38a6614bc1ba41ab8a564d4a011c3390f0614541718333117223040f985ff1b2a364c01181b9035206b40d58d011c7a3524019806d0b1e081c71b8391078605e41f690548f0714540d482e3030506ce2c88782836306c47588df9036306c468081b51c7506c60d981b11a1506e60dc88c91bbe06cc6f441b99ba237e40dc8e00919306bca5b48c182de03a445c91fd002a029408c41538a8a144c25e81528e73158c39c48bfa36229242288a38917305bc003801b00fe04620c1c1850306158c00381f28a2b22e418580e9294601fc17180a523fa0a5428a81d30062076228ac2e310aa0c2ca51807f194a22e445f82e510aa02a403f8ca5052a15142f4909d0bda1d940878e9d097a144c28a85331dd623045cc8b55172a2e145cb8b9b16ce1bfc17d8e1c918311cc4608b1716262c6458a8b39161d23060488d50917f15140878e9d0a5222f625e851291730b8ca51807f061602a4652822510aa1514893810f1d3a12f426485130eb214cc3b98ad315aa2b3456b9441159522de21c9298916b36bc6d686731b5522ce33694688d330c7c33680a928d21d2c34c48b188823fe4a17443b887e431a20cc30d12d1081602e893681e703cc21d88d081e703cc49a8775040903ce07988b112b503ce102853f01e622cc20c892d0ee2440c4e344198df60bdc39e82050832537c06e893d0136050c3dc88a30e8a1dc44db48b3a94a24f220cc205127a003400f801b002a10643b8896b116252944b84141888a0502458c76304091066102843b01e6106445888b30ed6) (ReplayFast.packedGroup 6 0x53ac5eb4bff82ba14a4a17945324a20cc43fd87fd1f5a1e6c7b18bff00ba3f1c05d88bb81ba22ea7b1c3310ff63eb43fb8f7305e21c147fd8f630956127407f8fbb253d514e60587051f463eec5f1542f9152514c3fb832d05d60bc4a1754539ee6462c45282eb285f4e945e34c8ba47e09b43b882c918321d8c64593fb8e0a4fce7d18fbb16b948fe3b1826d27e64fec91f8bb8a84b0174678523f85ba48fc53e541387b6406c20592a926da19642cf90e90bf2500625c905ea47f52fc16480df05ee48fca5287b7065a191c27484f10fee1fe477687f527ca49e404a8b9927d22e8a9fdcbb927ef0b245b8884114f94fce3b88bb484db1dac506426b84da09aa2b7c4510c3215ba81ec10905fa14ec37d82c9201a48943d8888b103640f4a0153eba2c63f7c9ac53db9c9e41a66a680b31a0939ee7dd8bc69c6f3d648b14d6f8a422e4a693c0b31a4d351671b81d49a4b14a40ae90690ab5344e6898d4501623492689c0ad016635ba138cd131cf509be1378270a7b30034a0f53cb8a6a044428953bda4fe132a9d1c0c904894d0e9a18f3e9cf739ec68a83991ce94e6680386a71d494e560188f16a60714cc98150a986960d348545393898e171258fc00f163d10862108084967b14d459e52e3a472473497150338a6640ca9c6c53526f34de40975341821e48e26fdc02f268106b60d68dfaa6f304dc08781609bc3378468181bb1c894dde26493bc804f0e640135375872211d2447c041111d06b60d68de09e3713f478d50b189fa42c2882c4ff22094dce01a812ea6df14cc7e241e388ae078a68bc321046d344e68b8e770736344a68bc393072a345a15fc171057d311e23c8c46835b06b46814d719ae2352a9adcbc515354d4e2a29488a6a341c40a85349a0e20562126c2bb0d4a093213ec88504f94c9e01c84109e2b02ac9938f14a3a340848e85341a042019a99ac11101b54c9e02380aaa64705340b0455d872211ba1b8c39106e1009e2ae8026a61b0ed478152f59aba469a138c27109951f3e22787cea23b07d49594c41872211b260dca09050e2d6a482d4cf022a44cc38c919912093006087869897eb037c599c10922392ba63bc8b3300dd2b9e290940293bf2a6430a8aa280c301845738ae905e2296402d89de95d32d345464ae795d22752030cbf515ce300417b806113bd2fd65748a3305fa286a550caa117ea306c6204abda5ea30bc1778c0695432a8455e82f115252fd617b82fd17e94c2617e82f717ed4bd617b82fd17d94b9e084930ea5b3137485952b58c2e187463552afa45e100c32252a98aca15cc31e52998c0e1c7292fc1f508222154a4d52598e0a14e444d8deea4ab4894445508d80ba135c4098fad2119491e2cf8407248d1b7e9b9909a882707d420945158dbe1452925d24b0c2e1864616524b987e187461544139c0e45849b98412a48f3c2c31f523d80b62b12851c2ff214548d682d8b70a45b18545bb4ae980ba016c5744bbf977e2fba0f6ced503d942368468f8aa4573dcc6b55229887a13ae26b86cb09d5207621b881c89d719441bc84eaa4431b6411f9012a43f2c9458a4157861645b40548156a43b2d4417d8b62a4231854516520d8eba2cc2901c885254d35c668180ad1ae138de10f81f8931f046c4c747c98ca238da2d9c5b30f91476e0cc8bc2a3af0a0c13b41ed83da0b0a8e7c095230547062ac8d08969b017402f89e28b1f0bbc2c74703886a1c0a3c1c4550f0523fe2908b4c836718c447f402b805606ca6ecc16b1bb146f627c949ea2cf08848b34a6186962982163c717058d32ce3678cb291cf003c47345b78ac216da8ddc39125e93f8e7f1941298231b44608499989a62662245c5a5091546e617e949684ab16b412a4d67a8b6359a4efca2905de277a8d8c11f07be3f028a9c05b1a11452e18d901ea28f101c9175145a0e243b212fc25f1a1144e636e88b2a26b108c265512da9961ffa219c3d3086529862b3857914c1449e7bc87589ce30d2c1a68e70a23b0bbc3db511586ba10320cdc0f1033609f2885d05b16d942162279446886710cc842510385e62faa7b2cf652861382e17a8e0aa20311e4a5e4fbd88ae3ef287fc05b051603fa876c11b0626518487e50e99daa4faa84ec467213941f63698fab1daa41f2869cfc50e363b547d593a2a1a30bd486850c78daa13741499466a16711e49b98f0ca15310a40794f458c2a3d1284ec5e72691426e785863c9f2b191c91f484185ee3e52223c4471081400617a900094c3196c1a68a6101e54206a758ad09be3120c6f847898bce138c77e46538ca619543c44b378d5250923c2c7850ca62cda83bc5bf1db1418e9bc8b64a0c30bc49cb432b850e0caa82ac4570fd5412e2ac8e589ac71114328918b1ac5412622e905ea07f53ac52d5009a0c61a0a801c28b158140061788b4e9fe7046c189912c9fe3480c74f4fe382da05ac0e84fe18c6e475a7e4c45d2035371e75482489b831b7418e92109b07360c6e084831b8d3e467c88fa09f5f0c7c11a4f91862e132484b42c7862e046c16341b59b2a36ac0da8ce89f0f038c8a94f5b9eb64cf27b2c66d01e63e1a7a8ca9505da2a1a07acf8b08ae03d27a2c44d0cfd1e9e14387a7228510fe02e843f01753cd617a94c09e5719fc437887110523d6481f841a9e530f4497c4f21a52611c278fc50d0a1e)) (q (ReplayFast.packedGroup 6 0x21bc43888291ee63d643a09403094e139428f8417186105165198da102892bce6218aa3028230da0a2ca3314361c140a24269a44a28b4445929e836b1d8c0da821384da1dc43ba8b7e836b2f140da810f02ba14a4098877504264eec14b826d05ba1dc43b586f304d219045a1923f03aa359c1148daf14562e0a134c31305ba2c24087815d0a5204c461190cf234a02a404f80f320e200d46a288b484272f140da815d0de61dac3ba826d05d2084c1078b8315e609a49d24af39ace0a5c0ea8227243a3692109cbc5036a05743798213274a03bc0a8822b1169084e3ba8bc5036a0574379810f0a521dac29f847b05d20a5c8d2821302f6057408c88b50456359a109c21303aa086c10e90ce836b1dac0da4a2f8a161fc2515c65116f106d651782dd178a1dd4379826d036a15645c18f2f1456083c9ed832104d309a41498af294572e0c7978d6305262b1c9ed8c2504d233ec431840d1456016c68486791a15358e19093da836b28bc16e8bc50eea1bcc13681b5041e312c1498b831e5e36941348af399f62b1a0dac26d0eea2f143798a2f05ba14a46c08c4b052606d24f2ca5523c22b720dacd67116a08a421281b515da279452a8add0b962bca625c32111923692517c26d0eea2f143b886ef0a520b2451785590246049c7d490c50c1619046be8b8318960a4c4ff8a6f1ac630dc578844522a5358e5bc809b16f62de428f8651088a3caa625cc4b1ac62de2862c7750ee209b4517855917ab2c245ea8c24989729bc17f8b50984b39846aa80b31a1928be2948d81145e1904807845d189528be2948b091b0236b49258617154630945184a2ba42228c20a2c9d5145628bc0a2809b095623020a2ca1b13aa04244ea8a2b145e19440a24c25a01e117461290c5186d49b623c90b30c4e1c742034bc5a4da2f128eec44516f12f5630b8b80919323248ee8bd495072a0c621526d9a0249b40598d48989729bc5ba8b79218a27fa36fc4790dbd2f162948c4b1b012af655e8a99103a2a6a55ecabd103a2f12541d309154523264648a829b43286c17e89d4989710c46d0411981d204622e5c5cb16892a0e6258a82a60b3f842bf817d266d1ede30b93590f6e13a49824d7d8a7e0f6c7e486590bf25004785488d8df60bdc06f87b7065a13a4446461388ee147c81e426d8c2614a4136877105921d8c5db8d7d02ba043c6c08a0f08624e745b993ab0ff21fec7ac8fad0ef22e6c8078fbb171e04c4a288b60a757283c198832d050e0bac9d28b60a73b283c0ae82c905ba3d9c58c8b6101c60a1c19887f90ff61fd47ac8fad26723f1c5cd900f171d35f630987710ec62edc294826d0e3e14fc1648a7f27562dcc08a82dd273a2c642ac8617141e4fcc80d8ba5088a026c684805d00b62e3c56b8f5328e20d7c25c83872136103c6be83df01554fce58c8bb7173619042b753aba7562cca9cec26d0ec6184c3b88529022a0b749ce900f247e2e3c5d28a0f205e10ea9cecbb71632185c38f8b9b0c8234ce0488d32a0370454294853f08ba0f6c80d840b0cb20d242bb9412a47f11746c046138c260b7413687710df614a4164923f02ba3604218918399163d9c7c08925160a248418991830c2e3ee404a80a916b22d5c28f86511e554bc6328844524094a7e30a8ae6a47f0b243b8826d0c260b744d1871f09c214a462c899505ee296c4e78617247e4d149288641284a29c291fc8cd11a20b7452d81150a5214fc2ac94130c8215bc539499585ba045437d85290e3e14fc164832d1fa21fdc3fc86471dda3dcc7ac899514b62344466916314e61174a094995a0de12ac38f8995028613a404a940327d22c9262cc6fb18b20bdc52d8a750c2e1944222920510de21c44148f731eb21d04a0184a72739316637d832d1fa21fdc3fc86511dda3d6453a8b0f140a403430b84e92805268e37d8a7b162a0bdc1968fd10fee1fe43238eed1ee63d64837916309562e5c0a1809501364fa45d0461384da184c62c82c91345400605490ce9fab15ac2b6871c9347057427089a3268a40047848f811f763f545aa500185d64e9480049a38df648fc1788f811f76268c5ab523f93fa2da44548fbb169d23fe5aa88ff16ad184e62c826d09c20b2430991cfa4ae3d8c9a28f09290e3f545394fdf9fbe1de2784cb67065a18543fc8f5915cd184e92b8c5904da1bec16485591ec6184ca4389cf065a3f443fc87fd0c8e3d643cd916f14e64ec49f48a71012a01747844613a4ae1bec4fe8a6d1256249c06f832d1fa21edc3fb87f90c9219342748105020e3dcc7ac906f28061b1c309867513f234227b1d2570df639ec4d1948714e939ee53694a516d1316613687710df60b2462c8c8ba7e6282a62cc26d0ee229eca438b6e97ff282c53d8b4516dd2bd618a8d2e84db1dac1368771247e2bd45da876302ba3d9c5ff8c4d850e2d7a5ffc52902ba360421882dd297e3d9c16483310ff61ff47d6879b189a2fac0718fc718b2403c5ff8c6c989b1fdc294815d1b0210c416e8c5f1ece460c04a80a926c6313479a8be298bf360421894bf201e49448e787fd0f361fdc9b192f118bd2ffe04891cf01712bd691f826d19161d8c294815d1b0210c457a8bb897af07d41744af5821e057429482c9285e514c9288bff050e0a2c73d82f10e0a0cb43fb87fb1ee63eb43a184ab15ea40bc7c54af595ea) (q (ReplayFast.packedGroup 6 0x516983813b094248940a24123908223fc29082c90e9218543ba826d082e4c1c3948893104a222c7768451041e14a438f84e101ee226475a80df0276049429f8123024e11ec48392151f520d3c1d586ef0dc20fcc62384f107a6403409e82eb11924d6c04a85cd0b86221220bc749108223fc30a88990eea1c7c3b884e1024a09b4294853f022a0b748598417161123fe092826d0eea2dda44cc20f024a1dc4420871f04da1dd4164888d16ee2dfc30a889905ba2c243208417882e34ca44cd30717061ca4445922516c5105e13687751612190444c420f8ec6083c13687750e9229bc3ba88410a5203dc092826d02ba105c9288b8316ee20745bc47498eea1dc41368b7e841f1d8c4208125111a1dc413685290eea03dc1648a6f16ee057420b8d8124a210c45bf8615041e2c2416e930717062de43948a2b0e91223628f8d6e824b210438f85290eea03dc29f888d0ec613844bc84791d6a222447f8069214a004c00a804309ca3eac37086d50d9e0f747d481250bee332c83e92991a2d25e63b180f7111a1dc4136877516f61dd4136884114de14a423b851f16fe2e0c4bc8c3116c6117481e497985921dd413688410e3e0b7480d820f161123fe75d8127201d22662ac856e90831dac420426991ea3bbc134488d8a520574807841690831dd41368b808f3b1d8c5db426d8ec609b2275c4e500d109b613682c90f3a13ac5078a7f17ea2dca275c77109d61c7c16e88410c8209b44468bb716322e6c5928d32911b0b743b884eb0e3e09b42ac93f3108309b450784eb0e3e0b743b8901b10821e7413680f700a60b2453f8b19174a037c30b8445013609a43ca87971dda43ac7ac8b4b09d21ca23cec84109d61e7407b852902ba105c807826d05922dcc5cd8fdf275521063b8826d176d1e76294826d0ee213ac0ae80f7082e403c1c882dd14ce1c7c6c084310c824ad474344eb84da1dac5dc426d8ed609b2155c70505550ca60f383e284db0ca4136879d09d627f4a4389ce89d71e743b8832904da0b24275884101ee014c37d82c909d60bc4700828b05063e8c27085290a7e29ac53d8a530daa3d8c8e7832d0ab23f443fc81950c8e3d64474929f113229cc9d883db07c113ae2708529059229b417b8b6f09d6473c4468f0907b6156481d479d865209b49fb4329865203dc294815d082e42fc928900f05921e747c090bd11fd1e7637d8c8a8653057429480f7082e42fc928826d05922834194942f28a50ca69fd8c1884db09b43b8832905ba26543ce826d0ee20ca416e82c913bd1e763b8826d06520b741648a7b0f3a25e480d864125b9265652d82f705ba0b244d1899518b1277e17b86fb26b21fdc7b9874309561edc4d149d59c6e1fe24bcc26d0ee20ca416e82c90f3a406c539479d98b229ea136c771065209b236fc66b232d09b616e94bf01ee014c1648a7d176a0bdca52826d1746406c5cc432985ba14a407b82c902ba105c26f90bf06520574294855b08621bec8c1432982ba03dc2948417217e4eec16e82c9176a0ca4309cc4d14190ca63098c5f0651184e17a8b5e89d739ec5b744e5808201147704417821e105c00a948c882f043ca468b1f000a004c01f935085132f2c1448aea87c342b4205426d88a20244196879d017909a62228f4c8427436c43741b5821249620a2cbf917da2efc8218bee81ef084c3b58763028a049c091815d0aae15643ba81b504da1dc416484170c260b7413485290a7e0f848598fa90dd613946218c2f0c2a114407b44e597023ea435484e524fa13ac91680f689d7114422b8c1e89cb277c27543e184d22e0c2728f2f17020a0c9838b770c2a1144573888b1ee61d1483786470d8a03dc95c940b0dee51ac1f08f0b0972109a07bcd2301ee3642134ca1b146609a45184613882e1dd43b881450ab209b43208b090ade2dda20bc41705ba1dd43b88145024e048c0ae85570ab214a4136853f13fe2a0c1ed8fc90816184c7d486b724d9184e5c08b8316c629bc3098b7a89d71c9444584eb153648945f744eb9dda3092272cb831e5e30c457944178eea1dc40a281230aae1564294826d059235f429f84170dbe2f5220bcb091702083e5c191dd082d05163b1877504da1dc45bf826d0eea051410784e5217a0b2417382dd17022e0c90e8b77253e222c7b990f316a1139613687750ee22dfc1368775041e14a43b8853f09d60b846c08b83170210c42aa8b2709c913ae3ba876b05d1083e3ba826d0ee22dfc3b184eb028a1dd4294826d154a49443ba82e704da2e041368775170609b43ba8abd245a1dd417387710daa14a46c0855505ba06d4141826d059236b410792cd1ace3cbc6d28227274225e437b8dd50d52295456e92550e4909a613489d4957b0b746254aa585ce0b7454149df957a277c30a8141184d12869838c2f154a2fe461c852102121282541cb83170230c44ff44eb8ed61dd43b8826d028a1904584924b1b5905163ba826d0ee21d8c3b58bc516fe0b7427093450a523604218900f028a3eec5c08b83260e27fc5bc8b7509d62d420a2c2dd170605145418af2828b0514618d30714563cbc3a288a11e92309454d8b4517dd30965b188f514dd2f163ba826d0ee22dfc3b587750ee209b43b185291b0210c427093450a7e2e0c5c084e59612185c17481150592105c36f8dac882f1bec30b8a2b240a) (ReplayFast.packedGroup 6 0x12cc942460185ae0b8c18081151cda1dcc19fc1e50e36466410a8905042205f431d429f853e36da16bc775144e0cfc5ad833f0c021dcc16b8a6a8c9f033484642d796ba3aac16b8b4e8c030cfc3b28b608aa30344067877c867f0cfc5d88a27067e154453c86fb05c6442c18181e522f208e47094551867e0d4e3b28bb2867f289c1a9833f14f90d4e19f876506a6154451384d50a3637521a9c6010d96154408a82e328360bac1a94601867e1d9417181a327fe29fa2a8c33f05c6068c9ff89ce867f154419f87651d5e2ee22a8c33f0eca0b5c75789c516e50d4e89981e5219613f4997433f867e0d4c3b287ac867f1dcc1a9876505c6068c19f86012462193a19fc51b05c6068c299805924760cfc081850f05d63ab481c87f31dda210c4258551086211642058c8306ba315a1a9c7651cda1dcc45f8a4f14a20d4c51e4a4f8a36511c50747ada46a2ee2300c7ad0c0128a64e58b66944b28947cd4a2785c6068c9ff4a258c6244124e1c6151386469a510c53d25ce47da062c52301ee14fc06290b30429287e06184ca94330d2c1a483c49423018c95b411f823e3b5408e80210582090c0f643cf9422131c1c583ce94233b1c217850f269116c62339114895b16c425649d389c633da4e8c06d1b76474c89848bb8e2e047416141a38eda068a3d6ca09141e016417e864e8c03282402c860083471dcc0d1464f8a36180437f81091efe283a300c51b145228448428a1e866b3a6c89441a39e5e0a4414a81a3066a43e456a8ac513c22b0c3ba8ad10a361354300854d0eca210c7b98ffb15ad0cd60d18f2f052a2b5414a877515a20a4414a89e1158a2b0c4e28a5283470cd43ba8bb103460cd487c815b05220a0c50687ad17b6193c77747ad834643e419a8a0d12222e6219ac1a321f20cd43ba8baf02b61dd43b28b95176651041859001173d0cd60d190f902b60a44141833516ba22ec3d68b5491770a444fd47ad9966193e45d8e92866b068c87c83350c9e13547a687651a762bca327c3350eca0c2c0ad8a0f05f6369219ac51b052a0a447978ccb021e43e40ad8f2f144a287c3b28a29167245b451041a3867a1dd41488f2f0506068c5ae864f14162ebc28d83351cf62a4a327cabb190e306452782f9251649ba19ac9c514f5068e32783350eea0a4479782830eca27440d187ad17b62f9c5e38beb23f62a1a3d6c7ad156e305482d8c888f5b038c3d649d19496289c4ee8eab14a1193e19a82e31e5e068c3ba829105063db43b286f513a63bd40668be913a22d6c3278a6a93a3285c50c89d097d32fa46e68f4d8a364fba5f4c9fd17d228224e9c9d313f62d6c53580df0f59274e44689d327de37365d98b6d20b629e24e9ca0913a62fa64e78eab141d286650c8eab1421068e171923b022214442878505025e3cbc14885331ca2498c8de82951eda2fa49da86e90dea1bcc97986a71ffe08647f081a3000a37320d1c0db03463e6495647ad89aa016c3d68e969ca33e348b482449557113c5554e2d9ca20a6c7164f498a1e13fc2054a438806086208fc11f002e290a797c29105ad2416482932e9e133e6c482d41f006a084216bc30305ae07944824eef99662d72765c05b016d3a4e28c8e9291af4a2446b4e93889e3a4a073c0e705fe3ecc7db4e638036003c00380171cc539ee02d8e5c9cdb187c6904e63a6fa4ac272ec4d501be1eb48c34e3b89aa037ca07918698d731ac94f4e37a11a211a700c6a912fd37c62fc866e9bab29b45358aa514fd2aae22c8aaa9b8f4e0c2a74dc5960a243458c4da18d521c847e586f697f7017c5fd4d91a9aa1d62319c5310c65363e951855e9afb1ab48484d6f8bd60f2a6b1c30f26f935167fe8b78986b110c61a4d338de633ea08cc30b0231345e3398e6299ef1b4c8144ccb96de2b149f78b4e9967016c4624c9780a62312521c1eb15ed28ee23c8c96946f28dc2268a42946f28ec2208a36847b08f408b4c8ba456210a635c44d1c7523fe22788fe98bf066410f912698b310dca614825886e20924c6d2df1319313607b8dc4989742a48c94c3f88fe4f2a530c57d14c130ee3868cb2986315048694c25897641f2039c02900e521de3b88876983f00648d8455f9ce2157a147c307051d2f5607b927a978b03dc9384bbfa1e21bda5a5c0a901e643ea38dc71b21992c9e8b08c171c0d2bce4888c6a948710d45214add812a425a55ec95d108d28ae17b8a2a90c30bdc4304aa5a0ea3fea541c1dd0555299e04a8443163928ce4458cf7112528ae19688618fee21847768f7309d2139c91149f7a7861ffc19649df850e47e24eacd8f1cba120c73649a38a2e185c9e28e9e932b3d544e4497f8a363d6a483c51b120d25e6a258808920f50148c448ff8a320244a6848c980ba37c47c54899a06a3b2c81a844f108a1fd499c484188ee147c40d4409863a1022413c457276d008e10e8022904b024404d83d301724c643ca84e9208d1d2630a89f68c333f646e345c38122186405c882707ed105e02e8ac884db017498d420f89ae01742259026836b27548e3414592fe2322092cc43185a2fdc61f8c3b186e06d45514123808a3b7a07bc0f704da1dd44ff40f78ec61d24294877510821dc427080f711323ad410780df024a09b416488ff0a4218542288417260e1ca444588930f56048c0a2925125c212860668f8b16e9)))) (q (q (ReplayFast.packedGroup 6 0x289c4db82f7162652fc37d8eed0f721fdc451832f0e8a0a2c3238ac120be131c8834097949e289c4db8b13297e521c3b882f70e3e190404b93e50f6a1e6c549830d164a394a549cb2d1656112c9d74097962626dc5138771297e1c7c3208a4f290e025404b8abb0c8e1934216842b098e2a4c0d4835300b601b433a8d0c95271b541278ac1052606549048b2d1656215422586151c4a4cfc7024a4f944e26dc58994bf01be0bdc37d8a4f15262aac0a180951dba191c55dd49910de41b45864aab87061384a5f86fb0a5203dc77687b90fee228c19787450516191c56084271e7a17b428783c51da604da549cec3276202543238adb27c9293e51389b7294a2c3a513cb132972289c52d4a3d9c162c12513cb1301ee14a48c649c581d22d2c86749b796321d8c58949698a6a2b8247ac30105221c6c8788b4891e71ecc19848d1888244b419848bf8d521c84804483b850e0cba3f9c44309aa43d482247ef80ba50fc22a8abc8fd73c747968f268fc707bc8a247cf963a2b023d9c7f70ffe20a47c791d48f031bdc8fa8ac08c1f0eac1dd84ca8c03179472f8e670cea39a22f2c5e50cf219dc73545e59a2e39822afc1fd1b0e120c707447b87ba103a20bc1fd1c1907ee76881fa87ab13548ce436b89f64daa183c43718b21944437867a85c7002400f80c704f90b5e7fa842e833b176c0ce42bf882e2782147c5db282101ce3b68072848317940ed88f31645078e27390a283471f3c0f140eba6ba4f92039c1a300e60b5c171815f253501ce16b830900e603ac53e40738ee60b5c18480eb14f20b5c075830911a20b5c075830914f60b5c36a80730482068c23d876501d60c245558601057e294c23a83528483068c1718307067e173480f828f1e0e090495c82150432079c8b843538352016c30742bf8df6135428d854f109221d44228f590daa138c53986150e461aa4804407381d601cc16b830914f501ce16b80eb06122344075847b0eca135428d82d70a9e21147ac830906d629fc53b86fb0a36135417181a30a9e21147ac835308b238a4299884f0f3e211c7d6881310863dcc18385cd0daa0c246be80730fc60f6c53893b500ba2fec3f08a5308fa065480f8f0704fe0afc35284b70dee3f142e388330fd605ec950407394da233c46584591c520fa426a851b03ea29d484c92430ca202541e883d5213e4ed425586c90d8e157c41d905114a6016c07d807301790dae16b835305c638a40d1929b060e1b5418488890f021f841b5856d117e157a1a9c1a3060e17341a992648f0322241718e2903460c1c2e686d51f323aec78e86b701ae06943f08e6306a71be41a94601861229fa23dc2d701d60c244e74353860e14cc17181a303ca3ba49328215120a4ed43059287281103ae07586011761078e0f18c510896318a075c35305c60b5c18387730eca1e043008bb301d60cfc0d182e3060e1dcc36a87f30a5e137440c89691e06407c147869f246d03ae1a981a305c60b5c18387730b9a4a6c3b286d50f6615043f7852f06c603ac2ba83490c76485c090821503ca11ea075d2a701d63c7439592a306511fbe3d981a305c60b5c3008781060e1d943b9835317660cfc18386d50fde23d402d8ad091eb2ebc44686fb01be14f45b68109168a0bf49128fdb0f621ee43ca84a31036228c1e88745172a191c22880bb012a4a4a3d9c2e305ae18043c083070eca1dcc1a98bb3067e1eca3f7d01f051e1a7c79d472b9e3a480a1a9c2e31c5214cc0d182d7060e1dcc94d87650daa1e04300830906a61cac3f787f311120dac2af866b117e4b0414787e1043e4f6245fc88909ba1b5435b8f9f0dee04842f78a3b0d4a407a2afc0f30cde15b43f0436b8a66157c2a0836b069211ec090921686d722242e686d50fc21adc91b8f9f06d6035c6c7455f9112137436a80f30fc215b435b92371f3e1bdc1b580d70bde157c0ca8f070156079c11747f3975e0df61be805d17110df637d80df16da2d1417e92251fb61ee440887a31116127425388a301f61d145c48ba708ae0e7c1d1851f06f91fbe3f187b3975e1ecc5cf47e38daa0f6c9d88c791d86116c114822501d6102c13b82111de651b23d9c5cb16d91cae16b86010f020d4c0d182e3060e173436a811503ca3ba48bc9265286a3c2410a8211276a08fc0669107032a3c1c305803524fe4a941168647012a1ecc84a928d0dd6501c39547b39f320d742f686a92302014c37d80df0fde1c8c274813d0f661ee47d688a30fc51fbe44588931ee61eac3f1d09f093a03ea3f0c5cd136d1e0650486018f021f8430087e30ee61fbc28c913716e11fbe6348eab18091f8e16b82e30346272c94d47e18f021eb63b28bb8895b1b24256909e8f030b5c3b2851b05c6068c183929b0ee601643f987ad226e22fc5b7851b226e1bec8c388451eb2037c36a824f034607d41918b671256249c30a929f0e460b4c35487ef0fc21f8c47a805b28421e0471d8b6527c22daa47acac5051a3cec48a8b64917f0b8c16b83070ee60cfa3d6c1a305c60b5c3b2830725361dcc02c87f3067e2edc28d9187109221d44228f590fea210c77686d50a7a11645cd861516e61bfc08488f522de1c8c69a8ba50d5202543d683d110820fcca0e8bac8fe7146c507913713fa0cfe08a833e8f03016c6598e3b0132025c06880cf0f011eb694986471b42) (ReplayFast.packedGroup 6 0x42a455c876b0cc6089431d821592d6085404b47cf81e60d241a694728f030b447c0427985ce254a12bc0f3042f117c3318ab882d3143c27f84650815055e10b88e5012f025c0b48157163209e4191875b05d1025e0ab8b190f02025c0b482e1162e146c38b86d104ae296a3c0c9e902d20b8458b82d916120b2404b84d5267a213c400833129ca0a1c56094eb160914561498a4e86af0a4c9d0416982d227a212bc85f289a2c3a0b4c15716321d9412b8169022a3f7404b854702c2145458881351d3e14d4299884910ea0d5a28ac25702d2025c2a38fdd02c21f3a1abcb170622191c04b8b0d26763d1458a425784ae09e613c8b0884af055c58c8b0704ae05a41ab8515109e200481f89188a2b025c26a8e9f267a154c74b903516222c5c221870b0eba299459f8b3b021e28ea1abc097275223f212bc25705de2c1a12bc25714b6145404b816909aa1e043ae8b17267a0b34427880106ae0cc23c0c781162a025c26a93d3109e200419882cd11fb1d6c58b478186ae05a212bc16902ae2cd452f825706af0a0c145913d1b81095e0ab8b3504ae213c40083310eb63c4212bc157166a025c26a933d1d2e483458b41698a2a025c2a3827902d205845848b0509aa1d6c58b933d108e3eb41ab914282d314543ad8b0501c6025c26a827916120a1c58b933d108e3eb407f805322860334427879f100205a428a831f0532043c34c85470da21d8448e938f098e04dc299847104ae51c44b44257812e245458541698a2a09e45848b050eb6025c58b8f77160d05960b2816904ad1d26323841e8a2b055c58c4279a276055e4f48781012e3abc0ab8279160a1db41488b170a3644dc7e18b0682af1e040ab8b11012e2c2443082f713d23abc90093c311421d0c3a288fd12022c14362864712320a4c3a486a90d7e3fbc35b8b170fbe3d7c08182c91e220c3438d8515032a3da487893928e932c243c0809710c20bdc4f489191d5e2c140ab8b1109ba14bc91b8f9d1e7a0d3c066854d161509e613c8a5b0e922c5c13c90e1012d1d2604b873d0e3e146c37d890d1612243c35480590e92461c4228f590ee6487c3914749812e146c37d89ef206a21147ac87730e921c8a487c157162214bc26e8f9d024e04840669237069207ec4868b09012e146c89b873d13d22c1c47e84d51c76371402d83ed11ea2b02486c09704f24fe23e7c52f23351e0652d827993d209e40ab8b1111fa19760ad810f22da03cc872427984f2055c588865d162e2c1c35e91c9021e1514297847919ba1c443b492468cbb2c2404b84d5021e1c7c37d933d1086213c7b9879f249e1e04354897f1e222c147ec80ef012a441c47e890102ae2c4404b8ac10f9e32cc221844f162a2c3c32e8b0c8f03025c26a933d109e1e7c400871f02ae2c4426e8b09021e14bc39e8547246e3e741a4803701ae1e0407790c7136e3d9c187812726fa43f23c0c09709aa4cf44218f73249e2c1213ccb09012e13540ab8b110e7a151c14c870505e213744868b171e22146c13c897f0f221b1435482831fd61e02486c15716221c14584810f2392125c1a4803701ae23f47058cd31609153622a8e37287d055e48789c3121a3d9c0ab8b09012e133428b854f10863dcc4f689eb249e15324f6c90f138624347b389f0921b243452d49c39386243452d8097099a145c2a788431ee63fec087890f21762c124e1c097121a243c0ab8b0914be043c4f689c321762c6a486c0970a2e44dc5838097099a145c4868b0502ae2c2417b8097099a145c2a78843181202547b78647144e0b247be93311fd62b02513c157144e28f2527c3ed250e2efa51ecb09121e0c346ce4a2782ae2c2404b886105ee0a4c48c4515861a14547b4490f93d2243c4f8c09702ae2c2458289c3899a145c2a7884f10020bd441d496995820a2c04b926f00b60cbc58d80ff05d6037484b809501521f3c2218b20921f025c28b8969121e44dc52d490f921e2c1a4b4c90f12d126de56080ef1612025c4f6828b065e0bac9bf938f165e025422187ce92d3025c26685170a9e213c400815716122c1c17894eb12332b047f5832e921f243c9bf89e9161e3f6404a8097099a145c2a7884f0f3e2464a7587ce9233110c04b490f812e055c1a2c54702c1055e2408323068a055c4f448fb899a145c4e14157812e145c47d913702ae2c1c16c830125aa2b0402d83571c7523ee0ab830914b515368e68b1682af2c1404b84cd0a2e24340ab8a5a860b22fc39141578a9a055c4b48b1682af243c4218f73160a1b2c84f8647060a055c4f8865111f50c16582890f0a9a0c144238fad05b2025c96a926f1581243e74f80968a9b153448787731661243e5828ff1012d153604b854d16363aac52e810f0616243a2a6ca27162e1bec4db8097099a145c22c89190a9a297c421810f1ee645b46b58b2e944f26dc04b853505ca24648d78a5e936f1b2c04b84cd0a2e0bec22c9184921f433c8b6809521322c8204bcb13012e52a2485c52901ee466a04bc09713d11ed63359048812f2c4c4db8a27012e52fca43852901ee466c5834097812e15645894097962626dca5f86fb147a2c4c3b88b15144e26dca528b0f149e289c4db8b13297e521c07b80970f6a243c4858b2b1f7a446c84a90328f6b289c06f89b705ee2c4c3da8143012a4f3476f8647098e524c88390028f6b)) (q (ReplayFast.packedGroup 6 0x3bc9bf831929d64e3c5d08ad3012a110c14587b3065d0d3615b8b7f00b22edc1488a7b021e282c26a8313069a2d7417a832b01c6382c36582870592139c37c854f05823e94421434d80b22edc1488a7b141613549bf94eb1fb22e8456980950697110c174c05b29650166505805914f6043c18f86990eb62e845da90a10886213c3cf82e916ba03bca75938f15a60d2604a8b1c85d3016453d875b176a0adc5bf810f0d322e84850884f1002282c7bb828716de471c4864059856e2dfc505805916de0bbc9d4875b17690ade15b8a7b05d246b45da42e9856e29ec4b6815b1416135499e8843108e3dcc7d6926f15a61d945db90f31ff60bac5b782d925a90ade1488765176d0a4602c8b6f0e0a04244a4829116fe3d3c89b89170f46146428b854908622e5c5d48a0b01be17d422a8b8a85231db402c8b6f23d22ed202cc2b70eda003415b82d900e60c8c08a8949176a146c1a48bb706962d741748291175214bc26e8a0b03f6461c427879f00b22b4c47a823f0602407a1a5ceaf14150d263b282b796fe0d2c5da851b06920adc5db43498a36151c4308a9705ee2e849ac80971cda2e5c2279035288e210c5ae8c0929320c3404a864706910d2e09d854702c247321a4d29524c90ade38b86d1056d0ba65bf876d001a25245bf8a0b0eca0b6414883010daa045428b84cd09022ed499e884f0f3e1c6c02c8ad3203e145411f942911e901665bf8073012e016c71d80cd025e01645cb8091089e02f215bd44d10be2e8212bc00d02de29a210bd1b30429081616e809683f30bcc41d40f385a2313200fd2f51e89006e087815d121d005603980970676081a006c00d128e1dc400d400d8036298400d82b703f2007c4c38455115e0174102851b0a8e003400a806901e60d240b088d919da33bc71d845f019a485c907401f915e13541028217267a007c427879f00360adc0fc8a6101e60d341a592f9012a151c006801500d20d240b088db00ba115412b8fbf016e33b446e869107e233c210bc205042e006c15b88af01e60d341a589a708aa46fc427879f25f20b9e04a8c3c842f1d8400d4205840a006c3b4801b0ec22732102c01b01e6085ca42893b040a006c1738a6111bd0b9e4578547001a005400d82b700d207e41a482e700ba0d446768a6102c10b9e00d8937056f03cc1a48788840b22bc26a801b03f2007c4c9862d13124a3c4218eed168a26bc4ba401f89aa0bdc9e1920111421d143238ab91ce210c404a82b70aa5006e457894b0036007c10242798df62b6a102c8e5069203cc98e85750ace10c422e876b0ab218ec674805d114e529c4cb40b98726347200fc4e101e6003400a806700d211842f68a188037252c00d84d1128e11649e9884f10921e7c43a80b90c16007c33f84190c8e39c404a8c3d126d02e6919801f928e006c26893d3109e1e7c22c82e9003e02e405e893b03f218541f89073019a09e49c689528173251c22c801b09a2145c24186471b8e171c00f93d3109e1e7c10282e903f20d24029805d21be4dc44cb90a90c2a02544d280b90a6a0b9c1f893b926f1120e00f8947003613449e9884f0f3e116410282e903f20d2455c8e7108ea02544628cb30172014c86f85ed11e218541f888f720e60b9c066938c803f251c00d84d127a6212443a8459069235a433f85c70c8e2ae47389371012a325a00dc94709aa4f4c4228f59003648cc20c860b0906521428d8578803707e410284d527a6210c00d851d1275006e7b98eed0692003400f801b002a472429a89af131625ec03788df29b2448c90c89670df23dc44dd451d8a3a52144dc451d8a3a13549e9884910ea213c3cf88451eb2116410283490c2a15e46b4867f0b8e191c7388095017652c4241457981e615041a4834d246e1aa439186f90dfe17dc08a892c883303cc1a4834d0a664522102c1f9126a252c27184dd03f203cc1a5820502c2120c20c899d08b23a7c42488750af248cc3058a630cfd15e6006801f0afa4d945a590a888331374271848303f208140b0800d002a01a425b82e90692017422b841926ca347c1a8893a883315f41a4800d003e14cc9198d432246182c3e78b4b01e60d342ba8579069610bc9c782eb0eae530420c871c8f9f115c02e80f3069a0d2c74f88c51092025443a8b01085d120e079834d0696266c4da805d08ae3a5c4628849012a21d421790a90c8e11d433f860b24650816006801509c601a426e82051226266a102c6ed09ba5064006801509c601a41a486f50906081467344838f9e120c42e8db88f9f33d46de463f8df6382a174c1f9126a18fc07b8947129622bc2bc863f01ee159c2ba81f9012e230c22c94190592003400a8e97108a213c7ac880129ca0cc41968283050e24fc47589250a2e1b543e7863d05d21b0c4a98f3d0c2e25e4a0180691b0a191c4ad8fa102c11f3e4d7875b125a0bc44ad463f8aea159c47e863d0c7e230c0fc87cf28324e3247ec567001a2472461c1f9069200342ba8567239218f490b818b11fa03cc2a080f705d2230c38b877683f301cc006801f0036159c00a891903f247f416c891d831623f20fcc073012e00342b3818b03f1246648c80730aea159c32182570c7924664d782e500e6025c006801b0ace062c593490f81ee4302486d267012d2406173809691fb381c04b48e58f9e03dc07985750ace) (q (ReplayFast.packedGroup 6 0x18745aa451589a62802006c00d0a291f8e00687e28e5700343954241801a09023f0c00d0fc1047e006811e91fb003495143cf801a0f3a062c00d018918ce00686328233003408c48f7801a315247ac00d18bd23c6006930491d700349cc48e5801a40ca13ec00d04f92386006935291bf00349a448dd801a43a246dc00d183d236600690ec919b00347f048c3801a309245dc00d186122e60068faa915f003466948ad801a43f2453c00d131d18860068620910b00347c44867801a41c242fc00d291521760068c10905b00344164833801a4bfa3f4c00d1fc51f3e0068fc08f3b0034974478d801a49d23bac00d11091d5e00690f08e3b00343c646d7801a3ee235dc00d200d18be00686ba8c5b00344334609801a1b5a2f7c00d1ef117360068efa8aff0034419457d801a3b522bdc00d1dad15e60068ea48aeb00342bf4021801a00822b3c12f25da3b443e644c38ad24da2260c00d117512567338e450412354a10bc5610ac607cc00781a68307060c10b41e583ca025a1fdcb5d17a618545e54333872217ba08ec00d098612f4023811d1dc6008217dc00d09964d4c0a48ecc856301cc19d82b11f2617fc199809728aa18241fd42b1856201cc04b82fb067651521ead1ed03710bee17d8073067604b429982d91da216845a18b410c7a04c42fe810f081610c403980970c16066ca3d876507aa2dc49ee8a7c87ab0df44498f8f07aa2024503437d8592500c4e48b7285f701cc09682fb1da22d0c5a0837c85f701cc1588333012e23843b282d901ee2db45d982fd05f629e41848b5a86fb1d9403992a928160b640968533067603dc76892b323662d0c01890670262043c0cd8bb114f228241be8bb2856301cc954812d0bfe41fc3b285ff00e614cc16c8c170e3a3b9c37b84bb09820ac21fdcdc9045d054e041923a825b0fec03982e503362c946cc402385b201cc08790cf1172054c09680228907137490b84950756311a21cd26b1806185c60242b7869a0adc21c844318c50d36222845108b2316a15bcc75089e3172148c01919e6045c5a5415390aa08846528152834b18bc04b4019803206944984201822a15f20d2c201052224a415b8957034a0d3446681090fbe1da44a7434d852224a42ba82b7852224a410081a5069a0adc466434d852224a41a6857911590d363b48200856f0d3449088ad1eee1d744a74291822a0a442be895685230694148894f056e233417b82c71bb10b760b7816b02ad0b1e1648d2c856f0a444a781a502de05c41638957115a1bec26a933d1086213c7b988011ee224846b1830f05ba173404b8283238d08060d285670af624a431682c926fa0adc1758957040223346b188ad298e2482100c567125218b4164857b05a2025c0d284830aee05bc0b585691cda0802316c19b0ace24a42bd81a50eea23343ab895705ee31ac31689390f1339b404b47758ace24a42bd81a502de05c41638957115a1354195933d1242213c18685cd10020a0c198462d8a3618b23abc1150a3605bc0b882b71a5e0b7417580970c5b1edc24f935e8afb05bc0b88af48acf120c4a7857d034a22b47bb85668afb069446682ef0af6146c16680598f4201622bdc483129d15e617781a52752253a241c4830af21d6c0d2895703363aac466457989061d6c2bac9570aea159e2b389208aeb22b43828e0a8acf03bc36a8319270915267f393d2890724a4148c2e105210d3636e816d02e20c740778280856f1c5c8ff42018c76055a0f6c1271bb106964a180f71bb100660f6833300e60b940b7816d003237a41174019801a15dc00e81ed0672002c00c85690af60ccc0d28073012e05bc0b581711a7e3774100825112410a4638891fe83db01cc04b816f02d645820cdc19b056e29ea0cdc48316fe07b41488059175e1e740668549001a0c8c2ba873d176a1bec0f682eb00b22ebc1a69359012e282c294813b01ee25245b7832102120b3494191b90daa0aa470482830fd208e456982ab03360774108817b1df515262ba8bb503da0bac02c8baf069a4d6404b8529265d0a4602c8baf052201645d7879d14162dfc09d873d0df615242b387a31dda0c345ff45678e7a1bec2a482eb01be3e2c5c5830d16de0b349418bc91c120a0c24e8ad301f606542f6939a8a932edc7058b5c83db01645d7829103da159c17b8059175e03dc6df8529059a466c5b7433f822a14a407b813683db01645d78a0b0a922edc2ba8bb50af22dbc17b834d26b2025c37d852901ee15640f686ef0dd60cbc705828b16ba2b4c932850d22f20cfc5a494352852124420545798df60bdc16682a920b64a0c704823916ba0a0c80f8ad283db01645d785570aea15245db82f7176a0d349ac80970df6282c08a800d069a01645d780f712920cbc705828305162d7456986d507da37b437b85db03d915d602c876b175d14769328096869b0d342418b7f0a3a159e5db854980b21d8c5d7451d80b22ebc17a82f716ba3eec53d448380b21dd45d7434d80b22ebc294834d01ee1fdc776841914f6282c897900c883314a407b815d22f50d365058059175e03343fd8fad0fee3dcc77682b714f6037c80693e509e61d8c5db942b0e86191c24e80fb012a01645d7805d01362e2c75f8ba0856f016400d8bae85231dac5da405980b22edc1488a7b056e2dfc505834d16de0bc43828e0b16ba) (ReplayFast.packedGroup 6 0x217437f87a68eff111c256810f0efe3a7c427879f0a2e03bc164935f23f20bac178828b02b2025461e80ef0daa0a0c13f8019059253ac1148ad7159242ac3ad84e310ba1be447187a79c023d2a3bfc0ef05924dfca758319173a2b3c0ac84430516025447944ad899a13545034447821e2dac74f884f0f3e27f4077937f29d60c645b48ac514ce0562157c059055e0814223887705c20b645c084ad0f4e2e0a256c2e105b22e0437d8b510d9627fc071892f1266145c26684770a6e0b2474f89a312fe210c422884703361aac3568f731eb23eb484f84ad280644a432385f10efe182c30e8ac710d62ddc32b8e3d11922dd243bc2e113be25e45708517099a0b24489887705d64d7a489c78113f521de4ef897905c22b8437d8517099a0b2419593e323f2268c4bf8b5d10862114427828305161aa47b98f590f3e2b0ca0185e90c16244c43b84c90d8a425c84f80950c8e30f471e8b5290ef0b2443b86f716a612dc56e8c3c95c30b24506832b16bd277e17082c90f4e28344ef8b5e92f30b2450789df16c11e9e18b86d122221d844bc444785922d6416c82e116f62eac5798a06855f0164164830f055e0b64170820516f62eac50393e3109e20048e394e50506111c56742af840a01647ec80951ece03bc15782e105b204ac5c089ff0f4e2e0c99d831112f3066c323845912f11e9e74f88451eb2145c16486fb28061e9c4d1860b0c3a2de40cd93ad16ed1e9e74f884f0f3e110c8838b1d158d0abe02c86d51d3e213c40082c906620a0c80982af01de0c3c13f8fd9012a0b843d38ae1045242aa570c6d510020b24198828301de0c3c13f8a0f29ca065456b47a79d3e213c40082c906620a0c4228f590a2e1b5422388e30f4e2b844f0878314012b863cf88010592539461e8ac891c72b541458a0c8f4f145c16486fb10ee268c0cd444781de413a02ccb0514de03dc53c88e314fa146c3d382c9139e13549f1884f0daa20040b08ae1040a29b49e389070c161aa402c8a7f06361d840cd8f3729ca34f41418a5314e651bc783853314e24f4402e90ad19d101665828a6f15c2081407b8a7911c629f428d82c924ae111c02c4ae1960a03dc0b088e314fa29bc53c89cf27c6212443a884f100221147ac84d50a361e9c1648bd729ca471c9af8a5305060bac5708a7f2806407c156819095c34cec5708310888f03dc53c89cf09aa238c53e8b0514de0b241028a6d120e4f1c2c586ff0ce24f8c4238813108a3d644218f730f4e1b5428d88cf1196495c358879128361d1435582830516129c36485f110ee420c42d844714e12c1607b8a7911c6273c26a82d914da01cc53e8b01a7922bd63b9819a91c70b944714adb8a2e4d7a471c9cf11c61d6c53f48e394de2404471884f10020b845369257272d238e07b8a7909aa3a7c2a78a770a3229cc1bd8a710ed2238c0cd47a781ee29e41648a6b139e135456d8a6f050e2bd453e82e1137e1e9c7be80cd092e29da57aca6b059203dc53c89cf15b629bc579c2871fce4f8a56dc0f714f20b943b28a7d0a36273c26a8ada95c3066c3238e1495b70b646ea41758e220b846bf4025804a05d2569cd75015a3542560c5a10c792af62d286ef0dd60764018818a957716842b34ab982360c4c8bb4aab8d0635742a94a939172311a53dc22311bd29a62e28574810f079c0434a6581ee306c5be4a63821e48ea530c2d914bf14cc8d741f58d9e1b4c35d85790e75060e0fa8182842f07d410b456783ea3c8a261c1f509850ca60fa8566812f0ca404b4a5d83ea2c9a0fdc1f503f5296ea1b8096823f047c04b4a4fa2f2025a512ca25012d03160628096920b241404b4a439486025a039c073012d28f60fa936c91e323c404b48eb91d6025a513c1f52685288e0fa91f0943307d49714a0b83ea4aa24f8d391012d2336466809693df07d484d49ed9fe6025a4f5ce29012d27a6653809693c707d479f49d583ea3e4a32cc1f50cb127360fa8c16939307d4a6646218c42025a4e1c1f5271126ee0fa8efe891707d4245435b83ea0d6a4dcc1f521b106ce0d98096936f388404b41338266025a4dac1f527d926be6908096934f07d465249a5a482025a4ced355012d266e9528096932f468404b499383ea50324c7c1f522b5262e0fa907e931331c404b4987a86a025a4bdd433012d25d6997809691a7234c04b496da76a025a4b5c1f525d91e763ce809692d3446404b496783ea49824b1c1f523e5256e8f2809690cb219404b4957a3c6025a4a9c1f51649253e0fa91b2929707d48b3494983ea4572249c1f50925251e0fa8e90928707d4778485583ea215249fcec1012d15e62bc80968c4f189c04b46258c4a025a0bdc17b012d062e0fa818a841b083404b41e983d2025a0f3c1e7012d06160fa8184830f07d40c346318c62025a320c1f50c81190e0fa864283e707d40f942198432025a31bc637012d18d631a809682fb05f404b493b9d4e025a315c62b012d06060c080968423084404b463d83ea18f20f5c1eb012d206651180968c7318e404b44138826206404b49398f1a3bd249bd32d012d0b7e16f80968fb31f6417a917c926b0b2c5994931861a4afa496c8b90ded24a64f1805f1439249666b81fd19f9248629a873a923b24746c4455f9c32157c6c4491d93aa08244b1455f8abe258a48cca7917660bfc5ad491396be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64408b88310e264b040ca8ac529ca27f20c8c0fd16e20b2414188d0822f042c011805905de1d245b4410b8046016417b82f301fa08140858b6116be1b443b09431289a066c32388b116ad042e011805905ee0bac0858a0f01fa2ee4102832305924f8c427880129ca2b5c1498117033640942f489b4822f03dc338877682171b5410280fd004601641648761286251340cd86470cca042c5068ba309aa11047fc8d590aa619fc5cc884f0c3e20040c88331043e0ab48eb410b8daa081400c82c90a36185c4588a05230e21144278f5910021c94a7286a9001a2b3207ec2e100460164164875b27160cb43ff88612786283a011c13b0046000a02ac9d308d9008e26e80230da214bc23c85450646006407b8761063e22cc3ad86d7024e46547ce86bf0d6e22147b287590dd61bbc5eb850d0e2a17bc3f092c5022e01549c784c70b8a066407e886505f503f6297819b021e15140d590b30c01015600c86d7024e045c07b91950a5e11e42a2809f02920a443f585c1234606ac75a8c4503ae342412f82be804704ec0018055141e03f44fe82f1058e008a02ac4dd00464f8c4228f590216120407e82c906564f3c35480551246247c3588b4e8217008c26a80fd021e0b245b989071eee1aa45b0810b1de9008e09d8023141e2ee400189012392125c1a780cd024e15345c7837b17360244698402381fa008c50689fd05e2240409d800301fa27f49cb87ff1f1e50fc81a8a0106f6280a011c13b000603f4164832b09aa008c28c854f109e200411e822916e22b843c894eb11c508a600c8497024e035c06c8228847b03bc5708b4f20c22402011c2c90656043c2a28019047a008c07780ed15c22d5442f83df0e6217da11ec13b0005008e26e82c90656043c0118b9916aa125c085c1272175008e01180190216049c06b822996960542085c52f09aa151424b92131d762b841a78b8d0daa1154a1f805d188e211c1bb90b881fb043c2a2813b00320b8407e810b141a2ee45cc800315c214cc444847909ba03bc36a830f117633cc9098ebb069e2e3457290890fdd042e07e810f0a8a04ec00c8229141e2e6c00184d527c614cc444847909ba211c461810b0046204c37c8a3b0a262e941ef886711c20ddc751812724263aec1a78b8f08863e12114c13b0df6000c26e810b1406008c102810f00320c4c48989c5115e049c11e410b8a36081400c82c909aa4f8c4bf88450d523d6477a8729024e035c06c819105661f8a07ec2e1040a03f45068bb909aa2b847ec809511fd03f644c820480ef006432e807701271d845c14077803219740388769170101c600c865d13fe1354164851b0df64cf4421884512fe3dcc7ac86a9280601c45a88ffb22fe2d8c17582050dae18740938f9f16ed01c635480558a5e043c85d812709ba3e72011c0d90355000e02c82af095a08a400189ff13fa01cc1728b011419000e114810f0006008c077830917060c740ac80950ec2066c659934f158d008e08580030452111c0118b83063e08a42568e9f108e3eb48948ac7109e1e7c5b180e3021e0b243ad8bd71702241c354830b0256015425b84e302b20b9c5ba40558eb62e0416489070d5a1aac35493c70c163a7c4238fad22522b1c4248875108620a442286d1125e24cc07184770a6e151400c87610336271c3068b7707022dd4a3785ed0506407407e805700aa033c0388159012a01dc12a89f90efa1b343c786db01260ddc64a84ca84ab1bfc086884107a20f5c207845b16f101de5ba8b7708b224bc499825521162de46b6841d08360dfc03b89f880e312f4263814900e10e063548e9f108e3eb4409805d20aa50b448a40719d3e211c7d6854528de17b4141901d01fa014c06783cb079a0d7c1b083fd11be144c0388a490bdd0c2e3ad8b81095a043c16480e90ec2066c4e38b770a6604c406680db01fa3e2c01b802f0506419c5ba4023895a000c011876516e5008e185815b00e60b94164802303224f1c3d6410b800608a45d6876516f5000e114800316d62dec172830928f61a645ac4003845212b408782c90efe111c077830916c624cc49787051d3e210c422884f10523dcc3cf885d12022e049e389070d561ab439f87430e820bac2f8815926fe53ac04a8b79158e110c84c86530caa3b2c42d808b011e14e482c810b0702000a39fc0ef10ee0bac39f8159012a4dfc3f98b7890ef1b242538e9f10863dcc4148705125e24cc07787450be24dfc18c8b7902b253a404a932110b52176184810f17ae0c640778159012a2174435d4eb158d217665987a78ed2066a3bfc517045212b4164869916c601cc172815b1d3e2dc4422917f1eb20baca01802303211a662568aa4888f2d445a7807305ca2d7c4ca8af4845312b41648229088e1a641958b4f16b20bc456d4699888e08a4256810f01ee0b243bf85171d3e211c427881310021e9c5b08b4f0da21d6c3b0869916be066c5ab8be1278e241c4e38f3729ca182c3548b5505062b0c2998f3b16a64f4402e837928ed1e9e28b82c9050e3df41768b730ec23cdc0cd477f888e08a45ac8b6b175a3ddc3ad8baa888f08a44fd89fd05da281c28b84ad05921e84552819b0ec2283a114c4470daa03bc256810f00320b243bf8a070a2e3a7ca758319109e27840ac8801012a4d7c198878305e20a0c5008a0f04fe138c3ad8229141a) (ReplayFast.packedGroup 6 0x2db410282e117624cec0cd83110c8e19b45cf9445088a22aa014cf4716d9008e07b80030046524407b8003002a2df40448bb1059200a40cd807116da26ac3ad8bb28113000c07b801516fa2824014819b088a008c04a80b50ffa1e6c05d805b15a210fc5c4807116da1fe47ac8779172a0b244d58bb30a8a1b44271808929d62d6c176831f1c9e369471a8cbd024e05243778d8b1d76132c72b8ba7074e3932044c00301ee005450480290336111401180950176016c04440b5800603dc00a8b7d14120b2419894e501134204532407181ee000c014819b088a008c04a82c905c208145d8861700b22ecc38b83170da21d6432392051e56486c4374059888a084c97840298ec2000c07b801516fa00a45ad8a6517660bd402c8b6d0e0a01da02cc00301ee00545be82e1040a1e045d8402981de000c07b94eb15a2016400180f7002a2df4504805b0516008c04a894512820b243b487610dde0cc45d88bb30fee1fe43fd87fd0df638247b98f591f5a1e6c17582f101f210fc05a8cf316da00a45c48ef7040a2e9c04484d10a3e033c87f87270956038435686ab0f0a427a02cc00301ee00545be8a0929d62b4414586d501de008c04a82c90ed21d841988bb117661ff437d8e090f360bac178843f1d3a09fc5b68b890256087410292212062122c4b04023800603dc00a8b7d1412008c532828b2101008e00180f7004640b45ad402381ee000c00a8b7d00b22db4176807112022ec437f80770ec2008a03bc00301ee00545be82c91ec22eca038c01500b22f5c3b4802280b3008c00180f7002a2df416482e11fb22ec45ad8f81176619847c84023800603dc00a8b7d14120b240cd8071024e40b45ad8a6501c6008c029805916da0b841028bb10c2e471c3fc87fb1eb23eb43928fc701fe1aa45c484d11dee2e9a02cc00301ee00545be8a0901c60b2403b4023800603dc00a8b7d1412066c8168b5b01c62994164802300b22db403bc2ed064e1fe43fd8f591f5a01da02cc00301ee00545be8a09033640b45ad80e314ca0b2417082051762185c7c091c717661fec3fe83171f223eb443a90970c8e3f1c25b92050cfa2e242e380fc8047000c07b8a0900b22db48168b5b01c6008a02cc00301ee00545be8a0900b62b4402e8b8903360b2417082051fb22ec45ad8f81238e2ecc3fe83171f2221d484b8647096e17b407e9204804703dc001801516fa0b248168b5b05da4ca400180f7002a2df4176807b0046000c07b801516fa282402e8b890336042c02c8b94821703dc001801516fa1de40488901176103f600180f7086211147ae8b9e8047000c07b8a0900b62b4402e8b890bda354c164800301ee00545be82ed064e1fe43ea87f7106e008c2c485830b0a082c48087251761008e00180f7002a2df417680fd1412016c02e85d10e6e423c01140fd8d9a16bc12e407b9ae602b46a6407781ee000c00a8b7d14123f1c5c480f901fe03342688ba7092e3aec5d88779172901c6164800301ee00545be8a09219e0bac0a880ef14ca0c9c3fd8fad01ba043c6b3805301f203fc06684d1236e2e9a02ccec3173e22a4011c31f17650056172877306720ac400a8773025a14cc16c833900e60b94158833b0215000e03d802301fa2e0c08b8b8100ee0164038800280ef01ec01181171702146c03b918713fd01de03b802300f6045410281171702146c07e8b830592210c42288231eb22d44a018f430c3a185c3548b770336187c2999025158e27fc02d902f1c75045e170807681fb1d840cd802300f61b4403b820505c22e04a18944d0c8e22c45bc407b85b201de01180fd00ee045c03d813d16f6008c5c1823d23d22e0211ec2fd004600643b489ff0336135406f9137251608a428c843108a62ddc2fa8b74827b145c011811700f62e0c03b913701f901ee08b807701fa008c16487610eb6066c5c0823d16f613344e38b770a6627fc01182c9099a271c5bb84770a3624bc499810901be461c9e388430c16183477688d5027a0f4403d840f082210c41a79073257a02642a88346847b146c01182c909ba27fc26a80df230e271c483884716ee1aa47d68f9909423bd2114c4d51351045e3b981168323213442a8410822f0b9419c82b1067604b42998073002a042e426925e80ef03f401182c9021601cc48089ff1702135437f8077033611644e380031d2e25fc5bb84dd108e1aa48cf8f991dea0d3c3278b7480ef008c02c80770005042e07e802302162f5c08b8b8303221e9a0ebc9ff109640dc5ba84431a890646011805913fe043c00c80031d2e125c06c884301ae22bc7b98ffb16a1045e3ad8bd681fb008c5b18af500462d8c03982e516e203f428d861706fa224c7c7918713f9042e00c80590cba000a07ec0230eca2d8a011c0fd00460164164810b0b1e2fd4506410b81fa045c5b8810b00460164164832d10c22ee4368944d15022e8a08bc10b00460164164851b1a5a27dc196935f0ff21ffc3d784d31eb23e3c279872715b21aa44fe8a0f095a28043b08f990da2513451b40cb81960082085c02300b20bbc07e82c9021626fc5b881170526064208bc02300b2042c9c589bf05d6045c33688310e2603f41778b710daa0b24960819503232b144fe93e31ef6539208bc023021626fc02c938b0ec2066c07e82ef16e21b5417582c916d2110456c884f1002)) (q (ReplayFast.packedGroup 6 0x6cca3d854f050a169c0c0c0030431034e4ac895503f23e5c750938716e6034c3c48b9a82ff153c427880104a9009e3b481b328f61d842a78285109e20044238fad0f96210c7b985df0b5205cc013817d030205fc5af8bb9295e2b520bfc76102fe493c56b9129141d05fe3b08b6115861bec0348a6b05ee129487f89fa80d32b0c191829713f6016c14590ff037e0cbc06e818d05d64e3c6dd81b0804f177c3b482850b52213c40081b30ec219c4001825b0c262264168935904fa14cc75b82a916b22d5c22189fb040a2b0c0bf8e451c82362472180272042119c0348d0285530bd41438a0e850b21143fa88431ee606cc3b0860b0c5218ac13e8b5f17722e647b8844f0122443213ec89905a22e6c7c08b5484b7471c1978b5f05ea2ee212cc22504464e3a12ac2f522fe20ec50641b38ec21dc45d981b306fe1dc4001825b14f206cc50480df126a2db419181610ec22ecc17b830d1b7e0b448e68bb083671dc412d8a790ec22ecc00180190ed22ec437d828503662d6c82d8f6b21462db404a809b020607945cf8663046206340cc8259042208e40be857a83670a142f4877100061da45d8825b0ec20c8c149878b169206cc8128f3d218e05845b68f01269a2e9c1668d8283670a142f48293169205f43c580310032000c3b4825b0ee20c8c13e94270cb606cc2978621041a09548f785cd070a425213ec19505261b5435b869f04fa05848ac812e83670a142f48293169205f400c80030ed23ed43c58031032a1b543b0877117662ec412d8a790646509c32d86ed0a5e1a540d9893716da0b34154823904fa058493141b38a5e140c0d9888f131a485c0b092630f190a163b0877117661da45d8825b14f20bdc1918ad1290e2db41428b5b061a05846d2428585ee208c3fb828484b71dc43b08bb3068e096c1aa8ad11412000c37d8e0b16b60e045b682f105650e0618c81e52332241212dc3470ee228243b08bb3000653ac5ad8c1b01c61b2c17a876917621bec9278fa3113a0b343ed8b6d04b60c4c11c8a4e868f1dc43b08bb3068e53ac1bfcb5b0f020d563b48bb0868f1dc4504876117660c8c0018ad10516016c3b48bb10df608140da87fb172a3eb429980f9067703349bc4305810a463c0ab41c3807e0a420e0c2d105962dc20c9c2871f9905e63ca912b0f2d04c62ff8d9a81a713c408280d3011e0d5474c40d3a64a034a070c6150be2186c41c865681a30a0c18240c1861a4aea04ed33d2992127c83d408d9fd20cba000c05305160cbc3fb87f90ff61ffc7b987f51f5a3e3c07c80cd0262127c255874320de139c2a78001011a4cac5d8408d8e0a2db2000c37b05160cbc3fb8f730ff61f2c0298fad01f203343fc87f50262127c25580e301c21d0c273834707221c043a385f320de03043fe879b0ba606a48ba864d06760344046848503861abc0bc887d00021f143c98193013a070433b80ba8387164c2c281c282f31abc1be887d037e058c41e408d8be60d0c1bf86770ce6161c1be81bf02c620f4829880d0f764434046817886ff0d0c0e181c10b2a0df62d98192868f06a4036413180a60a2c07c80cd035203fc6fb849d0e8641bc3828131068e0dee3b8819a868f1354268834706f63c7424b8c1513822adc08a83131a7236ec46f437b981e4cac63f434798a6125c6274131893a1d0c38284ef09ce1d1c83784d509a245d419d83470c8e1354268806d276204c41db8f411566303c63f8b9324f20b7a098c06d0c8e0c8c8878ebd09f6143c0b08130868f31bc24b8c768677191c036833b0a5210643b5806d156a2ac48988dbb1db90cee1db846124161dac639433981be0bdc1978fd30fee1fec2798f731f5a523c3a1433193663d42195c01912590b8e00b82e2864f4b4418542b18ae20ac218ec0f112610c3e039895a814700b49ab40978146025a185d16104210c262bf813482e305c434f857485f7145c46442e7803221b2172c4510b850b8616887b685b318d447542199c0e0862164c019022a35fc86582c78e3206541588bc30c4205f40ab42bf8afa0f942ba42b3859a3822158c56d0ac2476a085c35d02163aea157c1e502ad0ab6318840c825b18c410c412b824e34240968ce0824f04ac0934291a12a04da12fcd311b46080c6c9425d80fe05bc12b87751b6509562eb90ae847b273410642138c721032105d217284d081616894e4824714941c883db08ba3ef41f0803f0245054607793a280d70e44035413d8bde1d62096c0af19ad04ae0588ad2824f349c6ba4117836e06ec6ef410ba44e1e3207ec4052029022606780891841033e228819a8113033c04493b108b230aa044c0891869033e0cd8c292762022205ac6092861022622c8445186501de0488ff6805314bc01440719e16167c321402989ba18b477a40158da24442001c0f70006005450440238b46510c7da860e802b00a40cd800301ee008c53c801516fa01c45ad82f314ca037c1648f4716da0b8410287b7176100a600180f7004629e400a8b7d00e22994164807705c200a203bc00301ee008c53c801516fa01c45ad82f314ca2ec43b08bb30df601da038c00301ee008c53c80df002a2df41648bf516da0b841028bb100e22ecc17b86fb1fa20cb43db86470fee1fe40cd8eed1eb24f948b18095172a242404d8b9e80e303dc001802314f200545be82c917ea) (q (ReplayFast.packedGroup 6 0x2dcc0138761025a24dc5c7850d223d04b601387610cc60c340f28233133602540ca88c715ad04364cd83770a1209d4265410b8ec206cc04e884f0f3e210c4148eed004e04345c784550216117c5d2854b0ef6026c9c580dd118e441c56b410b83661d840868b8f08aa027442788011086000c08589a505a24d646e1861f271504363b081b3013a210c23393c10217000c5d289cb088650f46e1938b05a21e2204ed3e3141d01de01386d50366006454b809d1746150403b9035287e3a7c5cc8b8d1756119c419407783662a5c04e8ba3004e210c4279225181252643cf8b71012a191c998907924a627c456a8b99171a46ac03b409d8366146c89b886105ee4d6454b8027021640d4a1f809d012a418c3c489f10cc62e42085c1b30fbe13c428d913705ee28cc37d8027108621147b98c0929321fd483780950c8e1b1c36489f116d224ac49389a524a62d9c8d58b6501c21c8c1f986a9069e0d4491b8b6a81a702548154055804e53ac02a40bf97460b345b44055804e1b549bf8055017e28141458acc817f06cc02a876911c642844228f5908860a0c01380ef021e1d840018319205609fc04a821d01a61bec10a860b0d224f54052c3251c9d0156013937f004e03bc08785450366000c00c902b014a027c36a94eb00aa134c26a84ad1402278429787690f1a0d8c78e87eb13a2179c5068f171c06378416689fc80ab1d840d98027021e40ac04a94eb01a61b5405285450032042c5028acd05d210c422a844f170e02fc5c88833109e1da45ce879f174647e416882cd00a9042e013810f205602540d9800308861ecc085832f05e227f406491c70ed22832085c1b30886154c427879f004e043c81580950f6653ac0018b1d065e0bc456280c9238e1da456a40d3941e2e9456b84d50695032618c8019126e0794163838080ab06cc4bd8b6913fa110c61e805516c902fe00c943f1d3e154c218844317222e740858b8680d30bd419787f70ffe3dcc7c783bf1ee101560d980030a6618c40968467144a0ab42d88a5b042a033401a834f10c60dac8398e3d139649fc12c8a76804f06cc3b080030ed2009c0c680d316c2247c4918b5916be1bec2668e9f108a3d6405f8b55089e015420a866300d22b9c4bf860b0d5603241b68b5306a239d473c869301c216b473b40c98bce4a72034c0550ec206cc3b4818d01a62d7c05f827d16aa2d6474f88450ba61fd45b0947b0cc601a45a984e30bce3bf42318f5d13021a52034c2cd169e113c00184870baa0d44066872107e61e1c27889ed0fbe29aa02ac1b30ec21da40c680d3017e2d542278b5f04fa2d6474f884f1002211c7d687cb1086133423b8b610df6009c001801916ae2a5c6db904314d6040c3238055059a2d3c18989ed03ca266c2be821115ee08cc2dd819902e60024034405596ae2a5c5358545099a11dc37d8b551b6e040c74f8843089e410c4228f591246247c2a3800300322b9c4bf858b0d56194c3e9810d05d60bc40f08b4f0a3a079452785090afa386c57b80c900a9043637d84cd12fe1aa44fd8e9f108e3eb44218f7320de12947048f7d0d8a0bec56182831e762d4a05fc1b30ec21da40c680d316b23a7c4238fad108a3d644218f730fce13345af8b610df6248c48f947b000605fc5ab8443152e29ac08789fb036218c44bd812d1f3608545a780cd006a036c0ee82f1059a4f1c1559347017e461425287450b16043435586c901f617c44fc41b181a61d840d98769031a2d844fd844316b23a7c4278801108a3d645af8923123e51ec338800303620b4410286ad0d56500c56186110bd2390c722868b210616b4724417f83661d843b480d316be2d844d282d1145652ec53540d381a614cc0d987690646151c001833b04a9034e3b081b30ed20634a3d84ad01a605fc5dc40d38ed206cc0c6947b0ec212b42a7884f1002211c7d688450fea210c7b98eed04aa07e40138003003209f49278bad141e034c143912914fe2b5c19782eb03ca27b4158857c83f31d840d98769031a51ec256854f10863dcc12d924f03f2283a12dcbb9154a2dc20fcc4d51eee05fc5b9418d8ed206cc0c68255019a151c29781f884ab06cc3b082551772283470584d52286139c89f425583661d8412a8a0f05ea493c45088a31f1e2004850903526b228144d28a0284ab13546d893e2831b0954066818c84ab14bc0d9854703f30c8c0dfc00326f106363b48b5f036627ec9f188471f5a248c240891f0ec22d843588b4f09aa13740c68f1d0006035c0df80fb21fe014c561909d216a09f45ab8a9714d60c4c0f282c8837f006412a418d8902000c00c81bf031a247c4918b5f16a627ec269943f00ba1ac44238b4f1f5a07e406680d701b203ec12ac0dd114e45ca0fcc52f0a8e0c8c9bc418d831a2e34506828701c624520dfcb6117722e3c507851b050e3e1a013c1b30ec21da4013852f06c61afca559237019a0d3c0df81f9031a2d4c2a689fa83f32e3c2a68a0e831b0bd40c641bf971a1534506418d8d9645fca0d8514804f06cc2568769036651ec2b285630ec2153c4228847109e174c7ac8fad10020a140c680270d521bbca1381b1037e05fc5d68bb909123e0c0668b73130e2e6c5078911050e038c56b80ff00a61fa20dfc769036651ec0018b5f1f060abc5a741b184b6184c1689359279e0aa45b0418d8ed2) (ReplayFast.packedGroup 6 0x196220cd43913a90ae628885050a1613fc15c89e2880b1c5c4d343e785d64b0a1f2c03122390f862a0913487b3079c3c643d789aa3ec21eac4b908fa29a21dfc4c7097a4c2c21743ad89aa50521c7cd1107b233e21c0c6d523921374a11886283c7511c27481e286ff089453d43798d1a1a121b1c1150a6623721aac04b075a108c1c743498692218a1a5c2b71b510d262f68f00868f14cc2084341804e066a183c6fb0c2a0c1a19dc6950c02066a17dc0190d6e1afc549838d0ae906ce0d98d5085d323f49558020828b148c3b8876b0ec60064322843101ee14fc1748341233604bc48780d901ae15fc17d833b028a09145ea8db528c60d1c16682a316be2ee47058a0c868f27f45b994ad169d0bee17480f70a46466c09780d906821d8c44482fb1e2e367414981451b490bee174834101ee086407b82fb255d0d0629187630032136423c80f70a7e466c097890f064203642bf81130eea1b5444784cb0096359a19dc6d501e24b6c9728c4685f71bbc6ce42e985d2006c53742e980060bec5bc813905d10bee4ff80df0c8a10c43b58b8105f62ddc8078b7506f210ec02e84d70136424c066881328ee482a17dc027033620743b18b8285d31dac4ff864508c22dd406f84d9268a4b840668f8b0f4a3d647d6805d16ee009c0cd8b810c2a14843b18b830df643743918b510d521b5491784eb224a33c2164c56303e5098e3c38d7e84c30c54969423784c2098c11b42c78e22269a0f8c7871e0902d60b781f101690ace18a81150e3602d2158c2f505e62962157ccdd12924caa05ec44f017a1e6c424903482a3056430c815085530aa449442ad9bbe3f946fc42ab992232dc1018ca885532d3456f42858a16223c2bf427f800612c213eccc10cf2332213dcc91196e0824664427589f2142c12c825b800604da12cc47f08f24b2a12ac003026908166578c9103fa32da0d8c76d036107e61ea819e83c311e403989e30ece4a620eec7870a6a4cac09b850b13c5075e16793c6837b352471982031bbd06ce72182031bcd06c603980270c81067e0de8340831b000c185409d813a368a0bfc535025e392c4a4873a82eb0e2c053842882e7223c033412d896612dc028410d825e48ec017857e82170adc65140d38e5e27ba064c5a1006a061a05bc5ff0b42190a04ecd9703fa34c2049c00304bd01de5688ac314a634dc4f040278ee6027408a802701262ddc3b88b7d0a66000c03b8a6f0c3e04d203bc09d022a009c0498b770ee22df43b48b810a3614cc00181d713fe211c26a8fad016e2d440718887004e27fc0498b770ee22df43b48b810a36075c4238fad016e2d449378ac7013a04543b08b8310863dcc03b800306261c6c2a285330032014c02e8b7508ce38f4a388f530c520e1420087ce816f009c0498b770ee22df43b48b810a36075c427879f29762de422189ff013a045405b409d804e024c5bb877116fa1da45c0851b16c6027453794bb021e075c5bc89ff109e110c3cf87611706192c5a880b7a9d640ac1a48ac6813b009c5b1877116fa1da45c0851b0215024e01380930ee22df2049c027206a210c4228f730fea027453780b716a203245b18ffb0125032601389ff16a22444563844f0626032433180a91c3a24fc3b483d1012223b45c040c980060c4c087871b0a8a0fa4013801916f203245c088b713da079427e850d04220ac40be87ce8193043c2a285350e2205d48bb891b010a378a05bc027013a29bc4ff810f206a213c3cf88450fea210c4148519089e0fa4001937f063240ac5bc8095013e10cc82c8b7506ee034c064871b116e02441f38b81016e3b2476585350e22014c1a78ac7095e35ba069c027013a29bc087902b012a4dfc5bc9035108620a482c84a906ee10cc5ba831901de27fc2a2886b1d260a0c27186d504f626c4265409d8a32009c086802702e62d4404e80d3012a494c5ba8663206a213c3cf844f13e24cc4048812c82e7009c0698095013a40d442287f510863bb428c844f288e439c5c18b630eba51344868b81098a3ca4a2c412d9fee2b1a069c7690a32009c069810d96c6042e89b809281a7009c5c09035108a1fd4421844f021a5164085890d061a034a086c02709e234d44ff410b813a198c81a88450fea210c22780270006516428e890d03ca266c27e8b8310462d440ca8904813b04ec81a88450fea210c4148eed004e000c5bc841f274e191c0848b630ed22e0445b890d013a034ea248b8280ef009c3238663213e2de436587f301a62d4202ac4352045009e3b480550366151c3b08323000601dc53f8a7d004e29cc0b089cf27c6210c3f3810b12f618c491d946324ae29b410a81031505042e02a807714fa06cc2a3832302c2000c1688da2804f01543b0807714fe29f40d9851b206a226442188451ee63d640858415021a009c0d98663061a24dc4cd89f10a1a065404a911f14a61e0c538410d94fa1bec28d88cb119e518c92b940320de1d1436386c901c1042e0d99035109e2004421805500ee29f444c844f0ec229fc37d8027000629d48218647013a518c92b832c813b0c344f8899b032a067c4ce80aa80ef009c36a81b30ec2000c03b8bb9013a210c414810b173622640968ba5287a448420f809b05d64e2c5c786472642255c28e8a4f09c60432096c1b30ec2042c5cd8899089e0274427879f0b1e)))) (q (q (ReplayFast.packedGroup 6 0xc69441d780060b120c1c0030579056e0018ce2826f000c65c4009823201cc08a8183055e000c0398119022a060c4268009028a08f419b8a9102b604dc01a8947129204a42cd81d71f9e3c7c20880270682254c91b927f287612546aa8e531c5e113c48c825126e227ec5aa8053090d075e4a38565138600d474780c701b64a1c0fd413780060454426813703e214cc297942908a5060e0018073036225ac7cd4009800608540048337299d0466001807302321db41038183052a08f40ad833703ae002410582190eca11520ebc1d70646118c1a0420b800601cc0d8896b11ce27320ebcb6d059e2ec208cc76d0232081c11e815b00e60d0430b81d706460b3c53692dd1451075e00180730682185c013884d03621a144b58a0b1682082c256855f03ae2daa103c003040e0514039818d030227342ff81b1055632ac003808311ce14cc01381b522b2272424990d6840f000c0398183031a06044e681b111ce009c8ac88890865046608c8b7106823aac3d641538006054c4e64119800600641038a7d02b64dcc08c420794fa01cc24f815b040d127e0d8800314be29f2245ca5700b62772244c00315821a142fd85fd1926081428941c7838e250a243ce950122200a180c3011a19121615b84819cc2000c72182091aa109ee001827a88db000c0ac8535129204da231c6171761115680f8a84888f33fc7114337866e08f2211c3df26010f5627185d91e650e8e41f89e4871f0e2436f438d88b20d021bec11327ad01361c684cb009a17121a9c00314c506be2c481af1e610cf600193bf1f3506b600181ac862f0c5c46f43238006391a18ec2250617000c10a41578006055a11bc391240d070e3b88684836b000c4a4830b0bfe1ccc013898a8367000c0d9418f803215d20c5c4bb07a905660018920828b0cf411e414383e6001c0c541338006239a08bc02f084503de08b838e81e7101c9cf40d183964e52062c545021e22f40ac40c18ada159435d881880df390c7598e4880bf15a42bb863b05b900063b18001141e1dac50686fb1f76273c17b805f004e0fa49f59487001a27f2000c76b0ec63eec1a0802707d2000453f8bb915d218545b9806f15ae003422880c480df0a2c0d480010ec61dac5dc83411f7629fc5748b73061a185406f84e10a52009c1f480f708a2016c06281e5126e293c37c80c121fe03e426880cd175a01bc09940c188a2148430a86d50f4a1ea47ac879b10ea1c8c3948b1d20da22fc04a8647046d01be36a84e10a7e44048e040018ed61b547dd83230682006403781a90516114402d833914fa1beca2081b514ea025c06080010e560342000c3231f7601bc0d4805b05160d0419c876b14fa510453a80c10df606d4228852901e611846848dfb000225d492b40f386821144068c55906a5030629480f724a205140368a71237629da037c34100de18543b58fbb004e0fa40608a5308a2031400694631789031632080f2818301bc29083410c2a1bec3b586d509c2009c1f482f701be0b840a1830d126e1434006845128822f5456680d11dda52649f28647012a10bc75f842b20162b2402e8462801b03dc1868a4f126e1a940f281150e361b54270852900320654149800d0eae0c7406081d9169204dc0e18065018a509a0a1c2f7068201bc57485210c2a1bec3b586d509c214a4013824f07d214fc4958ac508a2065414988e9178a115474380d11dda3dcca4c93e5201a41bc32686490132040c363837d0b023c32037c76b0daa3eec1a08019049e0fa44a6895114fa2b5417b819505261144a528ba30286393c1868b7117ea0b2c0378097171a1cac2f6893b1df1050e7dd8a7d068252945d18ad5032a0bdc4a8894d0a52093c07b8461171a01740378b71061a045418e829108c501be02e84d705ee01bc5e492250f72129c36486c71022228c22a83a328fe063c2e487c680bf1dac1918a0d0a420d0430a8763141e1bec7dd89cf05ee278436a84e108a24fac223948713fa0c3449b8bd50a1a03447768f73293241bc32384ab028602542178ebf0856402c500805f08c7156467540d18fee21bc44580d1065d117e9899109065d11566ff85591b29114e48e834125ba2e4a227c5e51cc208940578d76888f0d044ff8a0f140a52944e74135825e4cd409a443f8bfe10ec4ea8f4a887716742194435a2062afa134c05d04d110ce2ff863c884713748e8441f87ba4c9a1aac355099510765b182cf170102e605c8d1b1cfe0e6474140b9817234641cd8e8081730e5405c441b8396288a20bc6b90d8215d21bccf1f10a90c061048cd683ff38440ff8e4284c738440fe8d5084bf065c131409d8006027211ec0730006027400180730576097c0d88533026a466c089823c857736b46d182091a610ae6877900f1e01098e8f781d880131db400442199c7e105c6a6400980e6106c0f08073223a00244b5800304960924180826300e64474018894f06f24a320f0c0730006078418582190bfe1ccc3b9898a83c306340c081b100e6000c0f082bb134e1a9497588e683c307840398181057206c42998003018e04da0f0c18100e60ae400181e1036214cc09a815b00e60aac65581371f8a03f48ac902101b602ac017812a83c306040d8818d03c2358220dc0271415078603982b90bfe06c42958479000610042018cab0a261cbc15d86a503c2) (ReplayFast.packedGroup 6 0xc4b9465780062e0232ac00316f5194e00189fe8c9f000c3bb464d8006310a324c003153d190e0018a9c8c67000c545462d80062a8a315c00314dd0c8600183208c53000c5c1462180062fe230fc00317ed18760018bd08c2721340c045e389c6513a2c2c953068115260f3830a89770b4419144ab800613dc2a2816104a912161e4800c88df08740c64415a96a3692188c3db05c3443c00642a9861606342d0863a801b0d0400682a9121a0b845b242a9801a1d6c24282a906220a1c5004311801a1d8c5c48485062228d428d82d11e6d0c46242800d0ec62e2418882d117190c4624284d50a910b86006831105c10c1614883048327064c8354311801a1d6c5c6848505520bb428d82cd0f410b863b18b8885532d4c154800d801a2e3a154c2e10ec60aa2170c76305c21b742428b890b1e2d941888647121a51344588b8686f70bbc11442e18eb62e32154ca71081219c42f1913908e6043c25582bd0eb6161415440e1844a4ecc15e400d81c200343b58b88801b28041a08e9705c22d9442180e1001a48942d98a70868b11044528f7520d50b86070800d23990386034800d1216009c00680690a5236042428b8d068a0dec25d846f082a0b844cf89a117fa2aa46249225059a09e45e4888b0d921b1c0708ae685c30dec25d848505c22a3455382f125010b8637d84852022382c1708bbc89ff040c48744bb890a2874a4389d686f713840068485268a2e1c53894a506f50d1600d80698006009c39e8776801b280425d8341090a0034a528b86801b184c24284bb05ee0d140348341001a524c19786470fee3bb49f2809527d20b8624280011709003606f8115061a170c00c8671090a13fc145871f05c22b2449b800d0e3206c44784613800612ec09d8160897712ec1a2806906822e245008a711fb253ac04a8cb31591110e145805b06710d16500848500d204545a994ad1c160bd453886f90472184a034c48500d20bc41a2815d1712110c50083411d2e4dfc421918b170d110e500848500d21c147058b5280d312141a2815d1712043c50e84d5055201a45de42a9943a2e249bf902b29d62e1c04a82a9088602ec8da906a8bc72e24221937f170d161624282cd17190d165388b65090a521c1a28b8909ff1dac5c6434580060d1225dc15d14e112b646690b084f32d1417e8278890b000c5ba42f585ea0a1c07187d8887f14a421dc15d1b01107e79b834080d30a1c03443378ab233a2181c0e311dd00c60188180823713fc08d89e2852f0454977429183ce0632147c10f11bd032e2bf80ca8483074c10f818c813f027c0f38ecc847b045425641f980062df20f0c00316a106c61c487b4830b000c14b415f81be3f1a003c1450b4a001c0c24145831a0604399843a800f25244268b41129221340a280070a62263c01885a500321ccc20f86b50aea1bbc14740078006263c00385a50d861ce436781f3157a1ddc10f9430828b0c2c3998a0b1682502a08cc019001e001c8ac84ae80ef143c12d407389fa144412a4009819a04ba001c23d028a057c0fc81b10eda01dc08c8765001201cc2c28303047a07843b98183000612ec21f8433141617fc0f785e311121fa40e98197043a087c15584f30cb210c42ff8115144e1be4148824127623aa4242833716b629e45d993e7173d0cde1a0861f101229ac53a8c8b14fd07e6004818080ef1db408c81150ee61d940048073066e07840c184bb0582142428181bd030206c451e89c909d610fc0fc811914c201da21fd2c9087d07f60fe8e16890b2e9c30f8a76801308f40af800886f311c4242400380060de2060c003018101be001806e84e3000c138461b80064c0a0ffc00303fd0aee00182ba80bf000c02f4135800604d209cc003027118660018cba85bb000c16e461380064e02155c003055506f600181bc840b000c1024611800632c20eec00303b9183e0018c928613000c184460d80063c12130c00304c10ace00182b2821b000c086430580060c12148c003052105fe001817e8c03000c9b9432980060ca22fdc003132517d60018f9a8abf000c2af45f3800627b20fac00303e917c60018ab88bd3000c93145e58006381a260c0030981177e0018fce8baf000c6cf436b80060daa2eac00314b9174e00192d28ba3000c728411f8006047a2e7c003149d173600186328b93000c52145c380061c6a2e0c0031ae116ee001938c8b67000c9a045b1800628622d7c00311c916b600190048b27000c4db458b80063c7a2c3c00313d516160018dea8827000c2094581800648e22bdc00323350c9e00183268ae3000c2e74569800625920fbc00303ed0a9e00182a68ac7000c91d4553800637d22a8c0032379153e00187cc8a97000c41645398006265a296c0030a5914de00187868a47000c4b645178006367228ac00326f913ce0018caa861f000c18744ef8006255a275c0031a81139e001919889a7000c38e44bb80063f5a258c0031e7112be00185cc895b000c2bd44ab8006214a254c0031c811296001873a8943000c6bc449f8006392224ac003196d124e0018e3e88c7000c6664455800639ca229c0031969113e0018ca0825f000c097421180060842161c00305850b0600182c0858b000c72242bd8006390a14ac0031ab509460018cd88433000c68a42158006368a105c0031a95081e0018d0283e3)) (q (ReplayFast.packedGroup 6 0x9c29a800706020d62003c53502fe12942ac80068603515c002911c819f02d406780b5060214d41acc5fb04b50c063978f1a84f733a46d480b31a6109c629a870b004e02d43af8007094a25ac2dd40cf8a1e21345dd40b5816a009c6eb80cf04e2009c42680cf08ea4dc42f689ba84e3156404e40cf816a009c6eb860f040a14d42d08d9b1e160d64399884d02420d6c2af8b930122033c6a840b5804e00541858301016a01fc11282c70eb609c424080b31aaa355c33a82af08da043c110873f1a9909c61388559057509c63ad8535061602d403f82c7004e15a413840b5804e04ac6b38559016a166c2d39370816b009c0958d670ab20de405a850f1e4219b41e440b58256009c6b3855906f2150413d830b0a6a0f24385866d016a144a1e4c12b004e359c2ac847502d614d43cb827087371cbc4f14395a8ba0c8214ac3c9001a0e541e4800d0f36341c1cd82948f370e4c1cc8d088c1b167c2018d9a840712a41018d4e8a9700bc10d80430c1a031c2a543959cbe342c1ca8e5a8f2f15a42ec86ba816b02d442a4793860200520fdc4db03f51e46201939e85970b2c00a438387063b744dc84e3262907fe0ff8e60825b04b49bb86f688c31184006478f83d206323c5c52f04b5080e1018de4836f04542be85f71651067e3b1832081ef03dc0cf81b71a151ce608a81d6817302e42424699821e04bc01784b08bdf2d1c00645c1859a2b5217cc2ed05f21a62114c1f90ca608a43154207840e0c8a2c1c21b11e9051e2a181468a5b150c281864f0d7a2622250c4af0a921e32184c16b0a66180418442959cb20e6472f425189ba1fc43c641f182d61bac3ab9237282e1a9a0adc1f104a202bc0ad41f1816202cc0f8421984320a5425045118a5e4414296825a852b02c4056829481a71424281851101a50f2e1e5800c88431aec2104405880a0b1c32744218a6212920a1c5a10bfe050a0a3c717022a03f200ac0c90842160c34883ff092a17043c280150c1e02742f7872f01fa051c0b045ef892a10842c180c907fe1a443c285c1002a06342d0809d00322aec3278a3d0bde1ce470f40158bfe01fc11281f3044200523c2c4311789005600a864f0f032cf43c084f28b0710842e080c9061601fc15d8559004e001c255864f04421704185822500fe101470f44ab8a620b1c25244218b820324210830b0956009c15d822500fe156432784050442387a255c5c108420c2c03f82c703020324236817f028e127e2ac8160884312542e080c9093e063427985ff00fe10840f98b3d0955127e24a849f095712ac320449f8b42127c30784ab1b361cd43998f0b041602441ac835b024243bc2af8b9289571a44064449f81921a446eb446788ce0032138c84d26e1081e138849e807b160c01e411789e6144a064c207057a02cc105407b80f63412036c1810b3a1dea030c0c900da0184097802f0aa2045c25585398da21bf226fc4f904a912ae0b98505095503266b3812f019205a44e185388193359c039806d00c203241128e1f0df90d2e348864e82d308840c641599c3e193a064c3270c020632036c12f00da18042c0851126f63c640ac40a78032359c47e8471069501b60c691cd00da1d6c3c782c90b663694a4a83a280db160406481810c6a06342ff80190b0204bc017857f008a010428285350f15018648780c90f0a0604030806d0c6a1e42036c90f0f0a06040308529025e00bc26f806d0f26029c3bd406d880605a40364793a17e01b226fc55b09be01b23c8c90f003204bc017857f008a01040c681810bfe14a429f878b952604d2030c90f0f0a0634089801b00c21e3c3c5818d1ace02ac112802723be1dac3bd478f8442359a3c5c7850302165c0c6890f01920b2467d836b0a461a7c28b81850f13000456542c9843a359a030c5290f0a06040028061014f16742cf82c880c3243c3c2850b022a144400d8113031a14fc6b382211b4a029c11281810bfe006445c8f150eb2137c0308ce88f0f07a445c4785825e18049bd8f170c0214a42d382c9a45e04d2064c115022604bc2ea86010192061c164830a8cf31b4432741318d1a165c09842c5896e1dd402742718ce60b120e0c3c904e20032001c1c10005198633c82cf0cc10ae632282b88f070b5405147818e2214d42fd932a8eff11e48a3477d8c7206023bdc181259e06323bbd27d00191dce031800c8edb033412d46fd804e193a355c6fd0d5623ea3b3c6ef29551d967e6906a8ec30e0c006475da02e003225dc61709751d2626f800c888311043e4884320d51976112818c883b197483986b88007000c20e465f8006197a3a3c00327f90226001808887f7000c1fd41bf800606fa092c00302490a2600182888747000c1d145bb800616ea39fc0031541018600180608e77000c984473980064c8a39bc003249515a600185688e63000c983472b8006479a394c00313211c9e0018aee82c3000c0b0471d8006257a38dc003185d1c660018aea8e03000c61346df80062dda36ec00315311b6e0018bca8daf000c5bc46cf800630e2366c00315d91b260018bee8d8f000c54d46c180062f3235fc00318651ae60018bf08d6b000c5e746b1800630da356c00318591a7e0018ac68d33000c52a469580062bc233ec003145919e60018a308ccb000c5b1466380062fb2330c003143519760018bf28cb7) (q (ReplayFast.packedGroup 6 0x18541a043f593fa2db4013801e865f1e841a0424f88be0cbc24e8896833f1d841d5416590c60602083c263075502c62e383aa80af0bcc143832f0fee3bb49f28099106e05943fd8fad0ff21fd49b08107020a13c42748103298252b409d824f0af23fb404684d100ae02c405683f50ad206940cf8d5e87eb0fe41fa858d0686203a2bcc5290ed915a63b18c068acf1d84216455f90ce008413390f6875b014c00a41938a324cca00fc0e303360a1c1d680cd0a8e007c0b0812e803f066c22c819305da0a1c07183ad019a043c2fa824f09aa157c175853704b614d40cd8e1f0c8e2dc400f8b668abf151c8ab864f0a23043c29a825a8a070d6c1e544f388f20942275c1dd09c709743b0800c89b702a481544c3869e1212260c28701c6016c989427384e6201225fc3df013d12ae3b084288913148485b4475800e12221dfc541077d10661d7841888e712fc83b42858a0a0a12236c53f0efd0dfe0b7837e886b10d432640bf817e1b5a16cc00705b111a61d7851081a713f40694423800e1982210c3af08410ace29984228403080415940558a32015221cc51509810b8e0038438803b00741714465800e1df222dc0070b0902de05b820c8183001c0604433800e10ca109c00704250f960038aba87c7001c2c943d9800e159a1eac0070e6d0f3600389e88793001c4ea43c7800e234a1e2c00712d10f060038578877b001c31e4003800e000a16fc00705bd0eee00386408773001c4c443b7800e130a1dac00714790ece0038a0a8763001c31243af800e18e21c8c39108e50db61c8836c86e70e441b9436f87220dba006c3cd00190eae1e2800c87530f1c006436586ca00321d3c3b500190e6e1db800c86bb0d74006436186c200321ccc3b900190e5e1d7800c87270eac0064387875200321c2c3a700190e0e2f5800c8703179c006406580ca00321bcc5dd00190d7e1af800c86cf0d9c006435b8bb20032194c3b100190c5e2f0800c86030ef400642dd87660032163c3c100190abe1dd800c84e3136c0064267870e0032131c38500190976271800c84871b6412e4071800e01c2108c0070cb106460c889c883eb001c0fa420382da160a0fdcead0206096a0f9c1e503ad07be25c92fc83bb17b400641cd88d200320dec37726410696232800c830f061c66d80af19c9061e05880b31a5505d66bd8d5f015a346a08ec7890d3d045e031800702d600e42d390ef1e06351c08b8863039a1da435e84970ed607d41c0811d1f1a30ec0a283d5071e51920a2c0070d76061a08ec039022e07343b4876b1e06018c08e84bf0a8211c46e9411d800e00e42d38d4721de1af475c820d0e22045c0e6816b03ea1da43b584971e06018c0ba83a71e4e030c08e81452399068e07884ae830f15e42524117822e05fe01c90a710c5045e0b585a721de00e46a38f0309b6045a0bac00709b605ac79983cd05b20e1c0638021022617dc040812a828b51940b083e310cd045e00386bd03ea1bda044c50504b5018e03180890301042e133931e80c7201c1d583b70066001c31a8d47130202246ed86bd022e006400380630f3a06940858f2702370a443ba406389b63e7400c8479000e069431a8625030a018c397810b1526030c0108ee50421045e003863509b6189408b40899bb6001c2d390ef1e06136c044862501a2045e35e832a821714fc28085030a0a150408580b58a8a14fc0b0408986163c0c87780330b4e351c0b5800710c6018c041c3d9095d001e041830b0302001c29a8089094a0b1c58f81fb02310226041830b03020abc42a817f000e258c01882dd0a6a25242d285bb095e061c3b785590aae2844240840f02ea3baa041c089016a17fc0f9808310aa001c29a872f07ca0aac08b40898112063205ac00707ca02d2067c263057902d63b580b50366009c0de80cf032213ac15584f30e22063408d840704060e4c00690190be2051400c800709c60f141c285cd04864fc40ee40cf83460adc0548382816b1a440c681ef09e6006400380b5019e11c40de831301520a3c01781dc837b06342ff81610b610646003859712c60aac279818d0bfe06443478d9b07fe2cf40038963031a13cc155853507350646013800712c606342ff85971b3614d40c885d5210e0ef458f4191800e258c0c685ff0b6213cc0ee8121005e165c6cd82ab00321c440f7854b298a064411281010ebe0c5c0b04191800e064485285ed1b75064611a831302871dac0b0408987ca001e0038027030206342ff80891b36165c2cf829526e2001c0c0818d0bfe009c0448d9b0b2e14d42cf829509e60aac3978559239a278a044c0070302063427982ab0a6a0e6c0038181011202d61ff80b4819f15640494089800e06040c68027002a06cc09582250442033c20082950ed6022437981bd064a41a2067c007031a04ac03f85d5016b0aac3c040078a6a02d40c880070a8214d439780cf0bf60772067c0b5000e0f6c2a0872f187e05ac067812b177600e447e40cf800e1cbc05a820526de043c1ed8781002a249439986230c1609c4013843108ba116c306800d239218440cd832907320e5c09086831556157c4378c0f1d623202003c0b50a6a033c0038d670ab209d4180872f07fe1e040a1860f0a260d660878160860314d40c8c30b055e0642003c0b5000e1cbc396830b00fe12aa003c0cf016a) (ReplayFast.packedGroup 6 0xebc3b587690fca0e4216fc0190d76098c369927f29a90b461d7830a84f7457c265424b886e0f4c1f9887b0fea0ddc4388fcb001908ae18a8008844f243400441c38d9e3fec360419d805e52720c3c3130b9d05d60f28008810f11fc283850b010e0082091c4fb0a1a129208fc22302ad042e399830a82030b7c00440e98b4e0dca057ccd5015e337a05cc12f0c8a027601b81348127061c0ba407d890a02e422b8339088d01d6131800c807b00f416886d6807b001c5d1402580ea09ec09f8ce9012600946d68d950ce21a4c01e8daa80eb0094348827a804b009403e807501031684219820c80fb018403e819b193a327c01288b5013a020413d8d6703ba1b9c9ba87f1061102760cd807d004a0184674827b08621e143b58075038622d40ee86eb1d0e3a3402e8721141901d603e8daf012633a404e813f00e9020603080930de21bd40ec40759b2e365403a8d3080fb024c012806104f6359c00c811f0b421a241ec817b041a08ac6d2822701020974115868907b217e4212807d09de0674080866f0b7e0f2a040c6890b42100c08b91ca80fb048c004807d089e0a7464d407d884a042c03e801701d101f64d88689084a092c01086a500fa020407e85132396149c238410b936200440258047048a042c97b42279ace1a242d085f9084a00642ae83910a7e15541848275042b22e43f8419d8e9a1d4421c8a2f0585047e18e8d668127359c0308025033a08742d0809d02f608546cb8d67009200641138199032a369408f831a804b359c0c6821d1ace063409f82251b5e36546c9809319d21efc09f802481d303a405543e7896e131c1d543ad88b22e5219cc2eb053a174c004431b853a0022171c22506750aee01383ba854f14a43a4855a85431ce415080088413223c035419d85920c2a09fc1a900c1048e15381830011022627b808881f30a4c0ce405586b6041a004c9fd0012015491e40f59f762b0a004c055158a27f4332828b01ea2db41a08e9708b2211c06e8fad02c2002407c40f593fa1994145801b0ec629b419c8b7281bb1354145906b0eca211c42782eb1f5a1e7c87f8b1d01ba24f205ec97d0ec236ec03384290a0e223a02cc09500af32cc1a04055817a53ac02a80570cc614cc32d89fd004e066c07a8b6d1d2e211c7d688431dda116405e82930daa058431985e90ac604bc06f8103019a3e2c09f81dd083a0bac783878c80af27f4013819b01ea2db474b88471f5a02f402c812302c204bc0668a6d01be3e2c02b4123a9d602f207ac05516ce02f4270866501ea14fc14986d500b2048c0ca81d911d2074c447817b2939048e02c866501ea048c00c80bd0ed613843b1853f05261b540d281950b0e0764474869d111e16bc03282b3003a1e3406d4123817a138414986d50dee199407ac055004e066c0ee845716ce27f402e801b0ec614a45368b73294a2da41ed845d081616346844059804e001c02c864f13fa066c02c8b6d01ea048c04a860b017a10240b082ba824735b44628209075903d600380590c9e01640cd89fd16da3a5c424887508b219fc32384d51556171c05e829301ea3d2ca75914b26220584787925c81eb02f4149936680b3066c05e8293000e01544fe876309c203d430f86630e62185c02c86c9024611740ee876107563d2c1a7835d0d521ae4268851e80b3001c30f87630c42016404d801b0c6503d6003805501ea0fd46028003000e0b8c0cd89fd09c20cb43fb918b1816048c9a2845d0ec2057482f8f9515290b8e39d801b152903d6270819b017a0a4c36a82d10c2e0c8c1d980f507ce0cb207ac61705261fe43fe8f5910ea1c943548f4b0b8e209c0ee405580aa27f407a8b6d090e176402a40f580aa0fa43b882e30776000c19140558cca01542c980bd00af0a4c0ee94eb032a2d240b081d91e2605ec28b87730afe0c6c2c086fc80ab199402a8fad108e374407a8b6c80ab015c5a789fd0b262db402a802703360174462809507d24dd438f844b1b520584204864e81eb000405ec057169d01561a0866500aa015c3b58001178d015633880f5089627f402e84d707d22db49ba928f118a211c04a8813017a01541a88b7113fa017402b8869178253ac1cfc1611b5101564fe84d7251e211c40988450fea1464225805d00aa0fcc1cf83d106ee10a45b440bd93fa135c5b6928f108e204c02e80bd118a025433883e926ea112c33983f1133215341cf80cd06ee04bc0b0810f04b613ec29a8429181503d622589fd00ba135c332834101ea164c5b6928f017a211c1f890c28b27015c2d88b4e87eb1d8c3b58c1c81eb112c4fe805d09ae1a0c555886f10f22db477688170b2614a43b183a501ea0d3c1a880cd0036096c90b8a8f0206304c17b900c80af009c4fe866507ea1d8c02b863f16e5015e02b8a6d0cca0fd43b1819b13fa1dac0ae8c1d20ba22a479a84611815107612e86b90a8e27f483588471f5a135420e80fb10b20d3c02986a920820f2a02bc05707ea199202bc9fd00ae199203bc4fb00ed176602984e88b9b0eac031800c8b77218c90a937b233d110622083408b63000433245938f56205c8b5458d8066470c180949d0dce139228fc51f10690dbe019836e8b0b18241014583911e132c035839286b317d41ac812e8af319c432744c38b8e130a2b4c631033513a6001801488bf0ddc813876087f3))))) (q (q (q (ReplayFast.packedGroup 6 0x2a402740a1809e02a414c809f809e01f426384bd021e0554094808500fe006c26484b702de15140c0803511c2312c1e78ee50d161d34327800703cd0216027807d098e02a404286870d2210b2042c07d009e01fc054801b180205bc07784c9098e12dc3278007075e1ccc0f38867006e00bc9d1812b05b24dd4281407f809e01f400c80a10382219a027c071009e01f407680c30992131c25e84b7021e151400d8019031a00d4470802708e201fc0a484b080ff063418585a11b9604ac7868067293a073c2e64071809e01f407680ef0186043c038814904ae160434c80350592060403085ff03aa07443a3946a80e3043c0aa812902de006c027808500fa03b426484c7097a12dc2a2807f005e527447081e7013e060409883bb00e21a441f3409f805e01f40768067099212dc0e581cf12921bda03fc12b188211c4348869303020f2c01a884d013e2382027c07d0992131c25e84b7021e151403f815502ba07b4027803711c20acc1be8607097e001c013864f0e9a3ebc07e81811386169c10140fd8b3e0ef2027c10f00fe05540ae853300fa03bc26484c7097a12dc2a2804f05660df488b92270e5e181c348834b0722051c3a684bf1f5e06d420c83bd0dee0f2c0e48216809f043c03f815503da0574299807d01de132426384bd096e219c01a802f030203042a2812b0d220ffc07e834b07221d3408583cb009e3eba0c1c29d1a25042e205839103d503e60b583b702ad01fe03e814906a501f6013819b271e3a7403a802f1b7601f40e580f9007e52740948c23021e15140c6818100fe095c2ff847f018e097437484cb07260e5c3b0822505a2060c0ac8009137a0adc03780f39c560a6c727407d81f203cc03e40f9a71e01d401f802f293a07746dd40f3a71e01d40178dbb038a11ba03ec02701b201f4a0b8075271e00bc01f949d1846043c0cd93f1002e11fc07c825d01e613143b0818300121bdc085864f284e1a6c11282771c4e154c129818701c2393a0c3c44508b22f7a085c73305c6042a079c16b0756238407990ee81f300bc1cb82c702d6005c23f88e1015211c4079c0c10cf101f69c78075005e074c6dd4075a71e02a4013801918464e3c07c803500fa01d4060872f0e1e1c34238830b044a061a03ac07d021e308c06c9159004e03e4a0b818309d200d400c8e9d0252193c38987150e9a03cc04082c1021e151403a40f380320c2c19382a9045e0664466407d821e308c06c9159004e4e3c07c9417030613a412c803503363a7409485450a26081c06085870c9e0564368822506160c9c07980fd03e201f2103c085231e0c2a07cc0d9271e009c1038e9d02520254611810f0a8a06340c0865d043a03e40ac800701820adc23883051982144a07cc5ff03364564066872f080a193c0f2874b0e26002407c92eb05020b7c1668bb1141a007c5af42df83c207e432980e319660f5c34f82830fd10b46060872f12350b06238818786761d5c0c4418383060b04202818684c7194c1668a0c83d707741e540758a1a1424327871300ea0e440f5823680eb14244de8f1b006e167c46683730bc616dc03a42378c9e0974762420798464e3c08784950192151405482070de21b9c8a88354840f032401384710182081c327874d044a03f41854207819211c4060819b046e081c368834a846f005400c84710722030412e864f1c3e535438981eb870a098c25641c1806a063207cc445017d036608780d701b2006445640b9803211e43c682510ee61ba40ec407d80fa0702039c2d10ac2048c16f8027091a15ac039832b03360d7406c852b0172006c3b1812108da1be40f58f190396342407c812b00ba27ec0d88095141e1b2c7b588c113b507ae09182df004e1d8c06082d10a5602e4090846d1faa14fc2b58561077a123400c81eb0da611e411b878c85cf223c095407382460b7c01386d30ad615841de835d069e0b4406c80cd0a56182c2b680c10032171c2dc87571e3201cc05c87631dc2048423686f91faa0b9c3ba81eb83d60632173c19b0d0621bc4398f73211a283c4fd8f710ca501ce09182df004e1b4c23c848d01b215b400c856b0eae0d742b083bd0a5a08248a8840105ce01cc0b08149024e3422173c5f7024236a216fcd6105a3124491380190a56102c280878d08f21b4c2478237911e05ee279812a824715b42b080c102461b0c2959105081a124412d4123881a05ec2b68123003215ac3ab417b83022134091817b0ad615842f1832b0396084e185833b03eb089409541658e9213641b9404d806e15842e2804d04c61e341b94135881a003c00b83df12de0b9a091c1650819030606083af003225c4109910508d2141c28083dd024617d431786ed0dc200dc11b826327790306060853108ca169413a81f507fa00e416881a505ba0d7409a8545021e17d416f851285a311940fa80390182169411b849706e507d618a83af0a9e1564232833d006a03049bd834707ba143c298911705a205841bf81f504c60de4370919683eb0064317413582c204d2060c0c108ca218c1f140c1875e16b406081458ab2158a060c31d075e048c1a383b90e1e00640608531004e1d5c1af8369028a07d418d435f863a0f1c1d78123000e0d1c01b852306e50c761e383af02460d1c01b83b90a62006412e835d070a0d7c93f81f529a90c6e1c78390862b) (ReplayFast.packedGroup 6 0xa142a1874f080d065e0c380330a5e003c148878f003201cc010801900a2045c0cb8199917213920cbc0450082014408b801901721414549419591720a120c3c051001e06340bfc221025504f6013863a813b003c0288135013a086c0c641358066029e0c6821d02550276053816d00a2045c00783c3031a087404e84af008604aa04ec00f031a08740c08051022e0f0c148816d027a06640cb878d004215fc0438373252e02740618401012602d41c982af026a132a09ec00f031a087402889770125029e17580a700a2003c087804f0bea06040c6825b043a14bc4c0812a814f04f40d0819915860be40538008827b0bac0b68051022e003c3c7812d027a06548ab81e5031904f617583a30afa1472096c6090279045e2cf85990675029e486817e80a3020c02880a7034a167c0e6818703d21dac31d40f78592045a062c59f01b102e629781ba80a3029c1d3839b001e061c2e48051043a045c0b080a9037d014600785c9030e07a40b780a7074e0e141cd82dd01724b1c0ea821f0436014406283670afe03dc3ac8d9109fa14341df81be81ef029c1cd800f074e02e437481da818b05bc2c24051830e029c1cd83a7001e02e40ea821f0b9201441c2802708e210bc27d850d0382167c2d184a50c9d02e60538051001e172407b818703ca02e43c8818081730e141cd8367006e06040e085370d2211c43bd842f0e6a088c33680c502590146053835d004e11c400782dd07360e9c07b818703ce07941b281c902de0e140e881d50a5e02e4039825b11fa3b4c02841d1814e0d740138471001e0e6c1d380f7030e079c0f28365039205bc1c2821d043610bc1e784fb0a1e06ea0e4c16f043e088c11281d5051e009c238866d025b0e8c03d40f191722382028cf9d0f1a014407881850259070628784fb22aa096a0dfc02708e106ee0b08254830f003c0c6417f8562197a07bc0a7074e0e6c00780f719f504e629b825b0a6a056207bc00f014e0b741c2839b074e04e466380f704de06a40c24139998a32a40dd8c8c8247170434f411783aa018206cc47922aa09fa06bc1810b3e1dec24b836c8173143c08882e8816f013c0b040a7804e029c00785c926e9029e041859f08060dc41b685590271027604e812e8107003c0c0403988a20eb2007c083001e045c01180b702d600e42d383c321de0dc44318275004e01cc05c80d7014e1dcc26940d79696058205cd1cb257208c41198197032a15fc124830f1e19020e011817f0106003c01c85a70786008c877837104e2045c4318275004e14fc05b816b23963c342bf8121032e097c24c82310dca1fc2041c02321de169c01c83710a7e0f0c431816b0bd2134c09782b90ee64c346b38049017101ce00880d7095d003e03980230b4e00e41b883c310c605ac1858083001e03646b385590255036629f802321de169c01c837104e209d40b587870fe1003e0078011037e00940b080750abd020e185802321de169c01c83c302d6020a039c02321de169c01c83710786218c0b587730941008e43180390b4e05ac0118073025e17d408780d90ee60114020816106e6061c77040d981b2048c201812a824701cc2fa810f025e058409785f50a1e15644b840d980e617d40878089025e008c2d3803910c609d40b5804902c205943f880d906e63bd437186e503b103660d291050c4e22e2039c0230b4e00e4810848d00e603642018011096200940b58285061605ac3c340d9804601cc810835d004e066c22b8da880e70484011902106ba1234013800f0b4e00e41e1827502d602d4039815d10ce03640a681c107fa0e44289838b27ea048c26541c18046408424684910b4e218c13a816b03820f7445c82e6838325c4313812b039e03441954073804e066c011902106ba115c05a8121091a12442d380390786218c13a816b02c2127c03981c103a204d40e441d18046169c13a816b07ba22e40e4c7f1025507060b581cf01a2139409a83dd065504d64b881eb0a25048e35081c081df132c28982b50eaa03ba011c5a700720f0c0b584af00460dcc3c681230c621522091c0390b4e0f0c0b584af00460dcc3c68309022e048ca4e8135041a0df4313819b00ea058429f8457019201cc68488db00ba098c0044075829201d2091c16b0072169c1e184af00460dcc3c684030a91046618f864e804700e42d383c302d612bc2bf811704ea0d7493f8023023206941fe8385046d046601c85a7078605ac257835d24fe008c0918627039204640e841eb8d4223320e8c0390b4e0f0c0b584af06120d7493f812b00ea02ac1a484e280eb053403a41c990c6169c13a816b039e0abc1c980d111721bdc39584ca824700e42d383c302d612bc1ae927f10c609d44b8850107ba048c1c988b9055e132a091c1dd0425008e1ae94170b4e00e41e1811710c605ac318846707060c2c19d897102463c6c302850111721a9c2f186ef043e008c0ec41238246103c1ee818e8383180c2de8574836b0d6c2ba41878b0e22e20aac6f7070e132a0a8c3a109360e9208bc0c1022d04c60138080821708f400440ef8d424a6203fc285096101f60178284809f01f4263804f0036028400480ed021601fc2b8858b25f2193a03fc10b021e03b40aa812900fe05bc027807d01de030c25e8545049a4dbc7728867006a05442b280270ef5042e050810081db)) (q (ReplayFast.packedGroup 6 0x223a005c01300165272013c027013e020402880190b0e15642aa85630a9e04bc31b80e880f7455c190807a817302ac78a80131171027e013801b08ba14fc299808100a200642ac85550a9e17a42a886370c4e22e478a8d66804f009c00c809f00c202e401240e9805e065205cc7730219027e1ac802708ce0584027831f0182193a013c53301020144013839107b6104431b80b902c2043c2fa804f013e00bca4e814b0c4e0e2c009854101dd02e604f80810a660144013839107b610441d7812f005e52741c5803f085e19b41a5409f804a14cc0408051004e0e441ed8411075e058408785f5009e05341a5874f0ea64d2a040c027024602040c08533013e096c01a8113000e193c1c883db1802104405c80e8824714cc04f825b0ac6044c00384670c9e058418f804e813f02040c0830b0a66027a089c08103020c2c2998145013f143c0898115264e259a040c027033614cc00c80810ab2069422e801b121e15ec091811302a604342ea83e523dd0206003834b0da2150c01385330102063415581470baa054c4f1894b026605843a7809e81031b441d983b50032168423a808111ee3d940878297001205842eb4123802a001c00482cb059e18b421182690d61000e14c800281fb0f2407e8484823707f46ab40cf83660204067411989f2141c20541178e920ea2041c083081903ce20689430bc903be549902081db184c206405584ba015206bc06f1c5a03cc33b8e3105363952064c013006606641b940a78a66189c23d409d911e5272026c0a10099022619f800880d734240c18218809b022403b853704fe043c2898535023204e2002c051001e0014025804d006604d467d404d80a2012c19d809d009a01ac039c53f0a861bf2035c0510096045c007878f00d601cc00c818a80e70144007878f00e6045c00c88b880e701cc0028051013a045c2f181a90b0501ce007804b000a01ac0dc809d00a2045c2f181a90f1e131c26480410b8a06140c7826b031a090c11a406b80a2027408b8005001e029c2b681a1031a06a42f1806b00864bec0b68072814f014408b80050352178c04e800f0f1e05b445c80a7008615d40d3847d0236132a053c4c70972160a04ec0510096001400780a719f501ce43280c300e501ae007847f10ca0632026c3af00c5012e0268051022e003c3c78019009611e423e83730369012e007800500a2045c026806b01921bac8f5878f003222e40c681e700960dcca5582510255012e0288117009a027400c800f0f1e0014025806b0dd60d6c1c0835d0842193c0dd812c8193014408b8005009a01ac007878f003222e42f181a90602470c23c82090de632b2035c00f031a06a4028821d0256010c0358300813b013402881170bc60014007878f1bb60dd41b8847906b602740b688b90aea1adc379816d0352003c647815505220b1204ec04d00a2045c1ba8ddb000a003c8f586e70dd60064a55829102f50136025800500a2003c0198037026a06040c381ad0d1a066c69994a11bfa14dc1568159064a0ebc0fc844d0dbd012e0028051022e003c3c7876b009600cc01b8135030206340d681e5009a0d8409e404d809a1dc406b404d8ed606a43b8819b06661bcc0d894a1087a02fa025c4e100a2003c3c78117000a06a400c88b90ec614fc0268373031a1dc423c81e706661bac2db82c510ce1dd47d4804b0fe2457a026c38709c2003c3c78051022e00140d48019117214fc1ad857508fa132c1808763031a079c0f288e1058a1dd419091571bf9012e11a823103ce07943ba8320808f018c3bd4005801e1e3c0288117013a03bc4f9822f03ce011c02580ed1336009c002404b9172062c2a1812d1c3e12d40268536800b066c037833b001208d44f981170192050c1d18123000a00fc02583730bc60032091c197024606ac1d7836d09c602aa0d5c19b0c760d8422b8e4e82470dd42328122832f00cc6dd414383aa00cc01f8981079a0dcc3278393209202aa064c4dd0192074c0ea86ef007e24e2064c0610286048a039c3c3095d011e076809d01de08bc0f3899b046a27cc0288117001e1e3c0df8197070e0324297836500e6008445c804708f23b843f8850501710326028830101920e1c0078181001206ac94b846503ba048a0d5c051022e06fc044827f00ee109c10a80aa832f003c0c080ed013a03bc4cd822f03ce08d4028811703560db48e18373032e18c401b84c50b72066c19985370eb2115c1ab91571c9d06ae0288117013a03bc11a822f03ce03b40df800f030227cc3c7852f038207240448ef504b6143c0e6857f015606ac21385b90aea105c0e8c0272571073602382fa839311e43c68047009602d445c84ca8383134c01f8024837f12cc1cc8197091a03c4097419786da0dcc82f8005015503c626c816081db0274077899b001208d4007878f01da043c2fa8051022e003c3c5837500660604064825b0a6a18ec07881d5024503c6007868d030103be04e8051001e1e3c0cb8291037603bc0c38479022e00cc1b882710726006407840ef8a5e11e4087800f052215140288353031a119400c85f5029605340c0812b0f1a1234200804501dd065e04e81970377003c3c78187001e06340b78051022e00cc8e183c306e60dd419d818b055e0e4c2328631037614fc45c8285099649fc12d41bb867600cc08b88b90c9e) (q (ReplayFast.packedGroup 6 0x260048015004e00f40078295002600f401180270012003c30d8035081a18dc08c80a70081004e01e80850046009c004800f0c3600d42068637137a149408c8f491f8a489c0fb816b014e14fc00a8749090a0f9c45c8013017200fc068878d038a0074a0b822d048a07ca01ec0270012008c053853f031a05bc024803d000a00cc32e80830c6e059445c82850bea01141c9806b0096021c50f406b807a01141ae8009004601240198027031a020c31b816502de029c45c8285204217d2022c023004e00f402480330012020c31b80a70192527201ec0490012009c01180a7081a046430d8637005e00f4020d49d0022010426c80da8083008c29f8012807b010401380230a4a102c1ed850f02320d0401e87630469010601180270092186c0178009031a103431b8119137a05d40b780a70a7e0d0400a80410e92041c45c8013007e233402580c70d4e1bbc0e9821b01ad01060138009031a103401180490c3600bc31b816f014e14fca4e8045008203ba024c009002a009c024800505290126013865d025500fe01380090046029c29f81190092186a011c3410182008c0378009000a021401381610a660dac205402381820d042bc86d1007e02140048015004e02cc334866d02c214cc1ac822706d6158c4b8840b0a1618dc00780370cba178c05b8023012603dc19c806b1a2602ba05bc0370012003c0428015016e49244478241052609ea059c009004e00144de8758810b00240428005001e03041a9801b016601bc2b4811e810b00240608027081a26f42b48217003615e418f80850c3502de4be82af02e5007600e925b004102ce05b835880df1d4c2bc400980120d0201ec015004e09741d54009802a009c06980cf0012063430c821d0cee046c0374009804e034c067845908ae11140f585330166005406081b1046e17fc2cf80fd0376489c4de861b07b6051c004802f007a06e40e9804504ae2bf2069c02701d902ce00a802701a6033c078818d0c3208742d086771aae106c0598d0e81e3009c29980d3019e115c22281eb002a08dc2ff859f01fa06ec91389bd0c360f9c01783db06d6051c01e8011008a076412b8160807b006400a80270042031c01e8207027201ba069c02701e612040c0830b0396079a055c28b00b63402025c29100410126017801300cd008e0ad8218802b00541a080f90b2e008c0d381c10412009c0c68231038e27d200ac0c1068200fc07c8023034e081400a403f8a7e150c2bc401581f20d042cb802301a6069c104860b0a6603c42e3802703220acc08780150622115c0674015818202ac01f8049045e0b2c00a82eb059e18b4358844520ae3b6a011c0f90b2e14cc01380a7003222e4025818d00463d249138119137a102c30d85631f8a14043788159025604cc78a404b82a2009c2998153081607d40254151804e14cc0a9840b069e03e430583410b8e014c180845702a2204c439867b0c8e00120a9c34101f2165c00c8027014e22e428385010a1a0f7c1ed836b00ee054c3788159805e22e404e801306521e349de41538182009c095817f044a04cc0ac85571e2903e6013808301e2009c185814712e103c61a080f10b6a07fc07c81a108ae009c106854107b6199c3b0914d02a6066408a85230335083607c81ff01e208cc2da8027014e04e2078c1ff01f2009c002840d01e206320ffc0f902e907de013800f041a103207cc1a101f2069c22b8027081a0d748e181e7804e1e4c09580b3044a355433a8d5681f303e4185859703ce07ac102860f0485068601381a11986330412c81f703fe05ac2cd81e703d6090a12cc1a1004e12040d3c597046d068612c80f104bd04ce0a6804e81e3069c29981a1022a009c0b5820d004600d42058119137a489c28081350266438c063812b004209cc03a87f101e2505a12fc17503190966013840d001e05d40ab42578e920eaa129c267079501ee14c807a84a319c46f840fd8ce203f2067c671019d0136338804c808f19c4023408585320212126c67126e90926338846a81f319c407c42478ce211c200fc2990ce2007a0acc67102b100262a5800883e707cc004406d8ce201b2122c2990729034e33880d284870d8c004423f8ce21dea0dbc1b7001108f633882a8846f19c4219405f8ce2017a11ac67108e508ce13080088403080400440bf853202fa111c2bf0011088614c8330843f19c496c421d8ce20f9210bc5f30011085633883ba842724dc00442118ce20fea104c67107b1081e2ef80088407513400441fd853217420f8c5cf001107b62e18008824b19c414c812483d719c41da41e985324e8a0f3c6710765079633883d483b3236400441d78ce242ca0eac671082507362bd8008839319c494841c18ce20f220dfc299136106ee3388210836b19c478641b18ce21a120d6c3ed001106463388190835719c4a3541a7935e00220d2d107001106864ba800883371f3c00441998a2a00220cbc67125990656338914e831f4cac004418b8ce245920c3c671099d0616004867125ad060e1e2800882f719c476c416d8a3a00220aad1cd0011054e2738008828f0a6442a41458e2200220a1c717001104e6338866e826b0b0c004413383ae002208ac115001104b611f800882470a6412241138532091a086c30d001103a61898008813f0a6419040818a864912009c0131172) (ReplayFast.packedGroup 6 0x1ac0774043859a089a01bc6f50dde14bc0158041233e003c0d6402b8dde00dc37e86f30dea0a0c06c81f90a4202e403a8655040a13344048843108a211c4148fad008618ac329810500563972021c0d90a4207e41418653020a00ac07f80e303c20a4c20480590d3d00ae06c80b900a6017402d802b0d3e024405681e3008600340de86d6820b03641418dcf11f2016c0f082930d3d01d606c94ab0ca6033447c88d71b9e0784315805321aa01d4204402b8fea0fe4244802b07ed00de03986ef006d039e447819d025d00de01b801b0c5500de3b186290df6036429083f9050600dc0f080e705fe43cc44d87f51eb2500c391869720b6428c278810504761f5c3f6815105a500de06c86e90dea1bcc1418293006e1954118865309a20a4c34f80df01b21d8c31482830172016c0b280ff0dae1e8c3d49225102a084c00a845f04ca5352118c3f903b602e474340378d3e194c3b1862901b211e491b94ab03620d3c01b86d7017205cc02d8d090eee25740288821290504a60908129032908be9ef8d8c83c708540f1422d8b3a03c2044c1b50256502a036c73300d9019e29f888f00ce00bc044409f813e124a111d487007904f62cf813d020e0b8210fc28b00b6093a10ecc010df9029671c80a50579078e10680510ec217ba057c7610419028632380b2810b0c7c041c10f0142096a01ec083007a0214057875b007201140f180ee815f040400f80d6810b0234057876b00360212057c0d70ec600f4a56876b015d03461068da8807b035c01e821d0106083401c80d1043e04ec0b0808d06f6055210fd37f008908763b5808280df01bc1a0404d84a20d02023c04d068100261a08009008d031600480c48433092c1a04215801209341a0421186820024124420d86820024123419383260d0200fc01f06810826004836e840f00242e640638012018a036c341001201b2102c6ab06810476004811c83ff002418241f78682002411f41f5801208f41a041f3868a0d020f8c00908b5017e1a0800900bd07ae183834083cf09f41a041e5846a0d020edc009057507661a080090421075e172834083ab172c1a041d398b20d02092c341001204920e8c0091119072e4128340839315bc1a041c7a5ba0d020e2d363068107061a0800903c906ee9148340837343441a041b5868200240eb41b1903a0d020d6c341001207520d5cdef0681069e7558340834749cc1a041a1918a0d020cdc341001207220ccc9ad0681065e59c8340832b0d0400481b4832322a41a0418ba94a0d020c3c883068106161ce8340828305041a0417fa3160d020bdc00903560d020b2d4410681056e276834082b30d04004819682a706541a04151a4f20d020a3c3410012062a09ec187068104e60048185068104ae00481d0823f05ec1a0411b8012246a08cd2430681045e3bc8340820f0d0400491d881fb45bc1a040fb9f4e0d0207cd065068103de0048ed281e719441a040f1801204f2077c009173503b60048a3881bb002463340d980121b7a06bc0091405034e0048a1281a300245aa40cf80122f62064c437068103062248340817b11341a040b988a20d0205bc67b068102ce33f8340815f002463640a7801228fa049c00913b102360048b94810f1a041a0408580122ab2041c009173101160048a72807b00e46d480450ed6058401e800929d62d5201ec0090ed6012c01e8bd880970c64024c04f0a210116004804500722f6c556843f18ca0374a758af8808b002401c8da9027605843b58b988087014c02e84ea80730d0400484510072001c02180411731010e004834108a21b7a020c0090682085425d40398682002401c804300821d8c01c4041869a30040b040398682002401c83410012010c022801908ae111422884310a7e14a40ae8749009219f4380871b0dba1ab406f80410e32016c041804b1792489413c849d0f46191c07d82e1019a01da041c0090682114438c86ad088a1c0422b84310db60a2419a8c0d1d5a416c3ee84d1012a040c11c8b930ace07c42dd821f023d0106004834108ae111422880490e021d8402286ad0086057436e871b0a5210c43a4853f0032077427183ab00ca003c02086db181a416c04a81750956061c0ab40498682002402285290862115c3a4804302ba14fc00c844508a2012451f8c6118da2abc3b0901101be045404181dd09c60eac029806500822f7414382f32626023426880cd000a2e4c335802881070d040048451009228fc021815d155e10c422b8749008a31b4808844518c214fc00c8afb0516016c0258bdd05e6130404684d1019a2e4c3b394ab24160d9405586e10179012e041808880930124025408380120d0436a811508ae1d843a485290a7e10c4041811709c6166401b8ed301b20d6c64c81ad04461dd2041c02f0179012e1a0800908a2280a020c0090daa0a4c0208f4a8093010c0ae80490095010676980410346120a025c34100121144539404986820024228844315960d04004843108ae1d24222845103ba012c03586d505261bdc769804904ad01ae00494ad16a9012e0048341008a11440449487173101263b08b90808b1dac1a080090071010e1a080090862116422b8451054e2e52020c009120500fe4be8d08807b03745614027805e4084a4e4023809e14da00ec0cd0111005608681f08027076c0e980432939)))) (q (q (ReplayFast.packedGroup 6 0xce01e800b01e61c0c0dd861c806300f400586bf0d82146455240078e7a002c003805900460582003c0070df9005601e80b9035200fa008c03d001601640b080b90e7a004400a801d0a3200c4561864b02021bf2018c03d001602e400e84d52352212443a88431ee6005402c80b502c21cf4488805b00ae121c04a825d00461c140e981c30ec2005c027804900ee0764050842e802f0bac0a58016803b002c0fc4015807a0044005805902c2043c05c902d09b6025400a87270d7e016c0e29316802b015c22086cc801b003402883ca8023077412e80150022002c02c8161021e1cf400e80070a6a078c242820709c612e40f28004803b195c00ac00b0e7a1c7c37e4011807a002c02c8161016a02e439e865700220124175814b01d21c1400a876104ba005c4508f8f20d607e200bc7430e8a1b1432382d6802b058408780b5041a054c03185350ee6019412e81dd23920eac25c81e506760ec4397811b01b612ba009c007002e11fc06388e110ae30ec36988b9078218bc0be85a88023002c02c8161029a0122005c0590ab200f400581c9002a0164019897d001614fc3b584e10a520074026804302ba00c404e949d00261b8436a8011001e02940f0922f0c56036c0fd404d807a02e40f38cce803b00f405c86e70dd600c404e8463130a195a005c015006625f4005876b03b604ac00e8757039e1e3a00ec08d007a010c05286fb03b60054019800b09ae13843b5853f01be013402a86f7098a1b140ad8bc900ce1e8c00e8f8a80cf2f247b988230e821d0c360864705d6109c286816c80ab00f437d85210ed6182c27085290a7e1aa4391888b244a0454044404d807a1bec29081590c163d2c354822d0b3a1c8c2fe85ff111648940db810a80871dac02186568067138400a876b00b214a40ae853f0e7a015401981dd00ca1dcc033804d01620eac0cf84c500be15fc0ca859d1bda010c149862d0d6245040a040338066019e23080670dae059401e4067807a0054029876b00b202e40ae862d0d6203cc5714033814a00f43b5873d00aa01340198317020e05ec2fe82e10b8e07ac36b404d82b2076c09e804d000900ce01e84e100aa02c4019801500b205741d5819f098a019c05380ac816312e406283aa806701640ae876b0c5a015427080150a5214fc39e8033098a1b141d58bc9022a04e2019c5290a7e05cc0338eb50066067c0924055814a00f402c855909c2005405c853f07f2334402a81dd0dce1bac2c68173245e00bc73e865480ab01642ac80550c8e0cea034c1c90079015601e80b1011a037c02c80b90ab20fe466884e1002a014c294853f0e7a09e47458115023e079402a834f00d20f4c36b40b1807a023406f805901720fe42ac8e8909c200540298761033e0d3c019833b0c8e01a427883d11d5a10a404a8dbb03ae06a4021800f1cde37cc14685890f7a05da034c03d0df614841fc83f300d2208440f87411f5a2244362849d01fe2cdc39140ad82ca1b1a053c1d50dad005601e8059002a017405c91c0802b00542ac8058814b1dac32b4015807a1dac05c80a5002a1ddc0ee91530d29005601e876b0e521cf402c808d01720574358814103aa072c68482eb2282045400a805b03da04b434a875705264132052c03d0ed614a43a4808d01720fe429086fb014a029c684805b0d9a07740218485001a131c26286f70d5203dc39181fb11161b0491281a4814f00f43a480b90ec21ddc1d481dd027a348c02d869e811b023402c40a5807a14840798219098607aa046c15d0c5501d636985db071d01a601e889b113e1fd443a83f3016e0d3c058405980d2006c02c807500d214a42f4805f025e243c0128061022200bc3b9802080d301640344075807a01d4060808d042236a2046c03d00ea0164294808d0c5a1ac407d882f113e06ac0e6408d807a135c29086fb011a037c36b803d0a760f4c07d815b1056128c27f881a811b00f4363819701e619240c381b10c8501d631580590e7a023403a86fc813f3d647678072811b023401e80c1012708546d4408d81be14a409780cd1f161e8c91281cc80eb118415340598b66055402c82fd0c5501663b581f9007a1dac2d98155017a08a2022c0b901a100f606c803d00b2023406c80410046011202cc05900ea04ec0b0405981ae024c3b1803901b20234077805905ee043420a4093813e01d2046c08d00ea024c04fc15d0089024e03a803901b2024c166871f02c2027c05280a705da033c9bf902d041a038402340a788aa02b437e40a581b20c6418f80cf0c7e037204fc07501b20b3428d832f02c20bc420f8283007203bc1758c01041a0292049c08d01b20b3403a809302ba03b401c851b065e0bac17682f10106034c05384fd26fe42ac204820d01c1023604680d90b1e03b43b18223014d023680880d880eb027c046871f013e1bf406c80e3008201d411340e3813e1c7c37e80391b5202b6600820c813f1d8c04f80ef003603641118044813f14a40e6407581b2163c02240738a721bda011c21701d2008a021c71f005500de020822680570a0c0158041006e074403986fd0086089c1669277022d010e0208283011a010c20f407380361d8c01580730526000408e80d701de110c02240738056006c3b1804100d60b34544809e80d714a40398115039a05d42ac81f5061600e46608f0a80b3) (ReplayFast.packedGroup 6 0x76c00d802b841a01a2013c02b0012118401387610dfa01bc368825d00ee10bc0f7836b0296020203bc10f001205340a784df07c100ae01380a90ec2009c0278077085e0024230802a800f087c00340ab8156001a00ec01d0442001a01ec1930079007e00f800681b3093c00340d78606001a06ac1f3000d034e17a800681a300742454001800e000401e40cf803a10d2066c17900790326a568006818f09b401e40c5807a06e400340c39e6a001a060cc1b000d02fe7058006817b064400340bb8316001a05cc2db007902de0c2803c8167007440540b1922e001a057c0fb0079023e047803c815b0d4401e40a787a600f2052c5190079028e192800681430bb4003409f803a2faa04ec01d17c50266064803c8127030401e4091812200f2046c01d15fd022e00e8c76811300745f2407f803a294203cc01d18f901d600e8c8480e70074581406d803a279a033c01d148d018e00e8a4480c300744ee405b803a283202cc01d1495015e00e8ba280ab0bc40034049803a2ac2020c01d150d00be00e8abe804f002423086fd007a009c004846102c21544004804108c2078c2a0876102c204bc01786d104ba02040b9924d05263d2c024816b02de15dc116815680930104368800908c2078c3b08161025e00bc12e8081018601fa021c01d17610106020800908c20872020c1dd001211840b08060807f00f4013c1db038d002600480270ec200fc2b382e1008204cc1b5403f8012006c0138761008612ac283807706d6013c0a5803f00dd010e00d8041009e04cc2d9806e8083006c087827f025e096c0a485350dfa09740404009802a1dac00e800914f9009e021853500aa10ec0218055004e040401e8a0901724dfc4fd80410eb6283a013c04300aa4dfc0218055004e0bac0244027800e00f4021805500ba043c29a80b929822d6c28c80f9108e204c7d6825b1f7e21a40134055807a02e43b5839e808700740048a7d0152300469286fc8083359401e403f84ba1d743738206806f007453e402b8cda1bf2004c03d0172002401581c90063003c01f8d508057001c01e8009017214f42a081db0262003c15e8cbf1cb2354470883430116023c1f783eb02ce00ac6c6853700ee00b401b82ef02120a94018881b1442025404c87b109563d5c1a880e501a900de00e80770a6e003c72c8115031e077c2fb94290fa2399443f8591045e1aca018c0070a7a042463d82a5261d00ae01e80070172002466085a102d636a42a08129005600c428686bb028a0e24177914d1c9d00c601a813102d600b406388fc805b00f405c8e11057a0a84715402b807a007405c81db026238440078e59057a36a409d8d7502c21ccc732922f0b2201e4a0b8e2a801300ac0c0803d017206cc2cf818d001234240938225000900ae01e80b91cb206040c6803d000e007405c8de7005a06cc15e802b1c9e0bbc0368e6505aa260a015c03d003a02e40d98de7057a1e0c003803d003a02e40d98d5107d60fbc2ff8de7005a058c2ca8343197e0af429e810902d2028c6ba87bb0f824c9444080e51eae1ec440d82a30e0e1c24715883d0b561abc732859d02e1007601e80b90056001c1668007003a010438f806a80570af400e8559003a14a40e68007003a0104028890f000e00f408b888b0dfe0b342908103007a12a4229813709ea082a00ec03d003a00ac05c82bc8057001c01e83f9003a0c8c38f84310062041c01585c70332080437e402b800e00f438f802b07f20074191803101e217f40838029041a10bc04a821504ba10c402081e300e6014c35480bb2226068a018c03d07f2007419185970b3a1c7c10a825d005601ca00ec01d02c2001c38f802b059a145c11586fc803b006c01e80070e3e1bf41fc80b9003a0b3408b8891112a21d440080b3065a191c1758e1f09fa020a00ec0070e3e00dc37e4015807a02e41cf4007807a00c43ad86d1000e015402b83f90a421bfc015801d206a21147ac87230d52005432a84dd246e1bdc007859903ed005601e8015003a133423b8057000e016481a88451eb203f405e86ff07f200c43ad876302c2300418f820d017e0a7c742401580b200c43b18161007a015c1fc8521000e1bfc00e9035108a3d6439186a901fa00c43ad802b0ec6300418f80bf008606142cb801480b300c43b181f9007a016412e80310eb6015c01580070dfe14841fc8763027e40d434f884503ba027a02cc03d017200c43b1809280af00c43ad865680ab001c0ed81c100060c8a026c21503ba078a022c5a1028d010e368875b028d001e003801d80621d8c0fc4007800e076c1138030802b09740394007807a151c00381150dfa00540e4801c802b151c00386fd0da2005201fc03d24d23982003c0070eb618a2019c045007900c6003862880530854057401d828605d41158134802b080c1064011807a14641e98118800f001c329400b842a1d741064007801601640b080070022017401e821501723424a75897c800f00f40058011042a017426b8059016a058405c80070e0a00cc018801d0a3246a4552884710263efc05480150c8e07bc216842b0966131422f84fb013a3ad435a4015807a002c02c81610022135c0038705006600c400e8519154a02a405c91a9108e204c4218f730e3a017410a80151586043c05a87450e820bac253804f2322083c03a80290d69)) (q (ReplayFast.packedGroup 5 0xc00080bf01a61c1411c8182801b0034007400b80160022007c00102c2055401f80010006005410a853502c200e400286d504ba006412a812f00fa01340f186f301562b5c52980b115a1000e00189cf00021dac007800900520854504825d0002029407c88431ee602a460081010a8a14d404185b3141e1c1400b400f8002043c29a820d04b6013c18f800f0002040400680a501f2210c7b98a0f00223fec50a400f94820004080800d142e028405380390eb62934062870501e605fc365825d219221bc1bb80870b8e081a006c04b0001000e001813b02c20004006875b02aa069c507400d80062822002c75b0001000e3b5800180b60004002801b006d000600081db03e20c8c00180930122031c3ca87991dda3eb40af80a3238a0332000c05b000a14a4001809300ba0004028800f1a12082426c81ac8003007400680050006024c00080ad209500760068003000a14a429f809309b2482c09081b50ab200aa006c00300ba00142948d8100a20034000847909b2467c00285291b0214fc00183370dc2039a006c0050a5236040288003015a369a000c00500061d8c03a80c300020222002c0050006010c052884b108e3eb406b805d0342025410a8009002a01bc087902b013a008c05c80d50c8e027c18f8046800b016400182150012015c0528003109621143fa803d108620a405780b7012608546d4816100ce01fc011852f0109000e016801b005a1d8c001802f000600b40138049000a02f400080408007001401680270062000c03c80c900020272001c005006200b40018053007202ec04d80eb0002033a002c02d004e018403180bb0ec601fa001c033005a1d24001878f000a00340bd8180800b00d400284b9098a000c0198291005a1d2429f8027003601ac78a807a800b099c25c8033004e000c0ff805f005a00e4294853f044e006c01a801d082a1d4c3a780050a2615fc01d8121004900d6000802c8067000c01680330ec6003c01c80450ab20a5472c86eb1d1a062405980351b1901160168027027e33a4046806d00e602ec05e80f501a100ce00781dd02d61d2424282530ab2243c300857e80631d8c016c02d004e00ca016c077004e01a4001820d1986330437e8d51011e01143a78071031a00b400785a11cb204a46c69217285200c2038c02700d2000c2ff813102f6379c72f8f250f86086c42881af1bfd01160138069041a1bf43688147033601142cf8e65031a3964059801500e2363203bc02700d2000c106802a806302cc732402b80620602001c027000600aa034c38d0132022a015c1db0055000e0ed81f10646000c08a852904aa076c2ac806880df) (q (ReplayFast.packedGroup 2 0x364060800b034e29aa005c003007e0004008800f001a015438280071586002410a804d0ee60064106809700ca00840ee825d005201440058535021e02a4433801301950026001800d00122d6c06a8b568017000429a800d03fa06fc089812303d202d42b986a30d4a002c08d4011800204040b08154801f) (ReplayFast.packedGroup 1 0x10ed6000c0028011000e002400f8bb2801300340028b60800f00fc0018011001a003c02a8705000e2b0c004804d00a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34671 : (runProg 6 (evenMask 217) (s34671,get4 s34671 0) p34671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h64 h70 h76 h78 h87 h88 h90 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34671 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1105,(R (R (R Z4982 u26 26) u76 76) u90 90),Z1105,Z1105⟩,⟨Z1975,Z5724,Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1412,Z5247,Z1412,Z1412⟩,⟨Z2155,Z5856,Z2155,Z2155⟩,⟨(R (R Z2865 u24 24) u64 64),Z7798,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4320 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1599,Z5407,Z1599,Z1599⟩,⟨(R u109 Z2319 109),(R (R Z6819 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z928,Z4540,Z928,Z928⟩,⟨(R u43 Z1802 43),(R (R Z5615 u26 26) u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2522,(R (R (R Z7176 u16 16) u24 24) u88 88),Z2522,Z2522⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1188 87),(R Z5005 u76 76),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2026,Z5756,Z2026,Z2026⟩,⟨Z2764,Z7612,Z2764,Z2764⟩⟩,⟨⟨Z341,Z3885,Z341,Z341⟩,⟨Z1471,Z5273,Z1471,Z1471⟩,⟨(R u43 Z2216 43),(R Z6260 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u78 Z698 78),(R (R Z4422 u26 26) u90 90),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1621,Z5447,Z1621,Z1621⟩,⟨(R u45 Z2337 45),Z6869,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3176⟩,⟨⟨(R u87 Z980 87),Z4607,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1860,(R (R Z5634 u26 26) u90 90),Z1860,Z1860⟩,⟨(R u113 Z2555 113),(R (R (R Z7333 u16 16) u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1296,(R Z5037 u76 76),Z1296,Z1296⟩,⟨Z2057,Z5785,Z2057,Z2057⟩,⟨Z2784,(R (R Z7653 u24 24) u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u1 Z408 1),(R Z4120 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1515,(R (R Z5314 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u107 Z2236 107),(R (R Z6470 u24 24) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2989⟩,⟨⟨(R Z748 u16 16),(R (R Z4449 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1678,Z5492,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6962 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z1014 u24 24),Z4702,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1881,Z5657,Z1881,Z1881⟩,⟨(R u113 Z2616 113),(R Z7363 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3493⟩⟩,⟨⟨⟨Z161,Z3800,Z161,Z161⟩,⟨Z1387,Z5213,Z1387,Z1387⟩,⟨Z2080,Z5822,Z2080,Z2080⟩,⟨(R u87 Z2822 87),(R (R Z7674 u24 24) u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u43 Z521 43),Z4236,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u78 Z1555 78),Z5366,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6736 u24 24) u88 88),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z4476,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1770,(R (R Z5597 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u113 Z2506 113),(R Z7012 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R Z1064 u23 23),(R (R (R Z4939 u26 26) u76 76) u90 90),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u109 Z1930 109),Z5689,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2668 124),(R (R Z7425 u24 24) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,(R (R (R Z4986 u26 26) u76 76) u90 90),Z1115,Z1115⟩,⟨Z1990,Z5734,Z1990,Z1990⟩,⟨(R u113 Z2726 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3868,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1421,Z5257,Z1421,Z1421⟩,⟨Z2178,Z5868,Z2178,Z2178⟩,⟨Z2869,Z7833,Z2869,Z2869⟩⟩,⟨⟨(R u45 Z634 45),Z4325,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1604,(R (R Z5433 u26 26) u90 90),Z1604,Z1604⟩,⟨(R u109 Z2323 109),(R (R Z6823 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3125 45)⟩,⟨⟨(R Z933 u90 90),Z4560,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1827 107),(R (R Z5620 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),(R (R Z7229 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1193 87),(R Z5011 u76 76),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2044,Z5763,Z2044,Z2044⟩,⟨Z2772,(R (R Z7635 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z346 87),Z3966,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1489,Z5281,Z1489,Z1489⟩,⟨(R u43 Z2223 43),(R (R Z6302 u24 24) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2946⟩,⟨⟨(R u78 Z710 78),(R (R Z4426 u26 26) u90 90),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R (R Z1647 u24 24) u64 64),Z5453,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6892 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z989,Z4624,Z989,Z989⟩,⟨Z1866,(R (R Z5639 u26 26) u90 90),Z1866,Z1866⟩,⟨Z2574,(R (R (R Z7337 u16 16) u24 24) u88 88),Z2574,Z2574⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1304 u90 90),(R Z5047 u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2061,Z5792,Z2061,Z2061⟩,⟨Z2789,(R (R Z7657 u24 24) u88 88),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z446 65),Z4196,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1519,(R (R Z5343 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u107 Z2240 107),(R (R Z6478 u24 24) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3016 43)⟩,⟨⟨Z755,(R (R Z4454 u26 26) u90 90),Z755,Z755⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5498,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2446,(R (R (R Z6972 u24 24) u70 70) u88 88),Z2446,Z2446⟩,Z3237⟩,⟨⟨Z1023,Z4729,Z1023,Z1023⟩,⟨Z1886,Z5662,Z1886,Z1886⟩,⟨Z2640,(R Z7380 u16 16),Z2640,Z2640⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3820,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1391,Z5221,Z1391,Z1391⟩,⟨Z2092,Z5833,Z2092,Z2092⟩,⟨(R u87 Z2831 87),(R (R Z7679 u24 24) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z551 107),Z4252,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1567 u90 90),Z5373,(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R u45 Z2301 45),(R (R (R Z6767 u16 16) u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4496,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1774,(R (R Z5601 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u113 Z2510 113),(R Z7059 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R u87 Z1072 87),(R (R (R Z4953 u26 26) u76 76) u90 90),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1943,Z5701,Z1943,Z1943⟩,⟨(R u124 Z2672 124),(R (R Z7429 u24 24) u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z4991 u76 76),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z1994 u70 70),Z5739,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2743,(R (R Z7572 u24 24) u88 88),Z2743,Z2743⟩⟩,⟨⟨(R u8 Z263 8),Z3877,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u124 Z1446 124),Z5263,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2201,(R (R (R Z6054 u24 24) u70 70) u88 88),Z2201,Z2201⟩,(R u128 Z2880 128)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4340,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1611,(R (R Z5437 u26 26) u90 90),Z1611,Z1611⟩,⟨(R u109 Z2327 109),Z6843,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z959 u23 23),Z4582,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1837,(R (R Z5625 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u49 Z2530 49),Z7279,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5019 u76 76),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2049,Z5768,Z2049,Z2049⟩,⟨Z2776,(R (R Z7640 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z360 8),(R Z4076 u76 76),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1500,Z5296,Z1500,Z1500⟩,⟨(R u107 Z2227 107),(R (R Z6404 u24 24) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R (R Z4430 u26 26) u90 90),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5460,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2363 109),(R (R (R (R Z6920 u16 16) u24 24) u70 70) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 Z3188 128)⟩,⟨⟨Z997,Z4644,Z997,Z997⟩,⟨Z1873,(R (R Z5645 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u49 Z2587 49),(R (R (R Z7341 u16 16) u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3462⟩⟩,⟨⟨⟨Z139,Z3765,Z139,Z139⟩,⟨Z1361,(R Z5056 u76 76),Z1361,Z1361⟩,⟨(R u8 Z2065 8),Z5807,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2795,(R (R Z7662 u24 24) u88 88),Z2795,Z2795⟩⟩,⟨⟨Z474,(R (R Z4204 u26 26) u90 90),Z474,Z474⟩,⟨Z1534,(R (R Z5347 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u43 Z2246 43),Z6658,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z772,(R (R Z4463 u26 26) u90 90),Z772,Z772⟩,⟨Z1742,(R (R Z5588 u26 26) u90 90),Z1742,Z1742⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6976 u24 24) u70 70) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z1036 u88 88),(R Z4925 u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1890,Z5667,Z1890,Z1890⟩,⟨(R Z2652 u60 60),(R (R Z7399 u24 24) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3521⟩⟩,⟨⟨⟨Z194,Z3827,Z194,Z194⟩,⟨Z1395,(R (R Z5238 u26 26) u90 90),Z1395,Z1395⟩,⟨(R Z2099 u72 72),Z5839,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2840,Z7769,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z558 107),Z4284,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1576,Z5380,Z1576,Z1576⟩,⟨(R u45 Z2310 45),(R Z6775 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4512,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1780,(R (R Z5606 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u113 Z2514 113),(R (R Z7109 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R u87 Z1083 87),(R Z4959 u76 76),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1962,Z5711,Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z7474,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3665,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5001 u76 76),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2018,Z5748,Z2018,Z2018⟩,⟨Z2750,(R (R Z7576 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u8 Z305 8),Z3881,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1466,Z5269,Z1466,Z1466⟩,⟨Z2206,Z6148,Z2206,Z2206⟩,Z2916⟩,⟨⟨(R u109 Z659 109),Z4365,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1615 87),(R (R Z5442 u26 26) u90 90),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2331 45),Z6856,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u87 Z969 87),Z4596,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1853,(R (R Z5630 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R Z7321 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,(R Z5031 u76 76),Z1254,Z1254⟩,⟨(R u8 Z2053 8),Z5773,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2780,(R (R Z7646 u24 24) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z4092 u76 76),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1509,Z5306,Z1509,Z1509⟩,⟨(R u107 Z2232 107),(R (R Z6459 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2978⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R (R Z4438 u26 26) u90 90),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨(R u128 Z1664 128),Z5480,(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6937 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3204⟩,⟨⟨Z1004,Z4688,Z1004,Z1004⟩,⟨Z1877,(R (R Z5652 u26 26) u90 90),Z1877,Z1877⟩,⟨(R u113 Z2604 113),(R Z7355 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3467⟩⟩,⟨⟨⟨Z156,Z3773,Z156,Z156⟩,⟨Z1382,Z5207,Z1382,Z1382⟩,⟨(R u8 Z2069 8),Z5816,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2813 u23 23),(R (R Z7667 u24 24) u88 88),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u78 Z503 78),Z4216,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u78 Z1548 78),Z5352,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2269 107),(R Z6722 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z776,(R (R Z4467 u26 26) u90 90),Z776,Z776⟩,⟨Z1755,(R (R Z5592 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u128 Z2481 128),(R (R (R Z6980 u24 24) u70 70) u88 88),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3263⟩,⟨⟨(R Z1040 u88 88),(R Z4929 u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1913,Z5682,Z1913,Z1913⟩,⟨(R u124 Z2662 124),Z7415,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3831,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1408,(R (R Z5242 u26 26) u90 90),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5848,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,Z7779,Z2852,Z2852⟩⟩,⟨⟨(R Z586 u16 16),Z4312,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1584,Z5395,Z1584,Z1584⟩,⟨(R u109 Z2314 109),Z6783,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3105⟩,⟨⟨(R Z908 u26 26),Z4524,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u43 Z1789 43),(R (R Z5610 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),Z7139,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3317⟩,⟨⟨Z1101,(R Z4964 u76 76),Z1101,Z1101⟩,⟨Z1967,Z5716,Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1112,(R (R (R Z4983 u26 26) u76 76) u90 90),Z1112,Z1112⟩,⟨Z1981,Z5728,Z1981,Z1981⟩,⟨(R u113 Z2719 113),Z7552,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1413,Z5248,Z1413,Z1413⟩,⟨Z2175,Z5859,Z2175,Z2175⟩,⟨(R (R Z2866 u24 24) u64 64),Z7803,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z618,Z4321,Z618,Z618⟩,⟨(R u87 Z1600 87),Z5417,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2320 109),(R (R Z6820 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z930 u90 90),Z4548,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1815 107),(R (R Z5616 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),(R Z7179 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3324⟩⟩,⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨(R u87 Z1189 87),(R Z5006 u76 76),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2029,Z5757,Z2029,Z2029⟩,⟨Z2768,Z7618,Z2768,Z2768⟩⟩,⟨⟨(R u87 Z342 87),Z3886,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1473,Z5275,Z1473,Z1473⟩,⟨(R u43 Z2217 43),(R Z6270 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 Z700 78),(R (R Z4423 u26 26) u90 90),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1625,Z5448,Z1625,Z1625⟩,⟨(R u109 Z2356 109),Z6870,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u87 Z981 87),Z4608,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1862,(R (R Z5636 u26 26) u90 90),Z1862,Z1862⟩,⟨(R u113 Z2556 113),(R (R (R Z7334 u16 16) u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1299,(R Z5038 u76 76),Z1299,Z1299⟩,⟨(R u8 Z2058 8),Z5788,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2785,(R (R Z7654 u24 24) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z434 65),Z4192,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1516,(R (R Z5340 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u107 Z2237 107),(R (R Z6472 u24 24) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z2997 u90 90)⟩,⟨⟨(R Z749 u16 16),(R (R Z4450 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5493,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6963 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z1015 u24 24),Z4704,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1882,Z5658,Z1882,Z1882⟩,⟨(R u113 Z2617 113),(R Z7364 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3496⟩⟩,⟨⟨⟨Z177,Z3810,Z177,Z177⟩,⟨Z1388,Z5216,Z1388,Z1388⟩,⟨Z2081,Z5828,Z2081,Z2081⟩,⟨(R u87 Z2823 87),(R (R Z7675 u24 24) u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u43 Z522 43),Z4240,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u78 Z1559 78),Z5367,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6739,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4480,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1771,(R (R Z5598 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u113 Z2507 113),(R Z7023 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R Z1065 u23 23),(R Z4941 u76 76),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1931 109),Z5691,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2669 124),(R (R Z7426 u24 24) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1121 u24 24),(R (R (R Z4987 u26 26) u76 76) u90 90),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1991 u70 70),Z5736,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2734,(R (R Z7569 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z251 8),Z3873,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1430,Z5258,Z1430,Z1430⟩,⟨Z2195,Z5871,Z2195,Z2195⟩,⟨(R u128 Z2874 128),Z7837,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u45 Z637 45),Z4326,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u87 Z1606 87),(R (R Z5434 u26 26) u90 90),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2324 109),(R (R Z6824 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z934 u90 90),Z4568,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1828 107),(R (R Z5621 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2527 49),(R (R Z7230 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1194 87),(R Z5012 u76 76),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2046,Z5764,Z2046,Z2046⟩,⟨Z2773,(R (R Z7637 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R Z348 u72 72),(R Z4056 u76 76),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1490,Z5288,Z1490,Z1490⟩,⟨(R u43 Z2224 43),(R (R Z6304 u24 24) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2952⟩,⟨⟨(R u78 Z713 78),(R (R Z4427 u26 26) u90 90),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5455,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2360 109),(R Z6893 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3184 u64 64)⟩,⟨⟨Z991,Z4628,Z991,Z991⟩,⟨Z1867,(R (R Z5641 u26 26) u90 90),Z1867,Z1867⟩,⟨Z2575,(R (R (R Z7338 u16 16) u24 24) u88 88),Z2575,Z2575⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1305 u90 90),(R Z5049 u76 76),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2062 8),Z5798,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2790,(R (R Z7658 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨Z455,(R (R Z4201 u26 26) u90 90),Z455,Z455⟩,⟨Z1521,(R (R Z5344 u26 26) u90 90),Z1521,Z1521⟩,⟨(R u107 Z2241 107),(R (R Z6484 u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z756,(R (R Z4456 u26 26) u90 90),Z756,Z756⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5501,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2456 u64 64),(R (R (R Z6973 u24 24) u70 70) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u128 Z3238 128)⟩,⟨⟨Z1029,Z4731,Z1029,Z1029⟩,⟨Z1887,Z5664,Z1887,Z1887⟩,⟨Z2647,(R Z7384 u16 16),Z2647,Z2647⟩,Z3510⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3821,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1392,(R (R Z5235 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2096,Z5834,Z2096,Z2096⟩,⟨(R u87 Z2832 87),(R (R Z7682 u24 24) u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4264 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1572,Z5374,Z1572,Z1572⟩,⟨(R u45 Z2306 45),(R Z6771 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4498,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1775,(R (R Z5602 u26 26) u90 90),Z1775,Z1775⟩,⟨(R u113 Z2511 113),(R Z7062 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z1076,(R Z4954 u76 76),Z1076,Z1076⟩,⟨Z1950,Z5707,Z1950,Z1950⟩,⟨Z2673,(R (R Z7430 u24 24) u88 88),Z2673,Z2673⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3654,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z4994 u76 76),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R Z1995 u70 70),Z5742,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2745,(R (R Z7573 u24 24) u88 88),Z2745,Z2745⟩⟩,⟨⟨(R Z272 u14 14),Z3878,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u124 Z1448 124),Z5264,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2202,(R (R (R Z6056 u24 24) u70 70) u88 88),Z2202,Z2202⟩,(R u128 Z2883 128)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4344,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1612 87),(R (R Z5438 u26 26) u90 90),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2328 109),Z6849,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z962 u23 23),Z4584,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1849,(R (R Z5626 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u49 Z2531 49),(R (R (R Z7295 u16 16) u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5020 u76 76),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2050,Z5769,Z2050,Z2050⟩,⟨Z2777,(R (R Z7643 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u8 Z366 8),(R Z4080 u76 76),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1501,Z5298,Z1501,Z1501⟩,⟨(R u107 Z2228 107),(R (R Z6456 u24 24) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z2972 u26 26) u60 60)⟩,⟨⟨(R u78 Z720 78),(R (R Z4431 u26 26) u90 90),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u128 Z1655 128),Z5462,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6928 u16 16) u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u128 Z3195 128)⟩,⟨⟨Z998,Z4648,Z998,Z998⟩,⟨Z1874,(R (R Z5646 u26 26) u90 90),Z1874,Z1874⟩,⟨(R u49 Z2588 49),(R Z7344 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3463⟩⟩,⟨⟨⟨Z141,Z3767,Z141,Z141⟩,⟨Z1362,(R (R Z5195 u26 26) u90 90),Z1362,Z1362⟩,⟨Z2066,Z5809,Z2066,Z2066⟩,⟨Z2801,(R (R Z7663 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4206,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5348 u26 26) u90 90),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u43 Z2247 43),Z6666,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z773,(R (R Z4464 u26 26) u90 90),Z773,Z773⟩,⟨Z1745,(R (R Z5589 u26 26) u90 90),Z1745,Z1745⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z6977 u24 24) u70 70) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z1037 u88 88),(R Z4926 u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z1892 45),Z5670,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2653 u60 60),Z7405,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3828,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1399,(R (R Z5239 u26 26) u90 90),Z1399,Z1399⟩,⟨(R Z2100 u72 72),Z5841,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2841,Z7770,Z2841,Z2841⟩⟩,⟨⟨(R Z559 u76 76),Z4292,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1578,Z5381,Z1578,Z1578⟩,⟨(R u45 Z2311 45),(R Z6776 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z883,Z4514,Z883,Z883⟩,⟨Z1781,(R (R Z5607 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u113 Z2515 113),(R (R Z7110 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨Z1093,(R Z4960 u76 76),Z1093,Z1093⟩,⟨Z1964,Z5712,Z1964,Z1964⟩,⟨(R u49 Z2692 49),Z7475,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3670,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1185 87),(R Z5002 u76 76),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2020,Z5749,Z2020,Z2020⟩,⟨Z2751,Z7599,Z2751,Z2751⟩⟩,⟨⟨(R u8 Z309 8),Z3882,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1467,Z5270,Z1467,Z1467⟩,⟨(R u43 Z2212 43),(R Z6244 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u109 Z660 109),Z4367,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1616 87),Z5443,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2332 45),Z6857,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3151 109)⟩,⟨⟨Z970,Z4600,Z970,Z970⟩,⟨Z1856,(R (R Z5631 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z7323 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3395⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3722,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1279 u26 26),(R Z5032 u76 76),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2054,Z5777,Z2054,Z2054⟩,⟨Z2781,(R (R Z7647 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4100 u76 76),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1510,Z5308,Z1510,Z1510⟩,⟨(R u107 Z2233 107),(R (R Z6460 u24 24) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z2983 124)⟩,⟨⟨Z724,(R (R Z4440 u26 26) u90 90),Z724,Z724⟩,⟨(R u128 Z1667 128),Z5484,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6938 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3209⟩,⟨⟨Z1005,Z4690,Z1005,Z1005⟩,⟨Z1878,Z5653,Z1878,Z1878⟩,⟨(R u113 Z2605 113),(R Z7358 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3774,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1383,(R (R Z5209 u26 26) u90 90),Z1383,Z1383⟩,⟨Z2076,Z5818,Z2076,Z2076⟩,⟨(R u87 Z2817 87),(R (R Z7668 u24 24) u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4220,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1549,Z5353,Z1549,Z1549⟩,⟨(R u107 Z2270 107),(R Z6723 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u78 Z806 78),(R (R Z4468 u26 26) u90 90),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1756,(R (R Z5593 u26 26) u90 90),Z1756,Z1756⟩,⟨Z2483,(R Z7003 u70 70),Z2483,Z2483⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R Z1041 u88 88),(R Z4930 u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1918 109),Z5685,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2663 124),Z7419,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3835,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1409,(R (R Z5243 u26 26) u90 90),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5849,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2861 u64 64),Z7782,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4317 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1585,Z5396,Z1585,Z1585⟩,⟨(R u109 Z2315 109),(R (R Z6794 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z921,Z4532,Z921,Z921⟩,⟨(R u43 Z1792 43),(R (R Z5611 u26 26) u90 90),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2519 113),Z7146,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3319⟩,⟨⟨Z1102,(R (R (R Z4979 u26 26) u76 76) u90 90),Z1102,Z1102⟩,⟨Z1969,Z5718,Z1969,Z1969⟩,⟨(R u113 Z2712 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1113,(R (R (R Z4984 u26 26) u76 76) u90 90),Z1113,Z1113⟩,⟨Z1983,Z5730,Z1983,Z1983⟩,⟨(R u113 Z2720 113),Z7553,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1418,Z5253,Z1418,Z1418⟩,⟨Z2176,Z5862,Z2176,Z2176⟩,⟨Z2867,Z7804,Z2867,Z2867⟩⟩,⟨⟨(R u45 Z631 45),Z4323,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1601,(R (R Z5431 u26 26) u90 90),Z1601,Z1601⟩,⟨(R u109 Z2321 109),(R (R Z6821 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z931 u90 90),Z4552,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1818 107),(R (R Z5617 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),(R Z7184 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1190 87),(R Z5008 u76 76),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2032,Z5759,Z2032,Z2032⟩,⟨Z2769,Z7619,Z2769,Z2769⟩⟩,⟨⟨(R u87 Z343 87),Z3906,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1475,Z5276,Z1475,Z1475⟩,⟨(R u43 Z2221 43),(R Z6272 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 Z703 78),(R (R Z4424 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1626,Z5449,Z1626,Z1626⟩,⟨(R u109 Z2357 109),(R Z6888 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z982,Z4616,Z982,Z982⟩,⟨Z1863,(R (R Z5637 u26 26) u90 90),Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R (R (R Z7335 u16 16) u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1301 u90 90),(R Z5040 u76 76),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2059 8),Z5789,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2786,(R (R Z7655 u24 24) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z437 65),Z4193,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1517,(R (R Z5341 u26 26) u90 90),Z1517,Z1517⟩,⟨(R u107 Z2238 107),(R (R Z6474 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2999⟩,⟨⟨Z750,(R (R Z4451 u26 26) u90 90),Z750,Z750⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5494,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6965 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1018,Z4708,Z1018,Z1018⟩,⟨Z1884,Z5659,Z1884,Z1884⟩,⟨Z2626,(R Z7366 u16 16),Z2626,Z2626⟩,Z3498⟩⟩,⟨⟨⟨Z183,Z3811,Z183,Z183⟩,⟨Z1389,Z5218,Z1389,Z1389⟩,⟨Z2086,Z5830,Z2086,Z2086⟩,⟨(R u87 Z2828 87),(R (R Z7676 u24 24) u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u43 Z525 43),Z4246,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u78 Z1561 78),Z5369,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u45 Z2299 45),Z6740,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4484,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1772,(R (R Z5599 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u113 Z2508 113),(R Z7053 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R u87 Z1070 87),(R Z4942 u76 76),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u109 Z1936 109),Z5696,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2670,(R (R Z7427 u24 24) u88 88),Z2670,Z2670⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,(R (R (R Z4989 u26 26) u76 76) u90 90),Z1128,Z1128⟩,⟨(R Z1992 u70 70),Z5737,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2736,(R (R Z7570 u24 24) u88 88),Z2736,Z2736⟩⟩,⟨⟨Z257,Z3874,Z257,Z257⟩,⟨(R (R Z1435 u26 26) u60 60),Z5259,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨Z2196,(R (R Z5982 u24 24) u88 88),Z2196,Z2196⟩,⟨(R u128 Z2877 128),Z7838,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u45 Z638 45),Z4327,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u87 Z1609 87),(R (R Z5435 u26 26) u90 90),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2325 109),(R (R Z6825 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z936,Z4572,Z936,Z936⟩,⟨(R u107 Z1830 107),(R (R Z5623 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2528 49),(R (R Z7232 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5013 u76 76),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2047,Z5766,Z2047,Z2047⟩,⟨Z2774,(R (R Z7638 u24 24) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u8 Z354 8),(R (R (R Z4070 u26 26) u76 76) u90 90),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1497,Z5290,Z1497,Z1497⟩,⟨(R u43 Z2225 43),(R (R Z6356 u24 24) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2963⟩,⟨⟨(R u78 Z716 78),(R (R Z4428 u26 26) u90 90),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5456,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2361 109),(R Z6897 u70 70),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 Z3185 128)⟩,⟨⟨Z992,Z4632,Z992,Z992⟩,⟨Z1869,(R (R Z5642 u26 26) u90 90),Z1869,Z1869⟩,⟨(R u49 Z2576 49),(R (R (R Z7339 u16 16) u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1306,(R Z5050 u76 76),Z1306,Z1306⟩,⟨Z2063,Z5800,Z2063,Z2063⟩,⟨Z2792,(R (R Z7660 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z459,(R (R Z4202 u26 26) u90 90),Z459,Z459⟩,⟨Z1523,(R (R Z5345 u26 26) u90 90),Z1523,Z1523⟩,⟨(R u43 Z2243 43),Z6578,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3019 43)⟩,⟨⟨Z758,(R (R Z4461 u26 26) u90 90),Z758,Z758⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5508,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2457 u16 16),(R (R (R Z6974 u24 24) u70 70) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u128 Z3239 128)⟩,⟨⟨Z1030,Z4732,Z1030,Z1030⟩,⟨Z1888,Z5665,Z1888,Z1888⟩,⟨(R Z2650 u60 60),(R Z7386 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3823,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1393,(R (R Z5236 u26 26) u90 90),Z1393,Z1393⟩,⟨(R Z2097 u72 72),Z5837,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u87 Z2833 87),(R (R Z7683 u24 24) u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z556 107),Z4270,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1573,Z5375,Z1573,Z1573⟩,⟨(R u45 Z2307 45),(R Z6772 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4500,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1778,(R (R Z5603 u26 26) u90 90),Z1778,Z1778⟩,⟨(R u113 Z2512 113),(R Z7064 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z1077,(R Z4955 u76 76),Z1077,Z1077⟩,⟨Z1956,Z5709,Z1956,Z1956⟩,⟨(R u124 Z2674 124),Z7457,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z4995 u76 76),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1996,Z5745,Z1996,Z1996⟩,⟨Z2748,(R (R Z7574 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨(R u124 Z1457 124),Z5266,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2203,(R Z6082 u70 70),Z2203,Z2203⟩,(R Z2889 u88 88)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4352,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1613 87),(R (R Z5439 u26 26) u90 90),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2329,Z6850,Z2329,Z2329⟩,(R u109 Z3145 109)⟩,⟨⟨(R u87 Z967 87),Z4588,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1850,(R (R Z5627 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u49 Z2532 49),(R (R (R Z7308 u16 16) u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5027 u76 76),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2051,Z5770,Z2051,Z2051⟩,⟨Z2778,(R (R Z7644 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z4084 u76 76),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1506,Z5301,Z1506,Z1506⟩,⟨(R u107 Z2229 107),(R (R Z6457 u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z2973 124)⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R (R Z4432 u26 26) u90 90),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R u128 Z1658 128),Z5463,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6933 u70 70),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u128 Z3198 128)⟩,⟨⟨Z999,Z4676,Z999,Z999⟩,⟨Z1875,(R (R Z5648 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u113 Z2602 113),(R Z7345 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3769,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1365,Z5198,Z1365,Z1365⟩,⟨(R u8 Z2067 8),Z5812,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2804,(R (R Z7664 u24 24) u88 88),Z2804,Z2804⟩⟩,⟨⟨(R Z481 u14 14),Z4208,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5350 u26 26) u90 90),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u43 Z2249 43),(R Z6718 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z774,(R (R Z4465 u26 26) u90 90),Z774,Z774⟩,⟨Z1749,(R (R Z5590 u26 26) u90 90),Z1749,Z1749⟩,⟨(R u128 Z2478 128),(R (R (R Z6978 u24 24) u70 70) u88 88),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3250⟩,⟨⟨(R Z1038 u88 88),(R Z4927 u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1904 45),Z5671,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2654 u60 60),(R (R Z7411 u24 24) u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3829,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1400,(R (R Z5240 u26 26) u90 90),Z1400,Z1400⟩,⟨(R Z2101 u72 72),Z5843,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2843,Z7776,Z2843,Z2843⟩⟩,⟨⟨Z573,Z4296,Z573,Z573⟩,⟨Z1579,Z5388,Z1579,Z1579⟩,⟨(R u45 Z2312 45),(R Z6777 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R Z904 u26 26),Z4516,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1782,(R (R Z5608 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z1095,(R Z4961 u76 76),Z1095,Z1095⟩,⟨Z1965,Z5713,Z1965,Z1965⟩,⟨(R u49 Z2693 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3671,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1186 87),(R Z5003 u76 76),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2021,Z5752,Z2021,Z2021⟩,⟨Z2754,Z7601,Z2754,Z2754⟩⟩,⟨⟨(R Z326 u23 23),Z3883,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1468,Z5271,Z1468,Z1468⟩,⟨(R u43 Z2213 43),(R (R (R Z6246 u16 16) u24 24) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u109 Z663 109),Z4368,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1617,Z5445,Z1617,Z1617⟩,⟨(R u45 Z2334 45),Z6858,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3153⟩,⟨⟨Z971,Z4604,Z971,Z971⟩,⟨Z1858,(R (R Z5632 u26 26) u90 90),Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R Z7324 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1292,(R Z5034 u76 76),Z1292,Z1292⟩,⟨Z2055,Z5779,Z2055,Z2055⟩,⟨Z2782,(R (R Z7648 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z4108 u76 76),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1513,Z5309,Z1513,Z1513⟩,⟨(R u107 Z2234 107),(R (R Z6462 u24 24) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z2984 124)⟩,⟨⟨(R Z746 u16 16),(R (R Z4444 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u128 Z1670 128),Z5487,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6942 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3211⟩,⟨⟨Z1009,Z4692,Z1009,Z1009⟩,⟨Z1879,Z5654,Z1879,Z1879⟩,⟨(R u113 Z2612 113),(R Z7360 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3793,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1385,Z5210,Z1385,Z1385⟩,⟨Z2077,Z5819,Z2077,Z2077⟩,⟨Z2819,(R (R Z7669 u24 24) u88 88),Z2819,Z2819⟩⟩,⟨⟨Z512,Z4224,Z512,Z512⟩,⟨(R u78 Z1553 78),Z5363,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6732 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u78 Z807 78),Z4472,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1768,(R (R Z5594 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u49 Z2490 49),(R Z7005 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 Z3292 128)⟩,⟨⟨Z1042,(R Z4935 u76 76),Z1042,Z1042⟩,⟨(R u109 Z1924 109),Z5686,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2664,(R (R Z7423 u24 24) u88 88),Z2664,Z2664⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3842,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1410,(R (R Z5245 u26 26) u90 90),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5852,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7783,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4318 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1588,Z5398,Z1588,Z1588⟩,⟨(R u109 Z2316 109),(R (R Z6806 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z922,Z4536,Z922,Z922⟩,⟨(R u43 Z1793 43),(R (R Z5612 u26 26) u90 90),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2520 113),Z7159,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3321⟩,⟨⟨Z1103,(R (R (R Z4980 u26 26) u76 76) u90 90),Z1103,Z1103⟩,⟨Z1970,Z5721,Z1970,Z1970⟩,⟨(R u113 Z2713 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R (R (R Z4985 u26 26) u76 76) u90 90),Z1114,Z1114⟩,⟨Z1986,Z5731,Z1986,Z1986⟩,⟨(R u113 Z2725 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3866,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1419,Z5256,Z1419,Z1419⟩,⟨Z2177,Z5864,Z2177,Z2177⟩,⟨(R u128 Z2868 128),Z7819,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u45 Z633 45),Z4324,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1603 87),(R (R Z5432 u26 26) u90 90),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2322 109),(R (R Z6822 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3124 45)⟩,⟨⟨Z932,Z4556,Z932,Z932⟩,⟨(R u107 Z1819 107),(R (R Z5618 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R (R Z7215 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3679,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1191 87),(R Z5010 u76 76),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2043,Z5761,Z2043,Z2043⟩,⟨Z2770,(R (R Z7633 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u87 Z345 87),Z3926,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1477,Z5277,Z1477,Z1477⟩,⟨(R u43 Z2222 43),(R Z6284 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2942⟩,⟨⟨(R u78 Z709 78),(R (R Z4425 u26 26) u90 90),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R (R Z1646 u16 16) u24 24),Z5452,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u109 Z2358 109),(R (R (R Z6889 u24 24) u70 70) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z986,Z4620,Z986,Z986⟩,⟨Z1864,(R (R Z5638 u26 26) u90 90),Z1864,Z1864⟩,⟨(R u113 Z2558 113),(R (R (R Z7336 u16 16) u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1302 u90 90),(R Z5045 u76 76),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2060,Z5791,Z2060,Z2060⟩,⟨Z2787,(R (R Z7656 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z4195,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1518,(R (R Z5342 u26 26) u90 90),Z1518,Z1518⟩,⟨(R u107 Z2239 107),(R (R Z6476 u24 24) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3011 43)⟩,⟨⟨Z752,(R (R Z4452 u26 26) u90 90),Z752,Z752⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5497,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2435,(R Z6967 u70 70),Z2435,Z2435⟩,(R Z3236 u64 64)⟩,⟨⟨Z1019,Z4716,Z1019,Z1019⟩,⟨Z1885,Z5661,Z1885,Z1885⟩,⟨Z2628,(R Z7368 u16 16),Z2628,Z2628⟩,Z3500⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3818,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1390,Z5220,Z1390,Z1390⟩,⟨Z2087,Z5831,Z2087,Z2087⟩,⟨(R u87 Z2829 87),(R (R Z7678 u24 24) u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u43 Z531 43),Z4248,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u78 Z1565 78),Z5372,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 Z2300 45),(R Z6748 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4492,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1773,(R (R Z5600 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u113 Z2509 113),(R (R (R Z7056 u16 16) u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u87 Z1071 87),(R Z4950 u76 76),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1939,Z5700,Z1939,Z1939⟩,⟨(R u124 Z2671 124),(R (R Z7428 u24 24) u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1139,(R (R (R Z4990 u26 26) u76 76) u90 90),Z1139,Z1139⟩,⟨(R Z1993 u70 70),Z5738,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2738,(R (R Z7571 u24 24) u88 88),Z2738,Z2738⟩⟩,⟨⟨(R u8 Z260 8),Z3875,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1444,Z5262,Z1444,Z1444⟩,⟨Z2197,(R (R Z5984 u24 24) u88 88),Z2197,Z2197⟩,Z2878⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4328,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1610,(R (R Z5436 u26 26) u90 90),Z1610,Z1610⟩,⟨(R u109 Z2326 109),(R (R Z6826 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z958 u23 23),Z4576,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1833,(R (R Z5624 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R (R Z7234 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5014 u76 76),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2048,Z5767,Z2048,Z2048⟩,⟨Z2775,(R (R Z7639 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u8 Z357 8),(R (R (R Z4072 u26 26) u76 76) u90 90),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1499,Z5291,Z1499,Z1499⟩,⟨(R u107 Z2226 107),(R (R Z6402 u24 24) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z2968 u26 26) u60 60)⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R (R Z4429 u26 26) u90 90),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5457,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R (R Z6905 u24 24) u70 70) u88 88),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u128 Z3186 128)⟩,⟨⟨Z993,Z4636,Z993,Z993⟩,⟨Z1870,(R (R Z5643 u26 26) u90 90),Z1870,Z1870⟩,⟨(R u49 Z2579 49),(R (R (R Z7340 u16 16) u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R Z5052 u76 76),Z1360,Z1360⟩,⟨(R u8 Z2064 8),Z5802,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2793,(R (R Z7661 u24 24) u88 88),Z2793,Z2793⟩⟩,⟨⟨Z463,(R (R Z4203 u26 26) u90 90),Z463,Z463⟩,⟨Z1528,(R (R Z5346 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u43 Z2244 43),Z6654,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z767,(R (R Z4462 u26 26) u90 90),Z767,Z767⟩,⟨Z1731,(R (R Z5587 u26 26) u90 90),Z1731,Z1731⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6975 u24 24) u70 70) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u128 Z3241 128)⟩,⟨⟨Z1031,(R (R (R Z4924 u26 26) u76 76) u90 90),Z1031,Z1031⟩,⟨Z1889,Z5666,Z1889,Z1889⟩,⟨Z2651,(R Z7392 u16 16),Z2651,Z2651⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3826,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1394,(R (R Z5237 u26 26) u90 90),Z1394,Z1394⟩,⟨(R Z2098 u72 72),Z5838,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2834,Z7755,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z557 107),Z4280,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1575,Z5377,Z1575,Z1575⟩,⟨(R u45 Z2309 45),(R Z6773 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4508,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1779,(R (R Z5604 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u113 Z2513 113),Z7101,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u87 Z1082 87),(R Z4958 u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1961,Z5710,Z1961,Z1961⟩,⟨Z2677,Z7464,Z2677,Z2677⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3658,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1146 u70 70),(R Z4997 u76 76),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2017,Z5746,Z2017,Z2017⟩,⟨Z2749,(R (R Z7575 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u8 Z302 8),Z3880,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5267,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2204,(R Z6108 u16 16),Z2204,Z2204⟩,(R u49 Z2902 49)⟩,⟨⟨(R u109 Z657 109),Z4356,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1614,(R (R Z5441 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u45 Z2330 45),Z6851,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u87 Z968 87),Z4592,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1852,(R (R Z5628 u26 26) u90 90),Z1852,Z1852⟩,⟨(R u113 Z2549 113),(R (R (R Z7320 u16 16) u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1200 87),(R Z5029 u76 76),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2052,Z5772,Z2052,Z2052⟩,⟨Z2779,(R (R Z7645 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4088 u76 76),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1507,Z5305,Z1507,Z1507⟩,⟨(R u107 Z2230 107),(R (R Z6458 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4436 u26 26) u90 90),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u128 Z1661 128),Z5479,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6934 u24 24) u70 70) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u128 Z3199 128)⟩,⟨⟨Z1003,Z4680,Z1003,Z1003⟩,⟨Z1876,(R (R Z5649 u26 26) u90 90),Z1876,Z1876⟩,⟨(R u113 Z2603 113),(R Z7353 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3771,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1381,Z5206,Z1381,Z1381⟩,⟨(R u8 Z2068 8),Z5813,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2810 u23 23),(R (R Z7665 u24 24) u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u78 Z492 78),Z4212,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1547,(R (R Z5351 u26 26) u90 90),Z1547,Z1547⟩,⟨(R u43 Z2251 43),(R (R (R Z6719 u24 24) u70 70) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z775,(R (R Z4466 u26 26) u90 90),Z775,Z775⟩,⟨Z1754,(R (R Z5591 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u128 Z2480 128),(R (R (R Z6979 u24 24) u70 70) u88 88),(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3252⟩,⟨⟨Z1039,(R Z4928 u76 76),Z1039,Z1039⟩,⟨(R u45 Z1905 45),Z5678,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2661,Z7414,Z2661,Z2661⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3830,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1407,(R (R Z5241 u26 26) u90 90),Z1407,Z1407⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5845,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,Z7777,Z2846,Z2846⟩⟩,⟨⟨Z579,Z4308,Z579,Z579⟩,⟨Z1582,Z5393,Z1582,Z1582⟩,⟨(R u109 Z2313 109),(R (R Z6781 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z905 u26 26),Z4520,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1784,(R (R Z5609 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2517 113),(R (R Z7114 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u128 Z3314 128)⟩,⟨⟨Z1100,(R Z4962 u76 76),Z1100,Z1100⟩,⟨Z1966,Z5715,Z1966,Z1966⟩,⟨(R u49 Z2694 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1187 87),(R Z5004 u76 76),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2022,Z5753,Z2022,Z2022⟩,⟨Z2757,Z7608,Z2757,Z2757⟩⟩,⟨⟨(R u87 Z340 87),Z3884,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1469,Z5272,Z1469,Z1469⟩,⟨(R u43 Z2214 43),(R (R (R Z6248 u16 16) u24 24) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u109 Z664 109),(R (R Z4421 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1618 87),Z5446,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2335 45),Z6863,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3158⟩,⟨⟨(R u87 Z979 87),Z4605,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1859,(R (R Z5633 u26 26) u90 90),Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R (R (R Z7332 u16 16) u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1293,(R Z5035 u76 76),Z1293,Z1293⟩,⟨(R u8 Z2056 8),Z5784,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2783,(R (R Z7652 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z406,(R Z4116 u76 76),Z406,Z406⟩,⟨Z1514,Z5312,Z1514,Z1514⟩,⟨(R u107 Z2235 107),(R (R Z6469 u24 24) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z747 u16 16),(R (R Z4448 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1672 u88 88),Z5490,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z6959 u24 24) u70 70) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3229⟩,⟨⟨(R Z1010 u24 24),Z4696,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1880,Z5656,Z1880,Z1880⟩,⟨(R u113 Z2613 113),(R Z7362 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3794,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1386,Z5211,Z1386,Z1386⟩,⟨Z2078,Z5821,Z2078,Z2078⟩,⟨(R u87 Z2820 87),(R (R Z7673 u24 24) u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u43 Z519 43),Z4232,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1554,Z5364,Z1554,Z1554⟩,⟨(R u107 Z2273 107),Z6735,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u78 Z819 78),Z4474,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1769,(R (R Z5596 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u49 Z2505 49),(R Z7010 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u128 Z3293 128)⟩,⟨⟨(R Z1063 u23 23),(R Z4936 u76 76),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 Z1925 109),Z5688,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2665 124),(R (R Z7424 u24 24) u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3845,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1411,(R (R Z5246 u26 26) u90 90),Z1411,Z1411⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5855,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7797,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4319 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1591,Z5401,Z1591,Z1591⟩,⟨(R u109 Z2317 109),Z6812,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3115 45)⟩,⟨⟨Z925,Z4538,Z925,Z925⟩,⟨(R u43 Z1801 43),(R (R Z5613 u26 26) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2521 113),Z7160,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3322⟩,⟨⟨Z1104,(R (R (R Z4981 u26 26) u76 76) u90 90),Z1104,Z1104⟩,⟨Z1972,Z5723,Z1972,Z1972⟩,⟨(R u113 Z2714 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34671 ok34671)
