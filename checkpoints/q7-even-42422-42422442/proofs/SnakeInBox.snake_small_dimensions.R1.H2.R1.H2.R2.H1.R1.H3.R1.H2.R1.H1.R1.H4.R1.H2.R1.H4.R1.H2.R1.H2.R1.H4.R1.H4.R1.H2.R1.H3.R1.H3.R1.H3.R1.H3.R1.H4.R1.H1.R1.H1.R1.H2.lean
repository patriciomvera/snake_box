import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s28606 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 9445804952201567518828) (lf 57349)) (node (lf 810742502000967812) (lf 7084360451406527102992) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 69823350956091) (lf 7822347324439237607470) (lf 69823350956091) (lf 69823350956091)) (node (lf 7315693637) (lf 1152998479011217420) (lf 7315693637) (lf 7315693637))) (node (node (lf 110510650499207) (lf 3318163) (lf 110510650499207) (lf 110510650499207)) (node (lf 59927477723173) (lf 927836086473162776) (lf 59927477723173) (lf 59927477723173)) (node (lf 125908377247941) (lf 954875284611039308) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104127590573) (lf 855765297222090772) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7600770206283894702214) (lf 107212987154456) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450033) (lf 927828389891735582) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 1098994320709419076) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104664461493) (lf 6494019617145101828134) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080579607) (lf 139651400097918) (lf 2080579607) (lf 2080579607)) (node (lf 134702322458773) (lf 954865381221548072) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004269683425430) (lf 8781713103371979554824) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 115457138711701987074490430) (lf 1044931877553012784) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1597575) (lf 3227955) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 9297996761853464100880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 96111964126363120197550110) (lf 9371810779537410097204) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 9445831921022773657612) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3375481) (lf 11476885643) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 864790088797028376) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 1098994316682887176) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773452495) (lf 9445831925420820168724) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1140957193) (lf 878304192522305566) (lf 1140957193) (lf 1140957193)) (node (lf 3288670225) (lf 7822230222052832739358) (lf 3288670225) (lf 3288670225)) (node (lf 44535523155985) (lf 8707502788712033533960) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114783927) (lf 8781505954281794551846) (lf 17114783927) (lf 17114783927))) (node (node (lf 12550660251) (lf 864770297587499024) (lf 12550660251) (lf 12550660251)) (node (lf 16577388711) (lf 1144026463994478632) (lf 16577388711) (lf 16577388711)) (node (lf 2056403) (lf 7231790286609372577804) (lf 2056403) (lf 2056403)) (node (lf 1056895) (lf 1071954575231516722) (lf 1056895) (lf 1056895)))) (node (node (node (lf 4630814725) (lf 3244351) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 9298113855443775946768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140200551866543) (lf 927851486615552054) (lf 140200551866543) (lf 140200551866543)) (node (lf 860201) (lf 936826793187835918) (lf 860201) (lf 860201))) (node (node (lf 918813498284261508) (lf 3359103) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637770743823) (lf 109963645501464) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262142083443769480) (lf 1044951121959649300) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8657952849) (lf 792723698397610020) (lf 8657952849) (lf 8657952849))) (node (node (lf 114908697043081) (lf 837765199141748782) (lf 114908697043081) (lf 114908697043081)) (node (lf 92487031319405306755432466) (lf 954873082769211422) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1990867) (lf 8560036922513145774088) (lf 1990867) (lf 1990867)) (node (lf 16980599019) (lf 8707655929791062081578) (lf 16980599019) (lf 16980599019))) (node (node (lf 104464276209814) (lf 7822131135164449013776) (lf 104464276209814) (lf 104464276209814)) (node (lf 94905178115550791936065562) (lf 1144024268058640428) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1769680) (lf 9445471633052583362572) (lf 1769680) (lf 1769680)) (node (lf 3293443) (lf 1071971067906097212) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350187) (lf 94560953106456) (lf 33538393350187) (lf 33538393350187)) (node (lf 17248559295) (lf 9371864826031473524794) (lf 17248559295) (lf 17248559295)) (node (lf 16040943819) (lf 9445471637450629873684) (lf 16040943819) (lf 16040943819))) (node (node (lf 81605370723245044590043142) (lf 819744752043212816) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015105904807) (lf 954875276826345496) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939109294114947084) (lf 1062965521945559082) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852679219) (lf 1062939679261163556) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 1135014320964337722) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 954858784151683112) (lf 64324987412517) (lf 64324987412517)) (node (lf 729111) (lf 936823494652952584) (lf 729111) (lf 729111)) (node (lf 114852675792889672121417788) (lf 8781505956480817807402) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1351843) (lf 7084324422609508073488) (lf 1351843) (lf 1351843)) (node (lf 68723570860085) (lf 9371765740242601426990) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 7010555458514021908492) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 9445831948510564352062) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155655) (lf 3162411) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 7822230214356251344912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823350956079) (lf 9372080992216517935150) (lf 69823350956079) (lf 69823350956079)) (node (lf 6778560549) (lf 8707745985290935238668) (lf 6778560549) (lf 6778560549))) (node (node (lf 109960357789828) (lf 3342691) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318390292645) (lf 810743593928343576) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412634141899923931268) (lf 1135020369217814606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1135037413930598572) (lf 1098959680723976212) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7600842271574514024582) (lf 105564055535640) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35737416622121) (lf 900814494077648926) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912858300559) (lf 1153052355081388115) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135041812513980596) (lf 8560054953404329705510) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282159251) (lf 1135020368882270286) (lf 12282159251) (lf 12282159251)) (node (lf 11437260579116744491030) (lf 918839882200645672) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 729113) (lf 6051171644292049518604) (lf 729113) (lf 729113)) (node (lf 141304358953151) (lf 1153018270220517424) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 7600923328666862616592) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691405471) (lf 7600977391653600460852) (lf 106115691405471) (lf 106115691405471)) (node (lf 16040927463) (lf 738668408241160206) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167521805) (lf 3473785) (lf 5167521805) (lf 5167521805)) (node (lf 1433647) (lf 954862082686615576) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 950356287794053132) (lf 128107132035269) (lf 128107132035269)) (node (lf 1144045712696983758) (lf 8560036937906308562980) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5435957261) (lf 918841536971112478) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526737) (lf 7822239229252087496734) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912858316945) (lf 6125057697579801018376) (lf 114912858316945) (lf 114912858316945)) (node (lf 13872528069060857757784) (lf 8781587019075087368230) (lf 13872528069060857757784) (lf 13872528069060857757784))) (node (node (lf 221205) (lf 954842291477086224) (lf 221205) (lf 221205)) (node (lf 12886393012) (lf 1144030862041055272) (lf 12886393012) (lf 12886393012)) (node (lf 2056347) (lf 9002677717688710758412) (lf 2056347) (lf 2056347)) (node (lf 8658067521) (lf 9003074055346641010738) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (node (lf 129204361732267) (lf 774706000279355416) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200551833759) (lf 9371864823832450269238) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108541542600) (lf 8707800029585975410702) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918828891648401540) (lf 3473791) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61026049777679) (lf 1144016568389681176) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893214411) (lf 950356289404665892) (lf 13893214411) (lf 13893214411)) (node (lf 7315726417) (lf 8560081973902582349860) (lf 7315726417) (lf 7315726417))) (node (node (lf 936828446616682632) (lf 1144021519413788718) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 102816619585683) (lf 9371864810638310735902) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 765686707470549000) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816699) (lf 8560090984400371990570) (lf 17114816699) (lf 17114816699))) (node (node (lf 253977) (lf 783705503087001616) (lf 253977) (lf 253977)) (node (lf 102816351084699) (lf 9371864818334892130348) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 6494019602851450667020) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 1099005860212703292) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3375445) (lf 11208351879) (lf 11208351879)) (node (lf 24741897609229) (lf 102258474024984) (lf 24741897609229) (lf 24741897609229)) (node (lf 565315) (lf 9372080998813587701818) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 765693304540315668) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96216999387271) (lf 864770297789153296) (lf 96216999387271) (lf 96216999387271)) (node (lf 131404458746027) (lf 1135020364117164056) (lf 131404458746027) (lf 131404458746027)) (node (lf 130305886871693) (lf 950367285326413872) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315699) (lf 8707718976887310499876) (lf 16846315699) (lf 16846315699))) (node (node (lf 5704458261) (lf 109964250579008) (lf 5704458261) (lf 5704458261)) (node (lf 64325524299797) (lf 864790088797028392) (lf 64325524299797) (lf 64325524299797)) (node (lf 581655) (lf 1152996279987961864) (lf 581655) (lf 581655)) (node (lf 141304224768237) (lf 8781695107665167712298) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1351717) (lf 9297933711458680799248) (lf 1351717) (lf 1351717)) (node (lf 4362575925) (lf 900825490267832366) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 8707655913298387664908) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 8707908152260916215888) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553314) (lf 7084369458605781860368) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823216705591) (lf 7527109350565335220276) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638241445) (lf 8781587004781436207116) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885787659) (lf 3285391) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125925) (lf 109962840096792) (lf 130303739125925) (lf 130303739125925)) (node (lf 12027736546106338197510) (lf 1144052857240010876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135037413527748780) (lf 8781587009179482718228) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 26939175854093) (lf 113262784528408) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477615) (lf 6641611579735509680158) (lf 4362477615) (lf 4362477615)) (node (lf 131405532684431) (lf 6493884492663606050824) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135041811574325428) (lf 855775192826740774) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1677893641) (lf 1144052856904466556) (lf 1677893641) (lf 1677893641)) (node (lf 11437512784544503480342) (lf 1144019866924613672) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761931) (lf 8559928838321111941132) (lf 761931) (lf 761931)) (node (lf 1153061709118619838) (lf 8707746005082144538672) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 872488965) (lf 3522871) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 918844284810657808) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200686117047) (lf 9298113875234985246772) (lf 140200686117047) (lf 140200686117047)) (node (lf 16040911047) (lf 8707610878401625505806) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743115) (lf 3219847) (lf 95117487743115) (lf 95117487743115)) (node (lf 34637904994343) (lf 864791188308672536) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107668971721) (lf 950340894765252622) (lf 128107668971721) (lf 128107668971721)) (node (lf 1144045712428351662) (lf 6567806592340562624548) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5436219409) (lf 1135014319085289502) (lf 5436219409) (lf 5436219409)) (node (lf 97318457409680) (lf 900822190659158046) (lf 97318457409680) (lf 97318457409680)) (node (lf 14027432137) (lf 7674584199774221926408) (lf 14027432137) (lf 14027432137)) (node (lf 1693423836555182168) (lf 9445777892120896274470) (lf 1693423836555182168) (lf 1693423836555182168))) (node (node (lf 499733) (lf 6346391609265000529936) (lf 499733) (lf 499733)) (node (lf 1573044) (lf 9297969755648862617644) (lf 1573044) (lf 1573044)) (node (lf 8389369933) (lf 6567779557548658819084) (lf 8389369933) (lf 8389369933)) (node (lf 141304359002305) (lf 1071961172301299772) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (node (lf 129205167055019) (lf 837756396002066456) (lf 129205167055019) (lf 129205167055019)) (node (lf 1581121) (lf 900825491073138746) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 8781695092272004923406) (lf 7449976939) (lf 7449976939))) (node (node (lf 43433863553039) (lf 79169333690384) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524510351) (lf 954868679756480536) (lf 97318524510351) (lf 97318524510351)) (node (lf 8634004080183119200394) (lf 1098994318696153126) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8657903697) (lf 9445525689442251440164) (lf 8657903697) (lf 8657903697))) (node (node (lf 936845489248239752) (lf 1135006073083625524) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8929043885775664726162) (lf 109962705862696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 9445498652451324379144) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 936842186350624810) (lf 2072701) (lf 2072701))) (node (node (lf 4362330137) (lf 864770297587630096) (lf 4362330137) (lf 4362330137)) (node (lf 1126004372998078618) (lf 7084360467899201519662) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876647) (lf 7231889365801174908940) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 1153051255569743932) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 116553870016536) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663171) (lf 1135017070146060352) (lf 1663171) (lf 1663171)) (node (lf 8389500973) (lf 7010555462912068419604) (lf 8389500973) (lf 8389500973))) (node (node (lf 113811198713999) (lf 918841536031588368) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384938639) (lf 1144052852273938456) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 116011227922492) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566549) (lf 9445669804630327558180) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136283283) (lf 954870336271843392) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170917) (lf 1144013269854748712) (lf 12148170917) (lf 12148170917)) (node (lf 1777863) (lf 8560226073697495678984) (lf 1777863) (lf 1777863)) (node (lf 140754468946156) (lf 9003074050948594499626) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 88253503491431971867082756) (lf 6862972500923845558288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570810925) (lf 918844286823923758) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990819) (lf 801717703512834060) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 9445795929609149972560) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 127005338427527) (lf 7084387473004291375120) (lf 127005338427527) (lf 127005338427527)) (node (lf 34638307647519) (lf 7527136372163099492404) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443547845) (lf 9445777877827245113356) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 1135002771930857496) (lf 130304007577741) (lf 130304007577741)) (node (lf 15503843527) (lf 9372081013107238862932) (lf 15503843527) (lf 15503843527)) (node (lf 7449731119) (lf 8781713109969049321492) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361898505) (lf 139648916504600) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605713) (lf 9371729702649489375262) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071971074416623758) (lf 9445363544462503018504) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523800631) (lf 1062940778772791334) (lf 8523800631) (lf 8523800631))) (node (node (lf 483355) (lf 783705503086870544) (lf 483355) (lf 483355)) (node (lf 16577388723) (lf 138551887888424) (lf 16577388723) (lf 16577388723)) (node (lf 614427) (lf 6124985642184786214924) (lf 614427) (lf 614427)) (node (lf 2105473) (lf 9003074054247129382960) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 9298077826646756917264) (lf 1400875) (lf 1400875)) (node (lf 105015911309487) (lf 9371783759039157452854) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076870068535266164902) (lf 792711603769704462) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112709673787525) (lf 3441021) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026184060943) (lf 954863182198259736) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443769540) (lf 950352989795991572) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976881) (lf 8560054952304818077732) (lf 7449976881) (lf 7449976881))) (node (node (lf 97316511015049) (lf 13423370280) (lf 97316511015049) (lf 97316511015049)) (node (lf 1466419) (lf 7527136360068471586846) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 9445471630853560107016) (lf 696403) (lf 696403)) (node (lf 8389615675) (lf 7010555475006696325162) (lf 8389615675) (lf 8389615675))) (node (node (lf 4228112399) (lf 6862900443329807499280) (lf 4228112399) (lf 4228112399)) (node (lf 33539064487979) (lf 918844286689706028) (lf 33539064487979) (lf 33539064487979)) (node (lf 1040479) (lf 8560027917512914272268) (lf 1040479) (lf 1040479)) (node (lf 3187075) (lf 1062957271447273532) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 1006706695) (lf 1006706695)) (node (lf 8633913990596238000266) (lf 927828389891653656) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 4362575921) (lf 954873084648259642) (lf 4362575921) (lf 4362575921)) (node (lf 16846266603) (lf 6493992585651732906004) (lf 16846266603) (lf 16846266603))) (node (node (lf 81604190059559036492267526) (lf 89619861667856) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221927) (lf 113263120072728) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162573) (lf 950363986388828202) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577299093589848621104) (lf 855774093315112996) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 10403094675) (lf 1144021519950659638) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834789) (lf 864786790262095912) (lf 33538661834789) (lf 33538661834789)) (node (lf 9002984002601856041108) (lf 8707655911099364409352) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329366077) (lf 1098971775351881770) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 303139) (lf 1134986279256391696) (lf 303139) (lf 303139)) (node (lf 4362575931) (lf 900819992709611566) (lf 4362575931) (lf 4362575931)) (node (lf 1925349) (lf 8781415867995595816972) (lf 1925349) (lf 1925349)) (node (lf 3162383) (lf 8781587032269226901566) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9739988966106397196292) (lf 3539287) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538393350157) (lf 819749693805658136) (lf 33538393350157) (lf 33538393350157)) (node (lf 97926681115943859833552900) (lf 9371873836529263165504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104127639757) (lf 9445525680646158417940) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96217938911367) (lf 1135014318145765392) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781442908838841073806) (lf 837756396002148382) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062962225558880396) (lf 134154579509308) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 112434676543674628493180980) (lf 8781713118765142343716) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 116560313360530) (lf 1144021520621748288) (lf 116560313360530) (lf 116560313360530)) (node (lf 134702322573477) (lf 1144014369366392872) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023635) (lf 9445669789237164769288) (lf 2023635) (lf 2023635)) (node (lf 70927023726655) (lf 801737494722134064) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 88255274414894044026257412) (lf 7822203192758487072784) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 7600977388355065577518) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 1044912086343712780) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 9445795942803289505896) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 9445831973799331790956) (lf 155653)) (node (lf 1026919682631049378) (lf 900818891184701456) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 35738356211759) (lf 9298086850338686091310) (lf 35738356211759) (lf 35738356211759)) (node (lf 7315693605) (lf 8560145011103226118156) (lf 7315693605) (lf 7315693605))) (node (node (lf 79174032212100) (lf 3514795) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926403915789) (lf 954857684640038936) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111747289221) (lf 1135019269706186828) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307497500845) (lf 1044916484390223892) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7600842263877932630150) (lf 98966985670680) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189365801) (lf 954849988058611742) (lf 26941189365801) (lf 26941189365801)) (node (lf 100948774286038799349235726) (lf 1062977069569114216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664330421) (lf 6567806593440074252326) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3691192343) (lf 954875284275494988) (lf 3691192343) (lf 3691192343)) (node (lf 1098977826827436180) (lf 1135009369000722472) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 9003074032256896827400) (lf 1777753) (lf 1777753)) (node (lf 141304358985975) (lf 1062946276330930224) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1204363) (lf 3277107) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 9371783738148436525072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 96114251527134608856825886) (lf 918844287226576948) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7449944167) (lf 6493920524759159963662) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 3408249) (lf 13624500363) (lf 13624500363)) (node (lf 1062946280693907596) (lf 109963242799128) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 128107132035271) (lf 950340894631034892) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773452463) (lf 6494001601647080685604) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 26939175837705) (lf 864780749256523806) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477585) (lf 9297969747952281223198) (lf 4362477585) (lf 4362477585)) (node (lf 5436465169) (lf 666607515668217864) (lf 5436465169) (lf 5436465169)) (node (lf 16577781943) (lf 9445588740936546369574) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 109960826650640) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 954876376337989672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 8559955859918876213260) (lf 1728667) (lf 1728667)) (node (lf 8658083905) (lf 1098976173398392882) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532266470469812234) (lf 9371900831738748370960) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 140200551866527) (lf 1135017069474971702) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108541542600) (lf 1062927584633257998) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61027123585067) (lf 927843783054671896) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262142083443753096) (lf 1062965520469164052) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8657952817) (lf 7010555471708161441828) (lf 8657952817) (lf 8657952817))) (node (node (lf 114910844559501) (lf 837765192699297838) (lf 114910844559501) (lf 114910844559501)) (node (lf 102816619602099) (lf 1135017067864358942) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728659) (lf 8707610875103090622472) (lf 1728659) (lf 1728659)) (node (lf 16980598971) (lf 9002803834970951778346) (lf 16980598971) (lf 16980598971))) (node (node (lf 104464276209806) (lf 9297870661063897497616) (lf 104464276209806) (lf 104464276209806)) (node (lf 105015911276699) (lf 7600977387255553949740) (lf 105015911276699) (lf 105015911276699)) (node (lf 2097368) (lf 6494001588452941152268) (lf 2097368) (lf 2097368)) (node (lf 3326211) (lf 1153035862406725692) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3408207) (lf 11208302727) (lf 11208302727)) (node (lf 26941055131661) (lf 95660598951960) (lf 26941055131661) (lf 26941055131661)) (node (lf 141300197744817) (lf 7822347331036307374138) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040943787) (lf 6494001592850987663380) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365067) (lf 819734301515366416) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218744414351) (lf 1135019264605519896) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114897932) (lf 1071972721200316458) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577896691) (lf 1071946878650122276) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 1144016570873266234) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 1135002771930857512) (lf 64324987412501) (lf 64324987412501)) (node (lf 680007) (lf 1044909887320457224) (lf 680007) (lf 680007)) (node (lf 114852565098911132447113276) (lf 9445615764733333897258) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1368227) (lf 900814493138124816) (lf 1368227) (lf 1368227)) (node (lf 4094124077) (lf 900822191732899886) (lf 4094124077) (lf 4094124077)) (node (lf 1990887) (lf 7231916387398939181068) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 8707908145663846449220) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3195179) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 9297969740255699828752) (lf 1368103) (lf 1368103)) (node (lf 69823350956063) (lf 7084369478396991160372) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906709733) (lf 9445615748240659480588) (lf 15906709733) (lf 15906709733))) (node (node (lf 109960827576454) (lf 3178861) (lf 109960827576454) (lf 109960827576454)) (node (lf 97318390292621) (lf 819750793317302296) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670170696942895236) (lf 1144027568472571982) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1067481769849749676) (lf 1153002877057728532) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1187857) (lf 107215269134360) (lf 1187857) (lf 1187857)) (node (lf 26941189333009) (lf 7822194193255813709854) (lf 26941189333009) (lf 26941189333009)) (node (lf 131405666967751) (lf 5239505895649074839560) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135041812513849524) (lf 792724797909237798) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10671546503) (lf 1144027568137027662) (lf 10671546503) (lf 10671546503)) (node (lf 11437512784544503578662) (lf 927847081589604392) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777877) (lf 6272532573176966791180) (lf 1777877) (lf 1777877)) (node (lf 141304358887615) (lf 8560145030894435418160) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 7822284257551779889168) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200686117051) (lf 9298077846437966217268) (lf 140200686117051) (lf 140200686117051)) (node (lf 16577798375) (lf 8707601871202370748430) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3506553) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189349415) (lf 1135006070465789976) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455598217) (lf 116007872462860) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144045712696983726) (lf 8781397866791225835556) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3288473609) (lf 927848736225869854) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783057) (lf 9297978755151535980574) (lf 106114751783057) (lf 106114751783057)) (node (lf 14027448521) (lf 6272631650169745866760) (lf 14027448521) (lf 14027448521)) (node (lf 1693423836555280488) (lf 9445669805729839185958) (lf 1693423836555280488) (lf 1693423836555280488))) (node (node (lf 221197) (lf 1134986279256260624) (lf 221197) (lf 221197)) (node (lf 12886393012) (lf 1144052852273938472) (lf 12886393012) (lf 12886393012)) (node (lf 137453047988378) (lf 9445399575458545303564) (lf 137453047988378) (lf 137453047988378)) (node (lf 8658067521) (lf 882809985133166652) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431499) (lf 783713199668314136) (lf 102815948431499) (lf 102815948431499)) (node (lf 140200551768223) (lf 7822347328837284118582) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638249672) (lf 8781587005880947834894) (lf 15638249672) (lf 15638249672))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 61027123585039) (lf 109964048203800) (lf 61027123585039) (lf 61027123585039)) (node (lf 15772262603) (lf 116009483075620) (lf 15772262603) (lf 15772262603)) (node (lf 7315726385) (lf 8707655926492527198244) (lf 7315726385) (lf 7315726385))) (node (node (lf 7674638247921714299016) (lf 837768497676632116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 133603213631667) (lf 9298113863140357341214) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632900) (lf 7674611221371986198536) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315707) (lf 8707664936990316838954) (lf 16846315707) (lf 16846315707))) (node (node (lf 253969) (lf 810727101253877776) (lf 253969) (lf 253969)) (node (lf 138001260109995) (lf 9371900847131911159852) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 6567806579146423091212) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 1153049056546455612) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3391829) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 105557411561496) (lf 59926403964965) (lf 59926403964965)) (node (lf 581699) (lf 918844288031883328) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 8707628896098669903892) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431687) (lf 878307490117713936) (lf 113809185431687) (lf 113809185431687)) (node (lf 131403384971407) (lf 1144027563506122776) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 1062965522348212272) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224480056519836713138) (lf 8560226089090658467876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801155093) (lf 918841539252813888) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 109963242799144) (lf 64324987297813) (lf 64324987297813)) (node (lf 974871) (lf 7674701293364533772296) (lf 974871) (lf 974871)) (node (lf 139105067245805) (lf 9003056036550084984874) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 29140078370853) (lf 9371720687753653223440) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311925) (lf 7527136368864564609070) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925315) (lf 8781442889593360089100) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 8781695128555888640080) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 7822239221555506102288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576082975) (lf 9297996781644673400884) (lf 34638576082975) (lf 34638576082975)) (node (lf 16443613413) (lf 9445669791436188024844) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 3375473) (lf 2885804043) (lf 2885804043)) (node (lf 130303739125901) (lf 918829986595848216) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893181639) (lf 9372081008709192351820) (lf 13893181639) (lf 13893181639)) (node (lf 1957999) (lf 8781695095570539806740) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 116561319460888) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288719377) (lf 7084333437505344225310) (lf 3288719377) (lf 3288719377)) (node (lf 1071971074416656582) (lf 630578718649188360) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023543) (lf 882796790993616934) (lf 2023543) (lf 2023543))) (node (node (lf 10330573011789929414664) (lf 711647907975200784) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819292339) (lf 112163608428584) (lf 12819292339) (lf 12819292339)) (node (lf 1007709) (lf 8707502790911056789516) (lf 1007709) (lf 1007709)) (node (lf 1153061709118554302) (lf 8707908134668730171440) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 954873081829687312) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691307167) (lf 9372080995515052818484) (lf 106115691307167) (lf 106115691307167)) (node (lf 16040911015) (lf 6494019603950962294798) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787531) (lf 3375485) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189316623) (lf 109963377033240) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311039013001) (lf 950352989393338382) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976937) (lf 765702100633337892) (lf 7449976937) (lf 7449976937))) (node (node (lf 79724190736521) (lf 1144021518340046878) (lf 79724190736521) (lf 79724190736521)) (node (lf 864788446912544912) (lf 7822257243650597011486) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027432081) (lf 8560027915313891016712) (lf 14027432081) (lf 14027432081)) (node (lf 1693423836420964440) (lf 8781713119864653971494) (lf 1693423836420964440) (lf 1693423836420964440))) (node (node (lf 499725) (lf 6420178585559972954128) (lf 499725) (lf 499725)) (node (lf 1531963) (lf 900819992575393836) (lf 1531963) (lf 1531963)) (node (lf 761933) (lf 738667308729532428) (lf 761933) (lf 761933)) (node (lf 17249067201) (lf 1098982770468175932) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 864777994168942616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4362592317) (lf 7600923351756606799930) (lf 4362592317) (lf 4362592317)) (node (lf 7315742763) (lf 8781713106670514438158) (lf 7315742763) (lf 7315742763))) (node (node (lf 25840603750411) (lf 107212047581200) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403519221931) (lf 1135012667535654936) (lf 131403519221931) (lf 131403519221931)) (node (lf 1679437) (lf 950356289807319082) (lf 1679437) (lf 1679437)) (node (lf 8657903665) (lf 801730897652367396) (lf 8657903665) (lf 8657903665))) (node (node (lf 1204243) (lf 1144013272338382900) (lf 1204243) (lf 1204243)) (node (lf 8929061900174174208146) (lf 810743593928343592) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1098997070630109380) (lf 792708305234821128) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 70926889558125) (lf 1044928579018129450) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 204817) (lf 109960826781712) (lf 204817) (lf 204817)) (node (lf 1126004372998013082) (lf 7822230230848925761582) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942187) (lf 7674611223571009454092) (lf 942187) (lf 942187)) (node (lf 3195149) (lf 1153052355081388092) (lf 3195149) (lf 3195149)))) (node (node (node (lf 22541129293831) (lf 3359063) (lf 22541129293831) (lf 22541129293831)) (node (lf 33538393350181) (lf 138546786926616) (lf 33538393350181) (lf 33538393350181)) (node (lf 1613893) (lf 1144024269400817728) (lf 1613893) (lf 1613893)) (node (lf 7315497005) (lf 8560081965106489327636) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938911371) (lf 927820693310562320) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458745999) (lf 783713199668396062) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062963875027697860) (lf 116011630624828) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389566517) (lf 8707908128071660404772) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283269) (lf 1135012670153392192) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170901) (lf 837769590141796392) (lf 12148170901) (lf 12148170901)) (node (lf 2023641) (lf 8707800026287440527368) (lf 2023641) (lf 2023641)) (node (lf 139105000128748) (lf 9445795908718429044778) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 88255274414894044227608610) (lf 7084333429808762830864) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8389107765) (lf 954873083842953262) (lf 8389107765) (lf 8389107765)) (node (lf 1597603) (lf 855760899175579660) (lf 1597603) (lf 1597603)) (node (lf 3195173) (lf 9445804936808404729936) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3244337) (lf 1138823) (lf 1138823)) (node (lf 819750800901554310) (lf 900822189719633936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 69823216672815) (lf 7600923348458071916596) (lf 69823216672815) (lf 69823216672815)) (node (lf 16443547813) (lf 8781713105571002810380) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3506545) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 1144009971319816216) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893165191) (lf 950340894362599432) (lf 13893165191) (lf 13893165191)) (node (lf 69826438094895) (lf 9003074038853966594068) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3288473615) (lf 139646432993304) (lf 3288473615) (lf 3288473615)) (node (lf 4362477613) (lf 6862999530218191224862) (lf 4362477613) (lf 4362477613)) (node (lf 1071970524325265550) (lf 6493893499862860808200) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114783987) (lf 1071947978161750054) (lf 17114783987) (lf 17114783987))) (node (node (lf 3959676955) (lf 810727101253746704) (lf 3959676955) (lf 3959676955)) (node (lf 12819292327) (lf 139651399532584) (lf 12819292327) (lf 12819292327)) (node (lf 1007643) (lf 6272559594774731063308) (lf 1007643) (lf 1007643)) (node (lf 8658083965) (lf 9445795912016963928112) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 4630618117) (lf 3178813) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 9371864802941729341456) (lf 32438747504683) (lf 32438747504683)) (node (lf 105015911309471) (lf 900825490804703286) (lf 105015911309471) (lf 105015911309471)) (node (lf 1908841) (lf 7010555459613533536270) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 3473789) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770743847) (lf 1135007169977434136) (lf 34637770743847) (lf 34637770743847)) (node (lf 7969930299079227113608) (lf 950356288330924052) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8657952873) (lf 8707628904894762926116) (lf 8657952873) (lf 8657952873))) (node (node (lf 114908697059465) (lf 139651063988264) (lf 114908697059465) (lf 114908697059465)) (node (lf 32439284441139) (lf 7600923336363444011038) (lf 32439284441139) (lf 32439284441139)) (node (lf 680003) (lf 6494001586253917896712) (lf 680003) (lf 680003)) (node (lf 8523833403) (lf 7231916403891613597738) (lf 8523833403) (lf 8523833403))) (node (node (lf 86441664369572064459407374) (lf 7084261372214724771856) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576115755) (lf 927851485944463404) (lf 34638576115755) (lf 34638576115755)) (node (lf 778271) (lf 8707601870102859120652) (lf 778271) (lf 778271)) (node (lf 3195139) (lf 1153029265336860732) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 954849988058529816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8657575985) (lf 1135017069743407162) (lf 8657575985) (lf 8657575985)) (node (lf 15906726091) (lf 6567779561946705330196) (lf 15906726091) (lf 15906726091))) (node (node (lf 81605370651179753903570950) (lf 107212047712272) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015240155279) (lf 116561655005208) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551661581) (lf 950367284923760682) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380159482921353264) (lf 882795691481989156) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 12013707411) (lf 864793393975787578) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834773) (lf 109962840096808) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098995421161226388) (lf 8781442887394336833544) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 114852675792889672658419804) (lf 1153014971685634090) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 319523) (lf 1143993478645350416) (lf 319523) (lf 319523)) (node (lf 68723839311931) (lf 7600878309163263246382) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 9002776796880513089548) (lf 1990885) (lf 1990885)) (node (lf 3211535) (lf 8707908142365311565886) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740061023700435124228) (lf 3359067) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59927477755949) (lf 864785690750451736) (lf 59927477755949) (lf 59927477755949)) (node (lf 117111747322053) (lf 9298113881832055013440) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104127639725) (lf 801722101559345172) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113810124955783) (lf 1144003925214478352) (lf 113810124955783) (lf 113810124955783)) (node (lf 8781505959783715651726) (lf 864777994169024542) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062963875027648652) (lf 140746078969916) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139104664576213) (lf 9003074047650059616292) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954862087049461892) (lf 113263121031246) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148056213) (lf 864793387331960872) (lf 12148056213) (lf 12148056213)) (node (lf 1728663) (lf 8707908112678497615880) (lf 1728663) (lf 1728663)) (node (lf 115457138711704186634747998) (lf 855780690384879664) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 99517413499013) (lf 9297942718657935556624) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356244535) (lf 7822338317239982850094) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047258181) (lf 1062926485121630220) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 9003083092232709718120) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 9445831974898843418734) (lf 548869)) (node (lf 1026915284114751620) (lf 7527082309176361648144) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823350956087) (lf 9298113871936450363438) (lf 69823350956087) (lf 69823350956087)) (node (lf 7852564549) (lf 8707718963693170966540) (lf 7852564549) (lf 7852564549))) (node (node (lf 900799099506311300) (lf 3228003) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59927477723149) (lf 1135001672419213336) (lf 59927477723149) (lf 59927477723149)) (node (lf 125908377182341) (lf 1144026468960944204) (lf 125908377182341) (lf 125908377182341)) (node (lf 139104127393965) (lf 1062930883168141332) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7600842271574581174410) (lf 102265520603160) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 26941189365777) (lf 1134993975837786142) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644900102929465358) (lf 1099005866588143720) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 134705544077493) (lf 765703200144965670) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3691241495) (lf 1144026468625399884) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 1144016568389681192) (lf 1499191) (lf 1499191)) (node (lf 729173) (lf 9445795890026731372552) (lf 729173) (lf 729173)) (node (lf 141304358985967) (lf 1071953475719888944) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1335435) (lf 3506485) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 900825488254566416) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405495) (lf 1135017069340753972) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047274535) (lf 9002677718788222386190) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 918833285130780696) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912455614601) (lf 950349690724188172) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143362735) (lf 747687702123823140) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 44531361882121) (lf 878307491057238046) (lf 44531361882121) (lf 44531361882121)) (node (lf 91880723694654925561987088) (lf 9371756724247253647390) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5436448785) (lf 7674512142180183867400) (lf 5436448785) (lf 5436448785)) (node (lf 1144050111280365750) (lf 8560226090190170095654) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12550627467) (lf 918813493921251344) (lf 12550627467) (lf 12550627467)) (node (lf 12953510069) (lf 1135020364117164072) (lf 12953510069) (lf 12953510069)) (node (lf 2056395) (lf 8707529812508821061644) (lf 2056395) (lf 2056395)) (node (lf 8658083905) (lf 1153019369732145202) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 9372080975723843518480) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 105015642808479) (lf 1144024268729729078) (lf 105015642808479) (lf 105015642808479)) (node (lf 15638249700) (lf 1071934784022216718) (lf 15638249700) (lf 15638249700))) (node (node (lf 918828891648401546) (lf 3408255) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 61026049810447) (lf 954865381221548056) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663051) (lf 1098994317488193556) (lf 1663051) (lf 1663051)) (node (lf 7449747505) (lf 7231916400593078714404) (lf 7449747505) (lf 7449747505))) (node (node (lf 114910844559497) (lf 878307492130979886) (lf 114910844559497) (lf 114910844559497)) (node (lf 100617462112403) (lf 1144024267119116318) (lf 100617462112403) (lf 100617462112403)) (node (lf 1744981) (lf 8781397851398063046664) (lf 1744981) (lf 1744981)) (node (lf 17114816755) (lf 9445525692740786323498) (lf 17114816755) (lf 17114816755))) (node (node (lf 104464276177038) (lf 9371657637358869921808) (lf 104464276177038) (lf 104464276177038)) (node (lf 105015911211163) (lf 7822338316140471222316) (lf 105015911211163) (lf 105015911211163)) (node (lf 2097360) (lf 747674507984289804) (lf 2097360) (lf 2097360)) (node (lf 3350935) (lf 1062977062656868412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416811) (lf 98959536488472) (lf 59926672416811) (lf 59926672416811)) (node (lf 17248559281) (lf 9298113878533520130106) (lf 17248559281) (lf 17248559281)) (node (lf 16846250155) (lf 747678906030800916) (lf 16846250155) (lf 16846250155))) (node (node (lf 96216999387275) (lf 837759150552727568) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971431) (lf 1144026463994478616) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323595) (lf 1098994318964588586) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846332147) (lf 1098968476816998436) (lf 16846332147) (lf 16846332147))) (node (node (lf 5704425491) (lf 1144021520219095098) (lf 5704425491) (lf 5704425491)) (node (lf 33538661720085) (lf 1144009971319816232) (lf 33538661720085) (lf 33538661720085)) (node (lf 974931) (lf 1062924286098374664) (lf 974931) (lf 974931)) (node (lf 114852675792886373586534460) (lf 8707800044979138199594) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1400995) (lf 7527046280379342618640) (lf 1400995) (lf 1400995)) (node (lf 68723570860077) (lf 9297996778346138517550) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892547) (lf 7674638245168773726220) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 9445795923012080205892) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548883) (lf 3244331) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 9371756716550672252944) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638576148527) (lf 9371765743541136310324) (lf 34638576148527) (lf 34638576148527)) (node (lf 16443580645) (lf 8560226075896518934540) (lf 16443580645) (lf 16443580645))) (node (node (lf 109960827576452) (lf 3244397) (lf 109960827576452) (lf 109960827576452)) (node (lf 130304007577771) (lf 837765192095219736) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670172895966150788) (lf 1135023667752697940) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1135037413930401964) (lf 9002866873271107174420) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9346855575561) (lf 13423370264) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288719401) (lf 9297933719155262193694) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967695) (lf 5460866824533992112136) (lf 131405666967695) (lf 131405666967695)) (node (lf 1103514964915290292) (lf 7010555472807673069606) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282224791) (lf 1135023667417153620) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578646) (lf 954868679756480552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564368585) (lf 6493893502061884063756) (lf 14564368585) (lf 14564368585)) (node (lf 140204578824383) (lf 8781505959779352690736) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 9298023783451228373008) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691372719) (lf 9371864822732938641460) (lf 106115691372719) (lf 106115691372719)) (node (lf 15638257863) (lf 8781388847497343172622) (lf 15638257863) (lf 15638257863))) (node (node (lf 5167751181) (lf 3539321) (lf 5167751181) (lf 5167751181)) (node (lf 26941189349391) (lf 1144013269854748696) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668906181) (lf 950367282910494732) (lf 128107668906181) (lf 128107668906181)) (node (lf 1076488969238724782) (lf 9445480653445977653284) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5435957257) (lf 954870333990141982) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 9371765731446508404766) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858284177) (lf 6493992579054663139336) (lf 114912858284177) (lf 114912858284177)) (node (lf 1693423836555280472) (lf 8707908129171172032550) (lf 1693423836555280472) (lf 1693423836555280472))) (node (node (lf 499739) (lf 1143993478645219344) (lf 499739) (lf 499739)) (node (lf 1491124) (lf 900815594528817196) (lf 1491124) (lf 1491124)) (node (lf 8389369941) (lf 6272631652368769122316) (lf 8389369941) (lf 8389369941)) (node (lf 1056833) (lf 1044939574134423612) (lf 1056833) (lf 1056833)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 810734797835190296) (lf 129205167038635) (lf 129205167038635)) (node (lf 9371810785588751548590) (lf 9298113876334496874550) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15638233288) (lf 9445669792535699652622) (lf 15638233288) (lf 15638233288))) (node (node (lf 25840603766799) (lf 3539327) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524510375) (lf 918839882200645656) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980235) (lf 1062965521542905892) (lf 13758980235) (lf 13758980235)) (node (lf 8657936465) (lf 8781442902787499622436) (lf 8657936465) (lf 8657936465))) (node (node (lf 936845489248256140) (lf 864790095440904244) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 6863008549520194945170) (lf 9371900839435329765406) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762089264516544363790356) (lf 8560054936911655288840) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846250171) (lf 855777391849996330) (lf 16846250171) (lf 16846250171))) (node (node (lf 532511) (lf 819734300642836496) (lf 532511) (lf 532511)) (node (lf 855786745484361882) (lf 9372080991117006307372) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942181) (lf 765688906493804556) (lf 942181) (lf 942181)) (node (lf 3227913) (lf 1071986461069115452) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3424597) (lf 11208417415) (lf 11208417415)) (node (lf 33538124898317) (lf 13422100504) (lf 33538124898317) (lf 33538124898317)) (node (lf 1614019) (lf 927851487286640704) (lf 1614019) (lf 1614019)) (node (lf 7315693613) (lf 9445498659048394145812) (lf 7315693613) (lf 7315693613))) (node (node (lf 96217938927759) (lf 109960827002896) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105872015) (lf 1135023662652096536) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 1098994319367241776) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007157) (lf 8707800041680603316260) (lf 2007157) (lf 2007157))) (node (node (lf 5704425477) (lf 927847087293972544) (lf 5704425477) (lf 5704425477)) (node (lf 11363716799950764785684) (lf 954862082686615592) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 103367511432038938879508502) (lf 8707718961494147710984) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141304224719085) (lf 9445777894319919530026) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 55528894308389) (lf 6641611572038928285712) (lf 55528894308389) (lf 55528894308389)) (node (lf 8389140541) (lf 7600923345159537033262) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 9002803818478277361676) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 9445777915210640457808) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 9297978747454954586128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705583) (lf 9371783757939645825076) (lf 69823216705583) (lf 69823216705583)) (node (lf 15906676933) (lf 8707908114877520871436) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 927837185984806936) (lf 97318390243469) (lf 97318390243469)) (node (lf 15503794375) (lf 9371900865823608832078) (lf 15503794375) (lf 15503794375)) (node (lf 8523735119) (lf 9003056024455457079316) (lf 8523735119) (lf 8523735119))) (node (node (lf 1140973577) (lf 138551552344088) (lf 1140973577) (lf 1140973577)) (node (lf 26941055115281) (lf 900815593589293086) (lf 26941055115281) (lf 26941055115281)) (node (lf 936862535504150670) (lf 7674476113383164837896) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1040503) (lf 936839987327369254) (lf 1040503) (lf 1040503))) (node (node (lf 1269787) (lf 79167521751056) (lf 1269787) (lf 1269787)) (node (lf 12282388647) (lf 113263120072744) (lf 12282388647) (lf 12282388647)) (node (lf 761883) (lf 9445372553860781031436) (lf 761883) (lf 761883)) (node (lf 1153061708850118846) (lf 9003056039848619868208) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 1144024266179592208) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200686117039) (lf 7084387493895012302902) (lf 140200686117039) (lf 140200686117039)) (node (lf 16577781927) (lf 765690006005432334) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835723) (lf 3391869) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026184060967) (lf 918834384642424856) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035209) (lf 1098994317085540366) (lf 128107132035209) (lf 128107132035209)) (node (lf 8657952877) (lf 7010528450110397169700) (lf 8657952877) (lf 8657952877))) (node (node (lf 97316511015053) (lf 98959536488483) (lf 97316511015053) (lf 97316511015053)) (node (lf 105564995960976) (lf 9297996769550045495326) (lf 105564995960976) (lf 105564995960976)) (node (lf 14027399313) (lf 8707601867903835865096) (lf 14027399313) (lf 14027399313)) (node (lf 2056315) (lf 9003074048749571244070) (lf 2056315) (lf 2056315))) (node (node (lf 4093812749) (lf 6641539514444890226704) (lf 4093812749) (lf 4093812749)) (node (lf 34638710399027) (lf 900822191598682156) (lf 34638710399027) (lf 34638710399027)) (node (lf 1024093) (lf 7010501415318493364236) (lf 1024093) (lf 1024093)) (node (lf 17249050817) (lf 1153025966801928252) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695816810658) (lf 109961766223896) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 70922862583869) (lf 9298023806540972556346) (lf 70922862583869) (lf 70922862583869)) (node (lf 7449960491) (lf 9445831922122285285390) (lf 7449960491) (lf 7449960491))) (node (node (lf 25840603750407) (lf 711647910458277904) (lf 25840603750407) (lf 25840603750407)) (node (lf 105015240155303) (lf 1144019866924613656) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928820162629) (lf 950357389318963242) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047094321) (lf 9002812838871671652388) (lf 7047094321) (lf 7047094321))) (node (node (lf 3422724115) (lf 927848737836482614) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 819750793317302312) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 972894631594852500) (lf 7674638242969750470664) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 70926889558077) (lf 1062942977796046890) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 532505) (lf 918813493921382416) (lf 532505) (lf 532505)) (node (lf 1126002723126591642) (lf 9297969756748374245422) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 106994141370981130044981282) (lf 8560054939110678544396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 1153055653616320572) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055082509) (lf 139646432772120) (lf 26941055082509) (lf 26941055082509)) (node (lf 11953940561512599404548) (lf 7600977398250670227520) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68726792233005) (lf 8707655917696434176020) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124955787) (lf 927848735286345744) (lf 113810124955787) (lf 113810124955787)) (node (lf 7010555477762724118670) (lf 810734797835272222) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 936861435992506508) (lf 127557509644348) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7852433461) (lf 8781695104366632828964) (lf 7852433461) (lf 7852433461))) (node (node (lf 98966046916740) (lf 1135014321366990912) (lf 98966046916740) (lf 98966046916740)) (node (lf 16443154611) (lf 927841584031383592) (lf 16443154611) (lf 16443154611)) (node (lf 1777815) (lf 8781587002582412951560) (lf 1777815) (lf 1777815)) (node (lf 140754468897004) (lf 9445804915917683802154) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 88255274378863047984037892) (lf 900815592649768976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107757) (lf 1135017068938100782) (lf 8389107757) (lf 8389107757)) (node (lf 8929278100447367282850) (lf 882782497342455820) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 8781713156148537688168) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3162419) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652258) (lf 7600896307069098344464) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 69823216672799) (lf 7822284277342989189172) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369543845) (lf 9003074034455920082956) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3178869) (lf 11476787339) (lf 11476787339)) (node (lf 792728653582860428) (lf 819754091852234776) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8486430125394151096454) (lf 950352988990685192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773485263) (lf 9445795896623801139220) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435957263) (lf 139651063988248) (lf 5435957263) (lf 5435957263)) (node (lf 3288702993) (lf 7084360459103108497438) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 639585917903945736) (lf 1712209) (lf 1712209)) (node (lf 16577880247) (lf 1098969576328626214) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579283) (lf 819734300642705424) (lf 10671579283) (lf 10671579283)) (node (lf 16577454263) (lf 954875276826345512) (lf 16577454263) (lf 16577454263)) (node (lf 104576584825608356753915930) (lf 6493920523659648335884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8658083965) (lf 855781789896507442) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 2483200005) (lf 3162431) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 7822347307946563190800) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200551866551) (lf 9371810780636921724982) (lf 140200551866551) (lf 140200551866551)) (node (lf 860263) (lf 8707655914397899292686) (lf 860263) (lf 860263))) (node (node (lf 112711552835717) (lf 3506557) (lf 112711552835717) (lf 112711552835717)) (node (lf 25841409253391) (lf 1144014369366392856) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560226109437932765320) (lf 116008409333780) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944145) (lf 8781415881189735350308) (lf 7449944145) (lf 7449944145))) (node (node (lf 114910844559503) (lf 918841537910636588) (lf 114910844559503) (lf 114910844559503)) (node (lf 92484965266054652776169490) (lf 9298023791147809767454) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1745107) (lf 747672308961034248) (lf 1745107) (lf 1745107)) (node (lf 17114833147) (lf 7674638261661448142890) (lf 17114833147) (lf 17114833147))) (node (node (lf 105014032031887) (lf 900806796556615696) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124558541550665754) (lf 954873083708735532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248755921) (lf 8781388846397831544844) (lf 17248755921) (lf 17248755921)) (node (lf 3227907) (lf 1044949469739221052) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 1134993975837704216) (lf 1417261) (lf 1417261)) (node (lf 11806492703664705601584) (lf 1144024268998164538) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15906726059) (lf 738671706776043540) (lf 15906726059) (lf 15906726059))) (node (node (lf 81605370723237347941498886) (lf 878297594512916496) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458762415) (lf 138551887888408) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947140) (lf 950373881993625642) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577380159482652917808) (lf 936838887815741476) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 12013723795) (lf 878307492936286266) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299827) (lf 918829986595848232) (lf 64325524299827) (lf 64325524299827)) (node (lf 729171) (lf 7674647250169005228040) (lf 729171) (lf 729171)) (node (lf 114852675792889672658419772) (lf 8560145027595900534826) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 352291) (lf 6420241635954756255760) (lf 352291) (lf 352291)) (node (lf 33539064504365) (lf 7822239238048180518958) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876163) (lf 9445498654650347634700) (lf 1876163) (lf 1876163)) (node (lf 3244303) (lf 9003074061943710777406) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740061028098951421958) (lf 3391835) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 59926672416781) (lf 109962705862680) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377215173) (lf 9372081002112122585152) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307900154029) (lf 9002812830075578630164) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113811198828687) (lf 1143993478645571600) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715618958) (lf 109961766305822) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 1044951125180874820) (lf 1695823) (lf 1695823)) (node (lf 139104664576181) (lf 9445795905419894161444) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 954862087049461892) (lf 116561655914580) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16443154597) (lf 109963645501480) (lf 16443154597) (lf 16443154597)) (node (lf 1630359) (lf 8781695088973470040072) (lf 1630359) (lf 1630359)) (node (lf 115457138711704186634616894) (lf 882802288551755824) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125906229502117) (lf 9371729694952907980816) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356244527) (lf 9298077843139431333934) (lf 35738356244527) (lf 35738356244527)) (node (lf 7047258149) (lf 1071933684510588940) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 9445831971600308535400) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 90119) (lf 90119)) (node (lf 1026919682161262724) (lf 7600869285471334072336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 35738356146207) (lf 9371900848231422787630) (lf 35738356146207) (lf 35738356146207)) (node (lf 7852564517) (lf 9445588726642895208460) (lf 7852564517) (lf 7852564517))) (node (node (lf 900799099506311300) (lf 3309923) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307602444) (lf 1144008871808172056) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412670172896167502018) (lf 954876384122667086) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1135037413930598604) (lf 1071938082557100052) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7600842271574581174406) (lf 107214866432024) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288719405) (lf 1144001175226744862) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929432590) (lf 1099008065611399276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135041812513980628) (lf 7010528451209908797478) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10671546515) (lf 954876383787122766) (lf 10671546515) (lf 10671546515)) (node (lf 34638307680295) (lf 109964048203816) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385241) (lf 9445831918823750402056) (lf 5973385241) (lf 5973385241)) (node (lf 141304358985919) (lf 1098975073886765104) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1597579) (lf 3522869) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 7527136352371890192400) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691405487) (lf 1144024268595511348) (lf 106115691405487) (lf 106115691405487)) (node (lf 7449927719) (lf 6272631653468280750094) (lf 7449927719) (lf 7449927719))) (node (node (lf 3020038157) (lf 3449251) (lf 3020038157) (lf 3020038157)) (node (lf 1062946280693858444) (lf 927840484519739416) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 128106595147913) (lf 950352989259120652) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773255855) (lf 7674593222366639472676) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3288473613) (lf 109964250300446) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 6863008537417445982238) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448525) (lf 9445399573259522048008) (lf 14027448525) (lf 14027448525)) (node (lf 8658002025) (lf 8707800042780114944038) (lf 8658002025) (lf 8658002025))) (node (node (lf 837756402512576650) (lf 927820693310210064) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12886393012) (lf 1135023662652096552) (lf 12886393012) (lf 12886393012)) (node (lf 1663131) (lf 8781316788803793485836) (lf 1663131) (lf 1663131)) (node (lf 1056893) (lf 8707718984583891894322) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 102816082665643) (lf 86864103194648) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200551833775) (lf 9298077847537477845046) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108541542600) (lf 8560226076996030562318) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637770711055) (lf 1135009369000722456) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302231115) (lf 950352990869733412) (lf 5302231115) (lf 5302231115)) (node (lf 8657936489) (lf 7674638258362913259556) (lf 8657936489) (lf 8657936489))) (node (node (lf 792713258540826760) (lf 109964250431534) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 102816485367955) (lf 9298077834343338311710) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327403610181) (lf 6494019600652427411464) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114816747) (lf 801734196187250730) (lf 17114816747) (lf 17114816747))) (node (node (lf 855771350710796430) (lf 774698303698042896) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 138001528610987) (lf 9298077842039919706156) (lf 138001528610987) (lf 138001528610987)) (node (lf 17181638864) (lf 9445480640251838119948) (lf 17181638864) (lf 17181638864)) (node (lf 3514795) (lf 1071984262045827132) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 3490127) (lf 10134610055) (lf 10134610055)) (node (lf 33538124898341) (lf 100059182333976) (lf 33538124898341) (lf 33538124898341)) (node (lf 140750441922736) (lf 9371900854828492554298) (lf 140750441922736) (lf 140750441922736)) (node (lf 15772246187) (lf 6494019607249497178132) (lf 15772246187) (lf 15772246187))) (node (node (lf 87420906365063) (lf 864780748316999696) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015105904783) (lf 954876376337989656) (lf 105015105904783) (lf 105015105904783)) (node (lf 130305886871749) (lf 116010288382000) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662515) (lf 1153011673150750756) (lf 16443662515) (lf 16443662515))) (node (node (lf 3556974613) (lf 109964049014848) (lf 3556974613) (lf 3556974613)) (node (lf 64325524299813) (lf 837768490630152232) (lf 64325524299813) (lf 64325524299813)) (node (lf 974919) (lf 1098953083654209544) (lf 974919) (lf 974919)) (node (lf 141304224768245) (lf 8707908131370195288106) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1466531) (lf 7600833256674315042832) (lf 1466531) (lf 1466531)) (node (lf 8389107771) (lf 9371783754641110941742) (lf 8389107771) (lf 8389107771)) (node (lf 1892515) (lf 8560081960708442816524) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 9445804930211334963268) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 6863008529720864587792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576148511) (lf 7084387492795500675124) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638241477) (lf 8707800028486463782924) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3342701) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 864786790262095896) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630279) (lf 1144030867007455316) (lf 1630279) (lf 1630279)) (node (lf 9298226494919463764140) (lf 9445588731040941719572) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1140973581) (lf 112163272884248) (lf 1140973581) (lf 1140973581)) (node (lf 35737416622097) (lf 9371720695450234617886) (lf 35737416622097) (lf 35737416622097)) (node (lf 131405532717199) (lf 6272523563778688778248) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298262528114529304756) (lf 8560081975002093977638) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282159239) (lf 1144030866671910996) (lf 12282159239) (lf 12282159239)) (node (lf 11437512780695877238806) (lf 1135012667535654952) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777865) (lf 639588116927201292) (lf 1777865) (lf 1777865)) (node (lf 1153061709118619886) (lf 9002866888664269963312) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1089541) (lf 3506487) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 9371810759746200797200) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691372703) (lf 9298086853637220974644) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638257831) (lf 747675607495917582) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060971) (lf 837769590141796376) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595131529) (lf 1098994316951322636) (lf 128106595131529) (lf 128106595131529)) (node (lf 1144045712696787118) (lf 6494019616045590200356) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 44533509398537) (lf 1134996726899245086) (lf 44533509398537) (lf 44533509398537)) (node (lf 105564995961004) (lf 7084387480700872769566) (lf 105564995961004) (lf 105564995961004)) (node (lf 14027448465) (lf 738665109706276872) (lf 14027448465) (lf 14027448465)) (node (lf 1693418338862825560) (lf 8781695105466144456742) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 172045) (lf 711647908646338576) (lf 172045) (lf 172045)) (node (lf 1573046) (lf 7527082324569524437036) (lf 1573046) (lf 1573046)) (node (lf 761941) (lf 6493992581253686394892) (lf 761941) (lf 761941)) (node (lf 17249067261) (lf 1062953972912341052) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649227) (lf 819741997224149016) (lf 102816082649227) (lf 102816082649227)) (node (lf 9371806279240076607646) (lf 9372080996614564446262) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1925227) (lf 8707908115977032499214) (lf 1925227) (lf 1925227))) (node (node (lf 43432789811215) (lf 89619861536784) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015240155307) (lf 927847081589604376) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893197963) (lf 950352991003951142) (lf 13893197963) (lf 13893197963)) (node (lf 7315529777) (lf 9002803831672416895012) (lf 7315529777) (lf 7315529777))) (node (node (lf 936845489248256136) (lf 927848737702264884) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8929061901273753084066) (lf 9372080983420424912926) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102762974726248130400632852) (lf 8707628889501600137224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372081034555501134010) (lf 882798990016872490) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 2080579601) (lf 837748699420753936) (lf 2080579601) (lf 2080579601)) (node (lf 1126004372998078634) (lf 6862999539014284247086) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 827459) (lf 7010528436916257636364) (lf 827459) (lf 827459)) (node (lf 3293449) (lf 1099008059235991612) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3490133) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723179) (lf 112155286634520) (lf 59927477723179) (lf 59927477723179)) (node (lf 1630403) (lf 954873085050912832) (lf 1630403) (lf 1630403)) (node (lf 8389501005) (lf 792714902304587796) (lf 8389501005) (lf 8389501005))) (node (node (lf 113810124972175) (lf 918813493921603600) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458746023) (lf 1144030862041055256) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323533) (lf 1098994319501459506) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852679253) (lf 8781587017975575740452) (lf 7852679253) (lf 7852679253))) (node (node (lf 5704687637) (lf 927848738507571264) (lf 5704687637) (lf 5704687637)) (node (lf 11363716799950764670996) (lf 1135006070465789992) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1777875) (lf 7674728314962298044424) (lf 1777875) (lf 1777875)) (node (lf 140754468946164) (lf 8781713122063677227050) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 55528088969221) (lf 6715398548333900709904) (lf 55528088969221) (lf 55528088969221)) (node (lf 4094074925) (lf 9371810776238875213870) (lf 4094074925) (lf 4094074925)) (node (lf 1990851) (lf 9445525676248111906828) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 8781713142954398154832) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 9371765723749927010320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216705567) (lf 900825490670485556) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906676901) (lf 8781695091172493295628) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577765) (lf 954858784151683096) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512007) (lf 9372081009808703979598) (lf 13490512007) (lf 13490512007)) (node (lf 8523735087) (lf 9445777882225291624468) (lf 8523735087) (lf 8523735087))) (node (node (lf 26939175854089) (lf 139646432731160) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288703017) (lf 9297942726354516951070) (lf 3288703017) (lf 3288703017)) (node (lf 1071971074416656526) (lf 8707493781512778776584) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 974903) (lf 1044926379994873894) (lf 974903) (lf 974903))) (node (node (lf 253979) (lf 774698303697911824) (lf 253979) (lf 253979)) (node (lf 12282388631) (lf 116561655005224) (lf 12282388631) (lf 12282388631)) (node (lf 1007691) (lf 6051198665889813790732) (lf 1007691) (lf 1007691)) (node (lf 1148555360443678910) (lf 9445777897618454413360) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128457) (lf 7600977371862391160848) (lf 57727649128457) (lf 57727649128457)) (node (lf 140200686117023) (lf 9297996782744185028662) (lf 140200686117023) (lf 140200686117023)) (node (lf 15503777959) (lf 8707628892800135020558) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (node (lf 34637904994319) (lf 927841584031383576) (lf 34637904994319) (lf 34637904994319)) (node (lf 128107668906121) (lf 950350790772703252) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976913) (lf 7674611236765148987428) (lf 7449976913) (lf 7449976913))) (node (node (lf 114908697059469) (lf 102265520603176) (lf 114908697059469) (lf 114908697059469)) (node (lf 105564995944592) (lf 900825489194090526) (lf 105564995944592) (lf 105564995944592)) (node (lf 941365585509941392) (lf 8781388844198808289288) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523849851) (lf 792726996932493354) (lf 8523849851) (lf 8523849851))) (node (node (lf 10478164998019837231116) (lf 6715326490739862650896) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 34638710399019) (lf 900825490133614636) (lf 34638710399019) (lf 34638710399019)) (node (lf 778319) (lf 7674584201973245181964) (lf 778319) (lf 778319)) (node (lf 141304291885248) (lf 1044942872669356092) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 918821190502694936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4362592305) (lf 9371810782835944980538) (lf 4362592305) (lf 4362592305)) (node (lf 16040960235) (lf 6272631656766815633428) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863667727) (lf 878288798419763216) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524477583) (lf 112163608428568) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388872717) (lf 116009885728810) (lf 44535388872717) (lf 44535388872717)) (node (lf 8657707057) (lf 9445534696641506197540) (lf 8657707057) (lf 8657707057))) (node (node (lf 10134659219) (lf 954870335600754742) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 837765192095219752) (lf 1482805) (lf 1482805)) (node (lf 1098997070630109332) (lf 8560081958509419560968) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 70926889492541) (lf 1071950177185005610) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 532497) (lf 954842291477217296) (lf 532497) (lf 532497)) (node (lf 9224227823600260169882) (lf 6863008546213539004462) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 8707628891700623392780) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 8707800055974254477374) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79790579942186610048679940) (lf 3424599) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926672416805) (lf 783720896249823256) (lf 59926672416805) (lf 59926672416805)) (node (lf 11953940565910645915652) (lf 9298077853035035983936) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 110016824868412175078228012) (lf 9002803822876323872788) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 113811198697611) (lf 1134986279256612880) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959783715651750) (lf 819741997224230942) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062963875027697804) (lf 129756532932668) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68727329169461) (lf 9445777891021384646692) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 116558232961156) (lf 1144019869408149568) (lf 116558232961156) (lf 116558232961156)) (node (lf 99517816152213) (lf 1135007169977434152) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728711) (lf 9002947931467330224136) (lf 1728711) (lf 1728711)) (node (lf 2089087) (lf 9445831937515448074282) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414891845003001860) (lf 7600842263873569800208) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 95509714830349899919687724) (lf 1144024268192858158) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1876069) (lf 936825693676208140) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 9003074085033454960744) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3195187) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 7822257235954015617040) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 69823216607263) (lf 9298023803242437673012) (lf 69823216607263) (lf 69823216607263)) (node (lf 9003074085041038983332) (lf 9445795892225754628108) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 1062946280693907620) (lf 837768490630152216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128106595147973) (lf 950373879711924232) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203773485231) (lf 9445804903823055896596) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44533509398543) (lf 810737553727979550) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362477609) (lf 900818892124225566) (lf 4362477609) (lf 4362477609)) (node (lf 5436465229) (lf 7674485120582419595272) (lf 5436465229) (lf 5436465229)) (node (lf 17114783975) (lf 8707718977986822127654) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579275) (lf 837748699420622864) (lf 10671579275) (lf 10671579275)) (node (lf 12282290327) (lf 1135019264605519912) (lf 12282290327) (lf 12282290327)) (node (lf 1728715) (lf 666609714691473420) (lf 1728715) (lf 1728715)) (node (lf 70927023841345) (lf 1062947375842558002) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630683653) (lf 3211583) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267570048622626) (lf 9371873810140984098832) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 105015911243935) (lf 918844287360794678) (lf 105015911243935) (lf 105015911243935)) (node (lf 7047274537) (lf 801718803024461838) (lf 7047274537) (lf 7047274537))) (node (node (lf 774698310208405636) (lf 3539325) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026049810471) (lf 864793387331960856) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262138234951729288) (lf 950373880517230612) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944113) (lf 9445498667844487168036) (lf 7449944113) (lf 7449944113))) (node (node (lf 97316510998665) (lf 810743601377476654) (lf 97316510998665) (lf 97316510998665)) (node (lf 92487031319406406334308386) (lf 9371810767442782191646) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728707) (lf 7674593206973476683784) (lf 1728707) (lf 1728707)) (node (lf 16980599027) (lf 8560081977201117233194) (lf 16980599027) (lf 16980599027))) (node (node (lf 87421510402190) (lf 7600770206279531741200) (lf 87421510402190) (lf 87421510402190)) (node (lf 94905178124558541550600218) (lf 1135017068803883052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17181638864) (lf 9002749775282748817420) (lf 17181638864) (lf 17181638864)) (node (lf 3252619) (lf 1062963868517138492) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 9597689991) (lf 9597689991)) (node (lf 26941055131685) (lf 1144001175226662936) (lf 26941055131685) (lf 26941055131685)) (node (lf 12953575601) (lf 9298077849736501100602) (lf 12953575601) (lf 12953575601)) (node (lf 16846282987) (lf 9002749779680795328532) (lf 16846282987) (lf 16846282987))) (node (node (lf 81605370723245044590043146) (lf 810737552788455440) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 131403519221903) (lf 139651399532568) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827885064449117683724) (lf 1044951123436044330) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1990771) (lf 1044925280483246116) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 954870335869190202) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 927837185984806952) (lf 29140480991253) (lf 29140480991253)) (node (lf 974937) (lf 855758700152324104) (lf 974937) (lf 974937)) (node (lf 114852675792889672658288700) (lf 8707718980185845383210) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 417827) (lf 6641602564839673528336) (lf 417827) (lf 417827)) (node (lf 4094124085) (lf 9297978763947629002798) (lf 4094124085) (lf 4094124085)) (node (lf 1876131) (lf 792710504258076684) (lf 1876131) (lf 1876131)) (node (lf 3293455) (lf 9445804926912800079934) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740061028098951421956) (lf 3490139) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 33538124849165) (lf 918828887084204056) (lf 33538124849165) (lf 33538124849165)) (node (lf 117111478853765) (lf 927853686846767180) (lf 117111478853765) (lf 117111478853765)) (node (lf 139104127590605) (lf 9445534687845413175316) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 6420178585566483398790) (lf 1144021517400522768) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 918821190502776862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806735) (lf 1062965523690389572) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104664461525) (lf 9445804912619148918820) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 116560313360516) (lf 138551888470140) (lf 116560313360516) (lf 116560313360516)) (node (lf 16443154581) (lf 927843783054671912) (lf 16443154581) (lf 16443154581)) (node (lf 2023575) (lf 9445777875628221857800) (lf 2023575) (lf 2023575)) (node (lf 115457138711704186097745982) (lf 936845484885508144) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 125905692565637) (lf 6862999522521609830416) (lf 125905692565637) (lf 125905692565637)) (node (lf 35738356244511) (lf 9371864819434403758126) (lf 35738356244511) (lf 35738356244511)) (node (lf 7852630117) (lf 1098955282677465100) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 9003083094431732973676) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p28606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x427e6b0909f036206cc6928d152173056c85bc04b02e942d61338d60a13f0dcc84f50b380ba085a858c6530ced42be22f82db066942b622f8334a157125c016447788d2152423b50a99ae2429e3059080a14b024c84e500d8caa4032829c2e520a5428e2a8870c83bf184c01d8d31005e010401e80391ade349468a846d0aa2077a850c2731ac1427e69281b11ac142760ec825f0479426e2c68580a133182c3225097893e191a84ac60d0c89424e7fe81f8a12301bc1104ffd86ae078c01d8d311ac23ff41ac83671aba35dc1ca86e72015423e32b8688834706940d1802ca11b07743fe88090426001c12047d391621f4a845c80d0f7e1faa844c6551ae9421e171806904ae1784111508583460f4283bc62920ed41b63fe88af102e0c923ddc7bb001d411e30b8688911f11441d5484f83b60aa41088213070e01746b582e71a3d139e33285aa891b046c68f424388da077e278848c8297139c2d5403b9ac200ec0269046807700ec4478d251ac2213c6bb814b03c2185c102820705220dc46a582431aba07741dc86e102aa0d040ef8821113e203201dc03b1aaa35cc836803b0c221914314900e911f07841bd888f040d420e1768d1ea10318bc322507f80d6160283dc46d091941e60378580a0ef1e2c355506b80d2087a833c21b043a006c2f0825aa08f419c68a4b5d8c3607845ae484f8c3607844278b5d86fa080a427d07706fa213a121cd4b0076355482382ad048601a468f484f853634546b0861b03c2419c10342439a9600ec6aa81e10552411c157821f0c6635d20a5c1e106ae090c0a583b3109e223c103801516ba35dc83b889d052235743e28d4a96bb0d5c0f0888f040e01448358d24911f185c83c484f86ae0784101861720f51f161dc8d608df31f1444745ff915e1ff2121c1dd1a960d5c0f082430c2e0a441014243a0ee41ec5ae8d7682970d5c01d8d5503c2052c12e82030402185c0268d7304fa34520a5c35703c2052c30b8203040e0a6c37c414b86ae41f46b7846903c235cc83b8d770bfe052c83d8b5d1a9641e4103802f009a014468a8d250122136c427888b048541e66b9803b20f2355283ec1e100aa1874103507b9ae60d5c01d8d5503c2080c83cc61120d9052e83b8d771ae60d5c01d8d5503c2193c32886531aea352c5ae9061040235bc009804d04ae345427d82eb09b6052a5aecd7306ae00ec6aa81e1051e358468a835d06d23574692805102b6081c2ed86110c3a402c1a98d711ade13ec1ca8393048e136c69f8b5d1ad541de01d861b20ed2d7611682b116b941de6b98d550d96403c6b890758c5219123dfc7bf10011446237806b0a2218c424e50738ca608fa838c6870cb7196432d85aa83bf097401d81df1aa941be3fe88af102d41b63658d70a0d70da46b041df83be08fc68a8653053635ca0efc09104c608f201dc03b03bd41a63ff90659162202a1bbc1e1059a419410285d70bb20dda832c0110026087c2f08256a0ab11b402a861d0911223623680550c3a122a445c8af10111ee63ff88b1103d0dde10f801b04ad00ee0f082951ac23454833803b1ade18741038d61052a34541bd906480770a5468a82891a96024414b8d730ca607746b0825d0c02136c01d83771aba0ee412188090f72222c33b81b50eb234941c08d7686ef0ddc8324853913e214a01dc2951a2a00ec14b8d7309b618042348d610512352c83380910ca6077412e81e1040e176c30d8d770eb219dc445888d0f721efc4048853048611e41d983b90a92357482a8d24a0cf0144832c1b51a492276373835283bf22740ef46f980a2345437c8d24a0c70b3c129489d80a234940268d150df306d46b041dfa0c235bc0f08201040a0d5c1bd837106fa17642fb86171a4a35746bb8d611ae605542a481df0dc21d6437c889d0f7220741a083b307720ed46a58d6b059e0952830c1e100aa1874102505f809a02fa82ec88d20b7227c3fa50598c0600f40fc50578cce028c12c505582b60d4a427c84f02de11e2829c6bf1ae9414604e8fff8cc6095a0a5cd150602347c0a5811113c91a462c585c08d1b1a342ec86908fd7077402e82bd0425041e46187ea820b041400d81069ffb34c46b083651a493fee7fd8fff1fee1ad47fe4ffb9ffe3fea827c05b0c4a084a7ffcfff0d8e1acc8024fff9ffe1aec801504d813a197412d504b914a229c42450498c822bf2823cd3f1aaa0aac6a5464d8b1e14d42e0464b8c9a175c32550458a7a162c2c04d33845a089469950438a4e132428a504181320a2c05f44ad85ca40fa24fc4ad093e160281fc6630d5940f63328256a077198435450398e9a1d2c2fa5037833e00b2261c625042912f62618571097940d623685510c321232330c6610cbe16aa819c8b710d51f9643688a70fc9219e267851a8f8f1f1c43350318b1e14ac815878b0b7d40be3a1902d848e0f4a815c52b2053124c28c5027892614ac28a50258e921e4a811c5310b7d40863a187729633109c2158b188d631c843a4879705d60f4a357c6b10bc21aba1e7c19907be0ef21e6c3cf0b520f3280fc187033a071a80ec60d0c85406e33c867f0be9406633d86810be9405e0d081c0a02b0cec1c650138b121cb2808c6bd0d6e3f12807cd751ae61ae46aa409b812e026c2d5500d83ba0b0c1db823ea017056c1a8500983b207d2803c04b0181) (ReplayFast.packedGroup 6 0x1fdc0fc4003801a00146aa80c91ad60aa484f8d5d007634c40ec80031a3e07b469f82f105c635d46a58655047e202c4588819064a08cc0f741ed870e0894192881b113e07b48464003800a35540648d6b0552427c6ae803b1a6207640018d3f070e089402e832520de083a001c23d113e3ff4001423d801a00146aa82a9007634c4406881b214a0c946a5823305ca07be6b890a7201d000e00680051aaa427c6ae803b1a6207643fa882121d208cc6b8862f212a35dc30386e103f2000c1a041df8c1e425a006c0c91ad6427c2e78d5c800b03246b5909f1aba173c84f8d5d000a35dc370803b1a62181c1b082a903b208f46a581ef1a7e0b6416b81df1aea347c0498245101a227c3fa8821110a0d04001800d03f217541358623215235ca0f7c23d1a96427c6ae80051aee1b8401d8d3106c203246b582a903b20e1c19f88231122200c40783f71a3e0b7c6ba86550c4e07ba1fbc09300ba4354122423da13e35740028d770dc200ec6988361019235ac15481d905a20b341698d1f1a7e35d41c3805d0c4e0cfc3dc8216800b03246b582a9213e357401d8d3103b2130c00285f70b9218243018d6f1ae608f416882cd051a197468f8d3f0d161a241c3805d09e21d443b682171a2a35846bc87fd04fe0ed41ac8455115e20ec1fb423d898600140648d6b0552427c6ae803b1a62352c1dd85cb1a3e0b5c69f823d070e203444f81ec847b03246b5909f1aba0eec154823c83db17342e481d91002208410881ed067d172e06485cb007634c426180050bfa35c43018d730196429c17f45cb898600142e480c91ad60aa484f8d5d007634c40ec82d305b20b7c6a58d3f1a3e0eec1c3805d0126085c8348244898703246b582a9213e357401d8d3103b217440ef8d3f070e130c6ba82d305be352c68f83bb00ba085c3ff88b1101608f611e8d608987427c6ae80c91ad6173c154803b1a6207640ef8d3f0ba2427c6ae80c91ad60e1c32a8d4b05a2347c02e82170ffe22c440f85d321d60cfa0efc2cd05b242246a54005800a18842618d7505b234fc31281de8987188431181dfa12a35c2002c0c91ad60aa484f8d5d007634c40ec81df1ae600144448843100e204c2618d4b05a20b3468f8d3f00ba0e1c10b400583be35cc0648d6b0552427c6ae803b1a62001445887f31016207c2618d4b0b96173e1da8d608b9700ec69890cf213e35740648d6b059a34fc1c3803b1a6243ac0ec833d000607e2261c1d9077609ac83940058ffe00146b8860d03be35cc0648d6b0552427c6ae803b1a620764322862f1a7e0e1c10b800100ba347c1688d4b04d6172c6b04005807634c40ec8d6109860014020803d0baa35bc69286df0c320dfc85144c3819235ac84f8d5d007634c40ec83590b96099c6a582d1059a347c69f805d070e08a426190c503ed077e0ef80c91ad60aa484f8d5d007634c40ec8d61076a172c133827f1a96345416882cd1a3e34fc02e8387042e200444f884104ba434c86883368b97427c6ae803b1a620d640648d6b076a0aa40ec81f90fe222bc3fe8809047e43846a58d3f05a20e1c8598d1e83df085c0038244819300ec69881ef1a9642d406441ef909e00ec69882cf05c235541128d3e8193213c01d8d3103b207bc44f880d019235541128d3f05de0bb486e41ef8552427c6ae803b1a6207643fa8801110a07bc2e582d505b60b7469f8d1f1aea017432a8627042e117c1c287c51aee173c1d48d7306ae077c0fc47c583b20d8437090ef03f1173e01d8d3103b2173a2e5c1ef10421fd4427803b1a6235541128d3f05de172c80745cf87520d5c1bf90591a49172e84f8d5d007634c40ec85cf1aee0d8437081f90006172a2e7c03b1a6207640ef909283df20843de884f213e357401d8d3103b217340f681ef1a4a05542e5c7c5068107be01d8d310c0e35dc3018d730c1235bc42781ef0b9e172c15481d900a6154481a84d309e234540488241102222043eb80af2106355416a82db1a7e347c02e800f06fe054c0be5083909e00ec69882250222420c69f484fa13e357401d8d3103b2213c69f82d505c20bbc1768d551a9635d468f825f21b6203444f87f521d942360ec87f5100207d4000820e909f35844278d4b213e357401d8d3106b2099c4278d4b007634c487490cd0fe2347c45782f3211a35d2877c0050ba9213e84f8d5d007634c416782e91aaa35d4313884f0ffa22bc3f890a1213e357401d8d3121db43a4875c3591ac143a601d8d3103b207c40f9802f008200f401c86030c0e35bc6928d151ae635dc2789034a1cf012c01650e58cba02641498258a1c702842d550638132418a064c2dd211200ec69881d905520b6c12080931a3d031606280130191434622890d0a1c30aa4166823d1a95437e30c8708a11b195484650dd9aea347c86dc655058a024c12050d985ae18bc83550cd80ba0af40ec90d9042617242e881f3219a435a86cc1d90ffa1ffc45788b10fe2202c0f985cb21af024c15e8240a11b0afc313908ca19300440ba500d813a432211ec03b1a62099c0ec900d047a35d404982df1a3d43562e88216a1a704d468f845321a306e421050cf85023582866c88b0fe1432e0f383750dce0d4242ac88110a943261688256a18f182c83a50c58bfe1fc2861c60b0d1643062f08644a17f117c16a832ea17b031c85dc4e90b55)) (q (ReplayFast.packedGroup 6 0x229c3e14875914e229242cc8b710b1217645b885c9087230c43a4833918620ca248c8430921215e42188568fbf22043ef47cf91021f3a41ec8af10791f6645787d88bab221c2ea459d90fe167243ac87b0b39216643e859c8adb21e42b647c390ee15b23dec8750ad9124642c8490801f1f0c00743978f7a003a10ac1db042905761ba86e702ba0e5c1a848218b1a20823c0c5b90f01404e38b9012a1b7077486d500d83ca4032835c1e320d50d060f28340a09b0794826489d83ce2272256c633095940f60f2903c84130784104420783c2081a243c46d090d122e236848a8dd7150437541618a860582101c1e1040508160f0820484030784100422183c60882111c1e30445094e0f28252843f078c10f421d83c6087210dc1e30435156e29e855a8aab14f42aa45598a7a1562268c47109a112262368488893b11bc24e425b83ca096a12ac1e504a909660f2825884af079412b435383ce0d4a1aac1e706a90d460f38350869b079c1a6434f83ce0d3a805c1e7201543e62c790f8a14310ec850508d88624232872c1e521c943660f190d8a0af079482b437785120dda811c58f2045446e2c785c2a23312542c05117899213da88ac0ed2227068421f81c2a2233ffc396510f8086020a886c76d09f5442e0c18390a16b14f437f90b4a2131cf48695107894e1602882c54919d91ee637b87b8a20714ac2e05101917a217e441885e8f7314e42da83f30f7143fe43788bc8f731d7c0b787b8a1fb1624378907314c3298439750fb81c6039c01650738b1216d483950f98a62170287bc7170e5943d6828875ea1e71324878c52709e5352e38a879b0e6e16d41f986f321261d7a45ac8a30e5121ae38a879b0e6e1614378872d114622dc43588b51a95412e825845c993f078464f50ef888a0712876c31f08b943ae2dc87150ef943a63a0873f0be91fa642687e8a1c3075c0ea899691831cc445088c30b7223043be48358e7616e420887190ef918de31b8834a1bb1cec20883cea1ab1c5c39850d38892002a868c0b9005922a607e90288a9b14e42a645538aa6208423e868a8f83003c44087c0912f1cc434a8897115121be441886e9a8b35f469b82291a8921864618860a19f011404148078e86201a5dbc043017d1f8e0f287e294f7106c85449e194f6074c4f0864d176d433629c858502de1bd42d7854e904314f441043f78a7a0fda44bc6dd1132225a85ac47d0aa51ac639086b1106142ce20d820d06163c32854c20d0721424e3969051a12622d2358c749087a068485083d30d624142852c5890b6a14e40b486f10a9e428e530872ca0e714e40b49072a143063484fc1a1038d427626485aaa12f1bec2fa50538b5a414a0f6c1ed0e59003621287b30019424e45b88a28fcf1f9c44188bca0a71cdc38a85390b0a1bc482950918e721bcc1f0875ea11b1c84844c7b11ae9420e29c90738de2153a2abc53d0e06155a837c43d001941a62868104a0a7153c435886f116e220c45188c5117a1ca43bd86b30eb5298681988a2938f29840e989c6a06b0ef44159015916e20d23ebc7370fad20a64618828a01f1a7c7fe4fff8fc22282439c8c310e615b27fec71b0e3e17d26bcc3390719212e426884a9aef2324432c89910c935d639e87909ae30ce40c1838c9adf1bcc3964d6b8e2e40526aec5851a9716d429c86f10ebe06c42a74b518f6a170a1e7c33b079d271e5a889c69a7f3efc698c6c51f05349622190169a3f1ebc2e14b518c9a2d42401c5b9083e200a68ac5410b55327e3088202915710bc455805f038922ae2178801091a067401648918852405a444c5330b8122162d4876e905b229c416486d8e861dba2e6c5cd1181213e21b87910b520702422c04b02ea210601180c68c8f182c323483b858a3e12418c74908861e5a411c53d0aad208623d8552903f14a426484f4903b182c344408d8a7a154a045c08b00220232407c69f0d4617d2405c3430799202639c83db0ebd201e1a183d090071a5c3bf4801885e1ff60c681c08fef067c07181be8feb213441847ef8c6e21aa3f1c65d04ad1f8646188c08b970fb42e547d78b721c6420e877c8983124c26047c5916e22d23dcc8b90a9e1b86453886c8dbf10ec0c690168c6f22dc46245d391061fba2e7c8b70fc5173646188448b971e7c261c7370ebd12360cf81c083eb01040fa43f788f615521a0c09905ca3ffa11ec07b03df1ff445787c883bf18dc31a85808077198c355400d8e92002e39087908013078c31b9090800b17a42f6815f06a5000e01d8d31000a3554850800d000a3554154909f1aba00ec69881d9000607bc0048d3f03be35c411990e90fe222bc404881d07ee0d04005909d04790fde0f780051aaa00ec69881df1ae208cc87487f1115e20240048d3f001a0aa40ec85d3047e414c6a5433f86fe1c2211ecd4b05c612320f6c8ab11061f820efd09f1aba08f46bb86e1007634c430381ef001234fc31781e3000600340028d5507ee18bc84f8d5d007634c40ec8c9f070a0e7c1d0833f03be208c6b78891008207b211ec1ef001208f469f43f7844201a4246433d813202fa11ec62f212907be84f8d5d007643ac69840c98096026c05f4003800a35540648d6b08ae000a004c0051aaa00ec6988225213e35740648d6b070e003415481d921d21fc445787fd103a083c004833c83db) (ReplayFast.packedGroup 6 0x1f1426e915b0eb5491e263869509c2232c3bd500b8b164914373900b248d4936373924b8c261c22924c58b248702349218822a48f1c2430c8554a48b208c046815b2487014c0ba5241848e0a7a91fc79b0e6e1cb6396923d9ffe1dea91dc0110181133e267802ca473146428b857d0b4e071a1fbc58d07ed48de025804f0aa943ee91090faa46b351c0c88e66a1f743ec81bd221038a070c0c59036a4673ff43ca40e581ca03a401651bf809a46fa918c0950205403e3c8900f0f2548be2d284f2a45b10a40d083d0a45706840e152298aea15f425f40eb893603ac28a5227a18a084a912c01506a1488e2f4870ca44306740c381c0a43f1e6423346a18d4211d2843c19d210d3de612f8f78a43b066c1f087391ad5486e21481c2a433061c44852178e5a41443b250dd8d0a1dc21b6c6f5219a05bc1ef833b06d918de86e86371069485602180c0a427131c282521182de3a22907c24707993f863d38fe0a247062c891503581da070a6b5c33b081e40d46b551f3a3e63a5a906c52f0b8938960b78e2503723a32905c58515b548260e589a4a4031ecc9005207992a1a646035205886603b40e252038d2e1a5460052018b86213e2b98575109d47fe88d8c8ea3fb2d348968b4aa3f71e843d38a44a3f31c5c87e4ea18f4e3a828fbc7a7214947d62c785350b8d29862c28a610a9d47ce0d88fcaa3e310ac3a4879123df15cc2e151ed8a6617128f5c1c9164147a639c866f0ec1479e07e81c29ad706146b551e589a216aa6b5c40f1ad5478e2ce88bc8213042429780fea34f1c5c8d351e18e8e1e5a412c54f06db20941b647d5a0b61f528efc5750b85467e379919ea3bb3d0c7a287271e7d475e8eb91df23ba3cdc13f8dc8a3bf097c13a82731b99477613382691bbd475e8eb8ec11b5e09b475751d7a3ae36b413c8eb2a3b7097c13b82731ea94766133826b1f05475e13182611b6547568ca864323a7178c38651d19f0e37b41368f42a39f0144104c61b041147363d086971fbd472e39f8770a0f7014c83d51c981e2053a8e3c781238b3ffc39844a38962128c2c0462d8c5a18ac2c051958c1a46528e1c7a11829470613382731e8946fe30b829b041146f638a8717142d46ee55591afa35e2c8a8dcd0ff098546de0e78a38a36b1bd450551118e6e44443be51b38e2a1c5c55e51b187a240f41e651af839e282a8d6c6e111721d8a149c2930fc546ae213902ca3531fd446651a78b0a1bc42d69154904b21bc41251a58dea1bcc57651a39ffe20d28d0c7e11069467e8499090a33b1e6c577518d8f362b220bfd18d097105e60bf801502f1466e378872ca333004c04251978d2e1e02440c09d1101465630587748f731cdc3dc50478cba411a8c9c73b082a1df28c8c8752025463e04c8256a31b012483d518b88e216aa8c4c47309e9461e2bf81c6a27f105489f48078342201a8c2c04d0411124638a872c801f124400745d58baa215423a518384a20f4a8c0c62f00220882350c8570ff51a76350869d0be945fe30a8488a2fb067c07a81bea2f712742c051798e163f528bbc16f1d15232e42f88caa2eb1c2c37b816f07e63a2280ec60d203a22fe2f18708877b0ef441cc839117d45ce3728708a2e3025405f516f8e921e5a8b6c6410e6545ae2cb84e0a2d30bac81f5167898e210a8b2c04f0c32122a8b1c1c701f303cc07c802ca2c30d2c375511f8e32447a8afc61d20f5457632b868aa2b711cc376808ca2131ebc8845159889207028a8d1510f01455e43288c90f014556851854ea2a7013c244515181960fe40e145018a0235dc3bd514f812a030a8a6c5a509f1452e39084490f2d452602f8084a28f1e9c39b913d8e2a44f28a2c4432281450e00e8174a2831d243c847ed90ca1fb289fc6970efd44f634a877aa277012402184faa27313cc027848aa26f012c05f5135899613ca899c5970ef544c62c585bea25f23143e29052a25b16246a5512b8e9a4032894c7370e2a1dea0c4c02302e905860c48160a24f006c042450f8cc2143c26848a78c261a220c7c18f114d4436410847b221944962ce88ca9137162c68f47c78f8e226a891c1870059448638a911f8e6e1df21a2c66f0db505861a28160a23b186424447118992144a385c7110bb61c2a86bc5fd2011421e0c38160a0df1cf43c945578b16155a833c73b0ef9418e3d7906ea0b3183c24450538b6a1ce41f3875ea09f198c12c4d3380aa18741044b198e7a1e3a53dc4c70a01230e0298488916f1a5c20d8780916313942d548038e6e200a457c04500921552455c18f00ca1602453c1890059229626e850110c2216a2a9c53d0aa5227e0c688aa91331c6453d48878f42414a0fac60903e9172e2da85ca91070794833488183ca421a43fc28b20c521f60ed90d690f708ac6994879845e413a43bc1d920b121362148b18841f076c107421383b6084a10bc1db042d08460ed821084830774120423f83ba08fa122c1dd048911d6234847488f311a423c41f383b207ca0fcc1d903f1140e2db85028a9f14e42a7454b8a72152a3bec5b90ef906ee2dd81ba8eff16e43bf477b8b721dea283c5b70a0d14062db85008a0b16dc28241f783b207da0f8c1d903e120e64268838904f2134413459d910616721cbc89f072d1f3644f87cc8f7722c43dd4851916221423f9c8b10fe5205644c88148f87))) (q (q (ReplayFast.packedGroup 6 0x21743be859322d54d1e379866f0eb935d63d78d748e531ca4828875aa68b17042b885189fef3b2c8ec8f40987b1c5c38a8c3c9f573eac37986f118393eae60f86f518f53e9e7218e2b04ce38da7a5cf4b1ebe3e9c1dc8fae9e973eac7aa83b51e953eae1dd83b71f3d3dae237853f0b0102c605880b700593b1616c82d50f2d37b67ca8ff704ca3daa44bcded0a923672399cf7d1d8a0a047c8472b9efa3e1c2a48e6e8dbb3a047d585491f6501fe90987c70db901f638a8896800301f4000807e8abf1cac2af8732a6871c549a0c695267f1e046bb921281ef03dc433492f925e24c401653398b8615cc99c533d887e405a99dd1df03894ce639e844b0f214cde38a873b0d2a1402881c58f22054cd60e285750b8143be0c690eea66743fc2a553318ae21702997c52f0b8215c42ba85150b4e06fa996c5e703c607942f686a905ed48fe3208a6ca3d31c5491f4d6b8b6247a20cdc19b1ad545b62c4916ca60b1974982421983c60862995c719116d4a9e0c381be83e717f40f951d984be4762401c79d1005482e2c490d4899f1e8c26751cf81324a9a8acc047040142d62c4920a900f06348ac443b8876201a0fac1d903e921fe0f2887e910f16e444350a38b16155284dc381239d424e2c690b4899f1cec20090ea8937146428b849b099d143e29e909a89431bc4851854a813f16ac04f850e893b1c5484984c280cb0194250849c914b131c4525329834206fa1edc3db23d14c9e3da9268a64b17942ee8644927b19bc338893ca48f147c9235295a52a3aa2991c8c50f8a130a878c46d08e243c249cc64112714a566be9294a643162c046531788e217ac23785e50a5e4c5c28a531f9afa25fa98ec46d08e214cc2794eab839224526bec46d08de17942ee858f0a6a191425c4d459afa351411782351d554c6e87f875ca63314cc27a531781e21aac28953158d56146a983c5a90ee14a560e4890c92931a6434a89489afb35f479782271de93aa60e481cb11a535060e4891090f734a4983887b1d5208c46a04dd3a52a374a989c1e924fe0a049485311878a16aa987c7e9036d4c362168466a6171d0c3b84f799ef23b4a984c7430b554c1e6948d571d92089c7875305851a1a2a981c42708cd0d1629283448ecb091c0fe829c8cbf18a432f85f48ebb1d742c9876490af02743318856a34716248d190d4a603006c05f4243809e185412152ff9446103c50b429381320a4a334c6690be921e60ed8878a5fb018c04152fb83ca09642f5802ca50b013494252f98132094a97bc61125eb013410252f387364bc6317821ca5df1844976c04704094bae03d87cf0ff14ba62f0868aa5cf072449852e58c660882971c4b5010d08662f2821900594b863178220a5bf018c02f82f8a5bb072c51752db8c5e018c11046538ca60902601c69518054b66319821ca5af01a410d40cf97da033c4f952d580c6087a969c06304354b46317821e96bf1a5c34a8b5ea59f043402c807695ef2bdc583841916f12bde20f841b15ed4b3686292c09723105c5c852cb88022c1a964c1b901b14b1e02d92bca58b18cc10f421580b60852961c10b01814b0602e82c925792d5e5ab8b65082e2bca95fc40b17094af631382128cfb19f42fa52bb934207244dd456b8392298a1c5c63320d50e261c5856b07114ae632e828d20194ade01c900890af0bac12b47d190ae1f4281ac43320694ad634d877ea5671c543d0877aa4c3010c0999260a563195c34352af80c2372a890c79b224144fe39d913ea55b377c76082831f054aae024860f095e1222954c65d0c2e0a4434552a7851e0134063472d8e2a1cb2952c32708cd4a8e320830d041a3c3a751c355070534ee30a86190ee934a669d8233045a08dc6944d3b9d4608d41148d3a9d473a8c69652a19da209fc6f7529f9d9e09fc6f6529d8c360df4386529ba5363d4c76f825f1f014a6e94d826104e63ae294dcec904ce3cfa94cc663231d4a5e94b8edf1bf209d47c05297a52e379c1398db8a52f09fc13c8ec89d6319fc3b84df18c82271a6e5c045011136c66d88df11e8e09fc6e54df184ce09a46f84db19d623b4c1368db0a52b4a5476e82691bed4a5613682671b6d374e7a88dd304fe3ada949c1b9209149fe949927f1b9a09ac6d9527f84e249fa949cdfb1dc209a47aa5291a52209b413f8ebaa523375c1338dba83e708a40f9528f8c2e1dd2946c013004605da945c011003a05da944c0270032031a702d28925163d7c1368e04a51709bc1428dcea5133ebc7a682711be54a1e00f80211ff93b0e79c8ec304ce3dea942c61704094a0e30d8202a4ef1bd493b52819dba37dc13a8f7ea4ff0a0c759527d809a080293dc3bb1be549e600b80bea11342242b98b50a4ef43340b78871104e0dba93ac2d30cc60952751c22f1d4549ce04d9237017d49c63208a60a4df1bd4530526d8c2e080a935c5b3015a06da934c58b0b85499e3bb91b2a4cb1bcc563512b83420f441e6912b0385419e38a9066a4c7013c930c0950181497e04c80c0a4bb01442ad525b80a201542aa52598bca17ac35652578bbe005c2f881750e12208a92ac6290c862ec62ec86ac975f2ec4338866f175d2ec661586731761494e0f381e5079a252a8adc5b122b549460e285a70afa146a927c64d184d456e39b866f0b16170c3cc86910a3a131c8a388c510ba) (ReplayFast.packedGroup 6 0x5f2a43c0b902a14ec61c093b0a90b0164018810d00f536ee2fd887908ea21443ff408580be021400981029b5f36ec6d75187813e461aa41c6f10e5d50162c69404a9031044460547f8cca0962282c8610fc21412a3ec7b324d151861be936ea55b017415982129b7736ec956827304ea37ea956cdbb1bd209fc9564dbb85020a0c13b8dde9b5f36eca308daf050a4ab2a30c27b28c136ee7658dbb04f23b820efc1df22f551ee39e87af0edd51e638c8390a8ef199412a547582b205d2899c7172151141e39087968a0b141c282856722654cbe077932e9e43106c1068f20a8e71d243c7423f8caa0b0c11f42ed87360bb410d49dd83a627725d6c64d1759199e333825698af1a5462b5471803e009407f53398f5e4ce29a4c51f26910f6e3d583daa2c31c748b052a7833a4a9a287c6670a1d49ce29e9272a4af00a492b51d5a3aa40721edc5b107b5507ea0f84f4a8df01d45be516f888245baa36c2a3271e0a7207bc49901ed518613e8db28aa31544a30546b848e0ca4151546988e211b427c54678e6e1d82a32c5430a820d42a31c6710ec1518645384f8a8bf15d41d1518b8a7e462aa2ec26d1e89516e31886aca8b33f3c7ac82651f0d515e2ee85ef0e19145e2648516a8371ce4338941a8907120c2aa54558116192c43d50398882403a68ac5f520723452a29c72108621e52a20d441118949061949240a8a30fbc935544f8c9a305a8abc69522ae29eaa26c3850751512e39d88c0a1ab190486a544982d2153aa23c017005205d2a22c1c91595510e411855b0b1a4152a20d015077d4afe2b8851487ff0ffc95f48c18e2a2302a1fc051040150f6194824705e9505e1949416a877079c0f183a2a81b0d0ca0654399a3e15cc6ba543783f60a72a1ac22b258d50ce0f381e5079950c63818772a85f43e45654d5d918a40cc3e28d5ca85b1934637542b8c1e19129a3d3f311461f149a3542983920734a13c64d1595509617d8069044142a60c284192151508e30a8613011950860258176a83f185434447298e6e1c54394541d883e2fa2a05c5e10d114cce335847326651fbe89087ef21054146338905087e30fc4a05541b87ca1d82a0cc05f005906060c081851575505e123829ca82b00d40fb54138a661a42404c6f1101150462ee802ca81f1104907519b8b0a466aa06c439241d502e338875ca81348dc060540789ba4f743ad540588fe22bc91b925b00ad500e19183111331420e2d69082a80302ec27d5051a0a21d729ffc5ad10114ff63208b92a7f70c4422e53318a4e4cc438853f98a4e17029fbc5350d2112062409320a1bf155486f88228b2f16c43b0859709b94fd63208b86a23319045be47238e4644629f1c721087a45ba90bc717242d1866249852b0b1e05fc25c861927c61dca2dfc58f0a5616fa9f9c6410abd4fc61e984d18cce1342999d3330eb94fbe2eb86aca7db162c41153eb8b1e124c29584baa7d307f414f53e782020bd2855c46f21554f9629283130f8d4f362c592372239130687493cc82ff14ac249858f02fe13029f1c6150c1612e2223c721088e1e5a9f0c67309c14f7e2b1885881d714bc07553dd88e61bb499053db84be3b9a9ecc7b724d108f602d823ca7af1bc43af53d58e021bf440753d38dfe208a9e8c52d20514f3e28f80d726911fb628f80d703761fb49a453cd8ee21dbc37d9018a797131c43088432793158c53d53c78bbe17c438453c582a214340a353c3809a4dba45fc5d7117d4f062ee85ef0e114efe0ef8220a717175c9c54f6b8bca17bc3928f6a8c8717742f28642a62b179423785eb08e24c529dec5df0bce19128aac58522a94eee04a93b980be03fa9dbc1cf2699457e02a915ea76b1c5439d8417118143062ec90c0a7670dec9d8c051040d4ebe3099304a75b12d432553ab8e2a465a9d4c09501fd4e9e2ec85db0e9d4e960ad835283db1c540f690eaa38b177c2f6868a83db19048e241938b1207b40c953a3a0aa4c829d0c21b043a01b40ef539f9f9e3e641398efaa23b162c411911d214502ae339831d015637a20c9c5890302064a287c0a304b5125e24b850ea73b197412c459183c2079414e44e38f621dc226fc4df0b22138a9cdc7b126d147c63d991f0a73319045cb4b6b8c822daa82cc4a920b14e5e3208a70a72b056c1e850838b0a420a9c9c60b271642629c8c9db039e29d29c7c617040d4e3632e8686a717178434353898bb217a43845375a6ea492a9c3c6e50e9e17648b952ffa5fe105c20e8a0ea70b017c04153838f66002e218800a96f31c5c38a8b78a70317642f48706a6db4dd49b6537f8c963fe29bec7210f294dee82b80990b561d1c12c53798dce4d6a9bbc6130c2a156a9bac5db0bd21a1a9b9c65d04a94dc612583d2a6df186c1035191a32222e29b6c6130e0d4dae7ad8f4504e63afa9b4c73d0ee14d9e12382f6a6cb10ac8124d79905a35e29b1c41720cd4d862159140a0f7185483d535f80c6021a9aed0c710f54d6e30d8708a6b30f341ca82f6a3c34ac48f08686a6af45cc384834b07a1488e2ec9222a6ab10d4844535384760efa2a9c58d0aa54d4618f832313b14d3e828855ea69b19044e943eb87d61bcc3af47c78d324d243e386daa697149434c93490f8e0d129a4c699242513062c7852b09810c6618f8319138d45ae18f831b138d1df644988950fc2)) (q (ReplayFast.packedGroup 6 0x1e642e185c50962446c4e38a7f0f4247b4543808b132e50e49cd832108be13bc6ab49e583a62792a71c1cb020d49be0b7926e97971e845e554e1a4da4a0c3ba54df8f32446ca6c8bcd211a53763d08bc0a4df16bc93754db8396265a5e6c7a729b61e845e654db8f5a2784a6f87a724025374a6d54df8f4e2a12a6ec79923ea1e9c5df54db93d2073c58654d98f5a27823f5c2bd00ba1fac06c87df100941662769058a95f024c16284ff295e0912962c2d925894efe2c083a1277d535e0a1833688ef00fc23b406180c2020a23ac03109ae11d2518c4d7024a28c2a6ac0a7015a2692a69c6bf08b94feea69864d190922b687b88ad10964feaa69c1d71475497602a925ca297201c2d4914a8f8703b4877448f8e3220b43e19479091e082c31c51118de21c5488854d199ce1d6467654cf8d0a4c2aa66c1690a99532e07690fb246e22bc0a354b99a4a110c3a4857f2972070a880d1010ec1532606581c2a98f06842d554498b5e5122a02c1732809531600d80c0a987149c27a53ff8f6a17123f3c7e7036d4d4e20a88c5202a4d4a2cec7390a721bc42ce88bd27fd53063538792a4c713b493154bf8a1a1abaa5bd4b70826105458354b795f2107c5c253b18c364ec22fdc7a113b511d62fd8474a95b06843a4844307a521f63138655057e52b22e8c5ff11161fac2e8887ca38f102434d87a30e2a471a3cbc44b01fa1e5c2d285a90a3615f40e354b58dea4552a31d0570cba438c12c545b8a4601f26f5d40b1bd550560f381e507ad4eae2a08352a2d745ac4f08317063a27426f5d3ab1645356e6f581211ab5502e37986f51695379e08a810f1a21355e6f381211aad4eae3788b20a6e31c842c051df8bae502a8ecd381114d29de53b8106a36b181ca0a4d1b9a3604846c64bad87760aec1c38bd68cc31604330945a94ef1bc48da49dd94ee2eb44ee50ff8c2a13ac346917f090e014c934876d27d9290e5219011a0223ef43598fbe94873f047e386c91f99290652091db23b23cda520cec11dc209947594a2b8de2414c87f9082943f4ae42328774942710ac8444a09805a068c9b849f98e2e47da4ebc04502724e121a2c6950a461cdc1a28893138321843f089a994f6159c3bd4107941252d451591df0856290c3d089c1148226a4a5a8a2b1412477c2128a130856290c21389f907f2287c08388a120261bb443649c1941252d451591df0856290c4d484251426060c21489c1084e27e440188c7105a22644eb51df943e2824a5b89c10342477c0e04a3d8b6a0fd4a314a1f93524eac5208a1f14794eaea5a87b5145528f6a5a8a2b0f66290c39b93ab1426162438b879914121cc446088a1083a106c3f089c113f2451c0d091e714794eae4d48a0903921b7c4e04a09941252fc9d54a09943e28244638875297e290c38a87310b1226a250fc64113ad2826a5f8a43143e52d451594c1141152fea5a8a2b240252fa271c73d28f62c64271870122b9530641a83a51425282650494bf938252de0e489a8941352d451594b72402290c50494b5145626a40bc912d02ce29043da911b1466022c69354b7a96a28ac90093ab8f42290a9a9c19907c64d4a6b8c73907ca4d4a083c7e1275620a4a5a8a2b0e2a43ac8c987810b361cd450f94b71426041c4e08429034226a46b883d0a96f52d45158425074a52da083c829020e0614a3c82c903754eaea5a8a2b0f624eac521502f834240baa5ed0d30b52201aa5dc58f1a3d40be21f902ea973027c3cb54b7935228240bc81671d1d52d60ea89a8a89708e415043bd8e720ef43af53778b9a20d2966cfd11dce09ac7ad52919ffa2c623e0c7c1102149fe457911ca3331cdc3ce877aa1771054a2545078a0e1c841c583a28bab11a42ea508b84ae109c12c4ed5a11621f273ed3770ab6208c278858d22a52e5e171862f20d519a629f85410b3e16843344a3395b62e5c03a8a329cf7183c2454e5f879242ea72dc25d0d153716251864a9b5b15d41cf8d9890ef0a0443b4d998012088403685809b2f109c90749f7a59a07da08fc11f09fe27da1b3c01b23310d8e1b18e5b035e06c46e282251bbd0d8e1b18d97036639721b1c363036639bc1128e6486c736741128d9886b30d8c6d68e7b06ce0d6473e4e5b835e06c46d943639cb6397c77283631da5397e1ad83691da9396e72d8e5d06ba397a73dcdad1cf60d847444dad86d60d941af8fa28f13006c00980828c5749fc948828504de36b21cec39d0c5615cc32584b5296a176c39287890b8d52d63158644a96712dc04544b18962192aa58c60706d600f40fb54af81ba1f7c40854ad8426001c12052b5a4c6498425d479f8f3e519a8f3c43323cd35de6bb92b4a95710dc84454a9918a1f146b554a78cde0c443e354a580be48c29a0c51f26813b5e13590b09cff529473f8e6106b63b5a73fc36506b239faa52cee71d160d7c7d254a3804e006406154a1803a008c081549f8d7e1b2c800549b8026526a8abc51f22ad4d0e28f9342973f2dbc5b8888716d92e765cf8b9d110e2e82a4ed393054d4d1e3d39346a4231bdc908549b813a51b2a4cc6971e41525e1038611097d4d1e3799346a92b027412d422380c6088a3e8c7d108e9303638a871718193c8e1068f22a927414ca48c8b910ea466aa08c1e12822081aa47c047291b1844103548b813a094aa44c5430a7a) (ReplayFast.packedGroup 6 0x1e843d3891513224804973493b840e261c5eb80190bd600ac2f2893b20ce1aa4603898d02ee263c3da86951d3e06c47e94c0788da00640158c06a0cf24ec103898717ae419c1d9920113164b9a49dc207130e2f5c833893b240251f40e4892c92770f9c39c819920ce11b487093210dda414c45988b90fc221d489e916d127543862da85b7131e451c28088c513061f143b0866b03a64c74083506788da244c9908c050dda2454829873911661f8489e947d12392f5e4c382070a7216bc5eb87390de2419c0cc83e720a6279c459890f0fc244f448e87b320462432833cbb317af2f5c48a931f11f3074c47c4bd7803215140158177130e0ecc10385eb0bca1ed44c586a917ae413e82781691219413e74f869513013cf605d8688931752ac4c54f01847608341818f009c0f3d4479e82731d6d3506a48880898f31bc445a498797f635f44a7c94f130d2fee5fd8986980f428c990837f02e9301623680190056428c990870302e9279e39c85b7098e279a5ffc1d51239253e0ea894e97f707544864bf39eb63e241328fd097df1bc4a494987930e25ee4bd88ea97cb1bc44b84bb382d228aa4c5c73d17652626851909b2641261e6be896892f7074c48548b58ebe1f1445a462ba62618aa4b7cf331e4e13fc718494f83ae234a495c7a50f5626423bfc73b0d2a1dfa47ac7431221081e103896f03ae25ec6be88f4922306848c54207840e24ac4c487431222462c0d089869257081c488894f039224ac4aac6df0759253e4888207129e255436f8987839224aa4a7c46d17e2244438b91f7130d081e1038d411255081e5f78989040e1e6c4c5420792222fbc4c48be512aa1c5c103894f08da42944c38bf1a1460dfc9904bef8f6a446c4bd498ba402262a5f2c207074a253a103c5ef0bba0d5c103898717ca4c9c3844be588da4c82103c02b0bde0d5c1a983570a8a515c00c802b0bba081c0bd835897c310cc0814bdf98f21a645f74bdba46e45c25e4c0ad014e28ea5e1c2d720d52ef627680c0961b01441024437885e10cc21b83f917922ef42c78b51161a30245ef87a120ce231c43a8bc3180a161486a8b62961b2f0c5e48739161a10bc21984370f4e2f6c5f08c0717fe1c5c2d686f10cde2f8ea48875a97b72f24586843307f2448446287c517761e9c5ec8bfa977b2c345e48433086e0fe45fb8bf10f42419c46287c5177a2fd45ecc3e71ad52ef61fc8bc9086e10cc5fb87a120ce231c43a842f17b22d442c18bbc961b10cc87c8b0d13ea074c5484bd78b1e2d425e0cbc113f52f262148433161a27c40e98a8c978b2f144e44bc7812a48ec9184bc583a6298a5dfcbbf16b52f060e98a98977f01d45484bbb8f364484378912e961b4cbc5e08bbb085210bc219843707f22c345eb8be117b61cec3ce8695177e1dfa586cbc1177610cc5864bc388c249a2586c7170f4e42945864bc1886610dc5e08c0916a2163c5fb4bc18f4210a42198bc117ca2d442c78be297831cec5dd842f08660fe48758bbf918e21d423091f50b122f645ded0d516b52eee2198bbb15322d442c78a90977710dc2198a9b08522a342178a8b0f3620d446287c50f360f9c8298d6b0de22a4ca098a9697730df49478204976b1e6c8884b0d88c249a48fa8bf2961720b4a3c42fd81da445481a920506560bf42d1819f0aea15fc6cc85e10c66096417d42fd81da445481a832b05ea0bf40cf904e950b06cc0d88da295073ed40d98e0695032d442ba889094ff110ca1c4a7d82ce16bca5a49eb82de16bc38a94b493d3169c27945018e6e1c5428f84c7228e1a544ee8500868b1cdc2d8866f0a4a131c34a83451382049c42d84e093cf478c6b549dda7be2312454c8a913ba29f24f2c0fd222522a645489e10c9a43824f1c5850de2485a4eec8a903aa2782420c04b108205da454c8a913c526c626387150e6e16e48948501118a23242b189b09153163c5a888a9150a19342c78b5113d126c642c8865032a532490948a9915216cc2c78b5121f21a344d8920109c619bc4ee8a870e6e1c544f280c5132e02a429292471c1e14ac54049e58e2a1cdc33785b309c64fdc9978a831502221c0d7924693bb480432681d313d62c24083915b2206279a454c9b121f229fc90090f91792163c5a88bc709c627948a3912917861a4c34b852b115227724f2c58f16a243e45e388c5206641cc5e293f713c926c64d88a490c9a536a4d8c1d3039226c458591f50f662c3a585c58f16a226c458693f716162c260b4888693c729f44f181c9161248049978bc117762ed45df9147118a40cc8398bbd22b6504c5dc4bb5a4022f042dc932f1776138c5a887b50aea162c8f68715112248145de8bb9176a277429c85af098e066439d91252325278e0e989e2a6fb11249be53ef8cae4fbc8ae4209a4b6082283cc7990b89077e83c81dea9bf0b44a4554d9830622626f8cf0b1c720af479b4a1f87364b624f4c1d313d105763a1842903420f4c1e888912456119c0ae8a1e979b087496c871f16312f2e10e92d70436179400890369767009c01581a72315138e6f894df29b22f341d687990b8615cc9348bb329ce138c5e554e78f3249a454194dda3da355e0e9810697671e645e694df29b20eb488d8bb30f32170c2b9911b1aae134c27194dc9aaf1c5c2d787992236355c0b48a6129ba5396376947a9aaf)))) (q (q (q (ReplayFast.packedGroup 6 0x32e2243ccd3025e43c40f4854719c6121c2958535053a00d411889470fe217fc2a38ce305aa333c31787f90f9e4384659806904420e6c2d1857b012a07040804487890e334a2a3c231006a251c3fc87cf21c232cc1c58ccf00b604ac03d4487806a08c44a387f10bfe0b54667862f0c8e1ae467042d5856a50d2097ccdd0daa337c09780350462251c3fc87cf21c201ec659805b199e18bc1c5909919c61adc670407da27a0c0464e85a30b42167c29e85770af215ec243833522c214748238235044e337c66781e30c5e436476282d905aa192c8538669196606fc28d8cd90952183408a81b919b6339408389c5137e151c03e5047806a168c2bd89470fe21fe42ff87cf231632cc0df8059022a26bc82389d0928f43c412e8946a2c3327401a90f104ba45848f18947a01207c430385fd06ae33944a38cdea3c733743f887f90bfe1f3c8c58cb300b2046403d518b85520b7c16b8ce3258e333a243c10b193a168c2bd918b027a14d429981bf1966016424382350c96337a243c03521e2097429e91e30ff240240fa85f7090e336a8f1c7cf00ee07240ea8afaa31715bc2e05161993a15dc2b78235044e337c667864b0c5e50ac25d50f1a2c243c4454918b194e0cdc2b781430b81462e13f8cd6a2db089c4fb5161a1e244f62b7912f88ca170a894c76d23b144462a0853d0e19251e2a0853d128d43c66698cd704e622a2870c059022e01ea833c04b291123d615988f48a7f010c29f8543012a5062827c56f0b55411e0e88076a07313fc9609005900a1f7c06e4fe784c237ea7a0cf411fce37241378dde9fcf0a141388f369e8337a47a0826d1f053f9682a93b101193dae2eb85d90d553cf6010802701fd378e30982a4928f183438646778df219da1e3c3c72621225e44b8de2928b081c881894691bb23744a2831311d52376188832311b936b62bf8dac9daf1d2481c411f8572047a6ddc0371b753a7604a949a9d271614a41495986262562250c5ad09411a8602086a0922700c496742f385e6244a47cc12d11f11e7e2da879e93031e844c04da78f4244f24c5ca13131535be2c394cc9abb162c93f4c078c063b5a5ffc6d3293d11e630484788ca709943294a7b8522411a50fc2ef143d26c609b9262932304cc9dd48778b0e5122302c36510ed11de3028476931f1e6c8944983a62a081a4bfd317040d25f6023946092f70a5497b497985364a12268c0a309a1199e051866692e343c4103430f861e0c144f0407d8f4201f24b2c5b72795258621c93588f8f147c3e3495f8f424cda4acc0d1269501fe28f807e8943161425049578b1235ba4a4c0d127c924ee3d0934287d71ea41f549398f5a4fca23cc04108f124ce0219170926305a4556492b8e964582350c6090d4207d2494c06325892456028837b040111362268437089d0e2e178838a8ca70ab4049865289b300e426c8113015d244e3c594be921f106c9a0490d83a629ca47cc12b0242379247ac22502360c9440d905b0f7e40242e492ac91a7014491081748f2f1a9c3cb48738a664cd2418c4270656119a321c5eb0bba29ea2f2c57316310cfe8018fe50a923a72103d2951276081c00c85eb0056179419f864310e625944698c0512be05dc418911b180d20c649d8643120e234c3da883091a7190c49d833f10e62594483896111a62c244af48d39276190c103833f10e62594483858908da4c84376869523d121ce4839201106307544ae4643867e1b7c103833f122615d40d0912f0c8620c4900842910e623d446990f9121a2644584897c91eb23e448a48d38f4e23d448e88d3121e1a5429185b5136123d647a89591612255a492c6f123d123d638b87a70b6a47dc4c78983020e1a5429089b090e711b449848318c8621cc4bd464390e6081c19f89130afe35f488a9259106225244b48019005623d40bb864312723a4c0d88fc690e70cfc0d0912f126624ac228820708da00642f585ef005617942ee83ab17e21c1c35487b702ee24a44398695200a24947f34933867e06848334913867e349419f81a1225e3dac2c1858b1226224480b897512e225e41fc8bb492270cfc7b5858b0b1e160c0d0912f202e25fc1fc845112521ea4888887383aa244a2aac717030621ca1c0c08d0702155247ac8910aea11b447a8931925a24c4236808c92630dfc2aa492d88da0064015817527821562494cbff12f124962a48e9e920324044184921a28a24062bf8d24867f0cfc46bc92503ae235c32689268b971bc43d487152922172a19fc901125a0cfc6028930867f2404496846d2642428c2f785dd0ea20cfa480c901125224c2480c9010a8a24ec4908207003217ac01585e50f6a284c0bb90231266301e35487a1209d24a649d8921040e1e9c8f889330e6e35748a349018a8a00642f585ef004e177449489271afa235c06080a9120224c434390e10e0e1bc470e49019252081c49d8921180e249c6be88d70152006401380c10a8a17ac01585e5142624040bb86a91b4d301e3498c070d2a24ca603c7b326c929ee98e8f3d180d159e34a8a7b0ace4662897c4710a7e4c22892c6950f4a1e021a2c79d0689369e0b48da6a1c324a43378930a0cf1d248c5479f87da1e7a603c46d08e24c625ebc5491d0926360d0921a93031cec89e493b930e24ec3d08799076626344c5911b130126460e988fe931b) (ReplayFast.packedGroup 6 0x69612b866704aa06942d54bf7a6aa284c12a4b1b8af2461a184c30908b9230e99088c327d91d7633787ab0eb92c56175805f0a1a04ec205c09d0205101e203840908162c52203cbf7080e2d120f7c07703de4b1a412c5fd046a40223f3c26904da332a3a2c5d725d1191609a92308b33184432244318b32166c88084e0869f0cac0a842f185c6051a0cdc34f19be0bc41a787b30fce066c58d87450e7a1bcc3c6870b0862059c75044318b6a1e9c61a88b910ea4fcc53842f1869e1f9c218819b16360f9c2a2817905e21c841d642f18e7a1514385816f0dee48043d984350b6a1e542e1911b0aea160c1d68825199e0ce466c82f107451c263a28747101e48ca218cce302f21f9c1a78b1b0336359c21881c90e12487455c4431839210c439e87b30e1638940b78a9708261bcc7f04e259c4a2a5c20986f31d19389637b8ea09acf338c3f3834f1636066c6b3920114b61c260b787089acf0d3c67181790fce066c39e81670f664804a05870b1d411f9e3f3819b0f4e2bcc1a78b1b03361ecc6b3864d1545359e0e4926917662c82579ccd50f0e29322b5c56b15e51d4e6b38d690ea635926f1c6410f0532767da8c9d1f4933960f181e505ed338ea3e834e99c30294a254cdfa8fa05e266ec0112285336637b8e2499ab07240e5899a993b0eec7ad478783a626d23c1d34f20a51c263d38a2a88fb327469e434f869e16a423e8aa103922c7440383ac88fb1cf40cd8b1b07ce0d3c3a285a90f0e51343848cd90dda3eac3268cd5264249a4348858b2826014c24487830a5e11f23c3c19b16360f9c1a787450e7a1d249d28cd48e131cf40cd8b1b07ce0d3c3a2944d0e1233543c38cdba4d205e2384c19b16360f9c1a787450e7a16a466c8cd502f21c249344cd58f1a32cc0b7816715a11c260c4817902c61cf43a4819b16360f9c1a787450e8e1e641e780a519aa162c444864d19a61c2412d947f06520a9ca1186868313004c0c44cd999ae201c55881d31421335e95d81d30396294a384cf591d661c243098cd699ab08e466a83bb1f661c249ad86131db2335e152931313c133567d1870926b636c46f189e099a74d6c9d14cc783be0e8a61ac7a721212c6e0cd85b5069e1d2439a8b1b181e1bcc3d383f30ebe22e443a8cc7165e1d242d48807186a404c55f4cc783922afa58dccc70e92480458d81c9153d331e0cd83f30b6a1d2439a86f30f4e1d7c45e886f219a331c900947d1665331e3a481c928fa2b12427c1cb14591e16307860d0119066e0cd87850f66514c1d6419b8fce066c1a7873d03922cf23f3d2010b52201c1d5419b8f0a1f9c1a7873d15a6066c9008a5c83371cf43a48ac707be1cd43d9945303362aea3c2c73d0f0a213c88d8adc909f0d3c39e8749109e315490081c91669213e3c29269109d11f62eb85a12486023400e815708fa45ea427c785198e47d40bc87e707be059c1a7873d0b861c2c659884f0392333e325940b20923a52663c1790fce0f7c0b38785069e1cf42e18cb3109e330e0e98cb98392270a659c70b1f563a223f3c34f0e7a307c3f3920116451f9e39e87e6994f005404347e783922aaa1a7c88f0b52201c1a781cd03aa2932271c17906b10fae14e91d709c50d3e1a785a9100e223a1a7c34f0e6a16d40e683eb117a21bc86681d503ae1f9c52d4c9d993a3c5a41bc1d503ae1f9e34889930a6a29523c6c58b21bd0f3e2da81990fce414a1a7c34f039a1cf40ea8a5c8713507c346434f8e921cf41a781d5158d0d3e3a487450b52201c1a7873d07d20e2419d81d515750e262d488070e7a075455d87470e7a1d2439a83fb079e3e7441b878d089620b47d0838915320b2415f8e3f292a3d1a64ec2351d4930462a193aa937f149c2649139222d251e29791c890ab05e48bb47f996ca107457946698d0222a22a3d0f90c95084615a82108a830e141d744db9986341c2a48cfe847b08f416a44878eb234121aec22d0cd10d6e15388a8852f0a8c45441238366048a108c6270421048e0d78cbc80fb01f4663812306f6121a097c2d5056a08ac8364123825e329c03e8cc7009a52340918cd300fa331c8df8ce10d96337a0bdc549186104be052812300fa331c097805128da2452097c17b19ad048e03e8cc70b4616842a0854302460dc41a9835107260f4a091c07d198e048c66b8295194e04bc1bd817b836a32e2097c07d198e048c66b8cd5025e16842d183d5052e338414a8ca70b3e41f466d84f909b630441ec83b51832117c66c412f80fa331c1ad835d19724ec4672412380fa331c5ae8ce5024601f448a8cc6824701f46638cb90246337c97b8546824732e403e8cc720c2336c2a485770ade048c31d84bf193a14f40c88ada824701f466380470b46168429e946119ca048c65c812f25da4564830861706e2336c670877319ae0f542a4875918ca0f8c454412f80fa331c0918cb9052a151a091c0470a7a150c1bd817a80fb04bc65c812300f919a631292ac8a8f06bc6534487825e32e223bc1f90ff2215423b412f8362335a091c53d0a8601140bb407d993a01f4669812f006a08c44a387f90f9e43c40f490e11966048c14e81370256274a091c07d19a632741188035128e1fe43e790e11966121c09785770ade14d429884bf136200d46698231128e1fe43e790f103d214f465382a1024641ec000810702d2)) (q (ReplayFast.packedGroup 6 0x2220c9c6910a5e51f42eb80650e0a4fdc32581930b1614f40ef83e080cb1c4c1d28064814b10bc87d4065a7da162c032947d28264fdc46185d70bbe176c04680530c9614f43928d9910f64fdca3e8b9b28fa4fdc4bf86910a5e1474934879928264c9c5cc846121f61cd44e080a48e6b29bc0e48afe814b02945ba4713875a01942c5941327ee230ca1185db0bb2175c04693ed00a6192c0c986910a5e51f4993853d02ea51d45b0801d10021d3c3899241043e21ec1f04713908a22a2032c6910a5e51f4a0993f71186175c2c585db011a4fb402992af01120194822801d0e4a0e9492146e3a0aa0e022afd17316c1077e43d8dad03be0e843714193a7ee504c1ab855f0e6a064c9938785214e1a44297851d24d21e6438993fd07e63f12389c6f30e6e16c44e0875b117221d49f98b948abf4fdca0992690f321a4429781930e6a19bc9fe866f0de61cdc2af88a10fc2369c63f41938e6a504c9fb947d13ba4fdc2c592690d22504ca3e932706ae429c84284650e6a1bcc85e897f0a7a3f945fa8d5d028222bc44f816300e21e646e582a71b5e22ac5438b0f0e26064a5fad3f70b16504c1ab8fe524d251f499390a70f0a11945cd86411f2635ec1188ef293bb19bc64247858b1640743c288c293831a5439b85b10cde131c4e0885b1166501a3bfc4170efd1cd6a09932727ee320c9fb9327282651f4348852f13ba316c1ab90a70a7a334c873832d2482255414f82a7049a02dc9e68b610e6a325c87892b3119221946448b43279e2fd2878cb4f03922bc264bcc03192e1a646044c038d2e300a873c8a9264e504c1ab8cd327ee429c934846521ce21164228daea1cf4f346d74cd38d2214bc2c593f70a7a415492d8cd321464c842f486e516c13f9692d8fe526de510a4eec3b30c9a4c9ca09947d0d22147429789dd18b542f62ef93c7118527760cc8c91190632242dc873b0b66257e4c084c713ba257a853c58b26ea508c46140499002169c217818d265e081c44491ed0a6615cca1d90fb017213d4024846502a142161ab83aca0f707940f38427079941ae85184ed2261303e7fb8c0e869b0d441a694650dd2531a823c04d29193fde1f683d91825303e60783e7183d3f9e6b48ee7046a3f2a138ce011fa209c47ad4f61809601140a44ed1829e010c0a64dbf9b7e3b4413982751bfd3b4694f8f869b7f3b9476782791b7d381e7038f6104ce3b427b0cf611db91b8e37187249fc34b5c96981469fbf004400d80c69fab354c1338d469f6739bc12f8e689f4b15c42b986389f473d5c15c8e349f431d0c1ea4f9d9f3a3d6c13c8ddc9f3b098c1308e009ec3381c1308ec69da33d4412f8f7e9d774dac75d93db1f113aee8e082611da13abe23784710a26081a520ca411ec23abc130827b1d753abe765826f1d5d3d8652091db05023fda7a0c34721093c1604c82589d8b02648454ea1a6e651dc3b84e958caa52ba747ce8f254209cc13c8dc09d1f380477382751f11376e8e88ddb1bfe098c7ac4ddb84f209846ed4dd79e823a3c6eb82631fcd375e7478f5504f2375a747c27b04fa09946e64e8d85663c1271fc53d0b551f960b790cd0fca5142712c6971ec1359e07c903699c702845e9d04f16a12f160e98a0c97532f4c0b48a889717066439d823b082a51048c94b818f6a47b2104cd33041202320afc01502be42f25bfc023002a02fa5b2c61b23092d860c4947523c92d7e18e8a0a96af1a8c38f916e96ab072458245e58bca170a5a9d14b07160712581c05f0f12040a57bc79d19bd2bd65838b05110e2c0a3f6c1850fd92a0e934817c93ab16a486e49c78e6e4c8c87549af93aa19bc4ec490d921a27623fccba10cde2eaa1f0caf5039229921dec199077903d623292690ff203d4193832d075a236c4d7870b138e2a0c5b88ba917561bdc3d38fd507c2236436f8b849507105420f8af715062c0c36f8b8095071bc42c28a8295ef2c1436f8b8295071a5c8f449c794c62d4c5b28b6316c205ac44349af935e119422f80f5065a0c9c3fc9269075a236c5a885730aea1dbc3b8828d0d021c342f186e707460f34835933b296e2f124d7c46501ea0c9c3fc9269075a236c2d4911b100226bc3a194b716ad26be4d789c714e22db45d4912d174d271e4e38b07039229d24e3c41f0e2a291c582904921f926be5318b6516c62c245b048db83364e0a3fcc32d064e119422f87f90acd23669c88b068ff3480499d85c5297e2f148e689c681eb0cb407a85678ace26bc5234567839626bc4ca449395ee1fe45aa40f596be0cb4193846508be0e942b380f514c6299c53a869708363f7c3578a6d09264cec87c858f0a564ad454140f5874a2d7c196832708ca117c2b38bc503a6488446c88db13b6273434b841b15063f7c7da86af03624cec07a80fb21ce3a3a5afd201065a2d7c4d7c1c903a626ba5afc9952402072c5234567865a117c3d087a70ace271e53a879f83a6276a2b3d08914e627640e792011609137e3db85c4814b1cdc38c92690f321a44297851d19be029443188c50ace1f5c3bd8b7f160244545af40a58cde1cdc2d992690f321a44297851d27ee162c444885d0f8a1e7c51e875b138e1bb499093ed08e6014c82a917f09be137405284c7054e0cb45c54cdf906a0f9ca5444318a4a19bc21845938b261cb266cc5270b89333e37890f52335) (ReplayFast.packedGroup 6 0x8e611c82f693531a74082495fa0ba301a46dc14509f5232652e81cb1355218e0eb8862913f07540eb89aa90cb0f641f68a2090c707344c945978f8a2174337875d0a92165a07dd17d01f600b242cc56f21391c4e263851f0b661a5c2dc8199227e1cec38948318a3a1dfa401c6e30b811c9628f8bd90d321c923c2c7851006075c56d864d020d200e0ea87848fdb17fc43c478580922b440e9942d020d1dfe39d85b912bd1df669285751111027e22181a10e9248ac69289010aea15ec444809e8e4b259445946e3889206343908531100e452c0e285a30b52144486985bd0b01169692f829e8ac710d4a6045038b4a169c8d5414d80225312024c0490e6a158c08380a9029a140c36f8a81034248042d985250dc62bb444f8aef157219bc39b8719248e2b9c8f38a9706261a5c20d877d0db51b8e6ab85638092053428181a1206a480499786af0dc610a480b8575131a032c36f8a810e6a19342e08c8f0a3a4b5c2b18c0117463c846254563a4262194464898f1919140e28185630f6a012439a814d14b60ecc3c294e3241a20c45738a9701ae107c49d45038a06158a371d203240d158e0a680490ac6296ca71889f14b61b8c54b873515da19bc2d9872515de1cdc40188c5118e1f14416876107e62aa41d28ab9226629c2392c73515da19bc3d981ab23ea0cb491f868d26fd1b8e576832b03564674576832b03562bbc39b8a5b0c9a29c432090b51a962304554841d074a2ae20d5c7b30355158e6ab81c90c9a2d020d5c42b08cd053639281ab240205343da911b0dc506ae2b1814d0f6a06ac3bf8a5a8dc71e84647456399121c940a680490e6a06ac52d85630dc506ae6ab81ab02991c960a687b50e4a446c62c87b522361fb456d4845886603f499d47ed8332012439a85b31aae2d442ba87b52236480499792050d5e321c9ff851d0f6a16dc26387ed0e761a54684885910c623144d447ed8f6a47fa392c14d191221143da80490e6a16cc2818a5b0e4a1dfe573920d29c51c962dd84c70a3e158c577873b0d2a1dfc389c8c51192216443293c88ac74234844935515720fe43f68a968a07355c0d5c7b523ea32020a6c14d11b606aa0a6c14d0f4e06ae590920100921cd42d981ab158a2bb4577819907ce337c2dc8d6b157222cc0c6842f0fc2071489f8a9701fa140457341ab9642480459481ab18ca313464c91a30c822e9a0d5c0490e6a140c6ab87370b72012439a85b3265e158c63187150cde14040d592468ac7012439a81990b7216cc66f85011895140e90085b318ce1c94337819907ce1ce43898761192a323c459851f13ce21844b281d30ac61a640838503086e14d4065933496532c8490080490e6a20040ca81d3020e4cbc3e1864d165216cc64785b9166614046314b338b660f9c2dc8d6b11661f8489f850118012ca63268c8c96432c845768ac507ce296c02487351ad622cc3f0936315de1ecc0e5810723ea2b6a590c0490e6a07245998b4b19a62d345908cdf1651334e0e481d3020e1ecc8fa8b409913065c0cc8b32964307241b28b2098ff0fd46fd4bf58b4a169c1e8400b8336002a5b0c0ad27c10126024879923da041c5b086e3113e52ac63f4b6180921e64a6e48dba4021e9c3d08c988dc71e84577404991b643e40248b61112215d444486e296c343e45a048dba1f2072456d4049809243e462c46e391b6041a0a6cb4b03922bb2024d0f90092053408391ed0f66323a0a6cc8903a6480457740498092053445490f90e76236c0838889170215d43718b61106a48146408ab88dc723143e28a3d191901265fa80491912041c8f687b30dc62bba63fc1cb14b5012690080491aae2bba5fad0f90eee236c08388891702160c0248b2103922fd2590cc7f074a2c82644c1cb03a6296a46dc1d315b5157e9a9913e829b053490087b32046192c8f68107011628cc6bf81cb20910d961d288da829b053487c8c8e829b157c1b283b321f232240e98107065a14cc4bf91ed08c2320405d814d02a2164407690fb15fe413489d4c898e762ae491f90b5290132060e48b408abf0e941b2c3ad06ca47b43da83650abe0124444858318fe07245fa8aee98ff47f452d455f955201248f5436582f2041c63f90f90abe1a143da87750ee21cfc0458a330e1a349c6b4861b06ca34e22afc3df21f2192c0458a330abe358a63fc1d315512fd69cb93b497bb19ac6704b75a44203e40e24b61906a44fc5ee4b1b8866119a41cd41b107235c22e6c5cd2655146e28d8206961f17d434193e895ff02f4a1b450786861d242834ae18d36263a4eec0b321a1230e27682a69157091ca56489f8f4e2bb2422cb3303922b123c2caef14262b123adc7490eb51cd639a81d315c11d6e0d08443228a2c6c8124735820e19346404725898e3254389c1d30392041c9978b4c8dc707245a6455f8c8248fc9cc8b9916122e6a032d3f70b16504c03286e31fc90196934846500c9077e0ef855f1dbe0a146dc455f85020a0c6fc41df9c2a3bcc13f8fc480cb504c993858b00ca48dc052868d1b5e22a2052c2a7053a508c9c6406580ca4fdca099327223a02941bf93c6814b02949fb9413223a01941bf83ac832713441e340a5a7ee504c88e806528fa25fc348852f264e14f4052819303be4e242af41dfa7ee504c88e837f00c9064e9fb9413223a019438281932286))) (q (q (ReplayFast.packedGroup 6 0x264a04fc3ed03aa1ea437885850b2e027c5258a4f080622b22cbc99d1332100ca018556830f061c0ab81d50de2075c2d785850a7226b41f48a9b15924cbc0cc87390fd60ff457588b3117a16dc4198b4b108621bc6b893fb098a152c54384518a6602ec8c4418788a21edc1f6815703aa075c4d691ed030d155e82590f68aa72a34285c717101110260ea91b310122b221f4c1d514bd05c60e6808d03ae05c43d6878502961c5c1f481d50812297ca5d8a54881310243268ab322122b7a204d085221226b21f4c357011a1c2c3c286f502de0fa40bc8e8882e302343d1871502961e120abc08d0f09052e2d7816f296902360ea817102ae1c0c204808d039a075c348851d0296142c4318a5114ae14bc0cc85b30efe2962285c17102ae1c0c20481d702961a4428e808d0a16193488189a5133e2ef44d3450b82e2055c38186910812075c0a5851d011a268c9978ad715822ef456c414b8b16208444489a2811b055c0b8855702e6162c381808d2042052c43188890c9a45fa0a5c17102ae1c0c810866b0e86102438a858b011a11cc2ab81730a7a068421d814b0cb645fc2a9864d1262165c0eb9103134a269c2d988ca881305c444d81d7135a193456f414b8342052a0abc1d50a161934599850b02ae1934431415783aa142c326815708122ee459481d70d22440c4d2899f134e14745dec5b317952ee644d817088131eb4285864d07d2055c0b88bb916521c540eb91030dbe26944d3899d080a10249a089990196444a285c1d50a152ee63d7875a8a17142c0e68a548a172a8c0ab83e90a164cbc348851d17722b5c56c85b3177a2b045e5c1990efd2ef688a86df152210245594bb982e2162c68f8ade8a17075c4d1415782e230142c5853d1772408c298909307ee208423d910d03123374a2386fb0eda13cc91b802d0996055c2854bb983ae504c0ea89a28a1717d424a862d097105c60e681710a161b8e32687048a17218c0b8d26902e2162c29e8451031a142c3db851126e1142e0b8818d24d21a442c5853d08a21edc40384490e42452c371819f033a50ec2c0850b0a6e42aca0283b08f57147c3d54bb597720802590c04f177920262d6880889373abc24d4aed8bae474a537c3e91fed136614184d885fb10cc17e47eb8b5a1faa4f1c585176925962bd8dac8bcb1ebc2f24825806a2092499c1331265234e1bc9378911f16bc6b742ed80d20bb2432c04f20b1212616f813d20d1123e2dc848e908f0dec46945018f36140241bc7a128b51eae3d594a690131ea46a047fd8b5a278a2aac5890aa9136604784d885fb1f0c17e47eb8f5220222aec1e317950fee04987ea82d705aca5a417182e211441fd942927ee1c121fdc17110c50f6e31588a882e307540b8883727ee2b720b8c83727ee05c40ea8ab303aa0fb42da86910a5e4fdca0992690f32147438b8ac103321ce41fd83db10ea2b5c56c84c71ad6279c3fe88b30aba211c4b294d30e610f6e1fd8849117243b41ed8a6e906f075c590888f02e2075c43292690f321a4428e84510b6a1edc0ea899f133a233c1fd89a321f2440ca0289a5134e2ae426394030ffa2bb2382c1d514a90f5e74181af1bf105c60b881cd106d05c6934853d08a205c463187b682e349a4348858b27f214cc3db870502e1070e3208b9882e31d240d086df02e2349422181c32016062c20583d698b3162c153829f013250220b8c53d18c61b7c0b84c07a41e091c1a38b4105f52f760c48c072192040a0c7c58b0a7a4fb43c684830e3a1b9c0c78cc6940f07345284911940e28144e08a0c8ff734cc4c447058a0e110c0d087490a7a1c1484e8171180d1c2622587088cef19dc3fd414b8e8614f4381943102964c82382c53d03421d242d584cb099a110ca0a89110b161d84891802d213e01ac82292870e0a12020b8c43f03421d244889415087e06842c5853d0e922f742d58761099a448c8b1817118b1318e0d094b898b30d1c8434bdda0162f725d1c0ed1746532a465c51f098e449446584dc97bb1d2422083d08ec305cc241451188920634326914b0a220712150d23724b60a821dfc3bf17ba1d8228dc46f08e2146a626c4eb1fa11c26384900e8ffb19bc42e87c509ba4f743ae47a5880a1e943fe4c4b8a4e30ba1dec5b507792b9e1238ae6980f528480f455988fe1562600c53d284641c25d3c515040d2e8e0f181e505e92d3632d868890c7075443147fd87b21ff25a5c5b722cd2d0607480e5016207eca0b4b3383ae266a562c24703f60a7a22ec5451589102620487a5062211722e6c1d5133d11762e6845c8e23149c3884b2983ae26b2590c1d513552c660e98a4495df075c0ea89ac9263068421f902c912b05bc49847fda6ee43b236dc53328011a0e22287fc8b2f10242028a8a830f151452f8ae50f564cbc88a866f15d61abc54d851f0d320c44a5386db0196225456f93290b2e14d40c38e911ec205da2a7d1b90a9d19f6341867c95db211c22e46798e7a3ac43b8876f0cf24f549484ae7a84a4d9a358c70b2421141e2248721031a50ec1a18507281e1ac2283c18d0a0e428256dc25700260812562c16f17512ae622587972442081c6b3479788961e5c07e857f03892aa67ce8f88952f2c6433d8ffc907738e441d8f3694e3388c73382bd1cc50a8e14f90470545203e14f93c305450bde3538207101d) (ReplayFast.packedGroup 6 0xeb436f8801032a19348818a23147628fc2c4919f0aca279a1fec1d3225a0f640328a3487b301240bc86b0869b147c4e042a181f602349ec878502f23eac38581691d1108e60e98a0081f708e407d42498d361484068933e847308e4454423f944a43e45134239847208fc3da832716360924986844884931ed41939302847f08e40468aa115aa294c38a902f07fa08fc0a5c14b15a108fe0468445031a2424485853d0b16170c5ba9221246e496c9218acb0eda1bfc37d87230bea09241524239811a08e452987b514be292c34b8fd30d5e16fc52a423984721ed45a8858b0b1e01240bc8e8b02de2a8a11cc08d151e2a8456a871504722afc39d84152326231481990cd15a22b2c88193f721f22b3c4d08acd01a20f6211cc6df075503ee45480fb047208fc150834d14a2297452681d50de622f445c886f10ea4334024806527e6159a1a6c3270f8643bc34180fd032a0d341d1804902f21c2c20485af155626ac0b791a5219a39dc4388127261d10262da873708122a9c9eb88b30fc2451a204c5850f710e8e87780fd040e10b4910818d064e162c92b924916ea22fc44e923724b60a7405282a705c619f438e83a2869b131455642a1811a2b4c0468abf154207540cec8bd10de43340ce423f84720a8419386df14ba297c52687150e6e10e412383cd06960ecc1c282a9011a10143798421069a20fc45990650fc21dec11f8f592496203a150c08d0dbe2c7459e8b3f0de60d3445c887527e62bea11cc2a108020c9c2248239078216d439b833b009216149eb87b911662a748d08a9e87832b1c55d863715550cee219922124921bb49338737069a22cc3f0877b0d260e3c1e0883506762a7a1e0d147156d0e3e21991e701fa494219dc637228e2b048818ac2847310cc9108af1157a2b2455685b503321ce419d91b3029607548cf804911661584924882910660e3c56f88bf27120f0410591030d5208e2200c08d27b23eac3db9178869b16d426142a1848e0a842818427079a0d345278a5f0e322934805814b00910d3690c834c8543023456a8ab10e322a840a5819da7b22b4207dc3ad0942023407d8aa1149a2a2454f8aad1556200420a819d08020a841f440fb894210242288801031a10bc0cf819d038a131407d8ac715321cec20a90eb118a231c8198875219a01240328691249226ac37694bf27e61a5c18980f51f190a863769249009103ee2da86f3098622cc45e88b90fc221bc43a898f219a01242c5892d0d22492492b938904b61a5c54693f3130203d454a852701f6440c85382a0898b2bc456486f303aa22e443a93f314e910260468abf15a62a3c2048ad48943128436f8a4c89431b7c228ca5d14be292c2da86f3098622cc3f08697131d11265278a5f149a18dc528440388062abc5458a9d1576102620a84058de60fa2201c403153e2aac66f8aa521f22a8a201c63724ca2b1c546841b07d1100654f8bbb15550ff60468abf15422ac431b8ad487db215402443e98b6a271a1eccd7726910ef60548b8886231c548cb8fff21a90c2610380ef1305075e012927883ab16d484841cd8e6e28f2046c1cd0119061e2d785b30e69027e7b589be811b027c0c3808d0dc5027e0c38863011b1e8c04687850b5e075c0ea809f0622193456083d9099e1004466884b077a2acc3e18a91061229b21dec7a514d90c464d1899f0b1e440c87c81990b82269c41889a4813f07540eb808d0f0a161404f83110c9a4cbc88a8ad9152248fc8e343118dbe06843a187150f46268c4ce910321f210144d389a5224a4d048ab88c7019615a4416922b26520e342bd833903260f520c3c187013e0c441f687af23ea1c12188c08d0f0a16140c3809f0c9a0ff41ec83bd0f5e1cf4869943926720fe43d681d515662a4418883e887fb061c04f864d07da29fc0ea8ac087db061c1dec64d03aa2b7a0c3c18715de075c1f683bd03aa027c99c899287db027c8848862877b0ef41ec81d7011a1e1404f81d50b0a2664a01899d07fa1eb41f4d4e50aad0ef60eb85cc830f07540eb809f10c629fc4d641718b0a1bc42a7409f813e061c44f809f813e02342e58784813f05c404f818783aa193456e4171813e227a0abc329180d027e0e68187013e0fb40ab81d50de2075c0b883bd07d21f0c52684c50f5250345238a4920a224e21f4c7a90a0e267c6f18994877b1ea41de83e9149e1c5c3fe84a10cd611cc337867114ae1b6c52443e98896445407693350a6a114455943bd8f52264c4ce859711561ff43388996830f027c0ab81d503ae26b41f491150f86102204fc15703ae061c04f840303aa1bc41de8449098b294444d87ea88931c841f681d50f521bc42d78585031a1124997943b040e201ca5e81c521f6168c2d3864d0a22032c2c085bd098a2a4456b87ab15b1131605c84f5266613da1dec72107da07543d486f1132626644cf818d08920ff41de833916a60e8a201c1d50b2e100c503850b149d100e0ea84c50622100a262c5531515114638b88091581100e99783ed03aa1ea437885af0b0a14e42018aaf15162adc0cc87eb07fa20e42db88bd14f2167443789e7098a152c2288ab488071ea437885850e2e155c40484031519165e4ce850b133d027e0c383ed02ae07540eb809f0de21b7c2cb8a570eba226e45c88751272291a2cbc6df21f22952283c99b0a0e)) (q (ReplayFast.packedGroup 6 0x16bc0b481d306010dbe18287b70782058c0e483a306de0eb21e0c25d0ff6162c9f690df27121b94453927307810c160b3830502f20f3c024870b07b31bd474443cf87e20c1612e87fb0f6e01941e78167075a1edc1b7806504ba1fec87c8691060a062489b83f704ba1fec1ec43f784ba062489b9389203a229c0ef81c920910dbe032825d0ff610bc0c686df244212341b792490d1a03149c482590c550fc60bc8167011a32ca1ecd32109d60f021e7c68d018a0f062328dae86df1a44032825d0ff6162c9fc83050812062489b938904b2229c31543058b16428c2758e5d1d0a120c13b828304d639bc6cf90411cd10c0653b8a0d0a9e282a150c1c91bd5063e89689c2829707ac1b74103820603ec12e814b031e0c043da82a1060a2a940568e01018a47d4551430585422e0466a42a18f6a065c1509327009205e40b7830523ea1f9456b42a18f6a408c5c082a086030c040c7434d8ce20cee0568dfa8603108419d834d009205e43858300869b0cec12e8065018a1a34143819f134626944d59103069a269a19dc41d00ca43e4150c1cb1345063e0c787b50542293438a8a8116a24c9c9ff911b153e15d40bc8b8b1d162a2421b81af240a21140e08e010a6e13bc98342a18542063a182c25d29aa03146d5419f814e37ea0c7c18f009216bc0bc870b033e0c0455587370e2a1bc42c288b50c822992180c25d0d1a05bc8d28e9b050f19c43398ae2833f43e420e8aa2831f019412e818f018a53543468287033e2ebc6fd428784ba03143fd83011b5d067e032818f04ba1a34a6a80c5033e297452b9347148d067e12e87fb050e18ac6ef842f0dbe0634a6f81c4831f01940c790f91345063e12e858b125a495c03280a7063a43e49fc8a5508124e24143842f0dbe20049c385a7033e49cc2a8818e850f402c14383c10676100a143c0650b1610a4895898d17b6377a0eac6710ce631da0a5c103029603ea0cec08d014e02b451341719dc637f41348f56829702345508715029605c40469427011a162c2e1825d04122a844d0819d014e0c746d98ddf285e2b343398dfb0eda508c98292451bfe0d846d8419d8b162dfc9398767249105c60468aa115a616d439b86f3033a1d7a081c0fb02e22ab408182a1155a040c57883f707e105c655680fb060a05c40ea804902de16bc56490cd033228ac43887e515e21fa457281b71702029c4d641d582e201942c5830504ba2b244d68b51014e2bc437981d5079e22ec0b188150ce20c749f690df050e4e24373835f114e3e7a182c17107b22bc418283f180921bdc0b790830dc222e41f8430582e20f64578830500ca162c1ec8af104ba297c48e8919135a263490c80a701f2492491b9389114e19c46fd43d99502297a182c1710ea2019412e8a5f135a2a6c90c830524d249249c488a70ce211947c14171811a2b5207dc0fb039203ec0b888a907b21ed41d684cf09ee4c9c0bc83ed1d162a7c20b8fb5085a2ea40e5899b170248345528713154d13de3da8aad07ee0fb2267c3ad0f6a1094985886d1f6a1a0499383ed0e1a2ab4373841f241e2a22150c7b50541131687c8a2488f7289c2d984c31452440c51243d9811a50a40e589a082e303ec0b883d8880b21ac024417182e21014210caab0b6a1cdc38a8421199e0122210c06519a910160b888a90396101420ec0490e1605e40b791a51d1110162c58065135610141fc8417083e10744cf8999133a0c9c12383cd06964914469924b053d0f6607d83d9249e072c50643d981f605c457881cb135a01941ec43f780ca08e60e589ac82e305c40469429039628020b8c08d02061edc11c85b524d21e140b78170847350a44274103811a50a496e40fb81f6040c11c87b5264e0652150d32707d908e607d808d0542513c04682388543040c07d83f7054202343268b3687ef108404683ab0dbe0fdc997864d282631cc0468c6b0b6631440cc84c318d90fde04689e107561b7c2c5853d031a0234262872307ee074c5138a2f143216cc0cc84c3220628a21fbd093180a1a141fb882108f6511c84b447b88f614c489a44c5811a074c5124449944a01d45c344218f0a11243268421011a31ca224c4210891130e28f877e89431a5c34a8bec892f315c6294449811a074c51742a1811a074c4dd410381f6040c15043fd918e20b444c4195809205e40b48e8a8207040c0ca8b23164a16d424b83a380ca1e1a0cac103032a2d3c210804900ca074c4e1419587b2040c032912d03a62712081c3fd074622a461983ad0dbe20046098195020601242d78c250b1e43e488185c1185620c46174103820630921d1c3fd0b6a0e8c45484a10dbe040c024864d0b0e05a4224854f03a629da250c4a10092303485244a1a1f2019434891030a3a074c488440980ca4fb4924818919ba4a9c5f09220874716d41fe84090dbe074c1d1804902d205c4224ca2b18290e8e21792210dbe019492489df141a27fc37683e9074610544f6440987fa10242da81d30892125e024816902e111260328a0288133034852804900ca2f121fec3fd115210241d6864d16321124081c42f220619340c6848d038a1b7c1d1810317ba125c38e878c88a3091c205440983a60eb4648840908930124210c71514f9102621792210dbe01941d19249144227ec37685890e761a5c39643fd8b6a0ff487c81d3225a) (ReplayFast.packedGroup 6 0x28422d2c5a5054d2ade506886b14152a8e219889a953b28545dd8a16952f011ca084a95a37e4f0c3ba4a918b524a0c9368772951706c40d98daa908729644214a8787be315253eca9f07ce2aaa53bcaf107e62ab2480c41b081a2b2244fc41b1f19211e0468abf07ce2b4a41fc08d18a20f9c63847ab888620fa155c7ab0555210e54c8a73135642cc55d47b991061ee2189c31314ed20fe480889f295913362da8842866f133419b450b8222142a3cec545234914062db85008c8b046441f406b851601aa316c2eb0c590c3e12e830e839b1e740e6440b85c6102a265c2d70c8904ce09984ca89ef13c427b415f8046057a2cac461108d10c62ca84308a0316c428040f981fa081c07c474d8e9a460a53cc99d132a0c4620d831094ef0c845314a59a5ae086c0c5909e9043522c12992f91041295e20d8aae94ab104420a8a8a9493023463e4a3f8c82468a51ece751f2215247cc4a3b860e0c5c5ac472583321ce42da87249473464482947638cea16c43b1455982e616342ac49e78b62279a035c09900d528ae0e98aa0940f446c5124a058f4e2522501c1c92411210e39c8199108527ee46689f583a62b2a4f0c08d19ad277e0e488d2938f1e84517449d8f3612724e0c1d31271265e3d08c729303408c4d149398f4e1e8457843e98f360fa2498c7a7176524b6934804890c716b44314919807227da2c9c5890e2a05ac37a8592913b1bc444e491183962cda485c08d1431234e0468b36919b023451248cb83922d0a464c1d315e122fe66188c8917707245a7484f8396297a210c421109d22d645a8de71a3522d6095811b024e342a250c4a117bd22b657d8b9116f507b639d841103d9227e42b922a913b4c6c839489ba442359a2afc73b0abd21fe299948690fb1c5c885486f91f235540948d1090c716c439a485583a62b4a427c5ad27ad212e0e58afa893b16b4378858509390c162c28304907f016474a483ba5d62092400c6171619084e8368212804b009440044a5873e1292134ce3504d238a241cc08d13a120ce09994a490633d3c73485491eb1208604481468dd743a43759018902b3d4c1348ede901f3a0c2a48fc8901311bc2388ba6834b19740d2937284ab1094216825484eb332c6738275195506963a181a4900f367c6fa85491bfd200601481a68fcf01f43f38caa8fd73b7c6fc82691ea51f9676c8f4d04d237ca3e2c681152d0a0e1418e008f734b5c3d5d2d90ba11ea631982e5007517462e8883a8b9b17347608d53046a3e023d2c01126011e8e04c828f20bd1e1e39e90dc8c5b18a4286903e80c352cc030862c85570aac6f8477f84ba02fa358c05b0d611dee1bd83b08e5b1cb46c781151a25145633386af0076215c28a406b8aae4d9443f936500d518c635d86c71f9914563188514881701a420547679dc609ac7ab475f977e27d2322c0690c891c163828fc48ebb34bc6b2826b1a911bee37d8fbe8e9f3d3476c826b1f5d1cb608781211a3911f610e821b0bae004410240ff81fe11f2391ce431b1e0a0c714471d8f1e51cca3b47059dbe09ac7a940ff81fe08a41178d2e8a2738a41358e3481ff3b7c6b182271e2d01aea3f879280cf199ca6f809d01fe019c0358513112204122becfbf1dba0a0c6fb40ff881603fc289857d11211bee7a8826b1db9197e39f91950cbd1bde0aa8396885f18a401d40898036004c044431989a2064c21743158c2241d2187c319061e0c545ac46e5851e4a62155c6e51c6a0aac71746e5855a3a32371c04725f918de080863720fd1ac6018807a8d371bc402446839e3a3c4c2a48e648cfb1844840463780ce0402315ccf919e6152465e45e9911621f22e8cfa3055e0ab472245cf84ee3f12043c0630086050404345cd8b9a34bc11b8ede8b9b08cc1188d628b9704c47df45bd856a4af22cec2e125e5165e021813f00c1160614482d3066115a60a282df0a1a2c0a2abc2d30cc615422a9c059023203722a8c28b231d153e31782cd25a9141e02f85068a97018c29044b384ba0812252c3a10b01021e0308087094a12cc9df45218086050497145118452143e2e887f103e9142e047835d00ba4012283c13b010d13de30a915289cf2cdca0e8c72899f14348b444cb80864e12067ca5500ea2bf2066c4cb019e033406b8a28899726ec59d80d1162512361348e0089071974287842fa1c6096a002c0050b551086378934e883b2ce43378b3c8813143c27344039ee23ea47ee8bad1e69100605380ad14710fc61f8932087ef072c52e43f189d61a421e7c5db0bd21a221dfc6650e9d0c1638a873718f106de04685b30b6a31da0cac5af210621c437087e9117206dc2cd93d682cf06642da8835082223142e790150f8a0efc0db4103860a336c0b3830502063a2c0b49269011a065460e4167860a059c0814305860a03ea1d1c17528ea4e5219bc4cb20ae422c5fa43058f6a0ec2180c25d066d03ee182840102060c040ca80fb00ca0e8a1e0c043224e02fa1d1c25d22621fec77383c1031244dc700828304d20e8c7e88f5b2642197445343c184ba1fec773913121460e8c700906b01890e8e05380ad05063134502436f885e119a182c1030602059e0b38cdb1d150c0607d81030f6e0c04032817900921c2c0b48e89039237ac99783050f860eb2182c6af1d0e1bc464b43018f6e0c141b780490b0e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c17a8e9d030a05b4024818f148e06020b6c04902da063e2c28924830b14f42c586910a1a18da0b6ca7701f501b6007800d075a01b427b8049084e0c9c233879902d9021617d82f50c66195c00492e50d52410c0a6406d875a109c12383cd0b5a08e452f400d801e109c123832720f648043a487b316ae158c00691410f2628241d682070e361a7c17b8b0f16521d92007c00f1122062c2ba898d01964864214943324021b7c03680f508ce1e641d6808500ca4cbc18480b1111243ec02481fb054e16bc335818502d22e740c78b6317562ddc5d28b79121d063e5bc90a4830b29cc59f8a74810b003c214806d01ea263490086df010a243407a818f009221ac0c2418f8dbe0eb4448857503421a445f8882307fa063a0c2d2010f3d0216539899514ea298c53383130d2e106c4f18f8d009252fc348406d801e22442ba912f001e22440c58575243210a4a1986df14b248041d6818500da003c36f842908ce0eb43cc8891031615d452c898d24020684042818f0092065c4218bc10b0e074c1888a14832f2324522406d801e1b7c21483ad1122062c2ba921928662964900806d030b0c24058888921f607ec153939310f601141b1406d80da003c214898d0dbe296444885750316119c1d680850f3248040d0818f009205b60e991bd214901b600786df08520eb4448818b0aea4864a19920100da05b403283090162222487d804910c607ec5a582a682db003c214898d0dbe2964448857503160eb4042806d240206842e094bf031e01244318b3f02da19bc549416d830a05b20c7c823180231620c2c5b10cde2cfa0b6d499156902169fc90f908a202141e6837303f901b6007842908ce1e64448818b243250cc36f8a592402247454d8abd041a0c343208f0b163206c40d9864b1cc6370c87c85950162092a007c06d065a06ac007806502da2d5402481c910d62c1a0b6ca7300ca05b41d28a4714c905b6032804909261402007c00f00da0cb40d58065009205b421283a508ce1e640c288bb02d216bc38a82a122a906160248a47161206060e48b2482db01b40328049001e0cb40d58181117607245958b1702da53620c0cb0903922cb438b90a50f3247d45a2416d905a231c06ac7a12655003e036806500920cb40d585af001e10941d284670f3203ec53b89b301a62aac3ce816f0e2a4552069c049148e063c544400f80da0cb40d580650092230c036832d0356065c0078a9915e22aec0c084192266499c417882d0ba6231c0dd80cb01ae2ba429793450d2641e43c0400f80da0cb40d58065009221ac0cb85bb0a722a6c48d8917157a46cc2c2841921520614415882f10521fd42b690330ba6228484181bb1d2605b40b280d701aa034c31f800e831f107c4f1406d9386074c4e1806d001a0e940e489c5031e26d24e1c06d001a0e944cd8939138603ea523c04902f245d24cdc9ad1356266c501c79b0205270e0e589b3949a0fcc52e499b93360fcc4d548c394be292c14845a594b626aa280ca7513c629ca1fec4eb118501b603683f90856118493480490212074c230926900920fe40e5829194be278c52e424b93664e4c00985a482130ff44d689e3135501b61d6806d08ca03d49348049140614041b9928b079a446c8f885c504960a2c045864b0212270c7f381b31a32365408a829094070dc414483cc8a0301b42329269009203d48f885011387260c0e489388a0349a488d864b23e641240e58290890b446c325406d875a12141b9837b079a092c28089b300da18d643d856680db087410d80090c6a4a2c03690449367192c87c9007293914061bd808b008a43e42c78083014a4a2a242c5670a02119c3d98799090a087410d80090c6a01b48228049043a086c03680090c6a411496b8291116a053487c89c2890b14041d681fd1366162c9f690a310460dd4242824b079926ce1d684670a0207f43d98799009226cc1b8915f079a0a3c14888b5020a4fac4e1c1cb168a41244e149b39a520a440e589b313871c542c2873111421f840e98ad09367297c5a791f916590a4614883fd82d207244e2888713850a464d689ab133a0ff44cc41fda1f2192c43d837d06e207ec0fe93ed17ea0f342458291051e13e2280c3ad08ce1ecc04585670f1243e42c793b925a61e645c4837117ea409c2e093ad0a02074c0e58a47149d140628089c5136626dc4e18b3d132514060cb8a03039226b44d58501134d2e263c490f9242a4b4c1b14b75836236a25a9c5db06a1226610e821b0bc600741a847d7933a26b44cc841b0fae226252dc99d135a2664083841b13c50ff61fe841b13c6296a2d6c327048e13dc1b88049053e16b45a5c66b167f1c5439b879b0de22f8a59ed4d908361f5e8d4911e87fb06141fe87d69497293c20d8a4a9677536420d882d118e4482599c3f301f5208e1bd837d10452826013801b0026008c5044b29829a4b949f341ff81d2039405881ff282d2c66106830d1e62119478744f7864e13da586c30d064227ba523ca4b2546291a4c1c7a70f422d3a052d409014912164c18485009e2c324c1c0c10b4a1854586458d9e7a260a27bc2471b2e0dd41b983711046156c14f829d0b1a13da504d43314112c3614e82a7049a1a1a581c4f3052613d20b3c16306f6059a577c08b0e592bae00e8ca695a3293c9958a4a818b09740624ac38dbe) (ReplayFast.packedGroup 6 0x2d449ff932708ce446c258804902f20e6c045945503d22a54075810324ee470a042c06d0f62002a036c00d00da117c232832701a606141d288bf24021574052808503a62bc455d8a99127229547914185a4d2002c024816d0302074c50591fb07be0fb20b6c5af182631a437a816f0e2a49c2069c06d08ca49a40248327001a034c1d2816d240206140dd81d3127246cc5f741bba37a065e3d38bee830b07f40e98ac90432295c546416d830a0f9c39c81ba81a701b4069800d08ca05b41f3810324d20124523893903a62ada0b6d269009204240aeca4702d2221c60a40d388ca002a052c0a5144101b6006819700da034c1d2815d03a605b20c7c1c91646260c1ef80fa82db05b41b783f682db0e943cc80fb014a0f7c0e98a7c82bb26ac5058a2107be040c3cc836f1971034e0368197001a021405280d3119227040e9873b1576104432088c10b0a24b2069c00d032e01b41d68085014a118446481d31576104419086411ef63e2c0d8864b1ce243e41bd824a814b074c5634085948a28544d58a2123f628fa036c197001a01b404283a5085a029406983e7243e040a069c42d01a6119a084d18d16662a7a069c3a50f3203ec1f981d3153d02964cd80d307ce040c3cc836f047102160368197021202940428b1b03a6213c1f39269093a0122042c19700da0eb408480a50f32074c230808507ce213c0e58a4f064210447bd40a58212003403680a51636063a052c10903a600340cb806d075a04240c7815708c22414483889b080a07ec009858b0149055e0e98ac88213065c0368157163649a4233804907f204220abc00d032e01b41d6816d0e720f9c3cc846103fe055c14683e7093a01242c58bf108da0a440ae88e11136004c0fd80a58ec202920aec411106a060c8d1815d1ef50a464ce88cf11362bdc3b089a4851b26dc51f899282af118497f81bb00921a445f8864102ae3eb20ffca1711f623fc4d68717214a28e402486ed27da05cc0e4889b138905b64cf858914461e6c39b8a0f0e32190486a88c111424bfc3f089b92332369c349838f1439034e4ff8a2307e6280a036c197001a01b41d281ff07ce040c3cc836f051a074c1f381030f320a841fc9269009205b4069829085431e6c52f8a9b08260c2c7bd428d933608e63cd81c9138907fe0ff926908ce012452383f913c630520ffc79901f60fcc54f8bcf182a1cdc38a86410d2e162491e873080db065c006806d03fe08e41f3846707f21134934830b0f72012478581d3041a2eec55e423988ce0fe4934804903a608664f18ac883ff01b41d681fd07ce119c1fc844d24d21ee402485a502d22a741068f0b1cca0dec9458ea50462433c69e406d875a1e64230806d07ce07fc10c8b0d1ef6074c52a8abc8433074c1898f7b14aa240454d41ff87ce08640ff823913de105450b41ff9ef607fc1868049161227f211cc411081a27f210cc9ad13321f5c2b08a7880db11840fe806d03a62aba036c1fd03a62a345648313083601b20fec99f141e288c59d89f0832f065c90088be832f00340fe819683ff33c42c5869117e24e84788822b1abe12ac04541fd8e720f9c3d99269009206ee3d386410841065e9008185830a063e0e981cb14a106164dc81c9133d002e00583ac82bb231c1168b0a82af12a4325414d8c823e02042c73907ce0c843208f810f0610849de864b264a1bb4042804882671d5c6c140858ab22a8a036c20d1e1a220c96c92d71e723e341628e3a801b0034042832d00da109407c40e58eda119a036c06d02661bb40068085065a1d0c50983ad0e060dd41be80491b2e48b43da8b810c9a4834985846716a21714357867b0ade0c6414e8137030e15ac2e8814d01ca072457e414d83622de48aa406d82660034042832d0e86284c1d6837f06ea0df46cb806d299e0574326920d2616119c5a885c50c9619ec2b78319053a05042e681b1029a1e845a281c915bd05368f98e61046639e2099c00d026611844364133801a021419680f98f6a119a042c00d0e8602141d280f908be11947a094cf10da432c38083cd260a4c2a07cc085074a00343da8a81299e21b41bf837506fa365c5a885c5223612c4045856728aa173410d814d01d706cc0d88a851b3a08dc68640e986f6510a042c00d075a1094042846510da4c9c9858681051a1c341a583cc81cb1e8453a4085875a1094233806d8f6a0032007c495093214da006c00f084e41ec2818247064e0f34072800f064e091c21383cd00da0dc414e907b001a0e9414f8085012a0d1c0c2865701d203e407e8aff27161aa2074c567001e109c12383cd064e140c83d813301cb06ac4bf80e5068e0dc45a08157053a0a7ca1e80b10cae18cc07586a881cb003c19381ab084e091c4bf83cd20f60eb44b08349072a0bd474e80e903fe0394058946b282e4ac454b887e8267003c2138247079a0c9c006806d074a0d1c1b8829d053e021404a8133030a0e2c9ae4185848e2b9c9b3938b15fe0862036c06d001a003c2138247079a0c9c1d686df12c20e641ca869305ea3a740c28049031e119a0c0c9390301063e3cc81811176164c8d7418195e227ac555406d801a003c193824720f6109c03686df034226341d6874d2432479c07c8ac515fe4e2c3548ae682db291c556406d801a003c2138247079a0c9c233879900da0e944b08399072a)) (q (ReplayFast.packedGroup 6 0x8140ab417f8bba081c992817e81870bdc10382eb0a4e0c9c4bf831311e21ed406142f78396081c175852b0616249a175c32712fe0c2c2c6831910123abc17582df05ee235c193897f1d510bde00c8027001a22a43da80bf05ed0c2e4c3800d11520c6410380190056009c01087b5241a2a0442280bf25f60cc417bc30b155103d610385ef0be611bc2ee871120860bdc07a43279316261a18cc3190f32081c3d0832d19b20c9a196c2070032009c006920d131602fc17d8984864f1eb44b54319840e1e642df8bfb0187081c26980190bd617bc01385dd001a483434580c30eea4a740ab4313811a23aa185cf9d28ba37ba184c68928d1055e45485eb004e0a846d7815704ad0a5e6eb829685f7081c236847129850a361468bf31e8a09bc7cd42a7928a2374006830711510a960dc83fa85430a941ed42918f6647b2146cbf304c209ec7b9424ba59a092c77e826f1d7d092e13382811ee509264bb869512d908e603784a484671af435b8ef304333cb41138d7a83ff1acc35b8fec83fb02345ac41fb948222a20f6c26f1c4d06ee0dd8d89050a38aa0ddc28104fe364a0cbc2611b3615246e8418f84f209b473385491e7506161688330830309b479c416d9b5e4be452041679b5e0cf4520415da0c20e020abc2d305a2146a084d3ff01f7446c29b40f5a8e23cf44d440eb88360922069c7990f6603ea052c40904b5021672e8edb0a923b92036c6c91f010036042806d00ca012400680a50b5e066406987b51702193490681c915fa48045c98b9b09862e52069c06d010a003405280650092034c0e48065009203ac8fa80f517322c243fc810881eb48044988b0481d705a40cc85af00ca1e643d98bb317562e740e484c315ea4cbc5d240d3a3da43e43cc8bb3173102963268a6c801b0214036800d0c9a2df2042c06d00ca012404280a5033216bc1d280f50f6a2e04069864d241a055c0e4815d0f6a483432680eb188a130c62040eb830a060c38b8b5127fe12c42ba87b5241a193419680f90b0a00345a28641163603aa0aec64d170230fc0c28c8482af06642d78ad715be130c56c41098b5e41cc378873907ce46b207ac0f5074a04243268931188606146484109a4021ecc8fa81c912622d0a07ac3a50b0a03d449c91b317de2aec0f68af081eb1ecc8fa8add15661c5c0cb40eb87f2113c22686af0fee08341c8882911421cbc3768775110a19ec0df825b25ae3c2479782af1e1d034e5a893ff096215bc3da83a5065a00349aa873d28f62f349cd837d090621ec0a0829c814b0214036832d014a0eb41b2806502f2012407587b516a24ffc326836f096207240698b1e81d7019402481690b0a05e438580eb01ea30cc320818f0f4242ec3e18bd481eb24c402440eb87be0f62052c19900ca01242d783ad06ca05e405287b517022d449ff920d0962034c5538aad09862a92069c3df02de49dc73782331d05029649c818107ce040a042c06d00ca012404283a5065a003406980f916a24ffc32684b1223203ac5608169039203d41bf80a51ce60c3421b40f58f6a48341038b5127fe12c42ba85730ae20cb4326800d0eea22143b7873f16622c6c0df86af25ae04dc31c8591203103aea5580a481a70e9400680d30c9a446407a80eb23f2316a07acac910d62b1a075cc39161230da069c3a5001a48043d991f522322b040e48b3523f22c9a042c06d065a00341d68365010a1ed4326836f014b2b040e48b30810b019402480f502da0574024406d81a601b404283a5139a074c5334085810a1ed403680a507590216069806d001a04240758157010a0e940b3408580da034c006810901d606ec081879924d203ac036800d01a604240dd81030f32055c024817902d20724042416783a62732042c70b075a3a240428dea82af055c1d28a6682af06ec081879924d229945238a7282132e0c5b98a69074a0d945b3912d170903d60848ac681a7034c3da806d01ea446c0e989d281eb1ed488d8a6c81a701b406980eb02ae07ec024816703fe059c07a879e82cf29cc53a80f58e720f9c20883e90f361bb49f680f502cd07ee0fd81fd03ff074c4ec41fd83a62c244ed41fb94ea104428041578376040c3cc8157125906ee1f383df16dd055e1b6815708222dc20abc36d16de2eec5b840eba40201b42b340d380da00344e781d314d102962b3808581ea0dba036c06d010a029407581d30f6a0e940068157155e1cec0698a55082e0c9c58d8a4e82af055c39d841101a71ed43d080d282af1ed4006911b158103ae006806d010a0e9405280eb0f6a16240ab81bb0f4219040e490bb051a10dc95289ee83770e9407581858f4228fa0abc00d00da02141d280a501d616243da8a0f0f42072418889b902ae27c2075c7b5133e26743d080ea814b01b4042818503a601b404280a50f6a446c56f4185814a1ed488d8a3482af0c9c58d40eb88221cec069c6411182160c2e140a58f6a0e948449355179a51ec22f911b06fa5152042c08500da00340528465064e2d449ff93272236160c258804902f2022c075818502ae2dac3d080d282af05bc0ab4185912a309c0abc3df24ee348c11a8e8281d703ac38a911924de470c8f940eb82ae288a069ce9721761172052c3ad00da1ed41b78085001a029457983ad07be1ed49938467223601241cd927703d25152052c7b5075a) (ReplayFast.packedGroup 6 0x14bc5a8858f0c9615bc3da800d11520aa418180e5084a064c43683ad017e0df41bf887b027629c2106cae503922d220a5c0e301122d442c787b501f22e04032800d11522a0417e836f086e208418180bf01ca31847808c4881cb02b41b683e318b9038e04480f916a2163c00688a914da072457e8a81086e2e6c5be87a10abd022603280490296022407191f51731038e0328a7302d22eac00688a908c20a9c5cf83a516ee072458282fd265e2d8c60186af060e227a044c14b00ca0034454808901c62b8c3468287062e08340d88f8281c7038c8fa8065009205a404480e481c70194024858702d20224071814b001a22a43cc82a70d1a05341068c2b074a311c18881c917fa0bf45a3420d815a19cc73a88411bd10536006831711510396006868d1152192c3208317001a22a47398915062502260a58065009203940b4808881cb43e456e4089803247b423090f90c96039400688a9029a0d1c044820d0a66003445480b91da244ec02391d706c60b8c3f14347803243e4325887f041b43ec0e49049062e39ca0a6c01923da118403290f90c9614cc072800d115224540bc928b06e6372c1d2887f0b9a053c43d90fb03920f8c44083cd1669038e0a580e321f23242071c0650092052c5788169001a22a464980ad03922d3c17e8c0906060db41f783e3186631a41d28429245629640d08c4f01c608348d883731cc5052e0328049001a22a41fa834706c205340a5889502d20e9455e8ae50cea1ff43cc91f515bd052e378800d11520fd484188710dc2209c3f488b902960d7c5728c2d074a27e4624436d9cde21046ef414d801a22a487c864b062e05321b0c00d115201940248a7502d21bc483988710dc21fa445c835f174243e45cd435f87ea49ac2cd8762868f0194202433d867a3bcc1338f66867b0a041378eb8865b02b49fe417f82fe15f2193cfbd050a38320bfc17f05020a146db4319827e236a189c3131dbe173c7c04313862609cc1408f9286273bcc13d8ec886170fbc5b5430984c234aa17dc00d1d890bde1378f3a817f4b4c05f42f5801a22a4175c3f502050aee7728efb04f63b3a0b6c00d02da22a2010c35700410a9e1ab83ef01a50a7e0468b38853333a48828cba8507388470585491b5509ae7bb8e6d0a923d8a11dcc110009086e20384e6840f3af413f8dd883f707ec133848c83f73b9c1368dc083af075c7738dc1050a3bf20ebc1d705063f420ebc28104fe387a0bfceed04fe383a07ec67101f905f63398671188d055e339867118bd03f63398b46803f023400f40f193aa22a200fc0fd003e25342f88029002e055c07881750f5e1e3207ec01f011a25340f281e701fa248c0ab879902060fcc1ef897312b606847d04157803e253493480f081fb007c04681c9121103c60f08029002e079c0be80f106b103d614f81fa81e317c42ef870c803f17c40f08029002e177c0f380f1003e03d49348a830e1e0d6207ac01f08ca039600688a90bda07940f085df0d12290200fc01f08be003445481e503c2475c0ab8a40803f03c400688a901ca0fbc0f281e7079a42244b185ed0bce007c355894101ea1a5c7ab401f83ca42240f1801f265a0bd4672850d27fd007e0f281e7079a003445481e1002e007c19588e5126e07ac482808300ea34ba07ac1e503ce0f344b185ed03c6179c35589410d2e3ec415d8f1a81cb03c400688a903ca07840f383dd01ca03d407e8db11da609ac7a58157a38a13bc9ff40fd81ea03c400688a907ba0784014801707763b64232835f15063a0207ac0f1001a22a41ee81e503c200a400b81e71e8e3acc1af8e6908ca2a0a072c0f1001a22a41ee81e503c2079c52080f51e8e3acc1b080e51eb103d60f281e101ea0eec761825f1db103d60f081e71ef103c600688a903ca078c07a80fd24a6055c844817f06564cb407882f482ff254c2f681e50bce24fc355823b082a38920abc0fd24a6003445485ed03ca177c0f389510d1219c47a540fd801a22a42f681e503c2177c07e89510d12290423187a7049503f600688a903ca03f44a99355085624fc4a583070476117c1f18f3681fb1e84230800d115207940f0845f1d7503d646f815701fa24fc83d894b11be003445481e503c2079c21b81d701ea0f8c053927b1b6103f60bf80fd129610a4929417f91be055e48f81cf120503f600688a9047603d646f800d115207940eb83e3014e3732075c71901d5030e2eb8bb0817f086c7f0847d00d23f7c52084ef029d00ae3a19476804f09fc75c401980560062010c3ef0205006600c80211afa2fea010c94f0033006400685eb0bba1a3c944802108da26240ab4019801a008400c80270186019405f40c38bd61774184402b980a008604680c301ea081c00c802b004e008407e932f1d5624ba07ec0f5018625d400680190bd61774344897105d503d607a869b17ca03d60bf85dd018600642f580f512fe03f44b58687001a0baa07ec0c3040e17ac2ee89710a4e1a2400684de81eb17bc2ee80c30e0e081c2f5846f0616190c07a897105f61c4482182f701fa480434482930f160a9c14c94ad1f0e3e3c7a183b712b90c2e3d3817f0bde177406187070bd625ac343800d0f6624f480142f78186190c07a9023240225a20bfc7a709a617bc2ee80c30e0e00642f5868702fe25a4006893d20061ecc4bf82eba946))) (q (q (ReplayFast.packedGroup 6 0x13ec279922f0ee6169c2b5841706f206fc84380e7060517b61f685ec8c87504c446463f9ef637cc1318f4c873321649fc425d84ba0e621c0c25d070118de12e8b5c8beb0974782402b84ba00aa2f9c25d0f5517c612e908e8bdf097493e418584ba06120aec25d02b9006600c88a882cf09740b345ed8db622a22f5d20f1151003600688a88bd309748a743c184ba0f022efc25d23bd177612e8bb68a2b097428a435f86be22a22e9c25d0f49069612e81a48ba3097438e425584ba09522e7c25d25d9173612e92f488fb097423e406784ba019a2ddc78711510cde12e8336879f09741e745ad84ba50fa228c4511151169612e91368b370974939459584ba2d32182c3051151164e12e87e28b23097456d42a3854622a22c6c8ab1151161e12e8ea08b0709743a2457d84ba2fda064c25d019115b612e89888ad709745b2456384ba417a2b0c25d1265082612e82088abf09745bf415f84ba057a2aec25d28c5156612e881c871309741c4453784ba44a228dc25d22d5140e12e939c8a03097448a42fd84ba0bf227bc25d27dd139e12e915c89830974a6b44a984ba34ca24ec25d21fd126612e8c9e892b09748ec449384ba4612246c25d2115120e81788a888e30974a3f446f84ba51da236c25d0ccd118e12e88a688bb09749b9444f84ba4dea058c0b11151113612e92ee886f097497b442b84ba4a62214c25d24e9109e12e8856884b09748b8442184ba456220fc25d175d106612e926c882f097484d441384ba4032208c25d217d0d0612e8340881b0974830440984ba415a203c25d2079101633d88a885370a6c454428f851e22a214ac295115102f605e88a885130a24454428b851622a2126c24d115102d605a88a884070974101420184ba0802197c25d065d0cc612e833084a70974129433384ba0cca194c32911510ff612e868c818f0974063425984ba096212bc25d04ad0a7614e88a887ef09743444247848e22a205bc0b711510fb634288a887d734ec37f9320817702ec45443e98086012c6b281911d090f9622f801107d50f7603e83dd04c2097c66543dd99ce099c66443db862613bc94b43d98e5620c41328bd71f710f5e12e87fa87a7081414691dd0e4e09bc7cc43bb9c3a38543938e1e84fb09f413c82611a1d0ed66b48d5104da34621c7cd191c16371c6dd8e1884fb09f468843818c96408c861427d84da351a102c205071e3e4a102c26104f63d9a0cbc049020309f41c0827904f6382470e85491b4900460068b5d001a0814008800d032e004c9ce8100870328f41428896832f1ed44364011832e00340088743079a0f4c1b88a90802300340088013040b1ed45da4011802204063da87748023003448a90610ab601240cb83811152185c4bc820525da00440808465031d04062ad80492112003444283b50dba18ac5a893ff00ca196c88d857509620704345852702021cb497f904907ad0ed61da81b316e90ed60d983b5036236821dac049001a15246d583b50e4e368a1dac64b21820e66811868a832f003448a90611152118422f94e1176a0df4009804d0ab61dd4024886d273a063e6ed8399031e065c44b43998e56201c13181af1cd10e467a5826f07220ed47a4822f1e050e461c8822f1e0d0e467ed8f5d04de3eb21c7c26f1e7d0e061d2800d0f6a53821bfc5ff0bd10db601a836c84fb1cac403827d1d0a3ee42a48fce86df2a7c1f28aaa86db4bac0fb4019803213021b1c01915450d8600c889a86bf006437543478032197a19dc0190e110cb600c8ba28623006433c430580321f12181c01913b90b2e00c9122841b006476b41fb80323452058c0190161068e00c81a282c7006487d414d803240da0a5c0190d3903e600c90e881cb00647fe40e38032406a05fc0190be900b600c802c815b003445491d708ca02260fd8f5b1bba09fc75f406581c6022419580ad0d5e019400688a9017e2d449ff8b810f6a15bc3258143027a039407c8fc7065a37f207cc64b01f248fc00688a907c607248248a81223103e60d98e1681cb192c00680f902963f2c35a8fc5034a03920a5c0f90c96003445483e308be06cc5428e031c3236440bc837f0ef20b2c4368be681f303e434b8699191503961eb8df902c6083205fc089001a039405f868c81cb038c044832b015a1abc00688a90c9603942998a4307ea325c0e18ff5050209bc77a8f6920c2199c58140e580ca01240a6816901c6022419580ad0d5e0034454814b192e03943398c82829b038c56e80e301120cac05686af00ca012400688a907ea0534299864b1486476491f86f11f91083600688a91d06200440a414d801a22a40718089065602b4357868d029719c41fa864b14863f140a1833b27f9039674c8fcd108206cc70d40ad8c9a14bc9ff808906560194024800d115203940a58adf190a32440b480ad07ea1e9c0ca414b801a14bc9ff8065265e0124454814b17322c24536414b8f4219040a5814d15b9052e2d7814a829b1c548fb88ca82970fd418240f98c822d6a072d3311ed6423c4df40e3811211948fa40bf88ca47b2044c0890f6a2d442c7864b01c602fc0a686410f423e5a05fc08900ca2d442c78049017e05a456f40bf81c6022407c8b510b1e2e04032800d1152052c10680bf06060c5c0724303884e21340e48a9a817f01940448b8101f2038c0a5820d27fe) (ReplayFast.packedGroup 6 0x2060f085430aee15bc25d84b9089a02020dac53d020e167c0da830392f21a3a0dac53d001a06d2058c1230b3e01f402684f303c21684130800d053602c43b984db0a921d643aa87610a7e32c432988130df20c0c26a86cb197e12d466047618a86326c18f81171962199c65b822b26a22e3a18fc9af063e28b23aac5430aee15bc04085350975167e27991ce8163048c0f0853d0a8600342cf8081036a041a040c0810161167e00685a30a7a15dc2bd856f097606d408384f5826e167a0dac32106462e320bdc08d18f5048e0da81230a7a1e12091c12319461524656405189ea108427a897d09ea011c9c7817b00a200342d0853d0ee602347d581b5998a32bc0da8cf88b3f06fc24344f589ea00341d844f58ade15dc24c84be890f14d44f0417b8aee15bc833817b12f60a5421084be82f705ec2f7800c82f701342bb856f292e523c8df93c302f6121c27a86cb1a0d13d68df93c30b421dcc29e859e890f16843b9853d1976339c67594d1053213d20bdc5a10ee6168c29e8cf51982341467e848706d205ea2cfc08d1f5513d66768369186113ce29884f284c701f41318cab04c232a2131c26d04c6339a279c59f0aee15bc27984f5097612e4226829a80a30144a44465984ce3292121c2431d6a09fc32c46478c8e09d2395c73704fe389a121c7e504da19620c0c24303011c3e31f82431bc119663f28dcf04ce36d2323cca904e6329201dc2d3007518d67bf827f1d8d177e00683710831174e1e6845f00a90c2e259800c840f0c2c0844171840e05c2185c00d00220ff2184c0110539015614e800d24ba0154028818f0091081e103826d04ce36f212fc25f0ba60c2c0c883091a59097e2ef825f03223eca12fcfd504be35222efce5d032234ba2e9c27304ce48d2185ce5904c2395a121c27904c2373a064c72f08ca003414e875504421db41fe84f108c619641ee80c921461252110c7b50e5e119414e8243001a174c88783a50eaa177c11090990c69090e0068465053a1cbc2af8755216e1ed438780850bbe191c185929a810b0a7473e829d001a0124121872b1062097c042475588ca03d204fc52726621a4404f47539ca60a04716474f8d921af439d474d9af6358c1378d4c8e5f1ecc032472da0924edc91f470f801a1ed43874723801a1ed42ef909889ef13dc7e246eba1f20312289c6eb0e9d07b67d38513050207b237dc6fb0e4609bc1408eb68e473d941338eec8bcb34ac1378d3483db07b47d34595818a0032134c2690e6d025e3bf809701361da42ca45838c2e014425944f789ee37541428f6689ef09bc1368e14821313dc232810909ee003406281430b8915f63a6800c821313dc006810903ae0a8424281df0afa019419886c70d760b4c39d457d88be00342b891f1085115c68f78794821313dc00685830ae20194084911b0c8d15c600683fd0e5a4222084c00d0ae2009c1fe84f7015a042419888450ea9009e3f5802704da1cba2b8c00d07fa13dc95c865d275e15f443680650852140c5a881090ae2219a27bc00d09ee0d6c14e83fd0cba1ed472d8e8f0c16184c39144f7801a1d4c062816d801a01940d58467086a05b41fe85e5241a13da3aac7a10c8223623a9c00d0f661d3603280c48e8b3dbc7e682671df11cee70d8fcd04fe3be239cc0fd0ce619c48db82868bb71c2c9ab85db0f191cb639685e48e6f362c6c482671b1d1cbe1338db88e5b0ff427382dd0c2651ec7b54727a3f6072c4c147059272074c8fd425388da0f1c129433d867a1c12391cdbf0e4e4a5a0aec00d0b16057238ec637001911be1fe80c529aa0a1c6fd425388da11bc87182528e37177c3234711979237ea380c7010c950bae1758b6e85230a44032470fa1f20ff2384c04918391c0e0468b688e0319342c78b510601009e0138dd4837706ec39146ff8402080c00a8b528dd71bac13782671dd11bae75a82811ebd1ba604c85dc8dc313bc062445d801a11740b646dd80561dc2153ca89054e27b40468bd100ca48040e48b108db7042c06242a783a62a22104c2a7001907fe35a81fe82bb057410440d38f6a034a19bc3370019142e159850a877f1ba41df466783c6199a12ac255001906ae0d580648afb15f400642fd85fa0032246c48d00190a768eb829c8d57079c37380be80cf019c006435f8cd20d7a0afc54302bd1a7e07c877086b736bc1ad469d98e631c43f78c6e8d370234636468b8d16292234bcfd51a591a3e03e868f04c209bc675468f99ce099467b468d82ee0e0a1e5c08d07951a2e0468b3318411a260468a2a8d0f41f42f7841909f511266dd880e8797112456543bf87960efa21cc4391015197e32f8cc9199a09ec665465f8cbe09cc1408cea8cbf33dc13b8ce6890f16842cf865f090e33d2099c7530d0e04cc6c346878eaa1d646c2468587e631da24dd02915d6126a1a1c3b106860eba340c6850d0e1a04696468784ee09ec69746859ab234d41398d648d030a046a9467b801a278233ccf1f1dd2089c6b64667812a01a401641a383460f5232fcd030b55169e2b9945e8ad70e5444c43ab801a07f21a3c1e520de0d1c8ca866301ca1e421bcc61707ed039e07391ec8607180485841498e060eaa073c0650f6e039c0268055008e14cc2f6887f029203b419740e78f6e193432185ed01ce185c25940e78bda14cc2e0857503c2)) (q (ReplayFast.packedGroup 6 0x2c2091c021020e067451681930de202c48399033114624843cc9013158500860108123145d00863bb802127b1048e2c5814914224424516818d100634945138123143105260a494ad088606843a4853d18c634942f983992456062c2284149870a064c0a4947a801f271c007419d8f5e446c4664193943228b4091823e80431e84007c0b113c2067451787150326242c36f8743001e284433590210dda404c45088a30fc240cc13388770042041ca188a00833b1ebc50341938332131423d400f847e1b7c53f8c3d145e068426985b3001e0674512858f22061704514851d098e1a54270885b0fc24544282400f8dbe28440c18a7f187a28bc3a181a10b12239c241826713e6231c20d8875105a0e3443e920b09220ce410588cd0c761bb41e88fa10b1e440c3b9819309a209342e086af0cd215e400781fa84cf120c36f89f3116e2842091c3b311ce1d443d3866f0b62048c0cc8bd9117a22e442f887501622ecc083869124d2099c3db89e1144a14ac51489e70e4a15944f98957157205cc50042678a3a428c23984dd119a131c2958a2884331ebc9b44083a5be020a03acb9b146a01d456f40fd8e8a03f413782811d7908161c9839505fd07b63b881e98e8611c20d5c75d0bca0a041338d4e82fb35a41408d8482db3a9c1408f26820b0a0408282cd043208d41148d42820b0a0413381e9067a08d46a740fd8ece1d1207dc3bf1cbd034e77b8ead045e34e2035c6c70531002e006810500d605b422f85710b8a0c54181806b02ba0034024836502da117c2b885c50e3a0414069939b240203ec29791f5065606ac061800b08fa198c18583711c0a174c07e84f70806055e37881c281f700340b6845f0ae2171408283310d4e03ea07ec15702fa103c07e41ab80d600342e2816d08be15c408280d3273648048fa832b0a5e1ab4061871f0b2206ac27b8287039203f20d5c0d302da003422f8e05240215c42e28849020a4e6c9fe9049038606e433a83231c6e09b4721416d801a01ac0ae8501020a457c38e80d3032e0034035815d0a0204148af871d01a64e6c21b82fb0bb2165400681ab0bea0a348fa804902da4ff40e186750da628f20b6c20507b237b2035c10501a601ac1ad816d0b2901ae069800d08be15c403582a1063e0b4c2b9871f0b8e40fc297833080d7117c08280d3240200340358513018a47d409a864b03d9041606992010556041417d83090556041417d902301a64804006845f00d615c42e185c50a26212425881ed83da4a4c19e4309a046003432583132092072491f42fb809a0c2a155d02301a60034155835b052e057444684f9229a0cdc9c183710dfd0aae069800d08be15c42e191f1085215cc1508791081a4532082c5c50a4e14cc81180d32736480400684ed020a117c03585710b8647c442480c30ade15cc2ba82a905b23714155833d0a264a4c0f642aba04649a404584d3001a1c742f7850102660dc40bd8a330ace0e443418449045e3eda082c5c50a4e14cc2ec902301a64e6c900800d05f61c7402684370402022c1d291f108ce17d421a8133020a1d7c15583d3040a08dc2b342fb8bb2034c07a82fb08cd034e103800d20460c24a3d871b240247b42e191f10b8a15bc2b984ef0642185c1a6879508ce10a4013904903960724069434d801a117c21a825305390c26103800d24d2171427784950b8615cc8f891ed001a35d49aa8587215a0c22099c13303861d32191c00d1b26363c13d826f1b1a0c7c6c5432187ee17c43a3878e863f4d8400684290f2a10d42e843038286031214cc6bb0e89048e0468122801f003c31c417b82f62b0213ac03513ed0736323827504f209fc66441b58cc6195c07a417ba8de286a091c90b07ce28b2058c0b101a7048c4d687b301a626ac00683f5130211ba091c08d1342003406989ab07ea02344d0800d01a626ac338812302f6269c45987e101a626ac4c78693011a268400680d3266211ba0bdc12311661f8406991471355048e06989ab0f4216d4a3340d3811a26843da911b134502c604689a0805b017c01640818102023447440818102238c09188f701622344006867107ea11a43d3889d020e05ec1d280d282f73eec7e884eb2261048e04088e30f6a423447688fd001a11a423590230b7e23bc47986730b661a5428f88a48103020447e85b90e32234409188f70b12060c234853b08d61ef4819888f264e041a091c08111fa23442dc800d0a7611ac0e68555116502c600683f5040e03141a688ee8103234490081c911a9014616c8334807f14f401f90f922bd00fe028837b00a20df42d1857b0246167c03e817b016233e46768261001a00fc27a8080807f05ec05881230b3e01f4676805119f2098414d8d070b421dcc6808469198a00fc02684f3036a32841b8807d19f2098400685a30b42150c1ea8cef0772055414c8cb50cce334411589af06462dea14cc1dd0126194c02c87c0836b05ec05881230b3e01f4676805119f2098400681e10b46168429f8cb506e20f54677845902360ee450c417b824613cc2bb856f12f60a5425f813f018902c6091859f01620a64181800d19ce168429e829b0ee633ac3ac817a8163048c2cf807d09e607842d080b119e60984006829b0ee633fc3ac875526a20c7c1908b8e8163048c2d1853d0af602c431581b5010204dc0df8049090d) (ReplayFast.packedGroup 6 0x70c1294251800a49a4017801f0e161c342f1869e83871dd4006824b00160194811808b0c9604cc19e80750f36070a11dc193001a00bc0c5800524d2007c04c855703da1c2c11d85f50aa20b3412990230b86192c1d68fa5125602fa11dc665000a00340c5800b00ca117c1988251059a170c11d82558b4e0eb2129c00b0af9062e002802f001a119c101818b032603d404c848d036a0034860831317fe18c47c44193800a090c103418b805e0034002820308ce0d6c14e865d04aa0eb2053c0a718fd01ae32e83f6805f0014006806b0b5a002c035861b0c2e1dd4308800d09520f5c2ec85d700ca064c062802f0842117c19882531ff60b7c2c086a9267638149f587270266062c72a425380921dd437a800d018a012420f86f108020eea0c9c00b00d6186c30b87750c22003425483d70bb2175c87990230d523fec02486f50de230920a4c46d160501ae0c9806b000a002c032800d075a0e4c0a4833108cd064e03582070c261204271800b00d6081c305867f000a17140068193204601941d68b6b02920cc494b406b800a01aa110c7a11419070600580650e0901ae0e085d700160194006806b0c3e088406284ed0b890886110800c80d7175c006806b0443075c0ef82a106b6002c006803b03cf1aec363873a80d749a42ec85d70016019400680c5049a1aa4385930b0bea092c035833c838300142424149800a10b400580650c26081c240902301164c342e2800d040e19fc00f819309a6185430582a902f205241b087270ace02b47f382cd01a70e3c13f80d281bf037c3488535093905763578171011a128207dc5350a66122206fc58b0b360ccc14e40858b16091c2f5900b06960d24922878d249a42dc0f3404b8bea10a41ad4005801a03ec002872f0dd2001404284650095028e2ec848d0142028c0068253078e16ac21a93a680970d6c00685cf0c361034280855b032d001e06f800701c100be9f68221032d001607d808508ca05741ad8099001a1a0400281d507220e641b182fd005e012c02781c106b20e0c13b855b12aa17d432790c1062e0c4c4e5893516da17e431e812b147a1bbc39986730ba90706232839101f60574002808506b602641cc843303aa0d8c02782fd001a1a041d185a908e20da40f4874b038215d491b80490e0e1834189922900ea21ac0e143a388ca0e4407d815d000a02141ad8099073207541b1804f0096003491685f50f6a428c9c04399801a1174203922c872302140ae846506b6003439780c521f2192c1c84317862e06d48608313046a3b2c3598ecc87231cb4189415d81f60214232800d081a18dc280839102ba065a1c8c72f0f45065e0cb800c8713198c83b437984f2345a1bac27b050a34420c7c27b04de399a0abc18f02ad09861308d4e86df39ac1308e7480db0dbc367806c86df3ef43658f7e86d73e0c7e286bf1f9908061fa800c82af51640ab8f98831f516413d82611ee1055e1378f4281f71194042829701ea0134006820100221734347846106e20f34005872f274e026c2b1408588ca0034042836b009203ec14e86172766103431b818e81f71ed410380fb066e19741b58049010a119400690f90e4612541bc838907b6055c6df436b840e00341b5865d0f6a0fdc231848086d70034103808508ca0a7434884eb0ad90d5618e886e819310940a64085840e13bc2e085750ade1a443da800d092a1cbc375835501f611942af83c12842025c064825f010a0e0c1ac889106dd025e0268617012d0d5610384ef09e203ec232800d21ca19744bc83550e5e1ed485186eb0b8214dc2ac80490aea0e0c1ac889123760f845b586f1062e3e521aac099001a1cbc2d2435180d24ea2110d15f21f222320c0c63f03021c3a07dc00506e2003420c800588ca03ec002822106b5001607d800504431db41ba924c800b03ec232800d01ea197c04c8375044210242fa84710009088607d8375001a1b9c11083510e5e157a175c6c90daa3e0a110c46501ea0f2407d846106ea42e43da85da841304b405840fb8f6a1cbc005836b040e1194006879901f643e438d83ad01160e5443d820905d503ee1b582070f6a119400690f9074a0fc4325804901f636fc0ab929681f70dac3da800d079e081c397800b09de157c2e083550ade15d444880fb04410dae232800d06b60e441b982770e5e1ed49f680c5009243e432586f103860c4a13bc277273d0da63a484708477102411d85f485770da41b58ee084ef0aec14082771f0d0e4639783910f6a08221c8c46506b6003406290f916d6192c18943659c1e38343598e10869b50a446942f1859a0bc2183c05b006e01ec18387ed0f910c8e9658af886433bac35b8ef4863f0c7c36486bd1df10c7e77686b31ddd002e3d9800a861711941d4430988ca0ec2181d42920910bee1de89d0853f0a7ca1489e08557099c08142999836148c500428d809651d4a44819b089e16ac1d1844108d9079e9d882a0805320143ef92c8802f079c00b80290d190a1e0b886bb004d099e3cc911b0f5a265a126d02321e6149c8989164848713bc2e2423fa4461c3472d91ca83f7090c3f241d583c2079407a419da7e216aa0c9c4ef07f9062e0dc8115137905261fe84ef0c2a015a091c08d03a9039631a8de4804340943c8865701c9003e4f080210246003a010c123145e00840838a2d1612)))) (q (q (q (ReplayFast.packedGroup 6 0x31c6b280ef026f050408cc6d51f7d03be7c180ed1c860d7440287df056601740858dfb011e142c06c84fd03723ebc17486af0f161b4c7e840c780e2198c7c180ed1c860d743ff87f3028e053c04c80c708ae3ebc17482570dca209477040c7813203b4721835d0bfe205c11682b302160c941838fb909da031a076c10b02323e0c076813b026e359414b80ef027a133c31682f3084e143425686211f8a3ebc78c823708ae016c1588212827b03b409d8d65026e37ec018811906b63e0c0858fcd06d6184433e8f1904aa08ac02d82b503dd03be0768119026e0a5c7c18fd101de1b0c7e640ef9fa218b43698fc481db19347df811905d63f147c186c51f9a04e4002834d01de03b492a41399f7e3e0c36b8fd0823304f47df81191fa247d432586d11f89046611f8ee104660b4409e81391aca042c10a84651f8a0cbc11a811900b63c641c58a42842b08fc77082330272359409a8dfb0062042c5cb8f19044e097435887c90f9617fc3f981f120120d5c2e48215070a0c2a12ed0c1082508fe11981351bf604f47df81391aca0ddc1448f190826016c2ec85e1047e10347dc423f84aa00c408580790f96214423a85991f8908ce09a8dfb027a3efc09c82a104660ca41a780ed081a3ee427d84d7053d08ce09a8dfb1eaa024415081391aca00c409e8fbf021608fc1198fb9097a135c33e86111e32095402d80790f961f4c0578251833e0cba119c135054204f4128823284ab06449d98e8484a304f409a90f9047f0a8411f8fb90c86415211fcdfb1f7e11cc26b84fb011a067c635423b846e08c47e284371dc108ce348915e8443140474240c7809e031a106c22b046e3c645cb8fc4833f00140068fd1001601943d0819f018a1c420cfc00b00ca067c7e887a1204628d20cfc00b00ca00340cf80c520460f0403a8d64833f067c0064203888250cc10640e5a502039413982791b6d073e18d8a3a82db109c0a740cf981e29bc0b64075819e1654005902300ea1e843258fcb247e074c9a640cf801a080c2ca902307ea0f8c5cc817b1502274c06781cf14d9080e00680c50326002c8118075001a190432587a11ff20a041378ef70f463db20b1c1631ee60a146ee416384da09bc70f40c982c603220f9c7890bb9070e1659328805b010c04a802c80c7018c968418b896e12920bfc2b70372115c589416d87e62a1a08cc0351075042619483aa820f14bc29588cc80070b4c08381190212000c0068465093205b435a8fc305023bc2001c1090232041c16682d105a60b3c0018289051605fc7e08fd906123fcc22a8757183e0d1c133417f8d6a07cc0bf83091c9905fe30186b505520c247098f2b0072017431381c2800719b424c830102fe04fc001816d0d6a062c0f9c3091de1062e14080351c8245b478a416d9f820a0477741098232041c16986b70d9a04241948499061205b2084c2d3020e046435b86cd03160b44180810883170034232849902db3f4c1408efe8233041c16682d105a60b3c08c816d031606ee017830083171264195818b03761cec27f864b27a2023460d418b8656126409f818b0cf21c0a0c5c08d16d2080c0f9822712de062c71841f39df207cc715418b8372062a101cd211b0207ce0dc84ff03172c7491c8c1a82db041c08c8499059a0b3c7768fbf1fae3c9c0bf802f060204fc6b98453044e2da208cc2d105a60034194828b02123924707810f02d90426006816d0a4a148c0848c23205630a2084c517011a0a62083c2cd05a20b4c083811902120ca4144828b063e062c35e8e1b1e66394c08982291395062e2fe8fef1e4e392470782291231042616682d105a6041c08c8a4303160c7c13f81f31fde3c9c70786bb04523fc4084846503ff04fc18041f3863e1d3c35e86d120023ccc2328229060204fc084418b8952108425e8b6a82330b4c52186c902320a04142831f0bde0d9208cc2d30d920b443598e4b059a3ca402e862505520a2418f8229244e07ca083c2d314860b3416882a90232062c7928feb1c8e01740ff862708ca041c144828b1dd6383401c8603038707e43f885ff289a085a083c1070bde0c9a0c5c6b71ca2062c14281070bde385a0c5c28905163bd470b80390c0613643ea81f882330b3416882d3059e3fa47278fdb1fea1b047fc846502320ca41458e15022605b60468a0082333fd47f48a43023212a42f784210d0e12f47f18e1509ae308a08cc6c11ff2119418081df027e08cc2298b6882130c7c14085fd021235cc0b68fef04ea3922084c5fd05021af43a98d8100b204641b6410785020c82055c10701561cd2081c7a1148900be01781090326001493481790316002c081800b00ca08843d081d31559040e5458102821300141288774805f00149348049031600bc0058065001a16140e18b5f1866282c1018b6f0212190441b8c4b0b89070e3d382f4831700341f7802f001a080c0e1818b000a49a4017800b001a08ec385911124461c341288b5127fe1cfc11f825d0bc61b9c272852717a6475435482530aba06941e282cd04a9094e14380888477001493484e3001a001411d82070b8a13ac2e190230386062c934800b00ca007c0bc83ad09620cc4045839500ae03fc1b18566847700143ba800d03860a840eb818b021200140058065001a408c0c28aef23f5070e002802f001a124c0c9823b04a2) (ReplayFast.packedGroup 6 0x3b47218dfb011e042c0318f19018e3f34037807b007501be000800900820a8408580ed1c8637ec0478007028a3efc0318f19018e3f3416980031f8a0174770806f0d5e01ee03d86d11fa101ee000800900820a84169800701da390c232878b065e3ebc163810880df178c2eb81e50072023c08584fd0296145400690d70fe21f64a1480da80c700040a2800300f5001e0018fc500823b8400082350452359405b8f18800733dc00180e10bae001c78c821d043e01bc252858f0c95001e0768e43000e359402c800301c2183c7dc84690c1a3f3c2fb85d9001237ec0208ee100720764150808f044e018c3f987bb236a4adca58815306ae095c742801302e9018e0768e43001237ec0208ee10072000c07085f70c1e3ee40038d65044e018c7df87ff25823f3429780c280c7135c3e89484800f018c0038fcc80c703b472180010006018c78c805d028a3efc070860f1f7200246fd80411dc200e4150810b018610bc27e80af058e3ebc818864a815f135c04780dd0fb61f4c057800b065d001e00180e10c1e3ee40048dfb000205147df84d700c63c6418c80ed1c861a4c16484ff17f24f443254003801237ec0208ee1054203b4721808f0002042c154832905a60b3c1668fcd1f5e3c64313805d01de35940a28fbf0372031c27f800703d61f7400187bf042e0e1c7cf837300ed03be0768e43001201041508001059a3c6402e82cf1f5e0b4c7e682a91dc237ec047810b0053089c01492c681c303b4721800121023c6402e80091bf6023c08580e11aca05147df90751f9a189c16484ff01ba1b043ee8fd10f7e11942a0821681c303b4721800121023c6402e80411dc200246fd808f0216089c83a8fcd05924b0440287cf0fbe244c06c81b903a23ebc22f8b58818f01741649038816f051403dc929148501060048dfb008201de0d78e8480830104006877a808300246fd81af044100de1b8856a801300040768e43021604fc0a18d651f7e01640cf800912f60a547e28037008208bc1978f1906e20b3420882d91eaa3d2c74a8fcc8083000409f8d65001200dc020803306f63a12020c001028604fc6b2800912f63f1414a819f01da390c02c810b00f61f242ff832f055221e452182d91e3100de2f782948013000409f8d651dc200d40a18fbf01da390c0858037055201040048f1900ee3d542ab82cf1f9a3ebc27f92c1037220143ef800680ef000409f8d65006a01040048f190552067c0768e4300b2050c7df810b012601dc7d782dd20723f3203bc093006a016415281b90b9203643ee905b0f7e07dc1078357289900260008329055203b4721813f1aca01640a18fbf0216078c166841105b23d547d78fcd012606e427f864501b23d2c3ee82050f9a002403b851907d20d84580404180020ca40cf81431f7e04fc6b280ed1c86089c78c82cd08220b647aa8fcd0c8a3d2c10283ae806f3b840cf8001027e35940768e43065e0a2c7aa8041006e07f2020c2c5057a0b047e68f19143e3eba01bccf7044e08d478c8fc525a2192c978858f0471006e3628fbe800300041b5801b1e3200dc6b28f8300023f343628fbf02820d6c0208296806f03b472180371f0600047e682b904561b0c7e88005039e0eaa00dc03701da390c7c180011f9a0ae4317821f21024b5433e801b0bb2359477080f504ae08c41d5403780023f347c181d501da390c01b8ee101ea0d6c36286c306d63efc7e88141000a359411880b71e320b847d7845703722bec3e19181029902de01b8ee106b600047e68f830d8a3efc0a08d65006a08c4085823c806f03b4000803705f201067c180011f9a1b141b58fbf00964eb4020404b886e0a3a020c0ed028d00de000867d06d500060008f19008219f47e2804100023c647c1804b052e04dc02080011e32012c14b804d01da390c7c181d51aca08dc01b82ef1f5e053422b81b90da63f440028afa806f3e0c02080011e32012c7aa8d6501da053c05b8297009a030c01b80fb1f7100de7c1804100023c640258f551aca03b40a780b70c661ab432780c3046e390c02c829701260ab4085803700f61f2444585cd048102de11b80ed1c86016404982ad021613f4296852901ba41543ee8fb90f9a00dc870404b8c660b9425686e525aa4f12020c0011e3218cc7c181d501da390c07a835b036a0b9404c87a9068202dc12d800d038601040bf8223087a3eba020c0011e3203d425680ed0a5e053a000cf8301da390c000804b018e3b8407a835b0176038447a8035008235949558fb881c3116c22b8fd11f5e0ba41c440c7862a0002025c0011f06012c11582251aca1134770404b80023e0c0768e43018e359422680f506b606d4025842b0282445417481391f5e001422b81b915f5031e000862901da390c7c182b300ba042c038814f028e21947dc803701c201dc0c88e85086e3b8407a81b50096182421583b305d23ebc22b81b9018e1fc40fb8357051a251c35440c78fb220f406340e1800203b403881470c52390c7c182b300ba042c3e487d9107a10dc07a81b5009610ac1d982e91f5e115c0dc80c7884603843bb84fd0d5100060768e431f060acc7e2835d100a042c0638f55045a18941fd829701ea17fc40b87cf01de05046b28119064a07440004119828235940268f831f8a08b408583071f72187407d40ef82323e0a063cf831f8a)) (q (ReplayFast.packedGroup 6 0x6c7c1812b0052001c6b2801b1f060024000800502563f4400585fa800f067c016805f0036001c14b86930a420daa016c01b000e0a5c67b80711c863e0c7aa82af0caa002434980010416189c17c80331da9001e00d8f83000600b41478dfb000e390c088802880670c3c4e4402d80363e0c0148127023637ec2b08e428053002400088388037006c6b2819f0012000c0008301052a37ec0908838803700240018001008e067c0168dfb0036390c08788388037141c04690f905f5002600d8029033e00040048e43000600b46fd810f0063023400740298036000c020802905123d52014c003003600247218029008235946fd8031021a016404982c521b6203440887cd0fbe03640e480788053000414a80390601006e0048e43000600047c1801b0052359402c8117046e08ec0408fc5051e0a8c30893b31eaa0dc474281dd0126436c7cf8033007500a6001801b009a3e0c0048e4303c21a4c00086e301163c641168fc5009612d40418fbf0936047a00dc0031bf6006c9d980768037000c349861106d5002600180091aca00a400d8f83041a0a5a00dc0030012359401480370b320004001819f0602359486c8f1900b6006c6fd85e3007a0aa416882db1eaa3ebc32a8091048220343df8217070a0e1c7cf8371244a523201ec5e1000618446b290d91e32016c6fd8031009e3d5432a8091057e011401e404f8b220a22022c001215d00f62f1861127663a1486c8f1903b600f41b8948d005e00541a18352807b3d547cf83cd1e96055412289430f8100de0048d65000600a46fd803100023f141178f1905ae0ddc5e182ed006e3d542eb8faf1f3e0f347a581dd0caa02449d982c313e209144a18e8500e600ee37b880c8053000401d8f83052a00a4180403b809a02540008cf7046e08ac7e28f190c22411c03492e10cce18bc9d983a1073e058432484a3093e27a4060402d833e07fc14a40078002001a004c0010006001e023938480073b840018007001200b46b2805f00760d6c02282a0807733dc2908fc5045201c2016c2350462089c01d400980120d6c07a8f8303aa001c001800119ee019c01e8f19009e00b43338d6507d204ac058404f881614241a8804f244100f6033803d00120d6c001805d1aca01844c8405d80120d6c7c180071dc20b54862805c80c3002401e8067000607547c1835b00c23ebc07a800719ee20cc284804e80c30fe422b80611aca00b4910899080cf00f4004835b01ea3e0c0ea800305520b8c17382471e323ebc22b80611aca00b491080011f06115c033800d1095019e00683251376286440d840f0f7e0842030c12b025d00f603d80098012094401e401b8c4e188c00d404f813a06f41e380a4807b0034004803580020cd2004cee1055200246b2800305ae3c6496387ff0fe600d4000800705a20a8402e803d1f7218240fb8357005e130201ec4ed009e17a2004c19f000e000c770800113ae0c04742803d066a0b5c1688f191eaa0dfc9d687f121ae3f12003c0030d2600246b28d3f14863b844eb8e85007a00040cf830119ee001c7dc8609008a0a840218061212a3f3c15d8476808b067c00082d1066900ee7c1801b9f8a436478c4009a022002400d8f8300063b8486c8f19044e011401d8f54808b089c006803506fe1fc40f88357076100ee0068fbf00020a2c6fd81251071002600d8f8300061a4c000800905a2019c180400980020a840048300800700ec7c1801b1c8600ec0228d651dc2000c07a806f007601ee7c180010d86146c0028fd080df3e0c08b823100b20ae4349805d0fe21fcc2ff88190b7a0c9478c836b1f06115c2ce8fae80bb20940fa8fc510ca3ee2022c03b1f06006c0018043007603d404c8f831c863b8400080451e32017411285bd0ffe1fcc03781f516423ee2037c03b0002059a022c00300761a4c2a5836a8077000c7218ee119ee00ec6b2804105163d5486d880d0f7e01147df806f00e3021c78c406fa582018e11493ad1f89011601d8d650006010414586bd1f8a067c021800119ee0cd402292db26be129c0c540458d26000467b82ff0b2e52cc325839d220d0106000819f060100ee0018e431dc20004038803906020a2c7aa8093058a436c406881120b61f7c4128fc5007607d47dc88651f7e13fc2a9403b85163d5486d880d20b620947e28071007200d41138f190c5e00ec0fc8607212a3f3a01dc2271e3218bc4b28f5519ee0d5c1d483a107360e547a586451b8a3efa01ccd6500530004004c46500e9000e7218ee11bf60d6c1508003001235940cf8001066a0164086808f05520b3c1668faf00523c62004d3ad05420d6c77080011f8a002411480391e310026150835b0002002401cc2cd033e0cd2004cee11f8a17f46fd803906b6000478c92c113ee1ffc1ab87f30376435a001c6931486000c6b280011c8637ec7df8113010213fc0f28039011e0764349854f1e32017416480dd0fba214c1cb80071f7213ec26b8a3708f2126c0b280451d09001e257864a8007390c7df84ff1bf6044c04786930d7a3f140018e431bf63efc08980011f7213ec51884d7205228da001cfbf0c1e001c1138002800f390c0638003a1023c62000c03b1aca03b47218059000e000c7e280091bf601047708039021620ec01d8d6501de0944000403b800205147df800700063f1400480410542) (ReplayFast.packedGroup 6 0x31cc9fa91a2805700144fd4029800a5112010c4410f5e0864a3d86130041009e002869a80470014046802313a2074c002808d14d5008e002808d0c9a2e1a009c043008e0d6a008c00513c1003600283a68017099c002c00500160192002c005005a00ac01882d105a60b3422f82a903ca0044006802f00164cec2b380230066081c1c084d32046170c2e2808b1f4a13ac07f80d30e0a19fc0094023805600b4011824f0062117c168933b001600340c981f303da1c9c0144023805600c422f802d05a24cec2b382d3059a0044006802321ca17d40f98075218200a407f8105004d008e016800d081200ac018845f05a24cec017856724d20e9400582d3059a0aa40088033040e0e0428184d30046028494687890b86171407f904f09d6080401a80d31382040a019c1d70e0a079c38081de806300ac016801108ce10cc170856722365152015c02d00220034015829303e601d41988680805700ac0168011001a00c4198806b08ce07340514031801600ac008800d0e0a075a015c00d005a00ac236803119c6164a018c00d0dba00b2014c011001a075c03a8028805b004401682070012064c01880ac805b00cc00882a1005a0032019c011001a092c018c00b0e0900b600480c4805305f469c40279a6a1ad469b4017881a140431b8100802300a40138005001a1034008800b0ada012400b82070c2e160c81184b30b9e125402a85df08be0f34382826b05060ed41368c9d02f5005e0148027000a003400b800b00221c12014c00d0c6e009c206856d005a14040cb845f009200a40028011030a070499d8739067d00b60088a7a8053009c006840d00520dc40174029866e13e2013c7a3000a00342e6861b086e25e400880750b2a408c045813280431d24010401d803a000473482651cdd009601282611ab10096137827b1a8d00760c7836e80370dd46ac401782c609c200ace3d04de38ca009c0f900261bf43b7401381f2038c3b840098012004c002801d0522408c0c983c100ea06aa004c013000a0074044800907ca4222004c01d00260014044902307ca4ffc14e800503f61c040138253001200ec99d92928027009400980b30172006c27884e909de00b43b4876d0072007499080170b82413c018803307060d0c0d380c907260eba009c01b005a1da43b680250072007401490f9007a0104009801528f6057440f932f213a014c0d383830786086c0fd4041807a007400d802d0ed2010406f801b005a1db49904041803a00f487c801b005a009433f848b103e1ebc0ae403d875e00e421c829d004a151c00e8027003600b43b6853328f61f0c6e986bd02e20b740fd8641007900ee39b826904da1caa018c15902be0e0a016d1ed004b006c33f8039003a00c4016803b053a022401483330082099c39e82030622009445840418062171201dc0310486006a016c031005a171201ac73f0ed63a8a016c0312046006c33f801d005a13bc199808904ce0cec3d689668063007401a801d0076007400d87690a36157c0198031013617741808e070d2e097c104403b86020a72018c30107b9006e07a8031003500de19787c3075d006e00d808d003a00dc00790f9122100de326864b06060cf200dc21901ea0a8487c8037017204d40a19413111221cc2ba803b037e006c73d89e8807b22b41ff8322807300bc1d84037803a0c0407a4035860200b614e84ef01e900a603e87e704da196200ec0290f5e0072014c3ed054202ec00689e1001a0ebc1f682a1017603d419a802d017a00d401490f906c243bc265864b006e023416f82491a8900d600683af031a0fb415080bb005a02f49c281c4803b00342dd826707da1dd4150824d0ea2134c1f6801d005a1dc42d0877501e216ec15080bd016a02ec07a800d20d6408c8b2922f0cf600f40e39149001200e41e58d271b0a35a401a8d38807b003416585e7011a40ec12480391fa63bfc80080351d3d00e67ad80391ee900ee16e86ae80733afc7368f631ee6181430086510ced00b601683ed054202ec07a800d0072111419a4039801a0eba01bc08d170d00d64af8604803b00d41f682a1003a42da01ac01d07da0a8405e817717e213b4348402d801a43e41f682a1017600b2019c691284100c610c8028803b0fb407a821900520fb415080f50176007400690f9005b0234488800e803b00749539231254e0b6c9104029a1f2149c264933127f2027c16f92be80370a8405d8533067a03f435e86fa8007068421f911313ca4cf4079857b033900060008003033e00c2003c0050f6d000e0038f830052000c021801b000200b472192610a624522016c00702363e0a001c01b000e3e0c0018fcd1bf60a5c0888b151c8500a60958d648037001c2e58f82800f067c003400985be52fa003c00700123592003c007024237ea004c0091c86000c7e68569000e37ec0948fbe8013001c0878dfa800f000418080071e32000c7e680091aca006c7df811d1c860b7c01a401b852a3b840018fcd0aae3d54000801b1c8600a41b38b211f72018c2874029896a12ac7e285111f71006e02f82df0a1a48c2004c2951dc2001c78c80031f9a0004113812d022a3efc72182df0a1a26c45e38fb909a61a82003c0031f9a00040cf80508007001c7df8d310082001c7df80031bf604a400680288007001c7df8003052a34c2003c0071aca))) (q (q (ReplayFast.packedGroup 6 0x6e00a84fd00220aa40468023003608643d791090cd61a6428f830d0c821b644498861269200b4034401b8046005427e82a900e6002c186864100fe034405840158056005200bc1d301610056017800f0027074c043401180221e640474011805e003c0e9802f001e004c038802700060234008804900521ebc10c80870b7e19ac4a480528023004401780270b1e003c2e0808d0a6214ac04380eb00a5004e017800f03a600bc007802721f2023404389592206014a008c0270c9a023402581d3001d00268af80af20f9000e0308015000600241ad80110c3a173a008c00300c200241ad8015002600448a687730c3612ca008c01500c2000c004835b0b9e000c0308009052e0d6c00a802f0c361dcc0f4801121260d9a008c02f00060184004835b002e02aa004c0090132005401785dc8013000c03080f5002a00bc4be840d00ea14040ab93ed013e00742a48784800700440018009002a018400d87690aba02e40e6401b805e005400180110cba09642e1858f06cd00460048061053a185c2e780148007005405c874300360184004802f001e0a7432e800301ca00ac72d86150c264c84013861900b9000e3a1800900c202ec04a802f0006004200dc00900c20054226829d0cba182c0158e5a8013005401786e9001202b200ac027016a018400a835b053a197400d8e5b0c1600c404a401b817601840178355001d0056017800f063a006c00a8061017621ba00dc08f0f5e006c00a80612552098c30b8e5b0cb6009401f81a1005e003c18e806d04fa139c01380a51ab614ac0de8121030237241db845300cd00fe0178010804b006c00a8061255201b413e802f11f2003a00dc01500c20a5c012809d03d21dcc20b806d003600bc0078075024206c46ce4025802a00bc007806111690056047802f002a025c01f8026802b02f4030806d004a00bc007812b017a01840368025009a00bc0078115084a005205ec02f0f4502b601780c4801325e40044031815a00c205dc531004d01762918525011a017200dc01b06ea0de205cc6170b9d01c6058808d00e102de2958026816b00ac32680c4816702cc00740b1805e003a036c06d00c300bc03040a388fe009a039c08d00e501b6017806c8143072401b406d801e028403686e1016101b601380b1014601b429880c4814701b4050800e80db0004059806d014605b4058843701e902c601380b50a6a02c205ac151016102ce29a80268163003c059812b0162003a059c31d1aa502c60908dde815f0df407440a5828e0292056c2f105c6029645a800e8147028c36786b71f09028e0518f7e8083023402040a38d723f02050c0a10145013e028866f009d028e7bf812d1aa50286098812b1ac1027e7be82f71f21025614e81cd0349003e046800e8127190401140918f5e023e88d80268117440c01340898b1e009a043c08d00a100160028688810700140834081800a048a03ec0050555003e002800e80f700143424079800a1a2a03bc005108d01d6002851a80e700142504071800a2152037c005083901ae00281b680d300140664067800a125a032c005019d018e0028faa80c30014180405f800a242202ec00518e9016e0028c1880b3001459c4055800a306a029c005159d01460028acc809f0014569404b800a2ac2024c00515a9011e0028abe808b00146054043800a2a82020c00517d500f60028a8e807700145974039800a2c4a01bc005163900d60028a5280670014610403190f6008a017c64d004d00b68fa8026805743e4013c08d004d00a63d785ba804f0014565800500562334014802f18e200c463581c9166e4cbc013802d18de14f4934879922b61c946398c6318a100b600281c9166e00bc2a28169006631cc016869c806700140b48539006231ac01588cd03922cdc9978027098e16dc0178c7120e621a42668c510dbe248461d8799234d00b60028029082a106c0164031800a277c002802b119a14cc0178c7123da504c26f879918de1df45d98c50805f001401588cd00520aa401887990f5e31cc38a858903922cdc9978027006631bc2d7816902d6305c01a8c6b01ce002401b84730a9a21a43f0932b005e30ea01bc533029217b201ac005006631bc0b485af0a7200c43d78029055200ac4668c730f321c540e48b37265e1abc013858912ce147c38984c718a21b7c61d841b0306035449d9155118a231c06586ed10ba21d4416932920422d84398838d0afe18ec19c848f06bd00ce002802b119a00a401887af18e61e6438a81c9166e4cbc013941318d61c4c62887430dbe068461d8e3f0836060c06a84d1118e35e41ea4031800a00c49348c6e8063001401887430ede1bb443b88690fc2277c002802912421b7c63980d5187500c6002802b119a31440cc81c924d247b42e28b3718de31ac0c3852f02d2009c2618c73297a51ec61d86ed0e2e4fd4530402f800a2b8438a8c71232610ec628402d98a21b7c61d402b800a27d2014c00513f600140168be900522cdc88a932f267231440138c73033200ac8f6926918d6061c261402d800a31c43d3800517d200144fd800500522cdc6389115265e314441f8027033200ac67d91ed13ce31aa015c00500522cdc565802b222a1f0c9978c511876009c0cc802d18de162ca098c6b0b66130c639844b065a00dc194402d800a1e645d98c710f5e) (ReplayFast.packedGroup 5 0xf40138034801b002c2c5853d246e0122000c01300e219bc01d800d001600440018007011a00041f98065054e0154042915b088201e2009c003011a016c03d807d007601c4379806b0026005461a88b910ea005a009c0410006002c008844101090006005858b000600049ba8c0127da0564924400d801602dc348400b800602340c3800b001a1c2402d866f002600cc3a88003011a018c2c280930061004e0038003001a0a9c008800b0ea2023402d801300ca091ca568025006d004e337808d00061c2400382a70ea200ec03e800100c61c2c00987fd0089004e001819b088e024c8638fc8801b002c3a8803b0006023403180230f09002e001800b00fa0244038400b80e2000c00580050161002e0d9800b0f0a1bd4026802280170f7c00a87850dda004400180130042007400d876d053605e457686ab1cfe002c831800c804300e498540138dda00e40b78003003e001c04681791b56002c010875b002500be013802e80731e64011d0cd2066228c00bd3f30045000e00b80b10006023401ac1cb006900be0e58058804b072c05840138072072401e4003800602c2008c02b009600bc023400380560044001802f004a1b6c0538070802300ac009803f0b66004201fc04f01121e1401f8007011a074c01e805f1571013e2d785450056001c04681d3007a01440298011267216349b68077009e0002008c0a9011a001c0e9803d00160042029c02b011a074c02880a9000e00f42d7804d00a60174008c011035a0664218805680bb0234003803d28f6163403880770329014e026808d03a600ac0288007007a16bc29c81b103520044a3d87970b1a01c402989e7002900460e98011011a001c01e80890b8202dc02984c3068a015e00a802700e10136005947b0075012e00183f500e10106003804080771e9c03840158112005401d404981364b0a00cc7af07d60062023c025000100fe91b8173115e496c0518056802b074c00a403b81661702007c329001d00c63cd8728805f000c040401980060062016c003060900a635280f6804f000c241402580060ff200ec0030809006e0018668802b02340234011811a0122003c007011a022c00b8052800f005400d801100e213f4154807300161abc003851f12b202cc7f94011803601c400a84fd00220aa400e8027005e163c00780250f322562012c18d0e424df486985a10b52198200ec027002a0074007808d003601c426981cb00de281200ec01b00e2005400e91f50f3219bc3e3830d0045007629a80110e42006c038801509a613f4154808d01ae47d43cc851f0e4a00ec9f1806f087a030c8f08fd705820b1c7b284ad1e4d)) (q (ReplayFast.packedGroup 3 0x16c02080b1000e0f7c0178014800f0014020800f000601f2002c0030002001c0468013054e010c0028015004e0282002c0050006004c00382a7001e0234019800b0b660042002c00b0b16001491b80030026023400382a7001e00cc2d9801f00024b0c00681890e861d0439f93d3002a02fc0cc84c300520152002c003002600140018013000e0a9c007808d0066002c2d98009002a00460cc84c30d22020c02a400f8002002c001801f0f5e006410c86a30059002600087430016162c0088003003e003c123829d24b600248518cdd02ea056c0d140138162002c00180010b16347c03e83df002a074c0008007011a) (ReplayFast.packedGroup 0 0x56000c0468001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28606 : (runProg 6 (evenMask 217) (s28606,get4 s28606 0) p28606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h36 h56 h60 h76 h78 h84 h92 h94 h110 h112 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28606 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,Z7850,(R u1 Z3 1)⟩,⟨(R Z930 u84 84),Z4828,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1576,Z5566,Z1576,Z1576⟩,⟨(R u49 Z2528 49),(R Z7008 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z174,Z3756,Z174,Z174⟩,⟨Z1113,(R Z4959 u76 76),Z1113,Z1113⟩,⟨Z1774,(R Z5790 u36 36),Z1774,Z1774⟩,⟨Z2778,(R Z7257 u94 94),Z2778,Z2778⟩⟩,⟨⟨Z348,(R Z4056 u76 76),Z348,Z348⟩,⟨Z1201,(R Z5201 u84 84),Z1201,Z1201⟩,⟨Z2017,Z6646,Z2017,Z2017⟩,⟨Z2990,Z7489,Z2990,Z2990⟩⟩,⟨⟨(R u43 Z519 43),(R Z4620 u36 36),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1353,(R Z5367 u84 84),Z1353,Z1353⟩,⟨(R (R u107 Z2241 107) u111 111),Z6878,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3236,(R Z7655 u94 94),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3557,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z986 u84 84),Z4857,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1593,Z5616,Z1593,Z1593⟩,⟨Z2575,Z7036,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z237 65),Z3858,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1144,(R Z4981 u76 76),Z1144,Z1144⟩,⟨Z1867,Z6022,Z1867,Z1867⟩,⟨Z2830,Z7292,Z2830,Z2830⟩⟩,⟨⟨(R u16 Z364 16),Z4212,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u56 Z1220 56),Z5241,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2053,Z6744,Z2053,Z2053⟩,⟨(R u107 Z3044 107),Z7543,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4741 u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1395 92),(R Z5396 u84 84),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2323 109),Z6910,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 (R u56 Z3269 56) 60),(R Z7702 u94 94),(R u60 (R u56 Z3269 56) 60),(R u60 (R u56 Z3269 56) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3609,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1065,Z4892,Z1065,Z1065⟩,⟨Z1613,(R Z5673 u36 36),Z1613,Z1613⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7139 u94 94),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z295 u78 78),Z3880,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1162,(R (R Z5003 u36 36) u76 76),Z1162,Z1162⟩,⟨Z1888,Z6214,Z1888,Z1888⟩,⟨(R u56 Z2848 56),(R Z7425 u94 94),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z392,Z4378,Z392,Z392⟩,⟨Z1279,(R Z5279 u36 36),Z1279,Z1279⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6801,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3139 109),Z7574,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4778,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1491,(R Z5480 u36 36),Z1491,Z1491⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z6945,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,⟨Z3325,(R Z7784 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1097,(R (R Z4937 u76 76) u84 84),Z1097,Z1097⟩,⟨(R u92 Z1658 92),Z5731,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2719 113),Z7201,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z325,Z4002,Z325,Z325⟩,⟨Z1185,(R Z5030 u76 76),Z1185,Z1185⟩,⟨Z1967,Z6434,Z1967,Z1967⟩,⟨(R u49 Z2902 49),(R Z7457 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z455,Z4548,Z455,Z455⟩,⟨Z1316,(R Z5334 u84 84),Z1316,Z1316⟩,⟨(R u43 Z2214 43),(R Z6850 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3182,Z7609,Z3182,Z3182⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4803,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1526,Z5531,Z1526,Z1526⟩,⟨(R u113 Z2511 113),Z6974,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3437,Z7817,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,Z4832,Z934,Z934⟩,⟨Z1581,Z5586,Z1581,Z1581⟩,⟨(R u49 Z2532 49),Z7018,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3774,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1122,(R Z4966 u76 76),Z1122,Z1122⟩,⟨Z1780,(R Z5800 u36 36),Z1780,Z1780⟩,⟨(R Z2782 u120 120),(R Z7263 u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z352,(R Z4082 u76 76),Z352,Z352⟩,⟨Z1206,(R Z5213 u36 36),Z1206,Z1206⟩,⟨Z2026,Z6705,Z2026,Z2026⟩,⟨(R Z2994 u124 124),Z7496,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u107 Z554 107),Z4668,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1381 u28 28),(R Z5374 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6886,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3244,(R Z7659 u94 94),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,Z4861,Z993,Z993⟩,⟨Z1601,Z5625,Z1601,Z1601⟩,⟨(R u113 Z2602 113),(R Z7073 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3862,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1148,(R Z4985 u76 76),Z1148,Z1148⟩,⟨Z1875,Z6054,Z1875,Z1875⟩,⟨(R Z2834 u120 120),Z7406,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u16 Z368 16),Z4224,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1230,Z5252,Z1230,Z1230⟩,⟨Z2079,Z6779,Z2079,Z2079⟩,⟨(R u60 Z3073 60),Z7554,(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨(R u16 (R u14 Z672 14) 16),(R Z4745 u76 76),(R u16 (R u14 Z672 14) 16),(R u16 (R u14 Z672 14) 16)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R Z5407 u84 84),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨(R u109 Z2327 109),Z6915,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u60 Z3277 60),Z7728,(R u60 Z3277 60),(R u60 Z3277 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,(R Z4922 u76 76),Z1072,Z1072⟩,⟨Z1617,Z5686,Z1617,Z1617⟩,⟨(R (R Z2678 u84 84) u124 124),Z7159,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z299 u78 78),Z3884,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1167,(R Z5011 u76 76),Z1167,Z1167⟩,⟨(R u109 Z1918 109),Z6302,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2852 56),Z7429,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4420,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1292,Z5291,Z1292,Z1292⟩,⟨Z2175,(R Z6809 u94 94),Z2175,Z2175⟩,⟨(R u109 Z3147 109),Z7583,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4785 u84 84),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1509,Z5487,Z1509,Z1509⟩,⟨(R u49 Z2490 49),Z6959,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3351,(R Z7789 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1101,(R (R Z4941 u76 76) u84 84),Z1101,Z1101⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5752,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2731,(R Z7218 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z332,Z4011,Z332,Z332⟩,⟨Z1189,(R Z5040 u76 76),Z1189,Z1189⟩,⟨Z1979,Z6466,Z1979,Z1979⟩,⟨(R u113 Z2937 113),Z7464,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4556 u36 36),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1326,(R Z5342 u84 84),Z1326,Z1326⟩,⟨(R u43 Z2223 43),(R Z6855 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3186,Z7624,Z3186,Z3186⟩⟩,⟨⟨Z883,Z4811,Z883,Z883⟩,⟨(R u14 Z1531 14),(R Z5542 u36 36),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u113 Z2515 113),Z6978,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3458,Z7833,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,Z4839,Z958,Z958⟩,⟨Z1585,Z5600,Z1585,Z1585⟩,⟨(R u113 Z2552 113),Z7024,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1128,(R (R Z4970 u36 36) u76 76),Z1128,Z1128⟩,⟨(R Z1807 u36 36),(R Z5816 u36 36),(R Z1807 u36 36),(R Z1807 u36 36)⟩,⟨(R Z2786 u120 120),Z7280,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z356,(R Z4096 u76 76),Z356,Z356⟩,⟨(R u56 Z1210 56),Z5222,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2041,Z6719,Z2041,Z2041⟩,⟨(R Z2998 u124 124),(R Z7531 u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4732,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1385 u28 28),(R Z5381 u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2299 45),Z6896,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3260 u111 111),Z7669,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,(R Z4868 u36 36),Z1001,Z1001⟩,⟨Z1605,Z5641,Z1605,Z1605⟩,⟨(R u113 Z2613 113),Z7091,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z276,Z3868,Z276,Z276⟩,⟨Z1153,(R Z4992 u76 76),Z1153,Z1153⟩,⟨Z1880,Z6102,Z1880,Z1880⟩,⟨(R Z2838 u120 120),Z7412,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 Z373 16),Z4248,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5259 u36 36),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u112 Z2086 112),Z6787,(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨(R u60 (R Z3077 u28 28) 60),Z7560,(R u60 (R Z3077 u28 28) 60),(R u60 (R Z3077 u28 28) 60)⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z4769,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R (R u92 (R (R Z1465 u76 76) u84 84) 92) u124 124),Z5441,(R (R u92 (R (R Z1465 u76 76) u84 84) 92) u124 124),(R (R u92 (R (R Z1465 u76 76) u84 84) 92) u124 124)⟩,⟨(R u45 Z2337 45),Z6935,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3294,(R Z7773 u94 94),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1083,(R Z4926 u76 76),Z1083,Z1083⟩,⟨Z1625,(R Z5708 u36 36),Z1625,Z1625⟩,⟨(R u49 Z2682 49),Z7164,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z310,(R Z3975 u76 76),Z310,Z310⟩,⟨Z1177,(R Z5015 u76 76),Z1177,Z1177⟩,⟨Z1939,Z6394,Z1939,Z1939⟩,⟨(R u56 Z2857 56),Z7433,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R Z405 u80 80),Z4462,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1304,(R (R Z5318 u36 36) u84 84),Z1304,Z1304⟩,⟨Z2201,Z6817,Z2201,Z2201⟩,⟨Z3158,(R Z7599 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z783 16),(R Z4789 u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1515 u94 94),Z5511,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2495 49),Z6964,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3359,(R Z7793 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨Z1105,(R (R Z4946 u76 76) u84 84),Z1105,Z1105⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5759 u36 36),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u56 Z2749 56),Z7230,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z336,Z4020,Z336,Z336⟩,⟨Z1193,(R Z5056 u76 76),Z1193,Z1193⟩,⟨Z1988,(R Z6570 u94 94),Z1988,Z1988⟩,⟨(R u60 Z2958 60),Z7478,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z495,Z4568,Z495,Z495⟩,⟨(R u92 Z1335 92),(R Z5351 u84 84),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2228 107),Z6869,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3208 u94 94) u110 110),Z7628,(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨Z904,Z4815,Z904,Z904⟩,⟨Z1537,(R Z5551 u36 36),Z1537,Z1537⟩,⟨(R u113 Z2519 113),(R Z6983 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3488,Z7839,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z981,Z4849,Z981,Z981⟩,⟨Z1589,Z5609,Z1589,Z1589⟩,⟨(R u113 Z2556 113),Z7030,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1137,(R Z4977 u76 76),Z1137,Z1137⟩,⟨(R u107 Z1827 107),Z5862,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2797 56),Z7287,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z360,(R Z4118 u76 76),Z360,Z360⟩,⟨Z1215,Z5234,Z1215,Z1215⟩,⟨(R Z2047 u111 111),Z6730,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u43 Z3018 43),(R Z7535 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z4737 u76 76),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u92 Z1390 92),(R (R Z5388 u36 36) u84 84),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2310 45),Z6903,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3264,Z7683,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,Z4881,Z1042,Z1042⟩,⟨Z1609,Z5662,Z1609,Z1609⟩,⟨Z2626,(R Z7109 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z286,Z3876,Z286,Z286⟩,⟨Z1158,(R Z4996 u76 76),Z1158,Z1158⟩,⟨Z1884,Z6182,Z1884,Z1884⟩,⟨(R u56 Z2844 56),Z7418,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z385,(R (R Z4280 u36 36) u84 84),Z385,Z385⟩,⟨Z1254,Z5269,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6792,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u45 Z3115 45),Z7570,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u16 Z732 16),Z4773,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1471,(R Z5473 u36 36),Z1471,Z1471⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6941,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3318,(R Z7778 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1093,(R Z4930 u76 76),Z1093,Z1093⟩,⟨(R u16 Z1639 16),(R Z5719 u36 36),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2712 113),Z7190,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z321,(R Z3986 u84 84),Z321,Z321⟩,⟨Z1181,(R (R Z5022 u36 36) u76 76),Z1181,Z1181⟩,⟨Z1959,Z6418,Z1959,Z1959⟩,⟨(R u56 Z2863 56),(R Z7453 u94 94),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4512,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1312,(R Z5330 u84 84),Z1312,Z1312⟩,⟨Z2205,Z6825,Z2205,Z2205⟩,⟨Z3176,(R Z7603 u94 94),Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4797 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u14 Z1522 14),(R Z5523 u36 36),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u113 Z2507 113),Z6968,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3382,Z7805,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3724,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1109,(R Z4954 u76 76),Z1109,Z1109⟩,⟨Z1756,Z5773,Z1756,Z1756⟩,⟨Z2768,Z7237,Z2768,Z2768⟩⟩,⟨⟨Z343,Z4044,Z343,Z343⟩,⟨Z1197,(R Z5197 u84 84),Z1197,Z1197⟩,⟨(R Z1994 u110 110),(R Z6594 u94 94),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2971,Z7483,Z2971,Z2971⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4588,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1342,(R Z5362 u84 84),Z1342,Z1342⟩,⟨(R u107 Z2233 107),Z6873,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3220,(R Z7634 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z908,Z4820,Z908,Z908⟩,⟨Z1572,Z5559,Z1572,Z1572⟩,⟨(R u49 Z2524 49),(R Z7004 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,Z7845,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z7851,(R u1 Z5 1)⟩,⟨(R Z931 u84 84),(R Z4829 u36 36),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1577,Z5570,Z1577,Z1577⟩,⟨(R u49 Z2529 49),Z7011,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3763,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1114,(R Z4960 u76 76),Z1114,Z1114⟩,⟨Z1775,(R Z5794 u36 36),Z1775,Z1775⟩,⟨Z2779,(R Z7260 u94 94),Z2779,Z2779⟩⟩,⟨⟨Z349,(R Z4070 u76 76),Z349,Z349⟩,⟨Z1202,(R Z5202 u84 84),Z1202,Z1202⟩,⟨Z2018,Z6674,Z2018,Z2018⟩,⟨Z2991,Z7490,Z2991,Z2991⟩⟩,⟨⟨(R u43 Z522 43),Z4628,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1358 u94 94),(R Z5371 u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2242,Z6879,Z2242,Z2242⟩,⟨Z3238,(R Z7656 u94 94),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3559,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z988,Z4858,Z988,Z988⟩,⟨Z1596,(R Z5617 u36 36),Z1596,Z1596⟩,⟨(R u49 Z2576 49),Z7041,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1145 u94 94),(R (R Z4982 u36 36) u76 76),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1869,Z6034,Z1869,Z1869⟩,⟨Z2831,Z7399,Z2831,Z2831⟩⟩,⟨⟨Z365,Z4214,Z365,Z365⟩,⟨(R u56 Z1221 56),Z5245,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2059 56),(R Z6755 u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u107 Z3045 107),Z7545,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4742 u36 36) u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1412,(R Z5397 u84 84),Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z6912,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3271 60),(R Z7703 u94 94),(R u60 Z3271 60),(R u60 Z3271 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,Z4893,Z1067,Z1067⟩,⟨Z1614,(R Z5678 u36 36),Z1614,Z1614⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7141 u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z296,Z3881,Z296,Z296⟩,⟨Z1163,(R Z5005 u76 76),Z1163,Z1163⟩,⟨Z1889,Z6218,Z1889,Z1889⟩,⟨(R u56 Z2849 56),Z7426,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z395,Z4379,Z395,Z395⟩,⟨Z1281,(R Z5283 u36 36),Z1281,Z1281⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6802,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3141 109),Z7576,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4782,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1504,Z5481,Z1504,Z1504⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z6947,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,⟨Z3327,(R Z7786 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1098,(R (R Z4938 u76 76) u84 84),Z1098,Z1098⟩,⟨Z1660,Z5732,Z1660,Z1660⟩,⟨(R u113 Z2720 113),Z7203,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z328,Z4003,Z328,Z328⟩,⟨Z1186,(R Z5034 u76 76),Z1186,Z1186⟩,⟨Z1969,Z6438,Z1969,Z1969⟩,⟨(R u113 Z2921 113),(R Z7458 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,Z4550,Z459,Z459⟩,⟨Z1317,(R Z5338 u84 84),Z1317,Z1317⟩,⟨(R u43 Z2216 43),(R Z6851 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3183,Z7617,Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4804 u36 36),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u14 Z1527 14),(R Z5533 u36 36),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u113 Z2512 113),Z6975,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3452,Z7823,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z936,Z4836,Z936,Z936⟩,⟨Z1582,Z5588,Z1582,Z1582⟩,⟨(R u113 Z2549 113),Z7021,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3810,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1124,(R Z4967 u76 76),Z1124,Z1124⟩,⟨Z1781,(R Z5801 u36 36),Z1781,Z1781⟩,⟨(R Z2783 u120 120),(R Z7264 u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z353,(R Z4084 u76 76),Z353,Z353⟩,⟨Z1207,Z5216,Z1207,Z1207⟩,⟨Z2028,Z6713,Z2028,Z2028⟩,⟨(R Z2995 u124 124),(R Z7503 u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4672,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1382 u28 28),(R Z5375 u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6888,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3246,Z7662,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,Z4862,Z995,Z995⟩,⟨Z1602,Z5630,Z1602,Z1602⟩,⟨(R u113 Z2603 113),Z7078,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,Z3863,Z263,Z263⟩,⟨Z1149,(R Z4989 u76 76),Z1149,Z1149⟩,⟨Z1876,(R Z6066 u94 94),Z1876,Z1876⟩,⟨(R Z2835 u120 120),Z7408,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z370 16),Z4228,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1235,Z5256,Z1235,Z1235⟩,⟨(R u112 Z2080 112),Z6780,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u60 (R Z3074 u28 28) 60),Z7556,(R u60 (R Z3074 u28 28) 60),(R u60 (R Z3074 u28 28) 60)⟩⟩,⟨⟨(R u16 (R u14 Z673 14) 16),(R Z4749 u76 76),(R u16 (R u14 Z673 14) 16),(R u16 (R u14 Z673 14) 16)⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),(R Z5417 u84 84),(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6916,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R u56 Z3279 56),(R Z7769 u94 94),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z4923 u76 76),Z1076,Z1076⟩,⟨Z1618,Z5687,Z1618,Z1618⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7160,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨Z1168,(R (R Z5012 u36 36) u76 76),Z1168,Z1168⟩,⟨(R u109 Z1924 109),(R Z6314 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2853 56),Z7430,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z402,Z4426,Z402,Z402⟩,⟨Z1293,Z5301,Z1293,Z1293⟩,⟨Z2176,Z6812,Z2176,Z2176⟩,⟨(R u109 Z3150 109),Z7584,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4786 u84 84),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1510,Z5498,Z1510,Z1510⟩,⟨(R u49 Z2491 49),Z6960,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3352,(R Z7790 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1102,(R (R Z4942 u76 76) u84 84),Z1102,Z1102⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5753 u36 36),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2734,Z7223,Z2734,Z2734⟩⟩,⟨⟨Z333,Z4012,Z333,Z333⟩,⟨Z1190,(R Z5041 u76 76),Z1190,Z1190⟩,⟨Z1981,Z6478,Z1981,Z1981⟩,⟨Z2942,Z7474,Z2942,Z2942⟩⟩,⟨⟨Z475,Z4560,Z475,Z475⟩,⟨Z1327,(R (R Z5343 u36 36) u84 84),Z1327,Z1327⟩,⟨(R u43 Z2224 43),Z6857,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3189,Z7625,Z3189,Z3189⟩⟩,⟨⟨Z894,Z4812,Z894,Z894⟩,⟨Z1532,Z5543,Z1532,Z1532⟩,⟨(R u113 Z2516 113),Z6979,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3460,Z7834,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z959,Z4843,Z959,Z959⟩,⟨Z1586,Z5606,Z1586,Z1586⟩,⟨(R u113 Z2553 113),Z7026,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3826,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1131,(R Z4971 u76 76),Z1131,Z1131⟩,⟨(R u107 Z1815 107),Z5837,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2787,Z7284,Z2787,Z2787⟩⟩,⟨⟨Z357,(R Z4100 u76 76),Z357,Z357⟩,⟨(R u56 Z1211 56),Z5225,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z2043 u111 111),(R Z6722 u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2999,(R Z7532 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R Z589 u28 28),(R Z4734 u76 76),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1387 92),(R (R Z5382 u36 36) u84 84),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2300 45),Z6897,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3261 u111 111),Z7678,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,(R Z4870 u36 36),Z1002,Z1002⟩,⟨Z1606,Z5652,Z1606,Z1606⟩,⟨(R u113 Z2614 113),Z7095,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z277,Z3873,Z277,Z277⟩,⟨Z1154,(R (R Z4993 u36 36) u76 76),Z1154,Z1154⟩,⟨Z1881,Z6118,Z1881,Z1881⟩,⟨(R u56 Z2841 56),(R Z7414 u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z380,Z4252,Z380,Z380⟩,⟨(R Z1251 u120 120),Z5262,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u112 Z2090 112),Z6788,(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨(R u60 (R Z3078 u28 28) 60),Z7561,(R u60 (R Z3078 u28 28) 60),(R u60 (R Z3078 u28 28) 60)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4770,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1466,(R Z5445 u36 36),Z1466,Z1466⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6937 u94 94),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u112 Z3300 112),(R Z7774 u94 94),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1089,(R Z4927 u76 76),Z1089,Z1089⟩,⟨(R u16 Z1628 16),Z5710,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2688 49),Z7167,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z314,(R Z3976 u76 76),Z314,Z314⟩,⟨Z1178,(R Z5019 u76 76),Z1178,Z1178⟩,⟨Z1943,Z6402,Z1943,Z1943⟩,⟨(R u56 Z2858 56),(R Z7435 u94 94),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z406,Z4466,Z406,Z406⟩,⟨Z1305,(R Z5327 u84 84),Z1305,Z1305⟩,⟨(R Z2202 u110 110),(R Z6820 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3169,(R Z7600 u94 94),Z3169,Z3169⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (R Z4790 u36 36) u84 84),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R Z1516 u94 94),Z5515,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2499 49),Z6965,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3373,(R Z7795 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z147,Z3716,Z147,Z147⟩,⟨Z1106,(R (R Z4950 u76 76) u84 84),Z1106,Z1106⟩,⟨Z1731,(R Z5760 u36 36),Z1731,Z1731⟩,⟨(R u56 Z2750 56),Z7233,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z340,Z4023,Z340,Z340⟩,⟨Z1194,(R Z5194 u84 84),Z1194,Z1194⟩,⟨(R Z1990 u110 110),(R Z6574 u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u60 Z2959 60),Z7479,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z505,Z4582,Z505,Z505⟩,⟨(R u92 Z1336 92),(R Z5352 u84 84),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2229 107),Z6870,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7629,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z905,Z4816,Z905,Z905⟩,⟨(R u14 Z1538 14),(R Z5553 u36 36),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u113 Z2520 113),(R Z7001 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3489,Z7841,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3547,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z983 u84 84),(R Z4850 u36 36),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1590,Z5610,Z1590,Z1590⟩,⟨(R u113 Z2557 113),Z7031,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,(R Z4978 u76 76),Z1140,Z1140⟩,⟨(R u107 Z1828 107),Z5962,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2807,Z7288,Z2807,Z2807⟩⟩,⟨⟨(R u16 Z361 16),(R Z4119 u76 76),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u56 Z1216 56),Z5236,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2048 u111 111),Z6736,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u107 Z3037 107),(R Z7536 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4738 u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1391 92),(R (R Z5389 u36 36) u84 84),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2311 45),Z6904,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u60 Z3265 60),Z7684,(R u60 Z3265 60),(R u60 Z3265 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3598,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,Z4882,Z1044,Z1044⟩,⟨Z1610,(R Z5663 u36 36),Z1610,Z1610⟩,⟨Z2628,Z7110,Z2628,Z2628⟩⟩,⟨⟨Z289,Z3877,Z289,Z289⟩,⟨Z1159,(R Z5000 u76 76),Z1159,Z1159⟩,⟨Z1885,Z6186,Z1885,Z1885⟩,⟨(R u56 Z2845 56),Z7419,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z386,(R Z4312 u84 84),Z386,Z386⟩,⟨Z1255,Z5270,Z1255,Z1255⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6794,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u45 Z3121 45),Z7571,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z750,Z4774,Z750,Z750⟩,⟨Z1477,(R Z5474 u36 36),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6942,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3319,(R Z7781 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1094,(R Z4931 u76 76),Z1094,Z1094⟩,⟨(R u16 Z1645 16),(R Z5723 u36 36),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2713 113),Z7191,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z322,(R Z3988 u84 84),Z322,Z322⟩,⟨Z1182,(R (R Z5023 u36 36) u76 76),Z1182,Z1182⟩,⟨Z1962,Z6422,Z1962,Z1962⟩,⟨(R u56 Z2864 56),(R Z7454 u94 94),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4514,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1313,(R (R Z5331 u36 36) u84 84),Z1313,Z1313⟩,⟨(R Z2206 u110 110),Z6826,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3179,(R Z7604 u94 94),Z3179,Z3179⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4798 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1523,Z5525,Z1523,Z1523⟩,⟨(R u113 Z2508 113),Z6969,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3384,Z7808,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3733,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1110,(R Z4956 u76 76),Z1110,Z1110⟩,⟨Z1768,Z5777,Z1768,Z1768⟩,⟨Z2769,(R Z7239 u94 94),Z2769,Z2769⟩⟩,⟨⟨Z344,Z4046,Z344,Z344⟩,⟨Z1198,(R Z5198 u84 84),Z1198,Z1198⟩,⟨(R Z1995 u110 110),(R Z6597 u94 94),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2978,Z7484,Z2978,Z2978⟩⟩,⟨⟨(R Z509 u76 76),(R Z4596 u36 36),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u92 Z1347 92),(R Z5363 u84 84),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2234 107),Z6874,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3232,(R Z7652 u94 94),Z3232,Z3232⟩⟩,⟨⟨Z926,Z4824,Z926,Z926⟩,⟨Z1573,Z5560,Z1573,Z1573⟩,⟨(R u49 Z2525 49),(R Z7005 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3496,Z7846,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,Z7852,(R u1 Z7 1)⟩,⟨(R Z932 u84 84),Z4830,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1579,Z5575,Z1579,Z1579⟩,⟨(R u49 Z2530 49),Z7012,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3769,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1115,(R Z4964 u76 76),Z1115,Z1115⟩,⟨Z1777,(R Z5795 u36 36),Z1777,Z1777⟩,⟨Z2780,(R Z7261 u94 94),Z2780,Z2780⟩⟩,⟨⟨Z350,(R Z4078 u76 76),Z350,Z350⟩,⟨Z1204,(R Z5206 u84 84),Z1204,Z1204⟩,⟨Z2020,Z6682,Z2020,Z2020⟩,⟨Z2992,(R Z7492 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u43 Z531 43),Z4648,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1360,(R Z5372 u84 84),Z1360,Z1360⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6880,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3239,(R Z7657 u94 94),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3569,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z990,(R Z4859 u36 36),Z990,Z990⟩,⟨Z1599,(R Z5623 u36 36),Z1599,Z1599⟩,⟨(R u49 Z2579 49),Z7051,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨(R Z1146 u94 94),(R Z4983 u76 76),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1870,Z6042,Z1870,Z1870⟩,⟨Z2832,(R Z7402 u94 94),Z2832,Z2832⟩⟩,⟨⟨Z366,Z4216,Z366,Z366⟩,⟨Z1222,Z5246,Z1222,Z1222⟩,⟨(R u56 Z2065 56),Z6758,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R Z3047 u124 124),Z7552,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4743 u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 Z1440 92),(R Z5401 u84 84),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2325 109),Z6913,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u56 Z3273 56),(R Z7704 u94 94),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1068,Z4903,Z1068,Z1068⟩,⟨Z1615,(R Z5679 u36 36),Z1615,Z1615⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7142 u94 94),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z297 u78 78),Z3882,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1164,(R Z5006 u76 76),Z1164,Z1164⟩,⟨Z1890,Z6226,Z1890,Z1890⟩,⟨(R u56 Z2850 56),Z7427,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z398,Z4384,Z398,Z398⟩,⟨Z1283,(R Z5284 u36 36),Z1283,Z1283⟩,⟨Z2155,Z6803,Z2155,Z2155⟩,⟨(R u109 Z3143 109),Z7577,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4783,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1506,Z5482,Z1506,Z1506⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R Z6950 u94 94),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,⟨Z3328,(R Z7787 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1099,(R (R Z4939 u76 76) u84 84),Z1099,Z1099⟩,⟨(R u92 Z1669 92),Z5741,(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R u113 Z2725 113),(R Z7206 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z329,Z4006,Z329,Z329⟩,⟨Z1187,(R Z5035 u76 76),Z1187,Z1187⟩,⟨Z1972,Z6442,Z1972,Z1972⟩,⟨(R u113 Z2924 113),(R Z7459 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u14 Z466 14),Z4552,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1324,(R Z5339 u84 84),Z1324,Z1324⟩,⟨(R u43 Z2217 43),(R Z6852 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3184,Z7619,Z3184,Z3184⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4805,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1528,Z5540,Z1528,Z1528⟩,⟨(R u113 Z2513 113),Z6976,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3454,Z7829,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z941,Z4837,Z941,Z941⟩,⟨Z1583,Z5597,Z1583,Z1583⟩,⟨(R u113 Z2550 113),Z7022,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3813,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1125,(R Z4968 u76 76),Z1125,Z1125⟩,⟨Z1782,(R Z5805 u36 36),Z1782,Z1782⟩,⟨(R Z2784 u120 120),Z7270,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z354,(R (R Z4088 u36 36) u76 76),Z354,Z354⟩,⟨(R u56 Z1208 56),Z5220,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2032,Z6714,Z2032,Z2032⟩,⟨(R Z2996 u124 124),Z7504,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u107 Z557 107),Z4688,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1383 u28 28),(R Z5376 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2270 107),Z6889,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3252,Z7664,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z996,Z4866,Z996,Z996⟩,⟨Z1603,Z5631,Z1603,Z1603⟩,⟨(R u113 Z2604 113),Z7079,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3864,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1151,(R Z4990 u76 76),Z1151,Z1151⟩,⟨Z1877,Z6074,Z1877,Z1877⟩,⟨(R Z2836 u120 120),Z7410,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z371 16),Z4232,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1241,Z5257,Z1241,Z1241⟩,⟨Z2082,Z6781,Z2082,Z2082⟩,⟨(R u60 (R Z3075 u28 28) 60),Z7557,(R u60 (R Z3075 u28 28) 60),(R u60 (R Z3075 u28 28) 60)⟩⟩,⟨⟨(R u16 (R u14 Z674 14) 16),(R Z4750 u76 76),(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨(R (R u92 (R (R Z1463 u76 76) u84 84) 92) u124 124),(R Z5422 u36 36),(R (R u92 (R (R Z1463 u76 76) u84 84) 92) u124 124),(R (R u92 (R (R Z1463 u76 76) u84 84) 92) u124 124)⟩,⟨(R u45 Z2335 45),Z6933,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u60 (R u56 Z3282 56) 60),(R Z7771 u94 94),(R u60 (R u56 Z3282 56) 60),(R u60 (R u56 Z3282 56) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R Z4924 u76 76),Z1077,Z1077⟩,⟨Z1620,Z5696,Z1620,Z1620⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7162,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z308,Z3886,Z308,Z308⟩,⟨Z1175,(R Z5013 u76 76),Z1175,Z1175⟩,⟨(R u109 Z1925 109),Z6334,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2854 56),Z7431,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R Z403 u80 80),Z4430,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1301,Z5302,Z1301,Z1301⟩,⟨Z2177,Z6813,Z2177,Z2177⟩,⟨(R u109 Z3151 109),(R Z7597 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4787 u84 84),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R Z1513 u94 94),Z5508,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2492 49),(R Z6962 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3353,(R Z7791 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1103,(R (R (R Z4943 u36 36) u76 76) u84 84),Z1103,Z1103⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5754 u36 36),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u56 Z2747 56),Z7226,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z334,(R Z4015 u36 36),Z334,Z334⟩,⟨Z1191,(R Z5045 u76 76),Z1191,Z1191⟩,⟨Z1982,Z6486,Z1982,Z1982⟩,⟨Z2946,Z7475,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z477 14),Z4562,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1330 u28 28),(R Z5346 u84 84),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2225 43),Z6859,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3195,Z7626,Z3195,Z3195⟩⟩,⟨⟨Z898,Z4813,Z898,Z898⟩,⟨(R u14 Z1535 14),Z5544,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u113 Z2517 113),Z6980,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3464,Z7836,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,Z4847,Z960,Z960⟩,⟨Z1587,Z5607,Z1587,Z1587⟩,⟨(R u113 Z2554 113),Z7027,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1133,(R Z4972 u76 76),Z1133,Z1133⟩,⟨(R u107 Z1818 107),Z5842,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2795 56),Z7285,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4116 u76 76),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1213,(R Z5226 u36 36),Z1213,Z1213⟩,⟨(R Z2044 u111 111),Z6725,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7533 u94 94),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z618,(R (R Z4735 u76 76) u84 84),Z618,Z618⟩,⟨(R u92 Z1388 92),(R (R Z5383 u36 36) u84 84),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2301 45),Z6900,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3262 u111 111),Z7680,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,(R Z4875 u36 36),Z1005,Z1005⟩,⟨Z1607,Z5653,Z1607,Z1607⟩,⟨(R u113 Z2616 113),(R Z7098 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z283,Z3874,Z283,Z283⟩,⟨Z1155,(R Z4994 u76 76),Z1155,Z1155⟩,⟨Z1882,Z6162,Z1882,Z1882⟩,⟨(R u56 Z2842 56),Z7415,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z382,(R Z4261 u84 84),Z382,Z382⟩,⟨(R (R Z1252 u84 84) u120 120),Z5266,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u112 Z2093 112),Z6789,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z3105,Z7562,Z3105,Z3105⟩⟩,⟨⟨(R u14 Z688 14),Z4771,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1467,(R Z5455 u36 36),Z1467,Z1467⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6938,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u112 Z3306 112),(R Z7775 u94 94),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1090,(R (R Z4928 u36 36) u76 76),Z1090,Z1090⟩,⟨Z1629,Z5715,Z1629,Z1629⟩,⟨(R u49 Z2694 49),Z7172,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z317,Z3983,Z317,Z317⟩,⟨Z1179,(R Z5020 u76 76),Z1179,Z1179⟩,⟨Z1955,Z6406,Z1955,Z1955⟩,⟨(R u56 Z2859 56),Z7442,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4488,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,(R Z5328 u84 84),Z1306,Z1306⟩,⟨(R Z2203 u110 110),Z6823,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3171,(R Z7601 u94 94),Z3171,Z3171⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4791 u84 84),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R Z1517 u94 94),Z5519,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2505 49),Z6966,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3375,(R Z7796 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z158,Z3718,Z158,Z158⟩,⟨Z1107,(R (R Z4951 u76 76) u84 84),Z1107,Z1107⟩,⟨(R Z1754 u36 36),Z5761,(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨Z2754,Z7234,Z2754,Z2754⟩⟩,⟨⟨Z341,Z4024,Z341,Z341⟩,⟨Z1195,(R Z5195 u84 84),Z1195,Z1195⟩,⟨(R Z1991 u110 110),(R Z6582 u94 94),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u60 Z2962 60),Z7480,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4584,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u92 Z1337 92),(R Z5356 u84 84),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2230 107),Z6871,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3210 u94 94) u110 110),Z7631,(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨Z906,(R Z4817 u36 36),Z906,Z906⟩,⟨(R u14 Z1539 14),(R Z5557 u36 36),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u113 Z2521 113),(R Z7002 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3491,Z7843,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3553,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z984 u84 84),Z4852,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1591,Z5611,Z1591,Z1591⟩,⟨(R u113 Z2558 113),Z7032,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1142 u94 94),(R Z4979 u76 76),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1833,Z5978,Z1833,Z1833⟩,⟨Z2827,Z7289,Z2827,Z2827⟩⟩,⟨⟨(R u16 Z362 16),(R Z4120 u76 76),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u56 Z1217 56),Z5237,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2049,(R Z6739 u94 94),Z2049,Z2049⟩,⟨(R u107 Z3041 107),(R Z7537 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4739 u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1393 92),(R Z5391 u84 84),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2312 45),Z6905,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u56 Z3266 56),(R Z7697 u94 94),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3606,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1063,Z4883,Z1063,Z1063⟩,⟨Z1611,Z5671,Z1611,Z1611⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7114,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z292,Z3878,Z292,Z292⟩,⟨Z1160,(R Z5001 u76 76),Z1160,Z1160⟩,⟨Z1886,(R Z6198 u94 94),Z1886,Z1886⟩,⟨(R u56 Z2846 56),Z7420,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z389,Z4340,Z389,Z389⟩,⟨Z1275,Z5275,Z1275,Z1275⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6797 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3134 109),Z7572,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z764,(R Z4775 u36 36),Z764,Z764⟩,⟨Z1489,(R Z5475 u36 36),Z1489,Z1489⟩,⟨(R u112 Z2478 112),Z6943,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3321,(R Z7782 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,(R Z4935 u76 76),Z1095,Z1095⟩,⟨(R Z1647 u28 28),(R Z5724 u36 36),(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨(R u113 Z2714 113),(R Z7193 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z323,Z3996,Z323,Z323⟩,⟨Z1183,(R (R Z5027 u36 36) u76 76),Z1183,Z1183⟩,⟨Z1964,Z6426,Z1964,Z1964⟩,⟨(R u56 Z2865 56),(R Z7455 u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4516,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1314,(R Z5332 u84 84),Z1314,Z1314⟩,⟨(R u43 Z2210 43),Z6833,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3180,Z7607,Z3180,Z3180⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4799,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1524,Z5526,Z1524,Z1524⟩,⟨(R u113 Z2509 113),Z6970,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3385,Z7813,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3735,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1111,(R (R Z4957 u36 36) u76 76),Z1111,Z1111⟩,⟨Z1771,Z5788,Z1771,Z1771⟩,⟨Z2770,Z7246,Z2770,Z2770⟩⟩,⟨⟨Z346,Z4047,Z346,Z346⟩,⟨Z1199,(R (R Z5199 u36 36) u84 84),Z1199,Z1199⟩,⟨Z1996,Z6634,Z1996,Z1996⟩,⟨Z2979,Z7485,Z2979,Z2979⟩⟩,⟨⟨(R Z510 u78 78),(R Z4600 u36 36),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1348 92),(R (R Z5364 u36 36) u84 84),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2239 107),Z6875,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3234,(R Z7653 u94 94),Z3234,Z3234⟩⟩,⟨⟨Z927,Z4825,Z927,Z927⟩,⟨Z1574,Z5564,Z1574,Z1574⟩,⟨(R u49 Z2526 49),(R Z7006 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3498,Z7848,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z933 u84 84),Z4831,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1580,Z5576,Z1580,Z1580⟩,⟨(R u49 Z2531 49),Z7015,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3773,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1121,(R Z4965 u76 76),Z1121,Z1121⟩,⟨Z1778,(R Z5796 u36 36),Z1778,Z1778⟩,⟨(R Z2781 u120 120),(R Z7262 u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z351,(R Z4080 u76 76),Z351,Z351⟩,⟨(R u56 Z1205 56),(R Z5207 u84 84),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2021,Z6694,Z2021,Z2021⟩,⟨(R Z2993 u124 124),Z7493,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4652,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1371,(R (R Z5373 u36 36) u84 84),Z1371,Z1371⟩,⟨(R u43 Z2246 43),Z6883,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3241,(R Z7658 u94 94),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,Z4860,Z992,Z992⟩,⟨Z1600,(R Z5624 u36 36),Z1600,Z1600⟩,⟨(R u49 Z2588 49),Z7069,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3861,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1147 u94 94),(R Z4984 u76 76),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1873,Z6050,Z1873,Z1873⟩,⟨Z2833,Z7405,Z2833,Z2833⟩⟩,⟨⟨(R u16 Z367 16),(R Z4220 u36 36),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1229,Z5247,Z1229,Z1229⟩,⟨(R u112 Z2077 112),Z6763,(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R u60 Z3063 60),Z7553,(R u60 Z3063 60),(R u60 Z3063 60)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4744 u76 76),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 (R (R Z1460 u76 76) u84 84) 92),(R Z5406 u84 84),(R u92 (R (R Z1460 u76 76) u84 84) 92),(R u92 (R (R Z1460 u76 76) u84 84) 92)⟩,⟨(R u109 Z2326 109),Z6914,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 (R u56 Z3275 56) 60),Z7708,(R u60 (R u56 Z3275 56) 60),(R u60 (R u56 Z3275 56) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,(R (R Z4921 u76 76) u84 84),Z1070,Z1070⟩,⟨Z1616,Z5685,Z1616,Z1616⟩,⟨(R (R Z2677 u84 84) u120 120),Z7158,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z298 u78 78),Z3883,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1165,(R Z5010 u76 76),Z1165,Z1165⟩,⟨(R u45 Z1892 45),Z6298,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2851 56),Z7428,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4388 u36 36),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1286,Z5290,Z1286,Z1286⟩,⟨Z2169,Z6806,Z2169,Z2169⟩,⟨(R u109 Z3145 109),(R Z7579 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4784 u84 84),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1507,Z5486,Z1507,Z1507⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z6958,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,⟨Z3337,(R Z7788 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3686,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1100,(R (R Z4940 u76 76) u84 84),Z1100,Z1100⟩,⟨(R (R Z1675 u80 80) u94 94),Z5742,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2726 113),Z7215,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z331,Z4010,Z331,Z331⟩,⟨Z1188,(R Z5036 u76 76),Z1188,Z1188⟩,⟨Z1975,(R Z6458 u94 94),Z1975,Z1975⟩,⟨(R u113 Z2928 113),(R Z7460 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4554 u36 36),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1325,(R Z5341 u84 84),Z1325,Z1325⟩,⟨(R u43 Z2222 43),(R Z6854 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3185,Z7623,Z3185,Z3185⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4806,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u14 Z1529 14),Z5541,(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u113 Z2514 113),Z6977,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3456,Z7831,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3522,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z957,Z4838,Z957,Z957⟩,⟨Z1584,Z5598,Z1584,Z1584⟩,⟨(R u113 Z2551 113),Z7023,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3817,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1127,(R Z4969 u76 76),Z1127,Z1127⟩,⟨Z1784,(R Z5806 u36 36),Z1784,Z1784⟩,⟨Z2785,Z7271,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z355 16),(R Z4092 u76 76),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1209,Z5221,Z1209,Z1209⟩,⟨Z2038,Z6718,Z2038,Z2038⟩,⟨Z2997,Z7507,Z2997,Z2997⟩⟩,⟨⟨(R u107 Z558 107),Z4692,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1384 u28 28),(R Z5380 u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z6892 u94 94),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨(R Z3258 u111 111),Z7665,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨Z35,Z3578,Z35,Z35⟩,⟨Z999,Z4867,Z999,Z999⟩,⟨Z1604,Z5636,Z1604,Z1604⟩,⟨(R u113 Z2605 113),(R Z7086 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z270,Z3866,Z270,Z270⟩,⟨Z1152,(R Z4991 u76 76),Z1152,Z1152⟩,⟨Z1879,Z6094,Z1879,Z1879⟩,⟨(R Z2837 u120 120),Z7411,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z372,Z4246,Z372,Z372⟩,⟨(R (R Z1249 u84 84) u120 120),Z5258,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u112 Z2084 112),(R Z6784 u94 94),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R u60 (R Z3076 u28 28) 60),Z7558,(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4768 u84 84),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R (R u92 (R (R Z1464 u76 76) u84 84) 92) u124 124),Z5435,(R (R u92 (R (R Z1464 u76 76) u84 84) 92) u124 124),(R (R u92 (R (R Z1464 u76 76) u84 84) 92) u124 124)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6934,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u112 Z3293 112),(R Z7772 u94 94),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R Z4925 u76 76),Z1082,Z1082⟩,⟨Z1624,Z5707,Z1624,Z1624⟩,⟨Z2681,Z7163,Z2681,Z2681⟩⟩,⟨⟨Z309,(R Z3974 u76 76),Z309,Z309⟩,⟨Z1176,(R Z5014 u76 76),Z1176,Z1176⟩,⟨(R u109 Z1931 109),Z6350,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2856 56),Z7432,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z404 u80 80),Z4444,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1302,Z5312,Z1302,Z1302⟩,⟨Z2178,Z6814,Z2178,Z2178⟩,⟨Z3153,(R Z7598 u94 94),Z3153,Z3153⟩⟩,⟨⟨(R u16 Z782 16),(R Z4788 u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1514 u94 94),Z5510,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2493 49),Z6963,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3357,(R Z7792 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1104,(R (R Z4944 u76 76) u84 84),Z1104,Z1104⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5755 u36 36),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u56 Z2748 56),(R Z7229 u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z335,Z4019,Z335,Z335⟩,⟨Z1192,(R Z5046 u76 76),Z1192,Z1192⟩,⟨Z1985,Z6526,Z1985,Z1985⟩,⟨(R u60 Z2949 60),Z7476,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u14 Z478 14),Z4564,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1333 u28 28),(R Z5350 u84 84),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2226 107),Z6863,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3207 u94 94) u110 110),Z7627,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨Z899,Z4814,Z899,Z899⟩,⟨(R u14 Z1536 14),Z5550,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u113 Z2518 113),Z6981,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3465,Z7837,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,Z4848,Z962,Z962⟩,⟨Z1588,(R Z5608 u36 36),Z1588,Z1588⟩,⟨(R u113 Z2555 113),Z7028,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1134,(R Z4973 u76 76),Z1134,Z1134⟩,⟨(R u107 Z1819 107),Z5852,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2796 56),Z7286,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z359,(R Z4117 u76 76),Z359,Z359⟩,⟨(R u56 Z1214 56),Z5233,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2046 u111 111),Z6727,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7534 u94 94),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4736 u76 76),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u92 Z1389 92),(R (R Z5384 u36 36) u84 84),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2309 45),Z6902,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3263 u111 111),Z7681,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1008,Z4876,Z1008,Z1008⟩,⟨Z1608,Z5661,Z1608,Z1608⟩,⟨(R u113 Z2617 113),Z7103,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z285,Z3875,Z285,Z285⟩,⟨Z1156,(R Z4995 u76 76),Z1156,Z1156⟩,⟨Z1883,Z6178,Z1883,Z1883⟩,⟨(R u56 Z2843 56),Z7417,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z383,(R Z4270 u84 84),Z383,Z383⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5268 u36 36),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R Z2098 u120 120),Z6790,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u45 Z3108 45),(R Z7569 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u14 Z696 14),Z4772,(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1468,(R Z5464 u36 36),Z1468,Z1468⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6940,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3312 u120 120) u124 124),(R Z7777 u94 94),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,⟨Z1091,(R Z4929 u76 76),Z1091,Z1091⟩,⟨(R u16 Z1633 16),Z5716,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2708 113),Z7189,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z320,Z3984,Z320,Z320⟩,⟨Z1180,(R (R Z5021 u36 36) u76 76),Z1180,Z1180⟩,⟨Z1956,(R Z6414 u94 94),Z1956,Z1956⟩,⟨(R u56 Z2860 56),Z7443,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4492,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R Z5329 u84 84),Z1307,Z1307⟩,⟨(R Z2204 u110 110),Z6824,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3173,(R Z7602 u94 94),Z3173,Z3173⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4793 u84 84),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1518,Z5521,Z1518,Z1518⟩,⟨(R u113 Z2506 113),Z6967,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3378,Z7804,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z162,Z3719,Z162,Z162⟩,⟨Z1108,(R Z4952 u76 76),Z1108,Z1108⟩,⟨(R Z1755 u36 36),Z5766,(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨Z2759,Z7236,Z2759,Z2759⟩⟩,⟨⟨Z342,Z4043,Z342,Z342⟩,⟨Z1196,(R Z5196 u84 84),Z1196,Z1196⟩,⟨(R Z1993 u110 110),(R Z6586 u94 94),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2965,Z7482,Z2965,Z2965⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4586,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1341,(R Z5361 u84 84),Z1341,Z1341⟩,⟨(R u107 Z2232 107),Z6872,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3211,Z7632,Z3211,Z3211⟩⟩,⟨⟨Z907,Z4819,Z907,Z907⟩,⟨Z1541,(R Z5558 u36 36),Z1541,Z1541⟩,⟨Z2522,(R Z7003 u94 94),Z2522,Z2522⟩,⟨Z3493,Z7844,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3555,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z985 u84 84),Z4853,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1592,Z5615,Z1592,Z1592⟩,⟨Z2574,Z7033,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1143 u94 94),(R Z4980 u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1866,Z6006,Z1866,Z1866⟩,⟨Z2828,Z7291,Z2828,Z2828⟩⟩,⟨⟨Z363,Z4202,Z363,Z363⟩,⟨(R u56 Z1219 56),(R Z5238 u36 36),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2052 56),Z6742,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u107 Z3042 107),Z7542,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4740 u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1394 92),(R Z5395 u84 84),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2322 109),(R Z6908 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3268,(R Z7701 u94 94),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3608,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,Z4888,Z1064,Z1064⟩,⟨Z1612,(R Z5672 u36 36),Z1612,Z1612⟩,⟨(R u60 Z2637 60),(R Z7119 u94 94),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z294 u78 78),Z3879,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1161,(R Z5002 u76 76),Z1161,Z1161⟩,⟨Z1887,Z6210,Z1887,Z1887⟩,⟨(R u56 Z2847 56),Z7422,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z391,Z4370,Z391,Z391⟩,⟨Z1276,Z5276,Z1276,Z1276⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6800,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3137 109),Z7573,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4777,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1490,(R Z5479 u36 36),Z1490,Z1490⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),Z6944,(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,⟨Z3322,(R Z7783 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1096,(R Z4936 u76 76),Z1096,Z1096⟩,⟨(R u92 Z1656 92),Z5730,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2718 113),Z7200,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z324,Z3998,Z324,Z324⟩,⟨Z1184,(R (R Z5028 u36 36) u76 76),Z1184,Z1184⟩,⟨Z1966,Z6430,Z1966,Z1966⟩,⟨Z2893,(R Z7456 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z449 65),Z4532,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1315,(R Z5333 u84 84),Z1315,Z1315⟩,⟨(R u43 Z2213 43),(R Z6848 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3181,Z7608,Z3181,Z3181⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4800,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u14 Z1525 14),Z5530,(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u113 Z2510 113),(R Z6973 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3388,Z7816,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3739,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1112,(R Z4958 u76 76),Z1112,Z1112⟩,⟨Z1772,(R Z5789 u36 36),Z1772,Z1772⟩,⟨Z2777,Z7247,Z2777,Z2777⟩⟩,⟨⟨Z347,Z4048,Z347,Z347⟩,⟨Z1200,(R Z5200 u84 84),Z1200,Z1200⟩,⟨Z2006,Z6638,Z2006,Z2006⟩,⟨Z2989,Z7487,Z2989,Z2989⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4616 u36 36),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u92 Z1349 92),(R Z5366 u84 84),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2240 107),Z6877,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3235,(R Z7654 u94 94),Z3235,Z3235⟩⟩,⟨⟨Z928,Z4827,Z928,Z928⟩,⟨Z1575,Z5565,Z1575,Z1575⟩,⟨(R u49 Z2527 49),(R Z7007 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3500,Z7849,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28606 ok28606)
