import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s30624 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087408144) (lf 57349) (lf 57349)) (node (lf 26940786647049) (lf 9371783751342576058408) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929432590) (lf 134149814779916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9224480056519836713138)) (node (node (lf 110510650499207) (lf 918841539252813888) (lf 110510650499207) (lf 110510650499207)) (node (lf 1089973376418857106) (lf 9298113878533520130106) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728711) (lf 12751994942) (lf 1728711) (lf 1728711)) (lf 2089087)) (node (node (lf 9346855575561) (lf 8264952072126085890064) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953575583) (lf 122604673695752) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 15838576688) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522847)) (node (node (lf 12550627475) (lf 1008916274136809500) (lf 12550627475) (lf 12550627475)) (node (lf 57729796874249) (lf 2097363) (lf 57729796874249) (lf 57729796874249)) (lf 16577781927) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 116553870237724) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 8264979113515059462196) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750395977) (lf 129751902421006) (lf 53331750395977) (lf 53331750395977)) (lf 1135041812513980628)) (node (node (lf 10403029131) (lf 1135017070347386952) (lf 10403029131) (lf 10403029131)) (node (lf 134702322458773) (lf 9298077853035035983936) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007699) (lf 101166076002340) (lf 1007699) (lf 1007699)) (lf 141304359002337)) (node (node (lf 88520417976457) (lf 116557896908816) (lf 88520417976457) (lf 88520417976457)) (node (lf 141300197695649) (lf 12349341779) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892581) (lf 13960151120) (lf 1892581) (lf 1892581)) (lf 3309875)) (node (node (lf 105014166282391) (lf 1144037459110920220) (lf 105014166282391) (lf 105014166282391)) (node (lf 8560262142083443769480) (lf 140748226887688) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1925227) (lf 3228009))) (node (node (node (lf 11074117765) (lf 1135014319085289502) (lf 11074117765) (lf 11074117765)) (node (lf 7315267597) (lf 112162266251316) (lf 7315267597) (lf 7315267597)) (node (lf 1008921229322191048) (lf 1098979474081218580) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8389615675)) (node (node (lf 81000833945388945089052676) (lf 15033983072) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638576115755) (lf 123158724870216) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056395) (lf 1153035864822644772) (lf 2056395) (lf 2056395)) (lf 3547567)) (node (node (lf 1220629) (lf 10603446300) (lf 1220629) (lf 1220629)) (node (lf 97926681115941660810297348) (lf 140752454991910) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 17181573200) (lf 1876069) (lf 1876069)) (lf 3522881)) (node (node (lf 123158188531856) (lf 9297969747952281223198) (lf 123158188531856) (lf 123158188531856)) (node (lf 59928820162573) (lf 114358336749576) (lf 59928820162573) (lf 59928820162573)) (lf 68726792478797) (lf 3449251))) (node (node (node (lf 10134610055) (lf 12080144436) (lf 10134610055) (lf 10134610055)) (node (lf 4362477609) (lf 9372080995515052818484) (lf 4362477609) (lf 4362477609)) (node (lf 12544308438262509879316) (lf 1062939682751217700) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1711436586065756252)) (node (node (lf 87420906365067) (lf 810727101253779472) (lf 87420906365067) (lf 87420906365067)) (node (lf 1126002723126591642) (lf 123159127523406) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305037) (lf 12349423658) (lf 15101305037) (lf 15101305037)) (lf 3408153)) (node (node (lf 10671546503) (lf 864793387331960860) (lf 10671546503) (lf 10671546503)) (node (lf 5302198343) (lf 1728696) (lf 5302198343) (lf 5302198343)) (lf 15906676901) (lf 3440975)) (node (node (lf 8412526037914533249156) (lf 9298077834343338311710) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306960629957) (lf 1153011673955860492) (lf 130306960629957) (lf 130306960629957)) (lf 1648378493627318350) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 98966985670684) (lf 1204357) (lf 1204357)) (node (lf 101716168335525) (lf 112161460944936) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092566125297862) (lf 87970460073998) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8389566549)) (node (node (lf 110512261177481) (lf 954870336271843392) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987412501) (lf 138550948364346) (lf 64324987412501) (lf 64324987412501)) (node (lf 1630359) (lf 15839002732) (lf 1630359) (lf 1630359)) (lf 141304358985975)) (node (node (lf 44531361898505) (lf 7527109330774125920272) (lf 44531361898505) (lf 44531361898505)) (node (lf 17114325179) (lf 9395920908) (lf 17114325179) (lf 17114325179)) (node (lf 123709622460577) (lf 1044942872669356080) (lf 123709622460577) (lf 123709622460577)) (lf 3162407)) (node (node (lf 10478164980977407000588) (lf 954875276826345500) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12101532530700077006856) (lf 1044949469739245648) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 7047274569) (lf 3408225))) (node (node (node (lf 2483101701) (lf 1335324) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 7379562419573154644020) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12396576851988690042896) (lf 855771900063236116) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 9298262528114529304756)) (node (node (lf 11476787339) (lf 13691805772) (lf 11476787339) (lf 11476787339)) (node (lf 1098977826827436180) (lf 8265096213702441074752) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007643) (lf 97867541135396) (lf 1007643) (lf 1007643)) (lf 141304291885280)) (node (node (lf 720655664502898824) (lf 9298167898639304491024) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 140750441922720) (lf 116011631378500) (lf 140750441922720) (lf 140750441922720)) (node (lf 1876131) (lf 2097336) (lf 1876131) (lf 1876131)) (lf 3408183)) (node (node (lf 8191210140627843104910) (lf 7379454321087469649950) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7181279307) (lf 8560027915313891016712) (lf 7181279307) (lf 7181279307)) (lf 109412288176133265261412394) (lf 3195245))) (node (node (node (lf 13221798021) (lf 1008898681950724136) (lf 13221798021) (lf 13221798021)) (node (lf 16040419495) (lf 113261777895476) (lf 16040419495) (lf 16040419495)) (node (lf 1008921229187940496) (lf 134150351650836) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17114833147)) (node (node (lf 918813498284261508) (lf 1144037459110920259) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11585104749883086422042) (lf 9372081006510169096264) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810525) (lf 1044926379994775590) (lf 1810525) (lf 1810525)) (lf 3326217)) (node (node (lf 5704491029) (lf 11274616860) (lf 5704491029) (lf 5704491029)) (node (lf 112713432342661) (lf 14966784048) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 130857722298476) (lf 7047258149) (lf 7047258149)) (lf 3227973)) (node (node (lf 417827) (lf 7822257243650597011486) (lf 417827) (lf 417827)) (node (lf 100344827939109294114947084) (lf 720654015100207116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127639757) (lf 3187075))) (node (node (node (lf 13356032135) (lf 1144013269854748707) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 7822284280641524072506) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 1062942981286101034) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141304224768237)) (node (node (lf 9731956871) (lf 1008885487810871312) (lf 9731956871) (lf 9731956871)) (node (lf 35738356244511) (lf 123159530176596) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353229) (lf 127554758180906) (lf 16980353229) (lf 16980353229)) (lf 3522841)) (node (node (lf 18790645768) (lf 12482723868) (lf 18790645768) (lf 18790645768)) (node (lf 13490512007) (lf 12751462462) (lf 13490512007) (lf 13490512007)) (lf 9003074085041038983332) (lf 3293521)) (node (node (lf 11342766215) (lf 9298113863140357341214) (lf 11342766215) (lf 11342766215)) (node (lf 8707854109071898132676) (lf 9395634188) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114718443) (lf 139651063988259)))) (node (node (node (node (lf 1204359) (lf 107214866432028) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 9298167911833444024360) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092016033906830) (lf 140748226936846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 112434676543674628493180980)) (node (node (lf 900812293645844612) (lf 12885450816) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716973740181) (lf 7822320312737077985344) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564368585) (lf 1044949473497514064) (lf 14564368585) (lf 14564368585)) (lf 141304358887615)) (node (node (lf 44533509398541) (lf 8265006115321614434320) (lf 44533509398541) (lf 44533509398541)) (node (lf 175926223028272) (lf 14161182740) (lf 175926223028272) (lf 175926223028272)) (node (lf 8302034753247350751392) (lf 1098979476094484530) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326247)) (node (node (lf 1279072873654419468) (lf 1008919572671741980) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 114912455598217) (lf 7674476113383164837896) (lf 114912455598217) (lf 114912455598217)) (lf 128108608430249) (lf 3539297))) (node (node (node (lf 2483200005) (lf 139651063988252) (lf 2483200005) (lf 2483200005)) (node (lf 3288686629) (lf 9298023803242437673012) (lf 3288686629) (lf 3288686629)) (node (lf 114912858316945) (lf 90169885884436) (lf 114912858316945) (lf 114912858316945)) (lf 139654554599654)) (node (node (lf 7453250302387237781643) (lf 14227767331) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 20804157478) (lf 123158187999296) (lf 20804157478) (lf 20804157478)) (node (lf 1810635) (lf 104464611000356) (lf 1810635) (lf 1810635)) (lf 141304157438144)) (node (node (lf 936836693155233928) (lf 9372080975723843518480) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 581699) (lf 1004393987374891044) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 17181425726) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 123705863954577) (lf 92369580261406) (lf 123705863954577) (lf 123705863954577)) (node (lf 13758980235) (lf 8560036922513145774088) (lf 13758980235) (lf 13758980235)) (lf 15906726059) (lf 3482023))) (node (node (node (lf 4764803079) (lf 837768497676632116) (lf 4764803079) (lf 4764803079)) (node (lf 12819161231) (lf 116560312827956) (lf 12819161231) (lf 12819161231)) (node (lf 1745107) (lf 8560172037099036901396) (lf 1745107) (lf 1745107)) (lf 17114816755)) (node (node (lf 112159850864772) (lf 16913031292) (lf 112159850864772) (lf 112159850864772)) (node (lf 105015911211163) (lf 123158993305676) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321693) (lf 104464745218086) (lf 6510321693) (lf 6510321693)) (lf 3162383)) (node (node (lf 117110136283283) (lf 864790088797028380) (lf 117110136283283) (lf 117110136283283)) (node (lf 117111747289221) (lf 116011630624816) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 17181868148) (lf 7852564517) (lf 7852564517)) (lf 3293511)) (node (node (lf 1466531) (lf 7822284265248361283614) (lf 1466531) (lf 1466531)) (node (lf 130305886871749) (lf 738678309214519308) (lf 130305886871749) (lf 130305886871749)) (lf 130307833233612) (lf 3416479))) (node (node (node (lf 4899020807) (lf 864793393975787578) (lf 4899020807) (lf 4899020807)) (node (lf 7718002739) (lf 109963645616186) (lf 7718002739) (lf 7718002739)) (node (lf 9003002017000365523092) (lf 129753110380592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304224653533)) (node (node (lf 13892722831) (lf 9297870661063897497616) (lf 13892722831) (lf 13892722831)) (node (lf 69823350956063) (lf 9372081013107238862932) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 11945787440) (lf 1040479) (lf 1040479)) (lf 3473693)) (node (node (lf 2080612379) (lf 918839882200645660) (lf 2080612379) (lf 2080612379)) (node (lf 1646665) (lf 14966882372) (lf 1646665) (lf 1646665)) (lf 7449927719) (lf 3473749)) (node (node (lf 1035920284480454790) (lf 9371954882630858309662) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854107422429315212) (lf 12349177868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718415) (lf 878304191582781456)))) (node (node (node (node (lf 1335435) (lf 109964249595932) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 9372080988917983051816) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523155985) (lf 12349194254) (lf 44535523155985) (lf 44535523155985)) (lf 139104664461525)) (node (node (lf 1006739467) (lf 918844288233209928) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573461) (lf 7600977398250670227520) (lf 134702322573461) (lf 134702322573461)) (node (lf 761931) (lf 91270471270436) (lf 761931) (lf 761931)) (lf 9445881521099733975230)) (node (node (lf 88520417992845) (lf 109960827043856) (lf 88520417992845) (lf 88520417992845)) (node (lf 21475369008) (lf 122606687879206) (lf 21475369008) (lf 21475369008)) (node (lf 843877) (lf 17181327410) (lf 843877) (lf 843877)) (lf 3162419)) (node (node (lf 1288081174635470862) (lf 1135023662652096540) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8560262142083443769540) (lf 738678308946083848) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1049465172316979368) (lf 3260771))) (node (node (node (lf 10000343173) (lf 10940039198) (lf 10000343173) (lf 10000343173)) (node (lf 7315218469) (lf 109963242962996) (lf 7315218469) (lf 7315218469)) (node (lf 123709085556937) (lf 140747420860436) (lf 123709085556937) (lf 123709085556937)) (lf 3080296)) (node (node (lf 1946296333) (lf 1135023667417153620) (lf 1946296333) (lf 1946296333)) (node (lf 12886417588) (lf 139650862661696) (lf 12886417588) (lf 12886417588)) (node (lf 1826971) (lf 129753378816036) (lf 1826971) (lf 1826971)) (lf 3260675)) (node (node (lf 10403094675) (lf 900806791724777500) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 14966620196) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 17181474884) (lf 1990851) (lf 1990851)) (lf 3375425)) (node (node (lf 123156108132496) (lf 7527082316872943042590) (lf 123156108132496) (lf 123156108132496)) (node (lf 42336231399437) (lf 1044909887320358920) (lf 42336231399437) (lf 42336231399437)) (lf 16846250155) (lf 3252619))) (node (node (node (lf 9597689991) (lf 954870335466537012) (lf 9597689991) (lf 9597689991)) (node (lf 130854635782310) (lf 9298167918430513791028) (lf 130854635782310) (lf 130854635782310)) (node (lf 1744981) (lf 747687708834709540) (lf 1744981) (lf 1744981)) (lf 16846250171)) (node (node (lf 43432789794827) (lf 17047249022) (lf 43432789794827) (lf 43432789794827)) (node (lf 855786745484361882) (lf 139651667968076) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389369933) (lf 17181229094) (lf 8389369933) (lf 8389369933)) (lf 3375377)) (node (node (lf 116560313360530) (lf 1008905279020367900) (lf 116560313360530) (lf 116560313360530)) (node (lf 8412634141899923931268) (lf 17180549168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638241477) (lf 3391821)) (node (node (lf 125906229436549) (lf 109961766567966) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912724033677) (lf 936836692819181580) (lf 114912724033677) (lf 114912724033677)) (lf 1957999) (lf 3539325))) (node (node (node (lf 40134926016521) (lf 12483584058) (lf 40134926016521) (lf 40134926016521)) (node (lf 837768498751226002) (lf 113262180548666) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1827033) (lf 140749435043890) (lf 1827033) (lf 1827033)) (lf 1153060609606975708)) (node (node (lf 13892706439) (lf 6862999522521609830416) (lf 13892706439) (lf 13892706439)) (node (lf 8523341855) (lf 139654889193596) (lf 8523341855) (lf 8523341855)) (node (lf 2089183) (lf 12751192112) (lf 2089183) (lf 2089183)) (lf 3408159)) (node (node (lf 3959676955) (lf 12885426204) (lf 3959676955) (lf 3959676955)) (node (lf 57729259986953) (lf 15839518828) (lf 57729259986953) (lf 57729259986953)) (lf 15638257863) (lf 3424599)) (node (node (lf 57727112241189) (lf 7084360464600666636328) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028331806735) (lf 114358605185036) (lf 61028331806735) (lf 61028331806735)) (lf 16846332147) (lf 1008913528579162128))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212987154460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 105564391079976) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967695) (lf 17181016076) (lf 131405666967695) (lf 131405666967695)) (lf 2007157)) (node (node (lf 110512261111943) (lf 954868679756480547) (lf 110512261111943) (lf 110512261111943)) (node (lf 1482805) (lf 123157785346106) (lf 1482805) (lf 1482805)) (node (lf 2023635) (lf 13154648132) (lf 2023635) (lf 2023635)) (lf 1720444884832075870)) (node (node (lf 26939175854093) (lf 98965710602256) (lf 26939175854093) (lf 26939175854093)) (node (lf 17114341567) (lf 122607895642120) (lf 17114341567) (lf 17114341567)) (node (lf 193520556818524) (lf 15972810800) (lf 193520556818524) (lf 193520556818524)) (lf 3178789)) (node (node (lf 12550627467) (lf 13422362652) (lf 12550627467) (lf 12550627467)) (node (lf 12101532530700077023300) (lf 2097247) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 15503777959) (lf 3391835))) (node (node (node (lf 1089541) (lf 116561319460892) (lf 1089541) (lf 1089541)) (node (lf 1044936279962468488) (lf 102266661453876) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535388905489) (lf 17181032462) (lf 44535388905489) (lf 44535388905489)) (lf 1135041812513980596)) (node (node (lf 11476770955) (lf 1144024269602144328) (lf 11476770955) (lf 11476770955)) (node (lf 828761849185206420) (lf 9371864829330008408128) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 679963) (lf 11006246948) (lf 679963) (lf 679963)) (lf 141304359002305)) (node (node (lf 114908697043081) (lf 9298113855443775946768) (lf 114908697043081) (lf 114908697043081)) (node (lf 106115624272032) (lf 1310803) (lf 106115624272032) (lf 106115624272032)) (node (lf 1925349) (lf 15570763880) (lf 1925349) (lf 1925349)) (lf 3391797)) (node (node (lf 87421577519247) (lf 16912449564) (lf 87421577519247) (lf 87421577519247)) (node (lf 8560262142083443753096) (lf 6125057697579801018376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449976939) (lf 3309929))) (node (node (node (lf 13221601413) (lf 900827139132686376) (lf 13221601413) (lf 13221601413)) (node (lf 7315169293) (lf 9298077846437966217268) (lf 7315169293) (lf 7315169293)) (node (lf 941365585509941392) (lf 140749837598740) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523833459)) (node (node (lf 112709673787531) (lf 1135030259721961507) (lf 112709673787531) (lf 112709673787531)) (node (lf 67624193450035) (lf 9298167929425630068808) (lf 67624193450035) (lf 67624193450035)) (node (lf 1663131) (lf 93469628776486) (lf 1663131) (lf 1663131)) (lf 3178761)) (node (node (lf 1946329107) (lf 1134993975837704220) (lf 1946329107) (lf 1946329107)) (node (lf 97926681115943859833552900) (lf 14161362986) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 129757942218856) (lf 7315726437) (lf 7315726437)) (lf 3547567)) (node (node (lf 303139) (lf 9371756724247253647390) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 127552476479496) (lf 59928551661581) (lf 59928551661581)) (lf 8389501035) (lf 3473785))) (node (node (node (lf 11208351879) (lf 13087703092) (lf 11208351879) (lf 11208351879)) (node (lf 3288670225) (lf 7379562422871689527354) (lf 3288670225) (lf 3288670225)) (node (lf 12544308434414017740820) (lf 140748495519780) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1711436586065690716)) (node (node (lf 9731956875) (lf 837748699420655632) (lf 9731956875) (lf 9731956875)) (node (lf 9224227823600260169882) (lf 9298167932724164952142) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980386013) (lf 1062950678538584106) (lf 16980386013) (lf 16980386013)) (lf 3424537)) (node (node (lf 86871553228934) (lf 918836583665713180) (lf 86871553228934) (lf 86871553228934)) (node (lf 98531217785703672605851654) (lf 127558315606120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443547845) (lf 3457359)) (node (node (lf 1026919682161262724) (lf 9371864810638310735902) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121509793800333) (lf 91268860657676) (lf 121509793800333) (lf 121509793800333)) (lf 1648386740300103758) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 98960543219740) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 113260972589096) (lf 92919941079177) (lf 92919941079177)) (node (lf 8191291231262545068174) (lf 10738581518) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8389566517)) (node (node (lf 756683911430455428) (lf 1008913531800387648) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 64324987297813) (lf 139650460008506) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023575) (lf 16375873652) (lf 2023575) (lf 2023575)) (lf 141304358985967)) (node (node (lf 44533509398543) (lf 102264245534736) (lf 44533509398543) (lf 44533509398543)) (node (lf 140200551866527) (lf 14161117196) (lf 140200551866527) (lf 140200551866527)) (node (lf 141302345441441) (lf 1044949469739221040) (lf 141302345441441) (lf 141302345441441)) (lf 3211559)) (node (node (lf 1279072873654468628) (lf 13690830876) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 110514274869385) (lf 140753059438696) (lf 110514274869385) (lf 110514274869385)) (lf 7047258185) (lf 3440993))) (node (node (node (lf 4630585349) (lf 548892) (lf 4630585349) (lf 4630585349)) (node (lf 12550758539) (lf 7822284277342989189172) (lf 12550758539) (lf 12550758539)) (node (lf 12396644407632368042000) (lf 936836693356052500) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1135041811574325428)) (node (node (lf 13624270987) (lf 1144026468625399884) (lf 13624270987) (lf 13624270987)) (node (lf 1098979476296204436) (lf 116561118134336) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 104576584825608356753915930) (lf 12349374500) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304291885248)) (node (node (lf 7674566190327676371080) (lf 9371954874934276915216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 140750441873568) (lf 127558315409512) (lf 140750441873568) (lf 140750441873568)) (node (lf 1925351) (lf 936856486981271620) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 8191210140627843072142) (lf 7527028273677414498334) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7181295691) (lf 747672308155727880) (lf 7181295691) (lf 7181295691)) (lf 16040960235) (lf 3162479))) (node (node (node (lf 7231862348606289805445) (lf 1008913530189774888) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819193999) (lf 9298086853637220974644) (lf 12819193999) (lf 12819193999)) (node (lf 696403) (lf 17181081620) (lf 696403) (lf 696403)) (lf 16980599027)) (node (node (lf 918813498284261508) (lf 1144037463741677664) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015911276715) (lf 113263388508236) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 1062940778772693030) (lf 6510321749) (lf 6510321749)) (lf 3178765)) (node (node (lf 5704687637) (lf 1134999473395925020) (lf 5704687637) (lf 5704687637)) (node (lf 125908377215173) (lf 679984) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 134156257230956) (lf 7315693637) (lf 7315693637)) (lf 3260741)) (node (node (lf 1351843) (lf 8264979101420431556638) (lf 1351843) (lf 1351843)) (node (lf 100344827939107644646129676) (lf 78074720927756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 139104127590605) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 1144013272338382900) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3959857203) (lf 8265006138411358617658) (lf 3959857203) (lf 3959857203)) (node (lf 8117540287063797563540) (lf 1310768) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139105067245805)) (node (node (lf 113809185431687) (lf 9663905808) (lf 113809185431687) (lf 113809185431687)) (node (lf 69823350956091) (lf 9298167936022699835476) (lf 69823350956091) (lf 69823350956091)) (node (lf 1135030266232471756) (lf 129753781469226) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3375389)) (node (node (lf 2293768) (lf 1135009369000722460) (lf 2293768) (lf 2293768)) (node (lf 15503843527) (lf 14966833214) (lf 15503843527) (lf 15503843527)) (lf 7449944167) (lf 3375445)) (node (node (lf 15503532199) (lf 9371900839435329765406) (lf 15503532199) (lf 15503532199)) (node (lf 8117504253868195217548) (lf 882782497342357516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140203773452495) (lf 107212047613968)))) (node (node (node (node (lf 1335431) (lf 105557411520540) (lf 1335431) (lf 1335431)) (node (lf 128104447402121) (lf 9371954888128416448552) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712209) (lf 90169483231246) (lf 1712209) (lf 1712209)) (lf 139104664576213)) (node (node (lf 900812294115631238) (lf 13087801408) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 134702591025331) (lf 8265042170506912530496) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101272265) (lf 1062963872007028816) (lf 15101272265) (lf 15101272265)) (lf 140204578889967)) (node (node (lf 44533509398537) (lf 105562780467216) (lf 44533509398537) (lf 44533509398537)) (node (lf 21475369022) (lf 14966489108) (lf 21475369022) (lf 21475369022)) (node (lf 9445746397716005191840) (lf 104465550524466) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162411)) (node (node (lf 1302559) (lf 13825064988) (lf 1302559) (lf 1302559)) (node (lf 119310502109321) (lf 1152998479547695112) (lf 119310502109321) (lf 119310502109321)) (lf 128108474212521) (lf 3162467))) (node (node (node (lf 4630683653) (lf 878307491057238046) (lf 4630683653) (lf 4630683653)) (node (lf 3288686605) (lf 9371810779537410097204) (lf 3288686605) (lf 3288686605)) (node (lf 123709085573321) (lf 93468420816916) (lf 123709085573321) (lf 123709085573321)) (lf 25233883240)) (node (node (lf 1155085) (lf 14228414548) (lf 1155085) (lf 1155085)) (node (lf 20804255782) (lf 9298167925027583557696) (lf 20804255782) (lf 20804255782)) (node (lf 2056413) (lf 107763145932836) (lf 2056413) (lf 2056413)) (lf 3162371)) (node (node (lf 936836693155217544) (lf 756691601501437980) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1614019) (lf 122606552743972) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 114362363281476) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 123708011454623) (lf 9297915704756752678942) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893197963) (lf 93467615510536) (lf 13893197963) (lf 13893197963)) (lf 16846282987) (lf 3178869))) (node (node (node (lf 2617368583) (lf 864790088797028387) (lf 2617368583) (lf 2617368583)) (node (lf 16040583335) (lf 9298113875234985246772) (lf 16040583335) (lf 16040583335)) (node (lf 1728707) (lf 9002893894868871446548) (lf 1728707) (lf 1728707)) (lf 17114816747)) (node (node (lf 1171471) (lf 17046683683) (lf 1171471) (lf 1171471)) (node (lf 138001528610987) (lf 9298167931624653324364) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820749) (lf 114360350015526) (lf 6241820749) (lf 6241820749)) (lf 3211535)) (node (node (lf 117110136283269) (lf 900818886352863260) (lf 117110136283269) (lf 117110136283269)) (node (lf 125907840311429) (lf 116012436029488) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778560549) (lf 1153035866567475262) (lf 6778560549) (lf 6778560549)) (lf 3408201)) (node (node (lf 88255274414891845003001860) (lf 105563719991326) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713566560397) (lf 87970325856268) (lf 112713566560397) (lf 112713566560397)) (lf 138554371817676) (lf 3441021))) (node (node (node (lf 1140924421) (lf 900827140340645946) (lf 1140924421) (lf 1140924421)) (node (lf 92487031319405306755432466) (lf 9298059835337991585850) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 680007) (lf 17181179952) (lf 680007) (lf 680007)) (lf 139104664527069)) (node (node (lf 10671480971) (lf 7084306408210998558736) (lf 10671480971) (lf 10671480971)) (node (lf 4228341791) (lf 138553498501216) (lf 4228341791) (lf 4228341791)) (node (lf 778271) (lf 1507376) (lf 778271) (lf 778271)) (lf 3490077)) (node (node (lf 3959660571) (lf 927847081589604380) (lf 3959660571) (lf 3959660571)) (node (lf 44535120453701) (lf 14161674320) (lf 44535120453701) (lf 44535120453701)) (lf 6912794663) (lf 3490133)) (node (node (lf 1384489) (lf 138549069316126) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 882806691430170636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1144045712696983758) (lf 878307490117713936)))) (node (node (node (node (lf 1597579) (lf 112163272884252) (lf 1597579) (lf 1597579)) (node (lf 128105521160329) (lf 7379535397975390371892) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412361) (lf 107761669537806) (lf 53331750412361) (lf 53331750412361)) (lf 139104664461493)) (node (node (lf 2885787659) (lf 927851487487967304) (lf 2885787659) (lf 2885787659)) (node (lf 101716973625493) (lf 7822338327135587500096) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007709) (lf 8560036937906308562980) (lf 1007709) (lf 1007709)) (lf 9445881521099197104318)) (node (node (lf 114908697059469) (lf 112159850332176) (lf 114908697059469) (lf 114908697059469)) (node (lf 106115691389089) (lf 10738098224) (lf 106115691389089) (lf 106115691389089)) (node (lf 876645) (lf 9002866889763781591090) (lf 876645) (lf 876645)) (lf 3195187)) (node (node (lf 88521357615247) (lf 1144030862041055260) (lf 88521357615247) (lf 88521357615247)) (node (lf 7969930299079227113608) (lf 87970057420808) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1049465172316979368) (lf 3309923))) (node (node (node (lf 11074084997) (lf 10603749406) (lf 11074084997) (lf 11074084997)) (node (lf 7315218445) (lf 9298059832039456702516) (lf 7315218445) (lf 7315218445)) (node (lf 114912724066449) (lf 828760197903564820) (lf 114912724066449) (lf 114912724066449)) (lf 2056315)) (node (node (lf 42333143965709) (lf 1144030866671910996) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416614568) (lf 112163608428616) (lf 12416614568) (lf 12416614568)) (node (lf 1728715) (lf 130852890460196) (lf 1728715) (lf 1728715)) (lf 3285391)) (node (node (lf 12013707411) (lf 918821190502694940) (lf 12013707411) (lf 12013707411)) (node (lf 46734412161093) (lf 140752454975524) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 127557308317776) (lf 1990819) (lf 1990819)) (lf 3408193)) (node (node (lf 123158188531870) (lf 7822230222052832739358) (lf 123158188531870) (lf 123158188531870)) (node (lf 59928551710733) (lf 12349145096) (lf 59928551710733) (lf 59928551710733)) (lf 15772246187) (lf 3375481))) (node (node (node (lf 10134560903) (lf 1008913530995081268) (lf 10134560903) (lf 10134560903)) (node (lf 130853293572238) (lf 9371954894725486215220) (lf 130853293572238) (lf 130853293572238)) (node (lf 64327135043605) (lf 90170691289124) (lf 64327135043605) (lf 64327135043605)) (lf 9372081034555501134010)) (node (node (lf 43432789794823) (lf 1144052856904466556) (lf 43432789794823) (lf 43432789794823)) (node (lf 1126004372998078634) (lf 9372081008709192351820) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241755165) (lf 101166478655530) (lf 6241755165) (lf 6241755165)) (lf 3178773)) (node (node (lf 954862087049461892) (lf 12080021532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8412670170696942895236) (lf 17181597744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638241445) (lf 3440973)) (node (node (lf 810740302977712260) (lf 9298059819944828796958) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130306960662733) (lf 1062937482385784844) (lf 130306960662733) (lf 130306960662733)) (lf 69826438324303) (lf 3359103))) (node (node (node (lf 4899282953) (lf 13087752250) (lf 4899282953) (lf 4899282953)) (node (lf 1089973376486105250) (lf 9298086856935755857978) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1777863) (lf 1507488) (lf 1777863) (lf 1777863)) (lf 1153060609606910172)) (node (node (lf 13892837519) (lf 7084360451406527102992) (lf 13892837519) (lf 13892837519)) (node (lf 12953575611) (lf 122606285029384) (lf 12953575611) (lf 12953575611)) (node (lf 1826975) (lf 13153894448) (lf 1826975) (lf 1826975)) (lf 3440927)) (node (node (lf 10671579283) (lf 1135012667535654940) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874309) (lf 16376291444) (lf 57729796874309) (lf 57729796874309)) (lf 15638257831) (lf 3473751)) (node (node (lf 26940786663433) (lf 98967321215016) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465414) (lf 127552744914956) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443662515) (lf 9663963152))))) (node (node (node (node (node (lf 1106053) (lf 107213658325020) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 7822320299542938452008) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813078204559) (lf 1153029266142167052) (lf 113813078204559) (lf 113813078204559)) (lf 8389566579)) (node (node (lf 92918464454789) (lf 954868685058244672) (lf 92918464454789) (lf 92918464454789)) (node (lf 29140480991253) (lf 9298167921729048674362) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728663) (lf 13959954512) (lf 1728663) (lf 1728663)) (lf 1720444884831944766)) (node (node (lf 44531361898509) (lf 9297969740255699828752) (lf 44531361898509) (lf 44531361898509)) (node (lf 140200686117023) (lf 140752454746120) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556818512) (lf 16375513136) (lf 193520556818512) (lf 193520556818512)) (lf 3195173)) (node (node (lf 837756402512576650) (lf 1135017065582231580) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12101424440460528091144) (lf 2097375) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 9076870068535266164902) (lf 3318163))) (node (node (node (lf 872488965) (lf 123158389325852) (lf 872488965) (lf 872488965)) (node (lf 1044936279962452104) (lf 9297996781644673400884) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 53331750395921) (lf 1153055654555844622) (lf 53331750395921) (lf 53331750395921)) (lf 1135041812513849524)) (node (node (lf 13624254603) (lf 927853686511222860) (lf 13624254603) (lf 13624254603)) (node (lf 1098979476296319140) (lf 7822347334334842257472) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1007691) (lf 1044925280483147812) (lf 1007691) (lf 1007691)) (lf 141304358772929)) (node (node (lf 114909770817677) (lf 9371900831738748370960) (lf 114909770817677) (lf 114909770817677)) (node (lf 140750441922744) (lf 1728672) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990885) (lf 15839199340) (lf 1990885) (lf 1990885)) (lf 3506485)) (node (node (lf 8191075032088930599054) (lf 17046683676) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663051) (lf 738665108900970504) (lf 1663051) (lf 1663051)) (lf 7315742763) (lf 3342697))) (node (node (node (lf 11074183301) (lf 954870334661230632) (lf 11074183301) (lf 11074183301)) (node (lf 12819194023) (lf 9371864822732938641460) (lf 12819194023) (lf 12819194023)) (node (lf 1008921229322190992) (lf 127553281785876) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8523833451)) (node (node (lf 112709673787525) (lf 1135030264486920288) (lf 112709673787525) (lf 112709673787525)) (node (lf 11585104751532957909018) (lf 138551887888456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056347) (lf 101166210220070) (lf 2056347) (lf 2056347)) (lf 3211529)) (node (node (lf 1946329093) (lf 1144001175226662940) (lf 1946329093) (lf 1946329093)) (node (lf 117111747322053) (lf 14966669354) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 134155988795496) (lf 7852597349) (lf 7852597349)) (lf 3178821)) (node (node (lf 319523) (lf 7379535385880762466334) (lf 319523) (lf 319523)) (node (lf 100344827939109294114947140) (lf 129751499767816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8389501005) (lf 3506553))) (node (node (node (lf 13355835527) (lf 1135006073083625524) (lf 13355835527) (lf 13355835527)) (node (lf 4362477585) (lf 7527136375461634375738) (lf 4362477585) (lf 4362477585)) (node (lf 121510330671253) (lf 11141382182) (lf 121510330671253) (lf 121510330671253)) (lf 1711436585663037532)) (node (node (lf 113809185431691) (lf 864770297587531792) (lf 113809185431691) (lf 113809185431691)) (node (lf 1564735) (lf 138552290541646) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 107763548586026) (lf 14832804045) (lf 14832804045)) (lf 3473689)) (node (node (lf 18790645768) (lf 954865381221548060) (lf 18790645768) (lf 18790645768)) (node (lf 13893181639) (lf 129756533555308) (lf 13893181639) (lf 13893181639)) (lf 16443547813) (lf 3539279)) (node (node (lf 1368103) (lf 9298086841542593069086) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 93467883945996) (lf 130305886822541) (lf 130305886822541)) (lf 1648386740300070990) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 107214463729692) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 116559507521576) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297806) (lf 855771899660582926) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7852433461)) (node (node (lf 900799099506311300) (lf 12885426211) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1387172460461703188) (lf 7527172407557188288576) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9076798002143725928598) (lf 2097312) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304358985919)) (node (node (lf 26939175837705) (lf 9297996761853464100880) (lf 26939175837705) (lf 26939175837705)) (node (lf 17114325151) (lf 14966423564) (lf 17114325151) (lf 17114325151)) (node (lf 141302345375905) (lf 1099005860212703280) (lf 141302345375905) (lf 141302345375905)) (lf 3227943)) (node (node (lf 1279072873654468620) (lf 1135019264605519900) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 128106595147913) (lf 720652915320127496) (lf 128106595147913) (lf 128106595147913)) (lf 7047028777) (lf 3490145))) (node (node (node (lf 1409392645) (lf 1597468) (lf 1409392645) (lf 1409392645)) (node (lf 15772115115) (lf 8265006135112823734324) (lf 15772115115) (lf 15772115115)) (node (lf 114912858317001) (lf 1098966279941685268) (lf 114912858317001) (lf 114912858317001)) (lf 17114783987)) (node (node (lf 11476885643) (lf 13826023502) (lf 11476885643) (lf 11476885643)) (node (lf 4228276263) (lf 9298113881832055013440) (lf 4228276263) (lf 4228276263)) (node (lf 1827037) (lf 1044936279626416164) (lf 1827037) (lf 1827037)) (lf 1157564759124213952)) (node (node (lf 936828446616682632) (lf 138548129792016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1597507) (lf 134154579869812) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 140753864425588) (lf 1990887) (lf 1990887)) (lf 3506487)) (node (node (lf 8191210140077751713934) (lf 7600815249972386922526) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893214411) (lf 828753600028393480) (lf 13893214411) (lf 13893214411)) (lf 16846266603) (lf 3285391))) (node (node (node (lf 1006706695) (lf 13087604776) (lf 1006706695) (lf 1006706695)) (node (lf 16040583339) (lf 9371873829932193398836) (lf 16040583339) (lf 16040583339)) (node (lf 942163) (lf 9002866873271107174420) (lf 942163) (lf 942163)) (lf 16980599019)) (node (node (lf 112159850864778) (lf 16912449571) (lf 112159850864778) (lf 112159850864778)) (node (lf 105015911276699) (lf 9298086866831360507980) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321741) (lf 12349390886) (lf 6510321741) (lf 6510321741)) (lf 3195149)) (node (node (lf 46732801187861) (lf 1144006672784883740) (lf 46732801187861) (lf 46732801187861)) (node (lf 117111478853765) (lf 1728560) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 17181802604) (lf 7315693605) (lf 7315693605)) (lf 3293509)) (node (node (lf 1368227) (lf 102265185058846) (lf 1368227) (lf 1368227)) (node (lf 130306155323595) (lf 666609713886167052) (lf 130306155323595) (lf 130306155323595)) (lf 1135037413930598604) (lf 3375485))) (node (node (node (lf 1122313) (lf 1144013269854871604) (lf 1122313) (lf 1122313)) (node (lf 3557187603) (lf 105565599039546) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834406036) (lf 114359947362352) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141304224719085)) (node (node (lf 10671497359) (lf 7084261372214724771856) (lf 10671497359) (lf 10671497359)) (node (lf 4362592287) (lf 138552693194836) (lf 4362592287) (lf 4362592287)) (node (lf 794719) (lf 134151828045866) (lf 794719) (lf 794719)) (lf 3391773)) (node (node (lf 18790645768) (lf 1144016568389681180) (lf 18790645768) (lf 18790645768)) (node (lf 13893165191) (lf 13154017348) (lf 13893165191) (lf 13893165191)) (lf 7047274567) (lf 3391829)) (node (node (lf 127004935774343) (lf 123155906297886) (lf 127004935774343) (lf 127004935774343)) (node (lf 8707800064226900869260) (lf 1098955282677366796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114718439) (lf 878294295977984016)))) (node (node (node (node (lf 1597575) (lf 105557613084700) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 138549740404776) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523156041) (lf 93468018163726) (lf 44535523156041) (lf 44535523156041)) (lf 139104664576181)) (node (node (lf 900812294115631236) (lf 1135014321366990912) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 99517816152213) (lf 109964048269376) (lf 99517816152213) (lf 99517816152213)) (node (lf 778333) (lf 140753327358060) (lf 778333) (lf 778333)) (lf 140204578824383)) (node (node (lf 10035389073414974177288) (lf 9298023783451228373008) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 175926223028272) (lf 1098959680724262932) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005126304) (lf 129754318340146) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178801)) (node (node (lf 1288081172555055118) (lf 1008922871206674460) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 119311039013001) (lf 78074452492296) (lf 119311039013001) (lf 119311039013001)) (lf 128108541542600) (lf 3195235))) (node (node (node (lf 4630814725) (lf 918841536971112478) (lf 4630814725) (lf 4630814725)) (node (lf 7315267627) (lf 7822320306140008218676) (lf 7315267627) (lf 7315267627)) (node (lf 114912858284177) (lf 9932505108) (lf 114912858284177) (lf 114912858284177)) (lf 3080308)) (node (node (lf 1946263563) (lf 14227767363) (lf 1946263563) (lf 1946263563)) (node (lf 106115288703145) (lf 9371954901322555981888) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810587) (lf 114360215797796) (lf 1810587) (lf 1810587)) (lf 3227907)) (node (node (lf 3422724115) (lf 810734797835190300) (lf 3422724115) (lf 3422724115)) (node (lf 1630403) (lf 122607895871524) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 127556503011396) (lf 1925315) (lf 1925315)) (lf 3506491)) (node (node (lf 123708011454609) (lf 9371702681051725103134) (lf 123708011454609) (lf 123708011454609)) (node (lf 8634004080183119200394) (lf 101164196954120) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943819) (lf 3277173))) (node (node (node (lf 4764852231) (lf 864790095440904244) (lf 4764852231) (lf 4764852231)) (node (lf 16040386703) (lf 9371900851529957670964) (lf 16040386703) (lf 16040386703)) (node (lf 1990867) (lf 8560226080294565445652) (lf 1990867) (lf 1990867)) (lf 17114816699)) (node (node (lf 17043571204107) (lf 17046986878) (lf 17043571204107) (lf 17043571204107)) (node (lf 102816351084699) (lf 9371954907919625748556) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369941) (lf 127554489745446) (lf 8389369941) (lf 8389369941)) (lf 3244303)) (node (node (lf 98966046916740) (lf 918833285130780700) (lf 98966046916740) (lf 98966046916740)) (node (lf 8412670172896167502018) (lf 127557509644336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 1153055657777070142) (lf 15906709733) (lf 15906709733)) (lf 3457353)) (node (node (lf 99517145063557) (lf 9298023791147809767454) (lf 99517145063557) (lf 99517145063557)) (node (lf 130305886871693) (lf 101165808320524) (lf 130305886871693) (lf 130305886871693)) (lf 1135037413930598604) (lf 3473789))) (node (node (node (lf 2751602697) (lf 954870335869190202) (lf 2751602697) (lf 2751602697)) (node (lf 102816485367955) (lf 112162668904506) (lf 102816485367955) (lf 102816485367955)) (node (lf 188022797254726) (lf 101167016443954) (lf 188022797254726) (lf 188022797254726)) (lf 9445872513900345131228)) (node (node (lf 13892706443) (lf 7822176171160722800656) (lf 13892706443) (lf 13892706443)) (node (lf 8523341883) (lf 139653010145376) (lf 8523341883) (lf 8523341883)) (node (lf 1843423) (lf 127555697705008) (lf 1843423) (lf 1843423)) (lf 3522845)) (node (node (lf 2080595987) (lf 954868679756480540) (lf 2080595987) (lf 2080595987)) (node (lf 57729259987013) (lf 14966980688) (lf 57729259987013) (lf 57729259987013)) (lf 16040927463) (lf 3539285)) (node (node (lf 26940786663461) (lf 139648580960286) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 104463000387596) (lf 1695823) (lf 1695823)) (lf 1990771) (lf 900827137522073616)))) (node (node (node (node (lf 1335443) (lf 116553869975580) (lf 1335443) (lf 1335443)) (node (lf 828755251310133384) (lf 7527109350565335220276) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535523123217) (lf 114358739402766) (lf 44535523123217) (lf 44535523123217)) (lf 139104664330421)) (node (node (lf 2885804043) (lf 954873085252239432) (lf 2885804043) (lf 2885804043)) (node (lf 134702591025317) (lf 8265060184905422045248) (lf 134702591025317) (lf 134702591025317)) (node (lf 761883) (lf 828755800930730020) (lf 761883) (lf 761883)) (lf 9445881518900173848766)) (node (node (lf 88520417992841) (lf 9298077826646756917264) (lf 88520417992841) (lf 88520417992841)) (node (lf 141300197744825) (lf 14966587440) (lf 141300197744825) (lf 141300197744825)) (node (lf 876647) (lf 12752191550) (lf 876647) (lf 876647)) (lf 3227955)) (node (node (lf 105014166282395) (lf 15033171996) (lf 105014166282395) (lf 105014166282395)) (node (lf 8560226109437932765320) (lf 10738532360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 128108541313192) (lf 3178857))) (node (node (node (lf 13221568645) (lf 13087522846) (lf 13221568645) (lf 13221568645)) (node (lf 3288637453) (lf 9371846808334429126708) (lf 3288637453) (lf 3288637453)) (node (lf 123709085556881) (lf 97866467393556) (lf 123709085556881) (lf 123709085556881)) (lf 8523849851)) (node (node (lf 5167521805) (lf 15033172003) (lf 5167521805) (lf 5167521805)) (node (lf 12886417576) (lf 113263120072776) (lf 12886417576) (lf 12886417576)) (node (lf 2056403) (lf 134151425392676) (lf 2056403) (lf 2056403)) (lf 3293443)) (node (node (lf 12013756563) (lf 954849988058529820) (lf 12013756563) (lf 12013756563)) (node (lf 55531042086981) (lf 122606686961702) (lf 55531042086981) (lf 55531042086981)) (node (lf 1597603) (lf 129756331606096) (lf 1597603) (lf 1597603)) (lf 3440961)) (node (node (lf 1008911880453079184) (lf 8264952079822667284510) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 59928820162629) (lf 1044936277747367944) (lf 59928820162629) (lf 59928820162629)) (lf 9224444023324234301610) (lf 3408249))) (node (node (node (lf 11208302727) (lf 12080021539) (lf 11208302727) (lf 11208302727)) (node (lf 130854635782286) (lf 138550545711156) (lf 130854635782286) (lf 130854635782286)) (node (lf 12544308438262509879364) (lf 11007164452) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2072701)) (node (node (lf 9961376916589078724614) (lf 711647907975233552) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1126004372998078618) (lf 116562057658446) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369885) (lf 11408900138) (lf 8389369885) (lf 8389369885)) (lf 3293461)) (node (node (lf 116560313360516) (lf 1135006070465789980) (lf 116560313360516) (lf 116560313360516)) (node (lf 8412670172895966150788) (lf 17181696048) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443613413) (lf 3457357)) (node (node (lf 1026919682362613922) (lf 9371846796239801221150) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 121510062301325) (lf 140748226920460) (lf 121510062301325) (lf 121510062301325)) (lf 69826438291535) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 900825489529700416) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1089970077883973778) (lf 8265096210403906191418) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023641) (lf 104465953980478) (lf 2023641) (lf 2023641)) (lf 1139548161054703836)) (node (node (lf 7600770206283894702214) (lf 7527082309176361648144) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106115691405471) (lf 1004392885984198664) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 13959299120) (lf 1843297) (lf 1843297)) (lf 3473695)) (node (node (lf 10671579275) (lf 1144019866924613660) (lf 10671579275) (lf 10671579275)) (node (lf 44535120437257) (lf 16376389748) (lf 44535120437257) (lf 44535120437257)) (lf 16040911047) (lf 3490135)) (node (node (lf 57727649128487) (lf 8264979106917989695528) (lf 57727649128487) (lf 57727649128487)) (node (lf 100948774286038799349235726) (lf 129751768203276) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577880243) (lf 10939924496))))) (node (node (node (node (node (lf 1138821) (lf 98959536447516) (lf 1138821) (lf 1138821)) (node (lf 57727649128457) (lf 109962437656616) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532717199) (lf 1153051256375050252) (lf 131405532717199) (lf 131405532717199)) (lf 8389566565)) (node (node (lf 110512261111941) (lf 954868679756505152) (lf 110512261111941) (lf 110512261111941)) (node (lf 64324987412517) (lf 9371954898024021098554) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023623) (lf 15570567272) (lf 2023623) (lf 2023623)) (lf 1720444884026638398)) (node (node (lf 26939175854089) (lf 9371756716550672252944) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819325087) (lf 116010825908236) (lf 12819325087) (lf 12819325087)) (node (lf 141302345474209) (lf 2097200) (lf 141302345474209) (lf 141302345474209)) (lf 3309861)) (node (node (lf 1279038238836817932) (lf 1144024264971190300) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12101532530700077023240) (lf 936856480203276356) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 1908841) (lf 3375457))) (node (node (node (lf 1409359877) (lf 286748) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 9371783757939645825076) (lf 1400875) (lf 1400875)) (node (lf 53331750363153) (lf 10738630676) (lf 53331750363153) (lf 53331750363153)) (lf 1103514964915290292)) (node (node (lf 10403045515) (lf 1008918479804039244) (lf 10403045515) (lf 10403045515)) (node (lf 1098979476296319124) (lf 113262583201856) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 614427) (lf 1062939679261065252) (lf 614427) (lf 614427)) (lf 141304224555201)) (node (node (lf 114909770817673) (lf 123154966773776) (lf 114909770817673) (lf 114909770817673)) (node (lf 1153027620231119008) (lf 1826976) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876163) (lf 16376070260) (lf 1876163) (lf 1876163)) (lf 3359031)) (node (node (lf 8191210140627843104918) (lf 1144052852273938460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302231115) (lf 90169080578056) (lf 5302231115) (lf 5302231115)) (lf 7449960491) (lf 3506539))) (node (node (node (lf 13221666949) (lf 1008898681950502947) (lf 13221666949) (lf 13221666949)) (node (lf 11476983951) (lf 7822347327737772490804) (lf 11476983951) (lf 11476983951)) (node (lf 1008921229322158224) (lf 129752305074196) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8523833403)) (node (node (lf 79174300680324) (lf 1144037459110920227) (lf 79174300680324) (lf 79174300680324)) (node (lf 11585104751532957843482) (lf 139651399532616) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956932425629850) (lf 11140464678) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293449)) (node (node (lf 3557007381) (lf 1008898681950502940) (lf 3557007381) (lf 3557007381)) (node (lf 125907840344261) (lf 14161477680) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 17181769832) (lf 7047258181) (lf 7047258181)) (lf 3195205)) (node (node (lf 352291) (lf 7527109338470707314718) (lf 352291) (lf 352291)) (node (lf 100344237589254090412032012) (lf 17180983304) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13429788191944845590604) (lf 3539321))) (node (node (node (lf 11208417415) (lf 1135014320561684532) (lf 11208417415) (lf 11208417415)) (node (lf 1369129474381381648) (lf 7600923351756606799930) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 134704470204565) (lf 11409817642) (lf 134704470204565) (lf 134704470204565)) (lf 141304224768245)) (node (node (lf 87420906365063) (lf 918813493921284112) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362592315) (lf 139651802185806) (lf 4362592315) (lf 4362592315)) (node (lf 16980353237) (lf 114360618450986) (lf 16980353237) (lf 16980353237)) (lf 3490073)) (node (node (lf 2293780) (lf 1008908577555300380) (lf 2293780) (lf 2293780)) (node (lf 15503794375) (lf 12751364158) (lf 15503794375) (lf 15503794375)) (lf 15369543845) (lf 3211601)) (node (node (lf 10847144904496058220550) (lf 116558836432926) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306960629901) (lf 101164465389580) (lf 130306960629901) (lf 130306960629901)) (lf 140203773485263) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 102258473984028) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 123156577386536) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092566125265038) (lf 936836692953399310) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 68727329169461)) (node (node (lf 7379454313395251101828) (lf 12886237248) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716973740197) (lf 7600959383852160712768) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272277) (lf 140750643003460) (lf 15101272277) (lf 15101272277)) (lf 141304358953199)) (node (node (lf 44531361882121) (lf 7527136352371890192400) (lf 44531361882121) (lf 44531361882121)) (node (lf 1581121) (lf 116009215361044) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005191888) (lf 12349489202) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3309863)) (node (node (lf 10478164980977407000588) (lf 1144026463994478620) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128107132035269) (lf 76974940848136) (lf 128107132035269) (lf 128107132035269)) (lf 13282128667113555558440) (lf 3514795))) (node (node (node (lf 4630618117) (lf 138551552344092) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578863022218) (lf 105565196386356) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 123709085573325) (lf 140748226986004) (lf 123709085573325) (lf 123709085573325)) (lf 17114783975)) (node (node (lf 13624500363) (lf 1008922877850550356) (lf 13624500363) (lf 13624500363)) (node (lf 20804255794) (lf 9371900858127027437632) (lf 20804255794) (lf 20804255794)) (node (lf 1810643) (lf 1062950678135930916) (lf 1810643) (lf 1810643)) (lf 141304291655872)) (node (node (lf 936836693155233932) (lf 139647641436176) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 565315) (lf 17181179987) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 129755123646526) (lf 1892547) (lf 1892547)) (lf 3522871)) (node (node (lf 106113677910161) (lf 8264898036627138740254) (lf 106113677910161) (lf 106113677910161)) (node (lf 15772262603) (lf 91268592222216) (lf 15772262603) (lf 15772262603)) (lf 15906726091) (lf 3342703))) (node (node (node (lf 2617319431) (lf 1135014319756378152) (lf 2617319431) (lf 2617319431)) (node (lf 16040419471) (lf 8265096207105371308084) (lf 16040419471) (lf 16040419471)) (node (lf 679955) (lf 1153025968144105492) (lf 679955) (lf 679955)) (lf 16980598971)) (node (node (lf 112159649513604) (lf 16912769148) (lf 112159649513604) (lf 112159649513604)) (node (lf 138001528610995) (lf 116561923440716) (lf 138001528610995) (lf 138001528610995)) (node (lf 8389402717) (lf 1044936279760633894) (lf 8389402717) (lf 8389402717)) (lf 3244301)) (node (node (lf 83418980840616371454885892) (lf 837768490630152220) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 125908377247941) (lf 1826864) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 17181818990) (lf 7852564549) (lf 7852564549)) (lf 3342661)) (node (node (lf 1400995) (lf 9297996769550045495326) (lf 1400995) (lf 1400995)) (node (lf 114912724082829) (lf 81373255860236) (lf 114912724082829) (lf 114912724082829)) (lf 138554371817700) (lf 3391869))) (node (node (node (lf 1140924423) (lf 1144021519816441908) (lf 1140924423) (lf 1140924423)) (node (lf 3959840787) (lf 9298023806540972556346) (lf 3959840787) (lf 3959840787)) (node (lf 9002984002601856041108) (lf 127554087092272) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141304224719069)) (node (node (lf 113810124972175) (lf 86871082516496) (lf 113810124972175) (lf 113810124972175)) (node (lf 8523358271) (lf 139652204838996) (lf 8523358271) (lf 8523358271)) (node (lf 778319) (lf 17181261866) (lf 778319) (lf 778319)) (lf 3440925)) (node (node (lf 1269787) (lf 900825483422728220) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 14161576004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7047274535) (lf 3424597)) (node (node (lf 15503515783) (lf 9298167906335885885470) (lf 15503515783) (lf 15503515783)) (node (lf 8707854109071898132620) (lf 97865930522636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040911055) (lf 878300893047848976)))) (node (node (node (node (lf 1204363) (lf 107215269134364) (lf 1204363) (lf 1204363)) (node (lf 128105521160357) (lf 139649252048936) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750412365) (lf 9529851918) (lf 53331750412365) (lf 53331750412365)) (lf 134706483601589)) (node (node (lf 1138699) (lf 1144021520621748288) (lf 1138699) (lf 1138699)) (node (lf 134702322573477) (lf 9371846814931498893376) (lf 134702322573477) (lf 134702322573477)) (node (lf 761939) (lf 747687701318516772) (lf 761939) (lf 761939)) (lf 9445881521099734106334)) (node (node (lf 79724190736521) (lf 7822320286348798918672) (lf 79724190736521) (lf 79724190736521)) (node (lf 175926223028272) (lf 122606553661476) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397715736690848) (lf 134152364916786) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3244337)) (node (node (lf 1288081174635470874) (lf 14227767324) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 128107132035209) (lf 81372987424776) (lf 128107132035209) (lf 128107132035209)) (lf 128108541542568) (lf 3228003))) (node (node (node (lf 9463472261) (lf 10603487262) (lf 9463472261) (lf 9463472261)) (node (lf 2885984269) (lf 8265042163909842763828) (lf 2885984269) (lf 2885984269)) (node (lf 123709085573265) (lf 1044916484390125588) (lf 123709085573265) (lf 123709085573265)) (lf 25233883240)) (node (node (lf 42333143932939) (lf 14228676692) (lf 42333143932939) (lf 42333143932939)) (node (lf 105565532881064) (lf 138551351017536) (lf 105565532881064) (lf 105565532881064)) (node (lf 2056415) (lf 127554355527716) (lf 2056415) (lf 2056415)) (lf 3252619)) (node (node (lf 10134659219) (lf 837756396002066460) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 14161313828) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 129755526299716) (lf 1925283) (lf 1925283)) (lf 3350935)) (node (node (lf 105563922088080) (lf 7379508364282998194206) (lf 105563922088080) (lf 105563922088080)) (node (lf 1679437) (lf 9127198728) (lf 1679437) (lf 1679437)) (lf 16040943787) (lf 3309941))) (node (node (node (lf 4765048839) (lf 864790088998453300) (lf 4765048839) (lf 4765048839)) (node (lf 104465014505614) (lf 123157382692916) (lf 104465014505614) (lf 104465014505614)) (node (lf 1728659) (lf 9003056024455457079316) (lf 1728659) (lf 1728659)) (lf 16846315707)) (node (node (lf 43432789811215) (lf 17046683715) (lf 43432789811215) (lf 43432789811215)) (node (lf 138001260109995) (lf 138552156323916) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820701) (lf 129753513033766) (lf 6241820701) (lf 6241820701)) (lf 3293455)) (node (node (lf 116558232961156) (lf 954862082686615580) (lf 116558232961156) (lf 116558232961156)) (node (lf 7822338331541218279556) (lf 127558314950704) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443580645) (lf 3375437)) (node (node (lf 125906229469349) (lf 8265042151815214858270) (lf 125906229469349) (lf 125906229469349)) (node (lf 130306155323589) (lf 10738565132) (lf 130306155323589) (lf 130306155323589)) (lf 138554371768524) (lf 3506557))) (node (node (node (lf 4899086345) (lf 12482723875) (lf 4899086345) (lf 4899086345)) (node (lf 133603213615283) (lf 9298077849736501100602) (lf 133603213615283) (lf 133603213615283)) (node (lf 1777875) (lf 11946688562) (lf 1777875) (lf 1777875)) (lf 1153060609606975724)) (node (node (lf 10671480967) (lf 92368640737296) (lf 10671480967) (lf 10671480967)) (node (lf 69823216705567) (lf 9372081019704308629600) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827023) (lf 129754720993328) (lf 1827023) (lf 1827023)) (lf 3359007)) (node (node (lf 2080595979) (lf 1008911876090232860) (lf 2080595979) (lf 2080595979)) (node (lf 40136939708425) (lf 15839420524) (lf 40136939708425) (lf 40136939708425)) (lf 16577798375) (lf 3359063)) (node (node (lf 22542605918217) (lf 9372080983420424912926) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523106831) (lf 107761535320076) (lf 44535523106831) (lf 44535523106831)) (lf 7852679219) (lf 918841536031588368)))) (node (node (node (node (lf 1597587) (lf 116559171977244) (lf 1597587) (lf 1597587)) (node (lf 1044936279962468516) (lf 7822257255745224917044) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 53331750412305) (lf 127552879132686) (lf 53331750412305) (lf 53331750412305)) (lf 134705544077493)) (node (node (lf 9597722763) (lf 13423370312) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 112163071557696) (lf 134702591025301) (lf 134702591025301)) (node (lf 680011) (lf 93469494558756) (lf 680011) (lf 680011)) (lf 9408965512754617893054)) (node (node (lf 114909770817679) (lf 113259361976336) (lf 114909770817679) (lf 114909770817679)) (node (lf 141300197744801) (lf 97867272970290) (lf 141300197744801) (lf 141300197744801)) (node (lf 106994141370981130044981282) (lf 13154844740) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277107)) (node (node (lf 88521357582479) (lf 1135030259721961500) (lf 88521357582479) (lf 88521357582479)) (node (lf 8560262138234951729288) (lf 1044923083607834632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 128108407095464) (lf 3211625))) (node (node (node (lf 10000375941) (lf 1134996726899245086) (lf 10000375941) (lf 10000375941)) (node (lf 7315267621) (lf 7822338320538517733428) (lf 7315267621) (lf 7315267621)) (node (lf 123709085524113) (lf 12349243412) (lf 123709085524113) (lf 123709085524113)) (lf 8389615723)) (node (node (lf 5167620109) (lf 15033720928) (lf 5167620109) (lf 5167620109)) (node (lf 1531963) (lf 116561655005256) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 17181212708) (lf 1728667) (lf 1728667)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 1008893184392282140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681079912863791333380) (lf 122607895887910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 130855843250256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506497)) (node (node (lf 1008911880453079184) (lf 98966650126366) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535388872717) (lf 107761266884616) (lf 44535388872717) (lf 44535388872717)) (lf 1941613) (lf 3424633))) (node (node (node (lf 13355786375) (lf 12080930868) (lf 13355786375) (lf 13355786375)) (node (lf 130854635749518) (lf 139650057355316) (lf 130854635749518) (lf 130854635749518)) (node (lf 12544200348022960848916) (lf 1044925284241702948) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 14020088513050675347548)) (node (node (lf 9961593089371192508422) (lf 756683904920027152) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1126004372998013082) (lf 9298113889528636407886) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305045) (lf 97867943788586) (lf 15101305045) (lf 15101305045)) (lf 3375385)) (node (node (lf 10671546515) (lf 1144013269854748700) (lf 10671546515) (lf 10671546515)) (node (lf 1630279) (lf 1507411) (lf 1630279) (lf 1630279)) (lf 15906676933) (lf 3359055)) (node (node (lf 1026913085091496068) (lf 112160789856286) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130306155323533) (lf 90169349013516) (lf 130306155323533) (lf 130306155323533)) (lf 1648386740300103782) (lf 3408255))) (node (node (node (lf 92918464454791) (lf 900827140743299136) (lf 92918464454791) (lf 92918464454791)) (node (lf 8929061900174174208146) (lf 116560715481146) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777815) (lf 17181376672) (lf 1777815) (lf 1777815)) (lf 1153060609204256988)) (node (node (lf 1187857) (lf 7822230214356251344912) (lf 1187857) (lf 1187857)) (node (lf 140200686117051) (lf 1004393985495842824) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457348688) (lf 15570108464) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490079)) (node (node (lf 12550660251) (lf 918844280247222300) (lf 12550660251) (lf 12550660251)) (node (lf 57729259970569) (lf 2097235) (lf 57729259970569) (lf 57729259970569)) (lf 16040911015) (lf 3539287)) (node (node (lf 57727112241161) (lf 102265856147496) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 130851279847436) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846315699) (lf 9664225296))))))
set_option maxRecDepth 524288 in
private def p30624 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x183431a4e1589da133c70a4ee9855e0b14394c7290e671f4439947278fba1c9a773c5e91dc13b9672487ba9dc70d843bbc7dd0eee11d2770c62d0c5e14fa76fc6790cf616ac2ae85d09c0f0bb47038e2e9dbb12a471f4edb8c0618d276cc30905b91d063a187408fc71f8c3b1c7b10ec53b5e0a48ed58c123882769c339017635766ae84a703193b4632486989d9f01dc0b54ecd8c3a139c33c4ecb8292059a757c4f305f23aba764c2ff06513ace2788eb29d8f13b432382f51c9d3b1617383129d870bbc2788e4b89a2392a760c4fb02fe0bf407681a89d7f1a9c75c4ebd89f60c2c6b44ebb8d423ae627185129d6f15ec2cc4eb5828e062a759c2f50d093ac62ad81dc9d5b13ec7564eaf8c7a1f963f281969d5b0bf46b44eab8fba1f6c7214ea989a2140a753c0ed038137a62288de89ca7394c28147018e861c02752c4e1087a1442395c7c10e553a8e26885031d43059c74fc78b1d3b1f0437147e58fca38fa74dc7d10f9e198a74cc6471d1d3a5e2718e958c9e19e2749c7390e7e1f743c786f70f1a065c24e85029d23381c0cb4e8f85de38ee71d8e429c0b38143ed4e8d89f60c1c6b44e8b89f20c140d384c50d313a2632986510a7d3a1e01f81551d0b005c0674e8388aa19443004e8189f21954185869e88db1144272846c9cff11442364e7d868a11a273dc5550b9d39e6059818c9cef034c73ac18d1ce702cc0944e7188a211a2737c78f0f1937c62d58df09cdb04ec13c4e4b9c96140a735c173031539a60c58e678dda1b82700c1711c02065a04acd7702cd024e04980050129399627c830d0d31398e27186789cc315d42aa85989cbf17a429f4e5d8bd217b429f4e5b829238662258e189cb319043304e5784d6344a72ac26b18ed394e3c387dd0dee065a728c4f11c9f140c3c387dd0fb61a12726c26b1ae938862258e208e5f1d0c3974e4b86261e343c7873e8edb112c0a581670dbe1b843ee87d10dee1db40cb849d08c139263ee87da9c8f04040c44e458c7a390e27882ef0d0939060bf84fb1ad20b740af827c9c7f13c417c86849c7b08b429f4e3b8fb61f7471cc739062538de0bc86411c6b13cc13582f3058a1ccc3e886f9032d38ce1b283a09c631f443e74e2f89e60ba40bc81969c5b1f4c3b784609c571dcc3c787d70cc138a605d807717190e261c487538eda1f443a94e278cc236246af476f8f821dba712c44b08c2388e6cb8d5e9c4311840b38e1f8eda1f443704e1d89e218f470187cf0fa21f7c3424e1b86121a6270cc4610ede1f04377818a9c2f15d434b4e158cc2140c6c4cd890f9d384e30186608dff1e3c37f4e119b16062a376c7d10dd9383e31a8e0d8f1a1e3c3e24e0b85da38266b58e0786261bdc702c7dd0e71380e31e86609c03062c6ffc6f70fba1baa2ebc4f50bad1c26272834508d5160e03e87090f921b0a2c0c5830b021232034c1cd0b0601a26fec03f019d37ee3e28df98f1e1b9a6fbc0a3018d37d62b184670c5537ce2bd8dd69be315542e84def8b62028c11740d1815a131a066c0cd000e03426f5c1d11bd537b62b186229bd704ec14c8db29bd3137c23643d3898e356c1e980ce9bcf074414985fb04f91d363c2874c9bcb37043814de38a4a14cc2e84de1819e377e1ea83e7098d377609d8ddb807e05526ecc3690041355e0e88d569baf15542cb4dd583e6165a6e9c5570b2d01a603481f08f431ee43d04dd18b56173a6e7c183030200826e6c2fb05b11b363e586cc9b9713a433c46b38d66000a6e4c18105b9371e2b085ce9b7b36f4133435d86660f941ae4dc5892211b26e1c3e107a2131a38cc7c90e311ba60b586c18d821ba23dbc4c107dd19fe308814f0d7e1eda33bc677096619fa032c06509191ed6199835c8f5b01a4246474b865e0d0c308874b0f5a1ed26e0c7c90e111c362ba85968d6f1adc3864dbf8b5a16bc2634dbd8e121f2438a4dbb8bf6188a38fc5b10b9d1aee35d871e9b730ccc024856706b11a4634886ae8dbb0ccc024856706b51afe35f86dc8e271f243894db78b62174238dc70b07e71f2c38d43ed87e612c41f64db58d9e1d263dc87489b6717ec13f4db1839601242b381de9b5f16ec057822e8f2f1adc3cb851e8baf137c24785108ba7174c29185d69b5b1f7437b4dab8aea16526d4c5590b29369e2af86749b4b17ec14b86269b47013c2b781e69b43088c10e855b0b29367e05784c68b3f167c4ec47558f621d526cec4f5092610fc288459f8b1a26c22cec59f0a4216725d4c1fd03ea2ea26cdc4f5085e0eb42054d9989ee361232bc6590cae14fa2dacd73035a0e8e0be8020873b0e8c23d839c8b6716d42d984c69b2f1e246cac7d10ed9364e26b845f031236463b78d8f8f821bba6c6c4d1031214046c5c6ed1b131f443c44d87874e0f1a216c4f706ca0eb4216840a9b0b0d942074d8386ca13d4219840a9b03195434d4d7f89ea10e4270850e9afb193c33e4d7b849e0b7a6bcc16b1aef1bdc3ee86de8fcb1bfc3c787e49aeb05cc162476786fa0cfc21582db8e8e1f2c3b342d985b6131416c4d7382be05ec0d64d718aae16526b7c5c91adb172c29f4d6b89e605c46b04d6982fe069a6b3c2e71acb09ac1574d6384d60a326b0c2ed032d1256225849508c1357e27684cb0a0535762668425078d356e05080a5098d356629b8523008a078a6abc13b04f9) (ReplayFast.packedGroup 6 0x1dda7d2c55906b13e8e3c986389f43137472c4f9f82923bdc7cece1f02c93e6e05180ce9f331acc36d4eb58b6e08ba751c6090c69389e713816a9d2701242b381e29c4f3a747134e5b8c921a62713c78b04e538963c382729c03192434b4da3874e0fea6c9c4d10a0136367388e7f02a60d625d4c04706b11f761d6840a8fa3387c79947cb879a131a3e4c039007a11aa02fc05f09191f06301814108dd1efe26f850e8f7313bc7cc446988a211a23b3c32f0ecd1ec62678e268f5f13b475147ab89da3a4a3d4c4f31c011e9e26b8e5a8e97153c3a545b589f616d23d2c44b1b251e6e2768d8c8f33132c712476d89e61db23c7c4dd1d691a160fd8ba88a0b07fc6d1427389da1412114c1c904e5079e0e281e6838f071c114433f865e0cfa1a0c32f06810d0e197834288c7112c23143fd89de0ff2230c44b08c11176225845c8d0713c4342419589e606520ccc4f303311006278868287ff13bc20043fb89de0fea0e9c4ef07fd070e0e181d28d731e3c35c46b58f721ad23bec7cb0ef91d1e3e587468e0b1f2c38247958f961ea23aec7b10eb91d463e087508f271f043df477b8fa21dea3acc7d10eb11c8e3e8872289571f7425547318fba1cc239bc7370f5d1e1639b87a48e9f1cdc3a743638f0a0d8a3b4c7850ed11b5e3c286d68d8f1e1436347818f921e02359c7c90d651e0e3e487aa8da31f2436845a98f4e16a228fc7990a3d1e063c9851e8eff1e6c28f477d8f2a147a255c78109551dee3c184aa88eb1dec23a47798efe11d23a8c77908e91ae63be847486c71d441b140038d72000a35ac6b500053c6632381791e31140627685009cfb12442728e7c8d0f13c43434d6189e6358279ac4e71e69385e27c8e169d4b13d47524e6d83a239b275dc4f91d753afe27a8ebe9b4b15946d24db383a236ca6c0c4f91b01078e0e581e283c3072c0f0435586660d521adc33306b5180622a8600827f115c09f41dd839607720efc1cb03bd076e0e581da83e307340f8451589ea1452289c4f50a25144627a85108a1f13d4287447188a211c2235c45108d511be228846e876b0cdc1da435786660d5a1acc33306b1102e27b840a8a2f13d428b436f866a0dba117c1cf045d103627b840c881313dc204440f89ee103a208c4f708211a7e27c869e8d2f13e434b469b89f21a6a13fc1d104fd0a060e8828084fb074413e427983a209e213dc1d104f506ae27d81aa834b13ec0d24d6989f635a20d3c4fb034d06a627d81a88d3313e434c469d89f21a727c2c4931f093a0e3168e829bdf073c6f74daf839e36ba6bfc4931afd35ce27d8d72835b13ec0d64f99832a129c1fe4f9786ca10d41d044ff89da05ac74f84fe9f2b0eb41f746e98dd21e427c9cee50c693e4601b808a9f1f10ec1cd4f8d899e3c8a79ac4510c323cd270bc62f1c2d3e2e1458caa9f131ccc37c4f8780da0ce41cd478d8c1e1e327c2c4f509c210e42884f8389ba39aa70cc60f1c313e060b88eae8f1b112c26e878c9c5b05c40c54e1b8c7a1374330478d8cc20534716475389f2195470d43838ea60e0a281c4ed0a061e343c787c51edd3aa62768ea89eff182477b8eed9dda18da070c0e101ce008277bc4dd1ded386626e8e189efb13b42814f7b8c8238527bcce6902d93dde03d858d0dcf1b9c0b54f7589c210bc1f44f738c7a137430586350f7a1f3e3e887cf0cc118ce3de8632832f13cc0cb4f7189ae05247354eb183963ac2702c1411cfd0c4670283109edf163431c4f6d8c9a192c29f4f6b88620fa27b4c4b5098a19f222fc44b029239ac6c8845e9ecf3a7c0b647438e7a0c4a37ac7430de93d9626b814902da399c7354f6382e23d2a75cc4f51d711c763dc871c9ec31b7c3edc7dd0fb63ace3238eb29ca3134432382f71ca1393632382f51c993d7e09283e89b0b13ec6c24f5d818a00827adc4d11d8d361607d8d849e67112c22f446988d239f41a585d08dc73ccc3714f59828e135c3068e209eaf135c0a48e209eab1bb439d4f318b563b82373cf310dcd1bde3ee86f71e953c2626d8f089ea7072c1524f51808a055a7a4c2a51e920a9a70cc14d1c311af600187850d793d3e26881711ca713cc7294f4d80ea05aa7a5c4f305f2065a7a4c04503bd3d1e31c87bf1e671f0479947738f1e1dca7a2c6df0ebf1f743af4f438aea17ca7a0c037018d3cfe254849b03153cf6144818a9e773a7439e4f398896053430684d708c139f62288e7c8e13114438440798b1a01e41b0841d070d3cde17783129c9713b47254f35869611a2799c73d0631371622884e70c3a3712798c78f0f8a18e2797c4e90cf53cb631c820702d53cae1588f2983fe05aa793c4e90cf93c960a4818a9d2313cc7484f239c063c8631a87d78fae1f3a78fc4dd028e3ad478ece6702cd3c6e3238f1985ee1f9627887e49e2f051c78ac60b1e05363e26d80bb0dc6363c0c44ed789ba3b5a789ceed0c693bde22581491ded3c460a9815100413c3e3058e149e1b05cc75a4f0b89ce19f2784c0bb03113c1e1d684c69e0b357c3068e0e9c9f13b4267863d1c9d3c0e0b38dfb9bf618d2780c14d09ae183470c47d78fa21ef2379c6f30f1e1f5a77fc6411dfb182c3304ed189f21a8c7684efb896612d416e4ef988963bde30484609deb03a40984ef389ba182472d4ef18282062a777c0bb03193bb66ca87bc9dd7)) (q (ReplayFast.packedGroup 6 0x3b52877c14921db05c404a50eb886e1452873c2fb06513a2e3528e8a810f439c0438996962b192433c4087a1ce0ad486f8087162a052c6174b158d4e18944cb860d02962c547108fb109a626347c283771309439e8738086a1d3182c62450e7828e437c6134f61860203b40d54e8b9ec2144c23e847f1d15439682086389fef0c147684f61896a12cc1828ff7060a1a62789c4ef1dc521963048f128a2f124c21f8516810f0ad4043895a870f13bc1b08386810f021c43290df029230ba76ac43d0a2928fe51f8c298176136c0c64865856a2942043d0df056a294435386a5063a0ad47b0808709aa3b540a4895a810f0ad487284f108962894433886512ba135c0a48ecb18521b7c37086c105f21ddc6ca87c713820d7c799863902fe3ab419c83750b0e06a423f816102be28ec079808700413d868728eb30fc21e4c31a86091ec22572872ca611dae257a647c33b191d3c4e789845ca1c70ed426350e18dfe1cb286fc2b502b143763058f7aa1b70bcc6b250d986060ca2715ce2b08c1358e2e286628e4b1c946b14e4d8c16393286bc60b1f19434686890d921ae337286cc231047a2f9286bc23717d1434665190d1193d4356118823f19d5434e11c8d00a1a308cc5ef507b826e058a31bc045092b15940f1437788960ddc3b587751b2a1ddc36087bd02d20de431b4095812a065a231c07709fd0dde225849508c60ddc0b486df0d821ddc3e3907a86ef0ddc1bf87770f7618da867c49b1ef915de2bc857709191ee63dc8168a11f155c84750cd9aa234641438cbea17b42f464550cb8ac2078a864ce9f1ef9431e18e8c8ca18b0cec79950c38c7a182c7c950c18c6a42fe7068500a17b31dc1438c5c8fcf127424d87e48e5f1cbc3f350bb9d661f843b9ce9d02cd1c963b98724a1730bd46b250b78926144a85ac6351dcb3b947594e4d9e423bfa394c26b05ea393439482ae9ec342cc5308f611d9542ce85987bd1d4542ce71886091f4142c60a780b70d7942be0b990ad89ba0632855c4d11c591eae17687ab062542a626790a78c16383e7078f7ca14b3a740b550a385f23d3a78dc14702cd05760b88f1a82b305740048158a14339247e8509f81f610b284ec6090cc1416e32482ff20b63a5276fc64906363b7c76886790cf617242ae8ee0a1373e8471886f89f3b001c0464e4782e2052426b8f9d08c21dac3ba8dad0dea391c0ca509982e2052426b8e691d9535de7658d771ec5425e0a387aea0df41bc3754087810e0e7a84ac041018d424e0548020a123400c6af508f8aaa19da846c5b11b8d38460a484d71c21422e7c18d8b9b163aa2844c14909ae3aa43c486ed1c5938467088ea8a10f10942f550859d3a0592841cedd0f0d420639386dea0ff0cdc263507d856a088a83dc3750c6d41e617d8324a0ef132c2804edf8c920c6c76f869aa0eb18246fd5073867634ca838c3030be21a72837cdad202941b624581ac8def18d47c987bb09521bda835c14b02ce388436f849d0ded41a6396872b0dfe11d63f08474a0cf1584832c04103c5418e0419061810e008282fc5910b2614fa82ec1e90439416e33d855d1da23cc434d50598aba189a82bc65505b941562db853ea023035c80881d2a0a708b416f411581ae0452828c0d7032941263c58e9d0f0e1c9c0b3816b028201b4824504f9c621354330504d9abe1e2c825c7931d454126153822304d2079415850478c1618d22f5c07509fd179e2f585e70a7d41162af8358a08705c40cb436f86de12323b8c4d31b0e1dc422e4eed9dda1172820c6b90f8940fe3a887e09b370db407c8d9aa07b182c6a8503b8aae35c42968622a073362c7be50379cde3df281ac5f90c4540ce04f80c6a0631e4c31a502f8caa1a7a816c4a5079140ae1d384aa86af010c1ab50298086158c1ad502786c2368a812c0eb0041408e1ad855f07dd40860d6901f81e603dc010501d83d201aa80dc5670f69406620b8da2a02f0ce41cf501585e6404e0bc8196a023129c0ca500f86ca1112806c5ab0ba1402e02e821ea01301dc7cf50078dda0622802c4870821400e3c58e9d1d950e2619d84d307123cca800c5d908013ffe02183588fc70fec3f184009ffb1f2411247619d3a1d827fdcb210eed3fe604f80ca9fef122c0d34f9d9f3a11827fac0b307e13fce76d8e7e9fe30f247f7c75d0de139963248e649fdb01640464feb811a3fa600881549fcf0c347f2c6550d313f8e7b684c69fc300fc0634fdf84560b7a76ecdad1c9211d676e8f4a870f11d43aa83869fbb18340a58f028f7f123c3df4fdb8c7a13743048e2b1ded3f6616b84c69f273e4c71f4fd782fe06b27eac01702a91ee636087e68ec31bec3b087b89bf737ec0b54fd3801e02327e8c6470d0538163018e04880f16cc20383b49f9f0d942054fcd86be0ffa6cbc33b1b2d3f2e1d883ea9f9311fc0d64fc78aba173a7e2c09f019d3f0e07881309f8305c40ca4d97899618246af8d9708b93efe2688f7d02e23ef63c38dad032937fe6ff81948ee31d743b84fbb8f1214021c1c4d306760e0c7994fb982be00827dbc63d0d053ed626184109f671d441bb8f328c57158c1ac46258c5614943124fb18c123ebe26a8e209f5b112c30484d50c6a1eec3de87771b2a0ddc22e413f82be04fa7d5c4711b720aaa3e8c4db02923b2c19d87d09f531af43bf4fa786f2) (ReplayFast.packedGroup 6 0x1f9e17c87e721063df2431c2271b7643f40438863099a3df458a878aa223009c0cb8199094605c40bb8175009a1d440a783311f312c5627387930c6a180c58a4863810e089c15a8a4109ce217c43186490cf619e42e585c90c263b8429f85ed0d2d38b63c98e9d1c5918fe2488e7d0e12170e30185a982823c0a1d5c1c503920ac2113cdbb21fa0ad418e886110ba444452e86a9099e3df43c387890f1639bc6d687270dda1e4c74e90150c6a18e40b3816b0c0e1814013895b02e2050c0ca80d3009a446c15881e50ade141412b825f0e16089c2ec85f10efa292431f85c3075616a288dc85d10c208a439086bd016a0632888c6a3220f297c851895aa20b16240384f4b893e0fea6ddcdbb03660ad44df82b5220a3d2a428c1d1039e0b644284f4b856a021c6dd8321036a137c2479107028211ac19c87bf06363d2c48186fb1d3a1be43ac91111d9e28e288cc6fd0ec61bec2799118a223104c6bf84331482256c52480bb09b6361a7a5cf4b2221441e6dd8321036a06cc18d82b5220d446606b83610ea2445e24f83fca20f441c88b89bea00f401c37c511782ce1b7c6d69105222340540ca911101ae240a888ca2314be29242f88d80a20f26fc17c8095220b05c44ad4dbb856a36ec4ad4e2d8c6a38140b34dbb810e123c75f82b514ba0ad4043848f09be144c352831d1b76288c64082f514bd36ee15a8087091e3afc26f85130d4a0c748838dba9c07123c26f91030bf6355c8824dbb9c5a05042358e7f0ac636ec7014e2d89ba059c37086ed1c5a26fa701c4dd0c0618d478187bd028238c42358563206a0b740b791111c06270a888ceaf14bd441e043848f09be144c18e8ebf056a30e4756817f220e443c0b081a905b20b7407981cf048e40d429385630aca155c88851158bf6444e2ae8622a223008423580390441443e24784df220339c48808e7ea20f123c26f91069dbf0c8476f510d9a0e34c48868d188bfb09ec2ff85fd0d31443615682c119b233bc1078247178e041c611510b8caa1a64316827d05ba44260bf81b8a20f379c88151058c46158c23551039cfe39c409d9101808e055287fc4b3096a0b7a7f9d01502f21bec04a879302823fca87cc1af21f143f615a8a56a1f707ac2c250f9a0d6038287bc44721d211121b6cd7321ee06b42da84c306da102a87bc48902c2102c1d98020a1eb103c2068489098606b2874c4910e11438624883a0a0d70c040768f61035241ac23f84b521bf00fc021846aa1b701fc074812881c330e407050b98aaa0882858c1e904ad038607083a3987206ac0d48161074541ae61c8f6101da05840d4812902fa0214010503d9dc21a727d7c0e301d20082773c08500fe00823bfce8909ff1a64231cee70d350f1e2138462875308a428282b086c7127c1d383a90eee1dfc028836280e3108426784ed09fe059c013837900e20dfc3bb849f089e0f1c1e285c10efe1afc8584f63835e3d82706c1af05fa0ca26b6c33b0996361c3ac8fba9aab13041f4437785fa05fc16e437382fe06a2043c2b506e6021c1bb8a568da711fc244839e87ef18d47068ea886e70ad46aa837714a10156265844b09da052476581710dbe1b8474e8dad0eee1bb46ca878b032a0624799907707ee015404c802f020a0dcc1df80df067e1d1c3694d5586ee0ad4848895a81d70db4075840a932b002413e4377932a3c141bb4d1b8636431a63bcc77184e0a1462e472f9d661cbc85c4c4d849e06b21bbc377132d27ae75989ea987305ec0af81a695bf0794159413f82f604fa523c2fd035128fe0af8eac8ccb18d43eb8664932b0ddc0438fdd132928d62d58d6c86ef437c1bb832121e91c9679c814d0e49261e2c7807d130b1b1c3d149458f123aa2492c14709a2248e78e8f0c86ef437c1bb48ff806e03221bbc1471895021e86f82b5010e0c6c19081b311fe0ddc491892509c6291c0a38f1b0dbe1b843938d951e7227ac85c894513912496312892492db183462449259e36051c3708d951e7243a44f44923836a05c44928a4714aa3c6c78f86df0dc236b46ca81951e72248c54080d71b0217c456f49459d2a24e63018f02924b05c40da8f1b028e025437082f90dda365479c89250172061a1bbc8ff056a437c043831b064206cc4c2837712da19743058625127228d44cd493985f235521bbc93d128a18340a584f11c420ddc26989391afe24ea4b6ca5512da180c30689991d2e25924b6c4f3147e138c4b68c39029641ac710837709a6261c6bf898e9873138c52a899b12ca193c33d855d0c4e17ec16e816f1e9640c437d4a55a1b6438480a496d9d2a19e4325827b12da266c4b282f904d6346a4b6c14b20d63134179896c947f269c8358998930b23fc15a808706360c840d98a470c4a40f44a1899909e618340a58e2106ee134c4c28d7f131928d60a58fae91ff0ad447f895a943f193c16e490589821a6a47fc2b5010e0c6c19081b3120a26ec0da88ff143e1be437681710df63a747678a351afe28fa523c4e320b1287e0b88f63202a065452a8a1f01ae36042f88a46920b052426b82b5010e06cc0b38e210dbe1b843048dad0dda26fc15a90df010e0c6c19081b502e206540c48c39120a3d8c2719059120d30e60818c38a0b33b44324862d0cf2416433d50f5828e309a879c149184d3ee60b08fb8a1e303b40d44ed589c2))) (q (q (ReplayFast.packedGroup 6 0x29341d585fd1aba2c6c713c32921a206bc6ad81851bc1357635186490d3619ec2d581cf045e006c5ac4b1b998235745ac86490d461a6c768867b149a2c6c0e790d09b7710bc2874da7980608dc6774d5d84d21acc66086490d461a6c768867b149a16ac58d801b045e4342484c56503b9238e47180bf017224224b1d08f0b2d238e47180bd12c5330627386a317c1325e65a8bf9047a33f2639c243193d304602081da97c30c9415dc08705752d66768847d0d46192434d90590cf6186479846b39da21a8c324869b05b23bec0e785b70d66416258dced1090611f432486a309f2033427486bf20b12c5602882ba949b16ac2b083ab03c51ace23e864909ce186435949b79ab63f8230cc4e70c32369c73846db8dc21bb40c346b38d66006c36d486f8dda3eea405d0bf0c711ace27386491dc218643598674900f07fc64b46db88fa0eac2fe8ee1002a025a35fcd5b21be031a359c47d220239c42af85fd803a007c770456d8ac207721d5c00b001a3b821b1c4db044f02fc0c7419189be123c2894187830e12740c8409782aa0084199846a80e7133c7be406f8d361a743178e8880a31afc19c83330ada0eac6dd90fd044e021c22c82b503e6014449a88091016201c47087090bfa254c3c387890f16124431f834d0e4e1e4c74e8e2d12aa18d431c816b02ce12d426484e7084a01cc037895d0c0a0d8c15882b3026a0b940a78c390352069c36d80610d66025c01046bf8ada36ec87e8087056a1afc07f87090bfa254c3c5849110d71e4c74e87c18c6a1f040b346bf8ada1afa431c4cd0a01214618280e0901b127c3a8456d80a20ad44818dbb21fa3aa43c58e9d02d601dc3d781410f121bb41d58227010e0ad41fb86030ada2034428846f08fe218a2b6c3f71d521e2c74e816b00ee1ebc0a087890eb21bb44db84910c7e15b44dc48519b7643f4754878b1d3a05ac1d588511b7643f41fb8603010e1ebc0a0886b08fe39fc25a846d07563aa43c58e9d02d60144437831d03522f5c50ec0431ff121be5ee8043019231cc04f8107182121ae15a80871b7643f41d58ea90f163a740b58077101a0fdc30187af02821e2437688631cfe12d486381a690c73ab42488a3b143605cc8568851821a31aa406cea90f1613442738e2d08fa11fc2488ead14363b1c7fb8a3c8fdf1e243ac86ed09a235722e0c247044115b605d84d10c0611bc19c8d5c87570c6c6dd90fd010e0ad40f983ab0d7e03fc384856d1016201c2fe89530f0e1e243c584910c7e1c9c3c98e9d1c5a255431a816702d613242738efb084a180c0a0895d04d211bc30282b1067218e41b1c75909da15142b783630b1e0f143ce85c10f011c2621380771c4d1afe15a805111c10eae190831b1b7643f404382b503e60fdc75487af00a215b4301878b028206e415f817f0f263a74428863902d6161c03686bf0fde0eac48386551b02442c7f282df0b6e35cc23e8ee104aa11bc2b382208d7f36ec87e8ea90f163a74767856d0636021c15a86bf056a28e235fc78b0f2618e42c386350c063a740b5806d02ce05043c38727092238b42378efb069a0d2c13482b103ca078c110456d80a236ec87e8087056a15b44a788f90bfa13441fb87af0f121e2c30181410dda1d6474e8ecf14361244384846f1da628722b6c0511b7643f404382b50ada17f43c387890f16392437687931d3a3acc31a895f120e180c26881731d9e28f473e8eef148917f67548f7d04e62384266842712aa18fc4a9456d856a0c6c19085fd00a244344814051844e0ad402881af137d0ea6022847080a3089c15a89bf00a236ec87e8087056a0c1461c8f6108fe122c76886bf089e15b41d44721808a012423546bf80a20c1425a90f08adb0034835444f8a52002c29d81550c4639fa1d4cc3901c20554199880d08e202de30183f680a336ec87e8227056a07cc05b844f00a205ac74e878b1d520ea2227c1670f5e3a741d4c56d1269014607f83ab126a15b43c986390e56014424b844f1d8e0ea22b6c1af0fc23acc760894e80a3009c27687930ea218d42b6805106f215144c343ab804e13b426883f71d52050c76387870f161c9c3c986390a8a0ea43a8856d00a20de44c343a987560c3c22686bf04ce1c5c38e86b707511afe58d832116b102de6dd90fd044e13b404382b503e6270c437886b12be06bc26883f70f5e3aa40a18603028205143c4878b0eb21e4c74e863902d602dc3a88b2f063a43e205bc06d0b0e21a443680ff06be01441bc8a3d00fa124431f8f970d8611bc1d08a45149a1acc19c8413016e361a113cdbb21fa0ad48838dbb21fa218c267822709da021c22c82b51efa1e1c3c58dad0e4e1e4c74e9015075618d40b3816b0c06050488882e50e4238b4259846d0d36089c04384591b7643f42768863099e3df43c58e9d02d61e1c6d687270756059c88882e5056a40543908e2d09661a64243879300da18e42c38a410d7e104c1c083a114711c8623e86990e07195451146bf810e11646dd90fd09da218c2678f7d0f163a740b587871b5a1c9c1d5816722220b940a087930c72161c31a86050c0e180c11384b30d3211f4316862f08de0ccc35f81cb0ace397a35fc06d004e40540c981f304420794158813504521c8438c86bf0e06053c0e18c63198206e409280bf17c1218e15a8a5d1b7643f415a8863220d) (ReplayFast.packedGroup 6 0x2c5e14882dc960b2cd45824afb962e2bec58e4b0596762c141008b5c966b389c5b18b1996320c8459a8b5ca0d712e425b803720d609740518021045e09d416e4b6384262d8a1aec0430abe0d7282ec225043a15ec0f4853f0042155c01f82aa96fb01fc82e4b71912e222c3f3883296272c4c5be845b16e1449614a82dca247094c111512183a2073c1704505838a141257dc20115f52c6658c8b1ca23f048c063511d839e08bc29a8020967308c459c511b8016033a886cb79169e08fc59c4cd180823342885c55b220f01040ef50fd8bee08a2841cb0d167208f45a74b8b8ab60864598c03b03bd084e1098b30969301f43638706968314ac2e84b2ba106095a58cc1f3162e07d41018b1916622caa59ac1f3167607d41018b4116622e2a581cb49166a08045814397872e023a0f7c52f03de008287cc57b03e12cfe2bd8596967b1abc33c4b3396922cfc0fa8b34966315ec580c05d03e12bfe14782dc95fb2bf459e8b0103ee2cca57ecaff03ea07ec57e4aff95fe080459850c78152431a499c7e7126543c61b883b70881431e27b84fb048e087408e8d0ca17f03fc0dc4fe3843e3f8c12f4de59bca4162713ce27164d42b60278fbaa11f13e427a86aea0d713dc27d809f20d5420e2bf85f2a0d7045c686505b8ad6163a82cc0531f753fde02981e69fc715d427b84f90b5617ca7ddc57103cd3b7e04f80fc9da3014c2b781e69cbf05c426881889c4f13d427d81ba9b6b079c6b6c58f1a8b1e143884d0d80b203f25b1cb631692080c59a4d0b854a119c1514d09805e0cfc6da80c099bf36e41ac803d044933561c88db8986f0c0461b4c4586c2106c1fe4c37835e43c25f7c5fb04f914b62968d7097c300dc08b8ff8957b2af455d841b15952af620b842115792eae1a783e8974713a47f14115883204525acc139014e00824b1cbe91946090c68047b58b621a6e2b085d0812f010406740558242049c1f540138d46025c33b801300aa192433d84e71981025e04b84e90026015429a85270ba1025e0098055001a007c00d80151da211f432486a30d363b3404b469b8c921a8c33c86030026293402a45fd89ce13a43da44638232095a009c463039e074416c81cb003a002c0098ed109061a8c32484f917de17f4713867a8bfb002c00c84e9019d118e0e781cb03a2004c5f783ab8016006406340558d462d6423180550c362f8202ac6a30c92118c66f869b064a0ca476f84e30be23b443178b59010e258c2b18ba3088201541d585fd175603345fd4bab864a021c1948ce917f6048405180cf007e2eac6648ca51a12343461b8bb91a16116c0fb837d14092eae66a8d351a8a3114342845b14192e8e243847d1745158e2af85630ced0156351832506523b7c27186490d3617c42318cdf1da218bc5ac808712c6121c23e805517470e7c1cc812708890156351832506523b7c27186490d3617c42318cdf0a822d640438ba3035e167c5d58983157e01545604bab8b1a25245078a0b141a282405f84211ad92e8e351864908c6337c34d832506523b7c27184b51da22d6404383ab091606e40d6824f019a369a403c807040607f41038ba2900f201c10281f917552e9672f8d06900f201c5d24e5f997e08f460143ab8c5a397c33b85ab0755397e2b2829d0c4d33a66748cb7046233fa5fdccb717f608f467f4b598c921a8c2738ecd16b1337e27485cb0cf52fbe6548cdf046e2fba6d3cda7197d31ce155813b0501118e76886a30c92118a51aca3518e62f9411c8bde98e708ec6394a3597fa32e411b8cea8bfb1a8c324869b0bd23b442fe8ee08ee306b40dc45fd8d461924768847d0c3218bc34d8329064a021c12481f1000a003c76f84e9019e43440ed829d0583158433b40139da218bc35186490d361dc42d582c10756004c12481f11f76001400785cb019e4342009ced10d46192434d87710b560b041d585fd1d9a09a40098a35002617f4351864904d2073c7668efb20b619e4660c603149b20b47ab88b6946b08bc72f8007002e186c66040138d46192434d8ed10c5e1dc41608dd70b560eac0098a4d0bfa09a416c8cd5146a0b0400989fe946b17c42d5862f0c5a121c23e86490d461634538887b10f23b8451a861b0abe19e41cf839909c6111409190d085831a8c76085fc80271a8c324869b0ee216ac52685fd1da218bc15f8ff70026397c1608ec103e13fde15f86a30c921a6c3b885ab149a17f4766828304d23b44317861b0ac20aa4152805111c607c4160822f1987001c00b815691c7001400881568ee31a8c324867b09d23b4434d85fd1d9a293433b84e304d23bec30d87711cbe3fdc4718cc305813fde35186490cf613a4768869b0bfa3b34526867709c609a477d861b0ee203345f18cc39d823eea3b8ce5f0c0618bc316848708fa3b047dd82c10b2e29d453f896910f621e454180bf0bce29e420b8d6d0ee229c419c839f0732049c19442c18582330a7ddc62f03e217a40094a4d855a29327b0c1f903fa328a798c01b001a033a72fc1cf0b6e397c1174eef830a131a009c013002a3b821d5c5610756077a769ccf9196208fc6974cd18ac2077a160c2c119a13b0615a83249cbf006c7704d5d803a002c660c15705512c6e0438324949b1a8c69846b3858233ba2fec2691da2120c23e86a30c921a6c27c86b31982416433d86190b56)) (q (ReplayFast.packedGroup 6 0x47de178863d1c7547d6176871a89a70cec26943fd874e0ff2269c4d308b947b68f684c69ac713646b151f38c36185429f5031862640c439e51f18d6e1b3a8f7c4930866143a8f6c6551b3e0b7c8f5c5bb076947a620c8d86a3cf0bc47db43fd88320ff28e0cfad20e937a62478de8a2d347048b48a5ca3cb124c1b284330735376619a8dd8a3c70de43a850418c9e0b7c11685d09f0f112c7c3863506be41028f0c0771bf5477e24790df0c5546be2af855507313e1e31a87bd0f8a36546fc845d1f0e05aa5c9c6cd0d890f162e283c48ec3035c1b0876102d52e4617891ae971b2e445c9850d1719477621b80ea9c57052c71551db846232fa8ecc6ab0321475e2aa8594a3ab0e9c411517d89b245f238dc7931d3a1cac31c863502ce05ac15782b30bee04d438d51d38a0a013c2c1471b84521c6c2824e9b89b217141898e910e7612a474d43f38e160fcc11451d18c36185472e51cf8d621a628e6c2ed0626472e39c873d0e4e1e4c74e82af0c6a0a240b34435886a36628e4cf191569368e04483a088e70e9c3af84ab08e6368a8e3c5290a76188a8e2ccab1a1e0a1461f51c38a4e14e431151c1a2d2183457651bf8b0207c28dec52f0a7218c48a251bb8a5214c42ca51b98a4e14bc2ca51b78a5214c40e681cb0b2a087a8dac08706551a1e7248686a037012480d43558ac60d528d9c04503c146c683482f9055d46be31a87bb22a336b47249150a35b01148654c7398e60a928d5c5230a4a196a13fc13b04fd46a629485370ba1402e80580830449469e6dc8ee48c57123c6f4862b16650d661c887c906b1469632782e105ba2c0c18e867aa34716c411751a1844a417c8cf4fab8c3a3eaa8cfc225043a15ec6b851718d4a0bfc8b885129f4b0e3c7d2519d82760b728cdc0870645466629185330c45462e8c59112a32f016404551958a4614cc310519388f2131a8c8c4f91b5e028c2638653045d463e2ae855f08e1463623e869ea317149429985cca313105c431515f9d42457a812c0a3019503960729024a30f15940f049d79eee275a28fc2af056608a42b9851e88eb1bec23a51858c9219ea8c1c0a904bd03e607c8020a3030bfc6c0500ba01608928bfc625188145f63208d62a017402c0464fd185ee3f428bdc2b5064545e617f8fe4a2ef171405e83c8a2eb0c0c1925173882e2a9a807c39f201e0e728b8c47d1fc945be2b28622a2db10342088365089116ce26385b322d9367e27c86551b3e0b7a8b6c5f1076945ae47b8077140d45a6304860b14a13eae73f84911f55459e2108918a2cb05ac31c806d0b0e088a8b1c67d08d31244234516183ae0aaa8afc4cd1ef9432686481669dfb0c4c748873b095238c477e515d892610cc719515b9cba1a7a8a4d14918f538e61788e3922a736b47249152a2b3099418c515785da37ec31a87bb0f8e36b43a08199020e0c5a8aad14d191140b624d902ca2a70bc48a8c6830952065a8a7cc6b1a0e143467e514d9a9a143469e514b85d235e480951499a4214346944e5b8d42396a3ebc7d70cbd28c6518860b0c1228aa518ca310c1a2ab28a3c22f0a46078a8a2c33508a6123280ec9830b1a25225f6c217071e012a5e6cbed08b62f321b4c0e906d240728a1ccfb1a0a116c61a514180b200dc047513f8d621d4a411c44b09a61dea40fc81f1046008228fc6bb0a3d44f615582a30bf60a0289dc83f1082008275cc30706e5399675c847d1cc93f3e07884351f9d44e6324869909fe11f430c51378c5a09f270ec6091c3944d624984330a2144ce26c833b10c944c60d581a908fe12d4288512f81e217c4207512d89e239243bb84a10d0544ae21b851108f611fc20584c30349431626990c49c6b05e471a47b18c1e1ec20f7c1cd03dd44a601c808aa1a708c486951278aea375a6ddc4e11b7541ee02d907a812f028c04b4b33891e2cca745c1b31d1518de15086369e6b124479a42eb8c8e0bac34150c78c9e3b32839c2771d05101e20d836107f502ae26380ab080d285e50b82aa9c333864254878ca0d705fc27d864f09d2131a82ec6a703213fce181801290cf0bec19148599fe6216430488669fe7183430588b89c57183c7154fe38b8a22a27bac333066e3dd2772c48f09be39c267bc337066a10dc078840a99c70ccc19b84e1087a0fa2664c333066a14bc2938493087e0e641cd80890b2d326e27085129763034c5aec06d02511a164038b5d0d0a326c1008bb0994b0b442634bb996d6338c11f8cda96d708c411c8cf6914b193c33d489b8c9e131a44cc899082e108444d4899914a106c44c4b63882a41ca5aec807177232940fb8cc8967705cc3d34b39817e061a59ac23f19e50ece07283b308152cce26f846a963b0bcc7a74b1985e63fca57ecee50c712bee155855d142f0a8c2fd8620895b2bf471384b9096e12b423c9083221a2c146f78b03064a0b7413b8a170a4e0ccc57d82990cda11ac3104afb942e0ccc006910d21062c146f784b70972389c58182dd04ea2bf42568479055639c40ab4a17960a420c051910d142e2bf47138b030646431c7f1824903d237bc25b84b905ba09dc13a85b1039e41ac82e4a179c4e420c8868b0516062dac57d84f909f626c417c8a16960b2d3c59c8b4496070bec6f74afd970a389c1908b2695f7389c57d8b3316322bf257dcb05166a389c581832115f5) (ReplayFast.packedGroup 6 0x21f64118e1706aa21f4531d15f153a2a4c55480890292298c765515f9c2e456e1aa83ba94d33b2c548487d86aa08a443e8a9d152602248ad8a2d028e29a28adc0891b8a0504534c16714c7136c0b886df0dc236b437681950312034c739487d94c60d54114921d212e2a345148f4f09ce192430e8d7d10fa05048af487da0e621f443f82e51cfe463c23e915a94c70d545318a69153a2aa426d8149243d29a67548f4f0f121bb4855814905e629a2531c355240608a45318a9d152628b426d8dc50282487e3d482f314d5298e1aa82291d521e1c6d68a63243b1244754878b09ce38b28e4d1c914d5208e70b835523c62ac4268850314050ee61dc8822a407051c84b8167153a29ac37084db0dda3c328f1ce1706aa478c1dd8ab0a3c7385c1aa822915622a543d790970282371451751cf8ea21e2a8a9ce7f08e212446dc515195723c64536514b86a211c271dc41b154d385e1aa89788ac7158c7ff4d619c7645441894c8f808a056a638ce1723ae35c433a43559c160d548e789a509e60bc48a991e30f761b7c25184a9243a18e2407c24318e11db6306876c86ab08a48e7880f06e2267435081911daa0d544cb8c8f1315203e8a5864905da0afc9018269101e35828a5c2ed12d2452c80986fb1b5a1e4c3c38273070218e290ec16b0d060de481f50198bb2406281bc7370e2140661b082730f0e1d7c80c473fa06e1cfa8f1c4f322a60bc43f287bb0dbe065c250863902d6478c37d50cfa19e0c4a90dcd6f0cf9486603d914aa3eb106c4c951cf9c16473411484e31b3a260a8e6ce0b0f5626720ccc2ed03313bc67788e7ea19f1ce439f8e491cde433a8a8c73b0dda3cfa888c61d1bd144161848e5b9d7611f472d50c18c0637a2827c141012940b60b8814701293fbe0fd90ac9f670ae463d4fab8d5e32327cbc1d1039e0b626b0cd610df647348fa4f0b8c3a3c2a73cc4e71f5539de2538d609b2f19048274c7f8d62323263cc0730f121bb48554c638d5a32325aec06303e125f62af855d1ce120568a881970dbe1dac37d8fb302c9204e01f81568ecb1d94380819484530d3455b834d102a05c411488131d4a123c4be4813902a05c41a6881312fb3bcc5554813869a2a7c40a81710452175c209881292e73c747c1496f8abe173a40ac34d12f108a6114834d1561204e05f85c50de61d0c7f7902c8de7137437947dda1d20a7c73e46f38b8a1d0c1e2c6f30cc508a611481711d521e1c6d681950f121bb42688e7907891c6621887dc878b034c754878b1d3a2d740b54229869a25ec1e280730f163a743c987871b5a0d3427e8813045213cc0b3816b028242a475186350fce25d4301911112fa139473f82e50caa11f48e743c5869a485c4b0422984521ac463f42299cee08a21ddd091155508a61dd83c5102a01cc3c58e9d02d605c43c38dad032a01343d7814502860dc407f86b105720afc039878b0f260af40f9807d0d861b1438c87050c6a18143038229038631e41478c6287770f1403987871b5a0d341dd901514c90eee039834d0d622cbc53687890dda05c42798641077642ba1e2c815069a25c41e2904d12e90f161a684cf1efa1e2c74e816b00da1e4c3c487592382050424886350c72180c2c3846f1f2e0ce44b98417074e0f1240ac34d1cee20544b780730f0e1e243c587590f263a746cb90911536220c443910507ed365e8488a9092df25c44ba8d9712dd39de14182b8902b11641a690c1102a01cc3c58e9d0f121bb43c38dad02e2133c0b5819500da39da860c34d152920562678971102a204c2108f7d0f0e1e243c590c10eb21e4c74e9104a42f05e41798e529b17362c85752158a56173a909ca71083629e2908c5370b9d482e1a883ea9af335e40ca4e2b89aa38aa8fbc43b068a0faa729c4cf1ca5470626790c894c7405453151058c72181430391049f133e24163515780b200827aac3151eaa06325eac0bb17a9433e8678682a047408c1f5434d9c160d322bbc5771ae1294e21e85d68e87136c3a1434d869a268a3a1c0bf03190d367058a53069a0a0c17682bf23ea1d0a407c16f1db10d361a680730f0e36b43c58a530506381c826880e869b381c1a689669f5b187c7c3c34f08e1180630b8600901f3a740b5816709e6203c176911087771e1c3c48e3107752626130826511ed1d861328314869b0d34705876109e63e144c191c1132d239e05c818c8ec3382c2eb843d1f0a0edc3b0434da3ee382c279834d13121354304907522ae3eb44738f8712fd47de705834d09b213cc4cb860922ae44cc47589831f0f124c21f8f86a3b3437c064434d89be123c1768e2d0e85012e1a687c921be1c840255027882a409a529d1cd23ee482c5308a530fce2962529d1cd23ee0c3c90591d914a629848a986df1d9625728fbd1f724213be626a8ef8a423482c8e68e0b12bd483e24084c6a41b2aec2c68a08a41747349058e071c16253a905c2ed06123202904c42f0a21481e21f85d6889f00742275205869e3b922dec3af045a16f2901c2af0e5a39bc37f8d61093a3df2900c625098212cc81a834f0aba0fa28ffc63b1c293bf61768efc8ec3104c4c5898311d610bc03b876113253bf677e849d1d210eee26c84ab0776198a6f6c46b1bda39fa8fec6f30319405e1af9016a3f705c478f51f9891644fa7f8c0bb1fe230a2734ce6902cd)))) (q (q (q (ReplayFast.packedGroup 6 0x499e6938289187d499665582871a1d3e2e7c58d26a4c70bfc0094a478366291a930c2fb1d8148262709208a4bf0c8463542e1a49e0b8292ec0bf0b8a2ff26bac6411ae9496e3018e1aa4b310bc50040ab81561a7a92bc1471ac30bbc6b05255a0921f1a929c4cf0e7e3b1211cc23919dd41b6836869ea4a3028c84a512b89be1f243154863882e218c89587869d4f069c75381aca49f0bec1174917a31e11c473f83e509223ffa47ac8f500f601d448b43bd877a0df419f524d85aa377a59fc3f9085101a62ad8b3e80cf01a40f88067091937966f281c29a2f317463581f518c930f661e8c31197a0a246544c3d9a2e30f41438c489a2f0a2c1428d16a49704145e952498aa20a2c01881c2a48f001c0ef50f5861a17c407d90f4a48b06c428b5243887e124c2875241860a004a91fcdad02e241420d2c43703491d2e2fb874aa47b32fc62582851a3148ee5e3837f1a71355e14c8d56a4730e0448c5237827206127dec4d102e23ef42804e5f89b613745694dff82e237fc72f523583623672709ce131bd13136185817f1fca36042458c4c83c300ec2ad81e082b7115c228815aa46727ec2c68a38a46317ec13d522f818a04ca437c4d9017621bc85751b3854246ca916c04d004a040403e522b8a8615bc1c0858ea453151c282833f0e8e1c2a844c5530e0a1d1c84481c2940b3c446f4496392c62812913c30b02fe47b632a84f923d94896055906ca307460c1174d7b82fe19546bd8e80962f449458b821e8097124402552238b7208ba910c6091721487e26e86ed1c623e0c8608e58a43b1bac3e68f831f4243060a090c0a41f1a940c851e38b6216b416f51c9853a461a8b0c05d041602424b1d16112c608f45fe5161848608fc5f44a05997228144b1515f8b020dba8adc64909c61a8433c5151828e1ea28a0c4cd084a1402895c4ef099a40aa88cc4e70c9219d281cc13902a92c5658a82b8834b03bc81c81b1096212d4205848903490bae3c38e4905d61e2c177871a9c4b107c8088e24a113052c1a0507f86fe0cfa531ca63156105360a68bcea0931d0476250118ebe36b480842bb85760ae21b4c08906d139963508e64a07306c48954fdf822e450235fc4510d7d3f4620e91189c833e5c720476780561d9a4b7c96f07d53e1e802869c9e7b39247e847658bda193c8e882772435074e06b876503a53c1e2f88e729d23058c1b74e73861240ba3e7ce91062612a43e7873a9cb715943144e3b8c7a3a3a502c24117bd23d647a80771409385e02281e29b1b18dc8d6867c9b1315743144bb1954a341a597c4951f0e078a58fc33706660fc2552c23f197d2a8e2f88a32816308ac058449d8dbe3a746d6878b09392a7671d8a9495370ad48b0449d9efa12740cb4a998082409254bc45320fd1a1e3438786952317642034a6394c62a52534cd4b19da08d46824a63884e244a519c0f1086310c4500c3ad081921f63208823899e01cc6c4866288bb132c22e481588ae115414047a5875a483c208477989ee3c1a3b1c35108d51c06049859d0d0903e680a8a0081eb03d407c46fd8e8e1e7a34bc63909e7161c82443bb861213fa1aac4d12072397a114cdcf1fbe0082095c3bb025610f42eb82291daa1a842748d9d1c2e05c41aa86fd1556135c0a484f315710eee38083bb1c2e05c41aa91e30d2e2aa455a84d7029213ce17c844b09e6205234bc3bb045204ac2748e170d2e193c1fb8603167911860a484608e030eec70b83550e022ac484b887c8e030eec1aa82290f4a472434bc3bb1466385a1ddce1706aa1c041dd86971eb2422451643bb8e02385c114812b09d20d541dd8aa921de0bcc7ab8a6b0c0641cc3b18d7c87770d5470b83bb0e03385c1aa87011562425c517470184520d5470b812b09d2187438090731afa2ac47a7876385ca172c2e48649111e224c6b78ee10bda1a7a380c35515620d548af8e168d2f2aa484b8a2a844f002c00e8154825704ac70b8355044e1a5c3808aa31aee2a6a380c3551c2e08a409584e31b3a089c34b86fd0fa22aaa37eca971aee2a4234bc355153e1a5c095848f1c2e08a42718d9d0dfa1c0430e8ee51afa157c6c6470186aa175c21b8aa706aa08a42478e1709c6136c1b0817109e628bc0a381671e061b7c37086030eee1bb48818f3d163d1bf6113835522a11a5e095848f1c2e089c11484e31b3a0d5454b8e2d08e9089e11484e31b3a05c41aa84f30c921a8475d8e5b03221454597847d05ca10dc34b81970bb21be437d86fd0e02365474e8763044e2a3454c83610ef1089e5349027154a0524862412b9c2e0d5409582271046298c54e87d11551298e70b83551d521e2c74e8ecb21462aba411ce17104604ac113835514c5089e0b8835504522ec454e8ab509b63c6453587a5145a051c0b386e10dda089a5d8c355212e21f411487a514670d5455c8e5114d921f68518a328f4b1abc86345e79ab6033a095ce1702e20d5443e812b22b62a745548149067643143d2876b0eea02cc6d686c1032a2ec40b2412b86aa2ac41aa9097145e48740b88ea90f0e36b40ca80d30f163a743c486ed1e9e0b9411484e70c920d5430e867d20e604ac0b28e5f00da39ca095c61d1d3a139c1b88649028239fc238918f02d611f41998fff00da223c34f812b0bce110290ec35522bd480e05f8a9ea2bf3d3c549c2f314d9) (ReplayFast.packedGroup 6 0xcdc229906b262722dc4688ed710594c4645d88db1dae20c2982d30511394c3e98784fd23f14c3e19b845320d622a432a8a9709ce22b48c4878b1d3a22dc765882ca61b22747658818a6170bfc352832499c7173c6715309836a145a44dc4f5066e114c271889a914313bc2258ecb0dbe39243bb8e4506c221cc98488a08dc71b8c0b3530989c64bb275cc1c11d714ad613e82dc9feb05244084f2588fe31525c6c45b188d2db603b8b8c948f05fc523445f85ca0c4a0aec15d10590f0e2688f2482bb117c0ae8b1d107a0f0c9208f5b11b10f0e456815d02e6234432083c316da22a21e1c33323120f0c3c44b6d9ef62db4272930696db3aa45b6878882bb2304416845f057e003400f92b511a2348c3538ff5116e055c46c814902ba20f418082f5189d4ad64168333216622dc5998ee51ecb05043018f649feb138c27a8e8b25692db626e8333066e1bb4718818d1fea198a1e1ce310dda13440b98641215e218c33183c316d931562738333001a3152983c8b70c122342982c60911414bce259869e909b003400a808b0d0a21327c1c41f100118ce304863288bf4bcc41688b71f06117c460833316663b940a086031eca234222fc45f001a124419984e718ab11ac00f8c54a2931cec7624f83912641244164f6589ba3e0c37a87d91cb1315662a8e7088bf20b4449845f20922302691c333001a007c5998ee518ab18740aa445fa372227c4168173001a007c69188b702ae135c0a4930708be3d9498288a906fa0dfc400843d18a9348e199800d003e2ccc7728155053e347c691837b2291309606b8c24a56b192495a530789b60cec22f530580ee3de2981ccef1a0e08d46a65049a0923aa2980c21304bd4bfe3048888a5fb06c452952fb966618dc77252f989fa06ea97bc6031bf518ce3308e310c654bd60bc9050a4cb106c3fa4d27a4ca349a979cf7110591dce3b98ec4a5e305c473452ed8c9e2a5a6cbcea30c12365c3de4a9789f605fc54b41e1843207823edc7db0dd512de25e84b70919179649789f501ae2b9a2f1c64f25d914762f1851d0bc94bbe78e8186a5db3bec33d52eb89ce39c2974c4e10a1d4b9e09280cca5cb138c28752e39b7e39ea970c24b0649472610a91c8a5bf040c61152dd8dda42ba160c29d0582077a7a4cf531e914b6e5d381fb19313ad6180857f835e13ec0769285186e3d8c75a84bf02fa11fc24580670a5615fc117825c9d6b06bc0769285186e095c12f817d1d694b660e781cd01da0c0412b52d783624a12945d28b08fe3ab296acc4d25054b4e74c8f3785de1c6c79b503fa07e3aca896c2ef1d9e44b436f52d1a50e4a2a93fc30924fd4b1e6b5848f258d1c6e38d873ca59f3b2c4904c718c9231c2966c3a1073a0d246ec52cb8282059a964c4c307d14b1e71686faa58b38b43c551f9861605fc8fc8ea69f4f18e47d3816aa587357c824d0490f213fd62df8ff4a58335ec7eb52bf81f63ae2742c03f1d0a055a943c47f1ec53c260b892871e111dae3bb876b09a5457e39084948f5b1eb48af47a782e21e9a95ec00b044e18aa6abc5fb1aad4aee71e825c9b97192c6e58de29fd700e47f552b98c1a1c927b8cf711ccf399c765507f805641fa88cc61d2231451600a801f02c6451295bc43b07dd1bfe37f9014a56b006c00f8185152d0e2603d814907114ace18d8012a1d706d487552b192120ea40ed4e5785ce395a957c6031ead434e1b090d2a55b021c18d819087a7010c1e952ab8ab23ffa6b6c1ff1ad94aa6633823518d535b62b7837f0a9635b428250fd80b6022a6dac1f90ade014c6da4135826a43f2844d0890f3d4a9e01e9044a54b246c05f88eaa547319c11b8c5c8c5314cc31452a19b8214128e5c0cd0cff31ac5eb823318cd00ce22d80330bef04d42fb82890cfd1c6e8e5871aa53f0c4c3b9c7730e7916d680f85b4a18b36c42375027a04e43121d4c04907514a7617690eea5373ee424643ff86c210741ff5177874e45da549c2ed15253cce0a48f32a53306ec0955297835e4a12343c6871d51409e3b5875f204d1f2607680e121be1f2409440ab9d7a0c2c32a848b015606a291fc3211645429e0d783229ac71d0c2548d629fb313748534f8785aa3f62230c4d708c13cee0a38f3b030e1bbc3768e9d0e7605b408983189e77044408783191e7605b2482c4a903190e1619c83848db71b6c0b646d9920a3e1a08ac0bb247e1b6408a529582a6012a949c037011a003c064529189ae05240c4528f8d4e1452946c13b05b14a2e0d98ebea3d3136c05d91e8a513139c26347a589d21e9292cc0d30be24962943d23f0dd54a160768eb89a5b18946964a1d87b228728d9c565236541fe2a3907ea50705fc32a830b05bd35e60b880d71af14a0618680fb0d3e13042628411091206b293fc6a12271387626a8e1ca4fb407c1258c389ecf3d9c7be527b9b6239c2068cdaf0b620344117464d8c3a139c35387bf1dca19dc33c855f07ae19342e85279844a088c0ea81e9045149de74e8f1aa4eb05046f4527383a2073c1715271869a23ba4c4c9891406098c48952158c1618344f451958a42485286ad1951f8d16ce27c868b0b65434e78d81470dbe1b843bb86ed0946125c0c54c9f993e43548698cdc993f328c65c8235193d49be03a8b9ca4db03342748d5aa4d70bf4140526987be03327c5cf8b187d)) (q (ReplayFast.packedGroup 6 0x57441680711c16224a0d0c6a9064d01c60ae81a1105a14bc98981710b8601c44628eaf119501c622c8333065a3aa484b87870f121e2c3ac87931d3a428c46d87e907ee18e43e081670c06181c30284910282228c238858909ca01c445545c39c9e0bfc32a88ad034220b429793130666230475483f70f16180c3d787931d3a05043e0847108fa1244272869f113e226480c88a88a5f14e40d085270a5e188c199862116660a7c727815d105a05c498588d11d5e2362297c1a111a222b40ae876b0b8600540c9801b199203f4304852f0d4a3094400452f82ba1dac0c9849309ea14e4297863122891dae0ae882d03420ccc772800d003e055c3b59305113a05247238c2d036a1fd23b5c3331dca4c1c3b547f18a6a149c671476b8b86234400683331dca007c0ab91b902923e7c629837f18ad170e1998ee5116d166e22584ef06c21daa280c4e3036e14520d0ce4f0a02498c2e1859b02ba22b409587f11116205c0d087f28fe3393c28092630b8605740c9859b0256005400d80fd115a1fc406b830905da30323f8c15d0f561fe2280c5c302ba140446045c38b36393c2e187f109c6224c3538e95032233023f8c15d1c7223622e1c59b220a393a2cdc82d02ba382c449815d0b361f9c727926311b1166e2cd8e4f0c9e057446084e3036a19e4691882d1002180c72388b68b371a9c4608e4f02ba498c280c7e711b1068606b841f1f7905760ae887b0a02068441e859b104a22ec4578149066e114c83588a702ce1b843768b388b3706842808825118a166c76b88ae8b370684280883d0b36170c28081a1104a20f4199800d00360bf4756929708fe1fe48018de708de39c42728efb114e03241488bd48b8714040d088c5104a170c78b885a8b8720f428081a10b3606bc3fc8825001a006c9878501034220f42cd81af05061fe419080511a0e098c425459b918a222c71d91f91195068641e859b034211fc0bf889b0b860bf498983331dca379c80145c3912620f40bf889b0fe2170a402cb33053e3b923f8c83d0b360684245817f061635ec0d441a1891605fc44d81a10fe2170c32a8fe50a0e2a5a2e1c33311a238ec2e193108fe306cc0bf889b0666225440b8ed71112170e59985c31dc9166e41e859b0616195475e8fd7152e141c6c087ed849e4a0a2cdc83d02fe226c27d91bd0926123c2cd87ed1d5a35a444a8889112e0b9470e47ed836206cc3f98895111221fc80488168b3720f427d91bd091e124c0bf889b02ba22b42cd81b10a1614243f688b911b6228441747ed907a05fc44d88ad26220c1c3f887ed113a3b5c40c47f185de354a3f6c41d1001166e746883c8a0320f440d815d115a14042cd887308361fb438487f1186e3d8c40884b508fe4b146c947ed82ba21d42cdc501108a06bc40287ed002a0bf40bf852f10b234ac76081f10b35201642288ad0a0206bc43587ed09fa2014223884e90d7107c932484f89de09cc3c3878b1d3a4c341b0800d002a06bc0468bc10642007c0ab801b0a5e149c063884f10d636840ef486b866614bc00a81f1041a1ddc5c3837f171121663f68a4c909f285c4b1866d0555201617e817f0a72007c40287ed10b229323f6c8bb108a06bc17e817f0666003400d80c70fda3f5c23f9003109e258c15084b31df6449414b846e854339c4150846a909f14d429385ce8fdb22ec0068845035e0bf40bf801b018e1fb4199884f21fe0b6442190d0909f0ccc0068539003e470c13e815505c612cc2384843852a0a5c23847ed917621140d78501001a14e400f8527048e213c190859b00a20ad48e1827d03c643322cdc00d002a023429785270b36077c34288430e121fb2427c845117606bc17e850109fa0c944278a970caa1aa2427c00d0036031c00a808d0a6a149c26484e51efa17543c5879312c6077c111884d8b0e18e2422c2fd06663ab423f88451176400c6f3846f1ce23bec1488322908b0bf41b9929702fe140429c88450c9e4bb416e8e4121fe091c1918087051e46e44264845801a0054046852f0a4e0c8c04381f10b3621140ef8684908b2114826884e8a0321ac0bf8c370a0134ae29c801f10b2201632792b48a03462430188ad066620142488e7d08de39c40a084c91a563a842804d2b883e105c3fb4805915a3e0c4359189001a007c00d8015259e207c3f582730f163a7427e8333066e114c2658609105e17ac0b3906b100a116c04384451a554b3e754878b1d3a4b3c754878b1d3a1344006801b1d9617ac4228087261f031c05c8bf0a31346245264de78666007c6f3846b053e0c8a6f3cefb1bce0c8a8c4c491066616a423584c91c1d400e199800d003e05548e1846e9feb05243cc486b82ba21ac43ac8751fea057443a8ea11abd21ae199849110223aa4435878a9d87161c7d1481b907a206c727c15d10f5206e987881b1d86225c45d889502fe13f419988171d52393c3c582e50f263a74753847f0f813b0e27e930f103605fc76188311d521e443a0831305ca400c23f8ea6a00720c4754878b1d3a1e4c19987c09d87206c45d8ec30f0e01cc754882e9d8739247228ec3105d22ee27392ec91030c1c753481ba61e22b498a881b117622ac8c4878b1d3a3b2c418481ba62a22b4006801f0036005444090031036207c8c48eeb8f161e4c77582eaa0073b0c440c881102e22248019188a62b) (ReplayFast.packedGroup 6 0x182470a41d38296183462040118c9200444d1415d8ab2155c73840119b3e0dbc59a86490caa0fec0088e57150900461ff801106de2cd40da86a5028e192432a863b06061a74146817102ce1b7c6d6819501a61b640e9905102ba2432146c1470ca6192432a883f1082273c4788ee102e609ac78d92b90dc227a4376872318520a344f0860324090ffe00886a506de2cd432484b3241e144c0ac8625057611f434e82e5028e43b490a8c4087f70dbc59a82c50c921954537815d13a90dbe59a82c506de192432a8a6f0ca209ec6bd436f9d16192459a909715e5074e53d8e3513c900463248655151219246cf82c500222acc6f38173166a051c349868b0bb213047808aeb03a624a40b386df0dc241c43af86ed15c63c340c38499115602cc1fd886b06c22b0a0e9c0110c92367c72380110c92367c0b98b351e022bac6f381470d2a1764262863b08e6074c56989ef06de11fc24881ad1586034c03b83ff1e8a05b21b7c6930d2a17643288649098212f425984f91bda113c4be834f07e202cc86f818702aa1bac09b8d730ebe12340698fcc80231a4c3458b350ca2192425984f91c9e123c3c6844f0a4225f41b784b71b760d3c00844b7828e192425b84db124512de2f88acc86df12cc727848f0c9219443c6844f12fa148434581911bce1a4c2ec8b35058a18ec27c83f5096e37d4239801115423a2c0da857c8023123c26084bd096635fc1f890df02aa004409b836e8afb27840e9891c88e705cc26d84730dd63c320e9c1732022074c37584991e1912de29084bd096644047388011026e0d2c1b7444f8966192422790030d2619443118e89220215f409b84b69c9f192459a8159028e0b1470981730c923a2c780815d13d1386693b86ee9bcf2cd46cf81470d160b1432484b3082638647278e5f0f7e143c0ac84931c2606d46f3841d1589384e3128e129cbf19245794e5782ba27ba727c4131b3e1a2c32484b30a2a2bca70ccd9f0d16192470c8e478be22b8a70cc413166a051c1628649096614543df850f02b2189423d8e13082605cc0a3864909823a2c0da8de715ca102c06989f3032a1be437d86ed1d3a061c08781649c2728c46244de782e63c044904da182420ca26cfcb350c9219544928a889aa73f4497a4b358c92297253ec2e71a610b1632a82c5061e0ae46a982e7144524de0dd8c8c858b0c3c16282b91aa51e362478dec858b0b9432a865104f6395c3c682c50caa194413d8649061e12f425984f91bda29f47388333089e0ae488089371a4e04dc2b385811d1129f632486510c4645bc2ae830f0572272e6558b351a4924de68782ad19991ec61878fb28f1b1954328827b0c920c3c0ac82b90c4a499c68742c585da1954328827b058a0c3c26289cb0f1a0ab415d8d0e8f1b11fc26282e50f1a069c0d68655061e0b1417689cb08fa18ec49b850b14fa259c3d8896494fb38647878a7c926f1a7412a8cd88f1b131432a830f058a0bb44e5863b126e1e344e449cb88fe0b942478ea72152272a6c9c4dd0c7612cc3768e310316381433046ffa48606da162c6ff0caa192416282ed05ce273a162c2c50dfe40b43248e4b13de19544e78173061e19442598f0113d209fe2478ded04fe35ee15c8d2a9aa734743468d2892df158485c473592de174a37fc30d0caa194413d8e570caa192454442c58caa1924328896b04f60b9c1358d13058a0c344a142c58c9219544b5826b05ce18ec0bc82c50dfe1cd2695c26b1a1d2bee155866d15f533de1208b7699c70a745b04453839e115422985b10ac214fa66ec1fd1da1333e2d58cc98aba19b42e74cc58c060aaa660c55b1d6d329637e858e991f114422b8c8e98af0dfc50b4c5392b605245284c2d809a041c03e4c25806e114c22b809f22ad10a623b919285b70cfc16d8428981b15c482c90370bc12fb638786d701bd2fae6808be9047633725eacdb9236639c2202c40508112aee2138aba880b13dc2408405098d2f463c98f6e979b290451c842312050b4e1698ca4977b0094087807c975b04ec0ab4b89979a2faa5c3c17f20ad2ce61bf8340877719541dd4b2f822648e2526c30b1af521460d78850942f00ac914486f884a21ba432c4d510c91dae26c876a8a9f064c97c40338a9e00ca46cc4cd210d22ee247912a877b152c1de43438aa60d0a45cc1b325150a2618e92ac826b0a2409a48af8b5639ea456c03b22c122ae2688e5e869b19741a648a399ee01c2450c03b2391227605791ea91373dd4038489989ce458a239c4ef08e5225e002900a8437086c5f6489589ca2cba43ac1831b3d21ce03f8ef490d713948fb47d589be477a1a1c0350685129684d9014878b136c3ea84a7094a0f1461447d589b602ec1e48ff10eba12a43ea866290b330a40c384a90282384a427c17111cd212e01b9032908b00dc051911e907b011414d81da9037010c1ae83e521c2411240cc23f04822f423b1c4e50ec520464088bad198a081c6674811902207ec0fe8bbc90232ed40ff8cf4900313ec2638485034d18a629186288ff3105c48f47f58a66148c14186268fd3073c003801b01520e8a3e0c1dd03b6148c003822e8ed710648bb468993aa18244e845c39d7a122c74045898be24a02297c30d0be203ec36c92810d1241b2196c4871f690c9e0d8843d2261057613582f302f2454424d8ee880e3))) (q (q (ReplayFast.packedGroup 6 0x5744238ee7043e1eb483d817d186d0d66227861f06b2467a2bbc1b5240e123c26f886b026e113c6958051241e175c21b845109ea2ccc7728617233e0c8c2bb830120f515de3d68577043d113e6dc82a0826f06d4903886b091e137c695805120ba384c390862b241e175c21b845109ea113c10f87cd0f5a04dc0aa47ad8f5a160431847cd891e137c390862b08a213d429285330efe40d43e6444f836a175c903886b091e137c695805120ba384c390862b086e114427a8db91bea113a695cde7036a483c71a8d2b13ea47ec4d247218e423ff271ac86b1bce38d426c860b1e4538d67b9898a9c27137c247903b02ba1dfa6facee50a6617e43e64bd58e422f548c391529bcf06d482e886b1bce2a2456b8e1313e637d44d14e13836a4a126fac14706c705c40b386e10dda0d8a6f3c1b520ba0afc4d181b520ba483c544872915f13786247918b12fa1dfa695cde1057e0a0c0d28071035e379c11381591cda123c26f81911a560c743e44de79bc20afc14181af1bce48c46f482bb18f5379e6f081af1ca9378694b8a8a8ef313843bc4dcd839e07446e64d9f96660f643df4d9383a2072c61e4d8f826200dc09740eb81d60eb46754d7b997a341411e8c009aeb114486f85e698d331a465a4d2da196125433b4d1199a20ad48334cf583fa336a675c005001e033a4c3c04f0ade261a66dcdbd1da132be1bf86da995b341c575caeb19dd32762bd8b5c8a37146c2f04c6999ce08c467e4c6198ba314e633823118d5313e67791db1a0d102619a8337081201c2620c217221530a66798bf1048234925f5c2751b912f960518def17a7488c33d4bb9814620625d6c0a3045d192e325853e9757028c9274ba9995633841188cf28c97139c32586130cf12e1e743891696d705c47339290968b006488d4b4189de475259acd05180208cc6764b0d8af6097a575c23318052b8e5a78b4504662c32566cbeb159a2b8c1198bfc95c733ac566c241046a2f92561c0170012033a4a8c451251123c64a888f08747407c1d148f191e23282550c72f12d1294e6e090ac903300dc067480f901e2064630823d17b5203e62d880f17a5293e08d926894531a9c76a49bb89ce11c24b2d15f1ce10bde17b90ee92a32ee44a84953801204f46f04951993a08d4657494f802e002406349458072055249ac241168d05e60bc8f892029248e2b29064923b083475849098076076a478cb6b19b521260a392ee908f014411247cd88e640e487147a9853a2422317c2ff0b2e1c34317902e8bdb17b43178e728e6705fc16f46bd8506014404946bb8c9e08a2252ccf5040232b2137c9b104de27fa001c3f70c72050c0b5804d00061af435d870f026b04d428282b084df485c4a384dd05e61ea4424884709ba0bcc0bc8641094a181430388f10f761b7c37587cd0cc6405437c86fb0e661cac6ba82c704de16940b58639028a42bc159809b009e24362b78fa891e336b480948e18292363c76548ab875a3daa435c1b514a521060ac8bad054920fe24192248fb3172c1f8478d8d6236023bfcee5175237a2392c30b170d1c8e2eb83210f7d1c0e2908b408db707fc359c02523a51a569548bdb18d208dc630469389c644d2329c4e51f29126627483ea87ff01c43bf85f2858b013c2828381004e160a146cbe1178d09fe30f8e7e8023004413f828d07fe0b121b7c4c109662eaa162c01104fe0a34162836f02b2314c24c46518ca2194c72e903c89331a4c84584988d270c0c3528e8b2166313c17989ba86df0a3413f80110ca21924259836f14ae1e340a0897286df0044146836f242e26fa24cd0b3149d0dbe1628e8b060a09fc008828d02e6137452b8ea90f121e2c3768e311d3a062c72c8c530c0612641b78491035e28e476789028d1705cc26e91fd1f4116a624791008afb34c43598d188ab300147f444999b262512239c0071fa9113e8b791a6858b09fc008828d02e61374162814709310b1613f8011051a05cc16286510c9212cc7798a2b08e6113c25bc6490d61113e324827f00220a34162863b089e15642d484910afa051c51684b7145213b43c3878b16fe188e3c98e9d1f4d16a631d8649058a004413f828d089e156432884b31bda05042bec27f0022137414681731cd1156651885591ef628b22acc7251e1e2aa225bc073145912660c586f50fb23bfa227c64904fe00441468173058a1944259844f1de628ac239c48f0f1a364c0a086e102cd113e008827f051a0ffe0b98f1e851b0b1432a828d14d90fee03b86da851b004432a8703051a0fec541428d8caa1c0c13f80111d1647ec4e6427f8caa09fc4a782c512a20a344ac8e8b126a05e435280110c922c5417983ff12ae182469643ff8ca21924259904f0f1909fe146827f07fe3a2c4ce43ff851a004432a83ff127e38dc4b343ff8c920ffc312827f0022182c3528d5087ff12cc32486510f1a050478a801084ff0a3416286510c921954259897712c209fc0ac8e13029625d2146c011058a1954146896121ba2542146c01107fe19544a7828d099e12cc90b8935089e06bc03988e10f160f1c716849112a5113e14686510c921314259830506de069c301847f0b5237b21ffc01107f7182c8ff436f898a12cc0d38c3908fe4402146c0110ca2192432a81590c4a09ec15d828d0c16074c688826b12c90a36008863b12ae) (ReplayFast.packedGroup 6 0x1b7c37087770dda128c473409b89ba05cc3208ec505ce1dcc77487390e761cf40a2814304e21c9c39886ed1c621e4c74e82b3058e42bc7d086630c7205ac027809b0c0e169448644eb95da38ec57780930d622ba440e9049076e29fc27587cc81c7124c21c80e28693180c83980e2868f0c2421b85f1225e121c817411581262aaa071c3a1073a121c1a38e5d1ce5024e4cb80e306921af45678093036622e408a892101762bb456785d3019a17145ed411581c64a5c049c0e311060d2435382fb1636138c35e8acf11ea24844f38a0d00ea045456e91ef012523d635381b521cd220e47a89e715da248435e8acf017626641a486bd0d4a220a47ac9e701c626641a486a5069206d476440e381c625d41a486a709c606cc85b86bd159e4b4449080bb17ba4a4c5d091b511e925d60718a7f12ea3fcc57740e38692038c576899b14fe1af45678eb30fbe38c48be499b9d162bba071c9e901c6266c4ba8eaf1391038e1a486bd159e2bbc3528aff124229fc57680bb01c642ba57fc349150306d464649e982e205cc4e4499b95023c644f44883959e174c06685c5180d0d264cb8ae91d521e2c74e8349133605fc35e8acf186e248446c8f1b141a220c5284af1a2da1112557cbf10642300a556c1410f5d285e26084c305b927ae71886ed1ac5266e35e8ae913ce3aa43c486ed159e05c43a14349869229fa442c1b919190d264cb8ae9110a0d247ad8aee86933aa43c38dad15da49041a4495782e61d0a442c99714fe1af456781731109221e0d78328910b190437946bd92ae22144438f850d7a13848b889e71d5a11fc7528511124210bc5778abf09e22b747bb83611d9e283436f80871ff5255e44288870d7a13844ab864f0d4e28a410f867b12420f7c5ee80b9132d255e4cb8885110e1af427091711331024e0498bc6910f221c35e88850d4e06d449084e10c9e19e43018d7f23c22afa443c997110a06cc4ab89e7110e2bb24abc88503661af44ab89e713332bb47c08aee92af06d40d982ff0caa1a9434c8d7f08fa36ec93089e7124223d46bc8adc910f47ec52846bd94fe221444389571f0a2afc4cb8aef1e32279c64686a715da3dcc5288999124201dc5ce86bd18f526669438ea492af22140d9895712eb3c644f34957910e2bba3edc0b90fb642ba443c885132e3a2c3528887036a35fc49086a51d16279c55f807712ae2bb497b915a92af248455f807723f62f1c52886bd1a51221e6bf84e10a2a3b54217892113ce2afc6a98adc81c7038c3754885876e2074574432781da0c9a423cd07063e33e2410c3010645207606c89968e7f02e41328f548aff093c09640e39b5a0d2206cc0d901c6412455540e381b2038c49084d11d521e2437682c881c7036475487871b5a038c181857f069340544f340e39d521e2437684d10692038c2bf82c9124115fe85380870afd0b260b988e6847708ec16443498602038a0ccc3211901038e2688f7d0f0e36b4724901513d502c606183b10306038c0584175882201c20a7c3ad0be2401473940d9959e0d2439f80d914fe13f40a78175133225d403987871c9239148fc899a82eb053c27e8175033247e4577449d81863d720cccea90f0e39247228aaa82ef088c57f822082eb053c27e8aad0fd247e4578414f8506211c40e8821133225d449e807305da12743c3816702d6394c6d6802702ea05dc0cc814f009a3e62423c9e71d521e1c6d68d6b1555036653f899701b2211c441c08709e521ae27e86a889e73aa43c5879309e5211e754878b1d3a05fc61b89211e9a283206cc9e7108e0bec75487890dda13f47df80d315de0364043832303722a8c03890ab028202dc2f68dcd05f641cc54d8e5d257503667df8ea90f163a743c987870e4e22c445a8a0d02ce3d340a28003124203645518adc907f06bc8bd479199e61d0692f8d068e7f0d2439f8957215226621a4cacf069220fc3a0899686230bbc188474194fe0a0c3a087910c9e220c0bf912109d24bb44358aee91073aa43c38dad1ad6279a3c8c2830e8213a44428889155e1e44435c72504ee0fdc3018d7d0bda35ba3c8c88711063aa43c58e9d0f261e1c39384fd037627447df81670256051449080d500051d0675487910e821e2c74e87871c921c9c555816705de390c343816b0566050c157831707e7190c0fd83f321591fa617790ce86930d2453f44f387ee18e430184f2869320fc435864f159e13a49768349132e3aa43c58e9d0f261e1c39381af12420bf4327817f05ba09a456784e907ee1c2431c816702d6180c15881411d2a19f40f28a170642459457d80b91b6233445f9434985fa05fc16f92731d5a06a440087e91f720e941d6899701a63aa43c58e9d0f261e1c3af8add02d618e4622806d0b0e2afc1a486d290d7498c57788478fce279a41fc9970e7f3aa43c58e9d1e36294224dc0b9030d0c46188831709361cfa405ce9f1e991f3632a87ad82fe13ec1858fe7107e3602390c14705ce359484081668c57104c40543118622390a1fec3fd202e361a10fc4e3251d04de0da9207091e137c4358137043e113c5ea45778b8a483210fc4df091e087c0da90df10d641741acc5d312c5087e0da886b20ba174c4358c9f1f36258a09bcd2b09be06d490788a30bae10dc435848f240e114427a8051236e04dc227857706b237a43bf81510a4a)) (q (ReplayFast.packedGroup 6 0x1cf418982e50f9100662d280190157110c05587f088870c3c05881910bae04fc05586ab08862274058813f069a23ba221c34d087a23ba055c0b1061e064405586aa803302c40c885d709be123c18786ab10b222cc2219295116a14a400c81cb039e14dc2e691d90d2921662478763116a13ac43c45a581621ec209fc4df091e38b42d240ab89be13d4228813f015520ee6ec83a0906f0c6439d873d0dda1e4c24d90c10c690bc626f92c6812b05c45c882f10c0649d404a47ff87f23032372c2f11c110d261a489cc870b382c4e240b181620e143728af91d322a22372c4eb1c762a2a1c2c0b1070a2a24275c4df091e0d621c2c0b109d6137c24784dd070a38b439e86ef0fa63b1453a80bb10b10e16058830f09d603fc0db84df091e1ffc54b8e2d0c7e1cf4762831310f621e453882e509fe01dc767850d1bf61b9487a86030eaa29e47728361083a0e123ffcf1714462174430809a89d702c43ff80b114ee13ac703883b106e026a3ffc1b1121624b43ff87fb013529de4f98e07151113ae70589cc86b329dc7624349a43e4522058c35901620d242758af886932b7418786ab0f7e104c71d834915b12b7618786ab091e35fc6dd8add15ca2be4562836122592b7618786ab091e36ec6bf8e3b15ce2b1c2778ecf06c21b7c5bf877694ef38b439e435981620d6449680b106b238ec4974359861e1aac3df84df091e1dcc921812514ee113c1ac4a7789be37844b189c19d264bea058c30f016206dc09f8cf8816306c44e087f1036202c444ec4df091e38b439e86ef06320c4c17284dd0caa123c1a3889d02de2b740c6860304821992058c0b10fe3137c2478e2d0df635ac4f940b18fe2123c26f8e2d0e7a0c4c17286ef0c7e382c26e8a970caa17b40588595107227647bb89b114ee37a45028add03d22c5a53bc6030c2e35e24e0cd8109be29dc0c085a90c06382c7818147138136067058f17137d35e62f686551cba14fc2de85bf0cc9359630e915a9ac30c3427f489d89be114427a84c7113a0b7a6a9c6a10f7e187488c83d71dc934ae327845109ea18747858dc31dc90fce7dc83f299f305fc26f84510a5e489a54bc61f240904fe183817f09be195454b9273060e05fc26f848f08a213d432a8a77098e1d8c1d88fb92042054409f4acf959e4442666c6a117e502ae0bf80aa827f09d409f4a779c0633323e4c0ed14ee1f22666c6551db11d8e0a987629917437c6cf894f02a91de621e84df08a20eb43bc91dd030212749058dce988b3aec3508773036d30ee30e8ee52222054c27186a1223219d48224c0789ce187435d81531cfd2fce18691388ca30f5c6a644ff8ca213fa3f6c1c11d721fb42e14abf861605fc32a9273110247e4792888102be058423f91f909ce2afc8808bef0e492afe273817f0a5e114430e8abf244d2f561738d1c9743366c6e7877896833e0452d4b1b924a26fa57fd049139d271e3d79049028211b44e34aefa0e62bb64588e72950b02e460143fb958e02ec1fd47298e522a121f9c17f060e0fca3f7c0bb0fde4502343ce8311610fce939902086233aa43c58e9d0f0e392439382ef06221ebc1598e430d0e0abc0b5814307e52b7625a816f1de12b3e0a08d60957f11b40588f1095573aa43c58e9d20923c6c5114a7f881601c21a5c34b08dd29ee8748f651cf9289e3d78147144d29de0e681cf04ad289e8248a2694e736fc2e74a518f5e2bd218ac265062928460388fae941b13bc81549e9897e06b21e7c3cf0199279e78c8a828dc70524371473fa53a42444f8416582ca043c948431585de0c5439f873909523aaa486c2ef12191ca63948a5893932d043ef499b839a072c10e499995b61f445644975a5ae27ca486c149253d22060bf888091eb0d4c1f448f18c2a41ca1c1c361082a0e0a307c4590cba183c8bf48e780e2008245bc4d71d96387c79948b5861a22cc61c8071074522ce186858901f6122c0d5469d984e320c22d8c8a896f1a7425b869e85c70c2c0bf82e287bb0f3c1ee84c6916317c40388e5c9107343c66682ad1a3920761378a108f5b29ec539902714ed10c607784308e3303bc38c4773887a4ba23b0cf71139d1bfe1c0816a84d709ac61d46bd89de3b3c20e83610dbe1d7c88b877689d70afc79b42eb8e360c4a163c3090d4236048e88e9681cf039c03541778d7a04540bb82c715de3a6453f82ef25ae1c6c3b08920858f1af408a88b711660b1c0bb84e30126192435084eb14fe0c2c3d684ff05d6172c626861b0aca0ae447844eb8cba0b9c3b98ec5028e1ce439e87270f263a7415982af0c6a09c631c816b04e2151427546bd822a382c4f346758dfe42da175c17f0c9e0c1c93984e325da1a843d683bb0b9619d20bbc115058e2ba475487870f1636b439387931d3a41246b586391e3605ac53f89e70b0e2944175806d0c9e05fc5778725061609a41588f2b03ca05dc50646078c06456a275c61125421eca1e2c4b51d4d0b1e08a8aed1c16279c2758e0b13ce22c445a809b14fe05fc71d8aef25ae14bc4908add058e2b3c20c83498b8a0f12163c8b1116a026c53f8e0b13ce4b5c4908f1714a238ec57782c7157e124c21c83491d3a169639e9158869322dc459816b00da4564132873d1e8e1e4c2c383490c690b1e70589e7116222d404d8a7f02fe38ec577852f15ba13bc26e8ecf06c2) (q (ReplayFast.packedGroup 6 0xb7413b82df24e60c3c00c888102be0584245848508fe0bac62687ed0a5e2bb40bb80710c363b2c45b82290dca1b0419c81d9244e1f1c338884d0ad10bae3279273057e006417582ef1196301c0bb814914a10d8e18780191102122c23f913f06c63aa484887890f1605dc3f48e2d15f213944f58ad886c70c3c00c8881091644fc15f82eb00320bbc57a426d80860fa20e4c48509064b02023c04703920d8c13689be86c72aac00c830f0fda0cbe84881768393011c0e48e4b05de289a0e4c047057e07241368311138509b684b804683933aa43c5879300320c3c44082b9212218d40bb86030eba139c33a404780321f543908047137a2884186830f05722f52023c1470e420c3c3ea801905721ec41b18c3f03820c3473680ff01da1f346878c19128a05540e48bbb004600fc023804d17e2347c04c832f01ba1b5413686b48e431f5400c872114b63a6451047218e42006492b8a868fab1f5400c8a57003227b40a38019061e059c3708d951e7205dc3f6cabf0fd91f5615f80190faa3cdc52d47d5828e1f5400c830f1eb205dc27387ef24ae27c23f7c88108fe057c49c91008fab006418782b90ce91f360af817b1d4d09c67b88ec505ce40c439c873d0e4e1e4c74e82af04e20aca04dce9900322bdc46388c901351eb6301861d1fea05da1e2d09102ee0fdc3018ea90f16006418786b10f5a1a6423e848b078a38b23d6c019061e12cc262875d1d4d1d8618687611d4e11fc24592f31cfd1d8625a84c5231a39fa3aec47f155a39fa1b1c01906c51cee27487b481b33aa43c587930f1238c43768d631d460362378d237098d1b9647885ed09d235bc6be91d10b7a47ca371cbb70202305a33ac6ad1a51186619c87ee8c0f006454145718ae2079c81b85de8a1f08c41198c5d20ce2f5a234c0cd09ca1afa22fc6b11a610ff6273910086c70c3c0dd87b0868f054c193c4e522950c563588d2885d3070463f40199c160ba400c890d02ed0ba619382e9068e0c54350801902ee27349578e96868f27d4174c2e9064f00647b8817685d30ba40d883151cca2a2c96b82e985d200640bb83150c0e3d5a174c2e904ca24ba174c6e305d10c5600c8177121a382c1a3836305d21d841fe8315068e0d8c17481a503620c340768327035206ac89884c5091610fc34f85d902923dc43d643479c16117c1b182e908960ff496b834713ca3b2c27788b70dbe1b0419c87770f8e0d7c1b0863913b6161c249843f07310ff61b183fd1259117e18786ab06c60ff4174893113ee06c49228ed513310ff617482650dc50fee82f843920c64b321b1ced705d10c5617482f19dae2be2174c01902ed09ae7ac817682db0ae48e240958d42140200cc16d00322b3c04a416d803202548888141061e05b413582e906c509ae0b68095003244440a981411a46359446a8ad909b609ac5458e6b0dda1cec178892f0362117c07042f180320254888814102da359456c84db04d62a2c73586f10eba05cc7bc806d0dde137c247861d1ce20ce403b91e913362b9c2198ec31c6509ae888815309be123c30e8e7108a213d46be817f062905b604a80191aa609ac545816d25fa381c4fa416d803202546a9861d1cfa2b1c8888141125e01dc0b686e10dda126a135c019012a354c13582f0862b36fc234904485d3354c61d426b82fe34aa04ac019061e137c04a82e90cea1a841358a2885d309ac00c8d2310be1f5441b826b1482136c26f8095246a240c00c86e5062a297a135c019061e137c04a826b0cea1a8441b81470a1d09ae26f8095246a20dc174826b24ae0fea135c2e9028e0c3c4e782b903a2089c135887887f7051c56c892f1516136c0b98f0d1ef21bac37786f10dda1d7c3ae873b00da02ec26d848f1e763e8c18c8587020e45741fe8ae685d3137c04a9235003220dc3729257028e2b6449780bb1c32061a04ac3fb106e4af400c8d23091e137c51c87cd137e025452f86a10c9231c430c927f14460ba490c90ed13f605045998b1519bd1f361fd8837257a006469187cd0fab33344e247cd87f620dc96b8a3914821f5444e8903179a02ec5b646e58d421f321fdca77028e20dc1fd850fa4ae0d8a1fdc3fb0032123c26f86a10a1e10dc45d8019106e4af4691927e86c727d41b18ad887f729dc41b8019091e0c3c3ea889d036e3aec37283fb1c72277c71489d894ef29dc0d292d7117529de41b92bd139e495c1fd49cf8032348c66643fb828e2b641fd892e906f0c3c2478019106e31144e78a2994be02544df49cf906e495c187848f00323114178c2f113e91b9647786e5125d20de97e883712060c3c00c89cf05721a8469181471886089c5f949cf906e4bf448192fd106e495c49749c594be3a64511499b958e3a6453848bb9e361b7c3938d6714f222ec538483784ca20da45dc4ef21a522767f588ba8fab123c26f90df019211cc3ea42c18582076a2f0c5710bc116f632c85bc8fb313a43ec487b823240ca42cc5471671213e0ff922a85c71954171484b822e212a3f8c1b514511e9626b8f32877b00ac1de4765933649e234ac1d10ec916964cd91a084533e5c114403180624222221c5491b690d266e58676827f073c93e40b189ee1e92055c4dd109d006600c80ab061e02c409f812b069213ac4e7413f803204fc0589270803302c400c85d7086e01c426f848f1c5a) (ReplayFast.packedGroup 6 0x16e432d42718c7a18ca121c12b13a9063e26b8ef90eea1dbc37a87d3031e12a484e4239929e204a0a6c2370cba05345c28b8104e20dbc1b181590ab2089c22c84e70d6a216c1218e87007e0edc24e8d2d207204ec65f8d1904720f946ef8d390cd600d43a58d50847322946a68be504710d8e1b78271029a312c0a483630d6a295a1b1c01906c628aa1b7c271029a0dbc2398fe1180602e4481436f989605241b783630e52240405c8c03019a43a4426436f803228b43948a2a84e3053411b8147189605642738271048600fc0aa8d2d207204ec69491a517ca313a138c14d057234a2121cc0304e2353433b82430da909c68d68ba4829b053411b8a5700321a9c517426b9afa19f49118c9e829b08dc1358271029a056427386af06de19a433686bf170e00fc1f283d5207210a497546bf829a09ac11b82710d5e0dbc8d6866d0cd20564239908321a216c48d1924f113216a401c86bf0e42110438180f123ae04a45fd8321044a483405f8bf08e4319b433483cd12a20b54693832121791afe44e81328b53055481c919c86df08dc0ac84e708e61d74743803f02aa40e409d85a91b1a385c327836f228e04942fcd2a9191116a68868c9f070a1cfc4a84385875e36bc9278a16829b08dc0a385a9186a051c0bb8385188e17e411f8241046a13a4618890d029916a62738c350e4208fc1208c31179e3a4c49189ba84e3138c138815908e616a43ae80b3109109c62718147186a09c40bb83850bf3311c11f8241046a30c40a68c330082248c0518d7d228d09c64e08de9186219b411f8c4684d7051c11b826b0d7e09c40ac85f9012509c60a3823704d61afc273827108e63f843ae91ad21a2468c3f788cb837222ee6358bd7047a31723f7c4e70fde227619082ea8ebb2b344b18d8d0e7f193c911427189ce051c61a82710e43311c33689bb122e3a4c5e7823d186109c611f8241046a30c41388bce8bf330d42fc8385188d17e611f8241046a30c40a68271a4a230ca135c27104d50e16336896c84e3051c4e0873f04e20e142d4c48f08a2138c27a86690cda25f477285a90272370c3ae43858d4e270439f82b917e232ac1218d2484e337a433688ca846f09c41c285f906c608dc09b8721035e243c1944237846e240405c8c03019a213444e90e8909b240451b8077178e194601b8fd3018d08de3df89c1197e1ca42398fe11806090c11b86511a9a33bc77287ed8b623f1a394c9c1197e1efc59986511806367c0664651817202fc121865111f90e1613885f9003228b41c286b502b20c4451546b5938224a21c2c01911f6244405c8c4b180605240668a2b09c21fb2138c84d04e217e40a38c4b12620e143948f170d691ca67068f730e511ad635a89ee870b213413885f9028e312c4988af71176182c0d78d51070a18dc01f8ba4909b17e40a38c4b126211cc7f08c030172213449542718bf2051c6258931003209c4559493188e605644e089291fc22e92494c48f09be1efc0c88773024a1d82488c47300323f8441b8c02921f00641808a2c921b025c61948d58b8a2b421c2c15509ba28fc7b983848bf317e435446bf803224440e080b9184e22745eb45f98d5617e40da813702b243cc04945f98d5617e40ac80930c4a05248b48c488bf3137c24789c10bf211cc7f087610bf211cc7f089c10d7e175c209848f09be31745eb8243254645543f4c5b112fa173a35fc9c1091e13d428687e912c64344902871e8bf3270424784df09ea37a46f691990bf23f1c35f8962919730c46238243179d232600c8a2e918f25f453948bb93e247ec57b489d88e63f82426cf73125120de05c89128e431c844de47ef8c9e0bf451f8ead1c8211fc30991008fdb123c64547e9a33248047e3846912c51f965fe87d5956e171454f47b1803202e405f890e8ec3258c868897d1b6d1d766df85d08e7f123c27184f5129e11a433385a88dab18dc65f41998daa346c0cc47219682296236acc7b1a520c7c68e46b582e219d476e86eb1e7d19d617c87e48c37006448946079e7a487222fcb151a510f1600c8a6c8333066469843859c9a2a1a1bccf1715e50d8e04981590623052462542719ee62ad20afceb31c5a1f8206cc47f17de440a04dc01913a5011e4e48eb28033382c06c82711d521e2c74e87930f0e13b400c830f013606ec02387af1d9605040bb8dc513b22c8c7d340d984e23aa43c587930f120064187809b0376036457f89eb16463b6c04d909102ee3aa43c58e9d0f261e1c2769049138e3e9c248838481b33aa43c587930f12057c04d8019061e44fc23e86350c0627cc3d789eb01b2050423689de84e3006404d89ec82bf09c47258019061e026c0dd804705060b9c591831104e23aa43c58e9d0f261e1c276815f0136011c00c873f0f5e3e9c0bb81411b8a2772138c01901364b4c4f8415f80320c3c04d81bb18c5026e023809b06c609c4754878b1d3a1e4c3c3875f0f5a13b40af8019061e41243d786391d9605ac0a081771b8a1d842ec85f1242629c453c83791e963e9a1b1c27102be0a0c8248311151509c604d815f0cba0a0c13886068137057c04d8e4b05ca0f140af809b20921fa454542eb97e233cc11e8caa8137026c186830f0032117c1738a828137006404d8f37150d057e00c830f11020d8c0af90910f5a05dc273875c82bf0c1c1b1864f02fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48c047464b8c962e9c1038cb68c97080c1008bc283eb4b6c10081f5175d181662e823f191105d619a81748b8f0dfc49c43ff86e20df49558d368683044c0838c1c851b09141924213824a3222080c02502021b220e2c56b178e0edc1f28d392476151c652907e80af07142b585a31f761c2c3ca877d0c0a171a01ac05706821acc01a40018ade151c1bd800083cf15bc000c58f0f3a1e7c6e0874703ce000419f4035806a192c6a08341051a32fc1098d47174a313c124824f07ca33646118d3906f6110a109c341006a16ac1468b81170a15542ba8ba5189e22bc12783d507ce37bc0e782d30c9e0ffc33c842d1ae100d63258d410682015c14686b31a9e341c1db8b81170a32fc5d28c4f07ca34e401a85530426351c10183c186f60f0419f421387ce0f546f782d30426212c12f46c9a0b247c4060464b80ae192c1a086b38ac200ec0ef82151a51192e1a0828d072b0f7c5d243419a0e35342f0864b1a8235341ca8d470a86341c4c2805706821acc66c81fd0ade4c0c1278c2319ba1c443c2858f06f634a469c82151b611ace124930286830e543258d411a0e35346a380571a9e168c981834119b207f43ff884b18450d066a78d41051a091c1a0464b9a9a341c02b854b0bc1022e01d805d0416022a2a5c84526050e5602b8b8b13090d066118a010729015e683828d076e2f1c1a0854b0c963504089836718062bac02b8d47040e0e043648c23048e1acc66c46c9804a02649168b930181015e5e3828d1a0e0d042a5864b1a820d9c601802515d6044c1db8b7f1706161c3648cd903f61b2c6a7824f1846026406086cf0d6e015c87246cb83f6013c146836718063fbc38786c7177a0df469c83571b611b262d88561039615ec10686c9123a491c6d884092346091429f8277142e3bec1f5436782260f946688d3903e600ac1be83671a8e151c4c38cd9041234a2325c56103960a341db83d707be34e46018aeb005604342d8864b1a9e093c611804d0132030436786cb0e921b4483f8d470aea037c1fa824d07fd192e14683df180604341eb8d39005623ec6a3864b19b2013c0fd8fef0e1e1b1c03e83711a52085c2ce46c98aea16ac2b081cb04aa0834730842d04a60ffa325c57b041a375a2a5cd071a9a152c2f0c2411805152e6a68341178e341c98185e11a82152c1248cd906ce351c2828d45109d152e5e385e11a82044c14683b71a9e152c6d881f306ce351c2a1838120b61e743d18dc10ed23fbc59f896c8bc32f1c14683b707b234e42a58d4f0492336462b83671a8d152e69c854b178e0a341db83671a8e081c91d907f07831bf482d4367988234a21abc2171a510d065e3828d130a2e946838cbf040200a41db83df07ca350469c81130aa60df419f8c4f0e9e1b24616807d1846013c487428d86ce2664683864b0ac200ec1a08d41051a0d5c0ef808911d50d5e2f08c030682350436a8d470c960d9c6dc83c11a720dec4bf43418daa351c1b3864b007626642b0835716fe2e0c2098cd51a72151c3b78c03005e21341b8900d03be353c0f9820b0ad6163c66c879d0f3e37043a380570682473c83b484d86ce0d5c27e88fc8edf048c06646d58c962e2c1b3464b974a17861b3876f01990e561fc899286cf0d9c1ca890d13310d9e1ca8d07178e266404b804120ce33446778f311f8a308c36a884d1a8217841ce881b20360d9c32585ad1d9a174a325c5610396192c2ea45e19be208346a78cd90b4e0fe42f0484d909a033236ac0cd178e213436a8d40872b2e945e3899b125624a41ca839d00863e6c6274395872a2662494c37113322e946838cbf040200a408d8c23185a1b0c3648dc10f0a0e546a3854919ba416c4948c4e92572e944958d41178e1b5636a89829257266c4cc8ba50dea046c61183951256351a4cdcbc71a0e03344cd8c02938b047c6464999933226f66018d4d0482341a4cdc10d11d526664c28097260526166838aa51a9925b646a8cd8928b2f1c69c923b127300ac2a38931985a261482d492b997e15245e38d07040200a491d8c2d0d861b246278dc10f0a337482d892999b209246a743958aaa216a047d0fd011e0e548df4397806e048c1cb4819903224462128aba8ff31fe448d45e19fde40dc2f0490f848e3362486c7b519591fbe04c81050fdd240604c8cdd00a62fb247ec449024e323247dc207021a08cc677802506fe151c82d89870f463364363922d11ab091c6114819a2ce246a3f7c37b077e151c68446f58abe3ffa36ac38106fa351c9558d3887830f041df8d4d254e34e21abc99d06ae341c36a8b81170a1bd4271864f0cf219ec2ae85d11b7e16c40c1881915d51dbe0908c8c86af1dbc1ab8493087e4b9437a4357978e1fbc1ab8c0290b717442d88c4e86af1dbc1ab884d824a32321abc7bf1a820d5c69c837d13051fbe36a80b30dea138c32786790cf615746db8cac8edf341c066876f18051dd605e898a8edf32b45d282410f6a35323aec8eb00ee260a2b9ce931a71015e2b9805703cd1d2e5808bc68e5300dc8cb46d58daa267464681b312d225e41738d31061a3a644d2428d8222042c089828c8dab250436a896905e6066237ac5d30de91c862478b188deb1ad46a646d5928225e435fce0712d10a36611828d18051ad64c585c5134518ce46a8af28ab33b941eb85d686df149429985ce86c7) (ReplayFast.packedGroup 6 0x353c5e38107006a006466c8dbd20b107160e28cd9041a092462741c58aea00042d585551846071419a8251039e14fc4578df1069235c421687970be509462ba80010b56341c5758c4f115e072c36741c59a0e15d40008555178e1b142ca411b9a0e046c5e380350002094c6a3820704a20714069825511e6353c507828d11ee04340898c030a363502146c1af1f7e26c20e2c2511a0e2f1c1298d47040e046c0008c23020e0a346a7894511ee157c1b38573038a0f5c09645739b6e00021b3cd07000233bc627823319a2300a146c249189e00042b08cd106cd094608d82510519146e0e292e684a3091c12883250412313a146cd07178e094c6a38207023600d400c8c23020e0a346a7856b128a099c38b87150f421e0c2b98d4107020fe428d905a8ae700042af83d71b6e341c627820915d64b9c195428d84a60a3408d44039a0e0004575869b189d0a36124879d189d094e08d80010af615546ea811b0af6094c201828d16ba15cc08d428d9a9e350400085550af6308c1fc828d141636642cc457384220944192440380021554146836707be334442d428d841a08441928245189d094e00082531be5046e08d8cd9178e00d400c80011a0e07ec442828d1a9e3fbc2b987111a821e142fa8d47080615042af923b20b517d60008555080700045278367800232b45d2908d0e7617d2146ccd9023622145e38d0700020d9c1278c4f051a2baa1b3c0010aaa100c1b38d40910b2f1c68381fb006a00640008c2311f6351c2aa88851a9e3fbc2b9870f1a821b1c47e85990e0646541ef83db195a17d45d248fb9a0e2f1c08381fb006a006466d4885a24e0002362c37103f600041c788fd1a721b0c362802b1b821d1c7fb8519067e0edc6f8411b91f607cc5e38cd9006a00640008d0712de046c6a086e38ae60d9c6a74573822627221b3cd070002093c8068c4f06ce2baa08dc0011a0e23ec0f98cd9178e00d400c811b04420a34601810d0ae627246a74573849e32b208dcd070236000437183df174a15cc57546e3888a03ec442411b8236047c19582171749100e2d584030aea1b8c2f948fb806a006466c81f31846341c5e3810719b6351c4e48d4f000225bc47d48fd86e20e3c616802b1a711a6e1ef869a91f716ac37185750b2a17cc21685d091e7094419445e1921e178246ac019130522463fc892690b300ac42c46cf8ac2419c367853e909f006447947978be201c40e788fc882b2af45608ad1082a2b823a5c177132d1bf66728c3308b633b2371c303064a17c40388ff30aaa13fc8938ec100a2471c113c2271b251b3e8f983488bc334ec5e0837f1a65041636785e102090cd619a833714fd1b3e3678bca820b305c0828cfc8d9f2fa40858bf88c97003c7ce45f58b6215b40ef8007249e468c192829d1d29178608881031839152e59b8b4d047a2c2a146d06720fa33420facbcf17ee116c600410f8dfa2edc5f4810f19f9073647d81f5198d0006000930304922614000854b2606082414689850002152c1068d471a9e35342d193030a86235401a8019111a2244449820d1a8e353c2b5820b178e07cc68381cd020e2514133856703d6091438b806f1a621e5c55c82f50bea38f4536454b80024c0c1248001130a4c0c2a58d4d1a9e341c1238db11846090460192510146442c88385e11a8e148c4a2924f1b41152e1248035003235346838d4f1406091c4c48c23133209046a38c03040e025c5e38a330a962a9c1fc8d4084a7084412983248bc3442c8838d470a42081c3a543578c96328c5db820519fd0d061a0884f176d015e0dd8c88800b001400780c6800300046a680571a0e4c0c1ab85e08ae7085c97043579a9a0d5c0f98cd91a0e351c3678c23047e212c65f8bc7044635b415a85728d9f00d400c8cdb020e042c5e388451a81015e6a68d070bc21b8c6a38d07006a006466c800103e6015c4c2930324a2212c07f8cdb1845015e3718d471a9a341c2a180350032336400081f3178e088c110804f00824c0c92880970d9e03fc1db8cdb1846093c6a7889112522adc2d1857100ae3e32371c00106af0d5c4c246d58daa1b8a4edc5a30ae1273e6108235182923fe051812111fd27266de8fee938f01044a781551129213e4278cfc8d931b24635499b876e112202fc61b11d5000666c805f1a8e266c68381fd1a9a261498182411b62300c69c854b012e35041db800093372f1c4c28d4d1b6235b469c405f9a9a2664683405b80b6017a4ccc241047e300c8858cbe92db0484644494b896a4b2247dc1f511f6328a49cc69d01251ede25987b69257280c00c894892532ac400c899c923b07040d441758a720cdc458817484f731cc13d490f921e34d41c08bbe921f0dec1be8bc28193003445180c891fb093427f48fb83ee2eda371c6e317d11e7610582090f39213e0848c168f2b003c00380908ca736e432986dc8dfb1e5437e484d965e3212386c55b0e191e8e27d929a835b3ee40d6479f810e0ad444a479da2460c923cac113021a2fe21a0c3411782042c5ca46c98d92302a3bec2d70bfe0a02080c09902011d3e137894a80cb010402483f080c303f403080648e93182404946fd971e04445e046d58daa2e3c0818b948dab041c0868bca8d9f19dc14e8d2c80c3018407e46cb96f62dbc22d8b108d93041c5ce46b3847e350a047c05d006e)) (q (ReplayFast.packedGroup 6 0x6bc04283011ec611fc1978c55078d0cbe15d8322862b21ac39441879d521e2437689250f1e2a220b0c2bd055502160c384fd02c20c540bf830711021f347cb848b010a39cc32a87252506146c297824904ee08ac0e0807115da3b9c4b7913f1e160cba042c315060e3e5c0b084fd030e1abc00c80011f56070408e8085024e02246a0836d15390c560b08019030e134427e84ed062a0c341e18a6d02e639a4708814102ee3aa43d68dc509ce39fc3c3878b152a11f43af87931d3a3e9c2c484b7093e2a4455343c3830e13f400c86b10db2000464681c10112049c54e8d40862b13f40c386af191a061c27e86af0002058400c81c1023a049c0908089010a35046568a9d039e17bc1b641c9861607220b0c18709fa0c541e1830711021f34242848b02c20af434b864f02fe0c1c16f822b05ba09dc8908589189a1a7c576807123a21a5435d85b303b219c427382ab1d0a258a34bcea90f163a7427e86af218e198e765817687870c540c38019057a29b475487890dda13440b983c3031605dc0a0861d137636c41554315830e0af427e8187062904d638e86b7026917ae6d88842878f06bc1808f630f3a30da0c3c697060a004c0c3828309a217ac0288a150f920f1c49645eb89e6061c34b83050026429c49684d1142a0f1e46c85eb078e2b5c20f8ac5213e2b920c3c697060a20fc94181870a360c8462641878d2e20fc94186631d521e2437680ff0172061c9288bf0907f198c141883f00a23aa43c58e9d1e9a05ac4ff8d8b021a1d0241fc4f30cc63aa43c58e9d1e9a27fc6c5816b021a33ca331c697060a198c94185c30a36313475483210f1613cc67987931d3a3cb447b46638d2e0a0c33180511d521f243c588f70f263a7431c816b040e1d02331c697060a1344479883f121605cc3208e151d52362c84586030f0e1e240a087311c620a9c3318269047523ce34b83050b86242c47b81730c82384475486f302ee1e2c48d8bd114f62462445c61f02a60aaa0c3c4d1031a061c2548141198a3852443c2b509e51f261828f63186e4b640d788f308fe12d445a8603001a3d5c3e481768b8720fc75a451b8b86146c94146979d521e2c74e87890dda23f44458887060213447a6869701fe2404327817f1d9605ac32c8177113245aa480c2c913fd23f627e88c78d523aa43c58e9d09fa05ac036811a910f221c754888b0f161e4c74e86971d6a23dc76581671ede05dc0a08dc51231221e18084d109fa231c496892f00e61e1c3c4878b0e4e36543c98e9d0d523b0477b88f702ee3dbc31c891909223b1c7958e2d121609a477d47298602221a34bc2b507631e2c3c986968193006c064438587620e12047c20f011d1bd6081890086db0cd41b646e380321b8a2e3c2070b8d150e2a1905a81d703ac00245998126166208bc1170e51147e1f286f48007000c0b343318662147a47dc01712a51a5627486948c1f0a0c30741ff83fe261a162c1ff058923ce61b8f63096a11fc3d79091028239fc049488b8c06187444548ed81f601c480f46598cb2414a46ed0d12346258a463c301035e1aa4194488b9fea024a442c4e7092238b2341c7870f12392437689050d0521c6412801911150f8e1f183d290b704ac489481ba146274a3d0c26112910b8e0e881cf05c621c20bcc2f302f11e7625a847f0f910f0e0b983c28f2f3c847d0434783264a62193c6030c120d1c04941ab8282180c193809281df03bc38c848903551e0e9548c94869712441a5473b89ca3eb2389c33b15891b6618685f101f61b62371c26511d50bde17b80928da305344bc46cf80322502138c271156d1b164ea801912851a6e83780aa82bf057c53645f580ba02422f7cdaf0496093420645df965609722d3c5ef21f516664e8801912791656476801911b907160e280928af713c481f45739f02274a2b5cb9b18de081462d454f88a2231a28dc24f06e50e8e61c83a2882f10f491741d382b2256c0e9899688073bf44a0436782820d2630186091bd2265a146c019134909fe00c89a51c722502138c0191345094e0a0827e84a34564825873c838f02e40c7c149031d071626a86091e45027626a827080030274683811b178e00d400c80011a8e081c5014001838a02746f98000838b2f1c04e8d07023600d400c8cd903f6280a04ecd0702362f1c000809d038a03fc08681131806350464683df037a03ec22241c5813a071c1238251038a35046838d47023600d400c8bc707022a541ce8913156202740008253154e105c54f83e515d5094e01a801901de274c2a78c8c838f000412881c51a82341c6a3811b006a00645e38381152a0e742af809d03e6071a128c251042234a2128c0010aaa07146a0809d03e6341c5e380350032071e3718cd8838b027408d803500322714489409d9a0e046c5e38035003200046118107038a351c04e8d4107022ac44898a95025a0e741f2881b153e0d948b9409d838a351c6838bc71846041c02681f3023600d400c800104a2353c4a2856b1562099c2af83d70e2a1c4c36887830ae633bc2d3809d038e177c72880dc84a3094412480010b56100a128c1c51a8e341c5e38c23020e07cc01a801919b633620e2cc2303e6046c01a8019000215540e28d4f04a2083462785b104a635041fc8aa714021742129c001189e16c42aa8ba507be1742128cd071846) (ReplayFast.packedGroup 6 0x173c58f48b3905a225e00c88928a1f4aa46448c670a1e31aa445c3af1b7e0fa23e7c2ed0f9d2216180917a85ff06d417f486f8d4a3b5236cd0f51166143436c40d981f635cc06c8fd687e708ac1f9486ba3ce2e443f086031d3a4b2c6f4448d8616146a1c9c23519c10e2e1c583930919215644780191051202642a80191011107620e8a9490cf420c8868b05059637ba378c4e708a2434464f8b05018619b433483d50de2245a302c3210c09218e078825c8e83271c06646058c0a1d0242fc9631bee327a426cdb10541211e2ad8daa907f3a4c4b2481d93fa3c644d747a58cda0a921dccd950dda4a441dc87a4903305c4803904281e303c450847138e262b5a3ebc18712b5108e2118819124d1f2682f8225112e41823cec2e503311e3e4d287e71339108e4888ac108462b423bdc84718d508de27e86a5046d187e30f896a8e9f30c4659845b19791cc66938e6d1f1512de7db87e10f263a7439584b68c0f0aac09d82a485ef181c17b471d899e268a1e9c3d313391ba640e81870e9d0e0e4d589a90b3e0e0c4d646bb848e345a023c1b51b3a3e142588fcf21662b5c859817315f22b943238046870f0e1c4c946b782923ec4544469795063c6457a4695934a1a463f389408c5f004c0a6462b92e605046f486030f2d187e4d3872f12b915ae35381b506510fde2b583f71732081c62f461789a23d9a279c4f3128d0bfe17f86a506511806292827c8aef18f430487d71d4515a6854895e8a07425c4e144f392662532232c29b053a0a3c77d8e7e87ef15ac1018201173d0f4e4c989411c4a23aa1bcc5b3209a268a1a7ca5706f226721a5c7e7134909be4d090c3133d08ee1908c6480bb440c6e491008097134413784fd0b66061c025808503720d3c17d917b09a23efc11d91c101a605041a5859d00ba0f4c0a790f70e82213464343d38b3a13f42e984491032324c2bb8c90869713f404281b9030e16cc24887dd019a174c64686a90696403c6d88962869f13f4042804b0372219c0c3434b89220ad4317852102ba0d2c1488efa869718bc6e9834a80971344025826f80da08ea12ccf970caa09bc5f5822884771ba47be404b809613f40b884d11efa3efc3c480d30dda08ec73a405d89fa1aa408d404b830e16cc27e82fb1b9a41e419186a900ba012c10ec61720e5012e6e6826f0bda0bec025822b045a14fc30f81d70d222a6a025c26f0caa2fac2f6845121fe21d477387650096096410e81d71161012e0f4820d1e220084155804b1ae1017627e86a904de1954279822d00ba3bec1e9902f0c0222c430f834f054d0f4e23e8ee10c3e0fda137c07101e205d202ec4fd0d5213cc02e8277045a17b429f861f04de0aac1a7c14118f109be13b85ed045a14fc30f822b0caa2fac0b884d1052a423413781d90e760d2c23d847d08fe00847d7902f00d601cc2f881270f122af43768cfd031a090469e405d85aa08b411585ed0caa13e4228824903e22d74739801500ba11f4770861f04de0aac2328e7107a60d3c3b0446589a2139423285d31bfa15a409685870c5513ce27e86a90caa2fac2f6845121fe0b6443a82770bd613cc12b825901d203c4458888b11cd13ce27e86a916ba0974458861f055605041aa80b321a10fde93d82a484df0a548624187830e02144f98b1d1512061e13783f7030e190441185c5010a277a1fbd21704df3aa40c38a7513d61e2211dc3210235061e11d8a8907ee05c411d818704763f6404284d109fa13cc538850304dd13ce31f85b284df09bc02884f287ef02144e6823b963a02144f983f70b66021453d8f7b2116180c0a0823b04d20a9c15a859d0b3e351c1908c86847705cc2688ea90f121bb40c687870e62190411d88228d232df47884619848233f20c3c187144505960a486f90df61bb474e81648bdf13a490d41758a4e05d213ac03b00720aaa03fc2fb054e2a6c155827704ea07541148faf00fe07a43b2825f04ae15d482a45b3a122024a1fbc08516350f0e0ec82aa865f1ac400040ef8d2203ba161c1d11ea506ae18083a2810b425c04288c9212e0cbc04282c31d521e2c74e87930f121d641e1817f248206ac27e85b307ee18e4765816b0b0e024c036863f0922403c521833923d214bc52545b3865e3aa43c58e9d0f261e246ca8085035613f477b80930e1218e40b58a390b0e01b431f8491201e186452043c3a12e021416192410356240c84883c301250fde3848a3a87872974511886f0e12290431f8a3885873aa43c58e9d1e360b0a18ac32104490b0e18a82fd02fe0b0c32782dd010a42440498ea909ce2c543c387270f1609a474e87930c7238b4158849103ca459491943159d521e2c74e8f1b09a202140d583151d521e2c74e82c307863d6c1fb43c39d521e2c74e87091d960f0c51e44b795be45921fbc7091d96286c1e1c88501250e9e6278be517490cbe0d5808512050c5647c8ec7120d0b0e754878b1d3a3c6c180808509fa1aa458a83248357425c04288c9212e06bc9428315035e22cc0d58085035e0c541828c3904f23aa43c48b15248229241618a23148205cc3208b2110c50b0e58a84d109da28945218173074e31d463e8b2105861dea0d5c085062a3aa43c58e9d0f1236541829241035e03bc0388a5d10be3bdc1fb81670356214218ac315010a3aa43c58e9d00323c6c5174315862a))) (q (q (ReplayFast.packedGroup 6 0xeea114c00d0451140e006885089d7003450244cf801a4742264c00d0b4912ce0068ba2886f00345ac4433801a373a070c00d01c1105e0068f6c878f00347884389801a3b821c3c00d1d110e0e006865684df00346b741a1801a14fa010c00d004105a60258047029a2564137872f127e4a5c4b34091812201ec0b48301010a06bc0d092850c3d068602581af008e435c58a81a082d3024409bc1af110a3ad2048c0911282011c463409180f61f9c025c04b008e2bdc4d385b3212e3aa431f8a610f162b245e888871431012e0238af509da012c04889a50b663aa404287870f161e4c74e863f0c7227742c68fa7136a0ad45af4091934a0214281404b899e3df43c387890f161c9c37687931d3a012c2b481871fb23efc0b890ab057e21a443681688097012c4d2407b808e01ec56a898f15b63f640428a450096278a03dc04701222b4c4c6808500f502460238ad10fce02440d789de8123262c3f385b30c7a3c3c048809d12763aa43c58c6b104631ec3c98e9d1e5a16fc02884b2813b00341e3409192aa02144dc407b95a6263485189e0808f011c4d28047026e13ac0438949008e04dc04981b500f64c246ce8f850d4e132435a8577134501ee0238433026e024c22581b5130601ec048821f013a268a048c413086e0e1a023c13709d6021c04981b5008e3afc10f87f10ad6124c20982e5012243bc18089d913be167c1c44091808e15ac1728137036a3afc24987f1043e10dc2758087012605248778eb50705011e09b84eb0126149c0238137010e28646bb8eb51365011e09b80930122149c2758137010e052420b8ad7017e011c5b589750d6d105e2e9859d082e117c6d8883d0e26314220bc58d1589024629384eb001a06d476a831d026e021c7c2843d0666024c20b85350122038402c8529025d14d621e81b5018a363c01d86bb21a1105e006843d082e04cc070852981662dac4f94527826e024c1788137038913ae09b8093036a0cac19186a705ca13ac2938e1d05e1149e0da832305ca0cac35390ef060227ca275c1b506460b9419586a7026e024c4d28e1d134512ce0258c890b8a26aa244c5292421117e65b86b319fd10ce0f9901c884b092c098441f891211fc7c74409850605321b9ca9d15610cee6b98bee866f0044354433589ca444c23841a386e620040d18d68844f4a9405c877482db05b44488419083e2b420b6cae10ff21094565400b801600740aa81cb03a2089c0b68808846f073c0e590d0844f073c0e58c9f046e05d429d9113044d0cce29b81cf039614a42e78c9e846f08dc0ba81cf0396327c62781cb03a20c741994237846e073c0e882d910f10cce3368d26846f073c0e58c9f02ea07442be866d044d05d622f895b003228bc0648a570d4e08da064c0c9066a0ccc0ba87d686670ccc4df87e71fe6297a19ac9bf066702144ad417592b613440b882bf10c221747be8fbf0f0e1e243c587270dda1e4c74e816702d305140c680b5000505962598d54819700340e79092819328bc00c895a80e301c485a8635134a1eec7458dad202a2502038c9a30c06182c304895b132e01c44bc8015133a04dc1a488eb028202dc4c58e7d0eba05a436f86c11c921f1c7598639134a407435282b51a5102de1db80bd0b8a174c0668bfc80e318244cb925309d6267200fc6470282007c7478978803f42d430182f51d661f8439582af04d21cbc4ad82a705663a7457e82b51e52252200ac9a321ba256c00689a30c8220a400a89410602365c70a8093003e06ac8bd832712923ad44c588d911d5007e0d7882311d61714384898b003718fc4c14015a42e268a006c82d002a003406483330036050405b89ba80371ebc00ac00d01962302006c8b3001a005429a85270baa3cc400d88c5104a4974453401b81920ccc97d8962801b03240388333001a14d400d852709ca0cd419b80c6802b003400f853d003600540b2882f010a44ec3f388db02ea3efa0b2c16510590cd606485350a4e0cd20b2c0c900e20ccc00685350036149c0b28f31018e139419bc5cf1155059606485350a4e059419ac4e511910596042800d0a6a149c2ea896303c6012c92e88348197348c064c78301922344065874925fe032e0b288a90196032429a85270b9e226a0b2c3b70a72149c06486210a6a17347f18d4a819722cc0b2882c8193032c00c80c9066e1fcc5b880cb019205962d988c08197032419b87f31062200c3f38824819320b4064807102ca10bc45187eb01961fda064c177003201c40b2842f019210cc19988a91126227c05d833b0d4e3012065c6a7019505964518337066a1024127881702ca20cc00c880282cb1e0c4518409066e0cd41278817001a007c444815702c9205e006801b0d4e031c6564165866a034c40b87eb036e3f040b8814902ca30aa3c1c01910590cde19b882d010a230219bc33700e2003429a801f0036149c00a84e30d4e06cc45c8515223a10bc2e88782866f20b440f8871066e01c40d287eb001a007c00c888902ae21fa19bc071001a0cdc00f853d11da360a43fc1490032003400a887f011a01dc5cb481f8fe6003400f801b002a0214418881f010a205c7758d5e8fe720b47f9889682eb034c0ba473385fa1cca065c07109c60edc00685350036149c87585d1019619ec452922315991fae3f580190fe5239e1278acc9193) (ReplayFast.packedGroup 6 0x267403a8af3029a2bd404e8fdb15d10276494807515e604d44f6814d013a05fc61b8927016e2b4405c863f0d52046c3288c02829b04d44f68929013a05fc61b807515e6249c05b8ad10172053432c88bf0bda146c941872504560d3c76b8277155e2ba40d08fe10e7504d603a8af3013a05340b8861f02f21bac6d6819501a604d449380b720a22b440a78ae0826b053404e892900ea2bcc30f81790dde3a743c986eb0e4e05c415f84dd061e22fc07f834f1dae39a431a863902d62ba40a08603026a1c5c0c585d30c66340479682668317087439d846d08fa2bb20bcc5ed0caa05c403a8af309ba22fc055818b0e86249c0a08ad1069e3b5c5f58ae9043a1cec57688b1034211f4116876310c50276494807515e62a0c320809d13da0bcc80a81790ef61be411992dc813b24a40a681a3124e06bc75a809d2335068e541807515e605cc32086f315a2137416486ef1d3a42cc7678ae914f62b020a6c929060227b417d83030d2d01d6494814d15ea01d40d189ed05f6279a0d1c075060224a203ac075125218bc0d182c10b860332160c07515a2267405f8bd70582068c49481af00ea2b444ce84db017e053457a84f11506191c0b9895716121bac7248a0d09562b841d280fb200245b2160c929034618bc03a8ad1133a02fc327837717e20c8414890c7179e052457441a3829a2bd44f682f9133a01d456880bf17ea27b4317807515a2267426d8929017e068c160881902820524574861d1cf226ec6e283210ac50b060a682f915e9068e0a68af505f232020a6cff3125101d60a6828309d224a445f88bd133a0e9c541864f24c62bd431d89ed05fa05fc23a837717d6196461b822b04ee003449380b90c86068c03a8a0f03aa15f456080771bf61b9c301858704ea14a203ac07504c62ed47a08be683470bf432784e900a20b04190860517ae0f540d146439d2a0a4c192463b8506050a1d3c929074e0b9400982f515e90e9e0cc8928829b24a44ce84e9029a1a8c93183a68c5f24a4317899c874f0e9c08d803b1a5911be23784b68c3f267457a8f8115e517be00280c70866028c16f45cd96862d341188b3684d709ac0518c9e8b6b450c37e8235171a34da2c6c94f08762b0a2b6c2a1107d08ee10b821504120ad40438e930ada0c846438321173a0c8422c8c8310b21d146e08505047515b64e0811a8a732e146ef40f98f2208f429c801701f232aa29cc0b3002e2e9207cc32118b9005e16080170aca441c07c866d185114868d18bd281f303e400b856503be001c8838521234632b2290c0f9002e15940ef8007220e2cc456692230cf6138c08d40f9858241e200bc2c11b6215b400b856119a2077c7a48007008a26ec07c8325012607d416591a281f30b0400b856103be001c6d8804519a226ec04981f5234615b47a482cb06461a9c351826901f206bc29085b30d2914864f691b115e903e600b856103be36c402289bb0d4e03e449385b311d503e600b8db10ac2077c0228cd11376024c35380f9141e16cc4a440f984c62e2405c899d1016357a00bc017220e148c290852501f22eb416083f399e60e4c69240f98cee072c3278d7d0aee025c2fc831f21fd005e7b486770ada36c41f9831f002e193c7859125096d005e6d88017008a163200bcdb10b1a2b340ef8523045e003c2ad85210cee0fcc18f86a70d4615b41608017035e330c7858f350c761e540f891831022176427980f90f0e3aa440e8a1281f336b4724840101f226d200bcacd03be148c1178017001e36bc6d887d90ab619dc1f9831f0d4e072c89485b508921b4c29c81b88b6b077c29185210cee1a8c35382c107e60c7c5668daf1b6216d42f9855b0492204411780a903960db4205847b25d6283c2d984f28b6b2b340ef8523045e003c29081f123050fce56686770d4e0b046d883230b6a01140ef8523249e02a405783f30fb209348b68af102da32122dac9bb127115b62b68c110b6a1f0456645b583b6002400381dd0a4a148c2b68f6904fa0b8632782e1143d0b066d8883d0f520b042b68c110b190b0641e8db10f5226ec1608093051e0bec77d8e9506421a72160c83d1b621ea44dd82c1000e01042c691a30b4b024c0facb35228607d41198c3308b633922c6c9bb096d0b0641e8db10f5226ec0ef82c10a46158419085f9175a12de198809288eb193c39943f3802e04a40ab8f350f2909e609e82d5227a09e2198d14303ea09046238d3708b6352a0e2cd3d196a08fc67e41699692070a048cc8918ba08fc635407b8b6e0682025c07b0122011c19883f30096071476b809302d226bc31f89d682d3011c0b482b50d5234a2025c331038a3e0402541c582d2011c025833107e624fc23a89471eee260431f81c488eb0ad417c84b687e704dc0b4433182d204dc02388c3133e05a4141804b13de050e78c817109e20be433a8edd08ea41a487684a10c8a190c3dd81430ea218d431c85450661003600683f28afb00343e440f5801a03d22bbc00d0bdd06ae00681aa80ff003403f43a3801a0e8a037c00d00dd15ae00687a2835b00340d64569801a1b9229fc00d1ac10fee00683fa8a7b00343bc453b801a2e8229cc00d0b69038e00680e2858f0034163449d801a127229bc00d204113fe00684fe8a6b003477340e5801a0392294c00d0ec9149e0068fb8827f003409f43bb801a)) (q (ReplayFast.packedGroup 6 0x8b461b80d911d60ed4384801a803f02ac03880b50695005605a80ab00e213f400a878f1281005600f80b5015601c427e89a3002a1aa44b480730f161ca49308e9d11d63d344a4401f815601c405a89a501e625a400f90ba81e7187427384fb08a205fc3278d7d1b7e226409b89830e1223aa028c051076102d6055807109a203cc0b887e711a6235c7be8f4f1f7e1e1c3c4878b0e4e1bb43c98e9d215606340a280b505e6000a079c0ab00e23aa43c58e9d259602ac0388ea90f163a743c987890dda02144fa8f5b139a1e1c079817509a216cc27680f70d060634172816f094604d44ef89eb13e6139c30e8d7d231e410209ad0e91f4e276207bc0ab00e23aa43c58e9d0f2602144fa8f5b139a1e1c07981750b6613b405c80bf11de277c87489d900963e9c863923f16bd03ce055909700e102ae07b8979015603cc05dc0f70da203dc4bc80ab017603ce042881a817703dc71389790156027403c80f308a2123c26f813513a6050c30e92eb067205340bf864f1afa25446e185bf074a2a7c71680bb09b61d6c1e5414d891e137c0af4143956e137c2478e2d0fa6496c24784df1c5a1bbc6f48141093504d604e80f701e601e44bc80ab02e204d47578ab6826b064c26f848f01fe25e4888861d028206dc78c8a6d1afa15644be8a9f0efe3c243498aa681ef02ac177813500f2433c05540f380e21d2c04e80f3015613c44bc844b1d961b7c36088b70eee1f1c19c835f0c72161c1ba8a95092610e41cc40f380e21d2c04e8079015603cc1388135153e050c4bc80bb09ae22342718149029a29b431d89d31d961b7c3708e210fa2238472487590c062a5425384a9080235f42ec85bf01ee0f220a6c4f102e6191c1dc86e11d95050e03c80710da204d605580ff1d320bbc38d86e3062d03ce038874b015638ec03880f281ef104c20c8d85154d02de32e80ff016d0386078825a80f301c402f807900e2027407081b104fe06c427189d3111a2ae44bc8f1914da193c31d897902ea3f740a3902d1e061d2c1728603091e0172070c09d09c601c46ce812b01ee05344e98ab912f22a5409a81a5154e0d840a1812b13a6069455380b3111e138c6ce848f25fa175c30e90df153e104c77280e109b60ce428f82e51b0e35f43ab90a114d9053614184e31b3a197400c8827105626944a08983034a264c1b0814d0896128424f844d0e964bf42eb861d2222104c772877f02a61f8c82285410bba176c6be878112d21ecc30890b4829b00644c181a513260d8496b857b12d104d609584e31b3a274c55c8a95034a2a9c1b0813502871d2c22592d70af629b209ac4e31b3a123c97e844f0ec103de038809d025605d43688019134a250496b8aa080f301c404e82710d56017c03c80ab851a2ae203cc0790a2e3b5405580d301e73b5c4bc40d38032262c8998982815706443a54079836201e43a580ab003215ca055c97910d6250203ccfdb12f248844a04071813a011c05589a501a603dc0d989a30c7a13c4475807102ea38ac823860b016e265c3dd87bd1316123c7188f85241219844c18993092e3b8a038c1b3134623ac07987e10eb63edc03882e512d204d43e18755257e45ec4c989490ed601e2079c793026901e64c5807901e504d60d989a3105201c431a8ea312d20d244cb82fd02a60e8a07bc9a501a6268c31e89411c7e1f8474e8f9306ce059a079cf851305034e02389a509c61a9c06989691e3225040d990b70eba3acc00f87b881a7138c35388b91d2a250430186f68157027420480ab01e603dc02381350d4e2be4466814d019a034c0a189f281a706cc5238ead1f0a034c23f8ac524121af4572414d81ee02e40a689f303662f5a0a6c8cd02862be209ac0f301ee02e40ba8047026a2be40a7814d13e5053e0d98ead17ba11fc64d80cc829b23340a141358c9a3a5c957817681ef011c3fd892d125e22e40a188ee81e705d402380f3125a1a9c271864d02ee05246258cc31fc2148465640f382ea011c05c80f3026a053c601894f019a35fc3288bc701ee05320a7c6a71e322be209ac0b9026a1a9c4f981b317ae233c18083a322f600dc9378a14826b02e40238c03019a35fc3288bc7026a053603b8ac4826b011c05c8c03129e03de326817710260c42079c0b902ea011c5448a8b0d4e19340bb814901e627340d98bdd047230ba079c877028502ae2048175013a03cc02380ab121603dc47781b31d5a11fc0bf82fd008e24bc3fe865d09ea3f6c04984df0a9e04d469285c512361d8c1d1413588ca201442f804312c503de0238f81125d02ae02380ab01ee3e044e6865d016e277c41c80b909ea3f6c0498451091e1d8c54b8135129e00148198469018e0e0c05181630b0206641728256826b2abc5eb40f78156011c0d980b917ae03347c28651173a01dc5388fdb148e3ab4049903308fe1d8a055c0470cba02dc05c8ad91516138405589f505fa05fc0d98a47034e2f5c23f82f12066437c04940ab808e197405b8ad9032602ac37586ef1b5a3a747e080d30bca10b47678ac681e7027407980f70fb61a6c4fa40f7808e24bc17b88ee81e710240ba809d01e606cc02387fd125e0bd47db87df035638c48be8e1b064e246a079c301013a06cc02380f3035205f405c86c91e822f5a079c40902ea027405c865d01e603dc19990b30d16024c30184ea813b) (q (ReplayFast.packedGroup 6 0x13e464f8bab175a0ca432a9181049214242348651010e0634380916a85131384037917525d2145423b847d063645e434c84c502ca1edc2b39191193d01be8ba806309c20a248ad836f21b206d418d806f0abe158490282bb05324ba423e91790d3213041f5894f0502204c1544299872a018a144d1750aba01bc0c88ff321a901be959831b09123744037423b83ae004210fccfb176e33fc62b8cc68437258c64f88ff0441082e4e990ef0e9507862db85ab193d01c627e8070808b01145b081e1042e36c20f0c0450092159c5b0808908a2406c24084771b6208540f083a1164a10e40e041e1890211dc21d8da282472c2c67b8b4c808b048c022845108ae055a0b1c20d2215048e0918ce30d9611443a541238246078401d90cb02be058a0f0c47709020e7c2ad839b191e048c0f18eb104362d82091c48108ee048c1cf81338ab64192091c123090211dc0f0876f0731048e0918439087612ec22b8481090612bc23b823b07e21584144839f00762cc410f8083042a082c5a180cb08a6161409984bf090a09343b883228513158410f8b4308a642342c8801703be262400391a30bda1abc5ad423b82460f7c21d9251058108ce5a1821f961608cc5a6413383822c92091c48108ee0e6c5c5839880c704cc0318123066e062e18f8cac8267018c09187b501cb22745d2406380c61ed409188ba8113078c15a81de80c7018c2e983030246434419583290512005a031c21f0e06378c8d485d3024643446568561002e19c4334866d034240342d791cb0266029c0f182b500c60222053d0d10752012402285a480c7472c86881e300c6029c09e8139054d029e86880a70126055c0fa40a781ca15b2031ccd51f4a04a41118063014d039623d849108820394208413382462b8c6f191a90e0643442b081a10b5e174c6df895108ae024c80d8f5103e902266f191a90e0643442b081a10b5e4034097813300b200ec04481e3014e08ec2028414814f10cc05384370316061211dcb7516e636fa10fc5d30246434400b823b1041048e0668b45069600dc09081ab019a0d2c09081231772321410f808919a20b3a10fc34b006e033c06687950a3e048409185d3043e02944258b451586105414c84f7081a11ec240900d0782157419592eb010d0d2e1d285d306960f6e3518014879312041e3434b819a0d2c08d43b39fe600521d2c3371a220c6c5818c60866f174c009801486071a9c2e942cf83e2313a14cc4130ca214d41d980c3082907c68688c9f03e219b42e98b050b9a15741e380a107ca3f1c2d683a7199e00548cc90d506061a7c23e846b246e0a6416c41f183e2327c86883a7066e173458283c906460e944db84c50d1a19a41e391ab059e0a9428743c9866e0e8c0dc43c7874e36fc53985d10cd2377a1d2c2ab0a1d0e8e64f833721a20e9c35385d307ca3b944a78813074907c664f90d1074e0cdc2e68b05129e07c433489b7122e0ee20f8c33721a20e8c00282b51f22327c06683df129e0eac18e83a70b9a46540f88dd70d0a0ee43918917078e1aa443a86e887734344118c81304610cde8688c9f07720cdc1e4831d054a434401f85cd160a327c1e083db059e0b346ef43dba1a200fc1e4831d1082327c58285cd07820cdc378836f18e50f26868803f066e011c2e68b05193e0f24191917b05220b641d383c1018648dc6ef8669232a1ba49718ce918d60fdc10181fd160231621e5c3b700950f261908ba887830e9c2e986690bcd0cde02390d1193e143c18f83c11bb64a3419b43c1993e43441dcc3a5074f19c41f385d2866f17348688b051d0e05646ed81390de20cdc6ef43a5a1a2245c118d0d101260d748a186fd04621d3a1d1c3210a1d0dde1418d271bba3e2a1bac64f0bdd011e352804686cf2ca4587845b16590d8e00b908c869f488c263406b88f611fc035434b836a011c352832a85ff123c26f89c1056a0bfa1a4c29d0f522704043433390de011a193c5b1249d00260ed81dd00121802188c311189d0c5e0518f4086234c0c8338cac861f092464f40af8a4602ba006c1cf00190966141873080a30c2412c402b80560142074c0e921610bfe426883e85f317ac95841a38bfe068a03dc1cf00f50bde17f804685870b0c00542f583a217ec0d042f397d614a2178c49307f50bbe22b88fa859301dc547410581fe0414328834085832d0c5a6823516ed09fe020827e851b2b3484a8c9e84ff00ec087425b8b0e3bb211cc295235908167c58d2702b204ec88741a385ae0d8a0cccb3716ee08fc5a64143828606645e4811118110666085924a831b2f145db823f174d062e09e82a682fb013c2c18fee82f32d545ab84c682c72c1c49a8b6480f715d403d415f842a24220a9c3d708910536252814d040a32820a7c3db0f95053610384a4828731b45ec8103181d04de00c88ea826b0e2473940f79b7e157c2ea40f39cee101a073ca6b0032259a06cc52701ce008205ac43d09c202d2064c5611ba102d61f683eb0ac20ebc2e740af8a560ebc25940ab8a8e0f02028c54706fe07fa00fce2308b9006e3408015815601c405a80150126132c4d2801b1c1e3df4301878b1d3a1a444ad813711d63d347be80511291006e0558071002a3c140494015816a26940558071002a032400f894109f61cbc86b896913460bf40bf864f09ce287c4a882df015e) (ReplayFast.packedGroup 6 0x420c26381a78cd21cd209dc06b03e2018c05584e508e204ec3be80ab00d6018c2728e7108f207c4102813f08a2377c072413f80d6018c05584e508a204fc0f881a91ce2069c23c832304f60b2c2ff80d083530f9445d41a789ca11c409d82911bb622ea09fc06309ca06ac10283010352069c09f847f06a239c20d5c06309ca07448688917007e06aa055c06b015608c41b3832316062ea21b3c06b00c608c41f283d507ce02ac049837703e237bc16b8205164e0bbc263881306cd0dde18e806b00c608c41ea83e7015630e41dc82051bde0b5c4004231917602ae055806b064208c4072806306ee0aac0dc80c510820e82155c063040a37bc16b80a307aa0f9c27d81af098e0bbc7f08455055508c603581f121a206bc4a7823085570aac13e427b86460b2c13d42758c1a05d2102c4c5097212fc25a82d501a102ae035806301560814190855905750816055820502e906ce0518fca81571a9c035919506de018c270800909ea02ac1558607074a06cc286850b074616c42e78e7b12fa157c42088e3102609d42a583eb073a0eb43188e90874b02ac30382ab00d61a9c1b78063064615649358cc3064e0e8a055c321117601ac353836f00c61384023800909ea0f7c4a78511050211dc23f8ead01560e8a135c26b1a9501ae302806a873f1954911428b851632e2135ccbd047e3412035cc9f12c6028c035826b09d237f41d2406b993e0e7c165832305aa0b5c4b180a3033244340e883a5027600fc7f08dfd0042048408c83b707c621042728e7108fa01ac124902f00950e967c583a1855605d21cfcc9f12c62eb4299827a872b00ec86541ff804e07fa07bcdc301ed00263528008869710f43df43498f56250219ec20d00d10bc604e805f07a600645538e2513a500360bf830717d6003416f42c781a62ff2136c2a3238a05d2114cd49047e32ea10dc0190f41056e2938536802305640518dfd09ca00fc81c815b0022464418485a883ef085c75841ad8152027c51a41618aba37bc667813482bb07446ae40db8b5a196a033c4611b224a4202dc1cb039e327a01cc3df0ba5008e1848e730bda17a47cb803915de0bd416c824900460a7444140238ea60c247cb803915da23c489f850d0a1639cc2f685e915de0bd416c8f07049e092477d845510ea1c9450b860306de087432a8beb1da6258c02d8121031a008c19c8043205220ec1a4858700ce135c776406780ce25ec26a8eec80cf09c44a084d50f9d008e02d80ff12c60714141865509f20fa42f3802301a6019c0ae897904c21d2c4c58993128232e45b18c211a6e0cf406d816882bb3d5c0bb4067850633ec6538ccb06fa07dc03340d38faa006435a4067994e332c2a9804f02d1016e4b1885f04da033201cce730ea60c247cb865509f2019c163850b0072057406985d3019222bc667855f076e016c2f7803f02c1016e4c490d10a96092410f805b22520582069ce73007205743a980670a1a142c28383091f2e0b1c32a85ed01a607642b385650bde0fb40d640d39312217c069896321be010c01f8249006e1d2c10d86851255086e6e9914282bb00e43a980670a1a142c28383091f2e0b1c2928e730bd219545f581d702ba217c0698963000e437c12480cd006e0bc40c682210b0e09c43ae8f7f0e9505760eb80390ea6019c285850706123e5c1638e73115e25f40ae90d104920884036874b20ea09c20aecf970caa17bc01b8221036e092494140d385be130c7cb8a35019a23d42f740399ce600e42b2855d0aae258c64f845f024209244038221125500e603381b10ea61434285850706123e5c16384fd1ce619545f5803903ae086c09080d301d2327c24e85d281a7075c07f8541049225bc11081c51da606342c3815d0b260d2413882291efe0edc0698978869304541768598845309c43a5876710c9086e8688963049208ac29a896e8073019c3a9850d0a16141c1848f97058e39cc32a8beb035a2a5c01c81610e1a159c06480b507d204842618a1705be0a3c1248811125500e60ab803f007207642bf90d0835b0c2432a84f90ba62fac15e8c2919d635d440983c30451019e0e0806708fe0d22033c3091f2e39cc89f84cf0caa2fac03381d90ac201440788f69001e06b40dd406786123c1c739913f1f2e15a4267821b0ea617b427c806704560d2c4b18dfd02c10d2e3388df10abe0d2c2a5922703750d2e0928dfd17720aa41ce82d5082a2dcc8f640678b9a434403384628437075c1848f97227e15a47398f070caa2fac10d834b250606ea1a5c249045625bc29a81c08437258c64f80cd024a092410d8593082a07121a4c88103750cde20e8aa686671a848c240bd8f6202f2181c0411ff10bfe26280d0817b239405e897085ef213c46f42cf839e08b409a42898b7a04d20dad10716622e3a0d1c1c1101d02ae0d1924c80df32cc0558cba801345d414482ff010e20f4004901b069201bc25b91750512002403782990a4603340da82f706050a26004806f12c62a04066400980de45d4745800905120a64167833322ea0024144829900de217a199c1b506650b3e0598d7f007e367c04980870b3a117c80e8b6b0b3d0a660208088801335fc270806f22ea258c56682ff0dba021c1f88385051e0022144c28900de0b3c14c4303975a17e2167c43d24a24c0a14cc289087a148c6bf806f22ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3aa47df81450f0e1e2c06a87270f263a74001402d99462f7c64b811112c643442a59083046e3d840168c13049e02a4125806f11ba32c41e883e100f20dc41c08ba7007a0164046811d117501e636d8ba7007a016421984c705ae0ab4654402d8ade3d8464b8ca317be04441db8963013201e467a8cdd00321c2c38886cd0f0a03042c7802d0a8a30c40d98d7a80f3258c64b837b1966157c5ef8ca30222083c64c86f507f2106c65d8ba51ba202743508078841f325c1bd8cb307022e9c01e837105d6083c2fa402f8bb2328c08885410abe01bc6598f61005e0dec16d8c9907f2091c609406f99660efc017806e83b70b648468ba5002a0b64051803f018e238c02841b38c6e06cc86885b103b63f1a0f1c9210f3210aa0edc637036619b45d241b38c6e157401f81db0cd619cc0f187030ba206cc2d88b050bcd07c605180a1160a17346ef41e383b619ac33681e308ae04e429c41e39bb63b3440941db8c6e1fb42e98fc700722c142e683e507ce222c09c86371bb60a7c5d441b388aa17340e785b1034106be0f881af008d0386298803f1fc207bc07041ab9c4e25420d4c1bd18c1060e4e78c1682c306f4048413f8642011a09ec09d010a25e2032cdaf1d2601941f880a3228d04be1ec8043204901c6004807081e3088c0f5822503ae0e0c17940db842a2cc2058c2d3069d02be68282411801029e14c829b0e750226154800a809713ec1f383e508a2245c73889b708f61c62023c089014e011c03085b10162012c63b817519920aa2025c0a70112011c581806100c60f7c59381cf007e028c7f080db026203c409c84571bbe37bc50f83b7073e012a023c0db0112029c05181cf01222c940208097212a060c59380af008e0c8c927812f0b7216ec09e881302720f74212413d89ca05441698eee808f028c84a804700820a6c81c8d59228e377400882e10d5102be04480a70122025c02080af0f3e0a646d881db0f521cec49c40af964e022405380a30122425404b8041164a036c191924f0a4614cc2dc81e3015e0a9c165824b02620a0409e83dc815f022404880a701460c8c9278523220e16e4299852b164e073c04b8041212a060c59280db015e0b44122824b030a088c098858d1ae104be193924f1ab2024206dc0db014e022401b80a3018e011c0a0806d013a00547b386170d461c7206dc0a70112036c048806b18ee0c5c09782a902e904be0538089039e16c4031866d02c20f2a06dc0a7011202c463d831d0532057c14785230ace2eb450b8efb012e21141f440b19606344419140a7811217e46298c5d1a2231ea044c67f164a2c9c03f88bb014e42340318061070a158433880170cda0b4c8cd832307520222053c07f00c601841c28b27014e22ec2b091a3000e02a405690cb03be45ec12680db0d4e19a4058867101ef02b400384c701ee011422381b281b701fc84688ba814f01fc45d867f00c2018c1c2908d06c619c4334866d01b60f5c09791ad219626ec053919a825f0ad48bd82a7064e330c05684290541036e0318499025e3a4c054832722f501fe6448c6b04822f5a030c13f027a01ac030804103a2028401084c500c6036c11c906719a23444002818300fe06120c1c503002904fe030806b00c6036c11c83e7122e0f942b080930d960f1c27a84f9027e018c03083df07aa01ac2b084f703060f2420541838082212c81981191f8504fe035806301b6018411c83e7122e024c020813f206604640c1413f80d6018c06d8061027e419c6688d11047207446f782d700fe494209fc06100d6018c06d823907ce245c04983df07ca33440e8813f018606a433485c90bbe0c7c098853516260bba0d4c3cb00c504fe354806100d6018c06d823907ce245c049813f063e060e03183e50d3904fe0358061008234442b081d106460dd40dc881509f60f1a030c3db00c103de1e883d71b8625440229022814f001c19380a680c3018403581a900c60f846e3836f211a16b4571823301ee04f4166828080c301ac09f828f064606a46d8804900c60f840e88dc701920dbc8ca908d0b5a2b8c11980f7027a0a040c1843302fe018400480e9037101861198ae3064607443548631008e14ec285806104b906a60358063027e053414a80db012642340fa414d89ca210a09fc36f00d6265486540db8c6e17ec14b866d1cb63a4c19a406b80d6036c09dd0d112c616c466440db80d617ec09d813f0cda05341918867160607c418282fd24d6036c177414d8cda0a4c88a413f812204ee09d8063193e028c0678043019a048408c92e715860c8418f806b0bf606a42ab807b027e13241168280827f2c342cb413b80d617ec09d8c9f221a066409f82d705aa0f8c1ee814d0aae01ec1678014829b071464f80a30642117c0d48f41029906a622f81c5064204840a6c18d062a0e741c0814d140d02be1d780ae827f04ec64f80a303324434190806b0bf607446d78bad1bd6488c13c80af8a46131c05784e50c4104ee035866d0aba0f9c09d8def160a17345398def03e2333c18f819b04b904ee09d820502fe07c209dc06b0cda0c7c8f18fc6815737bc16b8dde80d701ac03180ab08a2139409f831f027613ec0d781a921a20f9448b803f136e39c481984c51f9106a609f813b064201ac15580e4827702ac03581f1027608142d8806309ca11441f283d107ae) (ReplayFast.packedGroup 6 0x946108d3d07f2015455380578032264a024c05719ae01f419e8d431a02015c66b807d191201245e28207016b01546928209125502ce1048d2480930484024407d80ae0c3c66b40579912015c03e812512c62b341268d2f055a3454692828f03ed01f602b802500fa04b44b182190e1901f669e80b3193e09346978121178a32e401481e11a0207ec02b8575004a308402980ff016a01f43618dc11fee146415681691a2a030414180bf1a9503062ab82f4817f32e4014855102d20a2c1438c471bba345205ac37106fa36a469b40b380ae310469240579912350c02b8bc51a02009461080ff024e048469e8bfd12c633d400c87ef1a6e159c06d8d2480af34040128c2119ba1c3c36b86c703fa014c07f806d191202cc5fe812d12c602649168caf01ba0dc469b81931b7210f402b40b3804a308466e87110f0a07f42b780ff024a34f41628381188e110c2c78cb90a8a18dc6a5402581663534644811d178a04645fe8025159a34f468080ff016a34dc1be80d2816b322408e8bc502322ff40128acd1a0203fc05a8371017e3524060802c817f322408c88e6816b02d46448119159a02fc6448119159a258c3298bfd023a2f1469e8d0101fe0274016802503f627240be801923e902d66448119159a02a408e8bc512c6016c28380d5016a159c6dc83ef0b76093c00a8135045d02d65fe8d3d1a6e0fb41be83bf016a25fa06acc89023a2f1408c8bfd004a2b3468080ff06e2034e123824f19ae3524060c1fb02f902fe1278d48816b006402a8a8c8167047c64440af840e08046a1910b1971026e0938c888123084c4b1406f92da2f12015c06d1a8607cc0f2856f005614141118d370e2236e4749878506e20a742c785451a9501764b6896280af015c02acd4d027e3492024c249159900e619e8d42805b091c66b4011803220dc00c891300ba000c02a8011007200b4217850d003229b455b84dd00de0124726817480df006455389d301ae2f5c60580051dbd012642a88b500921d8c0bb402d80aa138400c85110c3602e442a8a6d156e1a2c301802d0c1605dc0ba87631dca0d146f48151036e23b4082403980ba0154008803925d1015600c80bd019a174c3f2403993120174001801109f201bc06683ab0072138428980550a462eb414682c1193e08ec6ad406f950a186a02ec4e306661a8400892e524d208dc75d86491cc6157402ac53f036d004600c848f022a004402a86490d42398c3018019167629b202ac0110032123c08a8049803229b48598ab6805b00643048ab6802300b400886550032123c08a847d06121d4c16f850b0302204c8794011805a0124059800300324b5c04d80110a16123c121818f02ed0046001802d00920044092843d0072025c0484011805a000c0578e73049e02fc0118121002200b40e78019012e41942b3855b0a4a038c2f08a94802300b427c80af000639cc12780bf0046004402481210136141c02a8249045a17b41848655016a149403780c100ba43a429682f504420af4441406f80321f546ba806e817f04c47528bb8816b00b402480190046141c0088ded146218941354055805a02bc7398249013608b40018049016600641d3908d0e3e174c73d855f0a220f5402a86850442008c42489f8815f026c116800325ae00b402481cf01660e2400c8ab713a61374095884921324bc4283817504a6045204dc003005a012405180190ea611f43b985d3019e37f43ea8043166601be0bb8149188d01260e7802f8caa00ba016c655046e00b4017c4e30d42398c199855d077500b611b8019005a2b344b1806f005e0b1c00c9202805f000c270843d016a0fbc0248db10ace16ec02883890046436a016c003015e02fc11e86550612174c04d843d0b62423438f8cb51cf632dc017802d1976092464c40af8006006432a830925ae174c04d908d0fda1c7c9028d7b0abe05dc3448bf709ae116c978409b8ba608dc86882df019202d40c0804910c501be4e08a310c4a02bc6a5403d819a0eac4a78eb90e4a29342b491368007000c01e8193036e441401e8193036e000c00c806f09c202f40668bd680df00f400180190caa13e40378477091e04540b88193013602e40db8bd7136e43ca04dc0191de62452037c05f007a000c32a83091f2e064c0db80b900de034c06685d317b501be05c8193036e00649048f8517ae00142f78edf006e302c5ce80d7059100f601e806f0006006432a82bf09f206dc489830b02fe4a0c96a82e30a16141c03c81c910ea131c2dd80c10db2026c1da40c1803204541388149057605d40ac860e81371c9413b92d50a16143400c82bf05c605fc185865509f21b642f68023001a19640d08483090e07641a9809b1bbe00dc0e2839b066d026e1f68c97235e0cda03cd2830e4a05fc185865509f211447018875098e2fac2dd815b0db21d8c1da406f807a000c32a84f9091a165436280b9038e16645eb848f08d100f600186550d42398c96a8603036e06447ab859880070704246809b00be02e417481c100321954001806f028205240a38aa9145a139c785861d007901be78e849b00bd000e0b8805f0172134400181891bfe1e6c37781092109000e02f80b900320afc0a3806f10a6215c001406f80be02e41748655029205040e08019022a1eb42738f0b007b3714238891714c6054c5ec400386aa)) (q (ReplayFast.packedGroup 6 0x2ec402a40bd81324c0c4de8bad0a46494414c832b0242046a05ac5b5112a024a059c39319e502be8e281b31a4d02ae68392df180502661d98098813702740c389691ef6268a04cc5bf013a061c4b4887d1345024627484170122185433c4091882e09bc7974081863e011a037c0471919002e64f801d0016012c6274069a4c60052025c13f00c21e9200ecc9f0b96002c0488c4f0cda19a400e90d107be0f9406280c300de012c73e839d01020574010404b8016327c2e58c4f0cda19a4868806f00d202441ef801d009602646428855093a03ac1b9801902562502037c4ad08ae01bc1e3409981860f941ef84ad190a026c04c80ef0861026e22b817b078d02661b98019190e026480e404b818a0f941ef84ad023204842e68c69078e06ec0ce804b06e600642f0898280970f7c025815d06d901a604890d10186031464f83e507aa0f7c62786690cda172c00584ad09d23b940ae8069036217341e3806f030a00844098afb0552026c15e406982ba1444214806f004201a457d8873057902662098855130614d42f0401d993e313c334866d0122002c25690d10b9a07c40628ddf003a01bc24e80990b3a475c29a81ed0aea15e406c818501c20aa404dc2cd01d1026633680c5003a19a4037849d07ca39f4409808115f6107c1b482bc80df12b409c82ef0551007600e91bb00de0b0c3ee8156812302440e08c60812302546d38091012a327c1ef8500812313a404a84fd01221454972847708fa02ec64f800b095a192434c819d1bbe4342048c0950122327a04ac6a1002902461ef8da6811f3b94357408b86d6169a005c01500161a8c627400b8c92434464f81f10b9a022c0478c4f0cda05d406284f91bbe002c0488185093a055461e8f8b059a03a415b409185de04e461e408f8116327c86883df012a06a2045d283193e05d4627866d05720962044c6a10ee501f61e2896880df074404440698bae204a02cc2050155013686681b32479012620b83870d5900ae2718332804b0094015805500bd00ae644802b009900e60208048805700e40298d011a7a04445fe810b1842044c5e28c8900b62f8404f802b1a92009400a80590be2343202cc3b70056352401b809f004a2ddc5bc819f1fda045c1b884931afe07cc347856b07160e3469b82551a86151c0f38cd680a73224026c055004a0702024c24f193d00b66ad8f40805701a40158049005a009405988f68057014c69e8049005a009466b8d01009a01a402c8bc51fde1c3c38887690f0a349410b8d4300560e0459782c520b60edc1ce83450a8a078a02cccd7009a016401640699a02014c69e802d004a0444085827f17fa40cc610404d9a02014c69e8049005a00946d88d37009a0444085811317fa30845e281b506063f7c8858541076e0dc40f38d4280b308546924053804a322402a841300a50136024802500aa0bda024c1f31a02012402680af1789013601680491a0207cc012808b19ae07f48858d4280933494016804d178a01246108d0117fa040c4508bfd1a0207cc0128b31107a36c413089090662248439d80550179013668081f3005a081c0fd8d4300d2335a024c049178a34040f9820703f6350c64e8cd6809307cc01680250076465a016ccb9009a00b4037807d178a01644b181f316ee2de41cb8d4303f2012466b407d84023402037c02d193e258c0378845178901be0378cd7191201340d68963193e34040168cb9004a2ddc5bc80291fde1c2c50e8fe10e0a34dc62392490aa6352c0e18283050a3454002807d03364b9c4a783dd05ae36ca03ec963004a3b7c02a8161085e4b9a037c04d048e327a01cc41322a900b60168039178900b6680804d193e00b402689631972080469e8113005200940be837d1a6e01760219032809b258c01c8bc5009a340469e8c2107f2041c2ec8025123e2804066404d9842340401c8bc5020e32e41008029009a258c64f80a3004a04bc69b85531a4a017466b8fbb02fa379438583710e8e3f8469b8025188e052c49083431666266a02ecd01184200e45e28963004a327c0978d370b8e350c1088025131204fc6a64053a2aa0702024c08f1a4900e64b1803710be0096029805d00de00e402980911a7a07cc4b18c9f009235240128c2119ae097c3ff85a1175a0c2400a406f8422349202ec0391972014c02e8bc5005207cc4b180491a9234040128c211a8615244988381042634f2029c03912c632e40248d491a02009461080531a86080c0488d3d07f2282c21a840f081a2804503847b096228241c08421178a0274090851080a700e44b1804900a625b45e282131a9200946108d3d07f2282c21a8a0107fe281a029c03912c632e4680820100dd00e6680803919ae014c0fd81fd178a2e2c6a14053804a30840248d4920b2370438a870f0dae014c68080ff04ce01f405a8bfd0132037c1fc8d3d017e030404d8bc4818334040128c210092352482c8dc10e2a03fc133801902020edc01540bf804a30840248d4900a6416438786d701fe2ff404c80df07f234f41fa80190d8e2e2c5e28129245a04048a690f0816b1c4439b8025184201246a48c89024a34f400a83f90d02147203ecd01004a30840248d4920b2370438a80ff0436099a01cc0b503e6340401c8cc11a86081c4568bc4807301246808025086a01f404d8bc5040e00e203ec0491a92) (ReplayFast.packedGroup 6 0xb8c037806700fa002407f8003001225ec01780090e1225da037c00900de01ec536407d801229b203dc07100df01ec043813700f601bc03e808706163e5c32e848d25aa09942858507063201e439e87931d461d2a043c00900060206004897880fb019c0048069000625dc474899104ca0c645a58f130e7101ee03d80090cba4b5c8fc407b801201f2038c01912d101be0428969001213f432e91f880d303ec034406b80320274929896880d3162429785f10659019e46a800915290196004832e80c700240e0406180da05aa02cc30d14f90156004892a80a733f45db837d19f50146004813c809b258c5d68c9e8097341c0868c02807f00241b980191306264c20d809c802f002400b803f1959005e00f8565002e2cc40008009003e005c6d8856503ba08dc02384e90cda0fc435785691b5d011e00486b0803f04ec5d240178012007c00b803f959a19b4358401d801206f433f40178012007c00b866f0d61005e004801f0d62002400f8017003a075414e8e270aca08dc33686670d5e048c2b48daf098e0fc41f780ad06b60e3c95b8391044607a4010817b037a01fa00fc009002e07547138565195a26f438f84e90cd62e040688009001a24da00ec0090c3a1ac4656908d1379005e00485650c6e08dc74984950076005c00e84e5107e11f400086b10cda1abc3098aed00c9007624a803b000218dc74980170c4a13a42b2866d07e2019431380090bf61abc1848a16802f0c44566866d06de0cd46c440138012072c0e7801c80131e7403880550026002403082d900d2423400b807100aa004c0048061142e3bec06983f11b6203547604017803e005c0318071002600240308055008e0c943d48052803f002403180d4802f018c00480710026034c15a8c288013004c038805505f600fc83285250012025c561827d05b10026009803f1d26005c049801f009a0024038805505f6011c092804102ca16a444a403f802e024c009801f009a0024038805505f6011c0928121039600fc0788db1220e012c04b894b02ca449439d404b80e2015416c90ff05f100fe00b809300e2015417d8013014e0a3c04b82d8802f004c00f804d001201c402a82fb008e049401f801705320a3c2b38efb05b2285c1f48096802f004c00f81cb001201c402a82fb008e048401f80f1002e012a01fc275007d0136004807100aa0bec02381210396334468880f120cd00fe22c803f009711640388379013900fe00f800900e2015417d80470242004c0e580170c9e021c179822320ca248c83381eb0a4a29a42bb8096803f01c4004805505f6011c08c80132216083412f82570b6e15d404b8847085a17cc7f9855b00f604cc10e8093039609dc34386031df6049450b87ed07d20ce400f825b09aa135c4cf401380e2030c026803f00a2012c5d280550102013401f805100c6002c274804b0c86287c056816f1d2a180c863809300123b0407c8f970b9602443278beb0026011c0908119018a07bc12f91270d0a019c279405180aa013401f864f17d6258c785881300a20c942f182930ced014609f806b054500fe023800900b2258c0928c9f009a26140518055001204fc0358efb142e0a8c01f8dfd07d2342c47180510d510166037804d0fda016409f806b0549016603787ed00c6015402684ad17022e941f380590552076c3f4847d1fca0052037c06f0011020694b8008809b015417d817500aa01340238009027e01ac77d8a17015e349c8e2896302b2119c7af8e86809b313c4c28b81170a2e94026805900c5011e023832880df06bc627400980de011c04d86a700aa002403580812212287a04dc071001201bc09f806b0102015435482d90caa0b7405680bf00de011c00480e480df00245d2809b014601c4037409b8012313a037cf41023500260388009016a01bc6d8801700aa030403080c906c6035c04086a91df6285c32a83f117d6026c0e585f1059e45b40ec80f481af01bc0608061019200241b189bc819301540c582d88183002466880c124a20fca060c00900aa02d4037831b051e494416c40b580e2304406940539b620c6c41e8efb066211c404940098f3a0024029926100e2034c1928741010d014e0388054801304fc02380090082014c02a86a710f6494412e80c907e5014e02981d70012010402381cb10f649442f7838303d6095a029c00900823a4c833892324a242540668a6908e602d2004c04701821a8c004805300aa1c940dc40c180e2030204cc0991a79030603486a880c3034c02a80d7002e07540eb82950c9e0a5c0608061051e41e206bc0d3051e014c69440c385f60152029c6a901ae1a3c03080d3052e0a540e5805515de17c42b3846f01860534248844100a5035e354805500c22b3416b808101a60a5c14a81cb0d3e11f411681350ace11ba04dc4450135034e069809300d2035c06a89bc81af3a4c8d6908d1b8e18a40fa40d381a626f406980d5827e30a2069c0691d26018c8d6836f066901a6034805480a7105402940c38126369419840bd804a30cc11a8c34813705b4029c053013318645fc40558136015404c813f07e5026e06180bd00aa04fc0698041175a028c2919147220e027404d81870c06268c1d8807281a7015409f80991851030e1ed805481833c2c33e80930bfa0cc205fcfe104d902f602a8099027e272a02ac099017a))) (q (q (ReplayFast.packedGroup 6 0x42540e2405d8046017401f801d0682027c08990950319017601f8341003a0174029404980923c9c0234065816a034200ec0230039012e3da8ba4803b00fc044804b007e043c03c807f011202fc36a80c501722b8c33f80650cd200740a74065807e022408780c500c902e62d880a9049e08bc12580b8818b104c286914f021a2f5a05cc015059e172c06a407f807e043c05c807f0a1a1b5456680a900f2005c02384e90e7e19f205cc03f0096022203cc03f0daa02e4566824f004a02241238079009e089c00a8be917fe1a0413189da817300fc36a80b921a216c412381cd00aa25bc2e840b9807e022405f80b90ba502fe5a6810d161502e601f810f0ac2022420986d50f6a2b8c2e8890d0ce236fc05c91cb229e00760cd801c817300fc0868bd70336143400e4089976e2e3c13280b90101018607f807500c203341ef8025031a08d4044409b804a063411a8a991765018608380ff00ea03341ef8025047e01840c192511825018603a80ff04ca0184069809b019a0f7c04f909500a203a204dc0ff00ea1434364809b00ce10e418185c12395018607f8075000202fc04f80c507be35fc0128067047e425403040c581fe033205fc001020e03fc60d8c1f06fe019c6bf80cc81372e74643837f1905017e5db805f19fd02269288bb280f32ebc663810d17c501c6031807e80db420c2634061831a117c1bf8cb280bf0dfc67d4059949a030202bc48f09be00bc03c403f80be008e02b803f01d6027426680151efa1e2c74e87930f0e1c9c02c801900c225a407f87ab05ce18d431c80850a8a008c1b890c902d607fc159406180ae027400a803f01d6133407f806d010a008c392837104d23df43c3878b0e4e1e4c74e8639219218d40b58061056101b602b80c880c315140ff405980b2015e00a806900ae00ac17286a109c6490c03380ed010a456c3018649007e03ac0308019005e25a47178a550df205d46ca8ecd09a61d2a030c0850102037c816861d02e9015e00a8057010a01c4023801500ae0214011803d248a0274039878b1d3a0184000405780ae0bb402b803d007e3a6c075405780ae1d2c01f8081019205c4075803d09b239a40a08de90c0603143324057810205c4779803c807f005401f84e101da021402b8089013601b43a5872100f9022600a803f09c203b40428057017e01a4350915b01120d2c23e874b1c021db42678174813700f4304806d0f4e0202036c0190d7d015e036874b013600fc00a834b0caa01a429e805701c6054454b821d091e1d8c18488b1059e218a071ca97002a0874350803d091e138403490e91bd2019c3018e2d0c6a1f4c3dd8f130942125c32f85bf01c60a22042c6cf0109038e03488b10029026e01f801500da1d2c1a586a1007a138407681751e2e100c040406d80da019c00a803f01362a8c02b409b88963c4c3dd809a80af015c048409b802a18d4751860322b600f2036c44b007e005421e8493011200f4304863520ea1f14432806d067247941cd8f5713260d7c27786b8807f00fc02cc0ff00a2021404d80e2807f006402c8969007e027431f92c3132d016600c91cd128200fc00a872500b21d2c73e8d5721d1016604e8069002a3c140ba904d0ad200f201fc0f1002a03bc551809d002a016400c894100ce264c01f82730f0e36b43af80f281e303bc04e8067002a13b40408ea90f0e1e2c3af80f10be202441b0880d080d03c6040809d002a016407840ef813a005402c85d901de0204078c0851d521e1c3c58dad0f2602040b88069002a40540cb807d05ca17b4739865501aa18b476d857681df027400a805900320d22076d235004503ae4c5801901250046249839880130024008408f8012023a024c0090091000e004800281d300240b040e7801206aa072c0090351038e004885a81c3002417840df8012082a06ec009066d03660048b3c81af00240d140bb801202ea06ac0090f19034e0048988819300241a3405f8012017a062c0090fa9030e00485008183002475c40bf80122a4a05ac0091c4d02be004908e814f0024447409b801206ea04cc009036d025e00481be8127002454f409180122a9a043c0090d5d021600489d280f71a14110805480eb17841ce80668057456c01586a10aba13fa038c023061a06c4076843f2261009e0048ab68047002403889790012009c0388ab7004601d4859817680eb016426f848f004613740b987971c0a39a2038c02305ce019c03887390e7a1e4c74e830d16ce2da47d340719d8a008a02cc009004e01443588059004501be004891c804f01bc028806f013a13b401380670e96112c6af87870c461e2a013c023004e495431c402780de008c03380750b161164173802704d20abc3968e6f1bf21bfc139402785ce1974013830d1a25009e00c9031253e0c4c2fb873d004e4292037d15b00561574350853f00d3002442a402380d201c41858f97005e008c04e406980de00f6004827080470024037827100e200f4942800900e200f403d84fd0e4a0c2c00c80ed0f9a220423f848b00460ae419d83fd03a500f603d801911d601c427e8067084e00241858eb91f2e4a0c0bf80690cb2093c223803d192e04d42b0809880e301c403dc00900de019c03d8913010e29bc4b0808501ce06c40d2915b0d42064476a8a670c0604542cd8a64810f4b5c028407b8012) (ReplayFast.packedGroup 5 0x7c18380fb0049007e001802311950076327801b000643442d880130ba2157402086788027000c2a5823700460f3483588cb001700bc00a4005800608dc0008023003615545c5854b210643442d880050ba20f34005822b05a641ac4658001004610bc0178d0d1e864c02005c00100062e2c86890830a96006c0144005800600045c5801f000600045c58023000a018c45d4005800a193c00d80950cf1001600180011716420c2a5801b000a2e92001c00100460c5c0008037004600fc00d80030026002c1ef83e507aa02d402180c7003a49b2021cb8b09020114612840b00ce010c13280dd16e5010e25f84bd16a22d4c1bd81788083143445d403980c619fa014c0d10cd22e92010c22b00520082018c5b10152032c1258beb045d00a605a8457030202c45f5402589f6030403782ff090a27a200ec649002900461b2801b1b32102c8068df10be213042af855d0022036200dc023003613a427180cd00e1006e274801b0ce2008c066890c803713a400d84e309d2008c06680d6803719c40018ba4800b43444b180d11b5e16c40d3400380460332000c01d0036000402183e50abe0d745a280cf014202942e98703082e039a000c023003a00fc0128341013e01d484a801b0aaa0014000802904ca020400a8051000637bc0724029969e2d3463583c70336025a002c01d004a01d400280cd0036155401f8341013e13d40048053169a31ac0338d7f23ca0f1c0cd80fc801300fc132808100120052012c01b24d2007200dc025003a006c0208023206500960148031003a006c012816300be019c01c8023007e1b24024843900c5012601180cd003900c601c8023003a0f640664029803a006c01281630072008c01f8061143a0f640978183020e026a012c01d0036008c0669251004a007401c83d9007e006c1db8029188202ca014c01d00c2087a00dc03f004a063464f802904c608fc0838c13049e08a42d182471932013c00d85708053327c00e80290492340c01c8023025e33ec65180a3004a3f8461a804900be117c1ab80310a850126011801d000a00a402481f321f1012601480550422272a014c18d007e00a403b806680530dc40e68025194615340c68029003a00e40118c9f025e33ec051819900b603341e78fe100f601541db90e90872164c2c8833f01d2341c02380490e9a41ac383804d0fea070a01cc023007e009400e8341013e017484a9033051a06340218039022633ec68183bd048e1d140e68a53198d017602e8371003a00fc1a0802519fa2f040e28263046a339c1278d3f048e334c7f787110f0a150c6908c411a75017600e8023007e0d0404f806700ba)) (q (ReplayFast.packedGroup 4 0x1c2000c007014600040118f40800f000c16080050002008c00d80af000e192401640078006327c0028001004619740438007042a22840af828f1b62034c41e8a691bd233ec05e845b02ee00cc678400780060fca002c003003619ec327800517ca4c0a002c9bd000700fc001800b003a16c411780a90156002400e800b0b6208bc05680071b5e00140018023003619a4006856103be019405a87b50906114c04580f6801b152c0364009803a002c00180010046006c27a800d0cd203442a5856101b600245a3400d80460004005801d0b6208bc0068007001e000c972808d0872012a006c4930c95002e008801d0f6a002c011800100220e5401d864f000608dc2b0801d001a02645928013016a036c00d83d7079a005c2b480211f0e19e4153808f11c5002e0018237001500760018023007202546564013800200441ca85610076077c3278003004600fc009801d00ce020c03180390062050a00ec01306e20044000803b072a193c0018023007e3fb400680970285004e00984fd000200441ca8003046e15a405d4013802202d42b080030046006c3da85d1046636fc0bf80950185004600182370016000c0098c9721a216c411b8023003e2e9400885cb010e0e2402c40118046108c0b680fb0021004e00190d10036008c009801d088a) (q (ReplayFast.packedGroup 3 0x1c00280190069001e00380150e961a8401e800504a200fa003c069002a000c26f848f000a006402b835912d1001600180a7000a01f4028801501020c340158027216618ac08a4005802a000c96a8001004e029c023808100ae3b5c3a54003800602740008007004e01cc3c38dad010a005480a800500f9001e0008003010a00f401f90bf0699000e0428003007e000401e80070699000e01f80030126000405b8026800700fc040800b0df61e4c74e8002801702140b8801520a2065492c8090801303fc031400781fe0262002c4fd0612008c06a85d90be20382001c6630c6a43040b34001800600040028023012a) (ReplayFast.packedGroup 0 0xfc0038003002a00242468005000e01ac000803c800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30624 : (runProg 6 (evenMask 217) (s30624,get4 s30624 0) p30624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h27 h30 h56 h60 h64 h76 h78 h87 h88 h91 h94 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u60 (R u27 (R u12 Z1423 12) 27) 60)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u12 Z2252 12) 43) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s30624 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4036 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1001,Z5372,Z1001,Z1001⟩,⟨Z2021,(R (R Z7007 u30 30) u94 94),Z2021,Z2021⟩,Z2942⟩,⟨⟨Z174,Z4560,Z174,Z174⟩,⟨(R Z1306 u91 91),Z5741,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2232 107),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3211⟩,⟨⟨Z354,Z4833,Z354,Z354⟩,⟨(R u87 Z1606 87),(R Z5984 u88 88),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R (R Z7656 u30 30) u88 88) u94 94),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3467⟩,⟨⟨(R u109 Z663 109),(R Z5160 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1856,(R (R (R Z6598 u30 30) u64 64) u94 94),Z1856,Z1856⟩,(R u113 Z2616 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4167 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1038 u88 88),Z5603,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2060,(R (R Z7141 u30 30) u94 94),Z2060,Z2060⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z225 65),Z4616,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1353,Z5766,Z1353,Z1353⟩,⟨(R u45 Z2307 45),(R (R Z7424 u28 28) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3293⟩,⟨⟨Z390,(R (R Z4890 u56 56) u120 120),Z390,Z390⟩,⟨Z1670,(R (R Z6253 u16 16) u28 28),Z1670,Z1670⟩,⟨(R u113 Z2506 113),(R (R (R Z7735 u28 28) u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3560⟩,⟨⟨Z756,(R Z5186 u78 78),Z756,Z756⟩,⟨Z1888,(R (R Z6778 u16 16) u64 64),Z1888,Z1888⟩,Z2681,Z3795⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4248,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1111 22),(R (R Z5628 u56 56) u120 120),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R Z2096 u120 120),(R Z7255 u28 28),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u45 Z3115 45)⟩,⟨⟨Z269,(R (R Z4696 u56 56) u120 120),Z269,Z269⟩,⟨Z1477,(R (R Z5807 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u109 Z2325 109),(R Z7478 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3339⟩,⟨⟨Z459,(R (R (R Z5069 u56 56) u78 78) u120 120),Z459,Z459⟩,⟨Z1755,(R Z6400 u64 64),Z1755,Z1755⟩,⟨Z2522,(R (R (R Z7786 u30 30) u64 64) u94 94),Z2522,Z2522⟩,Z3619⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z5245,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1959,(R (R Z6850 u30 30) u94 94),Z1959,Z1959⟩,Z2742,Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4455 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1212 22),Z5652,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R Z2178 u44 44),(R Z7303 u16 16),(R Z2178 u44 44),(R Z2178 u44 44)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z328,(R Z4755 u78 78),Z328,Z328⟩,⟨(R Z1517 u94 94),(R (R Z5843 u56 56) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2357 109),(R (R (R Z7588 u28 28) u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3433⟩,⟨⟨(R u107 Z556 107),(R Z5138 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u43 Z1789 43),(R (R (R Z6534 u28 28) u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2555 113),Z3683⟩,⟨⟨Z933,Z5290,Z933,Z933⟩,⟨Z1986,(R Z6945 u64 64),Z1986,Z1986⟩,(R (R Z2810 u23 23) u56 56),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4138 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1017,(R (R Z5393 u56 56) u120 120),Z1017,Z1017⟩,⟨Z2043,(R (R Z7056 u16 16) u88 88),Z2043,Z2043⟩,(R u60 Z2958 60)⟩,⟨⟨Z186,Z4568,Z186,Z186⟩,⟨Z1317,(R (R Z5748 u56 56) u120 120),Z1317,Z1317⟩,⟨(R u107 Z2239 107),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3238⟩,⟨⟨Z360,Z4851,Z360,Z360⟩,⟨(R u87 Z1613 87),(R (R Z6065 u30 30) u94 94),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2479,(R Z7668 u88 88),Z2479,Z2479⟩,Z3498⟩,⟨⟨(R Z693 u16 16),(R Z5166 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1863 u44 44),Z6653,(R Z1863 u44 44),(R Z1863 u44 44)⟩,(R u60 Z2636 60),Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1068 u23 23),Z5608,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z2072 u56 56),(R Z7180 u16 16),(R Z2072 u56 56),(R Z2072 u56 56)⟩,Z2997⟩,⟨⟨(R u65 Z232 65),(R (R Z4636 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1358 u94 94),Z5774,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2311 45),(R (R Z7435 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R Z400 u88 88),Z4896,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1675 u88 88) u94 94),(R Z6266 u16 16),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u113 Z2510 113),(R (R (R (R Z7740 u28 28) u30 30) u64 64) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3574⟩,⟨⟨Z774,Z5199,Z774,Z774⟩,⟨(R u45 Z1898 45),Z6788,(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2705,Z3811⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4295,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1187 87),(R (R Z5634 u56 56) u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2101 u120 120),(R (R Z7263 u30 30) u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z295 u78 78),Z4707,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1491 u30 30),Z5816,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨Z2329,(R Z7507 u88 88),Z2329,Z2329⟩,Z3359⟩,⟨⟨(R u12 Z472 12),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1770,(R (R Z6456 u28 28) u88 88),Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R (R Z7791 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5262,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1967,(R Z6885 u16 16),Z1967,Z1967⟩,Z2768,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4465,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,Z5711,Z1254,Z1254⟩,⟨Z2202,(R Z7328 u16 16),Z2202,Z2202⟩,Z3186⟩,⟨⟨(R u87 Z332 87),(R Z4763 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1575,(R (R Z5853 u56 56) u120 120),Z1575,Z1575⟩,⟨(R u109 Z2363 109),(R (R Z7600 u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3439⟩,⟨⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R Z5144 u56 56) u78 78) u120 120),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,⟨(R u107 Z1819 107),(R (R Z6571 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2574,Z3694⟩,⟨⟨(R u87 Z968 87),Z5301,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1990,(R (R (R Z6973 u30 30) u88 88) u94 94),Z1990,Z1990⟩,(R u87 Z2828 87),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4148 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1024,Z5410,Z1024,Z1024⟩,⟨Z2048,(R (R Z7067 u16 16) u64 64),Z2048,Z2048⟩,Z2971⟩,⟨⟨(R Z191 u76 76),(R (R Z4575 u56 56) u120 120),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1336,Z5755,Z1336,Z1336⟩,⟨(R u107 Z2270 107),(R Z7383 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3246⟩,⟨⟨Z369,Z4863,Z369,Z369⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z6198 u30 30) u94 94),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨Z2483,(R Z7695 u28 28),Z2483,Z2483⟩,Z3506⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5173 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1876,Z6725,Z1876,Z1876⟩,Z2664,Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4188 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1096 22),Z5615,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2079,(R (R Z7193 u30 30) u94 94),Z2079,Z2079⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z244,(R (R Z4677 u56 56) u120 120),Z244,Z244⟩,⟨(R (R (R u27 (R Z1384 u11 11) 27) u28 28) u59 59),(R (R Z5779 u56 56) u120 120),(R (R (R u27 (R Z1384 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1384 u11 11) 27) u28 28) u59 59)⟩,⟨(R u109 Z2315 109),(R (R Z7453 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R Z404 u88 88),Z4903,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6296,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2514 113),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3589⟩,⟨⟨Z812,(R (R Z5204 u56 56) u120 120),Z812,Z812⟩,⟨(R u109 Z1925 109),Z6801,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2714 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4426,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1191 87),(R (R Z5639 u56 56) u120 120),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7273,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z4716 u56 56) u120 120),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1506,(R (R Z5828 u56 56) u120 120),Z1506,Z1506⟩,⟨(R u45 Z2333 45),(R (R Z7531 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3382⟩,⟨⟨Z495,(R Z5117 u78 78),Z495,Z495⟩,⟨Z1775,(R Z6466 u88 88),Z1775,Z1775⟩,⟨(R u49 Z2531 49),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5271,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1975,(R Z6917 u16 16),Z1975,Z1975⟩,(R (R Z2783 u86 86) u120 120),Z3875⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4514,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u27 Z1267 27),(R (R Z5721 u56 56) u120 120),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2206,(R (R Z7339 u16 16) u88 88),Z2206,Z2206⟩,Z3198⟩,⟨⟨(R u87 Z336 87),Z4782,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1582,Z5862,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3455⟩,⟨⟨(R u45 Z622 45),(R Z5149 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1837,(R (R Z6576 u30 30) u94 94),Z1837,Z1837⟩,(R u49 Z2588 49),Z3712⟩,⟨⟨(R Z986 u91 91),Z5306,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1994,(R (R (R Z6992 u28 28) u30 30) u94 94),Z1994,Z1994⟩,(R u87 Z2833 87),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4156 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,Z5417,Z1031,Z1031⟩,⟨Z2053,(R (R (R Z7128 u28 28) u30 30) u94 94),Z2053,Z2053⟩,Z2989⟩,⟨⟨(R u1 Z195 1),Z4592,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1343,Z5761,Z1343,Z1343⟩,⟨(R u45 Z2299 45),(R (R Z7402 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3260⟩,⟨⟨Z381,(R (R Z4872 u56 56) u120 120),Z381,Z381⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z6240 u16 16),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3553⟩,⟨⟨(R (R Z749 u11 11) u16 16),(R Z5181 u78 78),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨Z1884,(R Z6764 u16 16),Z1884,Z1884⟩,(R Z2677 u120 120),Z3771⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4238 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1102 22),(R (R Z5621 u56 56) u120 120),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2086,(R (R Z7237 u64 64) u88 88),Z2086,Z2086⟩,(R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64)⟩,⟨⟨(R u22 Z261 22),Z4688,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R Z5785 u56 56) u120 120),(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R u109 Z2321 109),(R (R Z7457 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3323⟩,⟨⟨(R u65 Z437 65),(R Z5064 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1731,(R (R Z6316 u30 30) u94 94),Z1731,Z1731⟩,⟨(R u113 Z2518 113),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3614⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z5239,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1950,(R Z6824 u88 88),Z1950,Z1950⟩,(R u113 Z2725 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4448,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5645,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2155,(R Z7293 u16 16),Z2155,Z2155⟩,(R u109 Z3151 109)⟩,⟨⟨Z315,(R (R Z4720 u56 56) u120 120),Z315,Z315⟩,⟨(R Z1513 u94 94),(R (R Z5834 u56 56) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2337 45),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3392⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z5122 u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1780,(R (R Z6489 u64 64) u88 88),Z1780,Z1780⟩,(R u113 Z2551 113),Z3672⟩,⟨⟨Z929,(R (R Z5281 u56 56) u120 120),Z929,Z929⟩,⟨Z1982,(R Z6926 u16 16),Z1982,Z1982⟩,Z2787,Z3879⟩⟩,⟨⟨⟨Z160,(R (R Z4538 u56 56) u120 120),Z160,Z160⟩,⟨(R Z1301 u91 91),(R (R Z5734 u56 56) u120 120),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u107 Z2227 107),(R (R Z7352 u16 16) u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u87 Z345 87),Z4827,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u27 Z1591 27),(R (R Z5871 u56 56) u120 120),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3462⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5153 u56 56) u78 78) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1847,(R (R Z6588 u30 30) u94 94),Z1847,Z1847⟩,(R u113 Z2604 113),Z3719⟩,⟨⟨Z993,Z5342,Z993,Z993⟩,⟨Z2006,(R (R Z7003 u30 30) u94 94),Z2006,Z2006⟩,(R u113 Z2924 113),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4124 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1002,(R (R Z5378 u56 56) u120 120),Z1002,Z1002⟩,⟨Z2032,(R (R (R Z7008 u30 30) u64 64) u94 94),Z2032,Z2032⟩,Z2946⟩,⟨⟨Z177,Z4565,Z177,Z177⟩,⟨Z1307,(R (R Z5743 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u107 Z2233 107),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z356,(R (R Z4834 u56 56) u120 120),Z356,Z356⟩,⟨(R u87 Z1607 87),(R Z5992 u28 28),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z7657 u30 30) u88 88) u94 94),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3488⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1858 u44 44),(R (R (R Z6599 u30 30) u64 64) u94 94),(R Z1858 u44 44),(R Z1858 u44 44)⟩,(R u113 Z2617 113),Z3735⟩⟩,⟨⟨⟨Z35,(R Z4168 u78 78),Z35,Z35⟩,⟨(R Z1040 u88 88),(R (R Z5604 u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2062,(R (R (R Z7144 u30 30) u64 64) u94 94),Z2062,Z2062⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z226 65),Z4620,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1354 u94 94),Z5767,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2308 45),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3294⟩,⟨⟨Z392,Z4892,Z392,Z392⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R (R Z6257 u16 16) u30 30) u94 94),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2507 113),(R (R (R Z7736 u28 28) u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3564⟩,⟨⟨Z761,(R (R (R Z5188 u56 56) u78 78) u120 120),Z761,Z761⟩,⟨Z1889,Z6779,Z1889,Z1889⟩,(R u49 Z2682 49),Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4280,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1114 22),Z5630,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R Z2098 u120 120),(R (R Z7256 u28 28) u64 64),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u45 Z3117 45)⟩,⟨⟨Z277,Z4701,Z277,Z277⟩,⟨Z1479,Z5809,Z1479,Z1479⟩,⟨(R u109 Z2326 109),(R (R Z7492 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3351⟩,⟨⟨(R u12 Z460 12),(R Z5071 u78 78),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1756,(R (R Z6414 u30 30) u94 94),Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R (R Z7787 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5246,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1962,(R (R Z6851 u30 30) u94 94),Z1962,Z1962⟩,(R u22 Z2743 22),Z3862⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4456 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1213 22),Z5708,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R Z2179 u44 44),(R (R Z7306 u16 16) u64 64),(R Z2179 u44 44),(R Z2179 u44 44)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u87 Z329 87),(R Z4757 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1518,Z5845,Z1518,Z1518⟩,⟨(R u109 Z2358 109),(R Z7593 u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3434⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z5140 u78 78),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1807,(R Z6552 u28 28),Z1807,Z1807⟩,(R u113 Z2556 113),Z3684⟩,⟨⟨(R Z934 u86 86),Z5291,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1987,(R (R Z6950 u30 30) u94 94),Z1987,Z1987⟩,(R (R Z2811 u23 23) u56 56),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4139 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,(R (R Z5399 u56 56) u120 120),Z1018,Z1018⟩,⟨Z2044,(R (R (R Z7059 u16 16) u30 30) u94 94),Z2044,Z2044⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z188 u76 76),Z4572,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1327,(R (R Z5749 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u107 Z2240 107),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3239⟩,⟨⟨Z363,(R (R Z4855 u56 56) u120 120),Z363,Z363⟩,⟨Z1614,(R (R Z6066 u30 30) u94 94),Z1614,Z1614⟩,⟨Z2480,(R Z7673 u88 88),Z2480,Z2480⟩,Z3500⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z5168 u56 56) u78 78) u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1867,(R Z6688 u64 64),Z1867,Z1867⟩,(R u60 Z2642 60),Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4175 u56 56) u78 78) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1082 87),Z5611,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z2075 u56 56),(R Z7182 u16 16),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u65 Z233 65),Z4648,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1359 u94 94),(R (R Z5775 u56 56) u120 120),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2312 45),(R (R (R Z7444 u28 28) u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z401,Z4897,Z401,Z401⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z6276 u16 16),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u113 Z2511 113),(R Z7748 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩,⟨⟨Z775,Z5200,Z775,Z775⟩,⟨(R u45 Z1904 45),(R Z6794 u88 88),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2708 113),Z3818⟩⟩,⟨⟨⟨Z87,Z4296,Z87,Z87⟩,⟨(R u87 Z1188 87),Z5636,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z296 u86 86),Z4708,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1503,(R (R Z5819 u56 56) u120 120),Z1503,Z1503⟩,⟨(R u45 Z2330 45),(R Z7508 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3372⟩,⟨⟨(R u12 Z475 12),(R Z5086 u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1771,(R (R (R Z6457 u30 30) u88 88) u94 94),Z1771,Z1771⟩,⟨(R u49 Z2528 49),(R (R Z7792 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5263,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1968,(R (R Z6892 u30 30) u94 94),Z1968,Z1968⟩,Z2777,Z3868⟩⟩,⟨⟨⟨Z139,Z4466,Z139,Z139⟩,⟨(R u27 Z1255 27),Z5712,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2203,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z2203,Z2203⟩,Z3189⟩,⟨⟨Z333,(R (R (R Z4764 u56 56) u78 78) u120 120),Z333,Z333⟩,⟨Z1576,Z5855,Z1576,Z1576⟩,⟨(R Z2381 u78 78),(R (R Z7601 u30 30) u94 94),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3451⟩,⟨⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R Z5146 u78 78),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨(R u107 Z1827 107),(R (R Z6572 u30 30) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2576 49),Z3707⟩,⟨⟨(R u87 Z969 87),Z5302,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1991,(R Z6975 u88 88),Z1991,Z1991⟩,Z2830,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4149 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,Z5411,Z1025,Z1025⟩,⟨Z2049,(R (R Z7073 u30 30) u94 94),Z2049,Z2049⟩,Z2978⟩,⟨⟨(R Z192 u76 76),(R (R Z4576 u56 56) u120 120),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1337,Z5756,Z1337,Z1337⟩,⟨(R u107 Z2273 107),(R Z7384 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3248⟩,⟨⟨Z372,(R (R Z4864 u56 56) u120 120),Z372,Z372⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z6200 u30 30) u94 94),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2484,(R (R Z7697 u30 30) u94 94),Z2484,Z2484⟩,Z3517⟩,⟨⟨Z724,(R (R (R Z5174 u56 56) u78 78) u120 120),Z724,Z724⟩,⟨Z1878,(R Z6730 u64 64),Z1878,Z1878⟩,Z2670,Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4216,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1098 22),Z5616,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2080,(R (R Z7218 u30 30) u94 94),Z2080,Z2080⟩,(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64)⟩,⟨⟨Z247,(R (R Z4678 u56 56) u120 120),Z247,Z247⟩,⟨(R (R (R u27 (R Z1385 u11 11) 27) u28 28) u59 59),Z5781,(R (R (R u27 (R Z1385 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1385 u11 11) 27) u28 28) u59 59)⟩,⟨(R u109 Z2316 109),(R (R Z7454 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3317⟩,⟨⟨(R Z405 u88 88),(R Z5057 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6304 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7776 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591⟩,⟨⟨Z813,Z5206,Z813,Z813⟩,⟨(R u109 Z1931 109),(R (R Z6809 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2718 113),Z3842⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4429,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1192 87),Z5641,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7276,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z300,(R (R Z4717 u56 56) u120 120),Z300,Z300⟩,⟨Z1507,Z5830,Z1507,Z1507⟩,⟨(R u45 Z2334 45),(R (R Z7533 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3384⟩,⟨⟨Z505,(R Z5118 u78 78),Z505,Z505⟩,⟨Z1776,(R Z6470 u88 88),Z1776,Z1776⟩,⟨(R u49 Z2532 49),(R Z7807 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3653⟩,⟨⟨Z907,(R (R Z5273 u56 56) u120 120),Z907,Z907⟩,⟨Z1976,(R (R Z6920 u16 16) u88 88),Z1976,Z1976⟩,(R (R Z2784 u86 86) u120 120),Z3876⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4520,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1279,Z5723,Z1279,Z1279⟩,⟨(R u43 Z2216 43),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3201⟩,⟨⟨(R u87 Z340 87),Z4789,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u27 Z1584 27),(R (R Z5864 u56 56) u120 120),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R (R Z7643 u28 28) u30 30) u88 88) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3456⟩,⟨⟨(R u45 Z628 45),(R Z5150 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1838,(R (R Z6578 u30 30) u94 94),Z1838,Z1838⟩,(R u49 Z2591 49),Z3713⟩,⟨⟨Z989,(R (R Z5308 u56 56) u120 120),Z989,Z989⟩,⟨Z1995,(R Z6994 u28 28),Z1995,Z1995⟩,(R Z2834 u120 120),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4160 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1035,Z5599,Z1035,Z1035⟩,⟨Z2054,(R (R Z7138 u30 30) u94 94),Z2054,Z2054⟩,Z2990⟩,⟨⟨(R u1 Z200 1),Z4596,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1347,Z5762,Z1347,Z1347⟩,⟨(R u45 Z2300 45),Z7406,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3261⟩,⟨⟨Z383,(R (R Z4879 u56 56) u120 120),Z383,Z383⟩,⟨Z1657,(R (R Z6245 u16 16) u88 88),Z1657,Z1657⟩,⟨(R u49 Z2491 49),Z7710,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3555⟩,⟨⟨Z752,(R Z5182 u78 78),Z752,Z752⟩,⟨Z1885,(R (R Z6767 u16 16) u88 88),Z1885,Z1885⟩,(R Z2678 u124 124),Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4239 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1105 22),Z5623,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2088,(R Z7238 u28 28),Z2088,Z2088⟩,Z3105⟩,⟨⟨Z262,Z4692,Z262,Z262⟩,⟨(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R Z5792 u56 56) u120 120),(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R (R Z1463 u76 76) u91 91) u124 124)⟩,⟨(R u109 Z2322 109),(R (R Z7458 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3324⟩,⟨⟨(R u65 Z440 65),(R Z5065 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1742,(R Z6348 u64 64),Z1742,Z1742⟩,⟨(R u113 Z2519 113),(R (R Z7782 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3615⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z5241,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1953,(R (R (R Z6839 u28 28) u30 30) u94 94),Z1953,Z1953⟩,(R u113 Z2726 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4452,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5646,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2175,(R (R Z7295 u16 16) u88 88),Z2175,Z2175⟩,Z3153⟩,⟨⟨Z318,Z4732,Z318,Z318⟩,⟨(R Z1514 u94 94),Z5837,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2338 45),(R (R Z7568 u28 28) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3412⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5123 u56 56) u78 78) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1781,(R (R Z6490 u64 64) u88 88),Z1781,Z1781⟩,(R u113 Z2552 113),Z3674⟩,⟨⟨(R Z930 u86 86),Z5283,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1983,(R Z6928 u16 16),Z1983,Z1983⟩,Z2801,Z3880⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4540 u56 56) u120 120),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1302 u91 91),Z5736,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u107 Z2228 107),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u87 Z346 87),Z4828,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1600 87),(R Z5968 u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3463⟩,⟨⟨(R u109 Z657 109),(R Z5155 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1849,(R (R Z6594 u30 30) u94 94),Z1849,Z1849⟩,(R u113 Z2605 113),Z3721⟩,⟨⟨Z995,(R (R Z5348 u56 56) u120 120),Z995,Z995⟩,⟨Z2017,(R (R Z7004 u30 30) u94 94),Z2017,Z2017⟩,(R u113 Z2928 113),(R (R Z4033 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4128 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,Z5384,Z1005,Z1005⟩,⟨Z2035,(R Z7021 u64 64),Z2035,Z2035⟩,(R u60 Z2947 60)⟩,⟨⟨Z179,Z4566,Z179,Z179⟩,⟨Z1315,Z5745,Z1315,Z1315⟩,⟨(R u107 Z2234 107),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z357,Z4836,Z357,Z357⟩,⟨Z1608,(R Z6028 u64 64),Z1608,Z1608⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z7658 u30 30) u88 88) u94 94),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3489⟩,⟨⟨(R Z665 u78 78),(R Z5163 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1859 u44 44),(R (R (R Z6600 u30 30) u64 64) u94 94),(R Z1859 u44 44),(R Z1859 u44 44)⟩,Z2626,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4172 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1041 u88 88),Z5606,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2064,(R Z7172 u64 64),Z2064,Z2064⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z227 65),Z4624,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1355 u94 94),Z5768,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2309 45),(R Z7429 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3300⟩,⟨⟨Z394,Z4893,Z394,Z394⟩,⟨(R (R Z1673 u88 88) u94 94),(R (R (R Z6258 u16 16) u30 30) u94 94),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u113 Z2508 113),(R (R (R Z7737 u28 28) u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3569⟩,⟨⟨Z772,(R (R (R Z5189 u56 56) u78 78) u120 120),Z772,Z772⟩,⟨Z1890,(R Z6781 u88 88),Z1890,Z1890⟩,(R u49 Z2688 49),Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4292,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1185 87),Z5631,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2099 u120 120),(R (R Z7260 u30 30) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u45 Z3119 45)⟩,⟨⟨Z286,Z4704,Z286,Z286⟩,⟨(R Z1489 u30 30),(R (R Z5812 u56 56) u120 120),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2327 109),(R (R Z7502 u28 28) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3352⟩,⟨⟨(R u12 Z470 12),(R Z5072 u78 78),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1768,(R (R Z6416 u30 30) u94 94),Z1768,Z1768⟩,⟨(R u49 Z2524 49),(R (R Z7789 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5259,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1964,(R (R Z6852 u30 30) u94 94),Z1964,Z1964⟩,(R u22 Z2754 22),Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4462,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1215 22),Z5709,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2199,(R (R (R Z7311 u16 16) u30 30) u94 94),Z2199,Z2199⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z330,(R Z4758 u78 78),Z330,Z330⟩,⟨Z1572,(R (R Z5848 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u109 Z2360 109),(R (R Z7598 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3436⟩,⟨⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R Z5142 u78 78),(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44)⟩,⟨(R u107 Z1815 107),(R Z6554 u28 28),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2557 113),Z3688⟩,⟨⟨Z936,Z5296,Z936,Z936⟩,⟨Z1988,(R (R Z6962 u30 30) u94 94),Z1988,Z1988⟩,(R (R Z2812 u23 23) u56 56),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4140 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1019,(R (R Z5404 u56 56) u120 120),Z1019,Z1019⟩,⟨Z2046,(R Z7060 u16 16),Z2046,Z2046⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z189 u76 76),(R (R Z4573 u56 56) u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1330 u28 28) u30 30),Z5753,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2241 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3241⟩,⟨⟨Z365,Z4857,Z365,Z365⟩,⟨(R u87 Z1618 87),(R (R Z6068 u30 30) u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2481,(R Z7680 u88 88),Z2481,Z2481⟩,Z3501⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5170 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1873,(R Z6715 u16 16),Z1873,Z1873⟩,(R u60 Z2648 60),Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1083 87),Z5612,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2076,(R Z7186 u16 16),Z2076,Z2076⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z237 65),(R (R Z4660 u56 56) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u27 Z1371 27),Z5777,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2313 109),(R Z7448 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R Z402 u88 88),(R (R Z4899 u56 56) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1678,(R Z6286 u16 16),Z1678,Z1678⟩,⟨(R u113 Z2512 113),(R (R Z7768 u28 28) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3578⟩,⟨⟨Z776,Z5201,Z776,Z776⟩,⟨(R u109 Z1918 109),(R Z6796 u28 28),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2712 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4300 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1189 87),Z5637,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7270,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4713 u56 56) u120 120),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1504,Z5821,Z1504,Z1504⟩,⟨(R u45 Z2331 45),(R (R (R Z7522 u28 28) u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3373⟩,⟨⟨Z478,(R Z5087 u78 78),Z478,Z478⟩,⟨Z1772,(R (R (R Z6458 u30 30) u88 88) u94 94),Z1772,Z1772⟩,⟨(R u49 Z2529 49),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5264 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1972,(R Z6905 u88 88),Z1972,Z1972⟩,(R Z2781 u120 120),Z3873⟩⟩,⟨⟨⟨Z141,Z4467,Z141,Z141⟩,⟨(R u27 Z1257 27),(R (R Z5713 u56 56) u120 120),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2204,(R (R Z7337 u16 16) u88 88),Z2204,Z2204⟩,Z3195⟩,⟨⟨(R u87 Z334 87),Z4774,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u27 Z1578 27),(R (R Z5858 u56 56) u120 120),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7603 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3452⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z5147 u78 78),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u107 Z1828 107),(R (R Z6573 u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2578 49),Z3708⟩,⟨⟨Z972,(R (R Z5303 u56 56) u120 120),Z972,Z972⟩,⟨Z1992,(R Z6980 u88 88),Z1992,Z1992⟩,(R u87 Z2831 87),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4151 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,(R (R Z5413 u56 56) u120 120),Z1029,Z1029⟩,⟨Z2050,(R (R Z7098 u30 30) u94 94),Z2050,Z2050⟩,Z2979⟩,⟨⟨(R Z193 u76 76),Z4584,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1341,(R (R Z5757 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u45 Z2297 45),(R (R Z7394 u16 16) u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3252⟩,⟨⟨(R Z375 u16 16),Z4866,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6227,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2485,(R (R Z7701 u30 30) u94 94),Z2485,Z2485⟩,Z3545⟩,⟨⟨(R (R Z746 u11 11) u16 16),(R Z5178 u78 78),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨Z1881,(R (R Z6739 u30 30) u94 94),Z1881,Z1881⟩,(R (R Z2675 u120 120) u124 124),Z3767⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4224,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1099 22),Z5619,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2082,(R (R (R Z7229 u30 30) u88 88) u94 94),Z2082,Z2082⟩,(R (R u60 (R (R (R Z3075 u28 28) u44 44) u59 59) 60) u64 64)⟩,⟨⟨(R u22 Z255 22),(R (R Z4679 u56 56) u120 120),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1450,Z5782,Z1450,Z1450⟩,⟨(R u109 Z2317 109),(R (R Z7455 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3321⟩,⟨⟨(R u1 Z414 1),(R Z5060 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6312 u28 28),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z7777 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3595⟩,⟨⟨Z823,Z5207,Z823,Z823⟩,⟨Z1939,(R (R Z6819 u28 28) u88 88),Z1939,Z1939⟩,(R u113 Z2719 113),Z3847⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4430,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1193 87),Z5642,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7278,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨Z302,(R (R Z4718 u56 56) u120 120),Z302,Z302⟩,⟨Z1509,Z5831,Z1509,Z1509⟩,⟨(R u45 Z2335 45),(R (R Z7534 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3385⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5119 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1778,(R Z6474 u88 88),Z1778,Z1778⟩,⟨(R u113 Z2549 113),(R Z7817 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3656⟩,⟨⟨Z923,Z5275,Z923,Z923⟩,⟨Z1979,(R (R Z6922 u16 16) u28 28),Z1979,Z1979⟩,(R Z2785 u86 86),Z3877⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4532,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1286,(R (R Z5728 u56 56) u120 120),Z1286,Z1286⟩,⟨(R (R (R u43 (R Z2225 u11 11) 43) u44 44) u59 59),(R (R Z7343 u16 16) u28 28),(R (R (R u43 (R Z2225 u11 11) 43) u44 44) u59 59),(R (R (R u43 (R Z2225 u11 11) 43) u44 44) u59 59)⟩,Z3205⟩,⟨⟨(R u87 Z342 87),Z4793,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u27 Z1585 27),(R (R Z5865 u56 56) u120 120),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7647 u28 28) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3458⟩,⟨⟨(R u45 Z631 45),(R Z5151 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1840,(R (R Z6580 u30 30) u94 94),Z1840,Z1840⟩,(R u113 Z2602 113),Z3715⟩,⟨⟨Z990,(R (R Z5309 u56 56) u120 120),Z990,Z990⟩,⟨Z1996,(R (R Z7001 u30 30) u94 94),Z1996,Z1996⟩,Z2893,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4165 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1036 u88 88),Z5600,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2056,(R (R Z7139 u30 30) u94 94),Z2056,Z2056⟩,Z2991⟩,⟨⟨(R u1 Z206 1),Z4600,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1348,Z5763,Z1348,Z1348⟩,⟨(R u45 Z2301 45),(R Z7413 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3262⟩,⟨⟨Z384,Z4881,Z384,Z384⟩,⟨Z1658,(R (R Z6248 u16 16) u88 88),Z1658,Z1658⟩,⟨(R u49 Z2495 49),(R (R (R Z7733 u28 28) u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3557⟩,⟨⟨Z753,(R (R (R Z5183 u56 56) u78 78) u120 120),Z753,Z753⟩,⟨Z1886,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1886,Z1886⟩,(R (R Z2679 u120 120) u124 124),Z3793⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4240 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1107 22),Z5624,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2090,(R (R Z7239 u30 30) u94 94),Z2090,Z2090⟩,(R u45 Z3108 45)⟩,⟨⟨(R u22 Z263 22),(R (R Z4693 u56 56) u120 120),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R Z5798 u56 56) u120 120),(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R (R Z1464 u76 76) u91 91) u124 124)⟩,⟨(R u109 Z2323 109),(R (R Z7459 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3325⟩,⟨⟨(R u65 Z449 65),(R Z5067 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1748,(R Z6356 u88 88),Z1748,Z1748⟩,⟨(R u113 Z2520 113),(R (R Z7783 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3616⟩,⟨⟨(R Z827 u78 78),Z5242,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1955,(R Z6843 u28 28),Z1955,Z1955⟩,Z2731,Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4453 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5648 u56 56) u120 120),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R Z2176 u44 44),(R (R (R Z7298 u16 16) u30 30) u94 94),(R Z2176 u44 44),(R Z2176 u44 44)⟩,Z3158⟩,⟨⟨(R Z321 u23 23),(R Z4751 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1515 u94 94),(R (R Z5839 u56 56) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2339 45),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3418⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z5125 u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1782,(R (R Z6492 u64 64) u88 88),Z1782,Z1782⟩,(R u113 Z2553 113),Z3675⟩,⟨⟨(R Z931 u86 86),Z5284,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1984,(R (R Z6931 u16 16) u64 64),Z1984,Z1984⟩,Z2804,Z3881⟩⟩,⟨⟨⟨Z164,Z4554,Z164,Z164⟩,⟨(R Z1304 u91 91),Z5738,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2229 107),(R (R Z7354 u16 16) u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3209 u94 94)⟩,⟨⟨Z348,Z4830,Z348,Z348⟩,⟨Z1601,Z5972,Z1601,Z1601⟩,⟨Z2435,(R (R (R Z7654 u30 30) u88 88) u94 94),Z2435,Z2435⟩,Z3464⟩,⟨⟨(R u109 Z659 109),(R Z5156 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1850,(R (R Z6596 u30 30) u94 94),Z1850,Z1850⟩,(R u113 Z2613 113),Z3722⟩,⟨⟨Z996,Z5368,Z996,Z996⟩,⟨Z2018,(R (R Z7005 u30 30) u94 94),Z2018,Z2018⟩,(R u113 Z2934 113),(R (R Z4034 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4137 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1008,(R (R Z5386 u56 56) u120 120),Z1008,Z1008⟩,⟨Z2038,(R Z7033 u64 64),Z2038,Z2038⟩,(R u60 Z2957 60)⟩,⟨⟨Z183,Z4567,Z183,Z183⟩,⟨Z1316,Z5746,Z1316,Z1316⟩,⟨(R u107 Z2238 107),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z359,Z4837,Z359,Z359⟩,⟨(R u87 Z1612 87),(R Z6062 u28 28),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2477,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),Z2477,Z2477⟩,Z3495⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5164 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1862 u44 44),Z6629,(R Z1862 u44 44),(R Z1862 u44 44)⟩,Z2628,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4173 u56 56) u78 78) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,Z5607,Z1042,Z1042⟩,⟨Z2067,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2067,Z2067⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z231 65),Z4632,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1356 u94 94),(R (R Z5770 u56 56) u120 120),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2310 45),(R Z7430 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3306⟩,⟨⟨Z397,(R (R Z4894 u56 56) u120 120),Z397,Z397⟩,⟨(R Z1674 u94 94),(R (R (R Z6260 u16 16) u30 30) u94 94),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2509 113),(R (R (R Z7739 u28 28) u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3572⟩,⟨⟨Z773,(R Z5192 u78 78),Z773,Z773⟩,⟨(R u45 Z1892 45),(R (R Z6784 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2694 49),Z3808⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4293,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1186 87),Z5632,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2100 u120 120),(R (R Z7261 u30 30) u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4705,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1490 u30 30),(R (R Z5813 u56 56) u120 120),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2328 109),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3357⟩,⟨⟨(R u12 Z471 12),(R Z5083 u78 78),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1769,(R (R Z6454 u28 28) u88 88),Z1769,Z1769⟩,⟨(R u49 Z2525 49),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5260,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1965,(R (R (R Z6855 u30 30) u64 64) u94 94),Z1965,Z1965⟩,(R Z2755 u56 56),Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4464,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1226 u23 23) u56 56),Z5710,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2201,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2201,Z2201⟩,Z3185⟩,⟨⟨Z331,(R Z4760 u78 78),Z331,Z331⟩,⟨(R u27 Z1573 27),(R (R Z5849 u56 56) u120 120),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2361 109),(R (R Z7599 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3437⟩,⟨⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R Z5143 u78 78),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨(R u107 Z1818 107),(R (R Z6569 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2558 113),Z3690⟩,⟨⟨(R Z959 u23 23),(R (R Z5299 u56 56) u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1989,(R (R Z6972 u28 28) u88 88),Z1989,Z1989⟩,Z2827,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4145 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z5408 u56 56) u120 120),Z1023,Z1023⟩,⟨Z2047,(R Z7062 u16 16),Z2047,Z2047⟩,Z2965⟩,⟨⟨Z190,(R (R Z4574 u56 56) u120 120),Z190,Z190⟩,⟨Z1335,Z5754,Z1335,Z1335⟩,⟨(R u107 Z2269 107),(R (R Z7382 u16 16) u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3242⟩,⟨⟨Z366,Z4860,Z366,Z366⟩,⟨Z1625,(R Z6170 u16 16),Z1625,Z1625⟩,⟨Z2482,(R (R (R Z7688 u28 28) u30 30) u94 94),Z2482,Z2482⟩,Z3505⟩,⟨⟨(R Z696 u30 30),(R Z5171 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1875,(R (R Z6722 u30 30) u94 94),Z1875,Z1875⟩,(R Z2651 u56 56),Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4184 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1093 u86 86),(R (R Z5613 u56 56) u120 120),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2077,(R (R Z7187 u16 16) u64 64),Z2077,Z2077⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z239 65),Z4676,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R u27 (R Z1383 u11 11) 27) u28 28) u59 59),Z5778,(R (R (R u27 (R Z1383 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1383 u11 11) 27) u28 28) u59 59)⟩,⟨(R u109 Z2314 109),(R Z7449 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R Z403 u88 88),(R (R Z4900 u56 56) u120 120),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6289 u16 16) u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z7772 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3579⟩,⟨⟨Z811,Z5203,Z811,Z811⟩,⟨(R u109 Z1924 109),(R (R Z6797 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2713 113),Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4308,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1190 87),Z5638,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7271 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4714 u56 56) u120 120),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1505,(R (R Z5824 u56 56) u120 120),Z1505,Z1505⟩,⟨(R u45 Z2332 45),(R Z7526 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3375⟩,⟨⟨Z484,(R Z5116 u78 78),Z484,Z484⟩,⟨Z1774,(R (R (R Z6460 u30 30) u88 88) u94 94),Z1774,Z1774⟩,⟨(R u49 Z2530 49),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5266,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1973,(R (R Z6908 u30 30) u94 94),Z1973,Z1973⟩,(R (R Z2782 u86 86) u120 120),Z3874⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4468,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u27 Z1266 27),Z5715,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2205,(R (R Z7338 u16 16) u88 88),Z2205,Z2205⟩,Z3196⟩,⟨⟨Z335,(R (R Z4780 u56 56) u120 120),Z335,Z335⟩,⟨(R u27 Z1579 27),(R (R Z5859 u56 56) u120 120),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3454⟩,⟨⟨Z618,(R Z5148 u78 78),Z618,Z618⟩,⟨Z1833,(R (R Z6574 u30 30) u94 94),Z1833,Z1833⟩,(R u49 Z2579 49),Z3710⟩,⟨⟨(R u87 Z981 87),Z5305,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1993,(R (R Z6983 u30 30) u94 94),Z1993,Z1993⟩,(R u87 Z2832 87),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4152 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,(R (R Z5414 u56 56) u120 120),Z1030,Z1030⟩,⟨Z2051,(R (R (R Z7109 u30 30) u88 88) u94 94),Z2051,Z2051⟩,Z2982⟩,⟨⟨Z194,Z4588,Z194,Z194⟩,⟨Z1342,Z5760,Z1342,Z1342⟩,⟨(R u45 Z2298 45),(R Z7399 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3258⟩,⟨⟨Z380,Z4870,Z380,Z380⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6236 u16 16),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2486,(R (R Z7703 u30 30) u94 94),Z2486,Z2486⟩,Z3547⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R (R (R Z5179 u56 56) u78 78) u120 120),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨Z1882,(R (R Z6755 u30 30) u94 94),Z1882,Z1882⟩,(R (R Z2676 u120 120) u124 124),Z3769⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4237 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1101 22),Z5620,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2084,(R Z7233 u88 88),Z2084,Z2084⟩,(R u60 (R (R (R Z3076 u28 28) u44 44) u59 59) 60)⟩,⟨⟨Z256,(R (R Z4680 u56 56) u120 120),Z256,Z256⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z5784 u56 56) u120 120),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2320 109),(R (R Z7456 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3322⟩,⟨⟨(R u65 Z434 65),(R Z5062 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6314 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z7778 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3613⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z5238,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1943,(R (R (R Z6820 u30 30) u88 88) u94 94),Z1943,Z1943⟩,(R u113 Z2720 113),Z3848⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4431,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5643 u56 56) u120 120),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7285,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z309,(R (R Z4719 u56 56) u120 120),Z309,Z309⟩,⟨Z1510,(R (R Z5833 u56 56) u120 120),Z1510,Z1510⟩,⟨(R u45 Z2336 45),(R (R Z7535 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3388⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5121 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1779,(R Z6476 u88 88),Z1779,Z1779⟩,(R u113 Z2550 113),Z3671⟩,⟨⟨Z924,Z5280,Z924,Z924⟩,⟨Z1981,(R (R (R Z6923 u16 16) u30 30) u94 94),Z1981,Z1981⟩,(R (R Z2786 u86 86) u120 120),Z3878⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4537 u56 56) u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1287,Z5730,Z1287,Z1287⟩,⟨(R u107 Z2226 107),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u87 Z343 87),(R (R Z4795 u56 56) u120 120),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1588,Z5868,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7648 u28 28) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3460⟩,⟨⟨(R u45 Z633 45),(R Z5152 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1841,(R (R Z6586 u30 30) u94 94),Z1841,Z1841⟩,(R u113 Z2603 113),Z3716⟩,⟨⟨Z992,Z5312,Z992,Z992⟩,⟨Z2003,(R (R Z7002 u30 30) u94 94),Z2003,Z2003⟩,(R u49 Z2902 49),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4166 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1037 u88 88),Z5602,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2058,(R (R Z7140 u30 30) u94 94),Z2058,Z2058⟩,Z2992⟩,⟨⟨(R u65 Z221 65),(R (R Z4608 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1349,(R (R Z5764 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u45 Z2306 45),(R (R Z7414 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3263⟩,⟨⟨Z388,(R (R Z4885 u56 56) u120 120),Z388,Z388⟩,⟨Z1661,(R Z6249 u16 16),Z1661,Z1661⟩,⟨(R u49 Z2505 49),(R (R (R Z7734 u28 28) u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3559⟩,⟨⟨Z755,(R Z5185 u78 78),Z755,Z755⟩,⟨Z1887,(R Z6774 u16 16),Z1887,Z1887⟩,(R (R Z2680 u120 120) u124 124),Z3794⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4246,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1108 22),Z5626,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2093,(R (R (R Z7248 u28 28) u30 30) u94 94),Z2093,Z2093⟩,(R u45 Z3113 45)⟩,⟨⟨(R u22 Z267 22),(R (R Z4694 u56 56) u120 120),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1466,(R (R Z5803 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u109 Z2324 109),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3326⟩,⟨⟨Z455,(R Z5068 u78 78),Z455,Z455⟩,⟨Z1754,(R Z6364 u28 28),Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R (R Z7784 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3618⟩,⟨⟨(R Z828 u76 76),(R (R Z5243 u56 56) u120 120),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1956,(R (R Z6849 u30 30) u94 94),Z1956,Z1956⟩,Z2734,Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4454 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5649 u56 56) u120 120),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2177 u44 44),(R Z7302 u16 16),(R Z2177 u44 44),(R Z2177 u44 44)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z323 u23 23),(R Z4752 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1516 u94 94),Z5841,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2356 109),(R (R Z7579 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3432⟩,⟨⟨(R u107 Z551 107),(R Z5126 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1784,(R (R (R Z6533 u28 28) u30 30) u94 94),Z1784,Z1784⟩,(R u113 Z2554 113),Z3680⟩,⟨⟨(R Z932 u86 86),(R (R Z5288 u56 56) u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1985,(R (R Z6937 u30 30) u94 94),Z1985,Z1985⟩,(R (R Z2809 u23 23) u56 56),Z3882⟩⟩,⟨⟨⟨Z173,Z4556,Z173,Z173⟩,⟨Z1305,(R (R Z5739 u56 56) u120 120),Z1305,Z1305⟩,⟨(R u107 Z2230 107),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3210 u94 94)⟩,⟨⟨Z353,Z4832,Z353,Z353⟩,⟨Z1602,Z5976,Z1602,Z1602⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R (R Z7655 u30 30) u88 88) u94 94),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3465⟩,⟨⟨(R u109 Z660 109),(R Z5157 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1853,(R (R (R Z6597 u30 30) u64 64) u94 94),Z1853,Z1853⟩,(R u113 Z2614 113),Z3724⟩,⟨⟨Z999,(R (R Z5369 u56 56) u120 120),Z999,Z999⟩,⟨Z2020,(R (R Z7006 u30 30) u94 94),Z2020,Z2020⟩,(R u113 Z2937 113),(R (R Z4035 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30624 ok30624)
