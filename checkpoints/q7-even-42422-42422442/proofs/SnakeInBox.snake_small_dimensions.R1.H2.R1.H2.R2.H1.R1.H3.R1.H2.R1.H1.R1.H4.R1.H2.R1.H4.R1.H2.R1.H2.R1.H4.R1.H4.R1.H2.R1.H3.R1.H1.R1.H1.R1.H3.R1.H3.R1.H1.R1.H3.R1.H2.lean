import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s31851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 94568200896536) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 136353133035596) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063176) (lf 93468420816916) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11342520453) (lf 3252619) (lf 11342520453) (lf 11342520453)) (node (lf 4228259855) (lf 1008898681950502940) (lf 4228259855) (lf 4228259855)) (node (lf 134704738771093) (lf 9298113889528636407886) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192058063) (lf 6936741473815424745508) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1220629) (lf 900827138461597726) (lf 1220629) (lf 1220629)) (node (lf 12685041819) (lf 1144046255204073500) (lf 12685041819) (lf 12685041819)) (node (lf 1827037) (lf 12617244732) (lf 1827037) (lf 1827037)) (node (lf 8121147495) (lf 103359462211632) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478164998020038606860) (lf 954873085252239432) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 46734412161093) (lf 123156577386536) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 9002749775282748817420) (lf 1925315) (lf 1925315)) (lf 1148555360443547838))) (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 1044928033423917192) (lf 7379562404179991855128) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 990904631520952460) (lf 138553498501216) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943819) (lf 765702107344224292) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 35737416605737) (lf 13690830876) (lf 35737416605737) (lf 35737416605737)) (node (lf 581655) (lf 9372063005305799114848) (lf 581655) (lf 581655)) (node (lf 62129722695761) (lf 7231970443788607258660) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080579607) (lf 1135014319756378152) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311901) (lf 9150359766565317345310) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389402717) (lf 828750301493657608) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466164280) (lf 1062977062656868400) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 123708011454623) (lf 1117009268907638868) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172895966150788) (lf 9371954888128416448552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 1044912086343614476) (lf 16443580645) (lf 16443580645)) (lf 3326217))) (node (node (node (lf 10000375941) (lf 3440987) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 9298086838244058185752) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071978770998051014) (lf 9150512907644345892928) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507057873101) (lf 107762877497392) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11610988677) (lf 954870333587488792) (lf 11610988677) (lf 11610988677)) (node (lf 12416508055) (lf 918844280247222300) (lf 12416508055) (lf 12416508055)) (node (lf 9076798002143725928598) (lf 1071979316391034894) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1990771) (lf 8560118003799113007142) (lf 1990771) (lf 1990771))) (node (node (lf 10330428896601853558792) (lf 14228414548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575583) (lf 8265006123018195828766) (lf 12953575583) (lf 12953575583)) (node (lf 1040479) (lf 855758700152225800) (lf 1040479) (lf 1040479)) (node (lf 16980599027) (lf 8707718990081450033212) (lf 16980599027) (lf 16980599027))) (node (node (lf 10773348923201055662114) (lf 774702701744455704) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 44535120437257) (lf 7822320301741961707564) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 8707745985290935238668) (lf 15638257831) (lf 15638257831)) (lf 3473693))) (node (node (node (lf 11208417415) (lf 3309929) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 756691601501437980) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396716465226540220488) (lf 7600977402648716738632) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9298240007368016167084) (lf 127554087092304) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10805698701) (lf 112161125400604) (lf 10805698701) (lf 10805698701)) (node (lf 1405189058732695592) (lf 1008919572671741980) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 15101272265) (lf 1044957720237375526) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028083) (lf 846770193803214890) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2080612379) (lf 16913031292) (lf 2080612379) (lf 2080612379)) (node (lf 1441187618913452080) (lf 9298113863140357341214) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 123709958095008) (lf 6936642381429482881036) (lf 123709958095008) (lf 123709958095008)) (node (lf 139105067245805) (lf 127556100358206) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1035920284480454790) (lf 7379409281792660979736) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1044953874296258696) (lf 123158187999296) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 108807751488355205353373736) (lf 130851414065166) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 9150359763266782461976) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132727140365) (lf 123159127523406) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150666052579047833768) (lf 1062930883168043028) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13490135177) (lf 3449251) (lf 13490135177) (lf 13490135177)) (node (lf 4228210703) (lf 1144006672784883740) (lf 4228210703) (lf 4228210703)) (node (lf 8117540287063797563540) (lf 9372062995410194464846) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9372026984762366017742) (lf 93469494558756) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46731190509573) (lf 1080971123556745246) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819259563) (lf 92369580261406) (lf 12819259563) (lf 12819259563)) (node (lf 1810587) (lf 15571083368) (lf 1810587) (lf 1810587)) (node (lf 17114800375) (lf 1098981670956531760) (lf 17114800375) (lf 17114800375))) (node (node (lf 10551960982613777399830) (lf 1135017070347386952) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 139649252048936) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 765688905688498188) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3178833) (lf 2483101701) (lf 2483101701)) (node (lf 10994736873683535806474) (lf 8855301930079440338968) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1062970472097415308) (lf 139654083887216) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224444023324234301610) (lf 765703206855852070) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3473791) (lf 13624500363) (lf 13624500363)) (node (lf 11216124835161333661736) (lf 16107044892) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1827033) (lf 122604673695752) (lf 1827033) (lf 1827033)) (node (lf 13577312605488510992464) (lf 8707718976887310499876) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268893331) (lf 11543273516) (lf 10268893331) (lf 10268893331)) (node (lf 16980123837) (lf 112160789856286) (lf 16980123837) (lf 16980123837)) (node (lf 6241820701) (lf 738665108900970504) (lf 6241820701) (lf 6241820701)) (node (lf 136905775554793) (lf 16375513136) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15101075617) (lf 1117015865977405536) (lf 15101075617) (lf 15101075617)) (node (lf 98531217785703672605851654) (lf 105564659515436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 9002812825677532119052) (lf 15906676933) (lf 15906676933)) (lf 3293453))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350181) (lf 9150539907251877609496) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092016033906830) (lf 8855392024062220468288) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307900154029) (lf 882806692772347960) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171471) (lf 1080947480969371672) (lf 1171471) (lf 1171471)) (node (lf 855785096216887446) (lf 1080973869248479260) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8120901717) (lf 1826976) (lf 8120901717) (lf 8120901717)) (node (lf 16846332147) (lf 1044926379995037734) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573028832560971784) (lf 15033720928) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325151) (lf 9371810767442782191646) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 6936804508817045258248) (lf 2089183) (lf 2089183)) (node (lf 17114816747) (lf 107764756545596) (lf 17114816747) (lf 17114816747))) (node (node (lf 95119098552453) (lf 918817891967795224) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135164195684672269221896) (lf 8265069181109560524844) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 127552744914956) (lf 15503777959) (lf 15503777959)) (lf 3408159))) (node (node (node (lf 22541666164743) (lf 3195245) (lf 22541666164743) (lf 22541666164743)) (node (lf 846771849111306380) (lf 918821190502694940) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 942163) (lf 8855365006862502707272) (lf 942163) (lf 942163)) (node (lf 9298240007367613317292) (lf 15839002732) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 87970460827784) (lf 123156241842204) (lf 87970460827784) (lf 87970460827784)) (node (lf 12416524441) (lf 1144027563506122780) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 1071979318270083114) (lf 14564270233) (lf 14564270233)) (node (lf 139104933028053) (lf 104465013653546) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2080595979) (lf 17047249022) (lf 2080595979) (lf 2080595979)) (node (lf 106115624304824) (lf 9371954882630858309662) (lf 106115624304824) (lf 106115624304824)) (node (lf 843811) (lf 765699906978791436) (lf 843811) (lf 843811)) (node (lf 1139548161054572732) (lf 130855037943876) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 22542605918217) (lf 8264852997332330070040) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 139650862661696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915977) (lf 846764700808478740) (lf 136904835915977) (lf 136904835915977)) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 112160387203096) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114947084) (lf 139651802185806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 103364025614356) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 7449600015) (lf 927836086473162780) (lf 7449600015) (lf 7449600015)) (node (lf 729171) (lf 9371954912317672259668) (lf 729171) (lf 729171)) (node (lf 1144046262788341966) (lf 90165322580004) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 117108257235077) (lf 11274616867) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004373065187498) (lf 8855193846986918133790) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1728715) (lf 8559919828922833928200) (lf 1728715) (lf 1728715)) (node (lf 2023667) (lf 12751192112) (lf 2023667) (lf 2023667))) (node (node (lf 8191075032088930599054) (lf 1008918479804039244) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111478853765) (lf 8265006128515753967656) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 8707628891700623392780) (lf 7047258149) (lf 7047258149)) (lf 3293443))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 1053936882281627786) (lf 8265042148516679974936) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465414) (lf 8855337980866691924032) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930637) (lf 828755800662409258) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42334217805837) (lf 107212584484888) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466515) (lf 900825483422728220) (lf 1466515) (lf 1466515)) (node (lf 1728711) (lf 1004392886252634124) (lf 1728711) (lf 1728711)) (node (lf 13577312604388730732592) (lf 11006509092) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671546515) (lf 1080971124496269356) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 131951999451166) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 747672308155727880) (lf 15101305045) (lf 15101305045)) (node (lf 9187586568371679461560) (lf 9002866893062316474424) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 352291) (lf 1135039060579942512) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 116559775957036) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 7231970430594467725324) (lf 15369543845) (lf 15369543845)) (lf 3227925))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 59927477755949) (lf 9150593950447406153752) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750412361) (lf 8855446067257749012544) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091597) (lf 882808891795603516) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5301854223) (lf 107212987154460) (lf 5301854223) (lf 5301854223)) (node (lf 1107989974287171734) (lf 927853678659469340) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510288921) (lf 1004403882979688484) (lf 6510288921) (lf 6510288921)) (node (lf 66528306159701) (lf 855777391849898026) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 119309428072601) (lf 16107044931) (lf 119309428072601) (lf 119309428072601)) (node (lf 35738356260913) (lf 9298059819944828796958) (lf 35738356260913) (lf 35738356260913)) (node (lf 12986944728738600517712) (lf 104462731952136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072701) (lf 9003056046445689634876) (lf 2072701) (lf 2072701))) (node (node (lf 8412490009117514285188) (lf 1080947480969052184) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147973) (lf 9371954890327439704108) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500738633) (lf 765699907113009166) (lf 66527500738633) (lf 66527500738633)) (lf 3522847))) (node (node (node (lf 9740205152083657170950) (lf 3342701) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1062952877763625100) (lf 1116979577059786780) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1990867) (lf 9372026963314640552008) (lf 1990867) (lf 1990867)) (node (lf 8523751535) (lf 747687701318516772) (lf 8523751535) (lf 8523751535))) (node (node (lf 10738565256) (lf 136352529055772) (lf 10738565256) (lf 10738565256)) (node (lf 136902151184553) (lf 1135023662652096540) (lf 136902151184553) (lf 136902151184553)) (node (lf 1007709) (lf 116011227922480) (lf 1007709) (lf 1007709)) (node (lf 1135043461982863588) (lf 134151828045866) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1269907) (lf 954870336271843392) (lf 1269907) (lf 1269907)) (node (lf 106115490054304) (lf 9372062969021915398174) (lf 106115490054304) (lf 106115490054304)) (node (lf 1925349) (lf 1062937482385784844) (lf 1925349) (lf 1925349)) (node (lf 2089087) (lf 15972810832) (lf 2089087) (lf 2089087))) (node (node (lf 57727649128487) (lf 9371657641756916432920) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772278987) (lf 131954818023496) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388489) (lf 10738630676) (lf 132506789388489) (lf 132506789388489)) (lf 3211577)))) (node (node (node (node (lf 1204363) (lf 3244363) (lf 1204363) (lf 1204363)) (node (lf 128105521160357) (lf 131951596797976) (lf 128105521160357) (lf 128105521160357)) (node (lf 121509793800333) (lf 138552693194836) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846266603) (lf 1044916484390387732) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033271307) (lf 3441021) (lf 5033271307) (lf 5033271307)) (node (lf 7583703085) (lf 1116987273641295900) (lf 7583703085) (lf 7583703085)) (node (lf 974931) (lf 9298276022413756923988) (lf 974931) (lf 974931)) (node (lf 62129856946257) (lf 8560118002699601379364) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 954846693886673028) (lf 864783498371137576) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004372394033306) (lf 94568603549726) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 9224371956932425629850) (lf 639585917098639368) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2039929) (lf 127550328799280) (lf 2039929) (lf 2039929))) (node (node (lf 106113677910169) (lf 1144026468625399884) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412670172896167502018) (lf 9298113868637915480104) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 846753699786522636) (lf 7852564549) (lf 7852564549)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 8855355973274968883224) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644899552838074382) (lf 8855355995265201438784) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824881924623630630956) (lf 1062942981286101034) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9887797121271134789642) (lf 13087473688) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12416606375) (lf 1008911876090232860) (lf 12416606375) (lf 12416606375)) (node (lf 1826967) (lf 1004407179904008204) (lf 1826967) (lf 1826967)) (node (lf 132507124990184) (lf 855775192826642470) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1237127) (lf 13423370312) (lf 1237127) (lf 1237127)) (node (lf 8523341855) (lf 7379562407478526738462) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 6936741458422261956616) (lf 16980353237) (lf 16980353237)) (node (lf 8523849851) (lf 107764488110136) (lf 8523849851) (lf 8523849851))) (node (node (lf 1400995) (lf 1144050657881211000) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 138550008840236) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 8707718963693170966540) (lf 7047274535) (lf 7047274535)) (lf 3522841))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 9298239960631389061144) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843418185) (lf 9298239982621621616704) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590573) (lf 1098982773421408318) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892706439) (lf 105564055535644) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023593) (lf 1117004865827602460) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272277) (lf 14966620196) (lf 15101272277) (lf 15101272277)) (node (lf 68727329300565) (lf 11408900138) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7969822186296669536392) (lf 16643981379) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11806208975238779568176) (lf 9371864810638310735902) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709890961569) (lf 9127460872) (lf 123709890961569) (lf 123709890961569)) (node (lf 14020088513050675347516) (lf 134153036005436) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10847144904496058220550) (lf 6198817661073102192664) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1044953874296258756) (lf 109964048269376) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 66527500509225) (lf 8781397854696597929998) (lf 66527500509225) (lf 66527500509225)) (lf 3309861))) (node (node (node (lf 13490004103) (lf 3482023) (lf 13490004103) (lf 13490004103)) (node (lf 7449485355) (lf 900812289282998300) (lf 7449485355) (lf 7449485355)) (node (lf 102762974726248130400632900) (lf 9298167931624653324364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523735119) (lf 8560036937906308562980) (lf 8523735119) (lf 8523735119))) (node (node (lf 10134659219) (lf 10940039198) (lf 10134659219) (lf 10134659219)) (node (lf 12819341491) (lf 1135030259721961500) (lf 12819341491) (lf 12819341491)) (node (lf 1007691) (lf 1826864) (lf 1007691) (lf 1007691)) (node (lf 1135043461982748884) (lf 1098979471933243440) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 33537050976269) (lf 1135014321366990912) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 109962437656616) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 6936714439023520940044) (lf 1925351) (lf 1925351)) (node (lf 14093884494345342271550) (lf 134155988795496) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 26940786647049) (lf 8855193843688383250456) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 113263388508236) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 8707601874500905631764) (lf 136905372803273) (lf 136905372803273)) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 31339370061833) (lf 7379472332187444281368) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551710733) (lf 138552156323916) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052579048063144) (lf 828743699055116308) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13490004101) (lf 3375481) (lf 13490004101) (lf 13490004101)) (node (lf 7449600049) (lf 1080956277062172700) (lf 7449600049) (lf 7449600049)) (node (lf 134705007206597) (lf 9371900865823608832078) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203907735759) (lf 7010528450110397169700) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46730922074131) (lf 918841536971112478) (lf 46730922074131) (lf 46730922074131)) (node (lf 16845873331) (lf 1135043453861691420) (lf 16845873331) (lf 16845873331)) (node (lf 1810643) (lf 14966816828) (lf 1810643) (lf 1810643)) (node (lf 8523800691) (lf 1044938474622779440) (lf 8523800691) (lf 8523800691))) (node (node (lf 10478164998020038557708) (lf 1008916280780783688) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 97926681079912863791333380) (lf 131952670539816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 90169349013516) (lf 1925283) (lf 1925283)) (lf 1148555359906676926))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279962468488) (lf 7527136356769936703512) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1062962225558880396) (lf 139653010145376) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943787) (lf 90170691289124) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403045515) (lf 3383707) (lf 10403045515) (lf 10403045515)) (node (lf 62125695672361) (lf 13825064988) (lf 62125695672361) (lf 62125695672361)) (node (lf 974871) (lf 9372081019704308629600) (lf 974871) (lf 974871)) (node (lf 62129722695729) (lf 846766895268331556) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1677910023) (lf 1144021519011135528) (lf 1677910023) (lf 1677910023)) (node (lf 68723570745373) (lf 9371720695450234617886) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510321693) (lf 10738532360) (lf 6510321693) (lf 6510321693)) (node (lf 13872496543863466033208) (lf 15570108464) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12953329817) (lf 1135023667417153620) (lf 12953329817) (lf 12953329817)) (node (lf 1630279) (lf 9298239969427482083368) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1062926485121531916) (lf 15638241477) (lf 15638241477)) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898317) (lf 9371873814539030609944) (lf 33538124898317) (lf 33538124898317)) (node (lf 999912930287337614) (lf 9298086860234290741312) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 132507057873069) (lf 10738073648) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13758472325) (lf 1008895936929988632) (lf 13758472325) (lf 13758472325)) (node (lf 16577405095) (lf 927851479636181020) (lf 16577405095) (lf 16577405095)) (node (lf 1777753) (lf 14966587440) (lf 1777753) (lf 1777753)) (node (lf 7852679219) (lf 103365233573926) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573011789929414664) (lf 14227767363) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114341567) (lf 8855301933377975222302) (lf 17114341567) (lf 17114341567)) (node (lf 778271) (lf 1044909887320358920) (lf 778271) (lf 778271)) (node (lf 16980599019) (lf 104466221613116) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274378863047984037892) (lf 10200776728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259970569) (lf 8265042159511796252716) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 107761535320076) (lf 16040911047) (lf 16040911047)) (lf 3490077))) (node (node (node (lf 13356032135) (lf 3342697) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125901) (lf 10603446300) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396716473473078771784) (lf 8265060189303468556360) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8855504637150434525356) (lf 1310800) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10805698697) (lf 112163272884252) (lf 10805698697) (lf 10805698697)) (node (lf 12953526441) (lf 1080977167783411740) (lf 12953526441) (lf 12953526441)) (node (lf 16711950553) (lf 14966636582) (lf 16711950553) (lf 16711950553)) (node (lf 136905641320661) (lf 8707709972986590625834) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1946378259) (lf 17046683683) (lf 1946378259) (lf 1946378259)) (node (lf 106115691389089) (lf 9371900839435329765406) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709958062240) (lf 7010429357724455305228) (lf 123709958062240) (lf 123709958062240)) (node (lf 139104664527037) (lf 129755123646526) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1384489) (lf 7526983234382605828120) (lf 1384489) (lf 1384489)) (node (lf 1044953874296242312) (lf 131954281152576) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136905372803303) (lf 765699907515662356) (lf 136905372803303) (lf 136905372803303)) (lf 3359023)))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1138821) (lf 1138821)) (node (lf 101716168335525) (lf 9371720692151699734552) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162573) (lf 131955220676686) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052578913616040) (lf 1071938082557001748) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13490266249) (lf 3473785) (lf 13490266249) (lf 13490266249)) (node (lf 7449436175) (lf 11543085084) (lf 7449436175) (lf 7449436175)) (node (lf 9003002018649834406036) (lf 9372081009808703979598) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788374758) (lf 828752495148138532) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10182981044251920580612) (lf 1134996726899245086) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819194011) (lf 7379454321087469649950) (lf 12819194011) (lf 12819194011)) (node (lf 1827019) (lf 15839518828) (lf 1827019) (lf 1827019)) (node (lf 16712130791) (lf 12616958000) (lf 16712130791) (lf 16712130791))) (node (node (lf 10551960982613777399822) (lf 1144024269602144328) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 7379562412976084877352) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 6789167508031340363788) (lf 7315726437) (lf 7315726437)) (lf 3195139))) (node (node (node (lf 4630585349) (lf 3211601) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 9150449835259330035736) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 138555109113976) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 11141382182) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 168228701880338) (lf 16643981340) (lf 168228701880338) (lf 168228701880338)) (node (lf 1777863) (lf 1004403881100640264) (lf 1777863) (lf 1777863)) (node (lf 13577312605488510992432) (lf 104464611000356) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10671562903) (lf 13087637548) (lf 10671562903) (lf 10671562903)) (node (lf 16980091053) (lf 113260301500446) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 6936714436824497684488) (lf 8389369933) (lf 8389369933)) (node (lf 1121531563521933528) (lf 103366038880306) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1008911880453079192) (lf 1135030264486920288) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893181639) (lf 109962706092076) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 7231952416195958210572) (lf 15906676901) (lf 15906676901)) (lf 3326221))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 9298113859841822457880) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523156041) (lf 9150539929242110165056) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091621) (lf 101165807829048) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080497675) (lf 1080971123154092056) (lf 2080497675) (lf 2080497675)) (node (lf 1107989974287270054) (lf 1117002666804314140) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 5973385241) (lf 1004393987374891044) (lf 5973385241) (lf 5973385241)) (node (lf 16443662515) (lf 11140726822) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715631349911) (lf 15033172035) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114325151) (lf 8265042151815214858270) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 101164197019656) (lf 1826975) (lf 1826975)) (node (lf 2089211) (lf 1044938474622943292) (lf 2089211) (lf 2089211))) (node (node (lf 125905692598437) (lf 927825091356753944) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527523827993837576) (lf 8265096202707324796972) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1908841) (lf 129751768203276) (lf 1908841) (lf 1908841)) (lf 3440927))) (node (node (node (lf 40134926082057) (lf 3244397) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877763674276) (lf 954849988058529820) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 679955) (lf 8265096218100487585864) (lf 679955) (lf 679955)) (node (lf 1957999) (lf 15973220462) (lf 1957999) (lf 1957999))) (node (node (lf 9530605704) (lf 123158389325852) (lf 9530605704) (lf 9530605704)) (node (lf 16711622825) (lf 1008922871206674460) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 14966669354) (lf 16711884953) (lf 16711884953)) (node (lf 136905641205973) (lf 11409162282) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671579283) (lf 900827140743299136) (lf 10671579283) (lf 10671579283)) (node (lf 869299194305118368) (lf 9150666011339979096094) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942187) (lf 87970325856268) (lf 942187) (lf 942187)) (node (lf 1139548160517701820) (lf 134153572876356) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 57727112241189) (lf 8855148807692109463576) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 113263120072776) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915945) (lf 882793497827508244) (lf 136904835915945) (lf 136904835915945)) (lf 3162419)))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 1138823) (lf 1138823)) (node (lf 128105521160359) (lf 113259898847256) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871749) (lf 123159530176596) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960523) (lf 855765298430066708) (lf 7449960523) (lf 7449960523))) (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567661961254) (lf 954857684640038940) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 729159) (lf 9150666041026793046100) (lf 729159) (lf 729159)) (node (lf 1144045712696983758) (lf 1044925280483147812) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83572884127876) (lf 11275624488) (lf 83572884127876) (lf 83572884127876)) (node (lf 1126004373065187482) (lf 9150341752166807830558) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2056395) (lf 8707493781512778776584) (lf 2056395) (lf 2056395)) (node (lf 17114783975) (lf 107757508788272) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140627843104918) (lf 1080976073842098252) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 8855301938875533361192) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 9002776796880513089548) (lf 7852630117) (lf 7852630117)) (lf 3326211))) (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 8855337958876459368472) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 9298059838636526469184) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930605) (lf 846770199171924010) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652997285959254020) (lf 10200834072) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1990835) (lf 918839882200645660) (lf 1990835) (lf 1990835)) (node (lf 2023635) (lf 122604942131212) (lf 2023635) (lf 2023635)) (node (lf 132507192107241) (lf 129753378816036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237139) (lf 1116987276527599660) (lf 1237139) (lf 1237139)) (node (lf 4362592287) (lf 136350046027806) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 8560036922513145774088) (lf 15101305037) (lf 15101305037)) (node (lf 1121531562716496056) (lf 104465953177656) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 417827) (lf 1144046259834699888) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 123156845821996) (lf 13893165191) (lf 13893165191)) (node (lf 9003074085041038983332) (lf 8560136003903971360780) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375385))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 9298167903037351002136) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843434569) (lf 9298167925027583557696) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091565) (lf 1062952876890751036) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671480971) (lf 107213926793244) (lf 10671480971) (lf 10671480971)) (node (lf 1107989973884518550) (lf 954875276826345500) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8120901705) (lf 1004406082002976804) (lf 8120901705) (lf 8120901705)) (node (lf 68727329415253) (lf 93463857463338) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 6789122479188201341064) (lf 16107724912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356228145) (lf 9371846796239801221150) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348696) (lf 882780299124572168) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 68727732084797) (lf 127555966140476) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1026913085091496068) (lf 1116976278524887064) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 110514274869385) (lf 9150666019036560490540) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 1071944681774759950) (lf 66528037642313) (lf 66528037642313)) (lf 3178789))) (node (node (node (lf 9740205152083657170948) (lf 3285391) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3288686631) (lf 1134993975837704220) (lf 3288686631) (lf 3288686631)) (node (lf 1728659) (lf 8265069198701746569292) (lf 1728659) (lf 1728659)) (node (lf 7584211023) (lf 6789149506826970382372) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 138551552344092) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184537) (lf 1144030862041055260) (lf 136902151184537) (lf 136902151184537)) (node (lf 761883) (lf 127558314950704) (lf 761883) (lf 761883)) (node (lf 1135043461982863572) (lf 846777889042399280) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1269899) (lf 1008913531800387648) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 9372080983420424912926) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 10738565132) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902529118) (lf 16375513168) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57728185999399) (lf 92369177608216) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893197963) (lf 136352864600136) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388457) (lf 6272631656766815633428) (lf 132506789388457) (lf 132506789388457)) (lf 3244349)))) (node (node (node (node (lf 1335435) (lf 3342667) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 136349643374616) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886822541) (lf 139652204838996) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 9932767252) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 4362477609) (lf 1144008871808172060) (lf 4362477609) (lf 4362477609)) (node (lf 679959) (lf 9372062998708729348180) (lf 679959) (lf 679959)) (node (lf 62129856946225) (lf 8707691955289546227748) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 116558232961156) (lf 878307491728326696) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548349) (lf 7822194193255813709854) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 7010402333927667777544) (lf 1810525) (lf 1810525)) (node (lf 66528440393785) (lf 129749620490288) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 123705863954585) (lf 1008922877850550356) (lf 123705863954585) (lf 123705863954585)) (node (lf 7822338331541218279556) (lf 9371900844932887904296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 855760899175481356) (lf 7852564517) (lf 7852564517)) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 9150503878454858579992) (lf 59926672416811) (lf 59926672416811)) (node (lf 113813078204559) (lf 7822347334334842257472) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016382146554406048989228) (lf 1098971778305130538) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9887797121271134789636) (lf 878307490654584856) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12416606359) (lf 1116998268757737500) (lf 12416606359) (lf 12416606359)) (node (lf 2023623) (lf 14966423564) (lf 2023623) (lf 2023623)) (node (lf 16175186156) (lf 91264834207782) (lf 16175186156) (lf 16175186156))) (node (node (lf 1253401) (lf 13691805772) (lf 1253401) (lf 1253401)) (node (lf 1581247) (lf 7527136360068471586846) (lf 1581247) (lf 1581247)) (node (lf 16980353229) (lf 7010528434717234380808) (lf 16980353229) (lf 16980353229)) (node (lf 8523833459) (lf 12348686392) (lf 8523833459) (lf 8523833459))) (node (node (lf 1466531) (lf 1144052856904466556) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 139649520484396) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 9002866868873060663308) (lf 16040927463) (lf 16040927463)) (lf 3375389))) (node (node (node (lf 13355786375) (lf 3211625) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723149) (lf 9372026936926361485336) (lf 59927477723149) (lf 59927477723149)) (node (lf 62128917192781) (lf 9298276011418640646208) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307497500845) (lf 12751994942) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13892837519) (lf 107215269134364) (lf 13892837519) (lf 13892837519)) (node (lf 66524816023577) (lf 1135019264605519900) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368585) (lf 1004396186532397094) (lf 14564368585) (lf 14564368585)) (node (lf 13724936103172250681444) (lf 8707691958588081111082) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7969822190145161576584) (lf 16644595832) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1441187619047702584) (lf 8265096195010743402526) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709958095064) (lf 9002650696090946486284) (lf 123709958095064) (lf 123709958095064)) (node (lf 14020088513050675216444) (lf 107764890763326) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11342766215) (lf 6346391613663047041048) (lf 11342766215) (lf 11342766215)) (node (lf 972888033719779464) (lf 112163071557696) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 108807751488355205487820840) (lf 103363622961166) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326245))) (node (node (node (lf 92919001325703) (lf 3391859) (lf 92919001325703) (lf 92919001325703)) (node (lf 4228259879) (lf 918826688060915740) (lf 4228259879) (lf 4228259879)) (node (lf 102762089264516544363790356) (lf 9371954907919625748556) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735787) (lf 91270471270436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403094675) (lf 10603749406) (lf 10403094675) (lf 10403094675)) (node (lf 12819341483) (lf 1144037459110920220) (lf 12819341483) (lf 12819341483)) (node (lf 614427) (lf 1044957721445335096) (lf 614427) (lf 614427)) (node (lf 2023543) (lf 12348489776) (lf 2023543) (lf 2023543))) (node (node (lf 10478020865789331144716) (lf 1144021520621748288) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630403) (lf 112161460944936) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 7010501415318493364236) (lf 1990887) (lf 1990887)) (node (lf 115457101795695841518534718) (lf 134156257230956) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727649128485) (lf 9150341748868272947224) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162635) (lf 116561923440716) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803241) (lf 90169885884436) (lf 136905372803241) (lf 136905372803241)) (lf 3440961))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 57728186064937) (lf 8264916047727113371672) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928820162629) (lf 139651667968076) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855486620552901755048) (lf 855765297221992468) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110512261111941) (lf 3408249) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449485327) (lf 1116985074618007580) (lf 7449485327) (lf 7449485327)) (node (lf 134704470204565) (lf 8855446074954330406990) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773485263) (lf 765702101975515172) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46731190509587) (lf 954870333990141982) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684976283) (lf 1144050653250650140) (lf 12684976283) (lf 12684976283)) (node (lf 1810635) (lf 1062972120357503038) (lf 1810635) (lf 1810635)) (node (lf 8523800679) (lf 1062952873400696880) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302559) (lf 1080973874818842696) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 136350717116456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 747674507178983436) (lf 1990851) (lf 1990851)) (lf 1148553160883421374))) (node (node (node (lf 872488965) (lf 3408207) (lf 872488965) (lf 872488965)) (node (lf 1044936279962452104) (lf 7600923333064909127704) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1062970472097464460) (lf 136355548954736) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16846250155) (lf 1098968479770247204) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446957) (lf 14227767324) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038938879508502) (lf 9372081032898448162936) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129722499121) (lf 8707709969688055742500) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2080563219) (lf 11543085091) (lf 2080563219) (lf 2080563219)) (node (lf 1423205656265465900) (lf 105563719991326) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 6241820749) (lf 6125057697579801018376) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543862660726840) (lf 15838576688) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15100813465) (lf 1144030866671910996) (lf 15100813465) (lf 15100813465)) (node (lf 5302198343) (lf 9298275998224501112872) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 1098955282677366796) (lf 15638241445) (lf 15638241445)) (lf 3195149))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723179) (lf 8265096191712208519192) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071978770998050958) (lf 9371873836529263165504) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104127639757) (lf 129753110380592) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13758734477) (lf 1008913529116033048) (lf 13758734477) (lf 13758734477)) (node (lf 12819259559) (lf 954873077803057180) (lf 12819259559) (lf 12819259559)) (node (lf 6510288981) (lf 1310803) (lf 6510288981) (lf 6510288981)) (node (lf 111830139851395719213236274) (lf 104464745218086) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10330573028832560988180) (lf 14228676692) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564831) (lf 9150449838557864919070) (lf 1564831) (lf 1564831)) (node (lf 1843423) (lf 1062924286098276360) (lf 1843423) (lf 1843423)) (node (lf 2072827) (lf 882808886426894396) (lf 2072827) (lf 2072827))) (node (node (lf 10773348921001831055364) (lf 864774695634042904) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729796874249) (lf 7600977387255553949740) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 9395896332) (lf 16040911015) (lf 16040911015)) (lf 3522845))) (node (node (node (lf 7305658333200028598407) (lf 3359083) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915460010125) (lf 864777994168942620) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716473473078755400) (lf 8855355999663247949896) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298240007368015970476) (lf 1099005863165591656) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10805682313) (lf 116559171977244) (lf 10805682313) (lf 10805682313)) (node (lf 12953526425) (lf 1117005965339246620) (lf 12953526425) (lf 12953526425)) (node (lf 15101272217) (lf 122606955397162) (lf 15101272217) (lf 15101272217)) (node (lf 139104664576213) (lf 103365502009386) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946378251) (lf 17046986878) (lf 1946378251) (lf 1946378251)) (node (lf 106115557171361) (lf 8855446048566051340318) (lf 106115557171361) (lf 106115557171361)) (node (lf 843877) (lf 81373255860236) (lf 843877) (lf 843877)) (node (lf 1139548161054703836) (lf 13153992772) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 26940786663461) (lf 7600770210677578252312) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 136352327729216) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 87970862727188) (lf 132506789404873) (lf 132506789404873)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 105563317338136) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 136353267253326) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 9932505108) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261243017) (lf 3506553) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228177935) (lf 900814488306286620) (lf 4228177935) (lf 4228177935)) (node (lf 9002984002601856041108) (lf 9150593983432754987092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1080995317913796814) (lf 846766893926055972) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10182981046450943836164) (lf 1135014319085289502) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16845889707) (lf 7822176178857304195102) (lf 16845889707) (lf 16845889707)) (node (lf 2056415) (lf 6124949611188743929864) (lf 2056415) (lf 2056415)) (node (lf 2040055) (lf 1062953972912341040) (lf 2040055) (lf 2040055))) (node (node (lf 10551960982613777367054) (lf 927853686511222860) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 112713432342661) (lf 7527136365566029725736) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 6936741460621285212172) (lf 7852597349) (lf 7852597349)) (lf 3227907))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 9298023787849274884120) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806795) (lf 139654620758136) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727060930667) (lf 93469226172458) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 168232929878050) (lf 16912449564) (lf 168232929878050) (lf 168232929878050)) (node (lf 2023641) (lf 1044957718224109576) (lf 2023641) (lf 2023641)) (node (lf 13577312605488510795824) (lf 107763145932836) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268893319) (lf 918841537910636588) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472877) (lf 116558836432926) (lf 139101174472877) (lf 139101174472877)) (node (lf 6241755165) (lf 8560027915313891016712) (lf 6241755165) (lf 6241755165)) (node (lf 1121531563521933496) (lf 8560136028093227171896) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 303139) (lf 1144037463741677664) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 112161729380396) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 8707691942095406694412) (lf 16443547845) (lf 16443547845)) (lf 3391763))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416805) (lf 9371900836136794882072) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412365) (lf 9298113881832055013440) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823949) (lf 1098979474886524984) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2080497671) (lf 1135014318682636312) (lf 2080497671) (lf 2080497671)) (node (lf 1107989974287270038) (lf 1135017065582231580) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510288969) (lf 1004396186398179364) (lf 6510288969) (lf 6510288969)) (node (lf 9224480056519836713138) (lf 828755793683021866) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715631349909) (lf 15033983072) (lf 101715631349909) (lf 101715631349909)) (node (lf 1581121) (lf 8855337962174994251806) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 8560136001704948105224) (lf 1843297) (lf 1843297)) (node (lf 2056435) (lf 1071960072789819452) (lf 2056435) (lf 2056435))) (node (node (lf 774711505958748292) (lf 954846689523630104) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99135754527527676485877768) (lf 8855392013067104190508) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642343) (lf 130851279847436) (lf 66528037642343) (lf 66528037642343)) (lf 3473695))) (node (node (node (lf 9740061028098481635332) (lf 3260781) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062952877763674252) (lf 1008893184392282140) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1745107) (lf 9298113886230101524552) (lf 1745107) (lf 1745107)) (node (lf 69826572574827) (lf 16375873652) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10738581644) (lf 131954482479132) (lf 10738581644) (lf 10738581644)) (node (lf 16711622809) (lf 1080980466318344220) (lf 16711622809) (lf 16711622809)) (node (lf 9150593986187708924056) (lf 122607894986800) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 139104664461525) (lf 8707908131370195288106) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671579275) (lf 918841539252813888) (lf 10671579275) (lf 10671579275)) (node (lf 106115624304800) (lf 9298239963929923944478) (lf 106115624304800) (lf 106115624304800)) (node (lf 106994141370981130044981282) (lf 846764700271607820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 15570108496) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31339370061863) (lf 9150296712871999160344) (lf 31339370061863) (lf 31339370061863)) (node (lf 15772262603) (lf 116561655005256) (lf 15772262603) (lf 15772262603)) (node (lf 128108608430249) (lf 1044923084413141012) (lf 128108608430249) (lf 128108608430249)) (lf 3227955)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 116558433779736) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871693) (lf 131955623329876) (lf 130305886871693) (lf 130305886871693)) (node (lf 109412288176133265261412394) (lf 8781505944386189901844) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1812045835) (lf 3391869) (lf 1812045835) (lf 1812045835)) (node (lf 3288703017) (lf 1008900880973791260) (lf 3288703017) (lf 3288703017)) (node (lf 974937) (lf 9298239993616737894484) (lf 974937) (lf 974937)) (node (lf 1974385) (lf 1062939679261065252) (lf 1974385) (lf 1974385))) (node (node (lf 954846693886673028) (lf 11274838056) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004373065121946) (lf 9297915704756752678942) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1663131) (lf 76974940848136) (lf 1663131) (lf 1663131)) (node (lf 2089207) (lf 1062957271447273520) (lf 2089207) (lf 2089207))) (node (node (lf 8191210140077751713934) (lf 1117004870861127756) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747289221) (lf 9298059825442386935848) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 93467883945996) (lf 7315693637) (lf 7315693637)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 9298059816646293913624) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465358) (lf 7600977398250670227520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722466349) (lf 882798996190953514) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9887797112474035109892) (lf 10939990040) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16308920467) (lf 927847081589604380) (lf 16308920467) (lf 16308920467)) (node (lf 1827015) (lf 1004406080392364044) (lf 1827015) (lf 1827015)) (node (lf 132507124990184) (lf 130852890460196) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10671546503) (lf 12886237248) (lf 10671546503) (lf 10671546503)) (node (lf 8523358271) (lf 138549069316126) (lf 8523358271) (lf 8523358271)) (node (lf 16980386013) (lf 91268592222216) (lf 16980386013) (lf 16980386013)) (node (lf 1121530463204868280) (lf 882806687403638840) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1351843) (lf 1135043458626453624) (lf 1351843) (lf 1351843)) (node (lf 8486430125394151096454) (lf 131952938975276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 8707709956493916209164) (lf 1892455) (lf 1892455)) (lf 3408153))) (node (node (node (lf 4764852231) (lf 3195235) (lf 4764852231) (lf 4764852231)) (node (lf 33538124849165) (lf 9371954879332323426328) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192783) (lf 9371954901322555981888) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057627309) (lf 1098981673909780540) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13892706443) (lf 1335324) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 1008918473160097820) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 1004407181514620964) (lf 5973286937) (lf 5973286937)) (node (lf 68727597867093) (lf 1044928579018031146) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7969714099905612644488) (lf 16643981347) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738222010417) (lf 9150503881753393463326) (lf 35738222010417) (lf 35738222010417)) (node (lf 1585320401457348688) (lf 8707745983091911983112) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 68727329366077) (lf 129754989428796) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1026915284114751620) (lf 1134990677302804504) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906181) (lf 9372026947921477763116) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 738668407435853838) (lf 66528037642281) (lf 66528037642281)) (lf 3195173))) (node (node (node (lf 10268778631) (lf 3375473) (lf 10268778631) (lf 10268778631)) (node (lf 4228259883) (lf 1144001175226662940) (lf 4228259883) (lf 4228259883)) (node (lf 1744981) (lf 8855365009061525962828) (lf 1744981) (lf 1744981)) (node (lf 8523735147) (lf 6936723459416915230756) (lf 8523735147) (lf 8523735147))) (node (node (lf 3422724115) (lf 139651063988252) (lf 3422724115) (lf 3422724115)) (node (lf 136901614182553) (lf 1080987063388209180) (lf 136901614182553) (lf 136901614182553)) (node (lf 1007699) (lf 130856849883184) (lf 1007699) (lf 1007699)) (node (lf 1117027414004498644) (lf 1044936275599491120) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 33537051025429) (lf 1080971125838446656) (lf 33537051025429) (lf 33537051025429)) (node (lf 581699) (lf 94569274638376) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 6272631652368769122316) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902398014) (lf 129757942218856) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727112241161) (lf 7600815246673852039192) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772246155) (lf 138551887888456) (lf 15772246155) (lf 15772246155)) (node (lf 136904835899561) (lf 738671705970737172) (lf 136904835899561) (lf 136904835899561)) (lf 3350935)))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 1597579) (lf 1597579)) (node (lf 128105521160329) (lf 138548666662936) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306960629901) (lf 131956428636256) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726059) (lf 127553281785876) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (node (lf 7583703081) (lf 12885426204) (lf 7583703081) (lf 7583703081)) (node (lf 778263) (lf 9372081013107238862932) (lf 778263) (lf 778263)) (node (lf 62129856913457) (lf 101166076067876) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 116558434312324) (lf 1134999473395925027) (lf 116558434312324) (lf 116558434312324)) (node (lf 35738221912093) (lf 8264916051025648255006) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321749) (lf 7010429355525432049672) (lf 6510321749) (lf 6510321749)) (node (lf 66528306077753) (lf 134148203872304) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12953329823) (lf 1080980466318344227) (lf 12953329823) (lf 12953329823)) (node (lf 8412634141899923931268) (lf 8855446054063609479208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 882782497342357516) (lf 6778560549) (lf 6778560549)) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898341) (lf 9371864807339775852568) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532717199) (lf 8265069192104676802624) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824868412175078228012) (lf 11409817642) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11610988683) (lf 900827138058944536) (lf 11610988683) (lf 11610988683)) (node (lf 16577405107) (lf 1135012667535654940) (lf 16577405107) (lf 16577405107)) (node (lf 1630359) (lf 1004396184921784334) (lf 1630359) (lf 1630359)) (node (lf 16175186152) (lf 1044926379994775590) (lf 16175186152) (lf 16175186152))) (node (node (lf 31337759301641) (lf 13826023502) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575583) (lf 7600923336363444011038) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 7231889363602151653384) (lf 794719) (lf 794719)) (node (lf 8523833451) (lf 127555697705016) (lf 8523833451) (lf 8523833451))) (node (node (lf 1351717) (lf 711652306021744664) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 7527172396562072010796) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 104463000387596) (lf 16577798375) (lf 16577798375)) (lf 3391773))) (node (node (node (lf 11208351879) (lf 3228009) (lf 11208351879) (lf 11208351879)) (node (lf 103915460059301) (lf 9372062965723380514840) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192777) (lf 9372062987713613070400) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127393965) (lf 1062957274937262148) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 927828394254614662) (lf 109955994902556) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524279021593) (lf 1144026463994478620) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885013) (lf 122606686961702) (lf 16711885013) (lf 16711885013)) (node (lf 13724918087124272316500) (lf 101166478721066) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7969822190145161560200) (lf 16912449571) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1441187619047702576) (lf 8855392005370522796062) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1013431976714764448) (lf 6051198665889813790732) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14020088513050138345532) (lf 1071961172301447230) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15503532199) (lf 86871619387416) (lf 15503532199) (lf 15503532199)) (node (lf 1044945627757707400) (lf 113262583201856) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807456308923179341512744) (lf 104463134605326) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162407))) (node (node (node (lf 110511187370119) (lf 3178869) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288653839) (lf 927833887449874460) (lf 3288653839) (lf 3288653839)) (node (lf 102762974726248130400632852) (lf 9372026965513663807564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192090831) (lf 765702099828031524) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 13087522846) (lf 12013707411) (lf 12013707411)) (node (lf 12819341467) (lf 1117024657037197340) (lf 12819341467) (lf 12819341467)) (node (lf 1007643) (lf 12617146428) (lf 1007643) (lf 1007643)) (node (lf 8121147507) (lf 855787287454646320) (lf 8121147507) (lf 8121147507))) (node (node (lf 10478164980977407000588) (lf 918844288233209928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663171) (lf 113260972589096) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 738667310071709708) (lf 1892547) (lf 1892547)) (node (lf 140204310388927) (lf 134156391448686) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 31338833158153) (lf 9297915701458217795608) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388921869) (lf 123158993305676) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789159081) (lf 765693303735009300) (lf 132506789159081) (lf 132506789159081)) (lf 3506497))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 8855211858086892765208) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 116562057658446) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 81369229557780) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11342651529) (lf 3424633) (lf 11342651529) (lf 11342651529)) (node (lf 7449436199) (lf 1134999473395925020) (lf 7449436199) (lf 7449436199)) (node (lf 9003002018649834406084) (lf 9371954909019137376334) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773452495) (lf 8707628904894762926116) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190542357) (lf 1008913529518686238) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845873323) (lf 1144052852273938460) (lf 16845873323) (lf 16845873323)) (node (lf 2056413) (lf 1826896) (lf 2056413) (lf 2056413)) (node (lf 16712130803) (lf 1071960072789655600) (lf 16712130803) (lf 16712130803))) (node (node (lf 10551960965571011592206) (lf 1117002671837872200) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115943859833552900) (lf 138549740404776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 8560036924712169029644) (lf 1990819) (lf 1990819)) (lf 9408965512754617893054))) (node (node (node (lf 1409359877) (lf 3457359) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 7822284261949826400280) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 138554572243056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772246187) (lf 11007164452) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446953) (lf 15033171996) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777875) (lf 1004392885984198664) (lf 1777875) (lf 1777875)) (node (lf 62129454063665) (lf 103365099356196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2080563207) (lf 11544059948) (lf 2080563207) (lf 2080563207)) (node (lf 12953559213) (lf 109961766567966) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 6272631650169745866760) (lf 8389369941) (lf 8389369941)) (node (lf 13872496542763149099064) (lf 15972810800) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 123708011454617) (lf 1080987068958376032) (lf 123708011454617) (lf 123708011454617)) (node (lf 6912811079) (lf 9372080988917983051816) (lf 6912811079) (lf 6912811079)) (node (lf 16443613413) (lf 9395634188) (lf 16443613413) (lf 16443613413)) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 8855392002071987912728) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998018190) (lf 8265096213702441074752) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104127639725) (lf 1310768) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828891447050372) (lf 1080947480969109528) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819161239) (lf 1008916274136809500) (lf 12819161239) (lf 12819161239)) (node (lf 5973385289) (lf 1728672) (lf 5973385289) (lf 5973385289)) (node (lf 16577896691) (lf 107763280150566) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028832560988168) (lf 15033172003) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2089151) (lf 9298023791147809767454) (lf 2089151) (lf 2089151)) (node (lf 1827023) (lf 9127198728) (lf 1827023) (lf 1827023)) (node (lf 17114816755) (lf 8707746011679214305340) (lf 17114816755) (lf 17114816755))) (node (node (lf 10773348923200854310916) (lf 900803493189877784) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99135754527527676485877828) (lf 8265060173910305767468) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 8707908114877520871436) (lf 16577781927) (lf 16577781927)) (lf 3359007))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 900806791724777500) (lf 130303739076749) (lf 130303739076749)) (node (lf 696403) (lf 8265069196502723313736) (lf 696403) (lf 696403)) (node (lf 9298226494919463764140) (lf 15570567272) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87970460827784) (lf 116561319460892) (lf 87970460827784) (lf 87970460827784)) (node (lf 16711688377) (lf 1135020364117164060) (lf 16711688377) (lf 16711688377)) (node (lf 16711885001) (lf 1004406082405629994) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028069) (lf 8707718980185845383210) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2080595987) (lf 17046683715) (lf 2080595987) (lf 2080595987)) (node (lf 869299194305118368) (lf 9298167906335885885470) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 876647) (lf 738678309214519308) (lf 876647) (lf 876647)) (node (lf 1139548161054703804) (lf 129755526299716) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 31338833174565) (lf 7822131139562495524888) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302231115) (lf 138551351017536) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 828750302298963988) (lf 132506789404841) (lf 132506789404841)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 109961363914776) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947140) (lf 138552290541646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742795) (lf 846758099175309332) (lf 7315742795) (lf 7315742795))) (node (node (lf 7379454317793297612932) (lf 3187075) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449403407) (lf 918828887084204060) (lf 7449403407) (lf 7449403407)) (node (lf 9003002017000365523092) (lf 9298167936022699835476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144046262788374734) (lf 855774093315014692) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 117108257235091) (lf 1144021518340046878) (lf 117108257235091) (lf 117108257235091)) (node (lf 855787295240175770) (lf 8264898036627138740254) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1826971) (lf 630578717843881992) (lf 1826971) (lf 1826971)) (node (lf 17114783987) (lf 1071961172301299760) (lf 17114783987) (lf 17114783987))) (node (node (lf 105014166282383) (lf 954875284275494988) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377215173) (lf 7600923341861002149928) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 7010528436916257636364) (lf 7047258181) (lf 7047258181)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 15771984011) (lf 9371810764144247308312) (lf 15771984011) (lf 15771984011)) (node (lf 61028331806735) (lf 139654889193596) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930661) (lf 801734202898137130) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 24740957888523) (lf 89620398440472) (lf 24740957888523) (lf 24740957888523)) (node (lf 1378164161560985618) (lf 17046683676) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1777815) (lf 14966390792) (lf 1777815) (lf 1777815)) (node (lf 13577312605488242360368) (lf 1044925280483409956) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1253527) (lf 1008913530458210348) (lf 1253527) (lf 1253527)) (node (lf 138551351550124) (lf 123155906297886) (lf 138551351550124) (lf 138551351550124)) (node (lf 8389369885) (lf 90169080578056) (lf 8389369885) (lf 8389369885)) (node (lf 1121531563521802424) (lf 103366441533496) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 319523) (lf 1117024662070427760) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 113261241024556) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 101164465455116) (lf 16443547813) (lf 16443547813)) (lf 3178773))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 33538393350157) (lf 8855446045267516456984) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843434573) (lf 9371900858127027437632) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823917) (lf 12349341752) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 43432789794823) (lf 1144021517937393688) (lf 43432789794823) (lf 43432789794823)) (node (lf 1107986675349635222) (lf 1144024264971190300) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8120967257) (lf 122606552743972) (lf 8120967257) (lf 8120967257)) (node (lf 2007157) (lf 846770192460939306) (lf 2007157) (lf 2007157))) (node (node (lf 101715094446217) (lf 16107044899) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356260921) (lf 9150485867354883948574) (lf 35738356260921) (lf 35738356260921)) (node (lf 12986944728738600517712) (lf 103363220307976) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056427) (lf 12617121852) (lf 2056427) (lf 2056427))) (node (node (lf 1026915284316102818) (lf 1008889885857382424) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99135754527527676485861384) (lf 9371900847131911159852) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500755017) (lf 666610813397794830) (lf 66527500755017) (lf 66527500755017)) (lf 3490079))) (node (node (node (lf 9740205152082650513412) (lf 3309933) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707709974640019669132) (lf 1080950779503951900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 8855446071655795523656) (lf 1728707) (lf 1728707)) (node (lf 69826572574799) (lf 6272640672762163413028) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10738581640) (lf 136350381572124) (lf 10738581640) (lf 10738581640)) (node (lf 106115288604825) (lf 1117009263874179100) (lf 106115288604825) (lf 106115288604825)) (node (lf 761931) (lf 122608163455024) (lf 761931) (lf 761931)) (node (lf 9298276040563618513108) (lf 129753781469226) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1302683) (lf 927847087293972544) (lf 1302683) (lf 1302683)) (node (lf 106115624272032) (lf 9372026940224896368670) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892581) (lf 882793497290637324) (lf 1892581) (lf 1892581)) (node (lf 1139544861982818492) (lf 15838576720) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 26940786663433) (lf 9297870665461944008728) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980235) (lf 123158724870216) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803301) (lf 1098966279941685268) (lf 136905372803301) (lf 136905372803301)) (lf 3178809)))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 123155503644696) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306960629957) (lf 136353669906516) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 104463537258516) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 4362477613) (lf 1080958476085461020) (lf 4362477613) (lf 4362477613)) (node (lf 729111) (lf 9372026969911710318676) (lf 729111) (lf 729111)) (node (lf 62129856946281) (lf 11006246948) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 116558434312338) (lf 13087604776) (lf 116558434312338) (lf 116558434312338)) (node (lf 1126003272882405530) (lf 9371702681051725103134) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2056347) (lf 6272532570977943535624) (lf 2056347) (lf 2056347)) (node (lf 2023655) (lf 13153894448) (lf 2023655) (lf 2023655))) (node (node (lf 10805829785) (lf 1135019269370642508) (lf 10805829785) (lf 10805829785)) (node (lf 125908377182341) (lf 9371873823335123632168) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693605) (lf 828739301008605196) (lf 7315693605) (lf 7315693605)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350187) (lf 9371846792941266337816) (lf 33538393350187) (lf 33538393350187)) (node (lf 100949364644900102929432590) (lf 8265060184905422045248) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 1044928582776586282) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9887797121270128132100) (lf 10201096216) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819308723) (lf 954868679756480540) (lf 12819308723) (lf 12819308723)) (node (lf 2023647) (lf 950363984375562252) (lf 2023647) (lf 2023647)) (node (lf 132507124990184) (lf 828753594659766310) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1302679) (lf 13087801408) (lf 1302679) (lf 1302679)) (node (lf 69823350956063) (lf 139648580960286) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832804045) (lf 765686706665242632) (lf 14832804045) (lf 14832804045)) (node (lf 2056315) (lf 8707746009480191049784) (lf 2056315) (lf 2056315))) (node (node (lf 1368227) (lf 1144050655733727352) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 136350985551916) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 103363488743436) (lf 7449944167) (lf 7449944167)) (lf 3424537))) (node (node (node (lf 9597689991) (lf 3228003) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723173) (lf 9150666008041444212760) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750395977) (lf 9150666030031676768320) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590605) (lf 12617777212) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671480967) (lf 1597468) (lf 10671480967) (lf 10671480967)) (node (lf 35737953443865) (lf 1080976068271767580) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901657) (lf 1044957720103157796) (lf 8120901657) (lf 8120901657)) (node (lf 66528306045013) (lf 1062942977795948586) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 7969822190145161576596) (lf 16644333688) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11806208975238779568176) (lf 9298077834343338311710) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457315920) (lf 1044909887320621064) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088513050675347548) (lf 130854501072956) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368103) (lf 1143997876691763224) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 9372062976718496792620) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 90169483231246) (lf 62129453998121) (lf 62129453998121)) (lf 3227941))) (node (node (node (lf 11342520455) (lf 3457393) (lf 11342520455) (lf 11342520455)) (node (lf 3288686607) (lf 11274616860) (lf 3288686607) (lf 3288686607)) (node (lf 64327135043605) (lf 8855446073854818779212) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523735143) (lf 747687703466000420) (lf 8523735143) (lf 8523735143))) (node (node (lf 82814444134824463330082835) (lf 10603487262) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1116998273120665752) (lf 1117015860944044060) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 679963) (lf 1728560) (lf 679963) (lf 679963)) (node (lf 1135041812513980628) (lf 1062950674377408560) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 33537051025421) (lf 1116999922857476160) (lf 33537051025421) (lf 33537051025421)) (node (lf 614467) (lf 105564391079976) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 738667307924226060) (lf 1876131) (lf 1876131)) (node (lf 14093884496544365527102) (lf 130857453863016) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31339370061861) (lf 8264898033328603856920) (lf 31339370061861) (lf 31339370061861)) (node (lf 8634004080183119200394) (lf 139651399532616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108474212521) (lf 7010501419716539875348) (lf 128108474212521) (lf 128108474212521)) (lf 3375425)))) (node (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 828755251310133384) (lf 139648178307096) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1062970472097464516) (lf 136354475212896) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846282987) (lf 130851816718356) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 7583834161) (lf 13422362652) (lf 7583834161) (lf 7583834161)) (node (lf 974919) (lf 9298240000213807661152) (lf 974919) (lf 974919)) (node (lf 62129856716849) (lf 7010609514903689986084) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 1134999473396146216) (lf 1237015) (lf 1237015)) (node (lf 68723839311917) (lf 8855211861385427648542) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510321741) (lf 765699906710355976) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466164312) (lf 655408) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15100813471) (lf 1080980466318344259) (lf 15100813471) (lf 15100813471)) (node (lf 8412670170696942895236) (lf 9298167911833444024360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 76971183046668) (lf 15906709733) (lf 15906709733)) (lf 3293449))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 8265069170114444247064) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532684431) (lf 8855365002464456196160) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091627) (lf 103364830920752) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13758472331) (lf 918841536568459288) (lf 13758472331) (lf 13758472331)) (node (lf 12819308711) (lf 1144019866924613660) (lf 12819308711) (lf 12819308711)) (node (lf 2023575) (lf 122605076348942) (lf 2023575) (lf 2023575)) (node (lf 16175169768) (lf 11140464678) (lf 16175169768) (lf 16175169768))) (node (node (lf 31337759285257) (lf 14227767331) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114341567) (lf 7822284265248361283614) (lf 17114341567) (lf 17114341567)) (node (lf 778319) (lf 846751500763267080) (lf 778319) (lf 778319)) (node (lf 17114833147) (lf 129754720993336) (lf 17114833147) (lf 17114833147))) (node (node (lf 10773096719422698307588) (lf 756688302966538264) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729796874309) (lf 7600959372857044434988) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 882782498147827724) (lf 15638257863) (lf 15638257863)) (lf 3440925))) (node (node (node (lf 13355835527) (lf 3260777) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 9372080980121890029592) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298487368) (lf 9372081002112122585152) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9298240007368016167116) (lf 13154648132) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9597722761) (lf 109964249595932) (lf 9597722761) (lf 9597722761)) (node (lf 1405158271937216536) (lf 954876376337989660) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 14564368537) (lf 1004403883113906214) (lf 14564368537) (lf 14564368537)) (node (lf 13724936101522781798484) (lf 7231970447087142141994) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269787) (lf 16912769148) (lf 1269787) (lf 1269787)) (node (lf 1441187619047669808) (lf 9150539910550412492830) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714764448) (lf 666609713886167052) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14020088509751603462204) (lf 12751339582) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15503515783) (lf 7084261376612771282968) (lf 15503515783) (lf 15503515783)) (node (lf 8560262138234951729288) (lf 116561118134336) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487591464) (lf 107761669537806) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3227943))) (node (node (node (lf 10268778629) (lf 3277173) (lf 10268778629) (lf 10268778629)) (node (lf 7449485351) (lf 954855485616750620) (lf 7449485351) (lf 7449485351)) (node (lf 134704738771141) (lf 9150539936938691559502) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203907735783) (lf 6789167521225479897124) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7748434236364146507923) (lf 878307491057238046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685041835) (lf 1135039055815114780) (lf 12685041835) (lf 12685041835)) (node (lf 104576584825608356753915930) (lf 14161510460) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523817079) (lf 882808885621522480) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478164998020038606868) (lf 927851487487967304) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1613893) (lf 116559507521576) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 8707601870102859120652) (lf 1990891) (lf 1990891)) (lf 1148555360443678942)) (node (node (lf 57728185999397) (lf 9371702677753190219800) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710789) (lf 131955086458956) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835670185) (lf 8707628896098669903892) (lf 136904835670185) (lf 136904835670185)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p31851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1504338829f06ba1fdc45187c7114206242518778a01b11b480650d1a0fe048442881890fa320043e850cf8a661572866c52309a241fc0a290cb90921ede44487b6a1931c2c3838588a07b40f40c450c7912e22543ae50c58e8a1da2851c3352145430e3fb87fd1146213c3e3884d031213cc2a95039a0722282851c5410a46428a860c6830881426e84d87c6a17f1d243a38588a17b010408990bb8032031a85cc7cf21260d723c3c5490e960d243c350b781b6110a85ac46d0a6e122a859c46d091542c61c48486a15f0fac21050ad8a4214f43fb884511260d742aa86a50eb942ae1f28426a15302b407350a788da121a852c84f1099405e30b86b3202d428e26890970aa542860bf87b58f7a1ed2817c161024240bc0c44f999f3205127e1c5bb0b3e3f0a84fc4970aa5427614f835ea0a3041c33fc46720a119ee33d867f0b1141662a09058a137228c42250598aa6211445187c711424162826c4eb209941de2a09076a0b714bc82d507d8a8a41f284cc16d01a6064282fc4cb08ce417a84bc35b212b2134849c84f0ff9424627385f90e654186830882ea11f2114846c8a31141422e3a290898a7619443b55087864240ca842c8451f11420e1a281371f1d416e19b905aa10313cc3ad507f89a2154a83ec4dd0a62157a83dc7751142228c3fb835aa0f319c43bb50778a4240cc8318895092a225c4238552a0a715148295075853e0d72839c3ab07c141c67d7875aa0df225c44a506d908e3e22835c3cf102320bc44b8810a0d33ebc7c44831911220c2833c52920cb119c262847d1f763e22831c5410e7240cc3ba889520c3225c452505f88fa051482ec82f112e1ed282dc5410e7240cc44a88970f92229482cc18909461dd282bc74b0e12152419f8780a0ab20bc44b87c8a0a7138c821505188fa413e41888890f7e05fa7d7cfaf112941360978156a0971b3c3ad50498dc21b9c2c45047909e1f3a822c70d0e5d1ef644b87bca08714d42af5041897e1cba81fc84d109e223281ec35b20771f1c81cc8a30fed40de0978715059940d62a487090f0140ce39c875aa0630a7c723502f82fe40b63e388a30f7540ae0958f8e8cd31514334502989ba1cba0e1c0370385409e29b83890911409616d84d7028d408e04f8fd08b8f17242e384c0a043188c345501f8e96407638a8780a01306dc16184c10b92402268cc1b9060a3464118501b8082031a80cc59f0c05405e2cf86628fc31f843ea50158b8a1a2a809c4e7098140462d686f0961712ac2568b0aa01f16ec345500d8a62122a805c70d09ce17fc398500980c60782803c0a50461202e421880aa00b105420e8518a00716f42c45001875e008a7ffc37308ee0e127fec09301653fee26d84c09ff316843024fc38d66181239ac0491f851cb639684ad0e692176440885c9fef185c3304ff582e605c401147a591221e927c0c57f0d151e263c4800690d706bc156478b8f16001a3f5c88110d50e861bc841b07410e1e1b9859908ee0e1a3dcc1b51f011ec63d888810f4d104e20b84130a311e5e44787ea8edf051c3cb87b88ecf1d9c283876e9fe70de41d04ff180c613027f7c5bb0c0921fe2dd860290130dcc1c386df101221ce439887e9fdb06d40218265039921c602e81e08fc322443f247958f2a21c23eec88f0fb908a604b840d0fc208a27f5c1b5009616c40e947df90ce18ea3c7c78f0fbd017e1bd805f087e170c1da461b8c32186c28c4fe98b12008c0ef858900461c5c7f3c13905a13f96004800b03c215e41184fe38c3a08c27f0c0f505553f7e1bc804b0b620e727eec379009616c41cf4429895e0b42211c4290a0a108a7edc86f0f53210c3d44fd98f4e3f5e44088069fab06d402585b103a13f4e43587d791021f5a42bc78f10ae15b27e8c62304611f8631d87e1111e219a334c53109b21572332c6650ae219a27e7c8a30f8d3f362d186009a7716a43b24d1b8d961bd268cc0a90a31345e68c8d171a7609dc68d4d17850209d468b4d199a8234641448d369f97162434086629f93171430b8692969f1bfc3928b4d86be221c44487fa961715143bf85130881182e3058b0b169e17545a6481590f22052589c54509c21572305c60b1626174c588460b8bae17645b546098c1615bc3044d2d83e207946964fc78a8a138c2af4fa98a8a3ea27d2c5471f4932e6311868c996f32dc65c84c08c4b18941184fc5862e0f8e3a7874d0b110f761f184ab07b93f0e1bc84850b5a0e827e0c6210c3e14627dfc4e902b13ef6274815a9f77211c2f0c897105d177e2f085650bbd3ee6294847b1f6f05f47dac83111121efa7d9c52302fa15447d8c7bd1f5f225c4234fad89c215147d185050ab53e9e27083ab1f463e9c1f083f10b7617f4345449d894612743ba4fab8a8e0eac7d4c3eb08853e9e2a28fa58756111a7d1c3ab0a8a110a7d0c5450a66156a7cfc7450ed91a461f5841e8d1f1a442bc868e9f3b150c26b812105b606347cdc1471f331f1c45187b29f2f0bb4275815a9f2b1dd428bc7cf109e22aa0aec6270a31054e0ae84af02a50c46402889110550c3e1888517061d3e4e2d086008c8b191432b85889f23191c32c85889f1f05bc0c94f8d86e6117422d83829f17256c4ab85889f1314f4262851d0aa53e1e268854e9f0b027405085189f07160c2b88f81808e07527bfc1ad0385) (ReplayFast.packedGroup 6 0x4627c3c4d10a7a051c8658f86a3230fac212476f8ede21428c7c4e70bf21caa8c6d1010e45462e37686e50cf5462639f8926a30f151c1d584c0a30b055c0ad810f221142662a59098a19f0d1409b82cc900f151486747eb8fd6201a410c89d109e20828c1c835113946062d28604a0ff14f483f512189ae14bc890517f87ba0f6c2d085bf0c05439609590e48aa714f42a942cb85961d6a8bec3391f2945ee0cd9082a2f3221438f51778a8604840c4517588ba1aba86cc1b521b13e6e26a806b1f3545ce3db814686b340e41ac51718fee0d723a1c7430e82162288fc6ff0e49204e4448812a127432c0a047cf8c96447a1abc7cf21260d5a400c49520f51f1640087c4a2db14d48b7511f8c7e162285bc53521f142ae2e586bc978f112c5e350798e4a220c450c8a30a8222843ba50438a8a410a82cc2d906b51fb644087eca03b40fc3924d418a8241e25e9d059092e12547ca4bd18e1a0bb439945618a8a067c2b04a078d5210c431590aa9407152c1d590b6924f152c1a5901c8ab7030c011447b88ce11ea245c48b0a8a14d449384e30ab5121e24390b1071e198a493d17117522f446a0848b0a6a15140b08a03124e447c5eb4927a2e2122c6a0853517522f440b08a03140e45bc27085450c122dd4493911f17a9281e14d8b7494072dd48b68337140e0a9c8b7911b098613840908a031411281e5e9912b140d45c65ba8ba917a2350424585350a8a43e48b784ad22e20ccc3a28bb714022eec5d5877f00d61a0c7ce80d1175d45c62458d410a6a2f448b784c321f22dd45d4916d05362edc501c337169e44ac2ec8a02a2df15142ad516d85b20b5c504516ba25e2eea88dc54322351f1e2a1835f0fee1fec45188890f8e221c0c4916989461c928a1c7bd0ff143be3358fa497a3122c2afc4e50a6a15140d2855e924f175479146e7874a0f32245cd4102c21d145ba914317521b9c4938a0505ae04845e887c711461ecc3dd90ef098613542658bc3179611b4374853921622f1c296848a97a305842a18189066e44bc5e850efa1de05145e5916782023ae626e8eb8924f35045d486e7225e2eec19b916114011b9e3738bb28cff14a433f46e7a28613ac37384c5105e1c34176872e905f1ba45d846e7a28613ac6a0870d05da1cbc176812f0e1a148c27585430d9e1ba437086e7124e24ac5d8906708ce154c0808847209a056444b80e5011201fc4178bab073e11e41c08bad0a76108c21086450a22142c8b2c7330b7e13028b1c7090e5d457e1c083c6a287457c5d9512b866e1bfc16c85430242135c8a1912a8f23001c4218790a2bf457c5db51618a460584868c54321a13f460dc8fd0a2bb04840a250fd88da14e487e484d909a213c3fe915ca2bf35045d48b7522a30b641999150a2bb0b647f2448b8a721da4245831b22b704040bf50c1875643028a7c4bd02a9222e392866f229e222a6a0cd4122b22c6241ac84f1069208e4518822a2b3067c8a2c53522193f8e2a086ff228905260dc8fe28283052424b8140a22f14d42a2819b222d451633886af0ef2423443a4d419632350418d874516ea2ea48a28bb3068a40d45dd902b14020b5c851502b868a40aa8abc4fd09e205fa8aac7b70ff53ae62368eb8a28b35045d4831b16ea2edc5d982d9228942c623690b0a04f11b4813501f8a960d1480f5153840e1c928a2c53d21d6213442787fd2289454614d9094a29f1abc43bc87910ed41062579040a29b14ec3288764a2971c2c2f1872aa29314ec3b24d41a25e350284ac53d212935065dd8ba91a822c6286ac84d109e1ff47f2c29b066a0d7a75cc6e921a935061a2874502de0c5418981bb226a0ac47f280a521062dd407182310ae2073c14d83351a823ae40f48e8e9fcb029402e8fe510e215f40115147899643ba8a2c29b06c1450616c9140a287228c3fb88830f660d7c3928207028d40ae2a581972055425684a90eaa2830a6c1af513f820e05fa89ec121066640f62a1903c912b1bfc39c833520f50b2e1658894a27741bc3fc4f958a823e52885d10b0e4541ee2a0907aa2731b3c3b451378686152480f512188ce041c89051358a9604dc0b78194a26712f425d82cca2630fac28c512f8a92447a896c6e50b11439e29e85210e72439a895c7c71142062427e87748597225c44242c9859212fc16551298f86213c44e51278a52041c090905e9f2b3e540c450f18e2a43c2892c12f09be055a878c54921e1448e28385090625448636a847ca23f0d1c80f511d8a5e135c36a9050a237062481d835ea233151488bc4e50abd445681c835ca107152c8415113819242a2888c33306b5443e0448fbca21b15142b0510b8bc22212884c07f00ea008a883c6ff20c54416233838108f1440e4428722a20342344414837914620dc25250ff8e1e1c4c2c45095a12a0d7a87ec4df091543ee3678722a1f31514270855a8fff20043ff50f79152209e43c8826a1eb194421250f3820e1b5482f50f18e7e1e02877c107028943b6194836ca1d7133c2918552a1d318c42e98f74a1cf1dd48478552a1cb152c1a48f8ea1c7134c2e98724a1c3150419c90788a9f133422e854ea1bf11c428c50c58652431286ec4af21ad436e31f87430ec943662d281cea1af152c19e8f8ea1ab14e4245507f8a4641fa84fc7f70ffa228c42787c7109a427c0c450d3866e)) (q (ReplayFast.packedGroup 6 0x1294453526ba466061a934c57b0de1499e2d68398a4cb3ec42a95263911a498685285528d931b24378525f8ca2192c1ce525d80ce056a92dc12f02b549661d58440a3731ef483791b8a4af13e4208525582c205fa929c3e70fe9494632886bea49f01141cd44bf897e055a926c3a521d5492e27585fb05ea1cca924c51d098a115c1c091c2a48f036401151c5a38a11f2922c39f0b5210923efc56d0fbd490e84d8550a483021c0a9523f85661b323c6c4ab097a0562003c78d000d17d62fa8588a47b13ac17a8158a47717f41ee8225009248e62d88ff2a46f1cdc28c5235904e212a919c4a1086548c622690eaa45f1034358522d8c2e198a915c4e10ac548a61bf86cf214d489e3de817ca44b17ec39652238ca2107c289876ca443209c4548778a0d70e04292906b08f5442e885847ca43f01141ce481f903e1f0290ec5ff0bea0e72908c6ff2421486e1a4921a802b0054089521b8e961e0290cc8270f99485e3a28518a42b1ce43b9521389461c8a908c66f0ee5483e2898425083e01141cf520da0ba0502905c3ed0b11481e411908d240d482632283ed083d481e218920589f21dca901c4fd0ee90216042839107b548062c483f10cfa11023d6c6ff0e7212943d688a7113222348ec51ff8e7247f637f8772a3f7006408951f9872240ba408c81108f147de0528fd0a3eb43fc3bf51f38dfe1dd28f8c6ff23df19e43bc51ed9f8210f41fb51eb8756110a8f4d14b0e861da28f3c3ef0841479637f90e6a3c70e9421945db8cea176c40c885aa3c300fc1cd51df8b4e19828eec3ed0a31476e04585fd01e203bc1ee8045111f026c06341398272223a8ecc7730e3e1d5c33585cb0c561ae28ebc8ab23ab411c0c651d389c645ba7dbc52f020e3edc89051d1867245828e7c12102c2061a0cac16f0329473639c8756a397147436a8f891f773eec23c51c98a46154c0b088451f9e061a8e3c08b09ce17fc83951c58bc2211c2a951c388f617844238550a38304c401151bf8dfe46f639c8774a37705bc0c851b9a2ae1d6a443c673110d433627385ff219a0f7a8dbc8990eb546d62d6839c8df30fac22046f38df215cc379510389961b54293847d20be17842519102a367138c2b147e19efe1f84154505187ce10ca40dc52d020e451c1c090508f231e4440d51b1a2ee46be82388ab235b19c43bc51698f6e207426b9169228d46ae26b8107224241740a14fe783b63f9a8d4c09f018d462e8c5871ea34f14c426c916ea34b1bfc39c917c8f5f1e243d751a3809616c40ea518b893e0f1a8c2d18b0efd43ae1f38430a19b12ec39850c38e620dfc2e583c6a13f12ec399508780920e72832c6710ee53ee67dc80b6a0b70fac2215051a0ba11ea817c5ff07b93f8639c90e09f97168c1cc4fb983b21e9a7d9c7d90f5202ea3c5c70d0e61040e013810300de1e2c3cd4d2d87560f62503c03b007e1222451c393214d225e080848c912318ac3ab488f8266008a444c3f50b11221e29f8a069103137c8c2448788da121a43dc6171f9508a62ca822890f314f486648698a7a430a432c543205d218e294905090b314f484f48098b32202242ac4671f71214e29e8fb2909f147483248438642416a0e1c59d038521062979086907f14f4875483d83de34b20d9c1b31fc1062e2a1818a8aaf14f42ab42ad83660ab2157c1b3055d0aae0d982aa87070dcc1c1438586e60e120e0c1ad0381071e0d681c6886714fc219447d88ce11f223cc46708f1155629e85548eeb15043ba41878a86061a0c6c54303191dde2a087768ee715043b9477b8a821dea21cc53f087110de29f8436886314fc21844358a7e10d20e2c1ad038906fe0d681be8f5b213c3d647c3909e1f0a0ecc88103b11e76440879c9033224440c478b91221e2a402c89110091f5644887d490772244434481f90f2207a252c8890949207644488868d8b225c362480f912e203a07bc89701ed205e44b881c8c2b228c30a47f59146205a3f1c8a30fc51e363fa878c87531fd41d448398fea218a406c7f510191e7e421879e8adb223c2b643e9911e0fa23c4c88f0f111b1643d86c48c2b219430a456d90a615b240dc8590ad9206642a856c89ff210427f4817907a13fa407c83f09fd129641c84a48f5b20ec25243e9902e0fa23c9c81907d11e3640d83e88753203c1d440f78f5a03da003c793000d07663c68006835f06bc0ec454f8a7a153a0c4c5430311154629e8550a163136c29b90b08ef315043bc4bd189d62f428d0c1a922194136176904c870f00d41c350078372401a805c2eb201521c60db8870a04706e48114d1b8b5e346a8cfc5c5197118960dc862483ab06d40ea41d3836a074a1ccc37907310e7e1bc839e8d9b11c436640ff88e603fa0e7c1b5039d07460da81d0839b06d40e6455d8a8a15720f0c1b703c1123e236848e891311b4244448d88da12321fbc37d07ed0e6e1bc839a873b0de41ce44438a8e110a2b1c5450ac50ed61bd83b4846306e411844458a8e1112220c5470881111e2a384468893151c224477f8a921dfa3c1c5490f053e5e0978f968323152c0c84f8f8a963e3a0c9c54b03251e062a487808f0b15243c2519d89c2201a89ac345226940d639f9034a3370d0c878519989c23e828cbc12902a9465627385f90e6106562a58194a3270eb426050cb88b618c47b74119802a) (ReplayFast.packedGroup 6 0x1762a3854b04f209fc1428cdb197a017404d80dca77f19242c453bd82c2148c0be5299898a4a629ddc79d0fcd4ee62e28870a76b00bc0df4cfba76a33ec67681fb19a14ede2758732a76b4ed467981ff199d4ed60fb820519ad4ece01883831fb202d29d8c0291efd4c9e2db8591264e4ebe0178f7e8acf15942b3863aa75b20343d053ab89ca069440353a98cf21dda63ac3a508a210ca634c4e5034e055a632cc6918ca114463a4c6188b63182631c44f08a6318a630c45508ba3182634c44d08ae31a29d3c6170cbd4e9626e85390dd2429a9d1c681076211029d0c53707d619341c9841ea73f0f5c2d1803f073d4e7626684510aa1028e07d80a300450a3e142828f1d754e6e2668556a40f13341d284510cf2155c9038844a733124c2508551213606229cbc4550cde4e543b98495093e154491a8430a72b22a44558827214a10c42498550a727137c03f811102a94e466cc8e8d04b23c129c7c03f0b460f5c1ce538d8c3a16ac1308662a717097c02180c6a71323b42e988dea70f0394210538584c2060a880c6ff22014e0e43b884aa70316a42d68766a6d32b242ea8a7895072a0c2e98a789a632e0c2e98b789a4b34c40fd81f1040e3492698d369040207ac698537fa6fe4e047855369a6d234a29c0ce9704aa369a9bfd37f1d4e092c6db537f8492093c6c146578a76195c3b5537d8076023a9b9d37d26e636341208d78a6e7091c9b9537d9b6a3a9411f8ee2a033406412182551d0d40666c8823d1afd3d0635990189e1b007400880c69dfb448c3b54e9f9dfa3c3475482511d3d3c36124824d1e813bf67478f0d04ae3bf29bdc5ab03a14de60d39042a6ef16bc0e75375a56a180a9b9c2591d014dc692181869a7714e43768d3b214d4dbe7d88180a6db3a5c6c182531d654dae7748f11046a08ec11c8eab1ec64b746de503fa07e1c929b4c1f51ce1407626785d5203a154a9b3c0190235060e2d581ce82f705ec2798182a6cb133c2a953638a72192c376876489df10d42778550a6c30404813535f8a3e15429aec51f08b615429adc047091d1ebe023804b0911059e2be85810d1904360139177031a13dc0b0816902ce0144252810d06ea1eba9acd3590c6618c45d65359980618d45dc52e3a5c6211a9abc4db20e54d560dd81b9061d489e91387c8a6a7135c0a2535189f210c29a7c6cb269b169c3785347a14e4d1c859534b9f221daa9a4d0b3214e03f49a3c04902254d1628385090629440639191010ee504d625e813508864d0e1f98022a04f136c813534189b60f8299fc29918394cf611886230c3a1aea99dc041008a12227bbc5d31eed4ce62cf8220a66f43fc3c24081810201dc01152dd80864b7299ac6830d794cce97d8bf4a66313442a9532f811603ba993c5dd10721f6a990c19d264d476e99091daa65b12bc25e83dea65704849615329876603642215327867a0db2992c57f0de94bee04592faa38b14748e2527ba4f60e0a991c13121ad4c8632986bea63f14ec32e876aa63b1774037879f10c14c6e0b58518a633113498bc3e708694c56329876aa62719bc3bc51c1826a4702988c62b258d4c3e299910ca61b13841f0530b8daa39b2984c1071be14c1e0b09176a60b207439253038ca61d9a980c3811cbd4bfe3798e6ca5fb18dc3ae52fb8bfa0f7297cc6d518254bde32982709bb30a04141827b1bb14bc697892f925ee3b3c12a8d88a5f308d412582491b194bde11e823f1b314bc69788e8d1aee090c73e52f1a5e235d41278e80a5eb08d412682491dc54bce11e82411e094bc611c82371af104660048118a5df011c976c5af03a94bae2e98fe28b7f133c2df4f9982423e648bb52e989e2154a973d08f0aa116fe26484d7148916f62df85bd098141ae22c906a9463131426584c714614b9652484d119194b8e40b8410a5c32fdc9248c04a56b168495a52df847a092476c52dd8b56099c0ea52db81b6064296cc38108f54b5e8c19032a31b1ce48c68774a5ab1c8c81fd03f0aa14b4e0058230a5a3098c0a4528d813e4a32967c22d0b114b36291883f1f624952965c08d05d204bc7de52a7a54e2ec2964d2a307b1483e85b85350ca2483c84452a7975206a495352c78cd61ada962c2e70e1a4242836c7bd20d9047629d8651083d045e08e800d022d4b0e0838878a54f2a2c5d492a714014b0636a8722a557139c2fc83d8a54f2ecc95392aaa57f04840b091a4a3630ce48d852bd85661bda95dc71d0d554ae6271904585ce411295bc0a500451e4e42b8792a56b167c3b352b385ce4ac619492af86760da2953cf89108e1ef429481070242458443c925506620b5495352ad8c5a1e422e6c5cd0d514aae0ce8b18a5530ce45e952a786360da2952c50522dd4a8e01f8ff2a5430df428c529f85c60da294ec0d1030d4a6e1bf8420a53314742a852978d0611028b1c7810f0a458c39987490e8e16ec2d08588a52b42fc3bf52938c4e02a4118529180860752947c6ff0e454a362b88230a51717b42fb8588a513169c30b8588a50f42347f052859fb20e0a941c2dd0baa1c9a940c5ff0e65419639c9064a4ff18c4547527d83f23bea93dc80d0fb549e678b84771c191a1e34386850b1149de85990a70eca044493ac5a9073944e618d9138a4e705840c45271876a1302937c81d1026129439283cd023e497616a925ca4db))) (q (q (ReplayFast.packedGroup 6 0x48e2a2dc5d505463c8aa2cc39b07323f7c01f85a30449515e9c08398a8ab011c0e954538e46220c7e7908d240645daa28c047248d513e38b87111f21513609c84c0a8970924759544980ee076c10f5447836a06e41345445844a4a2ca214fe983760ac47f45443844a087c2e08f92a8831a542ea8d30a87f16ac0e9543d895a12bc166543b8ae215fc37853e98e724fa48df543989521462a0fc6cb283d31ae26484d318d550de1f3844d0cf24e543bc533584564cd29afc44d26bd48ee045923aa48f16ac0ea40d581aa491aa0dc6ff0672506aa1ac22b062950ce2d781d2a3eb1a0c8fa54319dca3b641248e88a85f0d8c72b542d8a8e0eac7fd533583b6008a8fac1c3266a144c1f885f123e950863888587284150ae3218588885312b421454299e9e3bac1228f6ea84f1b5431b91cca84b113461f5423875643421ffd06f0bc214ac26486d508f20ffc4454fbb88ae0e047dd8550a8430eac8c390d10271507e2d786f0a83b1b5460a43ff87fe1d5a992c5712649121e26d8486a837333c3ba54198a3e4cc2a0bc62b0d9e1db2a0aca0702a9504e16d8a0e99c70a7c37f8671066a338aa08c673262d503e89d835ca81b13848395219866e502424b8b4e8867486421954059f9e4234a02540b866e40f427e907aa4af13c492b54098dfe0cdc1af911b0fee13f445054078c621d62a02c337280747cc27e9176a8033f3c846818b09fa47ca9ffc4d705b61c929fece9523963b5a9fdcbe70daa2f7a9b4c37b08de1302541d3690bb22a0a9fcc0bd0182008a8cbc4df021e465a9fbc44b08ae2b826d2cda508ee357a9c5c12901fd12fe25684bea5e735447b082011d55453e0dd81b7059d239e255914e91cb0f841ed85a31fe5222e2338525101d204647288e7004501ce37f888a80e320441e3400180e2000403947218e421254393490d825e021c174815a9217242c4868022a0c71bfc19b9062a5cb12ac2ae52d98aba12ac25784430a2a0642941c52525b141ae263906aa4ab135c94140a78a0a029a911c53b244531966308c6498c7115463151cb846a4bca362c5bf25c9021626d808488d713148e544698a46495207bc46b01ed0fa623486c486ef0ddc1f443a986ea0ea2421c16110853d062dd8f40a183027c9c541c38a9243020d6c1ad0385470e262851d238506660958198a137136484d537989ca4de29fac53523a543ce29790f298d30b940978c68a6a319bc9a88776a7e71ce419b8bd2a68742e40c550d7888e11141d993428d63153c22e884b10ee1ac285fc1a70cd106660cc90d68f071c4c38790bf0cf61e0a7fdc46d1ff547b622883a50861029e05391eca7e305bc2a587450a7614629f7c1970256056c84c9108a7db0f9c63a532d86f20dec2be857509b64cb29f5c9450daa2582498c0870c0924b649686310c6e24c2496c9930c6624b29f4c8a520de1d5a9f3c4d90a62429a6a1c37d0b020dec2be8d42a7cb0de41be8533083d4f8e1bc837b0afa15d4270932d87b20f6c04586029fc70de42c2857509be1bc48534d438d161102224c68b089134ce33986791365349614c8fe2907b34946a1883d1cf207e46994fbda65a3ef29f0c77527bf128c0c453dd8022007408e80c6a7b706f49b9825720314f661858518a7af4f5476d824d1d994f5611a82411ded4f4e3a2876aa7a31524237837b272f1c549cb52e386f2256c9d28944931b4aac08e897f931a113422b897e931b2634228897c823b0de41be811c9b5b147c22683e725c64a626cbc37906f6022427483da9b17365c6d6823b1b154f3e1be837b252d350e6928d431d2607a475e52ab86f20dec955536f8a3a4dbc94c53cd89ba12229e5c4eb08de0dec3869397825e13029bdc96d070225c2968c99913160e044d251ef85b64d4a8b1c3e30625434606a83f30885426e29884888beb17ac2fa48638996218a67ac5bb0c3e16223afc4e30e12458a3acc75909e21d7a677c16117a5339e0b093c099cb155484d818a99a71f4445691ee999f13c427e90d0997f1f44456877680bb01746728cf5051632fa666cccf19a6339c1248ccc99a708dc6694ccf99de333c11e8ce4874301142d483a09a173364681824919f13426004800b01b934160dd81b9062d33ee04f92d0994f1b342c442af994e0aba675c50f0a1a0afc1894ce386be40e43bc4caf96ea338c67c81e503de07c466c8caf19ae3422669c23519a5337e00780c699ab010c9bd4cb78b4a32d602181d0995b335425a84b7097212a46568cb6996733ac11f8cba9963337c6598cb5049232c266fccdf199e093c6694cf383f6092c5ba4ced802608c266fc24b04aa33ba66ec2591a15335e2d2821b007a0742668c79f0fb1198e2bc8662995b09646824ca7994e32b40fc8cd6994f07ec6534ccb87ce1ce49cb4ca98fda0ab2157cccf1952080467940f58d8603d41574ca7840e329a65ec60d0c7532ae67d8ccb195633b40f381fd1979332e67d81e3199e33440f6820319964f246534cab83c607940fb81f919be4f246554cbd83c633ec66e93c91951016602c81e080bb017465e53c980b24f1e2e081e099c34f1c9e48ccb03f633829e4c1f103ca335a9e3cccf19e607ac66e53c58fae4ed29e1d3950eed4f0639c8bd2a40f0164674c5c503c106be02981ae99b70f142ee4cc18dfe481a65ecce904ee330204dc5b70bb9) (ReplayFast.packedGroup 6 0x44bc55f4f8785aa148403d8a9d141a2f6c5ec8161024241fc22b88451f0e3f3c033818729ff032407754fd8dfe2fa2a7dc2811c8d53e638c86091cce53de2e985d9172553d6198834722c246fc51754f38af21982a78c8a7103a1c7aa77c08701e153b6a2481db03aa17cc11154878c66521c2a754eb8c56362c12382531d9953a61ca8420a9cf0e2421046b185321ac2960c4c92581205636a8814a2870d748a18180a9cb2bc4566838115b5538e97491f2a9c30a143bc5245a48a108243ec56d10f9537e29680b103011ec608f94ba8217042c3d880b6a60b4c141ad54d186664582a66c7b32049532e1c9848ea96b0f948f65487a90e211aa33c4e50ac54936064818aa2ab45541b052378c661d6289ec391140e4cec3d7804ca17342e40c44b0b96161a0c2828507088212ec3bf50f38192392605680ec998f0c840b0913c92bf08c418c481b889649321fdc33301a20a7c9a1410d8ff241d203dd12f021a30bc37f833721e6308403d8c191f1221148468e4880f704348978c2f21e63084a318a1d025e3324663833707f6300c4b0895f0a6e137c40d82d505b244940ad8b87155a0444087807b02c2148c0118bd302e60fbc91b481b821a44bc61790f31842518c50e8e4f05d22e1c5568c21185e0cdc0b0852310b2206aa31c4cf066e1bfc0909405199e444642294cd1f2943ce1fd810d180614cc8799119143943ce086912f0cd2306461782db024250143d991471559043638c90f3291e22ac8529111261604343799462821b523c45590a52616251c0868a17114a1ef4a3382d5224a2a9c08094caa8cf523c45590a5261652d41908aa6a617133ca645111a1e60fec888930b09ca523c45287bd28ce0b54097815702022a84a65c1610642532aa33d4d12969444633491110daa210ca2989c2a22324fc0868a14a1e744bc8798c23099e1484a648845108e21247e787bd0f6e537c50f9467155e444419092cd05aa040489254678e321bcca338e6ca22344bc8798c23099e532442887ff155e0c8488854df824240940338aaf02c20c840c09113030d43ce89783fb180a4eac3348a1f18360b6c09090f3155d53761c4808907b9536e2588518a9b30e241ee517fa1620e24044917ea9af0b6c7cc54d5818a03c2a69c85920e94b9629992e50df1504e5bc941309be2432a68c3211541533e7fa8518a99b13cc2a946c98a26141c85883890d92169c20f54cb8a5e05faa64c5210aa54b5626792d4a98f0ccc14f911aa61714cc88c5213892e484a982d30b20794be62519304a023122480890b287f744bc1fd866925f214aca638aa7099e154c422908d291e2abaa63d12f07f619a497c852b02c20c8472394c7099e154c96693f3108a21440808fcf0ffe0ccc14d835b22ee2e2416a9241143d531e6118947021a52d450b82d909be24345c053ed81a24fb2a62c3330315530e295875d09f2103aa60d129030152fe43b889aa96752cc2e99441121a283aa59cbf1143217644868b82a91b391c69181f91c4d4c2e3fd849729194be697c83fb0cd230821fdc3fb29664c2aa5ec16129770ccc0c4530b87f64be628f84cf0aa62114846912f185e1bfc19b8e49a8021de41428e4690373f9461743fb90364be47248aa502c20c846098bed296e134c49f852b0a861bfc08683370e72523c83194b5142a3e5445288a70e3a139424d84a120de203c93783fb0eb9392660c881ba5f21c643798e49261613245568bf5143a0b6c090881a9c931c64379930b1c91205622c88149c934be461084e5025e392416a82d902b6021c5c34e4997ea44bc1c083f929762e1c1748e48a97730bc5fa85d929730a6c90c54b7a25e306aa5ac6ff066e1ce483d52f98e321bcc736922b25f152ce28f84cf0aa62114846948f0e321bcc736912f28cd41462269050a9630b645c354af8d06528aa56c2d916fd52ae1c094a6969b0cdc5a654a9810e2e0a40ac5250702174c40a54a78992149423c4b4d8dfe502424b8b4ca5f34be461051938e2e464aa52ca0702b1528e38a94a1868e1e12a4fc5a9073120562698814a93b04bc174815881cf0324073549b8796019c0a9549987562392a4bc12f011a0ba47df549585d24902724d4591c91462e295831f25f922162698525070211e438e83c69067145c8f9481588f220cc2f08815110a462aa49c5d50e412d365a687228c4f189c1fb549187c61462a47c337237d523640e9212a9171b549f4500d89b24032a0ed41d184d522627083ab07b540061bd9000a90f41bc3ac548586660a5c1af5483877a1292692c3391a49520637f940aa5930eac27092c9281948a63d2879a8e4f2074409872724520f1aa29c2db09ae1bfc19b945296171a0c585916ea8ff17f435c547d846a3a9aa3dc59f0c0151e614d829f173951de36a875aa18f1fe427e90c680ef01dc0115475867246fa0a2c6ed2165043616d812109ae150c37f83370e721dd4a0188a71156220c3d990470e4640940a286d50219500e7e7908d280551ce376864b0ed951c62e984590d5d504622780d1282101de09c81db00ee03641d98064a8df022c1f045878b0e1bc2a36c043286549a62b79268a8d715d42c286f0a8d315d42be8600a8cf1b5460d44498afa0dec2c0837d0891519602c815aa21713248855463a5f239b2a30c08901e1517e2ea8e66a8bb42343bc52398096)) (q (ReplayFast.packedGroup 6 0x3f3c42385e11092204c87d912f05aa148c269854317121bfc19b8bd3031213d439e873b0942049c09289131222245448b8b7b08ae2214a5684df224a22040ad926f0202024403385d10b9e214c3c88031079143ee3e39263225e43ec5c450b3891246d48594e499c920c7424580c501d939267248180a907115c44252638f8e29da4e0c3a52736211441192308f8f1f1c0b082d901ce176426989c0a237498c1ad47c78b0e44bc073914505b217643e394b915f51f1e19982d90bb2134c14d87c722360d7a97cd2610ff9498e81e92f90ff541e637f90790e4a13c493150798dfe41e2a09c53b018a19748c85151808e07324e0c33305361f1a426c587228a27044f989c1225e039c2ec82d9109a52e452a484da2a221324e0c0e7109a0584997912f29a227045d0532f85b6048426985430dfe501419b8f9511061ecc8bb84f50e4a4094a4187ca9383039c42682db02420584269806b028e1ecc7e794ba909b213438c82f71c9d213616c82db137d039e0738587138214d488c40e793822134073912f259613a4044932f1702308c19b829b1fca48643fb85cb280241cc0688c0881cf21344e0912f01ce04bc965910f05aa2abc19b87b11fca29da3d8c4cf29b9039e41f88451f9e211c3de816101121ec408093bd015a0ccc073818a8f63058427487b102a9444e2748111227943561598588909b2fbc89789c121aa021ca09884d2226538a426cac5159e29e44268f88a8272a7ca7182d92825538e199909505362de2a6ec7f70ffa52ce84690a529c5444e16c8b78a1ab44bc4e0812f21aa2fdc19b94b305aa054c0ad81010956444aa59ca9f17ee43ee41f8845066e500437f908d0ef20a1484a50d5938204bc897813b0b0e1c6429c84df121a05540ad810105aa435430494b31ccd4356267874521aa20fc966831d10920c6c5d58bf7103a194c37f90faa1ab133c3a28acf14f21bfc19b90d50aa613c428f907b23e62b0418d88a70ca2207487dd0fb0ed9444ea6e8161107e21144238fcf0f7a062c88993bca9bb2b145678f890dfe211484694010ef20324068866b088e2b0aa5ec2d9213952160dd81b705a551be3fc87bd22ad4cbe16a812f221d476e15385d52431446e3fe84f324c12bb632886ba9383161c8a289c093eb1b3c80649c19382285c4e0946f05b6161c19981210e32476c4fa911b02c22a9a4fac29f1839272e372923e938351bc576912f0666272c4e082d9138620fc422908d13ea50624e5c7f70ffa52f4a0c90a50192034441f8fab139527061af9485053627cc267808b265e0324a0c8845107e154c4e0851f29aa2722a5ec4cf0fee1ff484690a50aa613c428f91f3147927d6064932f13fe27d437f90ef0ef150667e79401031605844eb49f581a227d2576d46f0b0e0b6c090871923b652f49989419107e3e2427994dd298e2bb2a6ec2db0242133c19994c71f324d8456b54bd85b621443ff94d1213a2aa28edce4f05ee17f492891daa13b0ccc84e546f97de283ca31912f17ed517e18e94dea5ff0484a5e51ab820202b49de4587a3561c642c386d508ea4bfa510c1791ae51b9e16a87248b0f2884a7a87190dce161ca6e84df00f62434a374b8b8e321824618945f1715526e409881d09a61c8438f82d5093e526a2c3d0270222161aa6ec6e7275601ec5f0807b0dce4eac26f890d2a061c6409793930b0e541c26994dd2992212440e912f29f653f62ec8b76a9f753f438f54dd8a5e058429b86cf216a429c5f081011fd6532442387bd08d253ec18d832317521b2632a82708b0f42c4a6e86c90b42161aa83c07b17b154162a383eb27424e8c1f185192a034ca47fa46c989be14dc236902707120224364810f07b612d48008f8507de539aa08c3a5078e0dfc4434c558672062a510cc5528211b9e62a807b0dce2884a338a22a9eb01ec5ef4a218dce519c37394f518aa01ec51386d500f63154a8094a7070248ac5105501905a42348979475145d53d633486e78dce01ec38c86f327f639b2a37d4f917b128a62d485a7214d1b9e03d8be114520b5462a807b099e532442488132822137c097890d221e056c5ec806717b624dc49a8b7708ae22042ec86e7079a2f741d190d0a82301ec5064a2980f62f8403d84cf2992212440e8a2909be243489794110b962ddc2ec8bd90112348c1ee82011fd6389aa08d4fd0e4928a65148e4e98ab31548d5c07b17cd46964119410a25304848d2481f9f6e537c40f92569f6f14bc8944cc58bfa51ba62ad50302c2048403d8c550cd244bc8d28c4f1f6e46ac056806701e1315603d8cc52a060584090912f234a31528bec6ff22f944a6191863729be44a43ae4f87905a11e2662cf87198a41fc422908d00f653d2a7dc0ad018a54127c3c13b1f0d331603d8cc5157953d6897941b18bd331626b8cc529913e1e7c38161099e53244228fcf0242061ca7d91609f0f01ec29089c526623316422908d00f6506ca804a29aa063e1c03d950714463314a848a28998b058403d8543198a133ca648845211a208ca7a950a998b133ca648845211a14845178cc51cc61bfc39c8773089a1fd43358a2507ca4962a85c7150f0a19ac3418a25262f11340689316aa0f540c26782d5299221243db88451f9e541aa84c45b1cc5541e0b08121030e03240a3806701dd54160c083231751540e03d8a9caa03) (ReplayFast.packedGroup 6 0x50de19c93a88df31d3c33e86f8a84b17bc396541782420632a08c4d129911be62a383eb29b61be2429c4cf10a5501616d8a10a223333c09084cf0dfe500c88853d1867228ba9c9d4a7282e103a935c5f124d54e2e199818ca5970ccc8a052a185aa0b32935c5e50b11499609094c6a4c7301c22a8c14a4bb0fbc055524988de4a82911c2431db147b614b835ca38719542125197a8ba21128c2c521206545fe3288422a2eb0ac49c551318cba1db288fc12123dd43d67d7875ca1bf0324854c3eb0889161e236854707d64e8c2c34e618a8e44c263ac8231f9e13f427c926a872b0e5424445778a8e0fac9d186910c9a19042bb4b8b882a1102443c80510b5220616e901c8eff151c9d185768e7f1dfc3c0866b066213bc0c584f309f6154491a84348b0f4e84a4845778b120f8c86f44ef8f9a3f3c413884509dd0f1e1f5929682ab17f47ea40e98762111a073c4f923d9028e0739263078e4eac5f080e924c6028c043807f02aa0edc2c383c70a76039c38c873f0aee2204080865101de108c1f5837f17be2f7422891c28aef1cfc07492630146021c03f8155076e161c1e3853b01ce1c642bb88818c1253dc5c54577825e01fc32880ef023a108c28a83ef073e15dc0a791088e7f055426980ad110242a439f81010e4d22060519263010e05541db80e70e321824a7b8be308ba398239fc0e7078e031405f9263025e028c03a807f0b0e4f7449a91091fea053e15880fe81d3498c051808702aa134c2c383c701ce04bc0748101029e1cfc8ba80ef023a0fbc49a88808e7f02b405f872711b6236444040e98b0e498c1e384df0a7642d424486cf06fe03a2077c53b21e903a693180a3010e055426980e72152148c2a9884929fa526a051c0e724c60f1c9d58be101d2028c0aa84d3076e161c1e3853b24c6039c38c890d292a12ac26f8101153a1c9c0568be30ba6117407783eb0df2398421285bb28f503be5f1845d0ba6148c2698553109621dc4248813108a208c39380ad0a761cfc8e18bdd06fe0e9444340e981ce05548ba80a3878e498c2c3818501d253bc06180bf018a03bc08e853b025e24341749495094e12a425694ed229e028c06e83eb242d03a62c383c70ca20554269853b01ce42a42918553108a208c88f80e9084a03241f283eb18ea2f7288fd0a90a46055426985531092207493180e7015a1c9c897810102a62ddc5f482d50bb2447a6abcd571d5e07a47644b8b876e3984922845d08a20fac61f473f89a614ec6248c3b0ba65042393c52324ca4ef20aad263078e4eac0738be124c6501404484e9025e0554080910f05aa4b2c39380e7099e2a740b085230aa621144238fcf0f7a4ef405680e90192061c2518be3203a2dda393c727280a498c274812f0112055408083c72756039c2c38be117be133c28e8a9d02c23e2442387bd0bc205fc23e847b06361b3c1bf92228e4f1c9c93184df078e1c64486917f0e4e498c26f890d01ce2e2a393c0e724c60f1c2c3853b0ca204bc9c984df17b224d40448389232e0f6c20f83ef20010f1e1e380e70b0e45145f046e7876213021e3c7270a9a509493180e7099e2f6c5ef84570a3e49241c0855102022124a4a881d10262ddc2ec83c70dce0f3a393c0e717b6039c931854d284a161c09784df121a1cfc267851f08ae1544424881d0b0e14e493180e717d224d449b8b770dfe1764392872705aa0e8c1d2888121a22f7239fc53909be04bc23685490e2a4f4426083a30e7e2f6c393c4cf08ae147c2a8872710911cfe39f84df0a720edc2e985d912322e4c8c292768e4f204c26f872724ba0f32a12c0e7284a2f82910c66f244243aaa12d40501ce2f6c28f9263011213a409781550202133c0738a9d0aa6211c3de93bd015a5182a0cc51f286d50160738bd8a59b116ca1251a5a34a2112373c067093e1b9c0a9526f820e11f2936c10108d1007e007801f0225498e93191450b0d498e93180e71419498e854912f01ce2f84073916124130ce45f44f859f0a031a8dac45d079d45d61db94f8a1f7100444550a981ce2a72715c08b29a91e0e29d808b21620e2437283dd0bda482494545d18f061e021e4c5a91fe503b671381e51c55039e07383c901da0c6c17487c681db44bc1e480e7010e17442c3890d292a139408092cd18460cdc076829717660cac72b4e4fa0f651bc1ad4e43870226423e3c88d1c9d03b60b0835d26861fe406487bd215205ea073c587228a1f1c16d8a17225e1f1c16d83330ba20584073883f108a21447e7908d0ffe50640c480c90946287c3bc828506ba0c7472180ed1402115c812c0c514211f1e89785d101ce409450b87c7184540960b0883f108a3f3c846833322c24254a0c81890946538450f406583b601923e3c12109a6150c37f8337280a4cbc44187b309ee13f43e387249c930a941ae49179f224fe413645cf88ba173a48ac85906b9155e22e85568ba30f242e880870b0e45148978aa7155e243419b84df154a3e2442294ff2801244616d89c2911b391c1aa8e5690a7220ca59888c909b16c41cf45658aca06ba3e3d02523e60ef493645d1a25e161c8a28aa7155e518c4e145cf908a4e6a27ac5d322e90f263e383c90b0e45145c043c98b0e1f1c9318161107e2114423912f0f7a148c1e48b89066e50040648e488793213409780e70f8e498c0b0883f108a)))) (q (q (q (ReplayFast.packedGroup 6 0x566619b9160ab2f0a5c1b05197a32e41fa091c0510246050aacac6d52389564e4168823103556460908161066e3e52ac7c1a90cd12086410875ca4df14a493751ef85b6484c8f751b7906213f48db558d86420d82ac5c529020e05f22ffc5ff2a21562627181a10ac5561e29c8518845305841145585892a154a829c1a520a5560e09581972375560629d865d2a8555fe0d29466aafb058419b832103021eec7e7908d24e6128c8de54c1a98240caa0cc3352831502609082db281155ee2d1872aa5f3147c22692f8871b0e34813880901f50e3628a8509071a030c210551189ce0f82a2ac5af28a906ee0dd81b70591355e2c79510837b06f473b81f51aad06f60de82011aad55e637f877887bf0b642ec86ff07bd55463389551213955de2cf865eaaeb14dc1c4841eaae73d5c77282871d8555c629386d5220d55be38682ed09d62f4439785a12579438619c90e10a2e49caab6d2f104d22ea28f3c2d7020e01ac8f35093a126154a84bd09720fd55ae0dd81b9063155a65938381165940f681e8b34aacf4fac4ad53fba6f625aa9cbc549272d388e9fd8e22a9e7091c73e541d8ade53ca9fdce2d047e35aa8e5d3fb17c940f636a8b2ca02750746124ea5866e058439c832120f6128c81e490d89ca069448647b18f620d72746c6050c061c348094e819d024bd48e58ece9d033a34752823b1d0155967ac871d1ea550d60118ff52869439633e925882a3065c872414b82a2052c260556390464234875849f0ee55586173870d0599524629783232921557e19c91e4aabb0ce4888555b88b6155201dd04d1f2e00ec08d555986760daa9e1c32329bd350639c8d40a5f319e41f393c2a06b0d2481a51e5899e4792930d2f906b9439e24a926090fb0cd436ec7390a421344a2e855321ce211442387050e06423483787770eba1d6c33a859310fa1b72aabc3332aa5555624f8438aaa7058419090b8aaa34ba43fb51db85b2476aaa7d1dd0b114bae14f92eaaa9b0b6c671554b80c6078290dc7092435552638494a0a407549c42248698fee21a442c908d092a480aaa3c67125d1517637f82db20f5483e32885350ed61d9c907851328b9551629a86532a871d14195876aa2e30cdc9749170aa8319342c4553f940e42caa9ec5c110e10e7e2d1839eaa7710141e08382a0130b0480453998caa108a7e9cfd3038d0f5e1eb9398a6e7098466b5019a6e6406412d82451ae954e634d8cbc8b371a6465e41c58b3600cc0e24cd1805633440375537866e219294ac19f245543fe34190ff25294e662d18606a233069488c407d89d24004011807d07b548360b58190a3cf4834941443381a20ccc0c59399086504b6096819701ae0642404c08909d214dc1c4902722260f6c0879001017e479a132c265196d1b0e361880883d307a40fc8ebeaa6b353c1e18f488e53168439486f0a443113c9104ad38a3a147c2918ad2aa671bd43b3503f83460b94a984cd199a206b263cc52d0a5e31e21efc4cf207d074e7f581d30b4a0f7a9b8c161099e148c9b84ce582c23392a98c32706e12c4e0cf8b12aa5f412c80653ad8b1e0f0c00093ad070554b626484cf18253d867888ec503e207bc0f28f611aa23aaca20c03d282b16940e94d31a88234c42ec8bf0a6c7137c0889414a25b14e49b1912d0ec954ae0289391804a01ba6bcc59d0faa07121e6d3911af104f626a84a1027a0f3289ec4db227954a60d392a691431ce419b8161064242e41ae84a31141549e411908d2409549619b87390eee145c8bb55238a4e0c84a8149f5820227d2a12c70b0e0e16248249424aa433f4400981e0aa3f13ac39753af83f64ebaa8ec093016d3a667458e9903e239ca9c8d51d272209241258db4a72354746d182552721547612b8259049a36626bcd51d1af235dc12d93909af309446bc551d9d2a35fc1278ea4aa37171c93852538a7e147c92940fb81f6044aa8cc46d08e21bdaa8bc33523591d7e1a3875eaa2b0d340515205886e10d424f9204a5b3036c96c819f0a0a142422184bd0321544e2cf8606a1ef0b94887477b831a062c25084a309f613f421c90f70ef554461e18382aa1f0984923550d8c3a401aa85c1071f3154260d1890caa0f148c2a95503820e219224ec337093913be097870d09dd453e2fc8bd089df0bb48a7449da11a3f3c24e44938f9a13bc4138493086d53fe290855491471bac26e88a2a5b3067c96c40a78a2a029a9f9c329211545d60b89174a47f1c4491f4c6b899e31aa941c4c725051eb62a087aca4ef14e493b42298a424fca09ac131026906c60d88228a9fb0b9c1b454fb8dd242c2a7cc4dd0dd2411284fc4ab213d538619c867129c153de19b866f25d153d618a82d129df171481054ed8bde1cc224ec18b031a13f424e50df8cd6437aa71c5e9075a0f6239fc0d10e7d228645087f6a9c32114974cfcf211a1ddc3bc84fd27bd21a619b87f70ffa21a484690a525d21272a6ec2d50e6150fe136943f04d135e61298d78a9b717d411254cba5da532c0ea54c785620b327f4c2b31fd152ee39c875ca9670ce4a594e49863e392236dc87d0db552e60688c0ca71703449c554b38e724ea48ea88ab092e52b685294c8a3ab4ea445580d123a9529e7e0868aa9370ce43388ccf0eee22aca4ad0a5208e4cc42799176a92318cc3ae546189ba42d2a2ec5ad083d) (ReplayFast.packedGroup 6 0x57de26d853906f2004401081130911230646086d5119957d64d286d513754be636a89889da726ac4cb92f913753a167708ed304923a12af9c1970256443a9cbc4e9272d390e721899a9d673acc6e5823f1ddd57c60cf930eabdf3b94785823b1ea94e6606293989fc714dc7f155e5833e19a28bcc54d03551d6e3ad906f22f136fe1bc91a726f636fa7ddc4c51f754f6e228845511be4aac4765243908a4d7a80cd3db2031366e6cd8e8f1d0608e46bd490ba48649ca482c3790022008400e8017120a4e94485515da2ba23ac29785292bc94576290915cabdb06a44b655eba73a155445e84552556232a8aec5230a3a45724c6c93d08a226349558988abd3138c7d055e786f226949d289baabcb0de44d593a5133545761bc80110042007400b8811274a23ca850d0a122b9578e29a95e0abaf1c34aeb55e18e8a576aaefc37900220084089909aa6d313743869368abbb06ac03d55db8a9605bc9245595899e565208dc0110042046c63455d98a623f8aaebc54509c64da2aeac2e71c61510610d9440a55305849544ce78672339a768cd9712fd366e6cd824b047e3b426cdcd9b046a363a77ec7451df9574e3398c44aba314e486d90a706f21622ae7c539214d573619483270cc950ae327942aab97148c80e84a310f1572607183708f271a9415443a7874a0e9c3c955c7a14a53fa6e8cdd106f24e92ae2d4c9092a46f26e8c4dd1ba1570e852907ea6430ca499055c18a9e2a32901c4550cde480aacdc29f2a1549962fd86bea2d722a4413881aa2731d14acd44f789ee45aa77ac2db25452f060b0926483cf079c77a44f7977213dc29a9119140113de5dc95a709ee570429a90f9234e2a2c16d86ff066a2f0458d81070a521d14727913922152f0616d816125464cbc5e055c197724fd45db4d6b8d1e3c9a4fad26f2b3a1b6e2cc86da89ef2ee45d4813b09ee4a9c6b594f906722edc37f940311061ecc4fa82dd16ea56ce19d8329253d27d626b915d13ea1c8a27bc669027613dc9c055b189c656be38685fb05d61cca975c33525d5447e080911eaab30684334551b8e220acc1664fb19f6205ea92dc2e524b54216ad29084aa1744543bb50bb808242ec08a510385b6440aa81c3371bc5532e9158baaa8cb041c9c0c1171be1437686e90429787067c8d944f797862a2a252c4f7094940b627190f90bf24244298872d097640b298dc3332a454a8e1998de2a5131ebc97651e985b6378a816c3d92a2216b49514ff19fe2546a038c4c70702112c1d28070a03705844314fff82c211a481681889f7b11cc98d4ec181860e7a0aec15d06313ade10a93c89c7719e421c4e37825e519271ac70b0bc61cca719c6bf25121af2718c3292ab138be0d183708f6b1ed48a34d578056355a716cec103f63ada714c1a306dd38860d291b29bc70584265950a8b0f14dc2c34dd1a74a1ba429c938123d135c60c193770ecd35ae0d08b189ad306848414d1fa6ee4d6c0e64bc78a52540a5e1c10717612ef65de8451178d2ef65e1844d1779216e30d8764909b167c35986608b63168c90f4419846657121c2c4df214d0146028806e81eb03d411d8e4681eb216c1c28e31109a38d42ca84192b62388431582331ae203d410b82191a3e56bc7168e372b8235ac2d895c281eb38ec2ca83b7039a3fb40e78047007a35a42d28de31a3e103471b8477006a200c3cb8e3b1ba207d471482b901ea38ba6e8cb7b21622dfa1c2c84d083256c4710823305aa0e140e681cf008e00f42d28de31a3e3ef471b8209027e27ca42dce3304a238b22d8c85b1bc6010c2d84385ab6238844268e350b2a10641db81e30c5608ccad78e2d1ad6010c9768e3b2522169471b86a30e3a177c42d8805006a378c1c2808b1a3d00d601a8ffe909b56c471087b98466468a2d8c80507091066ad88e210c5608ccad78d6b0086073411995b11c4218acad78d6b008638b49768e3b0b26374468f81e308321ee42d285b11c6e38d41e186a3070a202c43095c32b66177a1c2c02b07860e146ab847507f2046c00c901a883308ccad88e210c5656bc6b580431ba2347c6f195c11c6a3f7c4268419299557060f182332b62388431595af1ad6010c71692ed1c76164cae0880b101a21843d095c31c6204fc00083c31c6e57162d29290ab87078c10582191c5238dc2dc83c30d461772ae0c027046656c4710862b2b5e35ac02192ed1c76164c7ff83c31c6e16940ea4dd1ab62388431595af1c5a35acae0820d1c5209f406f8dd0ab8308ccadfc03d039956c61208e3c9ae308cc2d792912b5e35aa6b6d5b11ada35a41228d70ab7b00fc93a55bb804a101c6ab55b98afe1bdaadbc79f00dd56d63b1943b0ccd56ce38e8e30ab6356c471c82431ca556c612d82471c65359ead88d69046a359aad8c24b04723882ad7d5af04a6091c71655af9c7208e47224d6b9ad635c411d8d68ab5b069405154d78666535a881c1072205412e39b904a922b05841908523122956ae14d835cab533f5424655a7833e420aa9fd53f02b1569619b92e8ab4713849529258a503139c38682eb2501564eac99282a6b7012c9ad51c1a3821302901d2032531568627c9554a31b132436a86ff2319567e0b090b906ba128c3fb87f9211a1ef48ab8774a5fb14bc19192fcab3b041c23d559b8a7211b475c86e9274a1d94024841324e9)) (q (ReplayFast.packedGroup 6 0x133c8cd893d11ea541c4228fcf03464f324c8c5810afa466c3448dcd132206a44d64dcd8352269a4c8c1a9127a19bc1bc8f6906523d5c21a8de101c23c9c6e68f71080e093c4c89581125d339622a84929997148c068833319c910d666584351299332ead388fc886b23f439f8434998351ac089848e937719e4a93478786f20044010811328d61232237c107238910d647e805d127a44bc237843512f640ac45d8e6d11b641fc422908d0cf2374a21ad12f00ba11bc736893d0b0215f466089bb11ea0c8441f88510ffe40ac46782db2b1a0d6c21a84db13161a4c22882831ee110d647a883f1cda26ec19088cf05b6211c83785210f0e26641f3844d086933062378cc109b60de41bd9083199644d2660c46f1cda01746608e45131139b629c95e0998324f4660805c9c8b0cd48f2446fa25e017438c893d002216042c28021003a15f42ba801708de1bbc7228ed31efa23cc73688109efb1bfc41f8845211a1de633c83350ef13b4e49e805d225e11bc72285850e3215d437785810afa25c44bc8e6d8daa1a4c33c8f7c88df24dc1be846f27e244bc4b4893b00ba1bfca0c893c9c8b161438c85750dde57d470781971cd9383e4bd89a5137623d488188ce9ba71bfc8ff8779066a25e26a9d2f9130110d642887ff108a208c19090972b1a0a0c14084349997038c1ed4997889a45724c9c67923fd25f61e1909292430cd4ab84167a6f2577a02ec16700ba23f2445d3e52bfa580a02ec92100ba222c491d12f12f5222e4ad905700ba25a224fc0d11ba5017602e895b093e20960d491b28a7f06a4915449f80ba248c299892112b624f44b6849f089e112c4ba92ab12d5127e490805d124614c44b884670a36236c0b0893d0a7e14d44bc87390a6625b41f384ff1062222c452882512b6127c4ba92ab12d638849bd84c72b3a22ea24fc66f21d6127c90a492392b6474c02e49219242256c02e893d12461a544c98968924715149e583790022005c89788cf136657a495595b11332262c491808f089601ac8d392d11aa524864ad805d132e332c4a9854527964aacad8897d27ea469c47988cd131224848f389a2999701744ad893d0e720cdcaeb811f23a9265e49e833700ba256caeb811f132e4e2a4e0c54506fa11bc29a9216932f19bc271837906fa0dec3e687d1104e22b49898777093e1ce49a8844f08a64fd44cb8989100e14cc9c383da9327256c2c0857d0e121a34a50497f82c2062a4bed5e909c645b44cb490fa7962312481c0f51c89059e841819f00bb01744a640e78a66067c7e3405d92b6059c02e921b12d101764ad805d02ce039c49e844d0a3e19e448740e781ce24f422a897f2556264a073c0e724362662073c93d1206264c955897d01ce1cfc4b640e7a7362114411908d0cf20cd407393a8920724f439f896d0cde1dc419a8903121f155442291350192549a481c54d0a3613c429095e11da51cfe0ce908282cf01744ad873f1206243c49e899308aa124c0b394a31331243e4ad805d0e7e243c0b394a2921f24f42268903121e124c4d949b181123efa487c93d089a147c48191a50aa924162268492920716042be8909127a240c4e088ff0d1a1134a51890f199619bc4829299108a208c4d849c18b0215f4484893d089a415c3448e0f121d1cfe02e895b127a4aac4bf904b0e7e2704aa48679121d270649e895b00ba4aac4bf904b2a924aac9ca84cd13824d7c422882327d9270624989988e7f490c9ed84cd1382124c39f53dba55655249cac4931315490e9559242a0974aac4bf893d0cd6412c921c90313822402825d2ab209625f4266897f127a16042be873f0ee21a4a39fc9990e121d2c39f5231a7365694422504ba55625fc49e85810afa412c82b8692a09719ac4e0851f07ce4aac918904b12d548c64e088de9037133440d88232485457633c851f07ce4e54ab18773108a12542a8449381a219e419c84930ef5412e0b084329997147c66549b1a462127ca0c405d80ba256a3c3c3790a6e429c82595da8a031d4c8ab405d8f0e44bc4d893cb0afa1604349801d002e0374280837906fa108420f8cfb00b926c649e854d225e45744d893db2bd621147e79605279958260688c54a7b744bc2a689b122ba24f49ed88f50aaa2114b02c67906724ba29e6d29d119d26c63c388fc869f211c3de834e931b0de40088021022626321a7d2c3069e44fa4c6c5372799234e14b89148f0f420c2c0857d11a62634384868d0f0d2636469819d127a16042be8689131a25ecb028974931b0df423793f112d226344d8960588aa383a4c6c969131a4f6c4768e0f8cde3dc24c6c9690e72065c2a6915d2bd60c84423906f0eba18acb0283790845234e90d8379273206740cb854d22ba0df423793f1127a234c4bd88db117625e45d487392bd60c8c42387bd20de1d743158423083e02b429b817b020e25c2469d21b06f24e640ce81970a9a45741be846f27e224f4b0284232bf618ac46995eb108e41bc4c6960712d126360088021022a23344c68bb913460c74083832f1c1d581e19094baabd741fcaf548d38a9a457447993db11a623d4a7f8739063e43d2b02c0e12269580e1bc837d0a661082b00c5810b0a15f42ba8f8aa53b04840b0929cabff06a4987513f8a4644faae5c2dd2b9537860688de0abfb031433055fb86f20df4afcc5370841) (ReplayFast.packedGroup 6 0x12c425383c9293e00fc1f04ebb841a0162757c18f03552bae17386f4870f00fc1e441eb8b2207ac2dc85dc806b11dc1c3803508ae2baa74ccaa9020e3052288cbb70daa2ec21cdc51108da140c922839a9b6b129ca1c4da387060c442304d99846e36d2121c2431b4636241228d989b47096c1238ece8487368c76b82431e09362ea758d8b04723b6a6bfd4eb1ded35d66ba824b04a608e47434d759aea35fc11a8d909aeb08ec1268d749d27390c8c188409cf315bc2b8868a9c87131c882408d89d20234839477d89761df4220470f8e261c3ca154dc59c860e041908a9e9b8737146e18f6508163d9a73bc547096210ec28c4dc59b8a3dbc2038dca9b8b10142068dc483633b7479c8f3f036236ba739c35f20721dda731cc19165a2a944508c1a9c8730641c08bf49c5b002c9b3430d861a4f62711c711200538661df88ce9acf359c7114e0f866e55426f7c39924ce55ea6f0d4ad1155374e29084cf25ce47fa6e6d08f23fd36fe36a94aa90d30cdc4344d7980564eb2019c0331af136b62679078919f00dc467446f898a11ba6cbc52f2c0d14960c2917880e314940384d7d899656726b7c5952a75358612593ae9abb147c7dd41b1848e06c26a9c1a121b9213630b884c9a87132c9374d4187e2439201ac59900691ca6363872898f3148c63c49a78e9a269a03dc75100f51126224805c99ab350c02e40a78a22029a313c26719a902a60548626914714dc4514d33a79e0172672c8710af2401a63ac525272531aea6d9444939711c4a1049c18a56509a4d9c4df24ed06c630881b08d9303143644557899a155a4d3c7111395266e29b94e6932314d498a498f8a7251ca4c2c0470225260610a8058927b1c2c2e093b69217148c485493b820254ba497ca1f020e2aba491c74d247d24169bb95a8919f167493d81ac919b01141d0841b268249d2465c5971efd0e5629b839483e749e479441ed83da07cc74881f11d5d07ce0f581e51e3107b67648ebb03f639da0f3c8cb03ce3a640f681f31d25232e4658e2d03ee07fc75e48cb9ce639c41028e7883cf07940f581e6918b15c4adc48c18b2e4ec245fcdc51ede096475847d1866a3502249c31d06b910d6043923c822b031432a93990d724e7c07540cf8126033c7dc405d927a017421a849311ae058408a87d1107e21147e788bf117a25e245fc93d00ba10d446b81150fa220fc4228fcf225e22fca59897a917f058445ec0d129891f4602e84350926235c08a8161117a22fc3e88979119a0b6c46092a31345230646684d706f2426c08094d68fa3045445e88c1117624f402e843511ae045494e87d1115a51d449148c180ba10d424988d7022a22f4462912f1c1e3a9442182db1181231602e843511ae0c842978493022a22f445f816106f2426c9f381010d9e05fc42187bf103a1edc8f7912f119d22fe0c295dd12e522f64a6805d086a56b408ac05d225e045446b8435127a25346e9896891171ce47db44d38e72127e19c91d4822b124c02e87190b0a15d408a958f0ddd046e39c812121c1045629f837927ce235c249805d127a046c1bc93e70022008408a849f117a354c4c08107035237ba24fc37927ce127c9f584d28aa316042ba888a89a70d3426995ff00220de49f38021022a22fc08395ed1bdd134e1bc93e72bfe263a24fc44b0352398a249c435127a127c4658985118a134c4c288cb093e10d402e893d0b0215f4482919b092624bc32986930d75124e49e805d086a127c4658985120a466c08e8493089a3b444cc955d117d124e29184cf233604740b08551108a0344249937118ea266424d9252920b04744b9896d099e0f9c226935f108a208c068923326e1134e4c288cb093e10d402e893d09a6231646288db233623ac48288f4918b047447144d3823a24ec11993dd02c20de400885750162134c6cb92fb2bee16fc0e888c5089a4d7c6be88470f7a537c1248d9e918b0044010811504664f744b9899b118a0ca40838d611abe09246ae44d389a61134225898289a702c411993dd02c204741bc893709a614e463589a71322266c72188551ade041c0d188c4932302c429683e726be211c3de881729be264420849a78162260c4c0936f1b5a26461288da689a70ca4058852d07ce1d143b5862b0822205c42384d31306133c9af44d389a64d7c4a649859196127c3a8893d0a6a047485b954509ee4f748d088db12da25ac058844b1b7d232e21a805d127a44bc465443387ce113421948cb92d21bfc46b81610d13582428b8778893f127c8cd88cb130a10d224fc8cb0b0215f43448435030a24f400e801701ba34cc24f498581460172465d12f132233944d389c102be373402e89b30a6a10d46f08985265e44644654de1934e017438c93e2932324f402e8435132233946e685810afa1a246f0866f135a23d438c801100424f8ca34898b08a6174cad695df119e04544d281071c3137866f089ad0e324f8c38c94691eee262a6f0c6ff066e4c4c455904701a21dea6e6cce51322017449e85810afa25d44b9912f12f61a2433789750e324f8c4b594691eed33966728dcd225e26ca6e6cce5132244bc49e8455086a25ec66588f499cb264421a805d127a33943b8897511da20fc4228d332b49264621a805d127a26446e68dd319ca23b26e9c4cf02c2541c4228fcf2c11373602e84351322))) (q (q (ReplayFast.packedGroup 6 0x1da73aca1d0642270a738c457273539be06d958295a72b4c2a94dd9a6520fac6ec4e2f81b644d26c6c05d0a8e49220b9c17306520b947174d8597022de422b8b7a847b3a146c6823d1b0936366c68ea285df068c17792408c97192c32893a5219201248c792749bef491c97687669bb3002400980c68b73014c2dc931c9a6f34fc11e8d36995f0c5c28a8caf1fe9375e3a283169bab090c78592231b4d36661be8cae9b2b141428480aa9a97142418b424384863b941278d9483fb07f474e8e97040634ba0fec1fd1a9607dc6a341fd83fa49f26c6ce85046e3a426c2cee1046a3c02688d4311a2251f47854d11a5be08dc74b4cdf86f60df4220805c99633a046588cdf046e09447434cdf9d2a091473e4cb19d024bd412b93fc98f70dec1be8bc500b92f2604f9242978b11045dfd1f72526110a43dc38707b11ed696981d08af715ec349463f850e1622287cc07089a2fea0b9c17325610d8e35d85bb0d7d0a1e29c87410dca1da20b9c7b529f2344487681a906520d8c1718c7b0ca61944325863f0e8a4d544d38173062a0c3c2878515057a0aec15c887b01c603849788b75107a1acc143942d2746181a143c05d24d62ef47758f71050e3b2a43dccaf0b1221ec65886b30b863fec66f883d03da03949788bbd977a2f245e28457177d337e5ba8cdf1b0a36646c68ea69b33375473e82891d1d363611b827b1d0536167378e71046e39d266fd36b25be376c1408f0a996332c4ab98cdf047a2dd46c28f611bb23afa6c2c23d16ea0a1c0f28f2699bf3ba46ec8ed899633ad4744828b1bad21ee657887b088905ce3da853921da0ca41b1874518f618fc32982e308da34440b98230995f0dec221805c82e705cc04f83131b1e0ae46588cae98f71ed429c8aeb86524f4a3dad0ed06520d343da92a70ca61d9c35f92b5256236341598aea8f6b4acc87681a90b7e1ed40ce8329233631ec6c28d9919be298a6ccc19d1b22045c8cd92b1033a0d8c1718d99067227745848107052a38326ccc19d0352444414a8f109b232cb460b955d1429361659b8aaf1836301449780b10e4d337e19c923e98f7422492886510e824ad4a9947b59a2243b40d4832923360d3495893f305aa337c97b92a71b0a2a9c50b8c131bc61ed4058833918f5337e95882e305aa0cec68890ed033a06a48cd80ad01ca337c6c28d871b221ed45534d91867229523dac16102421ed26c3c33919211ed63da958a9b0b43b40ce81a9165d337e08b8cdf14da27a45ad8b0f020e37dc70281f91a39337e5538a17260e05843e487bd2b16304a00dc01b19bd35c66a19055260d346e22b890a9a2335c432983290ece346c6c64d0d9a1a07c40f78d109a1b34341038d8683eb343c6c281f51b41363619d8efc9a374ac4aa182e70a72346a6b8c3292b6635c2121c239046e36da11dc2430476363411c8d989b1b08ec771824f1b2108ee1288253047636326fcc019001a031a6facdf91be9490e01c80c6a2232e244f98b81161244445c2523f9386298c5579111155548ce08b801f246548f62d285ab0d7d43b619d90ec9cff11b4ac340ed81da391a6f9ce7f1be548ce3a1912c9d1713ac71a9049284a547a6f9cdf31d1538e626f92328fbf07348a887de9aef03d471c4d759aea35da919c53923464a24ae74d8b8a72123a6bfcd8b1afd485e9bb90d90e5947be94490a6a01f1c3482082d09d6708d41258d949d3747bc74b4d898c2e1acc8074d779d6635dc12c94f29aef35dc1208d889cff4f5c73f823b1d3537e643f823b1bf147ee2de860683cf171c2de81e6a3df3b6411f8da6a3bf3c9412c8da6a3ab360c74b82391d113b362f190488b5f16bc9484e09841e43626ffd0412ac137f61208e089be74f54766487f9bfe37f41268df2873f01141cf4713a6da09341258dca8c07415c19f860310fe1c4c3c251c585720c3a8dec6cf229146e60b78314972b2e8c2e98b949f0315ec7c051318e8a3b5e29d91308fbf068c03f81528b2714dc26e90a689330cdc8de87030e0a126439c85410a5e058442188a11dae55f43e4906f101e365c307859304a6100c3ef4ed782c23b5a2e8c74b0ba146962749072a2f31bfc26792d509e24402773c2d713b90b2e293873905b61bfc36a82cb25813aa61ae87f70ffa36e684690a52b891fae7f882ce8c7b165487387eb0c79363e118929302e614626bdcdb91b1e3a0c1238d7a9b1f09641208d8e9b7336e4754823f1dcd45762458a8a828b14e40a251558a5e46e2882d3e7210e403287bd155028d3ed67da9282a1d70d947234cbd8d2e32f2873c59500620e0a872c33506662d4a86ec79d2721426e4e7845b13a1198e2b78662994f06e41848ca6a12714dc730507989ba1302528c5372321053e7fa8139029d208627383da8d8b083c9dc441189f613f441084108b7f1b142df84c5099629423a4c7470e9219ec99b506d9e16376c825c27d1d8500560048014a007195406284249fa741b489f4fc7801647ea7dfc7af28653ee61c48d2c9e7f0b9c79f90449dbb3b741694f7f8b4616848534f7d908a541a7bbc1a3025e43da7b3d40f0eb93cfe2d087329e3304ac0cd81929e0b1ccc9db84e303553bde2d593389dbb0ba48044edb9fe20b4276bc3371da74f7c8de4ed186b641ec87387fc9d9f165c7e9863a9d931d8c8ef4ebd8b7616942c443c988da) (ReplayFast.packedGroup 6 0x2cb236fc2db0dbe2d8c6638c9c8dbf2cfc60c46398dbe18e452495a7191a41fc4228823191a037489a94a30192036c335931918fd1b7e31c8a271492569c6468c9b226a036c49f4639942a44bc5e08a272b4e16fc31c8c91226a036c4a146398ea2135c16d86950dfe0cd48d7852d182620fc84b909510a636b48cb8845108e0c7414d87230b1a19d433b908d102e47cc27c873b0dbe21cc436885f0c72177422b9257081e05e44be4bc1944e569c5e08c8f193a037437f94191c5e32025e0c2db0642225460d4b3f866a1ce4190945c928b19448de494184723802485d1ff2622365a2dfcc15182e16fcabf890b1d8216fa485ca270b7e304c06e883f10a21ffc48594bd16fd242e41f884b10ee211484684cf08b60a7c4a2894106662f3c48584a32a2e306ca518b3f0cd651c45f64b5f866e551a59fc4e9068e528c1748087206e0acc34385f720e516fe60a8a15182e289c2df8b3f2312553460d4b3f944e44bcaa682db17812b4e7e792fe948b1fec2519172944f26945ef45bf934a289c52285bf1496325464c912f2a9a32722dfca270a9a16fc4d280dd07f22914569884720de2cfc64986311b2e44bc64d4b3f944e26945228321167e291c4ce899f225e21f464b4b3f81ba15342df83f915a6211c42887ff20de18c46cb912f149a0b6c7714a458a463132513c9a5189e289c5228c991926323459f95a716bd311e84687d0948b26946278a27148a292caa68c94948b26946278a2706421ce45228a47066a5172522d54d148a2cfcad389e6967f0c8475a4a27944e312c6248c470dfe488cad38b3e989f313c8978a4d1922325c64d82db2b4e2f065e08b62a4c7048414f9556989f26948978c4ea4a30fc43144e5b834e0daa4d2ce5b134948fe0d394669e474a1c4494bb1853a3c8a4d2caa5142a26946b4833b24a244bc91f8bfb0a5a0db418d8327165a306c5d88161016206043dd92539f9e0ce4983525183522692924c3ad0d2517c632785f10d7d222e0b0888a9b230cec1b649a5954a1cfc60989a523364acc6c88c1a934b1cfc4d25245a3ca0a0c8ff4bcb8a26145418949a5a25e26945e54d87a0de1ef49e184fd25f92f2e5228b5b02c2323c91f8bfb0676361c646905705ce324439c8fb717960c9c1b44d8782420584647912f1b0d490e14082910d5948fe8f6923f261d49061f58692a47f06a48f6522382c246c28f8d08d28e9361e64886ff0e72361c7ca51ed87f246be06e8c12873f1afc20f839f084944461678eb717a13d9622e92ea926313ac176873102b23adc168488185da1c34a8f45838b06008a3a4c0891261195e37f888086970d2c3a4892681bb2a9432b80dd1d813d863209540989b44bc6248c4b189a313c26786711b9a154a3fec29f066a0d743fb87fd211a4294ac291ac9d8340ac5964ea9865644c261dc3351d5103767b2865701ba2fea5e7c83f108a3f3c0b088bd180d037606e8c3b179d38b618e91ec987744bc60b883f108a3f3c0b08333117a25fc6038c1b0192569433590a8979f0374625912f107e21147e78161189e0ce497494012c1219ac06490a918752f3614b87b08b5b0a6c48a40dda25e2f3c18d816101ba44442d6832b1ec23bf437ad0d3193916b60b08523066621641ae829f052e2f3206ecbcf06360bb438684eb02c206142918bdf1cc60cbc199885906ba4e64062829b06f21bd42fd80870e620894111949d01d616b40e48fdd03b638b406e89cb0ded1bd60c286f51735398e176870d09de04748488bd11d160fb4328853b01de3b0420f4bcfa25e2f3c0c29111235e3d8414f8e629ec33d8464b51af979e44440b08523182a0ccc60d867110b2124c9748bb1108a1554a099262a22305846248c4f067219c497488452a0e125c24a91af03112f3e897908b22222f3c8d2c32118312f3e0b08523066621641ae8297234a2f3c6738bb8a34b13ac32a90ed27321b2406285fb010e3f74136951120e61ae431185c30d2544466278ce7189943b69cc8feb0d9142269bf905599f634427b2c6571cb7396c0cc8b2c9cb752dc19d83390346396a7b0cce7192926ee7ee86c88dbb571c44e4657954a195c50a86dd13763d8489a80db17be44bc4a14f618a9a06ac60c8bdf165a01ec60b49bb8dba195c50a8f61226a036c8c48bdf1287306c49fd07f108a423419a8c1723e2301a36ec657142a26ec7b0921b17be306c19a8943183224fc19086dc9ec3195c7b08a1493771c345fd853b0e8a44bc7b081372bc2420c89a8345290a032406d80e11d9a306c83f8845180e498c4dd4f61a25e306c5ef95991659320e42395068caf1cfc32b8c831b2252da641d057134b306c60c8ce716591bd65868ce71731195e50a8bfb134a0d043a2832902de0c4c15983290e8a14ec862865729fa1bd24d2d07f108a3f3c19d832926aa4fcc3a2919b0a763d845b189a5239e4a740648c8307d6110c854932909620ec47c08e610c8a3fd406184249ec347445964efd86660a7c48a4ecd8ca203bc35f914d07da3b32673c52319cd156e05f855a8c5f18bc9564195897a0652249c2a509253ba619c95469dc70a7cac64eb58ce20a7c8b84ea38bf23a5604491a49d230fc42224e8f8a2e1262744d4c700752e9619a8776972b2e545d24e8781520c32742ca010ca62872741c4571ec903a634080e89d03010ca0a4e7d8182)) (q (ReplayFast.packedGroup 6 0xbb409784ef09d60cd4930829b052e17d408094a902b117d63868f89108e1ef4427817b08d21b3c056890916222c7c39889230bea17ac63f4803845a09b201dc6af08ea152c27793cb00751abe0b5912f02ae3a246148f89108e178426283350a5211d408b8ec1109e11ec2cc9083068a44d407080e301b6358c68e8e130d1e00c420383c11c2a19e46d1417d850a56920b5cc1d02af001c3a8912f0a5227d42758e05053e05ac19a867102fa13147c49261210a2114428831b063a23ec47b88fd11f242343ff8b192a2e1ddc1af87050e061cf416a812f02ae1b6a0bec671066a0a7c2758949129a2cbc0b0891f2aa23ad4ad282d506360c743dd882d10ea2ecc386812f02fa055e080917502ae11f60ac807f010e0394884822b287d05f6294847d02fa11ec36787312262172c5fe84070d5d05ae6118529053e13147c488451f9e0bb4097870d10a21ffc275896312ce2cdc0b08333117a062c93992610926304406580cd024a2eec4019413020205e4602815702b2116c63e403b85da04ac2a584eb032e4fbc01d816b25b5382ead087769c0b40ac4fa49318e1a04bc49849f5a25e38144fa8a17143e19c484289dc93eb38140038751225e14a40838e0b13ea3e241a78845108e42342f08d7d06e60cd433895170eee1c14381873d11ee1b6a4fad12f1c16132c29486711296251c5978121244656944fa4e0b98460d3c59b4e078b8e0b3a702c16f000e1d1489785291c0e381450b84c51f122114428908d0ffe0cd414f86712a2e0d7c93086fb05aa0c6c1a2813729ea3c3a702d12f1c0e11d408b8107066a0a7c1a28e049c0f24bc23a81171c1644d406d829f1c0e11546084e0b853e44d406d868f190e19cc7054ec1820e2862744ca19183a0d3c5984e1f863a2ed26e2c2a124c1367e18e8bb298fb03946cf4ba38a7642ba59fd5691651247619b959e87173a0421184250716482a2e3c4c10b8e552a431c52910c646dc6a146db9f12211c2f084c5109e1b6c23d48c794be328c1a78b728fd711d408b892f1be100ee09584eb0e1a0bb4826803b2be611cc07e87ea8e672cfc83b46498e5e3fe439945a1836e06d410f40078b42138c0038649025e0bb49d581a5121a056c826910f0202309c0338b8717ea3b046014649800e16848978cd509c630bc4638c7d198e192448e8e74923f0cdc24b84950312145ca8b491d866e05842948107099604847cc930705ae1f245d1891d123e17848d8922f21c1192663e83370c9239d251ac08b14691926175831b02c21c342948475020e132c09093070f921f2c3de85e10f6e562c6be8d43028602b41bf86cf00ce511c86689230e6217d4116826d0c9237146014c7d866e05845e390d314b123265e38a1c918f44bc2d095a7000e30bc4f78b6d020e250c067c29f066a416ca37835c800f1684ad384e3225e14a423a8321000e04bc17693ab034a24340ad904d221e019c08088c70662033c70f8b3102c205fc3dd8fcf211a3b4a067c3210a52033c5b78c7d18e20584086d04f2505033e1908529019e05840bf87bd0219231e176812f0e1a3a22067cb59162e3b045a940078642168429484672062150439c8e1f235e058419b88a12afa548c46488c70932229445587bd20de203c823817f1b2e0264307818b0312042408282530806033c0938006a35f569c598505da5ae11f2818d12f0b4240c4897931b143d40c6ad38b3693eb43843828703105a27d270fc7390642416a2d0d12f08ea4174190870d1842387c2758bd1025e220417685a10d9e4af442782cf020224f43a481589c3f0d3482e832124de308470f81ab235e40c45b651afa10a0d3c8d7527793de0b5c58a4e1fa0ba0c841a2913501b6309c3478e1ea4df417492bc321185d48be382870313eb1cf44fa51af8ce2296282ec52920ba46bc19b8bc7193e13148428f8924c247ce42291bd850a127264fc16121a6327c5278b3f108546be82e8c2f18463bf4614507194b63bf452f505da0e214a459b8b2f1662131482e518988ea51944ee507188ea0d148159135022e036c3478e1f143241c46144e1f88ea045c8b98f89108a423470f8107125e1f4450e4e1f9c36387c34f8e0ca2e711d408b8a17184641c608383351c2d41ae33883350e72566a82ec29f066a498282dc671066a566a7b3c32b26053b8e2fe86be9d83175c83543cf8bae0f3a740c65b277d331e18e832109ed326e2f09282993314cc8c84c938b520f72647d05d1af93236294817f1903041c50d4c7f865608b47c8826c989f090c7854c4d84d63a041364c4b84d651b4136481b9426283c40d8a10989330245f7959317f92f3e08389dc978341c4a644b5b85da13bc9e5875e967f1b3c4404803898a14a42a9884b10ee211c2f087bd109e11ec9de86cf0b3200c439887890b961e8c40180b71f1a48ba58dc50903212b4e1998bc69493036c8544a2781b6416a4bec29f1661250e1908b34927f0584083852910e605fc56987ba90e70c84610434f824205848b0834f20fd21b623a81ab27011c8e22d86ac8dbf0a7c3188f668c73305c50a912f144e18e44d28723035616fc36f80a316c60cd45b186ff16b60b6c84b8dad063a172c8cb8b1b0cd6194c35c4723944e18e42df912f0e45217e32785f30d7d214e3a8954509ed1c8e16d86df0ea2551427b831d052e0d843fb8fcf25fe) (q (ReplayFast.packedGroup 6 0xe9e815816b000e44bc1d38f89108e17843de8c2d12b20c844aa8335079630ac18e8bb7063614a423a81171436041c2378d7d2b161b3c1a291311802101c70943a7a05605ac1178f89108e1ef4422908d066a001c646913509fa4ea406d8c0c845f001c8978c2c82d7001c60f411fa37a421208cc67d1d2101c63678d5c800f0464710822f000e05ac08c85ad023e01c48428f890cd6211424e80c909d613bc17688811c6a1b846cc87cf0d7501c608f85ad066e14a423a8949129a1c341768bd111023a2c84885cb0d9e2fbc7318bfd1c8601c44168c091f9e19f41f8877512fd047e2d683a704520cdc17684ef1f1221147e79273023e127484284c509d614a44b0828524c20c6c0ab88810d9e11f483343a789d61c34176887302c2150434a852908ce30844a3894b1086228439c8ea52afa126436786d30db2229445391950e621ef4837880f10262fbc2e585fb02fe52ec3078099098e2e0423b83a68b5b11d42d6870d05da19dc84888811cc6499c5978b3f16523a0c59346778cee2cd233fc0892a2119de190829b18762cba2d6c70d24962c221a9c5cb08ae457a117c11902d6001c89782ed06a6414c11743d985f60bfc166422f86a614a4386888121221b3c59b816118461314117831b21162fdc7dd8c04845f2204367812f09de13ac33f896902023a2c826917502b201d407180e500fe44247fa822f07ea02aa1a9c2ed09d611d4386812f06a61514ad88bd1110255bc2f782cf2a32171a1a9cc2f166e0c841a98c23098a53244288b8906661ffcad543538e1a13ac2fd87310d9e308c4278101069f021ca4e41418e161c1ca15411982320b54003816b225e14a40a093f5069e0d4c4ee8337142e21a48428f8923e60d7a1a9c10702d605041a693f510d90d3e50f874505aa2cdc89386cf0e1a0bac8c783d88283046416a816b225e050450f89dd1d4a28720a0c11905aa05ac897834f2a060464003816b06a60bac4a18b352bd2218c5948b090d9e479c0a08b2686a7046416a816b1286428c597434f85aa4a8c59b4119800e05ac897852908ea0d3408c834f27ea06ac08b870d212228c41a98337261216b436781f31ece122c18e89f31b8a285a2d6c1611462285c5078f891aba211c50887bd0bc225021a9c34d27ea06ac386909108ea045c3a283530d9e453439685ef0732277423a8107167e37aa1a9c9dd020e213c597434f8e8a0d3c386909106a6287c1eccb8907b20b5c6028945224d0d4e3869091069e11d41a689f1162e19dc08382d72bd2045c0d58de6869f0d342fd870d1e0a1faa08cc00702d644bc1a9834f023216b41149599066e1b6a2d6c5ad13de276419089668b5b0d342a681ab0b5a0b5c58445ad820e11d408b8de6823344bc003816b06a60d3c386811909c657a4816872f0d9e16b419b88431ae228723bac0c9088916b629485ad13de278c74989e08b5b350c418889910822d4458a91e716ad04663868119066e16b4381ca5313ee176e14d88a08b5b548c6f182d7173d04661a681ab08ea2d9c4f48b0f0642041c43182d71bce1b3c08c919516964df40358d20869f1c0c2ed8b37118e0d3c4ff83330b591c0e38684e32bd240b4617872f06421b3c33b901b143d19de4f88b1716b2479c5a945db8a522e845b48ca314aa0b5c0b08321020e132c850435382d644bc33b8353066a176c11495990db739d446445db88ea045c0b5834d0a9a06ac4ee816b12863e2442385e10f7a211484680070bf6078c34a8529020e11bc6be91571bda23ec47b8b350b321ddc2db86d30bb50d4e1a6854d035611d408b892f143e379c6f28b3706a6458233bc16b000e56c4597893f142d05ae815816a87973e24422908d0a5213f40ba87770eea19d433b87030db50e9e20183a704060f2a4b3c29b1875254688a877882d72f0c0b5494f9f6a05ea1eccbf723ce2e220a0c1072bd2138c294902d0bf20b5439584bb2a220f64033837f191e050240dc2d71fc907ce175922482d7001c0b5912f0e8a25440f98a170e1a04dc1a291352106521406d80e301c201744a78ecd103619e4509494192821d14294908b229a0c6c367818108f202b41bf842292831d44742865128be28420f9c00702d61d142948475020e132c08b896720ce3e246f886cf108e45347b385e108f60dfc3869135231e036c06980e103e6386c99e8d6512822ef24b3c16b225e001c4a881070e8a1c3409b8345226a420ca4280db01c6038402e8ecd129e302433c8c4892a324bc3a28c230e1a04dc1a291352106521406d80e301c2017476692e1129f17e4273918f07c21af437085c31c6517d60838e1082d744bc0b585f518423e24484c8451046423489a80c901b621d660786af866a19e470587788beb05ac39c85f5142e1314a648845226a423419a80db2752284a2fac16b064214a408384cb0bea53244228847211a1ef42f0906f02f635f46cb80ad06fe10343158739084644d406d833527522fe22fac34522e505ae6178321143e24bc29484cb1846532489a9083108e1ef42f0906f01c2455c0bd8d7d0eba0dfc315840d084630120abc31d06422ee201dc46f25861b3ca6e4007800e4fd435781570a5200ec0b5912f000e30a4176812f09de13ac3a885f506360c74598894f12a2254c5da92a9210a1cf439d86770db611f6080917508fa41322fac529098a) (ReplayFast.packedGroup 6 0x17ec112843504461b8c080810f02224bbc0ee81db0b1205fc01193f91fea08b43dd87bd07ea3f3c42380ab0aa603240b545efa25e308a2dec4dd0dd617bc395458380be1dd40ca8b2f0b06250c19a8733166916b602e854726d1160e8978b3687f7137437594ec832b44bc1a681ab032a0fec2c185ad0452566450e45ad8b06534450f458398461c0c2c18ea518410fee0b083b50d9e0fec29185ad04520cdcacc88691cea0d740be87bb108a0604a8380ad099a28d4078417d82fa12722d6c52302c2534473a8a5f0666245414b8a0b0b5a38ac8e38a3d0866290a2d6c52302c216b442288471f9e1ef40c590f303010fee6118843184106568978943032a2cbc59b83fb13de49dc85143fb8a461ce41fd89d91dce1b6a1fdd0a31dce2c221d3c44b23c5065689783b50d9e2cbc59b8b351286065217cc0890bf21e3433f42cf8eea017c43683fb05f244bc1d38c2711021bac3678bd105da04bc26e8321059e1d24199815902021c8a1d3c1611dfa30bc338891f2b4a3df217cc943225e220436782f916de06545b642f992860b3c17684ef025e1c3426e88970c9219dc4d883a702022262167cbd105da04bc38684dd08da24f42de82d1059e0be4681489791021b3c043949d2502040444b8899819e2dca44bd155108e22942ab87d116a519de4048b28874f148c1d3465982220e521fdcc1d00be21b4897889710e604ec1fd8c9f19450fee897886d00be225c44086cf05da04bc38688730eea210c0b084dd08da0ccc1fd829f190e0d742a3942d0ff2459432c86770c91225e4398b6516ce41ac5b4486d80be001c897886d0a46225c0b08899118639d43f58a58918756646174899845253448384897966a250c44b89eb20d627c244bc94311f623dc43e8b3690db2cbc4368c2124c63072436c873193e29523f5c33329a51dd602f800718262cb43ba8c188e1711a47ff87bd0e151dd6897822918351c8e7ff86590e17125c64146db866a3b4233bc1010869196619091548c8f1b3c395461b88da228c29b849987c6553a23ec70b21920f8c8ee4391889a1b6c98c412d9cc21d3c1f190c90dcd03e61c8848c80bf2f0c02f800708fa03e40964195866a41da096c12d205639d481584990a461374236854b032a1c3409b8345226a13042e380c901b60e8c16882d5066a0d6c76887f709f21ce44118e3b148106562a5870d026e0d1489a82eb1fce036c0ca449990e61374236902b210644d44618a5301a6036c0718739066a416c51f8a4f0cf21264a85829b13ed160e16b8b80876b1c34175902881f304ec003805f08fa1374236854b02de0ed42c1831b0c8e1d1473685390dd23ae49d28d05268e4d243b6804901f20c4c6eb8a290826186c93a8e87219250b2323c321121241fa2c1c47d0b0604b6736812c8b0741fc422908d104611f42a58137068a44d406480db10ea1c3426e846d20fe211c83791850d9e160c2e382d105aa428a2c1c70d09ba11b4175900b1db50ed60b7813b000e017c23e84dd08da152c1da831b063a21cc4a4894d17661d1429c86e91d724e9489885190eda4d1c7e380490cb2191c07c9275219250b41fb43b582de04ec23e854b068a0ed426e846d0e8a14e4374851926922f2c18c815d065634621dad1352106038c06b80d301b6160c1da8c208b071c3409b8345290a152c9b484dd08da0b5416b90cf05a22e041588ff123f2008a1dac739226a036c19a835b0fee42349d48c08832b1374236870d09820bac9409165076904b63748195216204b2287c67922d64ea223ed1ed18260d1489a80db066a143c7af405f80be5794003921b1835017e02f80072436160c23e44879d721ba429c846d0a9605bc3a281950ed21d94195861b0c96121a2c1c7512bce306c096c46d0a723ae49d280490cee043c09581972132152c0b787451cde04b428c858307ed19de75c86e90a721374236854b268e4d2407c870d068a433c16982eb201111f690d805f000e11f460d902b184613742368c790a961c3409b9083068a44d426094850192034c06d80e3074612642e382d105aa301433b8a43089a414436dd2350aa919de83f884510a2208c3ff905119162e5c14d958c893304dc2a5870d09820d142fd82eb219e0b4411282b11fe2400402583dc88fb486c89a80db09310e9e22d8555108e1ef440b906f280e1b3c318875d2986455c1bf889681cf18c4391405f81ce017a0cac54b02de44e202fc00708fa0fe490d83a709ba11b42a5870d026e420c1a291350982065407180d70c1e017c1da85e30d79183e2fc94d88b5b148c83f8553099a28da23ec3f9000e486c1d3816f08da14dc23e84998d1e30a414f8f270ce6304223ec54b01b6289c85485c3294d0f2e30d8660832b036c0ca8a26874f0374648410d8a520432117d399233a26ea08fc5332385001e1d3811f034a1394821822f0796047c0038c2b11420a6c4868b848797001c8158b32874f08bc08f800708ea045c64083a71436569c599950306aa38321d3c007190208bc29483a72a6e286a1d3c11f2b4e001c5994353a8ae0e047a4416b892e061a08fc00702d613141d3822f066a3e2442288491f9e204c08f831d06422edc5998c2b210a1274939866b0ce20324a5c84a11f4a30948548bf30ca630041a986b8823f05ac1178f89108a0cd41d384c5000e14a4930811f1665)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x411c0c587bd02fe00b412980932b2203ccab8810a87f70b9471b43f58b4231aa1f7c52f2af90ed62d395b4837b019c0de43938baa2e52167c717059d0be61998895166d0b3e25d8711240108a641383a683b7376c13e8f0a8157043c8ba4007800e017c0ed86392afe02aa0f3c4d91f41076e8d380aa80fb01f4aba40ab8866076c291805f07de079c09783b509be11b4055849302c20b3c1fa94af0b060be419a886917a61cdc1148539134e0fec18d831d131e255c4ad8f8b176e1f3c2de42cf892610cc0ed852300be0ed405582cf066a21a41c9811d07ea10d4a098e2d12650e4e0ed83ef092610cc11482cf876a02ac02f82cf225e04744db843519110b3e05583b50a6e079c26f846d00be3f8c2d69399018a19541c984252322142c2898515059e32222dec67d045a49422c1c5470e2e1b9a219c1db09260584291805f03ce0ed42c1843318010b3e1a394a30e2a55ac33d82b3059d16b602f912f194a2f5c19988d28b07017c4ab8ccb101211445f9449380be0fbc59944858a5a02c414b9142886b14e432894132322161c0618dd91fe90fee26f870b06b6040416a89b12a7d08a602f8b33045230aa1fac05f18190fbe81581e6872319e41c8407d87de409c1c4810f00f90f9e34194a10e1e1aea1d3c3e7074d0ed602f8007182d0d5e13b8ee483cf017c50d81e700be0d5c0ed959916650d5e0f3912f00be2dc4a688ca083cf017c50d854b225e001c02f863908da05bc89a80c901b6076c83f8845104642340f385390e8a14641f282f9181a19e4aaa877883cf44bc003805f03ce0be4615895512b221f208cc3630d761a4c311874f063102ae08c912f0156076c17c8357063a017c0f38b33176e560433881611802569448f884526b90d5e29187fc85f3017c61640aba05602aa167c12f1dba0b320f3c05f064230aa055c0ab00be076c50d94d100be2cca0edc05f183d046602f8c248157407c02f913501b63094055829f0ce235aa055cc89053e19cc6b540758dd2046202fc00700be01d40558e212bd2138c8d393f5059e1c34ad781db205a1cbc36782f9066e079a17cc9e716c22c3442082d722763f920edc1db16590b3e27193f5234e0b3c8d295af225e29345cd833325fe0a6c16b8356859f469c59641e79086292c5cc8c6d02424c1c16b8f9a83b70b547528c1882bb0f8c0ae8588832b41ac59b4159a7f203aa067c1a50cd102ae03a91a700ea4fd4003805f00ea02ac0678159192a05842a293cb05da13bc3af8c9d234a434a0acc00700ea017c06780ab06663054297832102c20a7c1ae87f9034a1ef48ad904c8157033c5ae8b61064202ac2a28b5a819f46940678161225e0ccc0ac86f5192905660ac8161133e26745238c971d1e45da0acc29f1142554c0908a4c819f2d745b08321225e02ae8358b6280eb01d406780ab09ba14e43748eb9274a436c8a5837900921c3444085bd231e497c9194157a74a1ba41bc811989ba452c29c90db1d72192c3a2912c815701d4067800700be02ac44086e10e1a0bb484884eb1c6a492c2778b2d02c2304c06e92e317da3a2c3e784cd2a0e211c3de945f105e0cac1168c4a81572cb4609912f0155033e03a805f000e0464897815702b2033c0ed912f1d7204046148337032a387c38541db82c21ba426e870d05da1cc427785231d724e9402483790a720d344d3819503b60cdc4348493091648742f586451f3e0c6c3f541db8a463ae40808bbb063a11a43de88470aaa155c22d8bf729f63012067cb3102b23ae48978101166e065458c831d019d05661a6912f035605640ed8a192b3230a20edc70d1d720404374853909ba4d2400f93a506f201247e3813903b603ec291912f08da287c4d3833710d2124c500832b1d523e7c6eb9275271a3e4480585e9232627cc3988ceb19c1076e090916110f20cc49504159966244bc75c801f274a0de40248fc702721ba429c84dd020211b459b89a7019e0c6c18e8f9f163228a47548f91210e464c14f8cc282af307408c8157165e44bc75c810102b2065626e85390dd21c3417687311efe13bc9d283791d72269c1958ea91f3e421c2f48f9082af307475c801f274a0de40248fc702720d340d58b2f225e065475c93a500921ba429c84dd08da269c0ab41959d7204040accc2317660c74152891c82af0de4754832b1f3e49d47c8900b232651e46614119982a304c596912f01ba148c22d8555108a2d7c60d40ab9836566450a407f866a41d203ac05f0eea11b426e82cf032a160c0b0870d025e13bc17685ad07f601fc0558523045205640ed831b02ae22048768b8700ea1b8c601810f022251542198cab03ce303c2c480d50231076e291886904520cdc1ae829702fa2ee43dd926d00e905ae14d8b8682b31c3417683fb025e16b42778087076a17ec112843502d6088c371810f25de0c6c0ee81db285616249fc8802815721cc0558c210bb62e02055c70d05da0fec09785ad09de058404383b50bf6089421a82230dc60404087811125de12140ee81db28564e642c483e3004631e411683f502fe18a43dd866b2b4901fe0ca912f24ae17bc0b5852324ae058419988590cee0d7203ac12f0b5a0bb427784dd209a0be40ac917500fe01d407280e322123fd41158d9501560fbc859467785362e220b5c5230e1a0bb41fd812f0b5a13bc0b08087076a) (ReplayFast.packedGroup 6 0x545c5c14115873e00b408588470f7a01fc4228fcf01e644bc199897f019204bc09382e9000e0a3cad2866b010e12146cc81610312128c25088510ffe212440985e10a46133c0be88bd0cfa49841af831b175e088c08a8733069d121622380eb23561e321a7cbeb17f2520c60342238ca60e7c17485a1005a042c424881d000e133c0558539021a1c0c08081110d9e1c9c38f80ad0b9609b499a8222851f00b41cf812f00fe03cc8978127021621147e7833312fe03240b088510ffe211c3de896912ca22f47168c111776021c07580ad018202f49de8077020245d2093c10b108a3f3c199897f10a21ffc0038125000e042c42295a50cd603240b088510ffe3f3c1ac834d117a19f49658b7d22ba151ca098fa5088e361425584bb0962171c1474125a5962e22079d12f00fe0584016810b108a3f3c199897f0192049407995a50cd60a1445e8c0f1f4a42a478f8bf508ae300a092c02d021621147e7807f066625fc064812502c2211c3de8523073e495c0c08087015a03aa092d12f005a01fc0038333024a03cca58816b0a15049692b86da821b137c1a7407fa25e1b9c016810b108a42340038b370dfe01fca8b8b3080ff1b9c59b80070dfe1b9c47e88f900fe1d14016810b10a21ffc424881d108a4234267833522821de433e957916122cac58c866b0ca616f435c85cb0be6179c38f85890d9e248a03fd12f0dce2cd401680071c8a2cda016c39f000e0d64016812f1292253416a867f0e6e1d3c092833702c21bfc3b8874500fe0c6c18e83551766043460e931f19ee2ff433d8c09235a19c445488ab1e4e21dc8238e7928e225fc5f780c909d247ac8c38e9507e2388a086c35900fe0c745d98949129a1d3c0b080070dfe194c093952d18261a24604941317fa1ccca2c8bef07023c4c78a840b10aa16346ce407f86b2001c37f810d00fe3072086c33702c2001c37f8359021a2ecc3448297090a30248b8934321be2ff2086c08706b225244a6874f02c2001c37f832b0ca6049c60986891812504c5fe873317de5164086838102023d147a391750f1a102c8688e7d1b61049e329832b0e8a25244a68689181216f4093402d873e19fc39b8125005a0d64174831d17661d3c3a28949129a0c6c0b080070dfe1a246718c09183a504c3298bfd0b7a049ca968c130e662fbca2c83811e6e3cd420588551b56163608080bd018245d403b4127825e1d1423684df134e263c2c18588824b1cdc33f839f000e0d643a4802d0e9e0c6c1a6831d09162e0409285392a5a0cdc0b086ff0e5e486434486e90b96302474a8bee824b2e048ed8c1d0ca61d143a4876d0d9e1cbc5a6402d866e058400386ff06b241ec1ad940b1c9e4c14278873d0e761fdc3fc8497024a049cad294010f7a446c2db81810b1a00b4049894b128e1e423a7c0f306b230823a4c2d917011cde1ac86e7165d1cce174923b292d1cbe14d8b808e4702241f0470f9216001a381c32b0ca63e7a37ac05d01b63662375d27504e11b9e815839e8db7001c29184cf0cee498233fd12f06b2308a33ec3351c59196639c9490873f0d641a6839f0356001c05189dc873f1b9c1cf913501b6042c422908d000e1bfc3bc8a12873f285c1acc00700be0d348d3867d2b5a18e477a867d000e0d6437a839f02c21964663867e8cb3476c37f8771069a56b44f99517053e19c434488a9142621dca098a1128e21964507467f873e19f475a86f4873f1bac66383590ea213dc8d3805f000e0d3433e85352b5a18e436d83370cfe1dc40b08a19216e0e7c2428a10873f1d14328914d264a2bb41cf836324811bae8d3805f000e0d3433e83592b5a18e436d83370cfe551450c46db8db6331c37586f5800e0d3433e95ad0dcd1bae8d3805f000e0d3433e95ad15a618e2373d12f143d1b6e1ac9545234e017c003834d0cfa56b431c912f1dea296a33ec3590a6a446436d86e70cfa001caa689dc8cfb55fc33e86e706b242dc593467d8cfa1b9c598467da34e017c31c86e706b21d44aa284f7198e19f437580b1179e253a375c6e7165119f61ac8745234e017c31c86e7229a2774367867c8dd3176414d8b4e8dcf45641ac46dba25e0d648ac8b368cfb14a4373800686b319f41ac80f3000e0d34ad68337234e017c31c867f1439157626486d520b90d661ac95a7166901fea8b903900fd0d6633e86db034a13941908007234e1574284890d06b23c641989571237e22b43ff9059121a2dfa1acc321000e2484586833505b20a6c1ac91be8db70c8400391a700be248431c467fa3d2001a33ec0070cfa1ba433f467d8cfe1b6c33e912f000e3bd452f46db8cfe19f489786db000e1ba61a695ac8cff44bc33f917b166d19fe33e95a70cfd1b9e08382db20be128c88546db886a287a33fc9f1086a2dca33ed1a700be55fc31c422984521f3233dc3372626488445584a1208e062232cc08b143e0cdca8b86891156284c823924d1f4d192e96783148c8b094c3c945efa07a2cca2f5c585139517a666f90d68bb7162c65e45ad8e1a3cfa2a1d1511209142e84a8006893710348734493abd240b221ad103000d10ce2948d7c884b00ac6b744038b2235821f7c9a5156d062e26f8658814f142c053410b907e001a02fc71900bd03ce19087390a5e001c19b91bf114a41bc3ae83ef0a86058437f8f950936203c20188a11156)) (q (ReplayFast.packedGroup 6 0x308c610855d20ba307c367833b05ce403c3968dff1c120bfc6fd8e01046a38321acc233065e2694083813b022e06a46f8435381e608cc197802d06a6308c6108367165e0e7c26e835920890e7e6108739165e0584090835086cf08cc39f832e86a708ccac7832e86a345f460f434f94520f2a040c2331d2e369c0408e9a865b07bc73d410b85ca0d9a016c02d02160c0450b4047ab7e0734023815286030cec1728e28821700b4085412787d6540473041258672334cb04402d824e03cc092802d0a6a4de419495ff2b1e28444d290f906a6283a016c02d247e05841a88a1d0e7257a47db8a10805b0c049bc89dd065200b2180d23f2b1e0c04ac489dc86030c0419689a52456287450d8a11141e27048c18dbe865b4c3c180c1a113b9049618081251c420462092c0f3024a04620cdcbdb07022f62092c125065a08cc003832f23961bcc0cd8e54865b19a40cdc19b0311049e0938c2280fb062c03e4127824e48fc50f41a7a5de3a9a079c0f3034e0cb45dd8bb3073e0d3c5db439f800e2ea495c86cf2036563c4d2434f82c22ecc89484f6865b0cb419380f3069e0ce418ac315255d0d66367811524a6224a1a7c32d034e308cac7832705150d1e9a4934702665582196c0f3034e001c0938be1000e469c5ef82fd86722f1a0d3c1a717660bf407981a706760e7c6114315a85e3d0a17ec10b034f03cc0d3875109ee0bf4196937906763d0c19c8a1e85fb1d4427b85350a8a0bf4271870d023204bc27782ed11024f2c370832b2a8633fc8b28f9085fb0bf408c41a781e60c041a7835909ca069c18a907d068d0c560d390bf134a14a418a8bb929961444263905d020231a21acc30106b2563c4d284e30352201c915870d1422283c6f79300873f0c9c19c8f4286b30c041a8ca1d1436563c4d286d50672017a1a7c0f30602287c18a8bba868f0bcc18ec12f0e1a496cab79110862b069c1938e568603001c5068e2105fb001c149d5ad17c9056617e8301059903ce0798159062a0c74149432184ee376a18ec75109ee0cb4ac7828b82760a2a18ac00717c20be6ad38b2483af19c433c8c3e82b303cc0ac81d705271cfc597428f87c6192a111c101020e51844d241d78276088c0eb81a92b1e46244d2428b934a045c2fa422b864e4aba0ebc13b034241f40eb42278ce219e4605422384462ccc59a8b370a5e563c4d281070ab9088e0d0813b2ab2075ea3289a482b30564085800717862c920acc0f3000e06240ac8be08313001c5924159800e04ecaf286392396218c5f34127800e2fa2092c007222e2c9208cc007141903ce00380f3175204645028199163904660798007175204640cc8b188233001c5d48d6913b50456297903281e703cc50b810b03322cba085c00717c103ce00380f322f62c9419d82e5064e396a079c007141a35a44ee40a9a882353a02fc52f220d00b60d08e56800f017c003834d06b200b409d81850356028a040c14904b23c9202fd12f0102042c42887ff00be02a459b867d163102a60858845211a208c02f91350192036c054831d000e00b416d810b10a21ffc02f88451046423489a80c901b6565c054cbbb0d5e2eba040d12f06b22cbc040805f06b2001c89a80db1766308c60482970dfe0cd44a8408180be0d646cf4077827250b202fd12f06b200b409d834d00be06ac00380a300ee25f47234077800e02041a68359005a04ec02f81ab014601dc16d865300fe2cdc37f8dad232e172c963408186b200b409d834d00be06ac00380a3165d01fe1998335166d0196040806502b1017e03b854b005a04ec02f832b0e8a0d140b791352b020c5406d80a91cfe18e408b81071c2238341a88e1680ef01dc03f80f3005a042c4228fcf25fe2cd2079c07700fe042c422908d104644bc89a80c901b603cc43a925681e7001c01682db212e0cd4617407f80ee01fc003802d05b6042c42887ff2b1a2114846912f248a0a7c614407fa25e01fc03b802d11862cd40858845211a208c89a80c901b621d4617407f80ee01fc016813b00be10d431c800705b60c8484b810b10a21ffcac68845104611b419882f912d2259433b854b02de44d4140828301b6217c6089319180a195429b811906c61aec7e090d480ff001c016810b10922074423906f108a423437f870f0b964ffa03bc35910e600b400382db184244bc44a8c22805b01fc199839f024a0ba403b8347206e0acca51866b03760454079807f02c200b4085884b10ee21443ff88450fc63f3c00388bd1c5a06245d7892b176a1a1414f84f5024e4a2c5d5418985d204bc1a3871505a207740eb903705660ac47f394a30cd606ec1958189053e254c60593f91f221a1c0e58270831333c41498227122e0dec4a9939709ea24e2093cbb5117a13d45d78e95175501de092811500fe00b408588451f9e0ccc4bf80c908920e7c17480870b4200b408588451f9e01fc4bf80c902c2062425184a100be045407988510ffe212440988470bc2423400388bd1c5a049cad2817d235a19ac145850b176a302c7d28ed92b022fc41158bff290616fc055810d022201da093c02d022a03cc6148bbb053e5604602845b1e3d049608a807f005a042c425887710a21ffc422908d000e0e7c09381250a920d1ca5187150cd60ccc09792cb1706427414f82d519e213d416885c709d22de2093c6ff2596) (ReplayFast.packedGroup 6 0x3d4c76185e500b1074e7a78f550d7e10149c78f4880b70f9c01c8f0b009e00cc47488eb1a9e016c0e985fd25f61af41d085a9008a233430b83ad075e16241f18ff5050e199c13193f9056a0c5a0e9ca810c4e07e4753405b9a9e0f9c01c8f4f1e16013c0198ad51eaa3b8c35f840515023d240fc804507aa0f440e98ea680730f9c027803311d22b544758ac7086a037c01c8f4f27ee03a41fe92751e920efc7a9859f0d660f8c22385e900b637e4131942b056a32ba1fecf4f1eaa1afc20283fc88c716a490f44359a9e013c0198ac71e9e10261e283c11ea60ff62d88f4887cf3d3c0198af51e16013c35286a70d3e3d547a98f570b3e48b413182c59dca09dc132cddb012b038472b404f80662b546db804f012a022c5408f0b1e9e101c7a4938f1ea607ec7f58ea6812b013c6db803315aa09940758095152a1b0c62740959e9e102c7aa8f0b1a9e009467e8d010466194c57c8095058a0984772827904e63d5c8978fc91d850b167858d4f1d4e07e454085fd0d7a08848978fc8812b10241fe840b0d2a0edc47488eb085647d42318afb10561ce41b387a5112602cc04a87f484cb00cc57a8f0b1b6e2b547a7840b080e1a9c34f8f551e923d4c7ab85a9274e36248cd829f1571013e6db803315aa013c0868f4e84b30a147ab410d8816101c7aa95bd1e91013e0198ac71a9e013c54a937f1fbe3d241e08f4e809f00cc0278ad51b6e19dc3278d4f1e162b1c47488eb1e9e03ac0788435080e4fdc06d8f4907ce29b47ef908715f63a9c19c81f91e862a0419d810d0355013e0198ac715aa2bd422c8f4e8067099491582c501c23c2c6ed835704ca48ac16280e51a9e469cabf804f2176384401380e11bb63c2c1db809f2182031c753804503f23d2402880330f35013e132922b058a03847d682591b32376c0728d4f1e1643e428385091a0a4a547a791a70be203047f98f4925f60f7433d804f18990b16132922b03520edc12c8f4f234e1a546db82c50116038c3428f0b1bb611945598a7b012620ac15087a501710b1613290f90a12141c12c82c51e1603ac33f86c3814a4cf2344c59f0ccd0b166db8d4f004a099487c8505252a0edc12c8f4f234e1a5411985f101d60b147a4840708ca02ec3d2882a858b138491c8ff304e2342458592591b1241ca132c2651a9e10bc162467b84c61b0c2028f54858b469c1328d4f23c23d247a78db70cf62b041df8f53058a2a3c66b937e858b09648d382651a9e47847a48f4f1b6e19ec56083bf1ea600c4785823301761e9c3eb82c51dca09b413c86b31ead0b161198f0b054e1acc1308f571d4e0a1413f81ad1bb63b0c0f1953c854f510413842659e9e469c1328db7249e3d241e08a9e809f3d3c1e082330182193c13182671dca3a9c0fc827719a2376c027805301c23fd413c8ec3221a3d5c2e29345058a3f12132c2591e9e469c344867b15820f141e08f531e9217cc1cc42599e16096413290f92456022c29881a901ca3d3c6db868515ae2acc1538a7a84cb09641328db7085f039472b42659e163d3c33d86e715ae3d54353869f1ea61b847ab42599e161b6c27090f9245645b42988f4f04ca096407080c11bb63eb447283ad06ae098c65c8f551eae1a94134c42f15c509667a78f0b1b6e1b9c7aa86e904b208b413446e98cbe55dc64946e788161a9456b46db9a9e1b6c6db8f0b234e3d3c9278f4907822b24353869f0d4a3d4c7ab8f550dc3167c2dd947b0c2e4fd432f46db815a3c2c078867b03522b5c14f8ab28d872b440688a688d1355fc33d8ac1139201ac53d4687847e3b92342c67d080e3d541c38f488cff3b949a2831704e60b147614677815a3d54138840d0ced19f62058f4e8cf7469c21a8f4e8cef3f7c7a4464b81ca4dfa21ac40b080e10d2288c511139918de13f8ec28c6b54d47a944c78ce2131a2facc6318ce116463945bd8146274a2c6c2791dc915fe542918d150d15ce56d918d15b114464e989d7231a2752054c1f103ca07bc7a980a91d4d142e5348a67070229aa277ca6f14e2174c53344c7960219cc574448595ba0e04567444981123e5a132c66504ca3d5221acf55293e3d221b3c52b29750a2e33889d684cb099454b8ad70c6e2bfa132c26509ee18d456d42658c6649fa12cd38d0b563b949d3823f84f23d5a0d3c5730afe1982079cfd504ca108a016cdf510fe08d46fe401f8a5e530200ac00701e608cc016813b06a60d643a88d0319fe08fc08b8fc7002a007c23a8539234e2f844a681a7217a01041fc855b1bee03ec07e8ea71e562bac20d90051e921d8401b86c31eb108fe1ac8353005a3844083823f234e308c7088107047e469c0038be102e6307475c8c1f0dfe395c0ce9223165d08fe003828b17bd069e1198db7047e08cc7aa876704b2069a11fd4511d4e08fc1b343cb81ea394a1cfc33916750d661a9802d01e60f2c145958f1e164cfc1a980f3079600b4145958f1e160d6426e823305ce56bc2d68f2f1702073c0fb8ea686b30f2c01683530516563c611839f033a0d641b643cb86a600b409d800717c2469c08b85f517bd0d9e0a48ee486b3001c19e8be086a700b409d800706a60ca45f08535234e045c5ef84cb0a52041cad38b2521f205840908bd902fe1efc3db8831028610cc1e08e1a86a700b409d80f304660cbc1a989a5022e132c294810706b2))) (q (q (ReplayFast.packedGroup 6 0x376a0dfcea71e16055435f8f551e9e1a9412681bf038209ac54b41c18b8a188c897868a837f00e47858f4f0d4a02ce06f80b282ab3d547858f4f0d4a3a9c0288ec30122001478583f903ca09342cb81c1049a165c3e987db0f2e1e5431d827b0ad63d0c184886b1e5502ce7ab8f4f000a376c854826880a33adc01ccf0b000a0fe46a78051007202cc1198f4f021a36dc121861d02aa3d4c10383c5037e401c6ed41bf804a024ca959229016905566a780051e16014401c80b304663d3c086824302aa3b0c13f8f5723ee10d20aac61d0b56083c3da410d87f2106c3138f4903c600ac1e0810d1ea61a9c6ab858f1af216e44058ec310c2082c2ef8f2f2aca04fc9778e10821b00ac0f1820f1d86014c03787990f361f744028565070502ce01c80511a9e3c2c00283f91e9e02cc6db802501761e9c3d4885d0f3a1fa40aa810d1ea6081c1e286a70bbe0aa49c883d500020b6c0298ddb1e5e3b0c10593b8821b014478583af007200140288f0b01660554359826123ee04320aacf0b1eae1634130950d01d502ce6a78f4f000a106c13386271e920f0405983dd151902ce1078ec304fe02cc7ab403980a2353c785800507f23d5401c8db7004a094c05d87a70f5621743ca8f4f08461a942b381551ea6162c1038cda82ab36dc1298025000a0fe405d87ab0f2a1e9c3c78f4f0d4a159c0aa8ec303de06ba0aac20f1fd504366ed904b0b7616948cf820f1f56181201ccf5500a23c2c01c82332bde408c7ab91a31e9216546a7800507f204347a982072a6a355c443809a821b32dc107863680733d547858f4f0d4a00e454b86bb0d7e01447858cb7041e3b0c059d023012309cc77240519a9e3c2c00283f91d4e00a40fc809100a236dc9bf80bb278a1e9a028cf0b1d4e07e401483f908363d3c7a4859d0782233c1c182331a2220343d080510ced02466a78f0b1d4e07e4014800507f23d5412688cb0fb21ea404880bb1b6d024600283f91e163d547538597049a353c01481f911961f6c3ca95391eae3d3c352863b0c223b94062902281171b0c7724039818a001600282c5012216ac01e80390166022c0e840b3812200141628f0b04c20f9c772403982aa36dc7a780391ea602440028fdf021a3d241df8ac080b707441068636807302447858005058a4dcc66b938f1dca08cc1338f491b6e3d3c01c83b7047e016a048cf0b000a0b1467f8d031d4e3d3c0aa8db726fe00bc0df8f4906f24e3c2d483872b7a00fc7a984db076e0f4c2c886a7080607ec99387d90fb63d5c3d488390c2e02cc0f585dd01223b0c2da81b70b121c44a2641bf9d4e00bc20380bb0f4e1f5c0e341559e16001406f8ddb058a33ec1ab40339bb6038c72b40059a9e0b140198f0b037e07146db8f4f0c7e05547a983dd040e1a9c1bc923909b641cc1f083ad000a10241fe861d0485001631f83b7004a0b142d581b50066153411982610816001477287a70fd209e43ce82a91eae00041a6861702761a343498e57069606aa0aac1c5058a3c2c075828702aa543412141559e9e3c2c1628287202e3d5c34f8d4f037e07146db863f062e2a5c0aa8f48850f353c0df81c51b6e3d3c31f8f0b058a16ac0da8261062e3b947a48379247209e47ab86b30b764e9c1438f908c7f3f7c7a4840707822b02217c7351c21102e11982610166025c77244098b5606d431f866687fb2a3c2268a90838b3c2c0df90c11dca0b141338043111e0c820dfcf0b1a9e3a9c0fc81c5076e06fc6db937f000a1f649da41bf9a9e071478582c520aa0edc75381f9005206fc3ec879f07f907166a78f0b1d4e07e47a784091b6e4dfc07581c51ea60f1420180050fb107169bf8db71e163a9c0fc8029038a00143ec81be838b0b142cf81f9005200cc22b845108ba0f0447088e314f602ec5478ad115ae3d243d387a90c86194c06d85e70bf6421c3eb87e921fe2b6c5348ad91c2207141548add0a42418a204cf4f1a9e3c2c75381f9058a102453c840b0442089467d867e88173d3c6a7840900662b0422d8ac91e160b143598f5720aa0b1433d8a8c858b0b146db8f551e16094c7a7840b0dce2a3c35f8271288210ba21ac27d1bb510be1628db71eaa3c2c1298f4f08162a3c13886e70d7e169435d8d4f01d6009436280bb1d861e9c0f78fd714f610940e485fd073a3d22162c42f1e1610d486082c4886b353c7858f551d4e00a40fc824d11821f643cf8435076e0ff2361c2731d851a5e9c1935c8d0b185c35e467f9dca09d415f8f428cf7098c2c64677aa1a376a2cdc2c3098111962b781e0886b3d3c20483fd80a2099204dc69701350f9e13c8f5704ef09dc1398ddb1d8608349dc4005804a00121eac0251ffa48a402840058f521e7c059800500dd00e67858db71e9e0f541198c4f19ae4e347a986bd007247dc0498dda87ab0f542c78f5326e60ebe1d78ee487ab00c4203928501750c5e1db83171eaa0dfc1ee83af1dca4e342fe9384875f09cc76182770b82083c4388dda862f00c4129840d09363f6405d423f8062043418b87a71fae08fc7a9858f077e0e0a11fc6b326e61a1a0e3cea70b3a00c40e3405b812e00e47a9805b047d0c5e08680ba83a70834903405b8b76086c8c04039877e00e2027c0bb1fb6166a01cc4070b1e4eca019c03315aa013c78583e70072016c0458a8103a6189c75381fb03ca) (ReplayFast.packedGroup 6 0x3d4c2c58f0b0d4608346a7820b03c600140038f5701160dc41428ddb01c236dc12982a91e9e1f9c1e2885d0135022e02c802700c6083c7a98f550d6e3c2c35181ae80c7009c054805900c6009c02c80a90116070478540fb850a3c2a045c08b00c7171475d823f00c5022e7858005000e3d546818cff1eae1a6c0458b9302aa3d4c14182051e860afc797408b9e163d5c35b953d050a376a02cc0a9004e016404581c50b8a03ec810833f253d03ee07d8ea6838b3c2c04581c19eae0a0c18a408b80b23a9c05480270116070407dcf551e1609342cb869503c21afa045c005000e3a9c7aa8f0b049a2ea41388f57050a099202ccea71eaa3c2c12685970152009c02c8f57011603ec5ba827105060a147a18ddb01c20afc1b840fb81163d5475385971e16093402c8f570c1a1a6c0fb81f903f63cbc6a78f530b820b9c1eb8f49006e3d3c2028ece81173a9c7aa85971e1609340458059800a001c2e281c100b21a546a781f9050d022e7aa8f0b000a001c7ab869b01161aec5c9408b9e1607e40fd808a815302a47aa82031e1502a67728005000e3d5401380fb0152078c0e2820d04163c2caf78d4f06e207c46ed80e11b6e025c01282a90fca1e9433e80b6838b02a407d80271d4e071410a8211255d071600280071dca078c7aa82410b2e0714785421585c608920f0c1e3000a001c0e2c215050e353a0aac5a500b503ee00280072bde2ea40f8826504d902a677280271e1602a49dc832081531a1c785408b9ea64f246a7406d8b824dd202bc0571e063bcc1048d3e80c74ee4075405b8b824f1c031826680a31714a9040398ade15c467681e0804f009c0f18f551d8601b4785808b00a236dc07d8f530b161a8c13e8ddb0152016c01c40fb9eaa3c2c6db8253000a001c0f1827d1bb602a410d82191a9e0da413f8f570b76188c19f90210d261a542fe82a91e9e05543f38f491fae0f0424d40a99e1609c405440519e163b0c028827d1bb603ec7858ec3038a0882028cf0b1eaa080c0284091846608c2028cf0b03c609f46ed80511d4e02446a7821d2b91014610c80508117022c785406d800a001c7aa806d1ea63c2c35186bf17c500e601c8d4e84071a947a741f186ae3c2a0d7c005000e2f8a07dc25f015347dc153406d800a001c7aa802703c63c2c0548db700da1f9c3228f4e80db00140038f0b1d863d540548db704a6009c0f18ba904e2086c6a7827f1eae16ec012805304323cbca2381c903961e74036813b027e395c70881ab01f6044c075818f004203f48b140a99e163b0c13e82648123165c1268005000e0a1a02dc2172b91013e1c48fcc8067133468d40279d86009c7a9804f00663c2a027cf0b03e23d54351858b1a9e016c048804f1b6e00e601280390b71013e0f8804e81233c2c7aa82332bde094c6db928d1969016e6a78f550b163c2c3518316804f3b0c0138d4f2882009c6a78f551e160b140548b75038a09c2013c05b000a3c2c7aa81af004e3d3a027c09116e9009e02980a9058a001c3528b9d04fe0aa47ab87e704061e7402783b700de00040138fb120fd06be7aa8f0b058a02a475381af11820edc3ec880b04fe3d5c7f785a31e9210947a742a784fe3d5a0d7c0531eaa3a9c01488c12b6e1f6202dc05b0d7e3c2c7aa8005000e0b140548b75035e353c15381c51e1506be2fc80a9058a1a547a782a90fce1f943eb878f1fae20ec46084251d4e3d247ef83f90ace06ba02dc05b0d7d0c5e00280071d4e0934143c0290fc1016e7858f55000a001c143805b1a9e09f46ed8f551e160b14a208b7501be09c202dc2c516ea1a54029827f1eae0aa43f387d711823a9c02d804f1b6e024612f8090858b08cc129824d1b6e32dc753428781523c2a13bc1cf039a15c4969426989ce5444839924884cf018474642038b4a3fba0f5d09f0bfd074e0048464838f11b483c41bf8e824ad467a408f8026002c04741559fbe29447ee40bb8dc640a205cc5371efd02ce2a591c080b716ec2d28606800702e400180ba80af015c6a682031e59015e10382051a9101460708370809f0edc86e4039878a3d3a002cf0b000a0144027803900ae16ac01e826123ee055202bc2771dc9001602790891d4e3c2c02b8f5303f63d3c027800507f2071a02bcea7009e014430b80050b761acc02b823326fe344442691f7082a10740dc87450d1a1da47d584431f260dec82440579e1600e4028805b1d860244028804f00723c2c00283f919f636dc01780bb0f4e1f5c02b8ddb2096016e2dd898080af06e467f8d0300ae02cc6c48ec30e9607940d68f4906f200fc7fa841280a3013c01c8f0b1eae01441199089007a16ac02d40519e163d5c2c68f5700a206fc35e804f1e9e3c2c34f8261152d01467a7804f1e1600141fc8ea700a23d4c0fd81c7838e36dc20d8e191e91014678581d31bb6014482541d39e163d5c31b80b3007105560e88ddb041a412a059c2152a79013e01c8f0b000a0fe47aa815503d63d4c7a780b31b6e094c0278f5703a63b0c019c27d0065013e2c585db009e21bc00187a9017102ce78581550072099c7aa81eb0d7e3c2c7a986a3016600e2133c1d31d8609cc772823f84be408a0f5c155037f510401c40359fae00d20aacf551e1600141fc8ea7049a05547a981bf1b6e071e0178fb3080506fe7858039037e3b0c0e2c27d01be)) (q (ReplayFast.packedGroup 6 0x469c037405b905a36fa014d12f0052209402d4095a4ce3f2c396405b84b2016a046cfcb293e1afa02dc02927ea2abc54e957f0636023402d81e3012a06544e88eb51379065610c81c103de065204ac029065e0c6c02d95b1234e02544e18aad0e7229dc16b8a63153e0cdc035821c812b00a438684e3011a17e42f886bf0e561af437b92c90c8615ea02dcbc3005309645558029065200a4ac7805b0052023418d8aaf0a7e0a0c556405b9ad200a618d95a7005214d488c8aaf153a1bfc1328a63281604844e140298636569c12091a7005207e402d40298052028c0f54029834a00a404a424184ce0902141c34d07de1b5426480fb2066224c44e908d106a11e4a3a850a80b7271455f805b07dd099ead682668483090455e427b800e2aaa132c007122102362999119011a4c3c0d48119138602367d084e3261e067c0d491a706360234132827904f6001c2948107168a219419890f10672317213dcfa109c62aaa132c2650a9a0c6c897835284cb02343a8930f033e06a4ac084f7153a1d148978a6304ca1b3c8a68aaf03820a94a044265a8a62aba046cfa109c64c3c0cf81a9234e0c6c04682791556001c8e5901b1689023698781a91f42138c0cf91a7063602348978029805218e4552402980522abc1658a9c811b0994897808c84f318e457742739606001c62d4267968e001c53942658c722bc2046c08d00b6317a12fcb350aba2cda12cc54d04870c6c00a40fb8a4e03ea120c08d13a908fe0038aa4843b20041ad8a4520f508660038aac842f2ce40038a66842b0ce4534420d893e2ad2105c55b0845081694d843283af075cae941fb88da0d3a0fcd5ad14c901dea11807683ef40eca0b41f18c660a9472490b909e6431a0f7c121053e14ac19986df09fa42e20f5c00714c5078e0038aa083c318c41b341db800e2aba0e0c0071551055615a8318829724ec0bf405b82961ce404d805b020e224c8f88a6482972af417e8b4682630494512410da3160a5ca0740fb8a562fea04dc4c90daa149c82e4095800e270a046c2db000e2c1c5398121290101be31c83ee80b7149ca3b405389ae0b6c09090f680531b544314027960a19e45724025959601ac4e9400580523c2c0008d4f000a001c01280271d864ee47ab80531ea6081c34e8b9280a7009401480272a7a3b0a013c0291e1600046a78005000e07bc5c980271ea61a9c7a740278002001400380291a9e3c2c0f7891917222e4c48d8025004e167c7a7827f08b611547ab8b8d171e185c2dd8f4107d616240aa90c904e6362420b81311dc900a601281e31e16353c0028007004e3d3c0148f530d4e076c0298f4f1e1600a47a986a703c6353c002800700b6082c7538d110135016e0148f4f1e163d4c3538001000a001c6a783c518620f741bf8c51004a009c0f581c100b630fc2268c3908360e2412185bf175211ac32e8c5880b73d3c7858f530d4e001400383c51862036c0468b430a4a395a029c02700523d3c7858f530d4e000400280071a9e0f1461883dd0b520094761822104fe3d5c0868ba904e6098477240299e9e00940f18f0b000a001c013859f005206dc2e0820f00a61874a868233225e07847ab8cdf0d3e162415486c105661f9c6548f2a80a700040028007012a55b2014c0270b3e3d3c0128f0b0002353c00280071a0633fc761827f1eae16ec0868ba904e63b941308cb9043e10fc21e8d8904f63d0c3be8e5702963aba012cddb004e07c467d80ea80030004029802900b6376c9dc953d0d7900060008f5701f6078c02986951e16353c0028007004e01bc0fc8f52800303ec0f180530d2a3c2c6a78005000e009c3598f4f1ea60b8c1e28f2f044a0dc40fb80e11dca36dc1218025012e0aa43f387e510ba3f5c3ce87a50bbe56ec00080b72aca3d2409f83f9085d03ee6ed805b9e160a0418a40539e1600a46a7800500a63d4c10380fb00b603249dc81fb1eae1a745ce819d03462c444fc8203824213448e440fb8052016c6a780531ea63c2c01380fb1eae1a741038005000e07e613c8ee503b754340fb823301363a9a07dc2e303f20da202dcf0b1bb609647858ddb0052009c30b85c50502080c345405380521704029805b10e201be0148213255d016e7ab80fb1bb5014e6818cff004e014c1098369067e3622029c59f00b500a67618f0b054e3b0c6a780291e1601bc7a981ef0d2a014c0028007004e3d3c1e2827d1bb6085415482730fce3b943ce8cfb041901be01386b3054d00a67618f0b054e3b0c10281db1a9e3c2c0f78053000a001c013806f1ea608547a786a7078a0aa49dd8028842b08cc8fb8d1125ba090a037c0270b3e180c6c44029804e4e440378db70052189c753420da72236da102d06d03c6353c7618053000a001c0138f0b1dee3d3c13f8f57021a08147a982210d4e0f1496e82a91b6e43743f342059e16009c6c4827b04070cfc7a1410d9e16009c11991f7245a3444086824283f70dc415f836c83f3185c2e283430d1507de130950c83c3185c80a41c58582166a098c4710e8e04c43c041c198ae001c57e41af98ca31bc63b844b1909055630b85bb1f861a3421f88208263152418640a998c217d204dc591050d022e098920c80b3187402c4063800e30f202cc7451b1d009e01380a900b2018c107808b225e1afca77408b9eaa01640138063041e) (q (ReplayFast.packedGroup 6 0x211450f8ee9143101a68cd8f8900d22112023c13d134a3e244248813013240fc7bb82e5008e026417281a3067626940158f89108e1ef42068468808f068c37984c502020bbc0a9804700ce02f48098477016e30ac5fa8393236902f63048e4d1c4a399469881ff170902de262901308ee1b545f98b8508ba0f3a04cc13d134a00ac7c488490f6e211c2f088451f9e131429180b70e4e213c23d901306e602646158a1d12ba112a04cc5230bc2131423d803106e61ef4234816108ce14f436a86d30ea60c8c4aa8a1b101e04848e784010132048ca8e80f70f4d02de05b8117027a1bcc491833b134a00ac7c4884b10ee212440e884720de1ef40b084c50a4604240828107125e3b0450d88b7143a22cc45a88b929461b54235866b019a2804193817702f208e406580bd05c627ca05eca010e2a22e445a88b3116e001c06581e313e60b7c7f387ef0fe21e5c3ea81b3035a02f46dd8d811b520a0413a81c90562356c95b8d92817b030405e814f27f108e607390251b49078e9098ef903c63cc20bbc1810eb23c24056862b0d4609b41388f51045a3af205bc1170676269401580b70672385a09ec33b05ce04f4194836880d301a4497413da0ae26940158f8910921edc4228fcf098a0bcc09e892f143e1c9c09091cf015a050c0b2c0c902c7019c075413d9f1221146738ee9184d02de7c4884500d33ba4760402b934a105c015806902e617bc0b9912f08de131420b85231666277459a8b37207e3ddc39c86ff16322c9c191825f0eb604042ec82ef161101a603481a305ca38c40348f77207e00ac20b85ef082e148c5988b3516322c9c191948680d300ac4d2811700d20ca43a2919b082e148c59b8b331662277432b8b0905c619c42919365108e1784219884b10ee1ef4422908d08de1b5c36886cf0dfe04f4083841711ee23ec3a8800723fa13f439e91572b1602dc58c8325070e3b5c3f98b2910ae116c2e640b7849e096c95d8e0280d3269420b85ef08de2772015c02b02e6269426284170a46001c19d870d05ce0bcc1b78369022e0c6c193855313ba4a9c423810708de1ef470686cf02f608e482083d91c0100ae95990570056105c59b402b934a0bcc08b82e70e32105c4ee8b3508de13142918553108e1784219859906e6041c42487b720de21148468417000e1ce436988f7166202dc32c867109f605940b18b19242a1ddca9884a30e0a451c0a1802b00d218b430a94bb051209d40bb8dcf01c2357a065c5d501961c7a066c16106460a0a065c6fb09461c0437e8785239219ac14e80cd019618bc35541d988e6049a07bc7ed01ee0762034c8190f221fc403482e0816f13142918553108a423442387bd020e11bc28086710eee41bc32c85e10866212c43b84670a7a3f4cac587f50eaa100405b920308aa490a0bac6ff20de423426284670a4614f436a959523fe11ac39c90330e3e04142db858f0fea05d430988670f2e15b415583e888970d3c049443593da2764217c5d51761024e7c488490f6e211c2f087bd108a3f3c0b084c5020e11bc09091cf2b1610ccae58092869f174c237813d0e3645a2156c121069d024e36881430246024c156952a870719bc90886a90e7a096c1c342ad80621e643cb878901ef0ab407b431d9eee2d4a179c2f309d6068c18e40b788de1b647c488470bc210cc0838739109621dc42487b70f7a211484684c508ce148c29e87f52b1600c404c80b70f4e1e8c7eb83771f1a0e0c33692150d52128c1e18142882f40ac01d441388b611544b78809186910468758f0a881b0c6c1b5440b944237c2104cd151b5e08246e44409833200ea178c2f1244a0da4367831b02290d06236909284cb04dc1a0854b09ba0b9c38695af04ca0b4201dd01f007504662fc86be80771cfc2048119226a420c37a80c901b6038c070907f108e1784422908d1046001c5f4893517ba19e4902839108a22f6c5ec803b17ce1d148bf8ecd06fe0e242198638807719e483f8845211a001c39c89930ee62f9437d84a30c1e17e4273803b17bd046639f811888131cfc0038be3000e44d406d868f03ae3dc422a8bdc88073f7c37543ff88b61b720bac3232616212440e884720de133c291853d0daa56543ab871f02ea0ffc2ed41ef8a4207ba0ebc69503ad06be0038aa6826b366409a40a9815206ba1fec4e90e450fbe91f95ac87cf139ca71422f805208ba1a9c6ed06a502ee38380ba87c300a490743d7805226421eac41b08c504b62a3812c87a712cc23e43bb8c46329a1c8c51f07210ebe2798410845f19a411743979cda121a0facd0d03e90e1e206863c827b41fc42487b71026207442385e1108a134429e845d0ba6438c09e834e86e311547ae43678646395a1abc4c509a227321a9c3971b150bf619b82fc869f119c0838433106e0eec0a142cb866e0b2a04dc10701350d2e475800712e50d0e53a800716910cfe38991df26d90c8674d8eb323a90c5e4498db911390c565a0800714d90bf61ae82cb8fee21a47e7908d09e613c49f042c5a9c220fa160d4e11f110aa662f8007160d0a9e8418a7084471b3c1114287a0fe3ebc32c4285a1362722141c63304b21d6483480dc84cf14845e0426588da13742e342598c6602c422d881e8483058489f421d8c660a6435541f989ba430c2c940f989b603e20f7d0f52615078e14091c8832b) (ReplayFast.packedGroup 6 0x2bea8384cd1eee31c200fc32302c2148429e8739003e46147db8267015e224c44e8491092a133484690a50fea4854a7f842d06ee20a423042238222529204cc63306460cec82b80990a6e088c5ac82590162116c1d742238646196444e90a520fe032c4f1411582c2415c2908323055641fc4238c290f7a41bc6c3817f022a088c5ff42ab8646058419d90570a4214f452d87391f6e28e429b80990d9e045400f8267112602b424884cd0fea0aac51942878646058412c86330676415c29082870a6e02643678759113a42943e1907f0a9e05fc9b08a0e850f30141438a1085570f944cd428b94c62aa4290801305161b3c5578f2305550a2e14582af09ba1c3417387310b962abc7f08671115221dc10e42af8a42004c54d8fe1115642947bb95c08517298c1458aa8855b52fc10e428b85162aba155caa9155e2a2c31991cc853b248c78e875528563c6a0a7c417029d0a3e64d87c8851b116c921428ba936270a049c0c50a6e024a144cfcd09190a162f087bd2b1643ec219428382c2489c983427594e609d44ea42819dd2173a13acb0729362bfa120c52319dd08e68d383e0845723d401589ac83bf2abc20b8c22838b1d0c9a54179880a4fa20b2c6a11e0503de1f18ff500460c4c15a828e8027004c115407982ee19c4598406da616211484691ff0ce22aa2030c2dd1555006637f86d529e246fa009c2e30e7e0c9c030833b0032004c81f919b03e500660d4836c80270c9c1718061233605cc00c903f0e7e0cec17382d50d9e09049aa8cd50a72550ca278745002601e403680f7183901b629c860900da136c7df40f7885e307a03cc32705c601848cd8173003240fc39f833b05ce08e416a86cf04820db40e285392a8601e4a36943328aa00f4130913d00020c3c30482b901ee07d40b281790c16387203cc061064e0cec9aa817323360db466a944f0c5608e43a2801305ce1cfc81f80190d9e0b8c16a806d00f203dc268907f1092212c40e887702ca077c5b5928f16dd077e92a8b5516e2116c338829d0d59059629182d50406059408440f781ee2114424881d04ea077c21a427594ae296c267928e83bf524c7748a5c838b1b3c0e28af714da273c57d8af524aa3ba444141c58a721b3c16a8275038a50cca2a913d0c120a0c140806b004a10bc56441c5a6aa335429c9543289e1b947c8846d0e8a004c16a806d00f20a0c1408067055e20f415c85c903be0714189848108fe01347fa428394e210bc537428189a2048408481470a3e1ecc56b8ee915b901e60728263238a20f2036d35500da01e4304427593a627444eb8285051645e2120c9a504822a9c4e18f89108a2abc84681e904bf506c53142418056285c8938b2e8473560403041538c1204f4733401986760c9c030874500264d5476b817323360b8c0a981a919aa43143b385030a72448c9a282611246513c15d82b91f22079417381a9034601e430484ed0b06006203cc07903c507fe2218445076240820f4ca7115fa3ba458241e594ee00ac5c041e383ca078c0f4832c83e72e044f98a77161247445c44061864e01840f6c1a91b2107960f18d2f03ca34d20f1cd4703d23a5a0e4caad1556463455741b38afe2a22030c73f00c105de6e6883e80c344bc172806102ee0b9c0e44177954e018617381b305ca44bc171817705ca0b8c0d9912f00c2053e6178b3523a22872030c2d500c2339c4ee907f10922074422908d09a2148c59986ff0cae47fc3928b310cd642aa030c52300560b5459b814f0406458408480d1051a0a44140806b182233e475f8f2717ee0eac674806105863fea0d9c2e7225e0b940418a6303662aba0e4cc23165e285c0908c2102c21ce41a84177970a20fc847817681072c0c583808314e506ceaaf8aaa82ef2c240bb8ba7283627f20bbcce71711020eaae89d480f3020c03c813900460ac4169410b983e00ac5554019815207b2009c01d0026002c00c810a82eb147480e4153864e0db207bc523107e155407b8a56829f339c50f4143a83e1b2c1fa413d9a622e1461285d717e5048e191923682174d54a1a410989a204843b79330820b11b429b838d093103de22d8a3a81e7107c67d8420819b068c89240cb87fe078205ec7bd24da413205bc28109e9026626e834681270e2485883e70dc60e2a034c4d104cd011e173833b02e656bc0f99265287a169c95e402b808e05cc4d2802b1f12212440e88470f7a21140b08523225e0cec0348093034604bc81f82e506d60c6c2348181020202b417784bf0fbe0f646b3892917722eec49281748127024c4979595185d024e7c488490f6e207442385e1108a0584262853d0dfe024c995912108660b74156837f26662e1a049c8b7143a22cc0ba4069808e05cc034912f005630ac6738c2c80d30cec023912f02e626940158f89108e41bc3de81610a460bcc173836906360c9c2348241030228044978a1d015a361c81994bb05e22844367862b0e5a03cc19f4047808e0ca419d80690346042a034c047233604f44d2802b00d202648b08093067230a2049c02b134a3e2442487b7098a04840a188451f9e473c091932b0a46211c2f0847b06e6213c3de84690e4e466c3a8884b10ee4234233853d016e0d3c16e871b0e3a024ca9588370ad2258c3d083a908aa0e0a05bc02b134a3e248cd88451dd230b204ccf892336))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa057c46d0a6e030ca674099a0de361ca5d8c0480d706ec23685370c9a19047b083e30285015e01c84df2a11013e19d818700730cec89b801f0a42004c01c82d505ca015c53b89c309a25324424881d013202bc1b280b90a86136c035804e81733a5c9bf80e515562abc69786ff22a502be53b89c3002602bc2a195bf09b6348c035c06b153d02be29082d514ee270c26894c910922074713809989a22aac5578a630dfe0424100872480af004c2a6832300ae0d940d3800080af0c8c208846d0a42004c02b8543039a4ddc261804326b6532429b884720de361c60294bb04a635ca02bc3230822004c1b68cc91c4e08d4126824b1c7a39a404c8d73060a0c1ca469005179100e619d801f002600e4180836906de29dc4e1806100ae150c0c18fed287a0bfc6bf40579df607f474e80e5049636ba01cc33b226e148400983230072468c2a195bf039a060c86c84c3287a010ca648423108e41bc6c38c0529762dec02b82ff0412094c1238ed880730cec01c8368813314845c48739297607bc44e95c313f500e605781a3004a0cec89b801f002602e404c87510a9a00e419080e503fa07ca05cc0af0346009419d9137003e1d440098079013302dc35d8b890cd605dc5c2407988da01e425484ad095e50f40ac83d9060603e203cc6410c9a14dc0dd878700f202fc061841b1fd204e4853951b059a49a43948e3280f31904326853703760c8417f821d05921af467285c11c4603ac30382cd140e409c099811280db18ac5558aaf0e7207ba027c10914c500e617f861d059200e43334025a26e0094204801f0a9a077c0368aaa804b004c03c8a8b003e026403c802505c644dc2908a7713862aa45558657155d009689b8751003e0264012804f09865324422807903d201b4557404f809e073a012c0790132007c05c84db0c12148453b89c300c23cf454184ef004a042207cc183200a0c8205cc0130ea2007c04c833b037605c42a1807914ee02de1b7833f01ca07f203cc099003e004c05c80f9109621dc07e84db00f2528c3358bb714022ed458c8bab22c202dc10140fd8026007c04c80b901f2212c43b88470f7a054c3a880fd175a28045da8b1922c2080c9ac828c81fb004c3a8833b05c606ec3c3846d0a6e05eca248369063603f408090b5072a4044a1d8ff50e9a050e159951b063212e46c740fd88d22c6207cd07f107e282205cc15305c61d4419d8099003e14840e9804f098650f4a6482b1108e1ef48378d870172507c00991a3130a44dc2478537180a19645ff40b985c60cec3a8804f095e12b41b482e306460f6419080ad030213f40b094911661013e19d8013009e02168d1817b0a0e1424042848d1f8e26147c180fd12bd0216a1d941f25da4b4c18c404fa26e004c19d82e3037605c43c39449067e03940708225043e170402790bd1bf202e42fb83e3010a1234491934701f20f449458505018e027c221868f0c510216236943b0e52050c89982cd07b6021425c84831f0902e610f82250b82510c144404f837614dc2ad80b9009e429c099951b0de1074e0a981cf8676061e171836e82f7468c8f74153803e05ec89b815282f7004c2a68323030e05ec1b28005034f56fc325417ba26e05ea0b8c6650a6e05c20bdc18706761484009836902f612b425784c308520f64a6488470f7a41bc0d381cd03a6073a0d3c323064202b4072818103fa13f40b09491162105ee00985430ea2061c0bd8665067e03940fe8b7b21962e0a09ec609027a36147b6417b8026150c3a8801f01321e1c19d81bb030e0c8c29b8171067e02b407280c3017e07f409c8b892a364044080817b0f7a1f14423889f20fe19644fc41718f0e069ca0e934d14524d249a3858907c605c430e8318830f007c19180af08220c8c3a885210026395c0fd84c309b6532430488471cce1ef430581610302094c67981871cd107ee66480130a86389c125824d046a35cc7348e3d2b9a107418281fa843b0bfc02882c8830f060c7134153802601e61488b2100f22c8a066cbb714022ed432b8bba8133137ca84801f03463ddc0a9401f8132099400f870d05ce026481486cf226e4b14066833b022a0da418d812384ce1ce4557411589a213344e340cd85ce068c057c33b06dd007e0099137003e02061488b18803f0cec38682e7013240a4367801309ba56bc9bb9137258a02bc00f836f171207f414a80e5011e020200fc323258a1a5439c91851126227484690a520fe099c24a84cd242a278433a801e815f0b9c19d870d09ba56bc71a812f05a2068c1fd40998e7e415c009828b015e0264148811520ae0a2c04c80af050d0266057905705162cc40098b1920ae1374290863301321b3c091889d1136429443b907f0a9e27c44f082990ce21ab410e80e708aa172c4f18fb913c902be82b828b002609640c380af19ce2f52057c33b064603343678931020211a43de884719ce02ba066c32305ce339c0578847019a45520c3c18700260a466738bba830f058419d84dd0e1a0b9c19182ab02461b3c39889310b96040438584690f761f043de8fcf10ee211ca838497030e0a4410e42ab86460b9c44e87c308d2033608080cc84b3415c1458b3109ba004c58c90570e1a0b9c290863304b21b3c39885cb0d620c7432c86710559096629081231126227484690a50a9e0c7483284952991) (ReplayFast.packedGroup 6 0x1ebc088835305d2011c8048eb9222647ec503800f037a3562007c4df025e003c008818b0a724cec3d7811106a643f43728009004e4d8c88981a525ee14e423680a90b060712013c539025e4d8c0d28539025e00b417482e502223ae4889818b225e009c5d4848b16ea2a545478a991536015c546402782223ae429c812f005a0b948978353222611b426f82e9008e47ec3d7933b140e062c013805994ee2a9c5578aa1153a2aac54f80578a3e115c1ef4027800e2ddc5ed80b100ad00260238539025e00b4088800f004e0d140b78008804f044487e8539025e00b4172832b225e137c3b180290d9e0b5475c87af2676062c0138243152a29b455c8af715f61c4c5a640579a2a360c1008dc8808f044487e86cf0a7204bc01682e905ca0b5475c84df0f5e4cec889818b008e1d8c195806100ad011e08890fd0d9e3ae429c84df0f5e4cec889818b008e340c66c8cbb04aa015a023c5470a8a0164329804680b3143429c876a80af151c2a4854509162ef45478a9915362a5428f86ff25a9011e0548d06801314e4889818b0016002426f848906f205144d38745025e11b473f80470b1205741f882bd24e1011e2bc858307ed009e028802705f638e41904027808e44bc02880ab134e1d1429c812f0636015c02c8d8d2ad601d404180791c72137c29c846d1a761d94389802701024a4c03085188103001c6bd808121ca115c45f40278a72363426f9113004e12d480083ad111239fa013c0890d9e001c1fe83db0b9649ac39a8d4113620b541b087fb103a1c845828a71004e45c2041c7630f9e26cc2f283ad07f901e600080510e8a016429c912f1c7211b404192930a32151c65680791a0d020e6bd9209164901ce55f833914c90166182804700a238e4039814d00b243f2040c215180901e603c844d073e301203ccc4506722cf2039c4df0e8a34ec182804700a2015c4d38e39025e05640dd871700b2574202bce3900e6015c182832080e738e409784b700e643f40a683d919663362039c76300c3336466e8cba80af1d14ab5912f19aa38e473f929300ae01663b18d7480af1d1426f853908da04bc87e83850222016402b856f23260e7202cc53908da216a02bc9a70e8a34ec2c4405180020142023c001008e01465d4804f800e2a2a023ce391c4e35cc1258e468073240c11b8d76803f389c72382351c79000689b800105c6007a000c03906760004194801326ee060c7cf8277268900e600081730026007c17282e7008e00e45ba4047803e0b9c16a800102e60ca42a68d0b1a22011c01589a503ca2abc5558aa90dfe05d2023c01308da14e402c8aea807303342918a8a803f4ac4000c001003e1cfc1808039008e053c0414047ab5e13740234039803e1cfc180814f04e9000600f80131772153402b8039170e0184adf81cd03064364021804f04761adc000805103ea093c036c25b1e49018600f803906022e1c16a805700262ee439f806106ca34449bf809f26790186a468067155a2cd450e8523021100e602b80130072060c86c86be80730cec1b4836f00ae007c1808013177201845c38039016e07f403c80e50642087430e86890d79018602b801f0e7e0c040308a87162a27f48e88ba680c34b1419d836f00262ee40fe80e5011e4cf41904057803e0c040098bb900ae0b9c5c3806121b201b4581945b15fd013e1b2804e80c30b9c16a801f0602004c5dc833b00c20d94688937f01ca038404f81e305723f445e5844500da2c1c4ea8b0315fe2b9c26885d505461154039406d8a4630ac6138a1d0cae30ba030ce470546309a02bc01f0602004c5dc833b00ae0da45c3803900da56fc0c190d91fda150c68f8209095a12bc29b83d91afe020403089d4810302c4601406d86760da41b781bb002602dc0fe817101ca12b425783d90641015e00992170e1a0cec0dd801f00262ee4556802b09ba02ec2d68961184e2e1c15180b719f21994a0e81050c9100e60158aac805b137c111401f805a004c00f802b151500b639f9137003e0cec016805729fa00ac55787390056269401c84c50a4215347c4810b108a211c42486ff211a41bc40e91d880af00b419d801f134a1314015831b00ae00e409140578636007c4d2802b0a42004c1738f89108e41bc55794bb230a18ac36792250e5a29dc86c80b680731b54555402d803e26940158f89108a2aa45318ee9155d007e00f80390059013e8758d23040e399a01cc01308122a2a016c01f00262a2c00f8013226e020200fc73f003d009605292930c4a146200fc02d067600e40129137003e015c94f806d1dc60454a648845211a013a036c31b00d9013e4e18aab04be2aba016c02500720b8c19d9137003e1d440098057005a4a7c02780850852083c35f406ba346108c35f85f32521013e8d185210c56491c96e9451007a013c1da8099091a211c2618552809f14dc21080eb07d63422016c057009e0cec01c82e30376009489b801f0ea2004ca24929f00d60cfc77180e501c21afc6cc86bb06c617cc81183e31be602e485e85b1005a03e426194c9108e361c508813f1a2d03e624684890de2142415983188173030c2ad8ff505620c62035c5210c5601ac04c884720fe20fc52e89ed111628ea04cc323013101ae05c95fb06420c1417f82c903ba01aa05cd4490376039407080c3044a087c6cc8ff50b82)) (q (ReplayFast.packedGroup 6 0x2cba00bc00723362f82008c0bb0002004405d801d129900460088081000e23ca008c081000e00846cc80c919be19ac1bd805d06fa4a5c37a80110056005c01988f511a247fc19b88ab208e4794a0b834b2bb203f2040c0211b32032466f866b06f601741be92970dea0044015897912f623fc8ff83391156411c4bf88da80430084008802b006616042be85750cbe0414300808112d625e44b690e912e902060038575020a00842c0865f11da23cc47186310101041600b80332659020601580330afa15d430093891ee9008600b81e7002e14dc1bc837d08420084008834b005600cc00b8fe301fa135c02e858106f615d45c58d990cd6032404088f32992211484691ff11ea0f1cafe4081800e105c10188fe8043005c29b805d06f21a42008c013002e00cc1bc8011004202047868fe30a6e3302040c01706f20df4afc8013002216042ba866703aa042a015c0332c0100760b38017802e04240038585006615d408286ef0afa0474478801d0c024e247bc401d802e00cc9f1802a802f0424003802b0222238c040805d0056337c33581111616044c084800700660044010801d002e23c446f88e311ea0454408411382260426082810912f2004c027802b005200442c08575234206a46cc8cdf0a66223c8fb86671ad904260158109005200ccabf811d00de1b544bb8013009e06a41b34111ac0604449874109805600a42c280330aea0414377837906fa042409181330a664f940798f591de2195402782371e5104ce01580290b0a00cc2ba81050dde160400e896d0026013c11886671eb23bc41228f7a8247048c0848585006615d408286ef0b0225b432f8132824700ac082855082130fe4084802b006604f49f18122827b15d408285810cbe161401986ef0267004c4968f7a824700cc4bb897112d620544ba4115a3fe41846df410981020fe42c280330aea041437783790b023dac7b984051ef6199c00993fa810301740158cdf1b320fe41bc857529124b2406f86b31b8500ae082803300ba0df401581150266048c4bc897712e225b436a8d5d12d602040e181088247001c08288f3028604f409981150246133c02e94c9108a42340a294af1331048e0918cde828b0cd48df4123828601743418105006619ac09e8007022a048c2c285750dde0de408e88f51ed6374c19a81788287045409e84cf000e04cc66f866b0226238c476813f853e039e34b80e68227001c089413d8266045401981050b0215d44da8995027a197c86589ae827b045401989a1098a04cc4ca8105136a01741be94c9108a423409e9259130e559c6ae413d80660174335868313721ce45d24133805604cc02e808106f60f1c08a802b020a042400388f31c8a23d2099c03311e2001c4bb4123820a147429089a2823b041401980110042007400b88f311e21b544084115869600ae015800111d5044e08288f2805700ac4a641058066044c0828007022a26a40158976822b04140038113022a44bc08e834b11fe25ec41f8161108a3f3c62a80c91b310476897817319a904160898115225e0044010801d002e23d440888d111d6000446d81052109044e8978cd50a6a0454897803306f204748a290b722da1394089834d000e044407e88f511e223444718dc32812194c14b804e822b048c009801d0b020ca43a281148247048caf1834a8247105c46b411584620cf48dc41139b3203248d080fd11b625b44b8896b11fe473c083828e822303846cc410b80260cfc027410992f6236c4bc841719ce23fa019c033010344bc66a40339a66337c6cc86f50cd603240198e212bd220949fa91a70212001c45888d111ea23cc19b8739010104264b688bb12f623fc46d897912e215040b091cf0e72033614287c880671bd4084810b022204ec08980330026013c0b98c7b019a26344d28001120e26ac475833906462f1a019c97311fe236c19c812119ce00ca089c11102760424699897b002605cc63d822b131a0332088c05d0a8e243c0848111000222ea088c05d0a8e4f2a066c0130b0215d47868667019900ce4bc8033023a25b2085c1091a661bd4955896b130624044c581731312339c46f41098212001c02e8547279622c2084c34d02160d2c00386f502122342085c0071a6623d2084c337292a333c4558777020b19ac66f40fd9176001c45840bb8176235a07cc2571d2d0336009804f002215d40ea8d74807300e41e540bb800e24da05cc23b016f09b4027406380c657bc76c82451e4902a613191a88133001c1998a62811f09bc80c804e81130b2c19b835a80a30cdc39c8050810332fca0b40518cde0e943bb9525115213ec4138430809f01445d98a8b000e2ea4ac78a8b000e013c04091b2809f2a2c0038ba900a202240478bb9225e2ecc5db8bbb009e11d4379833b1766013c003847501021b5419c8e58811f01443a884f7176502260288a8b000e2ea45d98d691631021616b8e0e8107147c9b24081aa522ea203ad4370a2e1dea027c075009e563c5d44079a91e514c45386cf0f6e447c8064075934a2ea40038a9280c757bc11b82511ddd015e02b8061089e018c5704061986e001c56a405788aa104c22d8047800e2b42013c935000e2352007c1b9259d002609784df0a7204440c59113005a4cec3d78eb905d20024013800f25ee45b409e400f88da137c0978539005a) (ReplayFast.packedGroup 6 0x36c85483eb03fe280c73c80351562031422e81a7009e50a2035c03b001a00e40da816f026e017406180f7032e064406480db0d1e022c057806b1ee102be40480ae81ef017462388450fee0cd4079c5210a9e50444e394c926ca39241ab809313a502d605a80c3abe2017455c8335053e0d1478840b58a6e017405a80c31539035e623884481870d5c6f087d0816b14dc284805d032e04ac0c880c901b61a3c04580af95be025e22a8f708117480c551403babe200e401880f7155900d63478e791f02289c8c883b1009e05d2018d5f1006208540458007001a017414f868f098e3c9a018c08b000e003402e803b0a760fe415287b901861d140578ed91b4e33dc78b82470062025c9f88f25016a0fb40f981f5041e1e9c78f8e0d1e524d6c01a40c3807608b40218dd4811700e40458be0815f087496e9148811700e420b8a9c8077068c29d82030f7203ca01cd321007200340c280af060200ec347819d00ba131c7354039833a003406d83eb144e4ca40ff808b007208cc25e8b1a817f2a7c2eb8a7680d7117422a8ac2807b05640e34039817e05b492e400da26a034c01c81c30292003429d803d033a069c20e8dd4807b00e40e1800d083a16ac01e80f08073003429b806b01ae14ec061803901c2108c05c81dd1fba07a4a3f403981ae003429d806b01861aec0f4803881ef001c20b8c52818706d40d387b9033a4c8c061406b801a14dc1048fdd1dc603da006c06b001a03de7f58208801b01ac07b800d0226072c2d286be822716ac0e581c281ef01ac06980d7036a008c0b3804b0412060c211406b81a6035c0da825500d6008c02580c280d706d412a806b0d72179c2d2825d07da044c28a85130436034c06b800d03aa08ec0c780f680d709541b1825504b201ac0db80db036a1a4c35f814f2882063c11d40f781ee073c0aa425d84961ee420f425981a6035c310861f04b109560e185ab04aa00f601e81d484ab035c12a80d303861904048865104be096420a825c84bf034c0e186410122194420e825d81e206740d38dd484b3152c7de8233836a008c0b3823284ab070c2d581d50a26141c021823380961082088ca29037d004629b93a107d64ca49d18547022a044400894e8804308cc010404f84663fda012c2330049003e007804e80d708cc0354187830e013a049c093009d05ee119817a81ef03dc027424ba006013a009c013009d090e201804e84775354027406580ca013a0a0c141009d05d60ba804e845f08bc02741498466052208fc11f009d08c642f804e845b08cc6fb401b8466006a115c233177d088e1198bc4843f08cc331421d846616ba10ad413009d083e1198ec8829b0534027420b84665432104d399009d081e1199290840708cc94942018d92013a0fec23325d907ee1eb804e83eb08cc92341f384665142093c127009d07be1198cd683db08cc65b41e9846647da0c1c2330305079e119933c83cb4bdc02741e38466408a0eec2331fa90766119862483ab08cc0ea41d38656013a0e8c261009d073e12e804e839b08b402741cb846607420e2c643009d070e32a804e838308cc33241bf8466199a063c233018d06f6138804e8377196c02741b78396013a0d7c64f009d06a61198660834f08cc19740c18182013a0d1d581009d068609b9192821b0c7c08640c5818a013a0ccc2511b8d062e0cc818b1e41066611b82511dd9062e1228ed4820b12ac25e84bb1c0d008613b8020815f02bc082873f14d902be08280af0e7e2d9a057c013002a013a008c011015d003e008800e830f004414e40938022024a07bc01101ed01de008807682f300440df40b3802202ca03ec01100f90196008806482ef00441674141802205020bac0111d0105ce00883d282e3004430d412d802204b20b3c0110ab505760088e8a82b30044864415380220eea0a7c0110ba10536008942a81ab004406a4145802249aa0a1c0110aed04f6008877e827300442c3413380221e0a093c01127f1048e0088138823b00443a1411580220f8a089c0110b11008e00880228223004429b846d2a09042e550841716510426565918d1599041601481ec81fb149ca45401586460052076c2371a4d03967908f0304b63682061c0110415023e0478271046102ee59d800714d10206329804e80d31b3c034402784d632c4027401f804e02040da81b7003e244c05d836501d902ee19d81ba803f0b8c00985a1017603940da804f0372007a05dc1b50026013c0dc832081030cec9aa405d80ba02ec5988081183a06843348d530102307405d8b310342004c0278c27018628640408c1d00522aa408b8e99064637a2061c0bb16622aa4003819917c502ee02e8aa902c202ec50c8aa90026013c0408c1d2b1e06a429f8c151d324c3c5f884cb17fe0e0405888548177020491f8c1c810307040008be280bb07045f14033802206e495b402b81462f92010c183039a010c05c40178abe008400b95d50abe0072010c1a30039005e2af8017183a05cc00ec1af17c1005e2af81af17c2005c7bb8bee802f0044010853b0abe0edc4a48017154e00543a2801d18120fac994802b0ab6030c0ec402b974600ac024840a803b114c00e402b80221d1429d812707362e8a00bc55f002e2a9a010c55f17fa2a9c22c855f000e2f848cd801d800e2f84009804f183e174c61181991a4a))) (q (q (ReplayFast.packedGroup 6 0x1784823805b14e602ec5358dbf042d016e8d380cb2afe016a06bcb0b25b201fc05e827a8197048426b84a522ed030e29983eb049502f6044866b00ca0eac8d395e9011a46cc01692d9161615140d295b1000e2abc25e84ab097612c42e38007017a05ac39c87771156411c14d89bf14f629fc5308a790702505c13e8ec6817b001c55684b10e723c44739830905aa0412032c4430a0a01948b7407985b6001c55681c900f208fa05bc1a5138502be2de89bc80cb139426c84e1098612bc25684430a0a474c223868107e63ea401692d9161600a433585150a26016c03f80af016e0cc4032405b800e275c4de89d513a6271c4e689c92b4a016a05bc00705b62aaa032c08d000e14440328ddf1e2e3ce413e80b5857e3b1a032c66b000e142ca7280fb00ca02cc14d835f0fee56942428af2816706cc53f406582420c2433581b9046201940a980ff0d9e04047cc905f09fa2bcc8808aee815f0d347a18ddd1e220d5413e8f331d8a0bdc108821301d633ec35f402da2da0224255822b10a5007625e878d005a007204cc5731809025e0848ace80fb01f4188842481270fac326813c8113111c22284ab254901f620283c108bd01de8d3811680e335cc73482531c8d01a609380b68093082c0754047880e368a01cc081003e050401c402f9e7236bc001c02f0b3a101c0d687e10fb2001c3d48002807706bc0a681150d9900e6363934c806b1a5422d8455008e4b3422a8c3480570f9412540238fee1fe47e7908d20de4204769401d821e008a000c02900020074014800106520c6c553912f06b100060008039009e012418d803b082e00d40b08523007200040158be500d22f9c98588470f7a060405681a700e2339c5f44071a616211441184cf294652bc3358bdd262e03445ed91c9041212841bf8437087211ac22883e517be266c5ec406980d2074c01c800100562f9401d8417006a0584291831b107e211c3de818129be02b45ed865108461ee40778651040635d2034c03900020124027d12f17d1012600080390076105c01a802b17ca0b1402e402b807200048978be90076105c01a801f009201740158157009d00ae000804900ba00e48978be90076105c01a804f00720004014803b082e00ac0d5805797be453c731888117b201c45ed4049807200048978be90076105c01a804905822f7a024c039000244bc5f4803b082e00d40b08523063601249e0870b22ce2f9a024c039000244bc5f4803b082e0ce401a402ba25e00ec20b803502c2148c0008039003e00a418d8069005601f40ab8eb9274a0174080804902fe1ef4423907f0aae15543868a0d17b253ec03b8056805700ec20b8035000200e4015407d807200045ef803b082e00d40b0800100720c6c7c48fd3108e02f45064069807200045f4803b082e00d4027cce717cd00ee000803a807b1ee4213403b953a00e601d800700520c6c555804f030a02245568039007a01740348a9f00fa077c04980cb1541024e26e846d02de152c00f90b10dc606840b8407d800e01a454f803b1556013c0c2808900720d340d3801f00fa024c085407d800e013c044803b15562ab401e805d0e120d243c2866b000e0a7c07384d102a2270a034c03d00ba00ec0038aab009e06140448aad007214840b7854b099a153c422882300d22abc3a583490e121e14335807d027e2a8203ec46d0a6e0d0428c94b5154501a601e805d000e0224556852101ae153a01ec007009e01a4550803d153e39c44228823226a03241d380db154500f6027803b000e2aac0c2803909ba11b42a5801f0bf201f455193571a5a35041d5803f071e056401e80b301a604d203ec03b000e2aac0348aa101122ab4014804f2436077c39c899680d3001c0448aad0052013c01d8aab069a486c0ef8739030a00e40b781a7003e0c6c0e18139012e01f485880691385025e0038aa3003e00ec555804f030a022455680390a6e05bc2a588a302e61374236852106362a7c266939d074a1144423884920de204c8c28137068a1b3c7f882d303f20bb49a44089809e061401d80071556007c1cb8038809f00d401d800715560c6c8978aaf066e0b2c044835d05aa013c02e829702fa0a6c0e98845112629dc55694c9230a17ec26186cf0f15013e003912f155e0c6c01a82cb066e0d7415281d3155a148439c83170eba42b434d95a48077001c18d804f00762ab404b930b10a21ffc04c835a812f001c01d8aad009e00a418d901f112a077a01dc029063600ec04b81df03a60cd45e640978e96249c01d408b9f122a92035d01f155d013e00382db138640ac01dc007063602648978aaf0f620a5c00391e503a62ab201cc035082e2a9401a841700523e244228823211a00e40098a9d225e077c89a80c901b61abc5514039806a105c01c8001153900e61a680351f1221443ff91350192105c014803b0072069c085903501b6077c1c88aa280770c6c16a82eb06c20a8453b4039869a1c3409b83d9034e44d48418345005240d40ef80e1001a0cd46cd4035806a07ac592403580520004597400d807257c40068031800e105c5f0400d801a0174018866b1492131a018c00d00ba57c401c803115f62afc14f803507d6280c567845d1e3d00d602e868f012e2ba2018c03b001a0174af88039006206d405a806b157200d43478097156900d6af88ab900ba) (ReplayFast.packedGroup 6 0x220c9ff85cb05b604843d993530056019c8d3912b0a82001c35e866b2af2229c45590470196505c8bb83a306ea01541de8169261a23740818ac4805b08a4a0b402b82420cdca0194cc804b0f340de40198a0e352a00ac03f007600e409d85332bd208e48d08015004a006455e91a700de041c2948339050602b40b086ff024a500c621882d07d6081200cc025002a14cc01f803b007204ecaf4802d00de006429384670e72150404d912102c20c8c418802b09fd006600a803f0072009429991a12bd204ec01d802d00de44bc00c91991561006609086d50a4e119c0c284d700e61eb400c940307723e1a016c03f004a00e4090853323421ce401d802d11b20044106402d807e005401292bf0071009629991a1007600e409d95e9004a01bcaf28040804b14cc8d0803b04720094ad38b46804b11d400a8533234200fc01d80290a8a0104589819f02de00b440384a7095e3e3c8dd8331004a03d407e40418312299200ad5e9007614cc8d08abb047209cc020912f0a9a0052020c0390a66468401d95e9045e067c5a281210386031464c8c41007e08e42698272807f00ec89785332bd2010401f91a118b90106897853304724684154403f807644bc01f801317d100fe01c803b027644bc29995e923422afc19195f10686058488e8194807744bc0ed95e9000e00fc01d8185033e0a9a01dc039047257a41a6803f04e61ce401d831f000e23bc299802903d6048419b8297093e45c485c8e3f15ca19ac0af80112332050c37c90a901263f7407083cc807f00ec01c95a703d60a5ca04403ba25e076c01c95e9047208bc0cf81eb0242070c29980c52322001c1a6803b04e6134c572403ba25e00e4af48239045e067c0f5833700f100e6aff8039000e4eac4e140398a66158401c912f2bd208e49d589df145e28b45158739138a05842978323007646fc02f88a50daa1ef4837814b00dd00ee9d589df225e4f4201cd3ab2be2070c89785332bd2277c5178a2b018a1bfc4e2919102c204c201bcd371a5100ce0a492f0805f2b340038c32805b08247ee8200801f041c1414003800600cc01680a50a660fac08f81492321000e02580390082469c7e5803316164b6403f802d019206e4abf803f01c6003c00191d30bc61414284802f03a236240a68441097a045c02680d5056a03fa017cfcb0066001c6e18aa0801f00a404081fb02f21aea001cfcb00664b64585842b005200dc8b78505274600ec00186072a2648f40de400380fe001c2f9800303a2370c11f8ad9280a0262001c07f0d2a06e40de8003001e362418489230d8e00ba01dc07f000e3d3c78f835500c900de58592d9006601fc016842b00521a540dc84a7095612b42ac805b014e1aec0e88003061200bc7a78f1f1ee20d5413f8f3b057e3b2a017c07f0d2a00dc78b8f491d5a3da414d835504fe02d401740378d2a00dc14d80530bce00ea01bce971a8e369c01b859d0782011a001cf111ebe36f47ad8eab0536000a02dc42b0a8a1534220830d1b123d8c6a88f5f00fa3d6a01fc029236600fa025c02d014a079a01cd1a7005a029401c81e902921ad201cc03903a21afa01cc03900664b6401680a50372012c02d856280771bcc01d403f800e0d3401f80af09ae1354565405b805206f4585854501c6069402d91d302821af4281843f098201dc026812280b7038c0f2807f0192001c02d809705aa089402982d905ae274a04bc0070a220d7c0fb81ea80b7079403f829b00b6014a044c0971589016e071822505aa01fc003806480a7001c54289bf05b602ca025c029006600b401c804116164b6403f80c90a8a1a5425384c309c6139401f80e30ab21af421e830d1e223aac7af8dbd25e6000c7ad403f800e0d3407880af00ce07ac0908f9d031a2b6456582790f960e043db8e411ca20d540a34039808200cc01680291fbe00fc01c81bd09b2527a01fcfdf014a00a40a483cc807301047ef802d00662c2c96c80290372090c0f281cd037a00fc0d7949f079214c4067910523a6012c21d80070052151401c934f09822f2c1638221107a29da025c1af027a057c0038aaf1386298c555932f153d01060168033014a06e46a080910082038c91540419a8213845858029281a52240a285eb009606f46c495a2806700b406f803309c252240229199293203843344033805a00cc07080c503d24b92019c02d25b233ec585807f019200a42a281b92182038406c91b3228a19a492780330d7210fc0f4812708e60104272812909821bcc2d9817680830d3402d81eb01f6028c13940338b6200b496c80a501c219a48a291b32182037c67d8b0b00fe032401480330182010410181d91d3e088c18588e71cee146c02d40338b6200b496c80e10cd245148d980d901be33ec585807f0192001c014803300a6146c02d84e50252056c16a806583922a9202dc007069a02bc0f58121014606341398ad9159609e43e484d50702178472e8e510eaa11e2029c02d01c24432016c02d000e2ab496c802d00b6080c2228fa3088612ac25d81e300a62c2c03f866b0e720c7c14b950a80a72c2c003834d00520d0c5838297063e014c58295e9234e37bc57984851dfd014e003834d161656b44eb816300a5016e58581db16164b6403f80bd00ca0eac1d1802d000e0d342a080c301ae1bfc8d380890cd655e445288a71156)) (q (ReplayFast.packedGroup 6 0x946d34001800200ea01bc001006d007e000801e813300041164097800218d204ac00101c9024e0008dd4811f000405c408d800250a2045c0011b6502260008768810f00046d8408580023d22041c0011dbd02060008efe80ff00043b5407d80023d3203dc0011e0d01e60008f5680ef00047504075800234aa013c001004d01ce0008f0080df000469f401780023b82008c0011a7100360008f4e80170004009800d03ea002c00b801080db0934014406b80020042034c03d1a890036000800d0025018e00080630025019e12880f880cb068c0008d10800b000400240318062007202fc0012111016e78f82371dd501660008d4e80af0004785405580023a9a029c0010a7239fc6da817b19990146000823c809f0004031404d80020032023c00b008d012e29d8014808f231404840418c3a06a2006c025001900fe1278d12807b094412d8d0e807700ec352816480773d2c3518f0080731a3c7b84033862a116c05d402f80120172012c025005b094c127802980023d52012cdcb04a200046db402380062832010c0092719007e01b824901da34a200ac203002a00f200ec0031539005e30e80288023004468840158292002ca87400f80024dfa006cf0b00da369a004c003001a013c006800300122f8417c8003001a003c5f3873900122f8400a8bdb0a822a7419c8161003a283409080171f2a2f7c37f853123a62f9200ec00d00063884149401782c20334983400f8006003454e800917c200545ed852d10a6456400b80b1164a469c5068339001e2f7a004c003001a2a74000801f082e2c948e88ce7067205845068be7003a2f7c6e88be50dfe20fc092884517ba02ac00492e901aa19ac2f4401d8006003454e8417164a0ce412084f919ce2f9c3a291d1141a058400084751f12211442380571f9e4ba440b85e117ca25fcb04866b01922f747d290a917b2066c2228bdb08ae141463a400d80260004006802105c64aba008c06325ba3752006c013000242240098001004e009404f81e6800744bc003800d14c62abc001805d0022007454f845d0ce248c200ec011000e008c422808b000e000c02e8011001a008c422802b154200745318aaf05960cdc00f94fb101203cc5564023801a000c02e8007155e298c24e94f72b4a03248778aa2803b0034008800300ba001c5318aaf066e007c55584cf23ca476c5568a77003a2a7c3388ee9210a2114552935d02662a8200ec007155e0044001805d1eca2aaa008c007001a298c5578337154e0044556801d155601ec03c80b6803b001c00e8aaf00222ab439c8aa7001a298c19b8023005a00bc551402d800601740038aaf001a298c8e3808514ed008e4e180b708910076003800300ba2abc3388007153e2abc0088aad0e722a9c001805d001a298c19b8777114a22a48378877003a270c05b93ab154218c422c81e10d5a1aa41aa80bf05ea392a00ec007155e00445568739001a298c19b87771156411c4548877114e1edc452906f102e2a9c001805d003e0484a9294170046057c27984fb0192007455080c5005a2a8c2298050805b14cc2718fa9193212f425881bb0259007626a863108b2078435686a9081e0d541e181468023001c553800300ba2abc00b89c327ea55345554003800e2abc0168007155e000c4e1800d14c60cdc01980d11546004455691e51556007442294c9099a3a8c54f401d800e2abc0068a63066e004455683170e72148401980c901a22a8c074801f2b4a05f433582fd21523e9418f8aa1153e115c0c386cf11221aea008c007155e0034531803301a22a8c06482cb069a153400189c3066e007c0088845108e2124ad2817d0bc2204c335835f21523e94223844505aa2a8454f83a3076614141f983f102ba115c5558059110a021c00e8aa48023007c0008f89154a00446e88aa101062aaa019c00d000e298c19b801f000212744228f8900662a945568dd115564d9427984f110663152019d4c92b8a125c8eb4003800e0034531813b00062a9ca318aab05960d340d58001103629dc17587c6801b001c80f8aaf001a01741a291352b4e036c5538aa3044e1a3c19a8370801b001c0358007001a00b60018aa6801b1dc40038e2f1546000489a9083019203840698391154200341008033004900ae28f955a805302440094023863e07c200cc4c700b9000e015800327ea0862001c7392afe00ac2718bc322de141401193292746000c3b8807f000e0054014802d139222bc086801905660ac40a68068805b00ac39c84e3178645bc282802326524e8c001877100fe469c00380150d2a00a400f8aa1021a56bc9a2801914ee0acc15b82b105ae05342498095024e06c2011c771178601fc9fa91a72afe138c00a8039004600b439c8007005e2b445618adf0702023478b95af053629f2017c0d10cf201d2016c007069a2b6c4ea8ae7005e0344016402380721dc45e1807f09c64fd48d38007002a17e424982d500762ab439c831f06b61c343238022807717e408c86bd038a1a4c2e1887b04d100e65e181ea80570054014802b234e00e40f58561033e4b642848563095e4a5484c81930662010401f888d000e539439c877100760224287838115bd0106a4f9239249e0e642b8808e807f067c72f403b800e02645fd4039800e4564531402b84f600ac00380b72a2900ae37f83372806) (q (ReplayFast.packedGroup 5 0x46647b88453000500360038090800b001402e400180120094049800f004a0034000938d00261d14044400f80be003602c8001801e14e429d80552472003400c80410002000c00883bf0066008401680808023025401681990115000629d800d00aa14e491c800f003200042828535008201c407191eb002e1afc02e400180020f740018029218200440c54019801e14e429d8055247200340f7801900060134014c00100420f04034803d007d0086019802d04b63c5200cc05503de003c29c853b2472003429a850500424bec817805d002a005c92c91eb140607a401480188043015401d800f80aa14ec00792dd00a9003e0108092801b003c006824f1e3d003e29d8035001d010629d806b2182015201ac00d00b633ec0068f6f011a095c8608eb0804b01540218098801f003c01240339b3a37041288086801f14ec0498021001d00a6070808e804f0074003806c80372114774802e8033017402b803280230f141df8d55048a34f2002c019000e026a000c04900020014022841b07aa16a41d084db0036031c054809d0142009c00884b5075a0f4403d8e7f00f9009e0e0821f023a014a008c049000200141ea83a109b6331446681ed00bd001601380110009005e01a8061089e01fc0038ae08023009c0008049002e01d42cf80290382010420e801121f2000a014c017004e00040248029043e33ec0324029a7ea0004013809700ea43e4a3d401780920004313802700ba01d400b85ed0b76000c03c804a802f01d40138001002e1384271947a802f00040138fa122da0702008c04b0022014400b83c1046a01da013c049008e000c0278054800300a4024800900ba01cc0008419004d013e03a92fb03d9013602a90c1009d005e04183c1002d0126024804c812f14d4002407d8d0a06fa03dc5070c32047408840498092024a03cc00d0d3e01e2039c0730d4a1a6403d407380e61a6c03e407587ba025c00140319392001c03a400b801600c2019c00b0065008e0058022813f002c0c44035801600d2030c00b00c1026e00581d68123002c5ed408580162f7203fc00b187901d60058a2280df002c517406d80162f9a033c00b17c1018e0058a0c806f002c592401f80162fa2008c037003e01d411a8010804f078c0134015801600540058be480b31d1403f40578016028a001c00300162f6200ec00b0039012e039806f07820202023c08500b20f040064015800e0072009c00f00d6004c29b8014802701ac025804703f9002e02b800b00ae004c031809f012215c4103406380c64b7402bc01300ab017c02b806700da0152033c0672895015e02b80671e4900ee0f6804c804b) (ReplayFast.packedGroup 3 0x1d000e002c01b800d000e019c0078001002a006c41f4001801e000409780050e1a002402e82811dd2000c422942d1f1200ac06e400fa25e003a000c00d000e019c89780070002474400f4001a25e0014003806f19ce009c000802f1dd221140158215006100368978007003e0034008800900ba001c9fa80150dfe0fbc9118062802355fc006800900ba44bc0138007003e046c011400d813e002e00592d9000b001c042912f000a002402e84550ce610ac01c4005800a001c0334005801a44bc004842b00ba0014347844f1ee1003e003801e801b0034004912f00ba10ac003809b0d1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31851 : (runProg 6 (evenMask 217) (s31851,get4 s31851 0) p31851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h27 h64 h72 h78 h87 h88 h90 h91 h93 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,(R (R Z4953 u26 26) u90 90),Z1005,Z1005⟩,⟨Z1950,(R (R Z5629 u26 26) u90 90),Z1950,Z1950⟩,⟨Z2675,(R (R Z7226 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u72 Z179 72),Z3854,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u23 Z1156 23),(R Z5083 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2197,Z5841,Z2197,Z2197⟩,⟨Z2819,Z7414,Z2819,Z2819⟩⟩,⟨⟨Z459,Z4220,Z459,Z459⟩,⟨(R u93 Z1498 93),(R Z5189 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2313 109),(R (R Z6599 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3007 43),(R (R Z7654 u88 88) u104 104),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z695 u16 16),Z4600,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1742,(R (R Z5347 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u113 Z2516 113),Z6944,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1038 u88 88),Z5012,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1991 u104 104),(R (R Z5645 u26 26) u90 90),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u113 Z2719 113),(R Z7294 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1212,(R (R (R Z5119 u26 26) u78 78) u90 90),Z1212,Z1212⟩,⟨(R u43 Z2223 43),Z5867,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2852,Z7454,Z2852,Z2852⟩⟩,⟨⟨(R u43 Z519 43),Z4308,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1535,Z5219,Z1535,Z1535⟩,⟨(R u45 Z2332 45),(R Z6769 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3074 u64 64),(R Z7678 u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z813,Z4684,Z813,Z813⟩,⟨Z1782,Z5411,Z1782,Z1782⟩,⟨(R u113 Z2550 113),(R Z6977 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1102,Z5040,Z1102,Z1102⟩,⟨(R Z2043 u104 104),Z5771,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2763,(R (R Z7336 u16 16) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u72 Z285 72),Z4100,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1394 91),(R Z5157 u78 78),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u107 Z2241 107),Z6160,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2893,Z7526,Z2893,Z2893⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4446 u26 26) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1604 91),Z5272,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6821 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3137 109),Z7772,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z905 u26 26),(R Z4906 u78 78),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1850,Z5475,Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z7018,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,(R Z5057 u78 78),Z1128,Z1128⟩,⟨(R Z2072 u8 8),Z5789,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2782,(R (R Z7383 u16 16) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u72 Z381 72),(R Z4158 u78 78),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R (R Z1435 u26 26) u27 27),(R Z5173 u78 78),(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨(R u107 Z2273 107),Z6384,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2973,(R Z7599 u104 104),Z2973,Z2973⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4464 u26 26) u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5301,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R (R Z2485 u104 104) u128 128),Z6908,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3189,(R (R Z7811 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R Z985 u87 87),Z4928,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1888 u104 104),(R (R Z5612 u26 26) u90 90),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2654,(R (R Z7171 u64 64) u128 128),Z2654,Z2654⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1009,Z4963,Z1009,Z1009⟩,⟨Z1958,(R (R Z5633 u26 26) u90 90),Z1958,Z1958⟩,⟨Z2679,(R Z7234 u88 88),Z2679,Z2679⟩⟩,⟨⟨(R u72 Z185 72),Z3861,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u23 Z1162 23),(R Z5087 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2203,Z5851,Z2203,Z2203⟩,⟨Z2834,(R (R Z7422 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z477,Z4240,Z477,Z477⟩,⟨(R u93 Z1503 93),(R (R Z5195 u26 26) u90 90),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2317 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3031 107),(R Z7658 u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z747 u16 16),Z4616,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1768,(R (R Z5351 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u113 Z2521 113),(R Z6959 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1067 u29 29),Z5017,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z1995 u104 104),(R (R Z5649 u26 26) u90 90),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2731,(R Z7307 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z239 65),Z3884,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1227 u8 8),(R (R (R Z5123 u26 26) u78 78) u90 90),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u107 Z2227 107),(R Z5984 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2861 u64 64),Z7464,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4319 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1549 93),(R (R Z5239 u26 26) u90 90),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 Z2336 45),(R Z6781 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3080,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u72 Z823 72),Z4700,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1807,(R (R Z5433 u26 26) u90 90),Z1807,Z1807⟩,⟨(R u113 Z2554 113),Z6990,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1106,Z5044,Z1106,Z1106⟩,⟨Z2048,Z5775,Z2048,Z2048⟩,⟨Z2770,(R Z7355 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z300,Z4107,Z300,Z300⟩,⟨(R u91 Z1407 91),(R Z5161 u78 78),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u43 Z2245 43),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2924 113),(R Z7552 u104 104),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4450 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1614 93),Z5276,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6839,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3145 109),(R (R Z7781 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z921,(R Z4913 u78 78),Z921,Z921⟩,⟨Z1859,Z5489,Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3462⟩⟩,⟨⟨⟨Z149,Z3811,Z149,Z149⟩,⟨(R Z1142 u88 88),(R Z5065 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5798,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2786,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),(R Z4170 u78 78),(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R u91 Z1447 91),(R Z5177 u78 78),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u107 Z2277 107),Z6440,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2984,(R (R Z7611 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4468 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1673 u88 88) u128 128),Z5306,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u49 Z2498 49),(R Z6919 u16 16),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3207 u128 128),(R (R Z7831 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z992,Z4932,Z992,Z992⟩,⟨Z1913,(R (R Z5616 u26 26) u90 90),Z1913,Z1913⟩,⟨Z2662,(R Z7179 u16 16),Z2662,Z2662⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z4983 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1967,(R (R Z5637 u26 26) u90 90),Z1967,Z1967⟩,⟨(R u49 Z2688 49),(R (R Z7264 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z194,Z3868,Z194,Z194⟩,⟨(R u23 Z1168 23),(R Z5095 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2210 43),Z5856,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2838 u87 87),(R (R Z7428 u88 88) u104 104),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z500,(R (R Z4261 u26 26) u90 90),Z500,Z500⟩,⟨(R u93 Z1514 93),Z5204,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2322 109),Z6726,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R (R Z7666 u64 64) u88 88) u128 128),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨Z772,Z4632,Z772,Z772⟩,⟨Z1772,Z5377,Z1772,Z1772⟩,⟨(R u49 Z2526 49),Z6967,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1091 u87 87),Z5024,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2017,Z5757,Z2017,Z2017⟩,⟨Z2748,(R Z7322 u16 16),Z2748,Z2748⟩⟩,⟨⟨Z267,(R Z4052 u78 78),Z267,Z267⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5148 u78 78),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u107 Z2232 107),Z6044,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2866 u64 64),(R (R (R Z7478 u64 64) u104 104) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4356,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,(R (R Z5243 u26 26) u90 90),Z1572,Z1572⟩,⟨(R u109 Z2356 109),(R Z6794 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3102,Z7746,Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4716,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1827 107),(R (R Z5437 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),Z7002,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1110,Z5048,Z1110,Z1110⟩,⟨Z2054,Z5779,Z2054,Z2054⟩,⟨Z2774,(R Z7363 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u23 Z320 23),(R Z4124 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u91 Z1411 91),(R Z5165 u78 78),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u43 Z2249 43),Z6312,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2949,(R Z7570 u88 88),Z2949,Z2949⟩⟩,⟨⟨Z610,(R (R Z4455 u26 26) u90 90),Z610,Z610⟩,⟨Z1627,Z5283,Z1627,Z1627⟩,⟨(R Z2457 u16 16),(R (R Z6862 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3158,Z7789,Z3158,Z3158⟩⟩,⟨⟨Z932,(R Z4917 u78 78),Z932,Z932⟩,⟨Z1866,Z5502,Z1866,Z1866⟩,⟨Z2642,(R Z7055 u16 16),Z2642,Z2642⟩,Z3467⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3817,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1147 u88 88),(R Z5070 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5813,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u23 Z2796 23),(R Z7399 u88 88),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),(R Z4180 u78 78),(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨Z1457,(R Z5181 u78 78),Z1457,Z1457⟩,⟨(R u45 Z2300 45),(R Z6462 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2994 u90 90),(R (R Z7632 u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4568,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1677 u88 88) u128 128),Z5311,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2507 113),(R Z6928 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3211,(R (R (R Z7841 u64 64) u104 104) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z996,Z4936,Z996,Z996⟩,⟨(R u109 Z1930 109),(R (R Z5621 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2666,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2666,Z2666⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3665,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,(R (R Z4987 u26 26) u90 90),Z1030,Z1030⟩,⟨Z1987,(R (R Z5641 u26 26) u90 90),Z1987,Z1987⟩,⟨(R u113 Z2712 113),(R Z7278 u104 104),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3876,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1205 23),(R Z5099 u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u43 Z2217 43),Z5860,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2843,Z7448,Z2843,Z2843⟩⟩,⟨⟨(R Z509 u90 90),Z4274,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 Z1518 93),(R (R Z5209 u26 26) u90 90),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2328 109),(R Z6736 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3052,(R (R Z7673 u88 88) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z809,Z4648,Z809,Z809⟩,⟨Z1778,Z5406,Z1778,Z1778⟩,⟨(R u49 Z2530 49),(R Z6973 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1098,Z5032,Z1098,Z1098⟩,⟨Z2022,Z5764,Z2022,Z2022⟩,⟨Z2756,(R Z7328 u16 16),Z2756,Z2756⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4072 u26 26) u90 90),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u91 Z1388 91),(R Z5152 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u107 Z2237 107),Z6072,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7504 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4436 u26 26) u90 90),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u23 Z1592 23),Z5268,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2361 109),Z6809,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3108 45),(R (R Z7753 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4728,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1840,(R (R Z5441 u26 26) u90 90),Z1840,Z1840⟩,⟨(R u49 Z2579 49),Z7012,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,Z5052,Z1114,Z1114⟩,⟨Z2061,Z5784,Z2061,Z2061⟩,⟨Z2778,(R Z7375 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z333 72),(R Z4150 u78 78),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1431,(R Z5169 u78 78),Z1431,Z1431⟩,⟨(R u107 Z2269 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2963,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2963,Z2963⟩⟩,⟨⟨Z615,(R (R Z4459 u26 26) u90 90),Z615,Z615⟩,⟨(R Z1647 u64 64),Z5291,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2474,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2474,Z2474⟩,⟨(R Z3180 u64 64),(R (R Z7796 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z960 u27 27),Z4921,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1884 u104 104),(R (R Z5608 u26 26) u90 90),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2648,Z7092,Z2648,Z2648⟩,Z3495⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3830,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u23 Z1152 23),(R Z5079 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2176,Z5830,Z2176,Z2176⟩,⟨(R u23 Z2807 23),Z7406,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4202 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1493 93),(R Z5185 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2309 45),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2998 u90 90),(R Z7650 u88 88),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z688,Z4584,Z688,Z688⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5343 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),Z6937,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3236 u64 64),(R (R Z7848 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1001,Z4948,Z1001,Z1001⟩,⟨Z1943,(R (R Z5625 u26 26) u90 90),Z1943,Z1943⟩,⟨Z2671,Z7198,Z2671,Z2671⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1006,Z4957,Z1006,Z1006⟩,⟨Z1953,(R (R Z5630 u26 26) u90 90),Z1953,Z1953⟩,⟨Z2676,(R Z7228 u88 88),Z2676,Z2676⟩⟩,⟨⟨(R u72 Z180 72),Z3858,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u23 Z1157 23),(R Z5084 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2198,Z5842,Z2198,Z2198⟩,⟨Z2821,Z7415,Z2821,Z2821⟩⟩,⟨⟨Z463,Z4224,Z463,Z463⟩,⟨(R u93 Z1499 93),(R Z5190 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2314 109),(R (R Z6600 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3011 43),(R Z7655 u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z697 u16 16),Z4604,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1754,(R (R Z5348 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1040 u88 88),Z5013,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1992 u104 104),(R (R Z5646 u26 26) u90 90),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u113 Z2720 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3881,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1214,(R (R (R Z5120 u26 26) u78 78) u90 90),Z1214,Z1214⟩,⟨(R u43 Z2224 43),Z5868,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2853,(R Z7455 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u43 Z521 43),Z4312,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1539,Z5221,Z1539,Z1539⟩,⟨(R u45 Z2333 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3075 u64 64),(R (R (R Z7681 u64 64) u88 88) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u72 Z820 72),Z4688,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1784,Z5413,Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R Z6978 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z5041,Z1103,Z1103⟩,⟨(R Z2044 u104 104),Z5772,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2764,(R (R (R Z7337 u16 16) u88 88) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z286 72),Z4102,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u91 Z1395 91),(R Z5158 u78 78),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2242,(R (R Z6248 u16 16) u88 88),Z2242,Z2242⟩,⟨(R u49 Z2902 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4447 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1605 91),Z5273,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6824 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3139 109),(R (R Z7775 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z906,(R (R (R Z4908 u26 26) u78 78) u90 90),Z906,Z906⟩,⟨Z1853,Z5476,Z1853,Z1853⟩,⟨(R u113 Z2613 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1131,(R (R (R Z5060 u26 26) u78 78) u90 90),Z1131,Z1131⟩,⟨(R Z2074 u8 8),Z5791,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2783,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z384 72),(R Z4160 u78 78),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u91 Z1444 91),(R Z5174 u78 78),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u107 Z2274 107),(R (R Z6400 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2975,Z7601,Z2975,Z2975⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4465 u26 26) u90 90),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1657,Z5302,Z1657,Z1657⟩,⟨(R (R Z2486 u104 104) u128 128),Z6909,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨Z3202,(R (R Z7814 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z989,Z4929,Z989,Z989⟩,⟨(R Z1889 u104 104),(R (R Z5613 u26 26) u90 90),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2659,(R Z7175 u16 16),Z2659,Z2659⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1017,Z4965,Z1017,Z1017⟩,⟨Z1959,(R (R Z5634 u26 26) u90 90),Z1959,Z1959⟩,⟨Z2680,(R Z7235 u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u72 Z186 72),Z3862,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u23 Z1164 23),(R (R (R Z5089 u26 26) u78 78) u90 90),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2204,Z5852,Z2204,Z2204⟩,⟨(R Z2835 u87 87),(R Z7424 u88 88),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z483 u26 26),Z4246,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u93 Z1506 93),Z5199,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2319 109),(R (R Z6700 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3033 107),(R (R (R Z7659 u64 64) u88 88) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z748 u16 16),Z4620,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1769,Z5373,Z1769,Z1769⟩,⟨(R u49 Z2523 49),Z6961,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z5018,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1996,(R (R Z5650 u26 26) u90 90),Z1996,Z1996⟩,⟨Z2734,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z244,Z3885,Z244,Z244⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z5124 u26 26) u78 78) u90 90),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2228 107),Z5992,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2862 u64 64),(R (R Z7467 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4320 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1554 93),(R (R Z5240 u26 26) u90 90),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2337 45),Z6784,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3099 u128 128),(R (R Z7704 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z826 u78 78),Z4704,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1815 107),(R (R Z5434 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),Z6994,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,Z5045,Z1107,Z1107⟩,⟨Z2050,Z5776,Z2050,Z2050⟩,⟨Z2771,(R (R Z7356 u16 16) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u23 Z314 23),Z4108,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u91 Z1408 91),(R Z5162 u78 78),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u43 Z2246 43),Z6296,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2928 113),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z597,(R (R Z4451 u26 26) u90 90),Z597,Z597⟩,⟨(R u91 Z1617 91),Z5280,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6847 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7782 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z922,(R Z4914 u78 78),Z922,Z922⟩,⟨Z1861,Z5494,Z1861,Z1861⟩,⟨Z2628,(R (R Z7033 u64 64) u128 128),Z2628,Z2628⟩,Z3463⟩⟩,⟨⟨⟨Z161,Z3813,Z161,Z161⟩,⟨(R Z1143 u88 88),(R Z5067 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5802,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2787,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4172 u78 78),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u91 Z1448 91),(R Z5178 u78 78),(R u91 Z1448 91),(R u91 Z1448 91)⟩,⟨(R u107 Z2278 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2986,(R (R (R Z7622 u64 64) u104 104) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u109 Z657 109),Z4556,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1674 u128 128),Z5307,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2499 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3208 u128 128),(R (R Z7832 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z993,Z4933,Z993,Z993⟩,⟨(R u109 Z1918 109),(R (R Z5618 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2663,(R Z7181 u16 16),Z2663,Z2663⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1024,(R (R Z4984 u26 26) u90 90),Z1024,Z1024⟩,⟨Z1975,(R (R Z5638 u26 26) u90 90),Z1975,Z1975⟩,⟨(R u49 Z2693 49),(R Z7266 u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3873,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1170 23),(R Z5096 u78 78),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u43 Z2212 43),Z5857,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2839 u87 87),(R Z7429 u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4262 u26 26) u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u93 Z1515 93),Z5205,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2325 109),Z6727,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3042 107),(R (R Z7667 u88 88) u104 104),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z773,Z4636,Z773,Z773⟩,⟨Z1774,Z5378,Z1774,Z1774⟩,⟨(R u49 Z2527 49),Z6969,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z5025,Z1095,Z1095⟩,⟨Z2018,Z5759,Z2018,Z2018⟩,⟨Z2749,(R Z7323 u16 16),Z2749,Z2749⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4069 u26 26) u90 90),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5149 u78 78),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u107 Z2233 107),(R Z6056 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2867,(R (R Z7485 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4358,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u23 Z1580 23),(R (R Z5244 u26 26) u90 90),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2357 109),Z6801,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3103 u128 128),(R (R Z7747 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4720,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1828 107),(R (R Z5438 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2574,Z7004,Z2574,Z2574⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,Z5049,Z1111,Z1111⟩,⟨Z2055,Z5781,Z2055,Z2055⟩,⟨Z2775,(R Z7366 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u72 Z328 72),(R Z4132 u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u91 Z1412 91),(R Z5166 u78 78),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u43 Z2250 43),Z6316,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2952,(R (R Z7572 u88 88) u104 104),Z2952,Z2952⟩⟩,⟨⟨Z612,(R (R Z4456 u26 26) u90 90),Z612,Z612⟩,⟨Z1630,Z5284,Z1630,Z1630⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6863 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3165,(R (R Z7790 u64 64) u128 128),Z3165,Z3165⟩⟩,⟨⟨(R Z933 u90 90),(R Z4918 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1867,Z5503,Z1867,Z1867⟩,⟨Z2645,(R Z7065 u16 16),Z2645,Z2645⟩,Z3488⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3823,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u23 Z1149 23),(R Z5071 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5818,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u23 Z2797 23),Z7401,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4184 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1458,(R Z5182 u78 78),Z1458,Z1458⟩,⟨(R u45 Z2301 45),(R Z6476 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2995 u90 90),(R Z7643 u88 88),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4572,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5312,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3232 u64 64),(R (R (R Z7842 u64 64) u104 104) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z998,(R (R Z4939 u26 26) u90 90),Z998,Z998⟩,⟨(R u109 Z1931 109),(R (R Z5622 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2667,Z7189,Z2667,Z2667⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3670,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,(R (R Z4988 u26 26) u90 90),Z1031,Z1031⟩,⟨Z1988,(R (R Z5642 u26 26) u90 90),Z1988,Z1988⟩,⟨(R u113 Z2713 113),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3877,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1206 23),(R Z5101 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2218 43),Z5861,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2844,Z7449,Z2844,Z2844⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4276,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1519,Z5216,Z1519,Z1519⟩,⟨Z2329,Z6740,Z2329,Z2329⟩,⟨Z3056,(R (R Z7674 u88 88) u104 104),Z3056,Z3056⟩⟩,⟨⟨Z810,Z4676,Z810,Z810⟩,⟨Z1779,Z5407,Z1779,Z1779⟩,⟨(R u49 Z2531 49),(R Z6974 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1099,Z5033,Z1099,Z1099⟩,⟨Z2035,Z5768,Z2035,Z2035⟩,⟨Z2757,(R Z7330 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R Z273 u8 8),Z4084,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u91 Z1389 91),(R Z5154 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u107 Z2238 107),(R (R Z6100 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R Z7506 u88 88) u104 104),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z565,(R (R Z4440 u26 26) u90 90),Z565,Z565⟩,⟨(R u93 (R u91 Z1599 91) 93),Z5269,(R u93 (R u91 Z1599 91) 93),(R u93 (R u91 Z1599 91) 93)⟩,⟨(R u109 Z2363 109),Z6810,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 Z3117 45),(R (R (R Z7758 u64 64) u104 104) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4732,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1841,(R (R Z5442 u26 26) u90 90),Z1841,Z1841⟩,⟨(R u113 Z2602 113),Z7014,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1115,Z5053,Z1115,Z1115⟩,⟨Z2063,Z5786,Z2063,Z2063⟩,⟨Z2779,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z335 72),(R Z4152 u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1432,(R Z5170 u78 78),Z1432,Z1432⟩,⟨(R u107 Z2270 107),Z6352,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2968 u26 26),Z7593,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z616,(R (R Z4460 u26 26) u90 90),Z616,Z616⟩,⟨(R (R Z1648 u16 16) u64 64),Z5298,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6899,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R Z3181 u64 64),(R (R Z7802 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u91 Z970 91),Z4922,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1885 u104 104),(R (R Z5609 u26 26) u90 90),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2650,(R (R Z7144 u64 64) u128 128),Z2650,Z2650⟩,Z3496⟩⟩,⟨⟨⟨Z175,Z3835,Z175,Z175⟩,⟨(R u23 Z1153 23),(R Z5080 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2177,Z5831,Z2177,Z2177⟩,⟨Z2815,(R (R Z7410 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4203 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1494 93),(R Z5186 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2310 45),Z6552,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2999,(R (R (R Z7651 u64 64) u88 88) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z692 u16 16),Z4588,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5344 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),Z6938,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3237,(R (R Z7851 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z1002,Z4949,Z1002,Z1002⟩,⟨Z1946,(R (R Z5626 u26 26) u90 90),Z1946,Z1946⟩,⟨Z2672,(R (R Z7201 u64 64) u128 128),Z2672,Z2672⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1007,Z4961,Z1007,Z1007⟩,⟨Z1955,(R (R Z5631 u26 26) u90 90),Z1955,Z1955⟩,⟨Z2677,(R Z7230 u88 88),Z2677,Z2677⟩⟩,⟨⟨Z183,Z3859,Z183,Z183⟩,⟨(R u23 Z1158 23),(R Z5085 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2201,Z5843,Z2201,Z2201⟩,⟨Z2827,(R Z7417 u104 104),Z2827,Z2827⟩⟩,⟨⟨Z466,Z4232,Z466,Z466⟩,⟨(R u93 Z1500 93),(R Z5191 u78 78),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2315 109),Z6616,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3016 43),(R Z7656 u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z724,Z4608,Z724,Z724⟩,⟨Z1755,(R (R Z5349 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z6947 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1041 u88 88),Z5014,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1993 u104 104),(R (R Z5647 u26 26) u90 90),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u113 Z2725 113),(R Z7305 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1216,(R (R (R Z5121 u26 26) u78 78) u90 90),Z1216,Z1216⟩,⟨(R u43 Z2225 43),Z5872,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2856,Z7457,Z2856,Z2856⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4317 u26 26) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1541 u26 26) u29 29),(R (R Z5237 u26 26) u90 90),(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R u45 Z2334 45),Z6779,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3077 u64 64),(R (R (R Z7684 u64 64) u88 88) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u72 Z821 72),Z4692,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u43 Z1789 43),Z5415,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R Z6980 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1104,Z5042,Z1104,Z1104⟩,⟨(R Z2046 u104 104),Z5773,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2768,(R (R Z7339 u16 16) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z289 72),Z4104,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u91 Z1397 91),(R Z5159 u78 78),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u43 Z2243 43),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2916,(R (R Z7545 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4448 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 (R u91 Z1610 91) 93),Z5274,(R u93 (R u91 Z1610 91) 93),(R u93 (R u91 Z1610 91) 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6825 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7776 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4911 u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1856,Z5481,Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3458⟩⟩,⟨⟨⟨Z139,Z3801,Z139,Z139⟩,⟨Z1138,(R Z5063 u78 78),Z1138,Z1138⟩,⟨(R Z2075 u8 8),Z5792,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2784,(R Z7390 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z390 72),(R Z4166 u78 78),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u91 Z1445 91),(R Z5175 u78 78),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2275 107),(R Z6404 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2978,(R (R Z7604 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4466 u26 26) u90 90),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1663,Z5303,Z1663,Z1663⟩,⟨(R u49 Z2490 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3205 u128 128),(R (R (R Z7822 u64 64) u104 104) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z990,Z4930,Z990,Z990⟩,⟨Z1890,(R (R Z5614 u26 26) u90 90),Z1890,Z1890⟩,⟨Z2660,(R (R Z7176 u16 16) u88 88),Z2660,Z2660⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R (R Z4981 u26 26) u90 90),Z1018,Z1018⟩,⟨Z1962,(R (R Z5635 u26 26) u90 90),Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z187,Z3863,Z187,Z187⟩,⟨(R u23 Z1165 23),(R Z5093 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2205,Z5854,Z2205,Z2205⟩,⟨(R Z2836 u87 87),(R Z7425 u88 88),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z484 u26 26),Z4248,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u93 Z1507 93),Z5202,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2320 109),Z6717,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 (R u91 Z3035 91) 107),(R Z7663 u88 88),(R u107 (R u91 Z3035 91) 107),(R u107 (R u91 Z3035 91) 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4624,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1770,Z5374,Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z6962,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),Z5019,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1999,(R (R Z5651 u26 26) u90 90),Z1999,Z1999⟩,⟨Z2736,(R (R Z7320 u16 16) u88 88),Z2736,Z2736⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z5125 u26 26) u78 78) u90 90),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2229 107),Z6012,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2864 u64 64),(R (R Z7473 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4340,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1560,(R (R Z5241 u26 26) u90 90),Z1560,Z1560⟩,⟨(R u45 Z2338 45),Z6788,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3100 u128 128),Z7736,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4708,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1818 107),(R (R Z5435 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),Z6997,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3403⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,⟨Z1108,Z5046,Z1108,Z1108⟩,⟨Z2051,Z5777,Z2051,Z2051⟩,⟨Z2772,(R Z7360 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u23 Z317 23),Z4116,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u91 Z1409 91),(R Z5163 u78 78),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u43 Z2247 43),Z6300,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2942,(R Z7568 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z603,(R (R Z4452 u26 26) u90 90),Z603,Z603⟩,⟨Z1625,Z5281,Z1625,Z1625⟩,⟨Z2435,Z6851,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7784 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4915 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1862,Z5495,Z1862,Z1862⟩,⟨Z2633,(R (R Z7035 u64 64) u128 128),Z2633,Z2633⟩,Z3464⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3814,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1145 u88 88),(R Z5068 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5805,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2789,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),(R Z4176 u78 78),(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨(R u91 Z1449 91),(R Z5179 u78 78),(R u91 Z1449 91),(R u91 Z1449 91)⟩,⟨Z2294,(R Z6456 u88 88),Z2294,Z2294⟩,⟨Z2989,Z7623,Z2989,Z2989⟩⟩,⟨⟨(R u109 Z659 109),Z4560,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1675 u88 88) u128 128),Z5308,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u49 Z2505 49),(R Z6923 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3209,(R (R (R Z7836 u64 64) u104 104) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z994,Z4934,Z994,Z994⟩,⟨(R u109 Z1924 109),(R (R Z5619 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2664,(R Z7183 u16 16),Z2664,Z2664⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,(R (R Z4985 u26 26) u90 90),Z1025,Z1025⟩,⟨Z1979,(R (R Z5639 u26 26) u90 90),Z1979,Z1979⟩,⟨Z2705,Z7269,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z199 1),Z3874,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u23 Z1202 23),(R Z5097 u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u43 Z2213 43),Z5858,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2840,(R Z7430 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4263 u26 26) u90 90),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1516 93),Z5206,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2326 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7669 u88 88),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z776,Z4640,Z776,Z776⟩,⟨Z1775,Z5388,Z1775,Z1775⟩,⟨(R u49 Z2528 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1096,Z5027,Z1096,Z1096⟩,⟨Z2020,Z5761,Z2020,Z2020⟩,⟨Z2750,(R Z7325 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4070 u26 26) u90 90),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1299 93),(R Z5150 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2235 107),Z6068,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7487 u64 64) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4430 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u23 Z1581 23),(R (R Z5245 u26 26) u90 90),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2358 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3104 u128 128),(R Z7748 u104 104),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4724,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,(R (R Z5439 u26 26) u90 90),Z1833,Z1833⟩,⟨Z2575,Z7005,Z2575,Z2575⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1112,Z5050,Z1112,Z1112⟩,⟨Z2057,Z5782,Z2057,Z2057⟩,⟨Z2776,(R Z7368 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u72 Z330 72),(R (R (R Z4138 u26 26) u78 78) u90 90),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1413,(R Z5167 u78 78),Z1413,Z1413⟩,⟨(R u43 Z2251 43),Z6320,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2958,(R Z7573 u88 88),Z2958,Z2958⟩⟩,⟨⟨Z613,(R (R Z4457 u26 26) u90 90),Z613,Z613⟩,⟨Z1636,Z5289,Z1636,Z1636⟩,⟨(R (R Z2459 u16 16) u64 64),Z6865,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3176,(R (R Z7793 u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨(R Z934 u90 90),(R Z4919 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1877,Z5505,Z1877,Z1877⟩,⟨Z2646,(R Z7070 u88 88),Z2646,Z2646⟩,Z3489⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3826,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u23 Z1150 23),(R Z5072 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2155,Z5819,Z2155,Z2155⟩,⟨(R u23 Z2802 23),Z7402,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4188 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1459,(R Z5183 u78 78),Z1459,Z1459⟩,⟨(R u45 Z2307 45),(R Z6484 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z2996 u90 90),(R Z7647 u88 88),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z677,Z4576,Z677,Z677⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5314 u26 26) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2509 113),Z6933,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3234 u64 64),(R (R Z7845 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z999,Z4945,Z999,Z999⟩,⟨(R u109 Z1936 109),(R (R Z5623 u26 26) u90 90),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2669,(R Z7190 u88 88),Z2669,Z2669⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1035,(R (R Z4989 u26 26) u90 90),Z1035,Z1035⟩,⟨Z1989,(R (R Z5643 u26 26) u90 90),Z1989,Z1989⟩,⟨(R u113 Z2714 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3878,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1208 23),(R (R (R Z5117 u26 26) u78 78) u90 90),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2221 43),Z5862,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2847,(R (R Z7452 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4305,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1533,Z5217,Z1533,Z1533⟩,⟨(R u45 Z2330 45),Z6756,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3067,(R (R Z7676 u88 88) u104 104),Z3067,Z3067⟩⟩,⟨⟨(R u72 Z811 72),Z4677,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1780,Z5408,Z1780,Z1780⟩,⟨(R u49 Z2532 49),(R Z6975 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1100,Z5035,Z1100,Z1100⟩,⟨Z2038,Z5769,Z2038,Z2038⟩,⟨Z2759,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨(R u72 Z276 72),Z4088,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u91 Z1390 91),(R Z5155 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u107 Z2239 107),Z6120,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z7507 u88 88),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z573,(R (R Z4444 u26 26) u90 90),Z573,Z573⟩,⟨(R u93 Z1601 93),Z5270,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6811,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3119 45),(R (R Z7762 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z883,(R Z4904 u78 78),Z883,Z883⟩,⟨Z1847,Z5473,Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3795,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1126,Z5055,Z1126,Z1126⟩,⟨Z2066,Z5787,Z2066,Z2066⟩,⟨Z2780,(R Z7379 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R Z352 u87 87),(R Z4153 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1433,(R Z5171 u78 78),Z1433,Z1433⟩,⟨(R u107 Z2271 107),(R Z6356 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2970 u26 26),(R (R Z7596 u64 64) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z617,(R (R Z4461 u26 26) u90 90),Z617,Z617⟩,⟨(R (R Z1649 u16 16) u64 64),Z5299,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2483 u104 104),Z6902,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R Z3182 u64 64),(R Z7805 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4924 u26 26) u90 90),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1886 u104 104),(R (R Z5610 u26 26) u90 90),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2651,(R (R Z7151 u64 64) u128 128),Z2651,Z2651⟩,Z3498⟩⟩,⟨⟨⟨Z176,Z3842,Z176,Z176⟩,⟨(R u23 Z1154 23),(R Z5081 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2178,Z5834,Z2178,Z2178⟩,⟨Z2816,(R Z7411 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4204 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1495 93),(R Z5187 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2311 45),(R (R Z6597 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3002 43),(R Z7652 u88 88),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z693 u16 16),Z4592,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5345 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6940 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3255,(R (R Z7852 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z1003,Z4950,Z1003,Z1003⟩,⟨Z1947,(R (R Z5627 u26 26) u90 90),Z1947,Z1947⟩,⟨Z2673,(R Z7215 u88 88),Z2673,Z2673⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1008,Z4962,Z1008,Z1008⟩,⟨Z1956,(R (R Z5632 u26 26) u90 90),Z1956,Z1956⟩,⟨Z2678,(R (R Z7232 u88 88) u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u72 Z184 72),Z3860,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u23 Z1161 23),(R Z5086 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2202,Z5846,Z2202,Z2202⟩,⟨Z2830,Z7419,Z2830,Z2830⟩⟩,⟨⟨Z472,Z4236,Z472,Z472⟩,⟨(R u93 Z1501 93),(R Z5192 u78 78),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2316 109),(R (R (R Z6672 u64 64) u104 104) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3028 107),(R Z7657 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4612,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1756,(R (R Z5350 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z6954,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,Z5015,Z1042,Z1042⟩,⟨Z1994,(R (R Z5648 u26 26) u90 90),Z1994,Z1994⟩,⟨(R u113 Z2726 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3883,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1219,(R (R (R Z5122 u26 26) u78 78) u90 90),Z1219,Z1219⟩,⟨(R u107 Z2226 107),Z5972,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2859,(R (R Z7460 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4318 u26 26) u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1547 93),(R (R Z5238 u26 26) u90 90),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 Z2335 45),Z6780,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3078 u64 64),(R (R (R Z7686 u64 64) u88 88) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z822,Z4696,Z822,Z822⟩,⟨(R u43 Z1792 43),Z5417,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2553 113),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z5043,Z1105,Z1105⟩,⟨(R Z2047 u104 104),Z5774,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2769,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z298 u78 78),Z4105,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1403 91),(R Z5160 u78 78),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u43 Z2244 43),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2921 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4449 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 (R u91 Z1611 91) 93),Z5275,(R u93 (R u91 Z1611 91) 93),(R u93 (R u91 Z1611 91) 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3143 109),Z7778,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z908 u26 26),(R Z4912 u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1858,Z5483,Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z7027,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3460⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨Z1140,(R Z5064 u78 78),Z1140,Z1140⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5797,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2785,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z4168 u78 78),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u91 Z1446 91),(R Z5176 u78 78),(R u91 Z1446 91),(R u91 Z1446 91)⟩,⟨(R u107 Z2276 107),Z6416,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2983,Z7608,Z2983,Z2983⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4467 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1672 u88 88),Z5305,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u49 Z2495 49),(R Z6917 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3206 u128 128),(R (R Z7829 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z991,Z4931,Z991,Z991⟩,⟨(R u45 Z1892 45),(R (R Z5615 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2661,(R Z7178 u16 16),Z2661,Z2661⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,(R (R Z4982 u26 26) u90 90),Z1019,Z1019⟩,⟨Z1964,(R (R Z5636 u26 26) u90 90),Z1964,Z1964⟩,⟨(R u49 Z2687 49),(R Z7259 u104 104),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z191,Z3866,Z191,Z191⟩,⟨(R u23 Z1167 23),(R Z5094 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2206,Z5855,Z2206,Z2206⟩,⟨(R Z2837 u87 87),(R Z7426 u88 88),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z489,Z4252,Z489,Z489⟩,⟨(R u93 Z1513 93),Z5203,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2321 109),(R Z6719 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3037 107),(R Z7664 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z758,Z4628,Z758,Z758⟩,⟨Z1771,Z5375,Z1771,Z1771⟩,⟨(R u49 Z2525 49),Z6963,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1088 93),Z5020,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2006,(R (R Z5652 u26 26) u90 90),Z2006,Z2006⟩,⟨Z2745,(R Z7321 u16 16),Z2745,Z2745⟩⟩,⟨⟨Z255,(R Z4050 u78 78),Z255,Z255⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R (R Z5126 u26 26) u78 78) u90 90),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2230 107),(R (R Z6028 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2865 u64 64),(R Z7474 u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4352,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R Z5242 u26 26) u90 90),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u45 Z2339 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3101 u128 128),(R (R Z7740 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4712,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1819 107),(R (R Z5436 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3412⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z1109,Z5047,Z1109,Z1109⟩,⟨Z2052,Z5778,Z2052,Z2052⟩,⟨Z2773,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z318,Z4120,Z318,Z318⟩,⟨(R u91 Z1410 91),(R Z5164 u78 78),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u43 Z2248 43),(R Z6304 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2946,(R Z7569 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z605,(R (R Z4453 u26 26) u90 90),Z605,Z605⟩,⟨Z1626,Z5282,Z1626,Z1626⟩,⟨(R Z2456 u64 64),(R (R Z6855 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7786 u64 64) u104 104) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4916 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1863,Z5498,Z1863,Z1863⟩,⟨Z2636,(R Z7041 u88 88),Z2636,Z2636⟩,Z3465⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3816,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1146,(R Z5069 u78 78),Z1146,Z1146⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5807,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2795,Z7398,Z2795,Z2795⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),(R Z4178 u78 78),(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨Z1456,(R Z5180 u78 78),Z1456,Z1456⟩,⟨(R u45 Z2299 45),(R Z6460 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2993,(R (R Z7629 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4562,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1676 u88 88) u128 128),Z5309,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2506 113),(R Z6925 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3210 u128 128),(R (R (R Z7839 u64 64) u104 104) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z995,Z4935,Z995,Z995⟩,⟨(R u109 Z1925 109),(R (R Z5620 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2665,(R Z7186 u16 16),Z2665,Z2665⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,(R (R Z4986 u26 26) u90 90),Z1029,Z1029⟩,⟨Z1986,(R (R Z5640 u26 26) u90 90),Z1986,Z1986⟩,⟨(R u113 Z2708 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1203 23),(R Z5098 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2214 43),Z5859,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2841,(R (R (R Z7433 u64 64) u88 88) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4264 u26 26) u90 90),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u93 Z1517 93),Z5207,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2327 109),Z6735,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R u72 Z808 72),Z4644,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1777,Z5402,Z1777,Z1777⟩,⟨(R u49 Z2529 49),(R Z6972 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1097,Z5028,Z1097,Z1097⟩,⟨Z2021,Z5763,Z2021,Z2021⟩,⟨Z2754,(R Z7327 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4071 u26 26) u90 90),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u91 Z1387 91),(R Z5151 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u107 Z2236 107),Z6070,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7502 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z4432 u26 26) u90 90),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1582,(R (R Z5246 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u109 Z2360 109),(R Z6806 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3105,Z7750,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4726,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,(R (R Z5440 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R (R Z7008 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1113,Z5051,Z1113,Z1113⟩,⟨Z2060,Z5783,Z2060,Z2060⟩,⟨Z2777,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z331 72),(R (R (R Z4140 u26 26) u78 78) u90 90),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1430,(R Z5168 u78 78),Z1430,Z1430⟩,⟨(R u43 Z2252 43),Z6332,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2960,(R Z7574 u88 88),Z2960,Z2960⟩⟩,⟨⟨Z614,(R (R Z4458 u26 26) u90 90),Z614,Z614⟩,⟨(R Z1646 u16 16),Z5290,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6869 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3179 u64 64),(R (R Z7795 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z936,(R Z4920 u78 78),Z936,Z936⟩,⟨Z1879,Z5507,Z1879,Z1879⟩,⟨Z2647,(R (R Z7081 u64 64) u128 128),Z2647,Z2647⟩,Z3491⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3829,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u23 Z1151 23),(R (R (R Z5075 u26 26) u78 78) u90 90),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2175,Z5828,Z2175,Z2175⟩,⟨(R u23 Z2805 23),(R Z7405 u104 104),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z429,(R (R Z4201 u26 26) u90 90),Z429,Z429⟩,⟨(R Z1465 u90 90),(R Z5184 u78 78),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u45 Z2308 45),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z2997 u90 90),(R Z7648 u88 88),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z679,Z4580,Z679,Z679⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5342 u26 26) u90 90),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2510 113),(R Z6934 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3235 u64 64),(R (R Z7847 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1000,Z4947,Z1000,Z1000⟩,⟨Z1939,(R (R Z5624 u26 26) u90 90),Z1939,Z1939⟩,⟨Z2670,Z7194,Z2670,Z2670⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1036 u88 88),(R (R Z4990 u26 26) u90 90),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1990 u104 104),(R (R Z5644 u26 26) u90 90),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u113 Z2718 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3879,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1210 23),(R (R (R Z5118 u26 26) u78 78) u90 90),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u43 Z2222 43),Z5864,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2850,Z7453,Z2850,Z2850⟩⟩,⟨⟨Z512,Z4307,Z512,Z512⟩,⟨Z1534,Z5218,Z1534,Z1534⟩,⟨(R u45 Z2331 45),(R Z6766 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3073 u64 64),(R (R (R (R Z7677 u64 64) u88 88) u104 104) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u72 Z812 72),Z4679,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1781,Z5410,Z1781,Z1781⟩,⟨(R u113 Z2549 113),(R (R Z6976 u88 88) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1101,Z5037,Z1101,Z1101⟩,⟨Z2041,Z5770,Z2041,Z2041⟩,⟨Z2762,(R (R Z7334 u16 16) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u72 Z277 72),Z4092,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u91 Z1391 91),(R Z5156 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u107 Z2240 107),(R Z6124 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z7511 u64 64) u88 88) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z579,(R (R Z4445 u26 26) u90 90),Z579,Z579⟩,⟨(R u93 Z1602 93),Z5271,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6820 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3134 109),(R (R Z7765 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z904 u26 26),(R Z4905 u78 78),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1849,Z5474,Z1849,Z1849⟩,⟨(R u113 Z2604 113),(R Z7016 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3797,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,Z5056,Z1127,Z1127⟩,⟨Z2070,Z5788,Z2070,Z2070⟩,⟨Z2781,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z380 72),(R Z4156 u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1434 u26 26) u27 27),(R Z5172 u78 78),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u107 Z2272 107),Z6364,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2971 u26 26),Z7598,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z618,(R (R Z4462 u26 26) u90 90),Z618,Z618⟩,⟨(R (R Z1650 u16 16) u64 64),Z5300,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2484 u128 128),(R Z6905 u88 88),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3184 u64 64),(R (R (R Z7807 u64 64) u104 104) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u91 Z982 91),Z4927,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1887,(R (R Z5611 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2653,(R (R Z7157 u64 64) u128 128),Z2653,Z2653⟩,Z3501⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3847,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u23 Z1155 23),(R Z5082 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2195,Z5840,Z2195,Z2195⟩,⟨Z2818,Z7413,Z2818,Z2818⟩⟩,⟨⟨Z455,Z4216,Z455,Z455⟩,⟨(R u93 Z1497 93),(R Z5188 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2312 45),(R (R Z6598 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3005 43),(R Z7653 u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z694 u16 16),Z4596,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1731,(R (R Z5346 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u113 Z2515 113),Z6942,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1004,Z4951,Z1004,Z1004⟩,⟨Z1949,(R (R Z5628 u26 26) u90 90),Z1949,Z1949⟩,⟨Z2674,Z7223,Z2674,Z2674⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31851 ok31851)
