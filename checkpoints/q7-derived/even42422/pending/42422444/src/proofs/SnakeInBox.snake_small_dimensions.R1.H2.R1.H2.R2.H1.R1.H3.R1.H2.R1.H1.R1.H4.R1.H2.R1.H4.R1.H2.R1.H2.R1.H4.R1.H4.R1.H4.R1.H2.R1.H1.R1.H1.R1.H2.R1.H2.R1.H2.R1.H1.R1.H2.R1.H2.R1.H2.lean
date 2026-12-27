import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s10394 : Store4 := (node (node (node (node (node (lf 2113540) (lf 14832853205) (lf 10805583884) (lf 2113540)) (node (lf 270353) (lf 1153058409375531192) (lf 127554355527716) (lf 270353)) (node (lf 8389107765) (lf 3178821) (lf 8389107765) (lf 8389107765)) (node (lf 44535388872717) (lf 7526983236581629083676) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 109962438312073) (lf 778321) (lf 90169080578056) (lf 109962438312073)) (node (lf 57727112241189) (lf 2105585) (lf 13288226886) (lf 57727112241189)) (node (lf 516153) (lf 3391835) (lf 516153) (lf 516153)) (node (lf 16040714439) (lf 8043600157037493141532) (lf 16040714439) (lf 16040714439))) (node (node (lf 14228553880) (lf 132506789159081) (lf 671756) (lf 14228553880)) (node (lf 130854635831471) (lf 3178765) (lf 130854635831471) (lf 130854635831471)) (node (lf 1459208065542299652) (lf 3539313) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 64327135158341) (lf 9298140883638609985564) (lf 64327135158341) (lf 64327135158341))) (node (node (lf 50029859676187) (lf 139654084812974) (lf 966670) (lf 50029859676187)) (node (lf 12416622757) (lf 3178789) (lf 12416622757) (lf 12416622757)) (node (lf 1646665) (lf 3473791) (lf 1646665) (lf 1646665)) (node (lf 14564384969) (lf 8043681222930297585694) (lf 14564384969) (lf 14564384969)))) (node (node (node (lf 2483134469) (lf 14832738461) (lf 1056806) (lf 2483134469)) (node (lf 1319057) (lf 140754468700348) (lf 13153894438) (lf 1319057)) (node (lf 16980091061) (lf 3211591) (lf 16980091061) (lf 16980091061)) (node (lf 14027432133) (lf 9150296715071022415900) (lf 14027432133) (lf 14027432133))) (node (node (lf 9887652997286160605188) (lf 1827037) (lf 108860778528776) (lf 9887652997286160605188)) (node (lf 1044936280432255112) (lf 3260675) (lf 15570108498) (lf 1044936280432255112)) (node (lf 96718788214909369626001440) (lf 3440993) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 5436448841) (lf 8043618171436002656284) (lf 5436448841) (lf 5436448841))) (node (node (lf 47830836387863) (lf 16980517037) (lf 966668) (lf 47830836387863)) (node (lf 7583703057) (lf 3522833) (lf 7583703057) (lf 7583703057)) (node (lf 13691846853) (lf 3342711) (lf 13691846853) (lf 13691846853)) (node (lf 65426781003847) (lf 8043555122140730982430) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 120958896832669) (lf 1657395039200477232) (lf 10067001366) (lf 120958896832669)) (node (lf 3825655833) (lf 3260711) (lf 3825655833) (lf 3825655833)) (node (lf 114912455614661) (lf 8043483056850111528976) (lf 114912455614661) (lf 114912455614661)) (node (lf 14564270233) (lf 9150566932148176764958) (lf 14564270233) (lf 14564270233)))) (node (node (node (lf 13745036271621) (lf 8523604059) (lf 74769340923912) (lf 13745036271621)) (node (lf 12080971941) (lf 1153061708313116862) (lf 950310) (lf 12080971941)) (node (lf 4228341791) (lf 3391821) (lf 4228341791) (lf 4228341791)) (node (lf 1810637) (lf 8043537106642709839900) (lf 1810637) (lf 1810637))) (node (node (lf 1215997190170869775) (lf 1777825) (lf 9127755784) (lf 1215997190170869775)) (node (lf 3020201997) (lf 3350935) (lf 15570206824) (lf 3020201997)) (node (lf 1548473) (lf 3539297) (lf 1548473) (lf 1548473)) (node (lf 16174948559) (lf 9371783744745506291740) (lf 16174948559) (lf 16174948559))) (node (node (lf 1253401) (lf 16913399980) (lf 13153894414) (lf 1253401)) (node (lf 16174686377) (lf 3424537) (lf 16174686377) (lf 16174686377)) (node (lf 179225630408775) (lf 3391869) (lf 179225630408775) (lf 179225630408775)) (node (lf 119311441649815) (lf 7379535385880762466334) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 52228882915343) (lf 9445818464106941382832) (lf 10067296278) (lf 52228882915343)) (node (lf 12416622761) (lf 3350935) (lf 12416622761) (lf 12416622761)) (node (lf 128107132035269) (lf 5829873772398985314328) (lf 128107132035269) (lf 128107132035269)) (node (lf 6241869901) (lf 8043618180232095678508) (lf 6241869901) (lf 6241869901)))) (node (node (node (lf 9740205152083120300036) (lf 14967070879) (lf 9126903816) (lf 9740205152083120300036)) (node (lf 161631833538599) (lf 1056881) (lf 127556503011396) (lf 161631833538599)) (node (lf 8523341855) (lf 3195219) (lf 8523341855) (lf 8523341855)) (node (lf 12322848423588720590862) (lf 8043564128240474112028) (lf 12322848423588720590862) (lf 12322848423588720590862))) (node (node (lf 114361021759633) (lf 1621361844068098120) (lf 311308) (lf 114361021759633)) (node (lf 4228243495) (lf 3547567) (lf 966772) (lf 4228243495)) (node (lf 1450145) (lf 3408241) (lf 1450145) (lf 1450145)) (node (lf 185823237144659) (lf 8043735265026314502172) (lf 185823237144659) (lf 185823237144659))) (node (node (lf 10268893321) (lf 140203907735727) (lf 671758) (lf 10268893321)) (node (lf 64325255864357) (lf 3440925) (lf 64325255864357) (lf 64325255864357)) (node (lf 117661570236615) (lf 3506557) (lf 117661570236615) (lf 117661570236615)) (node (lf 5973385241) (lf 8855274911780210950174) (lf 5973385241) (lf 5973385241))) (node (node (lf 1318945) (lf 1684412239320891446) (lf 11006165028) (lf 1318945)) (node (lf 12752224443) (lf 3473729) (lf 12752224443) (lf 12752224443)) (node (lf 8560262142083443769480) (lf 8043492068447412797464) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6241820701) (lf 8855419042361449857082) (lf 6241820701) (lf 6241820701))))) (node (node (node (node (lf 872488965) (lf 14832853149) (lf 270348) (lf 872488965)) (node (lf 1319071) (lf 1153058409375531192) (lf 15973253156) (lf 1319071)) (node (lf 4094009373) (lf 3293509) (lf 4094009373) (lf 4094009373)) (node (lf 51132458639373) (lf 7600770212876601507868) (lf 51132458639373) (lf 51132458639373))) (node (node (lf 24740957921293) (lf 761937) (lf 882780298319020040) (lf 24740957921293)) (node (lf 57727112241161) (lf 3162371) (lf 15973531718) (lf 57727112241161)) (node (lf 499761) (lf 3318163) (lf 499761) (lf 499761)) (node (lf 16040845519) (lf 7379535384781250838556) (lf 16040845519) (lf 16040845519))) (node (node (lf 14228553884) (lf 136355549880520) (lf 15570108428) (lf 14228553884)) (node (lf 3288719377) (lf 3211535) (lf 3288719377) (lf 3288719377)) (node (lf 1459212463588810756) (lf 3342709) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14564368581) (lf 9371927859933582409756) (lf 14564368581) (lf 14564368581))) (node (node (lf 50031738724379) (lf 131957436039342) (lf 10066640918) (lf 50031738724379)) (node (lf 1499191) (lf 3309861) (lf 1499191) (lf 1499191)) (node (lf 57729259987013) (lf 3506559) (lf 57729259987013) (lf 57729259987013)) (node (lf 14564384921) (lf 8043699237328807100446) (lf 14564384921) (lf 14564384921)))) (node (node (node (lf 4630618117) (lf 16980353181) (lf 13154656324) (lf 4630618117)) (node (lf 1315075283132653572) (lf 2089087) (lf 13288128550) (lf 1315075283132653572)) (node (lf 12684992669) (lf 3260743) (lf 12684992669) (lf 12684992669)) (node (lf 1712333) (lf 9297870667660967264284) (lf 1712333) (lf 1712333))) (node (node (lf 25840603766799) (lf 1826977) (lf 9127477256) (lf 25840603766799)) (node (lf 8560118009301034107016) (lf 3293443) (lf 1949778) (lf 8560118009301034107016)) (node (lf 1564857) (lf 3473761) (lf 1564857) (lf 1564857)) (node (lf 5436448785) (lf 8855274910680699322396) (lf 5436448785) (lf 5436448785))) (node (node (lf 1252047977422454807) (lf 16174915757) (lf 10066509838) (lf 1252047977422454807)) (node (lf 16174686383) (lf 3211543) (lf 16174686383) (lf 16174686383)) (node (lf 14228717765) (lf 3449251) (lf 14228717765) (lf 14228717765)) (node (lf 47834326425623) (lf 6862972508620426952734) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 17044242358287) (lf 13577380161131920359472) (lf 127553416003606) (lf 17044242358287)) (node (lf 3825541145) (lf 3309863) (lf 3825541145) (lf 3825541145)) (node (lf 128106595147973) (lf 6862900443329807499280) (lf 128106595147973) (lf 128106595147973)) (node (lf 1794139) (lf 9298140884738121613342) (lf 1794139) (lf 1794139)))) (node (node (node (lf 22541666230281) (lf 6376087583) (lf 882780298318807048) (lf 22541666230281)) (node (lf 12081004709) (lf 1056895) (lf 966694) (lf 12081004709)) (node (lf 8523341883) (lf 3457357) (lf 8523341883) (lf 8523341883)) (node (lf 14832738501) (lf 6862963500321660567580) (lf 14832738501) (lf 14832738501))) (node (node (lf 9346855575561) (lf 1712289) (lf 9127772168) (lf 9346855575561)) (node (lf 11879686309) (lf 3416479) (lf 15570223208) (lf 11879686309)) (node (lf 1548465) (lf 3211625) (lf 1548465) (lf 1548465)) (node (lf 14027432137) (lf 8043681221830785957916) (lf 14027432137) (lf 14027432137))) (node (node (lf 10330573028833030774806) (lf 16107798700) (lf 108857154650126) (lf 10330573028833030774806)) (node (lf 1499317) (lf 3490073) (lf 1499317) (lf 1499317)) (node (lf 179226167279687) (lf 3416479) (lf 179226167279687) (lf 179226167279687)) (node (lf 122609976533143) (lf 7527109338470707314718) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 52231030431771) (lf 68727597867061) (lf 13153894426) (lf 52231030431771)) (node (lf 12416622745) (lf 3375425) (lf 12416622745) (lf 12416622745)) (node (lf 128107668906181) (lf 6862891440528599253016) (lf 128107668906181) (lf 128107668906181)) (node (lf 8389369947) (lf 8043618185729653817398) (lf 8389369947) (lf 8389369947)))) (node (node (node (lf 9740205152083657170948) (lf 14967038159) (lf 74772293730312) (lf 9740205152083657170948)) (node (lf 1384489) (lf 2105599) (lf 15973515332) (lf 1384489)) (node (lf 17114325179) (lf 3277139) (lf 17114325179) (lf 17114325179)) (node (lf 12322848423588720590862) (lf 6862999529118679597084) (lf 12322848423588720590862) (lf 12322848423588720590862))) (node (node (lf 14295670937) (lf 1621357445551554600) (lf 130855037599756) (lf 14295670937)) (node (lf 3154436111) (lf 3178761) (lf 3154436111) (lf 3154436111)) (node (lf 2105521) (lf 3457393) (lf 2105521) (lf 2105521)) (node (lf 185823505580115) (lf 8043744272225569259548) (lf 185823505580115) (lf 185823505580115))) (node (node (lf 14563877001) (lf 132507191861423) (lf 15570108430) (lf 14563877001)) (node (lf 64325524299813) (lf 3473693) (lf 64325524299813) (lf 64325524299813)) (node (lf 13826064583) (lf 3539325) (lf 13826064583) (lf 13826064583)) (node (lf 5973286937) (lf 9150422816960100646942) (lf 5973286937) (lf 5973286937))) (node (node (lf 270367) (lf 2039929) (lf 107763145932836) (lf 270367)) (node (lf 4094124077) (lf 3506497) (lf 4094124077) (lf 4094124077)) (node (lf 8560262142083443753096) (lf 8043618169236979400728) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389369933) (lf 9150566947541339553850) (lf 8389369933) (lf 8389369933))))) (node (node (node (node (lf 2483101701) (lf 16980353237) (lf 1318938) (lf 2483101701)) (node (lf 1319069) (lf 1711438235534327868) (lf 11006804004) (lf 1319069)) (node (lf 8389107757) (lf 3342661) (lf 8389107757) (lf 8389107757)) (node (lf 1495245659191222284) (lf 8043492070646436053020) (lf 1495245659191222284) (lf 1495245659191222284))) (node (node (lf 42333143965709) (lf 1056849) (lf 9127116808) (lf 42333143965709)) (node (lf 128105521160357) (lf 3187075) (lf 13288505414) (lf 128105521160357)) (node (lf 466993) (lf 3375457) (lf 466993) (lf 466993)) (node (lf 1071978771065200838) (lf 7527109337371195686940) (lf 1071978771065200838) (lf 1071978771065200838))) (node (node (lf 1237015) (lf 131957033337000) (lf 1949708) (lf 1237015)) (node (lf 3288702993) (lf 3457297) (lf 3288702993) (lf 3288702993)) (node (lf 1459212463857246212) (lf 3211639) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14832804037) (lf 6862945487022662680606) (lf 14832804037) (lf 14832804037))) (node (node (lf 50031738740763) (lf 139654017433774) (lf 107762206408726) (lf 50031738740763)) (node (lf 65424633159703) (lf 3162407) (lf 65424633159703) (lf 65424633159703)) (node (lf 40136939708425) (lf 5829873768000938803216) (lf 40136939708425) (lf 40136939708425)) (node (lf 14564368585) (lf 8043735266125826129950) (lf 14564368585) (lf 14564368585)))) (node (node (node (lf 4630814725) (lf 6376087639) (lf 2105582) (lf 4630814725)) (node (lf 1315079681447600132) (lf 1720445434923302974) (lf 671782) (lf 1315079681447600132)) (node (lf 16980091053) (lf 3293511) (lf 16980091053) (lf 16980091053)) (node (lf 14832738501) (lf 9371657643955939688476) (lf 14832738501) (lf 14832738501))) (node (node (lf 43432789811215) (lf 1810641) (lf 127552476479496) (lf 43432789811215)) (node (lf 385069) (lf 3318163) (lf 950354) (lf 385069)) (node (lf 1564833) (lf 3490145) (lf 1564833) (lf 1564833)) (node (lf 5436416017) (lf 9150422815860589019164) (lf 5436416017) (lf 5436416017))) (node (node (lf 1252047979033116695) (lf 16980222125) (lf 11006148622) (lf 1252047979033116695)) (node (lf 11879686313) (lf 3277079) (lf 11879686313) (lf 11879686313)) (node (lf 14228750533) (lf 3187075) (lf 14228750533) (lf 14228750533)) (node (lf 65426781003799) (lf 6863008537417445982238) (lf 65426781003799) (lf 65426781003799))) (node (node (lf 34636696870935) (lf 13577380161131920359472) (lf 15973138454) (lf 34636696870935)) (node (lf 8120639513) (lf 3326247) (lf 8120639513) (lf 8120639513)) (node (lf 110514274869385) (lf 8043492064049366286352) (lf 110514274869385) (lf 110514274869385)) (node (lf 1558297154291458074) (lf 9371927861033094037534) (lf 1558297154291458074) (lf 1558297154291458074)))) (node (node (node (lf 40133852274697) (lf 8523603999) (lf 891787497707765768) (lf 40133852274697)) (node (lf 161631296618535) (lf 1056893) (lf 108864805060676) (lf 161631296618535)) (node (lf 4228309023) (lf 3359055) (lf 4228309023) (lf 4228309023)) (node (lf 1695823) (lf 8043555121041219354652) (lf 1695823) (lf 1695823))) (node (node (lf 82209907429036952849072136) (lf 9445732885817342951584) (lf 882795691481792524) (lf 82209907429036952849072136)) (node (lf 12684992677) (lf 3482023) (lf 1949812) (lf 12684992677)) (node (lf 1548449) (lf 3309929) (lf 1548449) (lf 1548449)) (node (lf 16174948553) (lf 8043699236229295472668) (lf 16174948553) (lf 16174948553))) (node (node (lf 84628054252200188107210760) (lf 16913105068) (lf 13288128526) (lf 84628054252200188107210760)) (node (lf 12483739828) (lf 3522841) (lf 12483739828) (lf 12483739828)) (node (lf 179226167328839) (lf 3441021) (lf 179226167328839) (lf 179226167328839)) (node (lf 122060287959190) (lf 7600896314765679738910) (lf 122060287959190) (lf 122060287959190))) (node (node (lf 86441664369572614550765582) (lf 1675407239156768852) (lf 13288128538) (lf 86441664369572614550765582)) (node (lf 12416524441) (lf 3408193) (lf 12416524441) (lf 12416524441)) (node (lf 128106595131529) (lf 8043483061248158040088) (lf 128106595131529) (lf 128106595131529)) (node (lf 6241869853) (lf 8043681238323460374586) (lf 6241869853) (lf 6241869853)))) (node (node (node (lf 110512261243017) (lf 17114587351) (lf 9126920200) (lf 110512261243017)) (node (lf 26940786663461) (lf 2105597) (lf 13154287684) (lf 26940786663461)) (node (lf 17114325167) (lf 3293523) (lf 17114325167) (lf 17114325167)) (node (lf 14027448519) (lf 8043591149838238384156) (lf 14027448519) (lf 14027448519))) (node (node (lf 12080873624) (lf 136905372803273) (lf 13153894412) (lf 12080873624)) (node (lf 12752126127) (lf 3211529) (lf 12752126127) (lf 12752126127)) (node (lf 9445588753034933305504) (lf 3482023) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 185823505596499) (lf 8855419025868775440412) (lf 185823505596499) (lf 185823505596499))) (node (node (lf 7969822190145161576584) (lf 140203773255855) (lf 1949710) (lf 7969822190145161576584)) (node (lf 1515701) (lf 3490077) (lf 1515701) (lf 1515701)) (node (lf 14362935495) (lf 3359103) (lf 14362935495) (lf 14362935495)) (node (lf 8120901657) (lf 9297996769550045495326) (lf 8120901657) (lf 8120901657))) (node (node (lf 270365) (lf 66528440393833) (lf 108862657576996) (lf 270365)) (node (lf 4094124061) (lf 3522881) (lf 4094124061) (lf 4094124061)) (node (lf 14631420108) (lf 6346391615862070296604) (lf 14631420108) (lf 14631420108)) (node (lf 6241755165) (lf 9298140900131284402234) (lf 6241755165) (lf 6241755165))))) (node (node (node (node (lf 4630585349) (lf 14832803997) (lf 311329) (lf 4630585349)) (node (lf 1319065) (lf 14020102025498824769596) (lf 11006820388) (lf 1319065)) (node (lf 8389107741) (lf 3162439) (lf 8389107741) (lf 8389107741)) (node (lf 12249052440094493409292) (lf 8855148809891132719132) (lf 12249052440094493409292) (lf 12249052440094493409292))) (node (node (lf 42334217707533) (lf 106390194915959185433296928) (lf 107761266884616) (lf 42334217707533)) (node (lf 128104447385737) (lf 3195139) (lf 13288521798) (lf 128104447385737)) (node (lf 1056817) (lf 3408225) (lf 1056817) (lf 1056817)) (node (lf 5436465169) (lf 7600896313666168111132) (lf 5436465169) (lf 5436465169))) (node (node (lf 30238650343447) (lf 16980517069) (lf 950284) (lf 30238650343447)) (node (lf 3288670225) (lf 3490065) (lf 3288670225) (lf 3288670225)) (node (lf 117111747322053) (lf 3277175) (lf 117111747322053) (lf 117111747322053)) (node (lf 1761367) (lf 6862963501421172195358) (lf 1761367) (lf 1761367))) (node (node (lf 10478164998020239958028) (lf 1974385) (lf 108861718052886) (lf 10478164998020239958028)) (node (lf 12416639127) (lf 3211559) (lf 12416639127) (lf 12416639127)) (node (lf 57729259986953) (lf 6862891436130552741904) (lf 57729259986953) (lf 57729259986953)) (node (lf 14564368537) (lf 8855419026968287068190) (lf 14564368537) (lf 14564368537)))) (node (node (node (lf 1122313) (lf 6376087631) (lf 738665108095467528) (lf 1122313)) (node (lf 99517413531813) (lf 140754602934462) (lf 1949734) (lf 99517413531813)) (node (lf 16980091037) (lf 3342663) (lf 16980091037) (lf 16980091037)) (node (lf 1679557) (lf 6862945485923151052828) (lf 1679557) (lf 1679557))) (node (node (lf 43433863553039) (lf 1810593) (lf 15973023752) (lf 43433863553039)) (node (lf 163831125229612) (lf 3326211) (lf 966738) (lf 163831125229612)) (node (lf 2105535) (lf 3514795) (lf 2105535) (lf 2105535)) (node (lf 7583965201) (lf 9297996768450533867548) (lf 7583965201) (lf 7583965201))) (node (node (lf 117658348617879) (lf 16913400012) (lf 311310) (lf 117658348617879)) (node (lf 16174686381) (lf 3408153) (lf 16174686381) (lf 16174686381)) (node (lf 1630279) (lf 3219847) (lf 1630279) (lf 1630279)) (node (lf 65426780905495) (lf 8043600158137004769310) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 52228882915351) (lf 16175194345) (lf 10067279894) (lf 52228882915351)) (node (lf 16711622839) (lf 3309867) (lf 16711622839) (lf 16711622839)) (node (lf 128106595147913) (lf 8043618164838932889616) (lf 128106595147913) (lf 128106595147913)) (node (lf 14899970267) (lf 8043618178033072422952) (lf 14899970267) (lf 14899970267)))) (node (node (node (lf 9740205143287027277828) (lf 14967070935) (lf 74772293713928) (lf 9740205143287027277828)) (node (lf 161631833489447) (lf 1056889) (lf 13154009156) (lf 161631833489447)) (node (lf 8523341871) (lf 3457359) (lf 8523341871) (lf 8523341871)) (node (lf 52232104501263) (lf 9297933718055750565916) (lf 52232104501263) (lf 52232104501263))) (node (node (lf 82209907429036952849055752) (lf 1908841) (lf 107756703236108) (lf 82209907429036952849055752)) (node (lf 1433647) (lf 3514795) (lf 1949814) (lf 1433647)) (node (lf 1515681) (lf 3285391) (lf 1515681) (lf 1515681)) (node (lf 14027399313) (lf 8043708243428550230044) (lf 14027399313) (lf 14027399313))) (node (node (lf 10330573028833030774792) (lf 140203907735759) (lf 15972581390) (lf 10330573028833030774792)) (node (lf 1482805) (lf 3391773) (lf 1482805) (lf 1482805)) (node (lf 118211393167559) (lf 3473789) (lf 118211393167559) (lf 118211393167559)) (node (lf 5973401673) (lf 8043618172535514284062) (lf 5973401673) (lf 5973401673))) (node (node (lf 122608365592727) (lf 1684415537923154006) (lf 15570108442) (lf 122608365592727)) (node (lf 4228341787) (lf 3440961) (lf 4228341787) (lf 4228341787)) (node (lf 7969930299079227113608) (lf 6862900447727854010392) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8389369941) (lf 8043699252721969889338) (lf 8389369941) (lf 8389369941)))) (node (node (node (lf 92369178460297) (lf 778333) (lf 7231862342004387381256) (lf 92369178460297)) (node (lf 22542605918217) (lf 2105593) (lf 13154304068) (lf 22542605918217)) (node (lf 516157) (lf 3342675) (lf 516157) (lf 516157)) (node (lf 16040730831) (lf 6863008536317934354460) (lf 16040730831) (lf 16040730831))) (node (node (lf 14228357272) (lf 136905372803241) (lf 13288128524) (lf 14228357272)) (node (lf 130854635831471) (lf 3293449) (lf 130854635831471) (lf 130854635831471)) (node (lf 1613893) (lf 3506545) (lf 1613893) (lf 1613893)) (node (lf 1744981) (lf 9150566931048665137180) (lf 1744981) (lf 1744981))) (node (node (lf 32437673631771) (lf 139654084813006) (lf 950286) (lf 32437673631771)) (node (lf 1482917) (lf 3490079) (lf 1482917) (lf 1482917)) (node (lf 14362984647) (lf 3383707) (lf 14362984647) (lf 14362984647)) (node (lf 14564384981) (lf 9371783745845017919518) (lf 14564384981) (lf 14564384981))) (node (node (lf 270361) (lf 140754200232120) (lf 11006525476) (lf 270361)) (node (lf 8389107771) (lf 3547567) (lf 8389107771) (lf 8389107771)) (node (lf 1679437) (lf 6862900449926877265948) (lf 1679437) (lf 1679437)) (node (lf 8389369885) (lf 9371927876426256826426) (lf 8389369885) (lf 8389369885))))))
set_option maxRecDepth 524288 in
private def p10394 : Prog := (q (q (ReplayFast.packedGroup 6 0x21c1bd808307ae10140ff807306f20774076829f00da047a039c08906de014c1f880c500e60fe414a8107010e0dec118813700f20a0408a81b3047a0fbc1fa80eb03b604a2029c10701120dbc043837b01060f5c2028231026e0fb41b0829503fe061409280c701920fbc1fc81b304960de41fb81dd0356009417b82f105b201bc1688052830b0fb41b081ff01120dbc03983f904960fdc0d58025030a02241b783ed06c201cc1fc824b07ee041c16d806680e70a54083808906de021c1bd808307ae1014118813700f201cc1bc8281022a08dc0f2834105fe03a41b1833687db041c044836f049209341fc83f7004a07f41f682db05ed0fb6044836f035e061617d8184820f04d4117810707cf0a241fe43cd819206bc26443bd810a02241b483a9080a0314064839504920e7a180c1af06020792159c2b305390e7e0418085077a017c1f34379880a0de41fd4361880a020c042836086f3020c0428378866f1014041808507e60f34030839e862f072419b426184de0982150c0c904d10a3606481af062d08561f682a082430b5402b407f842a0a32039c0c903ba03b4083807f00e601bc090407f820e07fc0d780c903ba03b417e806d00fd045604183d7022a0d8c1f941db84e6076c1ee43e9846204dc13f436384620d8a05fc139025a02fa1eec01500ad0efe0078178875f0224041836b01920f621d6c083010a0f6c03083ac8103020c042808086ef0224041836b035e069c1ec825707a90dce0418085010e0dcc030837686f30efc02f83e88697017c0ff83ea85af020c042808706f2017c1ba408b808e03a41a5807481030ebc1ee407d8162022a014c07d010200a2169c20300d10426129810904a9048602982d105a5047e08f812105ae0bda25dc0df012105be0b7815a827b02d4059813c881b072c0dc43ff837e0102172c1b504e10a960b1814283630a9417241098212091c102814c819706c412d80cb04e10f260ff83c7869a0a1216bc2d700a508d61378262817b02f411a413d817a04f21b0c36107d50ebe03083ae8783026c048428d82320a321bec3b507c6017c1fb432d86fa0f2403183c68507073c072828285c30b84196436187fa017c1e041558382050a01dc03b009d04ee1b08268825f0cc40aa40bd87fe04ec09780bc84ef09f413b43ff89a210321b0c30706c10fb6168805681df03bc140415184d605421efc1c902a90f0e1a682f485d30c24174438d839a0e321d8c1c902a50bce179828c81c303840484397837205840e3815c86c703bc13f42e186c60b8a152c2e1065905061528140871b0394026416982d2056a196c09f06590d8e00282ac86a702ec1a7c0e501310d2e16f8128868f02ec04c416b82d6057219ec16302a50c96192828c866f05240a68161037e0cce0a98331898a06e2197c16502a50cb6002808a865700240454329838206e2193c059007d0c9615b8362864701ec25d815286430a2c13b431784d20c0618382a685e301f4180407f80fe0d2a14fc07d09990a4e14a838c82030a5c08041b3853e06ca146c293051900de040803680af01fc02b405380fe014a02ac07f00a90a1614a828484d30a6413442df865e0b7a000c2f100010afe19182be86270cf418b42fb867a0c4a17cc35306410af61a78332855f0d3c15e42278662089a153c32b044d0a861948226853b0c9c113429b864a089a094c2fb025109b617c812880030abc000407b854e000201ac081006901d603d8074840b0a741024039811200e20f2c29904d905de0f2817680d302140344271854209c2140c29f050109fe14f827e85230a6c148428f85360a3a144c29d05110826085820885fb04a4113832d05f90bfe09482ff05f909e613e827886130cdc1a342ab80020aac175426b80020c241a782a6836f0a641354039836e00e2102c20505110e36083828480cf020401281fd00cd0d4603e81030046019a1a5c0ed03ba0b1611382c500a50a0e1418096858f0cbc16342dd865e0b721a2c34507860ec4032838c868b0d141ef806107fd0d16031805f07d90bde03e806685a30d2c16842d385ee04a2139c32f05a5040613981008677089c162c2d106960ca215ac2b505890c461a7834485930aa40dc417582ea052215cc2b905910b5e16b8353059d0c1e15a833a85670acc1888184850f1304183426d819206bc136410182020a1a1a6c35306a10c0e191830285ab0ae416a431b837a0aa6000831b066e0aa2176c01905ca0aee1a682ba85070bb42638152836708fc1414105820a03fc07d8396820b0e4c08283ae82ef06cc0bb43018602019a268c29b054209820bbc14702ed0d7e0f2814c85eb0bd409442f385e604a21aec201007d0cb615c83308603089c16b8353064d0826042820900d10ade15b832d044d0bce179835f06b90b2e1a782ca83cf00f40f3804283d30c0416541e783ce133a02ec08703d20172267c08700b90b9e18082e6899b041c14a81ff0252019c17a84cb86a60b5a264c26b02520cec19e82f8862b0d7c18a42cd85d20cdc166430d86460c32156c00105570ab415542b185620bb2263c2b1061d0b0e1a782c2898b0c24180c34f063105160a282a586020a94151c2a3000112f600084bd01190c76191831c8987063c12742e1869a0b82160c34d058113061a68300897f000425ec2e1069a0a8a25dc34f0611) (q (ReplayFast.packedGroup 6 0xd9414b807901fe0a1417f83590192031415b8387065a06ac1258380804b008c20280110026018c0418087010a01941b880ed03ba02241b2829700f208440898025071607cc07f828506b20d6c15b82ff035606bc0628381070e092c19640258026044c0088211004610140318083010e0214032837101da02241b2829700f200940f88381048e09341c3832d019203ec1794025880a0044009806300ca005408982110046020c043808506e2077414b807906490056042808901060d940d581af0702091c1c340138022101409a822f002607cc0124013811202140088405005a01841b380130756084c011837303ba0a5c0334013810a0044202802d00c2084c011837303ba0a5c03c804700260e3c0178227054e0adc15c82d505f60d6400a8393004e00d41d24015808e0224042836706e603b40ee81370272092404081010736023c02b800f002a02ac12083a2804f02240428367046208cc0628027006e061c0078015027e0e8c120817a806b011c042824b048e04141428080805f0044202802d00c20214009838f01120d9c011837301da0a5c04181ab034e06b41d283a70746092c120839300be03141a28119005d004e202801100460dcc07681dd052e0184042808906ce01e41b98213008e00d40d583a5048e020412581050026031c017828500da0d541688054808f02140f981f10102091c1d240358026031c0248227057200d2017c089010a0d9c03c822303560e941258247020a020417f835b050900b6041802f078a008c008840506e6020c044836b002602141bf81f501da077409a822f02420d6c016402f810602241b58405010a08cc09c802f075e0314061832d0796092c1e981ab00e2014c12c8270805f0044041808506fe07d4044836b004610141b980ed03ba0a5c03c802f068a084402383d100de01c40d581af034e0f4c1ec83d50496091c065832d01020f2c0818285022e0f0a038c4050022020c042834504220dfc0fa802306e6077414b8079026a08bc15b8359005901be041808906d601e411b824100dd011e00a81ad042900be0088083010a0dfc0fa808906d6008c202837301da077414b8079008e00bc11b805300df0c041ec4053845604b4029402f810602241b5823100f208cc09c806707b209c402f837704b20f5414d822707960c5416a8121005e066c1ee800f029e05e41e8406780f20a32023c083080a00441b98023045604b4110820f07aa011c02f83d90522020c044836b01da0774118823303420a8419f834103b604841df83d080bf08cc09c825704e1011e0418221045604b411b8047036e0f64029c26f0521011e041808506fe07d409a822f06720d34016c293004b0a240404023880a00440118063010601841f483da8047004420283e9010602141d68065071100462028231026e0224042802307520da400880c701920e441cf802503660de2012c0230022101404283a901120da4064839f005a0ef41b080c5072a092c1da81fb035604940938083070a021c1ba807903ba014c02a804700de0e8415b835902020092029c02300220ef41b0808501120da40628395080a0ea4064839f04960ed40fd8123078e0b3a024c06b00e20cec02a402d810a02241b480c70722021c1ba81370272003c00a83b3048202a2008c011005704d41178288804b034c1ce4011804a02140118405010602241b4836100be07ec0fb837d077200ac008802d00690046043808506ea02241b4801500220ecc0a08147081500b6042802307520d8407f829501060e14088808706ea08c409b8079058e014c094402b81060214011838501120da409c812d00560e640608023010a020c1c2808906d200b41db802b073210140248345004a0ea412d807f02760e7a024c0850106008c1c2808906d2019c1db804900560e6412e80be8093008c0428067076e0d8402f81f70772020c20281fb06fa087c1d480ff052a00941c28111010e0dd4044836900f2022c1d0836306f203b41368129056a0b7c01a8075001e005402483b30776055c0bb4067810a008c1b0805f03ee0ee4041840503f60df410f83a901fe0a5401283850222021c1ba808906d201e4016808b07420d8c1bc80ed04da0ad41898035001e00541d98177029e066202fc361010a008c1d480ff052a020c1c28111010e0dd4118813700f20a141ad82ff00a703b413f8378804b021401183a901060e14088808706ea02241b48405046201e41128223035606bc1be839f0496091c1b08105050a0d6c17f80eb01d203b41c883a106f208fc0774023880a008c033802501ee014a012c08901061014011805f06da0a6414a839f07d6091c1f180250801019e0448083080a008c02f836d01920e7c04280c5065a092c1f1824906960d8407e829306b20b740334053880a008c16b805303ba0fa41bc405381061014011805f05ae014c07480ed079e0d8c1bc40538112020c202802300be0db407e82d7046201e4042823304da0bfc17a8129060e0d6c265827303b60f84029807305fa0d2c0fe81f906fa015c1f28247001e051c1cf817b046e0f32039c405004603f410f8269073e01cc0448083080a008c02f836d010a09241a8832c80e70a141b040538112020c202802300be0db407e8085035606bc1be839f048e0f241b04023826a08bc1f3808906de014c1f88023018a) (ReplayFast.packedGroup 6 0x2ac17281330511009e0c7806301a20534038803f014e009c042802d02f2099c0b080430432013c03b80ad014212a203bc18f029a06fc042816100be028411d8335063a039a02fc45b096611dc02f846a8077063c0ba807300ba1174217809f088900861588082802300440c7808500e605340b081bf094611b401084aa80230044031818f01a202140a680ed00e202cc172803f008605e40538219011d0046052818f010a01cc008814d01da01c401380a9018201dc01d8090802302fc0a4814d02e20042040c091010201fa056c4a108d20a0c257401980060062052c0a501c1023e10b804e80bb01742264063832607140a6402d804a023c01680c502d602b4055813304090176241805d004a11f2024c001060a012202ec14f01a60334243848308fe015c158847b090a11e40e4848300c6058402e809b010502fe0c4818d002202fc0534073831e01ca009c4af04d6004a079c179007e01c2055c4c3007e02aa02bc30f0692015a073c0d1031e05340df80e680e701cc0a6405783920f7c02b83b081df09bc0d240e7837607140f58042803300cc00c40dd82660102004c00d001210f2067c16308d502ae05580cf0985034e23e847f09021214066847b02c6018c0e48486819b11fc0c78317090d032e012849a818f031c2118003086d0326064842700161062064c003000e10f2063c0070016104203fc09100fe024a062c18f00e1020607a8080815b0b9404240ab831e0952002c0ab0009006e003801a8073002401c408985c202b404440c38016031a051c0030066059c0518018817b0bac041409f8162027c0d8808280df0aa40dd406584de094202bc19502c2012a028c1c9065d01360e480fc8097019405e827b064100e625f8038808705f40cf80ee807f06d4042402d811e063c064806f02fa055c0424027842e086c0be4025834200940af81d103a6056c06181b5014e03740c8817d0196080c047832702f500960d08025004e05f40ad802d03c2071c01f846501a6039c05b849f08e61144035804d091100fe0d0818f02f9009e0f5802500ae068401681c7007e014401380c508e606f42288465063201ac0254027805a085c0f7820104060684013403f842e07bc101835c804f010c013803e804b068402b802d02b605840e38025000e002c20c816f0886111c194831901e61122012c05703420094016817d03d6071c18d4025834205fc0124057819a015c0d0810102fa056c066816102fe0502080c0cd027e06840ad802d042e07840f7822d0406080406e810102f5030e0d082630186097a066c0cd031e125a066c1a102fa00b410b80cd0402023c24b40d38322034a079c311057a09f413b82390516099c12f4005800a0024001841e800b10d40028412804f03cc0134101807e01640ea40dd834208d405e826f0187030c06e802c810f03940e78087067903fe0e081cd059103f60b2806281f70a5414b827481e3027c045405f80d6017a077c1a3014d00d6003803481db042404940ab801a02aa074c2ed0129039e10d821d04c9037610d821d04bd034e0c580a6819f033c13840d1831e0d7c04240cd83de05f2065c17d00de057a064c19d02d1031e0b1832280fb057403e815a80bf073402f838c80970b2c025404d81ca0132062c16d02b5030e08e828e8183034412082e4817f05cc0a540bd84de097a055c0070016103a044c09f000a022204cc059007a042c020404d81320b340264081826203c4020401180220202037c01100dd02a6008813c814f004405e4047800e011a047c18f0299022e05d8088804b00940ad4011826a04b407c8011045608bc0f7401980320aec151408985560252043c30b061209e2042c18f0291020e05d80948103070c0e280bc80ff0334054407d8436075203cc20b021e0a22033c29d05f207b200dc2bf0606006c0338142808300f4020820700d101d607380dd01a9013e02c804e80e709bc038c253049e0434102406f8402077c10b80bc80db029c25d406780a20ffa032c26f0485018e0e0833280c307240dc402f839a00ba02fc1e903710176137824480ab00040e0805480570d3c0e6802a80af002c2204055863e0c141cb814280a7002405884bc80730284011403783821032010c037098a103200fc01f00720082024c1c1054900c61618030808f05940e08143050e00de0e58152806b05940a0402f81ca025c1748278805b06840af402b85ce06e2013c4cf00ba078c0ac402582c20502011c00900f900561d881c90661004e0e78152802308ac0418085025a1014008801300c601940128345002a087c110820f070600ac1c580ff050a0d5c1838291010a0224041836504ae0a841c34015880a004c07b8083010a101401180110026018c043806506e207740448365052e009c1a0802d065a03ec0628015044607cc0f8838b0702091c1348386802b0d6c0418079010a089c1428015071500b6042808901060d9403c802d044e06ac0d7838104960e1a016c083010a00ba013c023080a004400980630106021c042806506e203b40448365052e01e4016832d004e00be0f981f1071609341c04027880a021404180110026019403c8023052e018c0448365010e0dc4076802d065a0774013838b04920a341c3402d81f6031417f402780461014008801300c6020c043808500ca0dc407681dd0112))) (q (ReplayFast.packedGroup 5 0xc140c08183032e005c0a181d901d60b12003c00b00b9000e0048007000610ea005c0890013002c009801b00ba0034010800d0022009424b8495001210f400080390932015c24f400d8026017400f800d0046110401c805309520ab406b82eb003a1164257835308d1008e0068023038200040a2806f063e0c141a181f10652055407d81d7041a06a401384030565009e15182c1055a0bbc17180b100a60cac01480db01b2027403382fd01ee02e40574023804a1294223802b007212c402b84b8803f003422e82ad05c60bac1a384b701ca11b402c801f0889007602c8099007a01e4032401b801610bc0128429085610c400d842d00e610cc21381c10039006e00984210072106200ac0250035002e2468015091e1094012848b0016000418f802308c610e402c82ad05c6007c0408478804700dc248401f8162008c046809b01ae037400f40158912123c013848d031e05240a68161037e0054249400b801610e2013c02509150086008849a803b07240308015025e0c640b081950622012a00dc18f01a201cc04280f30299004e00980110196004c00884970026037c008801b00da020424e84650932127c048809b005d006e0098011092a006c0098011003a10f422884270146126200ec0df014a024c0f380790412042c1698069049e05f4114822d01dd006e0098011092a004c03a80110936127c064800100ad004e00e8077003a004c036808108d2128425684af010e12a2009c01d003600ec21584a108d20594009401b80ea007425d809b0042114c20d801b08ad008603184a08037059406f80a50976024c04d801b05d6025404b80b701c602a4130811b01a9007606f8011004200940488093016a009c018804100b6007403e4031896a11b406480ff096d009e01284b50102032402a4021804201b40408031094a11540e080bb004d00c606f80310382024404d804305d6020c04b844b01ca1182021c30d063a103402783b108e100c623784b10396030c223402180860084038846708aa10a423a843f00f602ec03580330061008606f80110192008402681c10092017a021c0df00a2115421480070085014603a804d81be008425d809b009a1074217843301060ac402b404d81be0594026801b017a1182010c45f086212e40288091061e026c010407581be01fc095813101f201d2040c0df0132024a03bc0250955018e01d80bb088210ac019806280e3002c003841480c70594074404f819e119a021c3c1011500ee0058007082d00ae0058000804f119c01584a68023009c016801101be024c0488085016a020400e8040804f00ec02e8063031e02140a68071004e) (q (ReplayFast.packedGroup 2 0x3c000818f029a03440a48003000a05e40398011091d001601f80c4800700b4000c0090002009422e8003000a0174078848e800b00040128013091d000600680070012003c006800509120114000400d808a00240078013018e1224000c4390812101c227848b001200cc0b2807b000200d400c8151055e) (ReplayFast.packedGroup 1 0x3091e000c000848d004a000c245800500061242002c009001e005400180048003000c0008462800b011c24440038016004c02e40018012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10394 : (runProg 5 (evenMask 217) (s10394,get4 s10394 0) p10394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h73 h74 h83 h85 h89 h101 h114 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u70 := (R u101 (R u69 (R u65 Z227 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 Z233 65) 69) 101)
  have u77 := (R u101 (R u69 (R u65 Z238 65) 69) 101)
  have good : Claims4 f s10394 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R u112 Z2375 112),(R Z5879 u70 70),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z3103 u123 123),(R (R Z7556 u61 61) u125 125),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1532 32),Z3632,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z1937,Z5064,Z1937,Z1937⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R u48 Z2458 48),(R (R Z6805 u61 61) u125 125),(R (R Z191 u66 66) u67 67)⟩,⟨Z993,(R u112 (R u96 Z3310 96) 112),(R (R (R Z7781 u61 61) u105 105) u125 125),Z993⟩,⟨(R u32 Z1628 32),Z3735,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u101 Z2015 101),Z5133,(R u101 Z2015 101),(R u101 Z2015 101)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z2673,(R (R (R (R Z7021 u61 61) u70 70) u105 105) u125 125),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R (R Z1198 u71 71) u85 85),Z3372,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R (R Z1735 u33 33) u50 50),Z3832,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2144,Z5185,Z2144,Z2144⟩⟩,⟨⟨Z622,(R (R Z2835 u115 115) u117 117),(R (R (R (R Z7172 u61 61) u71 71) u123 123) u125 125),Z622⟩,⟨(R u74 Z1347 74),Z3488,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z1818,Z3884,Z1818,Z1818⟩,⟨(R u112 Z2273 112),Z5272,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u112 Z2389 112),(R (R (R Z6447 u61 61) u83 83) u125 125),(R u1 Z41 1)⟩,⟨(R u112 (R u96 Z823 96) 112),(R (R Z3207 u122 122) u125 125),(R (R (R Z7596 u61 61) u83 83) u125 125),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1558 96),Z3644,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u101 Z1951 101),Z5070,(R u101 Z1951 101),(R u101 Z1951 101)⟩⟩,⟨⟨(R Z268 u5 5),(R u112 Z2472 112),(R (R Z6855 u61 61) u125 125),(R Z268 u5 5)⟩,⟨(R Z1040 u83 83),Z3323,(R (R (R Z7822 u61 61) u105 105) u125 125),(R Z1040 u83 83)⟩,⟨(R u32 Z1642 32),Z3760,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2041 48),Z5143,(R u48 Z2041 48),(R u48 Z2041 48)⟩⟩,⟨⟨Z519,(R u118 Z2775 118),(R (R (R (R Z7036 u61 61) u70 70) u123 123) u125 125),Z519⟩,⟨(R u32 Z1221 32),Z3399,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z3857,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2203,Z5217,Z2203,Z2203⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R (R Z2864 u54 54) u55 55),(R (R (R Z7382 u61 61) u105 105) u125 125),(R (R Z721 u70 70) u77 77)⟩,⟨(R u32 Z1419 32),Z3503,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z1845,Z4763,Z1845,Z1845⟩,⟨(R u112 Z2286 112),Z5304,(R u112 Z2286 112),(R u112 Z2286 112)⟩⟩⟩,⟨⟨⟨Z152,(R u48 Z2404 48),(R (R Z6718 u70 70) u83 83),Z152⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z3261 u125 125),(R (R (R (R Z7631 u61 61) u83 83) u122 122) u125 125),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1575 32),Z3672,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u118 (R u101 Z1958 101) 118),Z5083,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R u112 Z2483 112),(R (R (R Z6882 u61 61) u122 122) u125 125),(R (R Z321 u3 3) u5 5)⟩,⟨(R u21 Z1101 21),Z3328,(R (R (R Z7841 u61 61) u122 122) u125 125),(R u21 Z1101 21)⟩,⟨(R u96 Z1648 96),Z3764,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2064 112),Z5147,(R u112 Z2064 112),(R u112 Z2064 112)⟩⟩,⟨⟨Z565,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R (R Z7136 u61 61) u71 71) u125 125),Z565⟩,⟨(R u96 Z1245 96),Z3434,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3874,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2224,Z5258,Z2224,Z2224⟩⟩,⟨⟨Z739,Z2891,(R (R (R Z7397 u61 61) u123 123) u125 125),Z739⟩,⟨(R u96 Z1450 96),Z3613,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z1856,Z4904,Z1856,Z1856⟩,⟨(R u48 Z2350 48),Z5459,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R u112 Z2431 112),(R (R (R Z6730 u61 61) u70 70) u125 125),(R Z164 u3 3)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u48 (R u32 Z3284 32) 48),(R (R Z7758 u61 61) u125 125),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1582 32),Z3699,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z1999 u37 37),Z5110,(R Z1999 u37 37),(R Z1999 u37 37)⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),(R (R Z2649 u50 50) u51 51),(R (R (R (R Z6970 u61 61) u70 70) u83 83) u125 125),(R (R Z403 u70 70) u71 71)⟩,⟨(R u21 Z1159 21),Z3339,(R (R (R (R Z7852 u61 61) u122 122) u123 123) u125 125),(R u21 Z1159 21)⟩,⟨(R u96 Z1655 96),Z3827,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5173,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩⟩,⟨⟨(R u74 Z593 74),Z2822,(R (R (R (R Z7157 u61 61) u71 71) u105 105) u125 125),(R u74 Z593 74)⟩,⟨Z1322,Z3454,Z1322,Z1322⟩,⟨(R (R Z1812 u97 97) u115 115),Z3878,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2255 48),Z5264,(R u48 Z2255 48),(R u48 Z2255 48)⟩⟩,⟨⟨Z777,(R (R Z3023 u51 51) u57 57),(R (R (R Z7500 u61 61) u83 83) u125 125),Z777⟩,⟨(R (R (R Z1516 u77 77) u85 85) u125 125),Z3617,(R (R (R Z1516 u77 77) u85 85) u125 125),(R (R (R Z1516 u77 77) u85 85) u125 125)⟩,⟨Z1869,Z4932,Z1869,Z1869⟩,⟨(R u48 Z2361 48),Z5743,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u112 Z2378 112),(R (R (R Z6097 u61 61) u70 70) u125 125),(R u1 Z36 1)⟩,⟨(R u112 (R u96 Z813 96) 112),(R Z3104 u122 122),(R (R (R Z7563 u55 55) u61 61) u125 125),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1533 32),Z3639,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z1942,Z5065,Z1942,Z1942⟩⟩,⟨⟨Z261,(R u48 Z2462 48),(R Z6808 u83 83),Z261⟩,⟨Z999,Z3317,(R (R (R Z7793 u55 55) u61 61) u125 125),Z999⟩,⟨(R u32 Z1633 32),Z3756,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u101 Z2017 101),Z5138,(R u101 Z2017 101),(R u101 Z2017 101)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R Z2675 u114 114) u115 115),(R (R (R Z7026 u61 61) u70 70) u125 125),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1209 32),Z3384,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z1736 u33 33) u50 50),Z3849,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u74 Z2177 74),Z5186,(R u74 Z2177 74),(R u74 Z2177 74)⟩⟩,⟨⟨Z628,(R (R Z2836 u115 115) u117 117),(R (R (R Z7331 u61 61) u83 83) u125 125),Z628⟩,⟨Z1360,Z3495,Z1360,Z1360⟩,⟨Z1821,Z3885,Z1821,Z1821⟩,⟨(R u112 Z2275 112),Z5280,(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u112 Z2390 112),(R (R Z6566 u61 61) u125 125),(R u1 Z42 1)⟩,⟨(R (R Z906 u17 17) u50 50),Z3211,(R (R (R Z7604 u61 61) u83 83) u125 125),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1559 96),Z3647,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u118 (R u101 Z1953 101) 118),Z5071,(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩⟩,⟨⟨Z308,(R u112 Z2476 112),(R (R (R Z6868 u61 61) u105 105) u125 125),Z308⟩,⟨Z1041,Z3325,(R (R (R (R Z7829 u55 55) u61 61) u105 105) u125 125),Z1041⟩,⟨(R u96 Z1644 96),Z3761,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2045 48),Z5144,(R u48 Z2045 48),(R u48 Z2045 48)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R u118 Z2776 118),(R (R (R Z7067 u61 61) u71 71) u125 125),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1236 96),Z3424,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z3861,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2204,Z5224,Z2204,Z2204⟩⟩,⟨⟨Z735,(R Z2865 u55 55),(R (R Z7387 u61 61) u125 125),Z735⟩,⟨(R u32 Z1430 32),Z3505,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z1847,Z4773,Z1847,Z1847⟩,⟨Z2295,Z5305,Z2295,Z2295⟩⟩⟩,⟨⟨⟨Z158,(R u48 Z2405 48),(R Z6721 u70 70),Z158⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u48 (R u32 Z3274 32) 48),(R (R (R (R Z7632 u61 61) u83 83) u123 123) u125 125),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1576 32),Z3675,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u118 Z1967 118),Z5091,(R u118 Z1967 118),(R u118 Z1967 118)⟩⟩,⟨⟨Z354,(R u112 Z2485 112),(R (R (R Z6883 u61 61) u123 123) u125 125),Z354⟩,⟨(R u118 Z1134 118),Z3331,(R (R (R Z7842 u61 61) u123 123) u125 125),(R u118 Z1134 118)⟩,⟨(R u96 Z1649 96),Z3794,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2067 112),Z5152,(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩,⟨⟨(R Z588 u10 10),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z7138 u71 71) u105 105),(R Z588 u10 10)⟩,⟨(R u121 (R u89 Z1284 89) 121),Z3437,(R u121 (R u89 Z1284 89) 121),(R u121 (R u89 Z1284 89) 121)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3875,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2233,Z5259,Z2233,Z2233⟩⟩,⟨⟨Z740,Z2959,(R (R (R Z7452 u61 61) u77 77) u125 125),Z740⟩,⟨(R u96 Z1451 96),Z3614,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z1858,Z4910,Z1858,Z1858⟩,⟨(R u48 Z2351 48),Z5658,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),(R u112 Z2432 112),(R (R Z6741 u71 71) u105 105),(R Z165 u3 3)⟩,⟨Z989,(R u112 (R u96 Z3300 96) 112),(R (R (R Z7765 u55 55) u61 61) u125 125),Z989⟩,⟨(R u96 Z1602 96),Z3703,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2002 u55 55),Z5116,(R Z2002 u55 55),(R Z2002 u55 55)⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z2651 u50 50) u51 51),(R (R Z6997 u55 55) u70 70),(R u74 Z501 74)⟩,⟨(R u21 Z1160 21),Z3351,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u96 Z1656 96),Z3829,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5178,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩⟩,⟨⟨(R u74 Z606 74),Z2823,(R (R (R Z7162 u61 61) u71 71) u125 125),(R u74 Z606 74)⟩,⟨Z1325,Z3455,Z1325,Z1325⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3879,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2260 48),Z5265,(R u48 Z2260 48),(R u48 Z2260 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3052,(R (R Z7530 u61 61) u125 125),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1521 32),Z3618,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z1870,Z5007,Z1870,Z1870⟩,⟨(R u48 Z2362 48),Z5744,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u112 Z2386 112),(R (R (R Z6346 u61 61) u77 77) u125 125),(R u1 Z38 1)⟩,⟨(R u112 (R u96 Z819 96) 112),(R (R Z3182 u54 54) u61 61),(R (R (R Z7565 u61 61) u122 122) u125 125),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1534 32),Z3641,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z1948 u37 37) u54 54),Z5068,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩⟩,⟨⟨Z262,(R u48 Z2468 48),(R (R (R Z6817 u61 61) u83 83) u125 125),Z262⟩,⟨Z1030,Z3318,(R (R (R Z7795 u61 61) u122 122) u125 125),Z1030⟩,⟨(R u32 Z1636 32),Z3758,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2028 u71 71),Z5139,(R Z2028 u71 71),(R Z2028 u71 71)⟩⟩,⟨⟨Z512,(R (R Z2677 u114 114) u115 115),(R (R (R (R Z7033 u55 55) u61 61) u70 70) u125 125),Z512⟩,⟨(R u32 Z1215 32),Z3395,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z1737 u33 33) u50 50),Z3852,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u74 Z2180 74),Z5197,(R u74 Z2180 74),(R u74 Z2180 74)⟩⟩,⟨⟨Z634,(R (R Z2839 u115 115) u117 117),(R (R Z7361 u61 61) u125 125),Z634⟩,⟨Z1380,Z3498,Z1380,Z1380⟩,⟨Z1822,Z4751,Z1822,Z1822⟩,⟨(R u112 Z2279 112),Z5293,(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u48 Z2402 48),(R (R (R Z6700 u55 55) u61 61) u125 125),(R u1 Z45 1)⟩,⟨(R (R Z908 u17 17) u50 50),(R (R Z3235 u55 55) u61 61),(R (R (R (R Z7617 u61 61) u83 83) u105 105) u125 125),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1560 96),Z3649,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u101 Z1955 101),Z5072,(R u101 Z1955 101),(R u101 Z1955 101)⟩⟩,⟨⟨Z309,(R u112 Z2478 112),(R (R Z6873 u61 61) u125 125),Z309⟩,⟨(R u53 (R u21 Z1046 21) 53),Z3326,(R (R (R (R Z7831 u61 61) u105 105) u122 122) u125 125),(R u53 (R u21 Z1046 21) 53)⟩,⟨(R u96 Z1646 96),Z3762,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2048 48),Z5145,(R u48 Z2048 48),(R u48 Z2048 48)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R u118 Z2780 118),(R (R (R Z7094 u61 61) u71 71) u125 125),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1238 96),Z3427,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z3866,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2205,Z5247,Z2205,Z2205⟩⟩,⟨⟨Z736,(R Z2866 u54 54),(R (R (R Z7394 u55 55) u61 61) u125 125),Z736⟩,⟨(R u32 Z1432 32),Z3506,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z1848,Z4779,Z1848,Z1848⟩,⟨(R (R Z2319 u37 37) u61 61),Z5306,(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩⟩⟩,⟨⟨⟨Z159,(R u48 Z2411 48),(R Z6722 u70 70),Z159⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u48 (R u32 Z3280 32) 48),(R (R Z7740 u61 61) u125 125),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1578 32),Z3680,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z1977,Z5097,Z1977,Z1977⟩⟩,⟨⟨Z378,(R u112 Z2487 112),(R Z6949 u70 70),Z378⟩,⟨(R u118 Z1139 118),Z3335,(R (R (R (R Z7850 u55 55) u61 61) u122 122) u125 125),(R u118 Z1139 118)⟩,⟨(R u96 Z1650 96),Z3799,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2073 112),Z5160,(R u112 Z2073 112),(R u112 Z2073 112)⟩⟩,⟨⟨Z590,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R (R Z7144 u61 61) u71 71) u125 125),Z590⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z3439,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3876,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2238 u105 105) u123 123),Z5260,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩⟩,⟨⟨Z749,(R (R Z2967 u50 50) u57 57),(R (R (R Z7460 u61 61) u77 77) u125 125),Z749⟩,⟨(R u96 Z1456 96),Z3615,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z1860,Z4916,Z1860,Z1860⟩,⟨(R u48 Z2352 48),Z5712,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩⟩,⟨⟨⟨Z187,(R u112 Z2433 112),(R (R (R Z6747 u61 61) u71 71) u125 125),Z187⟩,⟨Z990,(R u112 (R u96 Z3306 96) 112),(R (R (R Z7767 u61 61) u122 122) u125 125),Z990⟩,⟨(R u96 Z1607 96),Z3704,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u101 Z2004 101),Z5122,(R u101 Z2004 101),(R u101 Z2004 101)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z2671,(R (R (R Z7000 u61 61) u70 70) u125 125),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z3352,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨(R u96 Z1658 96),Z3830,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5183,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩⟩,⟨⟨Z616,Z2833,(R (R (R (R Z7169 u55 55) u61 61) u71 71) u125 125),Z616⟩,⟨(R u89 (R u74 Z1336 74) 89),Z3456,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3880,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2261 48),Z5266,(R u48 Z2261 48),(R u48 Z2261 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3054,(R (R Z7538 u61 61) u125 125),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1522 32),Z3619,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z5058,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨(R u48 Z2363 48),Z5745,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u112 Z2387 112),(R (R (R Z6445 u61 61) u83 83) u125 125),(R u1 Z39 1)⟩,⟨(R u112 (R u96 Z822 96) 112),(R Z3184 u54 54),(R (R (R Z7566 u61 61) u123 123) u125 125),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1535 32),Z3642,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z1950 u54 54),Z5069,(R Z1950 u54 54),(R Z1950 u54 54)⟩⟩,⟨⟨Z263,(R u48 Z2471 48),(R (R Z6847 u61 61) u125 125),Z263⟩,⟨Z1031,Z3319,(R (R (R Z7796 u61 61) u123 123) u125 125),Z1031⟩,⟨(R u32 Z1640 32),Z3759,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2039 48),Z5140,(R u48 Z2039 48),(R u48 Z2039 48)⟩⟩,⟨⟨Z518,(R u118 Z2774 118),(R (R (R (R Z7035 u61 61) u70 70) u122 122) u125 125),Z518⟩,⟨(R u32 Z1218 32),Z3397,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1749,Z3855,Z1749,Z1749⟩,⟨Z2189,Z5211,Z2189,Z2189⟩⟩,⟨⟨(R Z697 u10 10),Z2840,(R (R Z7369 u61 61) u125 125),(R Z697 u10 10)⟩,⟨(R u89 Z1389 89),Z3500,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z1828,Z4757,Z1828,Z1828⟩,⟨(R u112 Z2281 112),Z5303,(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩⟩,⟨⟨⟨Z141,(R u48 Z2403 48),(R Z6717 u70 70),Z141⟩,⟨Z920,(R (R Z3260 u123 123) u125 125),(R (R (R (R Z7629 u55 55) u61 61) u83 83) u125 125),Z920⟩,⟨(R u96 Z1561 96),Z3651,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u118 (R u101 Z1956 101) 118),Z5077,(R u118 (R u101 Z1956 101) 118),(R u118 (R u101 Z1956 101) 118)⟩⟩,⟨⟨Z310,(R u112 Z2480 112),(R (R (R Z6880 u55 55) u61 61) u125 125),Z310⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z3327,(R (R (R (R Z7832 u61 61) u105 105) u123 123) u125 125),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u96 Z1647 96),Z3763,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2050 48),Z5146,(R u48 Z2050 48),(R u48 Z2050 48)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R (R (R Z7106 u61 61) u71 71) u83 83) u125 125),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1242 96),Z3433,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1765,Z3868,Z1765,Z1765⟩,⟨Z2209,Z5253,Z2209,Z2209⟩⟩,⟨⟨Z737,(R u118 Z2867 118),(R (R (R Z7396 u61 61) u122 122) u125 125),Z737⟩,⟨(R u96 Z1446 96),Z3524,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z1854,Z4854,Z1854,Z1854⟩,⟨(R (R (R Z2344 u77 77) u105 105) u125 125),Z5368,(R (R (R Z2344 u77 77) u105 105) u125 125),(R (R (R Z2344 u77 77) u105 105) u125 125)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R u112 Z2428 112),(R (R Z6724 u70 70) u105 105),(R Z163 u3 3)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u48 (R u32 Z3283 32) 48),(R (R (R Z7753 u61 61) u105 105) u125 125),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1581 32),Z3684,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z1995,Z5100,Z1995,Z1995⟩⟩,⟨⟨Z379,Z2628,(R (R Z6961 u70 70) u83 83),Z379⟩,⟨Z1148,Z3337,(R (R (R (R Z7851 u55 55) u61 61) u123 123) u125 125),Z1148⟩,⟨(R u96 Z1653 96),Z3823,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2074 112),Z5167,(R u112 Z2074 112),(R u112 Z2074 112)⟩⟩,⟨⟨(R Z591 u10 10),Z2821,(R (R (R Z7154 u55 55) u71 71) u105 105),(R Z591 u10 10)⟩,⟨Z1307,Z3452,Z1307,Z1307⟩,⟨Z1796,Z3877,Z1796,Z1796⟩,⟨(R u48 Z2247 48),Z5263,(R u48 Z2247 48),(R u48 Z2247 48)⟩⟩,⟨⟨Z769,(R (R Z3020 u51 51) u57 57),(R (R (R Z7478 u61 61) u77 77) u125 125),Z769⟩,⟨(R u21 Z1480 21),Z3616,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z1866,Z4926,Z1866,Z1866⟩,⟨(R u48 Z2360 48),Z5720,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u48 Z2456 48),Z6796,(R (R Z188 u66 66) u67 67)⟩,⟨Z992,(R u112 (R u96 Z3309 96) 112),(R (R (R Z7768 u61 61) u123 123) u125 125),Z992⟩,⟨(R u32 Z1627 32),Z3706,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u101 Z2006 101),Z5127,(R u101 Z2006 101),(R u101 Z2006 101)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z2672,(R (R (R Z7008 u61 61) u70 70) u125 125),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R (R Z1196 u83 83) u85 85),Z3357,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1712,Z3831,Z1712,Z1712⟩,⟨Z2136,Z5184,Z2136,Z2136⟩⟩,⟨⟨Z621,(R (R Z2834 u115 115) u117 117),(R (R (R (R Z7171 u61 61) u71 71) u122 122) u125 125),Z621⟩,⟨(R u89 (R u74 Z1341 74) 89),Z3465,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3881,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2269 112),Z5267,(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z3101 u122 122) u123 123),(R (R (R Z7551 u61 61) u105 105) u125 125),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1523 32),Z3620,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z1924,Z5062,Z1924,Z1924⟩,⟨(R u48 Z2364 48),Z5746,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10394 ok10394)
