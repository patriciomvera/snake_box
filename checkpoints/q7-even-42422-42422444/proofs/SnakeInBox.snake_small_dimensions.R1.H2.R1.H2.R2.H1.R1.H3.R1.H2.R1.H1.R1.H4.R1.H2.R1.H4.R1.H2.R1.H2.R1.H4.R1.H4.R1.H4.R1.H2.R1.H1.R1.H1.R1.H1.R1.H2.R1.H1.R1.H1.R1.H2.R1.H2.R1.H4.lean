import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s17112 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1107996569813041226) (lf 286731) (lf 286731)) (node (lf 30239992635415) (lf 137452510462026) (lf 30239992635415) (lf 30239992635415)) (lf 68727060930605) (lf 9372026936926361485336)) (node (node (lf 17043571204107) (lf 693631315408535564) (lf 17043571204107) (lf 17043571204107)) (lf 1564849) (lf 2105599) (lf 9298275998224501112872)) (node (node (lf 828750302635278472) (lf 78073111085070) (lf 828750302635278472) (lf 828750302635278472)) (lf 14832738507) (lf 3195187) (lf 9372081028500401651824)) (node (node (lf 100617059377319) (lf 84670180851738) (lf 100617059377319) (lf 100617059377319)) (lf 6376087627) (lf 3473789) (lf 88521021095962))) (node (node (node (lf 11208417415) (lf 17249026170) (lf 11208417415) (lf 11208417415)) (lf 8120639541) (lf 69826975031351) (lf 7822230220953321111580)) (node (node (lf 927837191354310790) (lf 111060070252556) (lf 927837191354310790) (lf 927837191354310790)) (lf 1745097) (lf 3449251) (lf 7822338320538517733428)) (node (node (lf 10404369013426366930954) (lf 91269531746326) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 5436448841) (lf 3342663) (lf 88519813791752)) (node (node (lf 12550791341) (lf 852004) (lf 12550791341) (lf 12550791341)) (lf 6241869853) (lf 7895963147455695224848) (lf 10804936740))) (node (node (node (lf 110512261243017) (lf 9127100424) (lf 110512261243017) (lf 110512261243017)) (lf 16845873339) (lf 69827377979499) (lf 6715398556030482104350)) (node (node (lf 5704491033) (lf 693632414920163342) (lf 5704491033) (lf 5704491033)) (lf 1646665) (lf 3178773) (lf 9298122883533751631926)) (node (node (lf 990895282853224588) (lf 1107967979624955926) (lf 990895282853224588) (lf 990895282853224588)) (lf 14765719765) (lf 3375457) (lf 88520082227212)) (node (node (lf 11745419407) (lf 909835981346619442) (lf 11745419407) (lf 11745419407)) (lf 17114587343) (lf 6198817661073102192664) (lf 11141390374))) (node (node (node (lf 24740957888523) (lf 9127690248) (lf 24740957888523) (lf 24740957888523)) (lf 16980091037) (lf 138555311210682) (lf 9371927861033094037534)) (node (node (lf 118207768879251) (lf 9529868302) (lf 118207768879251) (lf 118207768879251)) (lf 58829174300683) (lf 3359007) (lf 9298276015816687157320)) (node (node (lf 1319071) (lf 909811792090644506) (lf 1319071) (lf 1319071)) (lf 9076798002144061472918) (lf 3178869) (lf 1125988427059118094)) (node (node (lf 1378131176279400482) (lf 16778215474) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 2105553) (lf 7822230218754297856024) (lf 17247928370)))) (node (node (node (node (lf 1204359) (lf 17247928424) (lf 1204359) (lf 1204359)) (node (lf 65424633159703) (lf 950376) (lf 65424633159703) (lf 65424633159703)) (lf 17181843664) (lf 7895918118056491204636)) (node (node (lf 25840603750411) (lf 9395535884) (lf 25840603750411) (lf 25840603750411)) (lf 1548465) (lf 3162371) (lf 9371765739143089799212)) (node (node (lf 1269787) (lf 137448483930126) (lf 1269787) (lf 1269787)) (lf 1695823) (lf 3522871) (lf 725157614459142152)) (node (node (lf 100067236438150) (lf 137449289236506) (lf 100067236438150) (lf 100067236438150)) (lf 104576584825608357357895706) (lf 1144046255204073507) (lf 891801247240732698))) (node (node (node (lf 22541666230281) (lf 639585917232857096) (lf 22541666230281) (lf 22541666230281)) (lf 12416639145) (lf 1144050661371592886) (lf 8043618171436002656284)) (node (node (lf 26939175854089) (lf 9396125708) (lf 26939175854089) (lf 26939175854089)) (lf 1630279) (lf 3178761) (lf 9150666023434607001652)) (node (node (lf 120409073901723) (lf 10066739222) (lf 120409073901723) (lf 120409073901723)) (lf 14027448521) (lf 3342667) (lf 1157507577001721868)) (node (node (lf 1523886) (lf 16509747236) (lf 1523886) (lf 1523886)) (lf 14832853197) (lf 7379517363785671557136) (lf 17247830052))) (node (node (node (lf 7379454317793297612932) (lf 9127215112) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4094124085) (lf 68727732002875) (lf 7822230222052832739358)) (node (node (lf 151738242007064) (lf 78068681310222) (lf 151738242007064) (lf 151738242007064)) (lf 12101532535098593320968) (lf 3211543) (lf 7896134307331279798330)) (node (node (lf 86441664369572614550798350) (lf 747682203089272858) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 7986667591) (lf 3539297) (lf 725164211931660302)) (node (node (lf 3288703017) (lf 111057922768946) (lf 3288703017) (lf 3288703017)) (lf 1827037) (lf 7600770210677578252312) (lf 1157560355305472038))) (node (node (node (lf 42334217805837) (lf 137448081276936) (lf 42334217805837) (lf 42334217805837)) (lf 8523341855) (lf 68727329366077) (lf 7822230227550390878248)) (node (node (lf 100615985488019) (lf 7453376396575170412558) (lf 100615985488019) (lf 100615985488019)) (lf 12175328513094859710474) (lf 3178789) (lf 9372062994310682837068)) (node (node (lf 303139) (lf 84670180376602) (lf 303139) (lf 303139)) (lf 8120901717) (lf 3252619) (lf 747686058896179222)) (node (node (lf 64324987412517) (lf 108858899759174) (lf 64324987412517) (lf 64324987412517)) (lf 66528037642313) (lf 9297969744653746339864) (lf 108862456528966)))) (node (node (node (node (lf 1155205) (lf 1056876) (lf 1155205) (lf 1155205)) (node (lf 135802102669463) (lf 137447141703788) (lf 135802102669463) (lf 135802102669463)) (lf 68727597867061) (lf 6715371533333206204444)) (node (node (lf 9961593105863934074890) (lf 76973062111244) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 1515681) (lf 3252619) (lf 9150666019036560490540)) (node (node (lf 50029725442059) (lf 747680004066017302) (lf 50029725442059) (lf 50029725442059)) (lf 122609439695047) (lf 3408193) (lf 747686057956655112)) (node (node (lf 57727112241161) (lf 91267250044964) (lf 57727112241161) (lf 57727112241161)) (lf 122610245001371) (lf 7895891089861657165840) (lf 88521021685786))) (node (node (node (lf 1188972293469110281) (lf 78074452492296) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 16711622837) (lf 66528440393833) (lf 8043744272225569259548)) (node (node (lf 79724190736521) (lf 1125976880844800012) (lf 79724190736521) (lf 79724190736521)) (lf 179226167328839) (lf 3244301) (lf 7896107283534492270646)) (node (node (lf 981886983952629915) (lf 891795196571336726) (lf 981886983952629915) (lf 981886983952629915)) (lf 16174948553) (lf 3227987) (lf 747686058225090572)) (node (node (lf 11068532865974057410572) (lf 108862791794726) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 16980353181) (lf 8043618164838932889616) (lf 17247928356))) (node (node (node (lf 1812045835) (lf 108860778528776) (lf 1812045835) (lf 1812045835)) (lf 8389107757) (lf 69827243499579) (lf 7600878300367170224158)) (node (node (lf 30238650343447) (lf 78073110495246) (lf 30238650343447) (lf 30238650343447)) (lf 119310502125705) (lf 3424537) (lf 8855419042361449857082)) (node (node (lf 8191210140627843104918) (lf 84670180261914) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 135804250415303) (lf 3260771) (lf 141296774037518)) (node (node (lf 7583703057) (lf 1126010965704917042) (lf 7583703057) (lf 7583703057)) (lf 1826977) (lf 6715371531134182948888) (lf 111055640870945))) (node (node (node (lf 112711552868493) (lf 7453124193896525578252) (lf 112711552868493) (lf 112711552868493)) (lf 17114325179) (lf 140754468700348) (lf 7600878305864728363048)) (node (node (lf 7896026205551489900690) (lf 891790799330131982) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 13826097355) (lf 3326245) (lf 9150566962934502342742)) (node (node (lf 1315075283132653602) (lf 108861986488346) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 14564384969) (lf 3449251) (lf 891801246972297238)) (node (node (lf 12617973941) (lf 13288505414) (lf 12617973941) (lf 12617973941)) (lf 1621361844068098088) (lf 9371765728147973521432) (lf 108862456627270)))) (node (node (node (node (lf 13355786375) (lf 1319028) (lf 13355786375) (lf 13355786375)) (lf 1107989974287311014) (lf 1675407238955171892) (lf 7822194192156302082076)) (node (node (lf 783713206245908614) (lf 1125976880844259340) (lf 783713206245908614) (lf 783713206245908614)) (lf 2105505) (lf 3318163) (lf 7600878309163263246382)) (node (node (lf 50031738740763) (lf 10066624534) (lf 50031738740763) (lf 50031738740763)) (lf 8191291231262545068174) (lf 3162439) (lf 141296371826696)) (node (node (lf 96768366002312) (lf 7785037860) (lf 96768366002312) (lf 96768366002312)) (lf 1126021967399051418) (lf 6346391609265000529936) (lf 1107974029354909722))) (node (node (node (lf 92918464454789) (lf 693629116385280008) (lf 92918464454789) (lf 92918464454789)) (lf 1531963) (lf 113643749955257345633878072) (lf 6641584558137745408030)) (node (node (lf 7674638256168252833928) (lf 7453160223793056235534) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 117661570236615) (lf 3375377) (lf 9371900852629469298742)) (node (node (lf 1946378253) (lf 82470620692502) (lf 1946378253) (lf 1946378253)) (lf 22683533396) (lf 3359067) (lf 88520082128908)) (node (node (lf 1433647) (lf 11140956198) (lf 1433647) (lf 1433647)) (lf 14967070927) (lf 6641530511643681980440) (lf 1157533967026012198))) (node (node (node (lf 5033385995) (lf 909801899304763400) (lf 5033385995) (lf 5033385995)) (lf 16980091067) (lf 140204578660539) (lf 9371783745845017919518)) (node (node (lf 1252047979033067543) (lf 91268994875406) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 58829979623499) (lf 3277083) (lf 9372026955618059157562)) (node (node (lf 270367) (lf 747682207518474266) (lf 270367) (lf 270367)) (lf 135804116066455) (lf 3211625) (lf 10805690382)) (node (node (lf 11879686313) (lf 884786) (lf 11879686313) (lf 11879686313)) (lf 1810593) (lf 7822194189957278826520) (lf 17247830066))) (node (node (node (lf 918828891648401540) (lf 675616913275142156) (lf 918828891648401540) (lf 918828891648401540)) (lf 516145) (lf 2105473) (lf 9371846801737359360040)) (node (node (lf 1253401) (lf 78072574181390) (lf 1253401) (lf 1253401)) (lf 59928551710733) (lf 3309863) (lf 9298276023513268551766)) (node (node (lf 10846928735012546469922) (lf 10335617050) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 16711885001) (lf 3244411) (lf 141297311350806)) (node (node (lf 12617973941) (lf 111058459885642) (lf 12617973941) (lf 12617973941)) (lf 8255266891) (lf 7896134288639582126104) (lf 111061479784522))))) (node (node (node (node (node (lf 17314365450) (lf 10805411944) (lf 17314365450) (lf 17314365450)) (node (lf 65424633258023) (lf 884840) (lf 65424633258023) (lf 65424633258023)) (lf 62129722466349) (lf 9372080980121890029592)) (node (node (lf 25839664226315) (lf 84671790792716) (lf 25839664226315) (lf 25839664226315)) (lf 1564833) (lf 2105597) (lf 9372080988917983051816)) (node (node (lf 972878685320454294) (lf 1125977980356362254) (lf 972878685320454294) (lf 972878685320454294)) (lf 13758980237) (lf 3277107) (lf 9372081032898448162936)) (node (node (lf 819750800968704134) (lf 1107970178648211482) (lf 819750800968704134) (lf 819750800968704134)) (lf 8255135819) (lf 3506557) (lf 747686059164614682))) (node (node (node (lf 13355901063) (lf 630578721601978376) (lf 13355901063) (lf 13355901063)) (lf 8120639529) (lf 1684412239320891446) (lf 8043591149838238384156)) (node (node (lf 1187857) (lf 909804098328018956) (lf 1187857) (lf 1187857)) (lf 1646725) (lf 3482023) (lf 9371864822732938641460)) (node (node (lf 10404369013426501148682) (lf 909809593067388950) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 5436416017) (lf 3424585) (lf 1125988426656464904)) (node (node (lf 12483674284) (lf 7785480228) (lf 12483674284) (lf 12483674284)) (lf 6241820749) (lf 6715398548333900709904) (lf 108862456250404))) (node (node (node (lf 6198790635083801870468) (lf 91268592222216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16845889723) (lf 69827377979483) (lf 7895990176750040891422)) (node (node (lf 5704687641) (lf 693632415188598798) (lf 5704687641) (lf 5704687641)) (lf 57729796874311) (lf 3277077) (lf 9372026953419035902006)) (node (node (lf 1302559) (lf 1125982378402873366) (lf 1302559) (lf 1302559)) (lf 1761367) (lf 3473761) (lf 1107974028415385612)) (node (node (lf 12819226767) (lf 108858631045170) (lf 12819226767) (lf 12819226767)) (lf 14966972575) (lf 6420178589958019465240) (lf 17248337958))) (node (node (node (lf 24740957921293) (lf 74774576201736) (lf 24740957921293) (lf 24740957921293)) (lf 4228341815) (lf 139654822838458) (lf 9372026940224896368670)) (node (node (lf 118208171548823) (lf 78073110609934) (lf 118208171548823) (lf 118208171548823)) (lf 58829979607051) (lf 3408159) (lf 9372081006510169096264)) (node (node (lf 1319069) (lf 84669375070234) (lf 1319069) (lf 1319069)) (lf 5973401673) (lf 3277173) (lf 725164212468531222)) (node (node (lf 1378133375302656034) (lf 1126035154961088562) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 1712289) (lf 7896017195049270280216) (lf 141303753916466)))) (node (node (node (node (lf 9798992004) (lf 141303753916520) (lf 9798992004) (lf 9798992004)) (node (lf 93696104730989123407757334) (lf 16778215528) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 17181843632) (lf 8043492070646436053020)) (node (node (lf 43432789794827) (lf 91268860657676) (lf 43432789794827) (lf 43432789794827)) (lf 1548449) (lf 3195139) (lf 8043618180232095678508)) (node (node (lf 17044376608779) (lf 1125977980356427790) (lf 17044376608779) (lf 17044376608779)) (lf 43435743043599) (lf 3473723) (lf 725162012505718792)) (node (node (lf 1384489) (lf 1107970178648277018) (lf 1384489) (lf 1384489)) (lf 138003542139083) (lf 5829855753602429288464) (lf 909815645750247450))) (node (node (node (lf 40133852274697) (lf 7305550239107557474312) (lf 40133852274697) (lf 40133852274697)) (lf 12416639129) (lf 136356019486902) (lf 9297996768450533867548)) (node (node (lf 44531361882121) (lf 76973599457292) (lf 44531361882121) (lf 44531361882121)) (lf 47834058006599) (lf 3211529) (lf 9372026952319524274228)) (node (node (lf 120409073868947) (lf 82471157121046) (lf 120409073868947) (lf 120409073868947)) (lf 16174948559) (lf 3457357) (lf 725164211797442572)) (node (node (lf 1417261) (lf 16778215460) (lf 1417261) (lf 1417261)) (lf 14832853149) (lf 7896026197850478526480) (lf 1318948))) (node (node (node (lf 7379454317793767399558) (lf 74774575726600) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 4094124077) (lf 68727731871803) (lf 7896017198347805163550)) (node (node (lf 151738242203672) (lf 891790796242845710) (lf 151738242203672) (lf 151738242203672)) (lf 14027399367) (lf 3277079) (lf 8043744288718243676218)) (node (node (lf 86441664369572614550765582) (lf 84665751076890) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 5839052823) (lf 3162467) (lf 88520215789582)) (node (node (lf 3288702993) (lf 13556596786) (lf 3288702993) (lf 3288702993)) (lf 1827033) (lf 7895918115857467949080) (lf 1125991177113255974))) (node (node (node (lf 9887652997286160605194) (lf 1125974681821544456) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 12819325111) (lf 114852675792889672121417788) (lf 8855247895680004816936)) (node (node (lf 118209782145171) (lf 891790798524825614) (lf 118209782145171) (lf 118209782145171)) (lf 12175328519691929477130) (lf 3195173) (lf 9372081008709192351820)) (node (node (lf 319523) (lf 1107970178647736346) (lf 319523) (lf 319523)) (lf 8120901705) (lf 3309943) (lf 1157516373765963798)) (node (node (lf 7852171315) (lf 13288407110) (lf 7852171315) (lf 7852171315)) (lf 66528037642281) (lf 7379517368183718068248) (lf 108862456561734)))) (node (node (node (node (lf 9597689991) (lf 2105452) (lf 9597689991) (lf 9597689991)) (node (lf 135802505322663) (lf 16509747316) (lf 135802505322663) (lf 135802505322663)) (lf 68727329169461) (lf 7379454319987958022172)) (node (node (lf 9961593105864873598986) (lf 9395650572) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 2105529) (lf 3260675) (lf 9298239971626505338924)) (node (node (lf 50031738724379) (lf 82466727821334) (lf 50031738724379) (lf 50031738724379)) (lf 113813078204559) (lf 3473729) (lf 88519813251080)) (node (node (lf 57727112224777) (lf 111055640870948) (lf 57727112224777) (lf 57727112224777)) (lf 138003407790235) (lf 8043465042451602014224) (lf 10805788698))) (node (node (node (lf 1188989886728896521) (lf 675614714251886600) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 12416524441) (lf 66528306077753) (lf 9298140883638609985564)) (node (node (lf 97316510998665) (lf 675618011847245838) (lf 97316510998665) (lf 97316510998665)) (lf 118211393167559) (lf 3326221) (lf 9371846809433940754486)) (node (node (lf 981886983818403986) (lf 909809595080851478) (lf 981886983818403986) (lf 981886983818403986)) (lf 6107619413) (lf 3277139) (lf 88520081686540)) (node (node (lf 11879686285) (lf 111061815083046) (lf 11879686285) (lf 11879686285)) (lf 6376087639) (lf 7896107262643771342864) (lf 91270270042150))) (node (node (node (lf 5033271307) (lf 891787500795248648) (lf 5033271307) (lf 5033271307)) (lf 8389107741) (lf 67627146502203) (lf 7896044219945569435678)) (node (node (lf 47830836387863) (lf 1107963581577854990) (lf 47830836387863) (lf 47830836387863)) (lf 14564270217) (lf 3522841) (lf 9150566947541339553850)) (node (node (lf 8191210140627843104910) (lf 1107970178647621658) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 119311441649815) (lf 3309923) (lf 891801246435426318)) (node (node (lf 11879702701) (lf 7248609330) (lf 11879702701) (lf 11879702701)) (lf 1810649) (lf 7379454317788934766616) (lf 111061479538738))) (node (node (node (lf 112711552966797) (lf 78074720927756) (lf 112711552966797) (lf 112711552966797)) (lf 12819292335) (lf 14093889002893308837950) (lf 7896026211044618059816)) (node (node (lf 7896026202252887867526) (lf 909805197034340366) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 14631403723) (lf 3162407) (lf 9298140915524447191126)) (node (node (lf 1315079681179164706) (lf 111061009776666) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 14564384921) (lf 3539321) (lf 1157533965952270358)) (node (node (lf 12617973941) (lf 137452242026566) (lf 12617973941) (lf 12617973941)) (lf 1621357445551554600) (lf 8043618169236979400728) (lf 1107994370789785670)))) (node (node (node (node (lf 10134610055) (lf 2105460) (lf 10134610055) (lf 10134610055)) (lf 1107989974287310998) (lf 2023543) (lf 7895981168451274506268)) (node (node (lf 927828394321764486) (lf 891789699013197836) (lf 927828394321764486) (lf 927828394321764486)) (lf 9445588753034933305504) (lf 3326211) (lf 7896026217641687826484)) (node (node (lf 50031738707979) (lf 82471157006358) (lf 50031738707979) (lf 50031738707979)) (lf 999913480378728590) (lf 3211591) (lf 88519813726216)) (node (node (lf 101166412513416) (lf 135247849472036) (lf 101166412513416) (lf 101166412513416)) (lf 1126020867820175514) (lf 7600770206279531741200) (lf 1157560354500165658))) (node (node (node (lf 92919001325701) (lf 693629116653715464) (lf 92919001325701) (lf 92919001325701)) (lf 67623924949019) (lf 1153058410315055288) (lf 6715371534432717832222)) (node (node (lf 10403111059) (lf 82472901722126) (lf 10403111059) (lf 10403111059)) (lf 113263121064070) (lf 3440913) (lf 8043744286519220420662)) (node (node (lf 85837127663781805736280076) (lf 10067181590) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 22683533398) (lf 3440987) (lf 141296640294924)) (node (node (lf 11879702695) (lf 11141021734) (lf 11879702695) (lf 11879702695)) (lf 14967070879) (lf 6715317487938654404632) (lf 909818394999078950))) (node (node (node (lf 1155085) (lf 74774039298056) (lf 1155085) (lf 1155085)) (lf 12685058221) (lf 139654890217690) (lf 7896107270340352737310)) (node (node (lf 1252047979033116695) (lf 891790796242960398) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 58829040082955) (lf 3375389) (lf 9372080998813587701818)) (node (node (lf 270365) (lf 747682207786909722) (lf 270365) (lf 270365)) (lf 1108007568621101254) (lf 3285391) (lf 17248141326)) (node (node (lf 11879686289) (lf 7785513010) (lf 11879686289) (lf 11879686289)) (lf 1777873) (lf 8043555118842196099096) (lf 10805411890))) (node (node (node (lf 918828892453732493) (lf 675616916899020812) (lf 918828892453732493) (lf 918828892453732493)) (lf 499761) (lf 1056895) (lf 9150503887250951602216)) (node (node (lf 1677910025) (lf 9530310670) (lf 1677910025) (lf 1677910025)) (lf 12249124504285802504204) (lf 3326247) (lf 9372081016405773746266)) (node (node (lf 1324083581899038754) (lf 84670180818970) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 14564270233) (lf 3391869) (lf 10805755926)) (node (node (lf 1499191) (lf 13556875338) (lf 1499191) (lf 1499191)) (lf 62129722712141) (lf 8043708241229526974488) (lf 13557309514))))) (node (node (node (node (node (lf 1106053) (lf 17247862888) (lf 1106053) (lf 1106053)) (node (lf 65424633258007) (lf 7785513064) (lf 65424633258007) (lf 65424633258007)) (lf 68726792233005) (lf 6641539521041959993372)) (node (node (lf 25840603766799) (lf 891789696731217932) (lf 25840603766799) (lf 25840603766799)) (lf 2105535) (lf 2105593) (lf 7822230229749414133804)) (node (node (lf 7969822190145161576584) (lf 9530408974) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 121509793849485) (lf 3309875) (lf 725156514947497992)) (node (node (lf 95668787273862) (lf 10335715354) (lf 95668787273862) (lf 95668787273862)) (lf 6107521051) (lf 3383707) (lf 88521021210650))) (node (node (node (lf 13356032135) (lf 76974940848136) (lf 13356032135) (lf 13356032135)) (lf 8120639513) (lf 139654621749462) (lf 8043600157037493141532)) (node (node (lf 9346855575561) (lf 9396092940) (lf 9346855575561) (lf 9346855575561)) (lf 1745101) (lf 3514795) (lf 8855392017465150701620)) (node (node (lf 120407060603027) (lf 82470351814678) (lf 120407060603027) (lf 120407060603027)) (lf 7583965201) (lf 3195211) (lf 725157614727577612)) (node (node (lf 1425580) (lf 884772) (lf 1425580) (lf 1425580)) (lf 8389369885) (lf 7527082309176361648144) (lf 111061479538724))) (node (node (node (lf 7379382255801213173892) (lf 909801896485994504) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16845856923) (lf 69827377979451) (lf 6715425577628246376478)) (node (node (lf 5704687645) (lf 84671925010446) (lf 5704687645) (lf 5704687645)) (lf 44535120453641) (lf 3293461) (lf 9372062982216054931510)) (node (node (lf 17044242358287) (lf 10067279894) (lf 17044242358287) (lf 17044242358287)) (lf 5973401671) (lf 3490145) (lf 1125988426924900364)) (node (node (lf 105015105872015) (lf 13288128562) (lf 105015105872015) (lf 105015105872015)) (lf 778329) (lf 6641539518842936737816) (lf 91270270582822))) (node (node (node (lf 42333143965709) (lf 1125974681821478920) (lf 42333143965709) (lf 42333143965709)) (lf 4228341791) (lf 2072701) (lf 9297933724652820332584)) (node (node (lf 100615582834823) (lf 1107963581577969678) (lf 100615582834823) (lf 100615582834823)) (lf 12175328519692063703115) (lf 3440927) (lf 9150666036628746534988)) (node (node (lf 1319065) (lf 84669643505690) (lf 1319065) (lf 1319065)) (lf 8120901719) (lf 3309941) (lf 88520752660502)) (node (node (lf 1378133375436873762) (lf 909835983359918150) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 9445732885817342951584) (lf 8043591147639215128600) (lf 137449758998578)))) (node (node (node (node (lf 9463472261) (lf 141304022384744) (lf 9463472261) (lf 9463472261)) (node (lf 101717107859607) (lf 950380) (lf 101717107859607) (lf 101717107859607)) (lf 140753663295664) (lf 9371657643955939688476)) (node (node (lf 43433863536651) (lf 909804095509250060) (lf 43433863536651) (lf 43433863536651)) (lf 2105533) (lf 3219847) (lf 9150503889449974857772)) (node (node (lf 32437673631771) (lf 693636812966674454) (lf 32437673631771) (lf 32437673631771)) (lf 114912858300615) (lf 3506491) (lf 725164211529007112)) (node (node (lf 22542605918217) (lf 91266444738596) (lf 22542605918217) (lf 22542605918217)) (lf 121510733373595) (lf 6198790635077291409424) (lf 88521021653018))) (node (node (node (lf 40134926016521) (lf 7453124191697502322696) (lf 40134926016521) (lf 40134926016521)) (lf 16711622839) (lf 139654554370230) (lf 9371783744745506291740)) (node (node (lf 82209907429036952849072140) (lf 9396191244) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 179225630408775) (lf 3293449) (lf 9298276004821570879540)) (node (node (lf 837756402579759250) (lf 1107967979624480790) (lf 837756402579759250) (lf 837756402579759250)) (lf 14027448465) (lf 3162451) (lf 88520081571852)) (node (node (lf 59927477723173) (lf 1126035154961088548) (lf 59927477723173) (lf 59927477723173)) (lf 14832804045) (lf 9371765723749927010320) (lf 2105380))) (node (node (node (lf 7379454317793767399556) (lf 1125974681821003784) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 4094074925) (lf 69827243630683) (lf 8043591150937750011934)) (node (node (lf 151738242203676) (lf 78072305188878) (lf 151738242203676) (lf 151738242203676)) (lf 14564270279) (lf 3293463) (lf 9298122885732774887482)) (node (node (lf 87421577519247) (lf 84669374955546) (lf 87421577519247) (lf 87421577519247)) (lf 7986667543) (lf 3195235) (lf 747686058359308302)) (node (node (lf 3288670225) (lf 111058459639858) (lf 3288670225) (lf 3288670225)) (lf 1827025) (lf 8043492068447412797464) (lf 1157562554328760358))) (node (node (node (lf 9887797121270329483274) (lf 639588115316588556) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12819325103) (lf 114852675792886373586534460) (lf 9150395800859894513704)) (node (node (lf 6715326495144419672198) (lf 891790798793261070) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12175328519692063694858) (lf 3260709) (lf 9372026969911710318676)) (node (node (lf 417827) (lf 891797395594592282) (lf 417827) (lf 417827)) (lf 8120901657) (lf 3408249) (lf 88520752775190)) (node (node (lf 7852171301) (lf 108859436630086) (lf 7852171301) (lf 7852171301)) (lf 62129453998121) (lf 7600878297068635340824) (lf 13288874054)))) (node (node (node (node (lf 10134560903) (lf 17247928428) (lf 10134560903) (lf 10134560903)) (node (lf 135801968320663) (lf 16778215540) (lf 135801968320663) (lf 135801968320663)) (lf 1675407239156768820) (lf 6641602571436743295004)) (node (node (lf 113809185431687) (lf 76973598982156) (lf 113809185431687) (lf 113809185431687)) (lf 1450145) (lf 3285391) (lf 9372026947921477763116)) (node (node (lf 32437673615371) (lf 891795194289356822) (lf 32437673615371) (lf 32437673615371)) (lf 122609439694991) (lf 3522881) (lf 909815644542287880)) (node (node (lf 828759099802173576) (lf 7248166948) (lf 828759099802173576) (lf 828759099802173576)) (lf 1126021967399051466) (lf 5829873768000938803216) (lf 17248239642))) (node (node (node (lf 1188989886728962057) (lf 675614717875765256) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 16711622825) (lf 113643749955258445950812216) (lf 9371927859933582409756)) (node (node (lf 7674638256168252850316) (lf 675618012786769934) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 113812943986823) (lf 3211535) (lf 9371864823832450269238)) (node (node (lf 981886983952621714) (lf 909809595349286934) (lf 981886983952621714) (lf 981886983952621714)) (lf 185823505596500) (lf 3293523) (lf 891801246301208588)) (node (node (lf 12684992653) (lf 91266713714726) (lf 12684992653) (lf 12684992653)) (lf 8523603999) (lf 9372026932528314974224) (lf 141298384650278))) (node (node (node (lf 1812062219) (lf 909801898499457032) (lf 1812062219) (lf 1812062219)) (lf 12685107373) (lf 13946297033705294348346) (lf 8043618172535514284062)) (node (node (lf 47832447000599) (lf 1125977980355772430) (lf 47832447000599) (lf 47832447000599)) (lf 972891882211819656) (lf 3195163) (lf 9298140900131284402234)) (node (node (lf 8191210140627843072142) (lf 1125984577425539098) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 135804250415255) (lf 3342691) (lf 909815644944941070)) (node (node (lf 11879702697) (lf 852018) (lf 11879702697) (lf 11879702697)) (lf 1810641) (lf 7895963151853741735960) (lf 111059332055090))) (node (node (node (lf 774704907479523460) (lf 639588120685297676) (lf 774704907479523460) (lf 774704907479523460)) (lf 12819226783) (lf 1153061709118423230) (lf 9371765736944066543656)) (node (node (lf 7896026205551489900678) (lf 111060204470286) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 14631420107) (lf 3211559) (lf 9371927891819419615318)) (node (node (lf 1315079681447600162) (lf 909811794909413402) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 14564368585) (lf 3187075) (lf 909815645481811990)) (node (node (lf 1507509) (lf 111057923014730) (lf 1507509) (lf 1507509)) (lf 8255283307) (lf 7896107267041817853976) (lf 1157560357452955718)))) (node (node (node (node (lf 11208351879) (lf 17248993398) (lf 11208351879) (lf 11208351879)) (lf 8120639543) (lf 69827109511223) (lf 6862999529118679597084)) (node (node (lf 927837190414786694) (lf 108861046964236) (lf 927837190414786694) (lf 927837190414786694)) (lf 14295867593) (lf 3350935) (lf 8043618184630142189620)) (node (node (lf 10404224882845128286218) (lf 1125982378402283542) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 999913480378695822) (lf 3260743) (lf 10805641224)) (node (node (lf 828759099802173576) (lf 13288128548) (lf 828759099802173576) (lf 828759099802173576)) (lf 1126021967331803290) (lf 7895918111459421437968) (lf 91270269943844))) (node (node (node (lf 110511187370117) (lf 84671522357256) (lf 110511187370117) (lf 110511187370117)) (lf 11585104751533025091610) (lf 140754200232120) (lf 7379454321087469649950)) (node (node (lf 10335994003) (lf 693632410356760590) (lf 10335994003) (lf 10335994003)) (lf 117661167575174) (lf 3457297) (lf 8855401025763917086774)) (node (node (lf 846764701413228684) (lf 10067214358) (lf 846764701413228684) (lf 846764701413228684)) (lf 1744981) (lf 3539291) (lf 10805673996)) (node (node (lf 11879702671) (lf 135251071254566) (lf 11879702671) (lf 11879702671)) (lf 14967038159) (lf 7895909108658213191704) (lf 91270270484518))) (node (node (node (lf 15944059559947) (lf 9127657480) (lf 15944059559947) (lf 15944059559947)) (lf 12684992669) (lf 139654890217658) (lf 7896134291938117009438)) (node (node (lf 87421443301523) (lf 909805195020877838) (lf 87421443301523) (lf 87421443301523)) (lf 58829979639883) (lf 3391773) (lf 9298239987019668127816)) (node (node (lf 270361) (lf 91269800181786) (lf 270361) (lf 270361)) (lf 999917878962077846) (lf 3482023) (lf 88520216444942)) (node (node (lf 16174686381) (lf 135247849947186) (lf 16174686381) (lf 16174686381)) (lf 2105561) (lf 7895990173451506008088) (lf 1318962))) (node (node (node (lf 918828892453707908) (lf 82472767504396) (lf 918828892453707908) (lf 918828892453707908)) (lf 96718788214909369626001440) (lf 1056893) (lf 9298239969427482083368)) (node (node (lf 84628054252200188107210760) (lf 1125977980356329486) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 14027432139) (lf 3457325) (lf 9298276037806919712880)) (node (node (lf 1324087979945549858) (lf 1107970178648178714) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 16711884953) (lf 3416479) (lf 17248206870)) (node (node (lf 31339772698647) (lf 111058459918410) (lf 31339772698647) (lf 31339772698647)) (lf 68726792478765) (lf 8043744270026546003992) (lf 17248632906))))) (node (node (node (node (node (lf 1204357) (lf 2105448) (lf 1204357) (lf 1204357)) (node (lf 34638307581975) (lf 137447141638248) (lf 34638307581975) (lf 34638307581975)) (lf 13577380161132188794928) (lf 6715326497336932417564)) (node (node (lf 43432789811215) (lf 76972793561100) (lf 43432789811215) (lf 43432789811215)) (lf 1548473) (lf 2105585) (lf 9150395803058917769260)) (node (node (lf 972878685320454280) (lf 135249460641806) (lf 972878685320454280) (lf 972878685320454280)) (lf 990906280989769868) (lf 3326259) (lf 1157502079175065608)) (node (node (lf 100066833784966) (lf 135250265948186) (lf 100066833784966) (lf 100066833784966)) (lf 8255135771) (lf 3539327) (lf 141297579343898))) (node (node (node (lf 1122313) (lf 5682236760618164142088) (lf 1122313) (lf 1122313)) (lf 12416639157) (lf 139654621749430) (lf 9371765730346996776988)) (node (node (lf 26939175854093) (lf 76973599424524) (lf 26939175854093) (lf 26939175854093)) (lf 116561924391044) (lf 3547567) (lf 8043744285419708792884)) (node (node (lf 120407194820755) (lf 82470620250134) (lf 120407194820755) (lf 120407194820755)) (lf 14027448525) (lf 3244363) (lf 725162012774154252)) (node (node (lf 1523884) (lf 950308) (lf 1523884) (lf 1523884)) (lf 14832853205) (lf 7822230214356251344912) (lf 10805379108))) (node (node (node (lf 7379454313395251101828) (lf 74773770420232) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1126004373065261210) (lf 68727732002907) (lf 6862999530218191224862)) (node (node (lf 151736094523416) (lf 693632415725469710) (lf 151736094523416) (lf 151736094523416)) (lf 57729259986953) (lf 3326229) (lf 9372080996614564446262)) (node (node (lf 86441664369572614550798358) (lf 137449020801046) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 6376054855) (lf 3514795) (lf 725162012908371982)) (node (node (lf 855780697969049742) (lf 111057654333490) (lf 855780697969049742) (lf 855780697969049742)) (lf 106390194915959185433296928) (lf 7379409281792660979736) (lf 141298385190950))) (node (node (node (lf 42334217707533) (lf 9127755784) (lf 42334217707533) (lf 42334217707533)) (lf 4228309023) (lf 68727732084845) (lf 7527082322370501181480)) (node (node (lf 118209782161559) (lf 1125977980355887118) (lf 118209782161559) (lf 118209782161559)) (lf 12175256455500821782538) (lf 3490079) (lf 9298276018015710412876)) (node (node (lf 1319057) (lf 10335174682) (lf 1319057) (lf 1319057)) (lf 5973385289) (lf 3342709) (lf 141297310793750)) (node (node (lf 3557187621) (lf 111063962566726) (lf 3557187621) (lf 3557187621)) (lf 23757406242) (lf 8855247886883911794712) (lf 909835987185123398)))) (node (node (node (node (lf 1122437) (lf 1319020) (lf 1122437) (lf 1122437)) (node (lf 135802102669479) (lf 16778215532) (lf 135802102669479) (lf 135802102669479)) (lf 68727597867093) (lf 6641584557038233780252)) (node (node (lf 43433863667727) (lf 76972793675788) (lf 43433863667727) (lf 43433863667727)) (lf 1515697) (lf 3227907) (lf 9298140892434703007788)) (node (node (lf 50029859676187) (lf 84672461881366) (lf 50029859676187) (lf 50029859676187)) (lf 114912858300559) (lf 3350935) (lf 88519813136392)) (node (node (lf 57727112241189) (lf 11140382756) (lf 57727112241189) (lf 57727112241189)) (lf 138003676356811) (lf 6715299469142098378768) (lf 141297579786266))) (node (node (node (lf 40134926082057) (lf 639585920856735752) (lf 40134926082057) (lf 40134926082057)) (lf 12416622761) (lf 2039929) (lf 7896107269240841109532)) (node (node (lf 82209907429036952849055752) (lf 137448349712396) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 179226167279687) (lf 3178765) (lf 9372080995515052818484)) (node (node (lf 981871590655615122) (lf 1125982378402398230) (lf 981871590655615122) (lf 981871590655615122)) (lf 14027432137) (lf 3195219) (lf 141296639705100)) (node (node (lf 59926403915789) (lf 11140481062) (lf 59926403915789) (lf 59926403915789)) (lf 14832738461) (lf 7896044212248988041232) (lf 10805477412))) (node (node (node (lf 1006739467) (lf 891787499989942280) (lf 1006739467) (lf 1006739467)) (lf 8389107765) (lf 69827243630651) (lf 7379517371482252951582)) (node (node (lf 1237015) (lf 9529753614) (lf 1237015) (lf 1237015)) (lf 13490512009) (lf 3326231) (lf 9371909862027747311674)) (node (node (lf 105014031999119) (lf 10335059994) (lf 105014031999119) (lf 105014031999119)) (lf 65426780905495) (lf 3228003) (lf 88520215904270)) (node (node (lf 7583703081) (lf 1107996566926999602) (lf 7583703081) (lf 7583703081)) (lf 2105567) (lf 6641584554839210524696) (lf 108862456250418))) (node (node (node (lf 112710479126669) (lf 7305550241306580729868) (lf 112710479126669) (lf 112710479126669)) (lf 12819325087) (lf 1153060609606779068) (lf 7379517376979811090472)) (node (node (lf 7895918115861830975622) (lf 108861181181966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 120410416455883) (lf 3309861) (lf 9372081013107238862932)) (node (node (lf 10773132750418941878306) (lf 891797395863027738) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 14564384981) (lf 3424633) (lf 141297310908438)) (node (node (lf 12617973941) (lf 13288439878) (lf 12617973941) (lf 12617973941)) (lf 66527500509225) (lf 8043600154838469885976) (lf 17248600134)))) (node (node (node (node (lf 11208302727) (lf 135250735710316) (lf 11208302727) (lf 11208302727)) (lf 855785096552431766) (lf 1675405039931916340) (lf 6715389547731715719196)) (node (node (lf 113811198828687) (lf 1107962482066341900) (lf 113811198828687) (lf 113811198828687)) (lf 2105521) (lf 3293443) (lf 9372080991117006307372)) (node (node (lf 50029859659787) (lf 82470351699990) (lf 50029859659787) (lf 50029859659787)) (lf 999913480378728646) (lf 3547567) (lf 88519813693448)) (node (node (lf 101166882300070) (lf 409636) (lf 101166882300070) (lf 101166882300070)) (lf 999920078253801626) (lf 6641530507245635469328) (lf 88521021751322))) (node (node (node (lf 84122371432581) (lf 693629112761401352) (lf 84122371432581) (lf 84122371432581)) (lf 16711622809) (lf 113643749955258445145505848) (lf 9372026939125384740892)) (node (node (lf 7674638256168252850312) (lf 7305586271203111387150) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 118211393151111) (lf 3244303) (lf 7896134305132256542774)) (node (node (lf 1286173) (lf 111060741341206) (lf 1286173) (lf 1286173)) (lf 22683500628) (lf 3342675) (lf 909815644810723340)) (node (node (lf 103365905588364) (lf 11140923430) (lf 103365905588364) (lf 103365905588364)) (lf 14967070935) (lf 6346382606463792283672) (lf 891803996489564198))) (node (node (node (lf 5033287691) (lf 111059801817096) (lf 5033287691) (lf 5033287691)) (lf 12685107357) (lf 13946306040904549089338) (lf 9297996769550045495326)) (node (node (lf 47832447049751) (lf 747675610717143054) (lf 47832447049751) (lf 47832447049751)) (lf 1663051) (lf 3244315) (lf 9371927876426256826426)) (node (node (lf 1318945) (lf 747682203894595610) (lf 1318945) (lf 1318945)) (lf 135804653068487) (lf 3178857) (lf 88520216379406)) (node (node (lf 11879702673) (lf 7785480242) (lf 11879702673) (lf 11879702673)) (lf 2105565) (lf 6641602569237720039448) (lf 10805379122))) (node (node (node (lf 918820095555379332) (lf 675616912335618060) (lf 918820095555379332) (lf 918820095555379332)) (lf 17114325167) (lf 1153061708849987774) (lf 7896107275837910876200)) (node (node (lf 7896026205551422750854) (lf 909805197839646734) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1679437) (lf 3260711) (lf 9372026971011221946454)) (node (node (lf 1368103) (lf 84669643948058) (lf 1368103) (lf 1368103)) (lf 14564368537) (lf 3219847) (lf 88520753217558)) (node (node (lf 1540277) (lf 13556842570) (lf 1540277) (lf 1540277)) (lf 7315742795) (lf 8043681219631762702360) (lf 1126008769299300422)))) (node (node (node (node (lf 13355835527) (lf 16778535034) (lf 13355835527) (lf 13355835527)) (lf 3825639449) (lf 66528440148023) (lf 7527082315773431414812)) (node (node (lf 927837191354318991) (lf 909804097522712588) (lf 927837191354318991) (lf 927837191354318991)) (lf 1679561) (lf 3416479) (lf 7822320306140008218676)) (node (node (lf 10404368998033204142090) (lf 747680004871340054) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 5436465169) (lf 3293511) (lf 17248092168)) (node (node (lf 101166882300040) (lf 13556596772) (lf 101166882300040) (lf 101166882300040)) (lf 8389369947) (lf 6715371526736136437776) (lf 141298384551972))) (node (node (node (lf 110512261177481) (lf 74770146426888) (lf 110512261177481) (lf 110512261177481)) (lf 12685107355) (lf 2056315) (lf 7895963155152276619294)) (node (node (lf 3557007385) (lf 693632411296284686) (lf 3557007385) (lf 3557007385)) (lf 117661570228358) (lf 3490065) (lf 9150548930943806783542)) (node (node (lf 990895282853224602) (lf 82471157596182) (lf 990895282853224602) (lf 990895282853224602)) (lf 958549) (lf 3318163) (lf 17248124940)) (node (node (lf 12819226791) (lf 137450094542886) (lf 12819226791) (lf 12819226791)) (lf 14967038111) (lf 8043483061248158040088) (lf 141298385092646))) (node (node (node (lf 24740152582155) (lf 74774576168968) (lf 24740152582155) (lf 24740152582155)) (lf 16980091053) (lf 1144052860663316666) (lf 9298140884738121613342)) (node (node (lf 100615582834835) (lf 78072305303566) (lf 100615582834835) (lf 100615582834835)) (lf 50033081278475) (lf 3522845) (lf 9372026963314640552008)) (node (node (lf 270353) (lf 891797393312727066) (lf 270353) (lf 270353)) (lf 1108007568621101206) (lf 3506545) (lf 1107974028549603342)) (node (node (lf 32439284441139) (lf 950322) (lf 32439284441139) (lf 32439284441139)) (lf 1777825) (lf 6715425574329711493144) (lf 2105394))) (node (node (node (lf 1171471) (lf 693631311784656908) (lf 1171471) (lf 1171471)) (lf 1564861) (lf 1056889) (lf 9372026945722454507560)) (node (node (lf 119309428007049) (lf 9530343438) (lf 119309428007049) (lf 119309428007049)) (lf 114912724082829) (lf 3162419) (lf 9372063014101892137072)) (node (node (lf 1324087980348203042) (lf 10335649818) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1794139) (lf 3441021) (lf 1157560354231730198)) (node (node (lf 34638307680295) (lf 13556940874) (lf 34638307680295) (lf 34638307680295)) (lf 68727060930637) (lf 9371927857734559154200) (lf 111061479882826))))))
set_option maxRecDepth 524288 in
private def p17112 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4c06080a881c7120424383e1052e0a6409f80b90b6a0f741498707005602a6083860080771204243803b014f29a4355403b8a22138c2418481090e1c04129815b027e121437f847907c20a6414b8221017e180401d83c506ca0dac37b86df0976038c0738663007e099c13e814b00fe02d42da80a7015104161ee82990526038408140a7890e12041ee829304f20734053867f0296010433180e3020902a62408487090a1bfc01d836b0dbe0d9437b83c5017e1804110851109c6120c380825302b604fc23c872901c6039c331803f04ce09f40a581cd015219fc02087068077120424284870dfe08842418701082211e42b68435087202fc30083dd05320a4c08381030076134407080df0dee107c01f403b807a00ec25244d19526002a25fc57109a104fe2408487027e1804240848707ba0f5c149828d03e60d0437680c30d55129e09582f4827f2a4c25d84bf01bb033c24384810b12120c38084850dfe11e406e813f01c2037c05d86630c6e1bdc01f842906ca107c10e82670f361f8c087810d14c21b6421a8a8f0ae6082e10584a70a1112fe00584bd87ba0a64149800d020d04fe1eb8299051a12ec05d813e89770a6414983dd0205093e208824e894b121c24084a507d212ea252c4870902129436f44a3894612f2236c48509020d642124403890e120c240846d08061c0225dc3ef0cfd12961f586788807100c34b446d890e120423644a18fc6292c3e4446d87fe101434a440f85260a34142821b030202ec12381a8880f120424186eb090a1ba4149828d03e21ec43514369804a0672111c54b07cd073e1f38a1d05d100fe01f80af87ba0f5c1a040658176112201fc481090e1b0c24286c5007e1acc1f484830d8e1ae42078808807f120424386c309061b1c03286b507fe00fc01384850d8a0a5c149880507d6067c33a40718176002a032c065102a120424286c509061b1c207829d0d71019624084870d86120c36384010d1200fc01383dd07ae0a64149828d053a1ae408385f101822a5a01fc481090a1b1424386c3052e0a4c03883eb0cea067c24084870d861214362807107d619d424186c708f2073c020803f0be216b40ae8325053e1ad41ff806500b602bc25f84a50abe101a032c481090e1b0c24186c707fe1cec0328a910c4d01c61118a9900e1088e24084850d8a0f7414c8293044a088c3f040718e32120424286c50d720da424186c7081e11e421c856f094212ec24386c3100a0ffc35a84010d120a5c14681cf036e016c03885ad02be11b2111c223044a19d402085f0839f073c0e88675007e16b254cc481090e1b0c24186c7053a1ad41ff880488db0c94057424f849e11b254bc62700e605023f0c1070be11ec620887e103ce1ec2269c4a709a5137626e856c952b15d42a54a9387ba0a641498103002a041a548c3d705320a340a04a8f851a0a1424c8246951b015c17445338676124e00185330ab6124a53bc14d025d12a62ba84a889f713ec53b82ae951708045284a8983da05d2543c163027d2a160b183ab07720f92541c3cf07a20a6a206c4870819152625385488e5f12842b74545894a15141e3458189fa15742c044d589aa13262bb84c889af15a426b46fb8e5e1cb414d425b84b607c2080c16502011b6e0b081650b8104160b281048afb15a425b447388f611ca26ec57d09b914c629885798ad215e22a6c4f502f5132e2a683e688a713dc227c55b0995112600a8a728883120c24084410892113c22986fa8883120c24084410dae111c36d4441889a110436a45038a060ab2540c53f0a3d29fe009809a94fb290c2794a7b891e135a24ec49d09f529e627d82b114ef1274290448d891a146c15844b58aee12d2535c30b14d529460b58a5102fd140e28f853f09f11256281849514eb124c0014a73801e002a538c34914df0ac419d8a6d8a3615dc2974a6b87ee28e2293c5690a4d126624184810932116a244c489000529260b58a4889e31274278449989321f7a534c293051a07ca516c003145a05d2260c5750981048602881390241299e1a48a5694cb00540054a6387d2201a530c411081e078c52fca55067114d629f85348aa315441f34a5d87ce0ce42a8c55114b7156c2994a59838e06a227ac3e709ea15dc2a6449987ae0f3c1cb837f090a120c240845d047212640fd8203084e207252bc33b03ca295629a853f0a09126652a816b090a12040f28505093214d419d8a570686109252bc16b03ca141424c85350a061254249833b06861e5440e83490fde008c15f83130eb601540014a5582ee05ac242848105260a1410b842714aa079428284990a6a0cec3be834d103929561018a4a947b0f9c51e81e494a700440054a5189ea123428081e4949f04e40664a4d94361402525c2010efd292610181e4948f15441f34a4589fe290e2ba84e8948307a40f144af8aea12ba50eca1d0a4d28fe0f583e703c628f62a88a3b8ab6140a247c569091d28e650f82ec946f007c005449185d6149c2488a35891e000a50fca1f0a4d28ce5118524944b289427a4a3187ce154c24bc499092e000a517c003145b13a42ba84889457004c0054a298562289e28d8a25891a122e2458002944715dc28d4a218f2a0e143fe4a1f8922153e2a783e6943b15a42a74a1b8aee13d250cc16b02fd07860b681e0942f0a5c1498181032d) (ReplayFast.packedGroup 6 0x9ee0b68a4083c705b40f1417d82d605f20bcc16b02f105ee0b5817a8443059c13d415f802208820a5c15f029511de0b48a888173059c05c40b782ce02da05ac167016904f60b1813c82ab05840aa415182c20542205c487081510262438408820f0594083410382ca040a238c48308e110f6242843c88eb120423b443b890a10ea0a9c16102a511be2408474889b120c237444188ca118221cc27d078e152428a442987ce12f42a5441d84fa145c28a4413829a026a207c0b100f105fe02b8a6a815f288c275409d82d602ba01bc0370fdd00fe11c81ab034d00e60e0801d014100de01b803f090a120c24083dd079e00e4220845b084e109411c837f03f60d0c1ae82150f6a00ee0b68a568073103c1e78037090a12041ee803906ba085421340398fbe05b44108485090210a40fd8215007213840bf403990421f7c270816d14ae28f42268447007500de04e841d006e0bd41bf803910420e4c3ef856d0f2a1d6c0b6833b00aa124a01cc0370072103e01f87c2806f0f3c1f0831d0612103c1e281fb038206a411c83dd06b600dc24184810a220dfc22d4037838206a41468285006e091a207c03f0f7e104c3da409d807e10743e1840f104100e614b8293050a070400e83c5014202740c2821b01d2002c01c819e881f207424184810aa2103c3ad854d14de0dfc28d8a20881f0f841e7831703820f1420781a903f6288411c8510886b194c36480870b5d103e1498285078a10d410d403785260a140e0801d078a061410d840f029a00dc0054435838210e220ec3dd079e0d6c21f803f0f861f7c40e856d02da107424c843506fe134224cc7df02da0f841e78293051a0a1411c8247093207ec10d8a57004202ec1bf800b05ea0c740e084fa893308e43ef816d07c20f3c1e2831d05ea0dfc095812914ae15bc01080f6883b05b421f848509020f5c1e783950ffa10d41c182390de2107437a43c5838200740c4403f807e126441040a7848a06a201fc7ef02d61214240803f084a0d0c053817f878a1342053c485090200fc21381fb02d61f7c2da8a3c807f00fc0d4817f014d126624c8479848a1106241848108b905fe0bb8285052608641ee83cf06b60a5c0dc81c7094a05ac0bb847902fe13e429f851f050a0a4c10c83dd079e0d6c24284a10d7e121c35e8a63055d029e0bb83dd079e0d6c24c87ef035206e40538821079e0f5c24c8399090e1214220843506921e6c3f1823b070e1b4c36883eb06c900fe0bb8a8f048a00fa2dac3f5102516b61bf82f28aab288c280451b848a117a209c7c902da1ee4241848107ba0f3c1ad85550562146c2bb85010a5e0cec19b837f0826078c11c83c508be1f32209c48509061f1c21884130df1162651382ac814f203405387d889eb05a427a457b869e0ac2026c055009912de00b8a72814f12dc05344238862108a0bac16902e915ce1c984988adf20743ef82050ef915b62a8881c8abf0e4c22d45558aaa1f222a6c54d0fdd15561a487b88aa30d243f7454d86161ff2288c7df02da20743f78a670fbd07960b681e48a1315dc28d82ac89f7053401bc0ef006e026227ac17509d30f9c54a84e889c729e450c44358906120421a83c50d9e110c36644e186961df225ec57509d205c221ac483090210d4365429982da28f201bc4bd05320f8414b803689a3204c19d83f50aa101ae09c806a89770c2417a44b784761e3a01fc3dd079e1fbc1ad803e894b006c252403f850a0a4c10c848310421f0c40e87df02d6080c1a4803f0d8211142218a56894312dc25087f4896f0d2425b44b983722942250c34d0ee5107620e8a5688f311e43b584a1040a1ed2203c487090a120c20344b786961dfa252c0bb029a03da24fc0bb029a04d2247c551067500de01b80b888f3128410182090edd029e3df80a714a21f62235c4f502f910e600d814d014110d637984450de910462aa83e6880f1bf433e83ef0db9100e0098a72878b1144225803a86d71a2c222868e86cb05ac2a6404d828a024c001848f096d012e0268005009509ee0ed80b4815b052427085850972136c056827b02750cbe19783a907c905060b1814085f7094c235429d86420bea127c01b013107e60018a7b0239073600d8070815f13ec0be403b89061204242870300760f841ee8293051a093c05786ef039a0fa41f586e30d060b540208603018607e2133c307054d093e01d8483090212143818267049d09e60e081a884cf120c24084850e0600ec14b8293039a0fac34182cf033d093e37183e9039b20243d4848309020a4c14681cc84430c0c03b41f983f21aba0e6c1f903da1aba0a5c1d1064a02b209fc00d0015038e0d5807c81bb0b3c02440a9815218d431681190c1902a60548659021e1b5a054c113021a1982053c7bf1016080c3ec403b890e12041eb8299051a04fc01d81410c6d00ee01d80cf090e12041ee829905260a3408180a68077052c09f8487090200ec39480dd089202a407186ed053a1b7a06ec481090e04fc3948293051a0374053c60103de02fc355403b80761204243813f051a0a5c0db869507c20a6403181af0b6a1d9c05a80b9089206940d380bb03822a3c3cf403b8902121c01d849f0af6120c38083a5090a1bfc23c824f014d052e09f848709020a5c1468407036e1a5420180690e75039e1bf83388153121c24083dd0532)) (q (ReplayFast.packedGroup 6 0x16f41848039013e026c3d981b900261c4c2fcc18d02f6180427945bd83561e842de81b903821ecc2fc84eb1436101c3eb45f983561ecc0b8818f0fad16f63d0829102ce058414a8099049e007c009801d0eda1f3c38981950f6606342de84eb0b0916f60b081651446286c158817d01aa035c2e045bb82ce05840b285f90b22021c2e5433186621022137c0db0562133c2904151868603e40fd80f2825309bc1dd812902a115ce0b582010cf90386058800d01c201dc2afc25d150d149e05c81d783ae069211ac2350879148e0118359057d0df61be843c81eb173c33480c10c1d03c6078800901e90cbe03e807703b602da01bc037065d13a601b8a8487cb00dc1f2429b806e0a6a0fbc1f703eb0a1c0fa44bb86fe12ea247c2390351121e18182f2890b079c27a428d851a197a241c1af09e91206087862a88f30344324446b809e125a22ec419067214d42b2445b82ea10c62a583388853182406885bc882b181c06985ba881f07ec1a1854687ff05b429143f1848a069a1f0c6a107fe1a921eec16b08d50f3e0c8817a86d318ec33980d30ba10a5e10081e0852728bc2c2428d8daa04343194105896a024201bc0370526041414b867f033d0386006840e81bb290c0b94037820a0a5c1498197033e005c146803707e206dc007810501ba0f841ee83cf05260da415e831b0162294c070804487e3041406e803706d21a040d243ed80b20bb2172ca1f05c90fae012818687af291c142ca3b03c104163d68105103a0a144108169090a12042128343102603743fe83f7091d0a1624080dd090611e422d4105900e204c06e87fd07ee121c242848309021eb440d81690862088c24d8105050a101423383ff10421a441f8845d034219e2142c0dd0ffa204c1fb88070f5a05a411184a1103607b420a4105900e03743fe881307ee1eb40b4854f0a4e206c21884850906041414f82851042119c1f686e0850b204c06e87fd07ee120c240845b08ba0dfc175824500b21e52082c807103610c43d68813090e121424184810dce19ec37284670cf2100441086930d19037614281ab006e204c1eb882107ea1eb40b480dd0032009438f84e90f85037601b87ad02d20a3414b8285036e0fac1eb882110260fd40d588070446290c2a8871f001a002c16780dd020a0af21f5c2850f5a05a40c583d71042204c1fa81ab08510f5e01b82850356120c240845b08ba15cc0d087c30fbe19d40fd85490f590a164098487090a120c149828d0f5a206c14287df03e207a435686a908021a1a142c81b100e1eb401b81a50d56069c409848509020f5c1e78431103a109c50b82851042119c1f581af0e7e0c0c008855f05e50a162418481050a116a2afc68f073113560dc81a488db00840c24285890a1204213842506860dfc24183dd079e11742af823908da0d741e7828502a207ec14982170d8e1b2401d878709aa1d42364c313007113560a280550246135406d46c780761dba236c46d006d157e24184810abd1b1652181748d87005c00546c1836e069a35fc30305e1073e1fb81ce8a130c2c2848a8c8207009415e40e181c2040a340c3e1079e070418d4369852e0a4c15d801906d1101e0c7817a87db0b042428483080e0fb41f486808d7b07b40b9447987ae0f3c1ca8479072d1ae652f81e28d6b063c0b886b394fa05ea349c1a108b9199600c813e87d7121c241866507d61a4a2bbc57705e91abe0a0812e8d570a5c142801f004a071a351c50503c91a5e02a84968d2b006415e468f8256002a345c01900151a261c1833a891f0e0c247406d809e01b22a0c04f0a811a0e2758a1b02f919fe16780368cfb28940be4525948605c2284c5090a4919e60c7819303161f0c38f8017030919d6012818884eb09d40a94041808208cc08346638ef21ddc14d4661869a1582259c4b30a5119660fd81868c6f08140f24179840605e220ac431082918d60ee840c81cf0cf4073462d86860af212cc46308b609642384049801a0122313c1b9143118360c8817c8c07065c02144e989d21612300ca430b0917c619f83368b6b0cf419c45af85960aea2c2c18d02e115ae26480da8a1b147c2b544e789ce14322bbc37f067515d60f481e08ae307ec0c581868adf0e142b6c33f067115a621884168ac7147c1f342e986160ba451982b08ac303ec06c844f14e9157628281e08ab707ac0f0455983c2105c2abc4a109fd01b6052806c8aa70c2c5144551832605c22a6c34306120afa2a5c53509dd15260f385388a8f0cfc0f58543866e29540f04541814a28d4258806c8a7f07a429cc1e10a5729140ba452383ce28b228fc535066d146e16780190089145e17c82e88a2b0e1419d4513804601c2287c30b056102b60ad80ac88ff05b451f40dd801e037214ec3a305390bee23e82fa886f11fc21b413b82b604ea0b8c16902e105ce0b4817282df05a40b740fd82ba03f226fc51709bd139e2a384e68007143c00145078a1e141a267c50f099d131e28784c68967143c25944cd8a7e1332262c53f098912b629f84ac8a23157429544fd8aba13f227dc5710a4513862c2853889b3156c2b144d18ab61362261c55b098512c62b484b0897b15dc2ac44ab8aee12aa250c5750ac1126e2ba855687cf154c1f343c78a860f1a24cc541078d09f6289827c8007126c001414782b2051a0a4c1590291) (ReplayFast.packedGroup 6 0x744054845f103d07460ed83d1050607420edc28b07b211c20e8c46108dd055e231844c81530f44141843f08de0f64145843f089a059c0b0816307c602a414684430b62055c0e581d106d618d4368415782c618a41ec828b087e113436a83a504a6058432a83b504d211ec0ab83e3052a076c20e858708e6106c10f840d0da1087e0ab81650be6059c2d883df05220c9421c836d08761b4a0edc1650be60f7c112821f0da6076c34e427d894609f2146c16102c61144222828c888705840b184430902195a365c16702c60a2c14a81b7002201da360c3490be11aae1b783e48d2b074c0db469387562a1a2afc3ab0abd19de24983388cdf135c08f423183820612024c0b5009202da0edc231087902e60ed80b88c270154001460382d6000a298c16908ee07b41f383fd083113de00782a689cf29d42618a3b019a116e08981e288ab0b3c34a42ed8a520bb20e1c00714ed06f60e181bd053510560f3835b82ea00fe01f81e285cb130c2764265801a28aa121c3f907060ce429884548293090c138846280f7099411e84e7029100061bf816505060f640b1816102ce0a441e8807b072e0e5422d80010c0e0fc412285bd014e04b40dc80bb042e0b940298775082a1eea172c16102c6059439384150e6100060b1816102ce004403b807505ee06ac2de8245025a002404d835b0612203c00083f705c91236003807688b701ec1ec83d1072e0e541f885bd03560dfc1ad80570e96116c19f875c86b71e9422d833f0ffd04ae095804f00ae1cda095c75500a61c9203dc07b07b20f7c1a0409f891a14ba03dc07b0552027c177830907be0a440b3816102c60f8c14a816506fe057c095835b054e0b54537834306960d24393874301e2005410a860286b70a0c14a816702c6057c148828b02561bec03d816102ca0dfc002800706b616cc09682390dae079c0f185050a6a0cec1a1834b01de1c9a1adc007000a04ac0b3816302be01ec154809f06120f7c1e8816102ca02640dc84f701de03b41a1835b03f60854271873089ef04ac0b3816302be01ec04f830906fe1804393412b813e059c0b1815f00f60c241bf812b000a001c00784f70c26059c0b0860705220a540ca8163051605940f78a6f06961da43b2876d0d56079c07a461382c2059430980ee89ef05840b181650b6604b436b82390dca13da095c09f05de059c0b1815f00f60aa41ef828b07c60a541bf82a7036e0b5431e85b3034e04ac11c86d7002a13da31ec29102ce058414a80130c7a181c0cb462f835e05c219ac2b114da0cd2309c34314dd13de02782a907be0f441ae874706961b3401d412b85160a54005812b0d8112160b381610c0d116e0f3845a882b080450c84f909ee14d451d833b06720784062841480f71fb404f82ef02ce058c3498759009e015439e807b035616f440787ab0dce12122d9c5b3009e015439545b38e4a01443a4409f82ce058c0af809f0dde0f7c37486c907a2059c0b0809b00360d7414a86cb052200740ce83e305aa184c337862f0e2216cc3b4466f8e1a1d8c2d9c2c7069616ca317c6e90d96059c0b0809b003a1b2404f86ef07be0f4400d835d052a0a440ce800907c60b540b1837f025a08e43bd834b0db216cc1638712813f1ba40b381610136006c00e8009013e06e436586c902c61edc3b886e30c261e2409686df0f9d16ce0b3816302ca16cc2fa862f0cee017433746ef8dd2059c0b0809b00360a441458283052a198c00e87bd0d961b243f4800902c60dfc377878d02be184a377c16102c604b43eb82390db11ba637487588ddb28640f286eb8372123a374c16702c6057c027873c8dcf0fd43c98393103d17260b081650b92035432e46e581da03bc0fd834300751b8e0b3816302bd14ae0f5852a8d9b059c0b0816302ca1b32370c735009e1d4a36fc23915151b761a582010a8d1b661a582010075166e0b3816101120234041859a8daf1ccc367c04f0e9d1b36214805d06e91b2e0b3816114fd18f60b38165001e010a309c0510e621cd439c83df052205840b183e3052a1c140ce82d503220b1c309810b0c791b260b381610d8f007c189809a8a5714ac0f146ad83ce078a355c70b031a1d92354c73115161cca24ac49503c919be0b38165031600a402587048ba705840b2863d01a2174a2d4c16702ca19bc2f580290b5108be1158186844f08bc11381868b3b053424f80bb025a0eac0a043758b3a03442c8436f86ea0dbc15e46a5885a109c1a8843c8d430f241ea831a8d270c4c1784691895200ca347c34b066d183e1dc831c86570cac204427791c2272c18589c484e309dc13881a884e709cc307447584ee11d2346c2f105ea0aec15f8037876e00da1dfc3bf04e91a1e2338418826709140994681848a118233fc3af028119f601282ba8cf70d64079450b804a0afa27ec4fd0a1519e6193831a88eb0f0423a403581f600d2020c37b008109560d48255034907760dd81dd0349197e11f812d06e309740d3403786e200da120c241034d09ae18082cd07c908a6012865e83b30694135822903b1197e0c28229035209ac319c1a9034a07660ec8255053518ae0b68169132d131e19c84c70a6d060e0c1860f84d606a2303c01d0c0d18260b381610c0f070404c45bd82ce058c2de874f00ae013c3e9815f0e6518061a58a6e8b7b06ac3d0816702c2))) (q (q (ReplayFast.packedGroup 6 0x222236ec9a30092221c0b6833f03d61dac362898d0dba245c05d894d00a20eaa3b5c9a303d60cfc024888702da233402786fb07561dac4a64779817625da3bbc8d10d8a26423b9ca4503c51dbe19f868e8df705b41a58378858b0b140b68049082a079c34f833f092e0144456469f8a6a13140b686fa8867014424b42c583ee079c0b682d7024a105436885670822131428e8433130a0cfc19c83370196033420c841706fe0d141a3815d074211f4223822505e60e24152829f0a7a138434f84d309320b1407e443385ae02ec3b58945067e0ce419b80cb019a106420b837f068a0d1c1d0844708660bd41c483090a7a02c426980fc8ed702ec49d4767852e29341ce475d84020a623adc34f01b51d4627c8a18853305ac14c84108e7f07a41ad473b87260bd2394c1e704020634341c68302e50d6e277850506b514e610081e70a710126154800700911bfe26c823908830dfc22084188dd3063c0b984eb09da286c51d84070dd6078a362c00903b1195e0668111092d188e31583e68c3b063c27784f90be705c42c384068aef0cfc298456b83ce002436944158a0a13bc20a40498d7e0c0c1798049077201fc274439d831e0e7228ec34b150214d42bb86f489ab14043118504897715ac280444b8dea036c0478a18878b0dfc35c439d840205f21bcca290976117a107c20f03110dde06780bc866b000c172c5210a6e17ca0b7c16f12950b4e26a809084bb259c05d892883b318240e083c50336076413c422389e2141c1ad416f8176244a071c1c106f9028e48c80bb129d01be4d283f513550126037804905e60dfc178830904ba028c11180e313b628141638193055a079c0b7422381c6218a051c2f106120bcc1bf825d0c020c3c003822314de0d0c1a482e5055a146428e84a91486296c0518339067a0a9c16a837901c6251450982d313750b9616082c705e60dfc3158007054e28244ea833d03d2139a169c2150855097612e82ad0a3a296c19c833f134d097642082c71341028e003818d0b0a028c019422381c6219a08ac52f0076132408a80da824b13c432b40b183260b1c30e406f80920c0c00382f305e202c419680b7065e0a24092806e82df037428c40e1948e088c5218a3b082902c6003839d00f201dc12e86e88093038402480b1089502ce0f6833f0dfd01f617280ca8093038405d83350c6a002400386bf08960c0c194816701660bcc1bf83b9024a0e341f2807d05a606ac153833d06ee01240c5843102dd13a6194831c89cf0ce452e845d0a5a0ff436240e181c2001c39486350d7e0c0c19482f301c60dfc1dc875d11c62404273833d09ee0b4c1f284e9071601f448581ab07ea13d2273c6d106710eae00184e70a6e0ce2070c3030162001c17983ab01c11ca646888c9117a0cfc0f581370d7e0c0c46a871f86520bcc38cc38f06391c1e0c983ad86da0eb2381c54b0d791c0607d81ed067e064c37fc0cb05ca1af237ec3f708211bee24b80cd02220ce233bc38500b20cfc33b46f987920f5418b43ab875601da37bc3f513dd1bd61a582b0814706ac051807881c70cfc179837f067214b42608a43000e07b407146f38222033204fc34b013e1a3a249c4930d1d1bc61a582ae8c47288c31146ef8d7e0c0c194860f05e50cd646888cb11660c0c1a5833f06691ba654380730dd101be543806f0dd30eac17943af80ea01e41d78a868dcf06cc0d346e585362a0c34ec3df06b91a6e0c7818d105d0bfe17f83e5061a0bc21dbc2f505e20edc1d483988c9b0c4417f464b863a0bc2323c16302ce01d2313c62b044518760b980af815e0ab229cc1e10a7214040d58a1b0c4e0692182c521055d0bfe17f83048c0b09fc14482870436067c0c3441d8c3a107430281130c99107608c841c8c3b187434e810f0c8d19162b385688bbf1a6c32280d30bbd178e371864b01a2178a371c0d701aa171236fc07704ba01e231ac63503ce238a142c173050a13b236cc4f10a0e196236ac1e90cb1155e2ab84188da713bc282865982e6062c32c81e08da314b429b8a430caf141c20a436582d21044278818d0b0a161c1b2465589e21af231ac1e911c10eb62778172874f0e9c1d682f28c532a04311c5350be70ac42bbc3090aed16c60068a64866b0bcc178837f06120cd22d5c18d0b0a05ec2c3c1ab09a9154e52184ff04f514ce1c2805909210a5e0f482968a4f0d6401182bc88c7091423144db83d205ca16dc60308210b6616c82db0ced0a6624e82990dd62862251c417068607ec240c42f085511ee0da8240860b0c141f24473873202a209bc23b070e1ae2071c0cd08ee04dc07143d782da0f5a22fc16d0a6510fe02b8552886f05b4309426b859609aa1b6c169092d0ba602b82e886530c9c1944183837e060a05cc0b90a4d08a6114867484630db421b419b803a08c20ccc19b051e066217dc3a505f50df6010843e846b0de411a4237846e0df2228c1e702e50ca61ea83db065211361a082a688970c0c1cec15f024a0bca1cdc39d07920e6a222c33f14b9110e1a782ae887f08540c44437844a10da21dca4d02f910e652784c1091110760868622883705840b28005000e03ba1b5c30914710c9639580a50e190a3606980d10b55087e27084da83b70e7c225838883a3010c38640a982c2058c09880a90f25055e1fb8a30815307441ec828b02ae) (ReplayFast.packedGroup 6 0xb761a582dd05c20b8c30042dd82da28a416e845e866b0cdc109c5350c4505ae31583348233113c08c80da822b0d2c08a833a82bb05ac0ae41c5842607140c4468183d2088a222c445014d19de02b804f1119111e1fc89e087db0e141f6437986f2069a0bcc447149208e40d381a9035606e40b88a7d02f1111e28084ff1436290c22381788a870d34102816d14ea117c2278a3b01b6046431b4515840a0d342a143e7930602ec4a0436b87ce14d428a838500b20daa065c2a5019519364fd83f9141d12560b684948be725d402b88c68447088c29b436b86860dac15f458785060f641458473848e11ca1e1c00901760f0a09bc1eb026d01f603e817288c7127427884628aef01540a2857714e9160e0fd80f0824701540a2812314e915fe28384f1001219622bbc44f01b515c645d80bb118915ae028805510e5158e49b80bb12e5151616080348a7b0fd4500453b8afa0242291c1eb0d0d1436101820a89bf016451843c389be0df42868523078609d2286c52309be025c1be450986b210aa273c18f08a1137e10a835909be149a270c23903c9137e0c3804101e112f625e83f289a7233c202899e892b080424a4235857a08d421544bf83d60f5a25cc0fb0195126628282968927064c228422787ee26ca0fac1f5044e07ba23ac16908e911f6277845088eb125c2b5446982d228c2001c62b000511961c982f288c7063c2f944478b0e05c2222c4750726118a217c05110e1108e0d581b90d69102e00387330b7a191a202c00905850fbe1a2838f07160bfa1d0c0d703c9048e268812286f3069411c84b886a30d34102850d08450d1617a864d05e50b0e18986c90d1902ae00480aa82df0d4415e4157835e1502055c3a70d55027e3158a30809301240ab80ab1329012604f815702d202ac4ed80491392249c05d867712c9027e161816902ae02ac4ed833f0ede03f404f853705c2000a0abc15701560124315899307ee0d140b78385088a26621a2c04902ae02ac4c983f70c560d2c2b1833f1331055e1a28169015601241d0837902ae0fba176c0590616184c17643ef868a012405583a106f205a42bb89cc86f305a40558049085e07b419f840b07ee291c20884f509b213c420c84170d7a10140c783ef0a120de2205c923017625821d0c169138e0e844eb83f7070a1112116c22d08790e8649280bb12c50d1616183f702d203f61a580fc863f14d428e42c3809202ac4e5415d8402125c10540fd87ce2a0429a86f506760b7c51840ab8156269407e83f702ba0b0c1c2831f02da111218fc0ab134d0b0e1fb80ab02da0c7c1a280bb088a0b0c1c18954868b0fdc0b6844505860e0c48e431f923602ec4a842c383d60cfc0b68a47088a1bfc23f422582da1df20aec34b015605b407e83f70eba158c1f38a810a1e0cfc3bb40fd81561bb2058c779127102ae0f38415098a05740928567095a1b4405586fb02da012420580bb08ca0cfc06580cd06720cdc20c841707420d141a3847d044a11a4208844705f615fc2c184bf0a8a03f4161819300660c7c058446992ee0e144fa446581562832205c1250ace1b440f380ab0df6012449f80bd067e0ce420c837f08ca24d41c1868112850eae0b68492871305b4004841107ae13c42b840ab881602ac0f4833f02da147427384c5019a04441d540ab881607a437d816d067e105409286d106720cdc25684c50ace1b041a2834702ba032c0668419082e0e8423e846908ce02ac37e83888157089429e853b09c2137c269872f093204ec07e82310586064c05580328df710541a586fb02da14d424b833b05c6038237dc6fb009227ea25dc4bb03c91d6e1a585148e7f07a411146fb8816049429b876e86ef04241bb440b8dba01244ff41dd83ba102a26ec4dd027505760ad815d018d055e02c81568ddb01244cf45718ae2114236ec3f701c305b407046c5893a141c376468f828a1d6a32bc1e7024f05a409344a789d613b450d8a3b080e1bac13d4493892e1cfa21cc39d031e13cc1adca4308a1049e24b835a8093129c02481270926195c4ef833f0872049c249825c8caf18ac43c8891112a02ec43f857783da147419f84e7098a195a28ec56509de15da249c493094f049c4cb44938d1e18ac249812712ce147427781270d8a276c19f8477013e06ac18484a7034d1b160d781750d3f07b44ef44938696124a347c1270092224a249c0510669097e1f88245014e0e4c34a825f08c111e60f689da887301440b481ed087110be49580bb12d10de61bc80bb12ae1b1445f4379923e1b1445a4371835e11da162c16d09250a9626084fe827b04f412b8370824f0b1436e876b058a049c15280bb06f201444a7437982da180c2458a7506f2159c50d8a3b06860d2437681fb134e0cfc0f583ab082e12044a942a5858a049c48c821d8a3a0804105c4f90a0a1bb2093c2c5024e269c19f81eb0416087405d82a50d3e293c09b85050aca13040f181e10ad2106420b852d047207ec232842f066e0ce41a1837f085611844d642a592921b1445e421d92221b14459420b83d60cfc0b682d7009e0eac0018a7506f214dc2b38a3b06920d1c19c8419082e078c0f081db043a098c105853c824f0b14067834b0df602f402781f70eee0cfc0f58547013e1a3c184852d05ea0bc42608127054a11e4065477d80aa0eaa3b5c2c50092)) (q (ReplayFast.packedGroup 6 0x1e1216ac291009600940c38295033e059c16a43e9892e11f2025c02902ce05942b9804b07d21c4c38587110e2e10e438743e980520a44141857305160a542e383e90ed2198c3b2861d092e000402a80a9048a1d8a1f4c5730ab200a41488283042e167c2e987dd00520a4414182170ab20f7c14583e3052a101c3de879d087a1f140f8840d03d219ac1f4866c8b3f059c0b285a8880f059c0b08201080e18ec2cf80870ce1171e2ac802d00520a440b3828302ca1d343a382170e9e08042d4c5a90b3e00ac2e845418a821c422b9c291052a065a279c0290ef500b631e802c86b709141c980a885ab05940ec402d82ce058430387c102ce0584303871d005a007c3648099013615641488295033a06e416a835b080e1f5c3d086b503560044323440780520a440b381610506059410082170ba218ec2cf80d3005619cc15985a886b700a4148828b052a0a0c3318765080e13cc1ad876c85ab00a4148828b052a0a0c16a87750cc61c9c3b2805306f3125c30e42d58ab206e41bc87f905aa1ce21bcc1b900520a440b0816305060de439686b50356085c39983f1040215cc395863b021618421bcc1b90b8e1e9435a81ab0fa608041bc45c783720b522d0c053092d145e02983f70a2d0b56029817a805b00a43bd871d0bc20b540b381610c0e00a41ef83d105220a540ce802d06ba0d2c0b381650b4200ac2ea402d80520f7c1e8802d005e0d740b3816102ca162c01482910506164406b82170b1d0b5616a86490b8e00a41e8869c8c93059c0b0860700520a44141821685ab0f7c1f182d48c3300a43b1834f0f3117860b381610c0e1f3c2f080a9047209143c480290ee21edc10086190c43125c351461982ce058c02c80510fce057c39a45e18e3a00042f080290ee2059c0b086070f6e1f3c100860d0fd10c5e1e8816702c20f8c18b461587ee19320bdc5e102f500a601487dc8beb0e0c3a245eb8f1204e439a45598bd615643de45eb831a06443d345e1892e13e22d1c16702c2168a2d3c4970ea1160e51184ca8abb043c19d40c38c2a16dc06186188243048426b85e283e719443dd41d1892e15720cac31d05e904b60f3828481eb05840b1812e810b079c3a5402987be0a440b0816305160f6440c80f50012008400a834103e600a411c812d010904360c683ac810b0a541488195067e07ac08686690f061c340c68780805303d400d8021103200a41ef829102ce058414583d9068207cc19f81eb03a204342d381e30c921e0c3a48501010e02142c144e18bd609ea0e8c1eb03a103d640c83df05220a2c1ec80f501760d040f9833f03d604343c940f581ea2062247c45f092e0dfc28284e10151106e1bf80a8881f181c18e43c5831a05ea192c48f03c500a601485f5017605840b1816503a21fc401180ed01de07ec1a181e10a0a14d419d837f025d074605d816102c60cfc096812f04720f1207ac16102ca03b420780ee80530a2c14881f307b20f7c1a083d102ce059407a87890f2e008c0f5833f0b4e17843c08325072e02a411c81e30a0a13fc29a8a43066e05cc1a1818b0052106c0e8432582ce058c0b286c90e9207640af832481eb03d42fac1e703d61eba087c0030a6d03d6145829103e60f641ef834102ce058c14a8165021a0cfc3f881d90e42043c2dc85970052067c07a410f87a2059c0b0816307b2059406081390b8a1d04087815f072e1792086c16102c61884324810f021a1ae22f5c4970a09161e1e88586860b000c18245c782c2059432785eb0b8e035c2fa464f8cb61ac4069864e8cb70354068865a8d2f1f4c0f587fe8cbb0f441f1831902c219042dd86b701a21972328c30b0e9919063f6830b0ff5160e0b081651446286c1588a190686160a2e1c0d501ae170a156c2ad000614822d1c6990b46021c32045c982c21724328448d82ce058c246468786160ab2315c3d102c2058c1ec812f025a09141ca446b8c5611aa17fc62b05fd10ce315843285b718ac16d436b8c560daa26fc62b09bd15de315857685db18ac17640fd8c5603f233dc62b1459198631586968c2718ac30945338c5614ca16cc62b05b110fe315843e8c1318ac51c41cf8c56073a248c62b0921180631586608ac318ac2b0448b8c56122a244c62b0911178e3158a348bbf18ac53a44118c5610422c4c62b148d153e315854e899718ac265404d8c5601320fcc62b03f105fe315817e8a8318ac3a685410e610a4e31582928b030d2c22f41238c56048a2acc19303221e7224bc62b092d0c5e18b809a8a630dfc11c80a88a37008c33d44c7830e07540c443b1876211c225dc385023d06160c2821681cb039400543a18742117a065c33f03d6032c2ad42fb867e131c5274251867e1af423b8a4f019a10640e482510362160417d4137867e04da22dc2150042061a222c5e30bbd0ea60c686b302e50e6e10085588733116c19c439187360e641d482f0868b01dc1968095065d0bfe1638588841f111439d416991fe013c454415782d2055a0ecc00f0a3507162b285308337066c1c8834483370d141c682fe82db00740e08609041e066a08dc05102b9046602a88f4822f00740ec41158696080408c81150236045c25d411984020d2c0b68a7508be046424a419b833607040e286328587007c16142e3926202ec4b640c98192050c07c80f085c30d2410186c505c9) (ReplayFast.packedGroup 6 0x79436683750802020c392418589e60d2c26a408582c2058c015800102620684021812f001200a41e8829107c60a0c18c808508560612042c16105220a2c0f7802907a20f7c021835d09e6059422280850b3610042d1411d832a04aa030c0d700520f441ef804306ba13cc0b3828d02ce05840b1859500c2166206bc02907a205841ef804306ba13cc0b38165023a16442c780d70b1504760b1816500be01742db40d3808605840b1802b000204bc043c009062d010e015816102c600040978009000e04c40b380430136026418981c10c92068403a808182ca059c0ec800707be0f8c1ec804b05660d041334043810e0aa401d804302ca059c0ec802b02c2058c000812f001204c4014829105160a5414181a10b7a07bc0cf81850cea109c2e785c10b1a020404240878002021c015816102c604bc003816700ea1cf2043c04f0eb1010e27980fb02ca059c0ec816300861c540af86c90e0a013c384404386fe02a40158383048a1c8a01dc03b010e00040b08163015208e4279816702ca1fb40ec811d01a6010c305411d800206740b080290522059c14181650bde085c303816702ca00042c981610b9a02040b185bf00ba04740b3816302be1b24392419d89e605840b280d701aa1732043c03b010e1fb20a2c7cf02ce058c00880750f4602b60d583fe810f021c0b2816703b20474056814504720a540b2816703b20a440cf83eb03f618843ee4145836e069a025c291052a012a08ec34302ca059c0ec83d107c602b418d850a815b0d0c0148291052a0a0c10b804a810f05940b381d906860a440b082950c0e1924025c19d084e0ae201dc04b010e1574364802b02c6059c0af80010dae02a407a8239015a00ec0fd80d188560faa056c6c902c6059c0af800105e60bdc05482390dae05940ec84f300520a44141859f042e06940d585410402189402185ee810f012c0b1816702be13cc014829105160a5414186e50e6a02b436680010dc2121410b86ba809700ac016824501520004279816702ca122c05684ab03b2012c04382c10ac200d40fd818b07d61562056c45f0f9d00c6018818b07d5021e22f8712805b00ac084802907be0f440b3816102c60f8c1ec828302ca0e540548239005a0d7406885cd0b7e164c043807f003e03d404d8099000e0acc0d0846f0bee01d42ed85ff0646099c0318269076a02b419e87370e8a0e94121408781a205941e883d9072a00ac148816102c6021c3aa855d00a604ac097840b0022191c12d80850bc9021e0b381650b2605842e683d107c6021c18d85fa81a305940b3802907a20f7c016835d03b20f641ca80a9047213cc0b0816301f6010c389860b01a200ea021c4f301f602fc06085d0805b0f441ec83950522058c14581650bfa18c405f81ef0d4d00ae1e8828b07b20a0c239802b008600b415187890c32058c0b3815f050a05aa016c02d00860f7c01483d105460d84015816302ce057c14281f304360ad4279814502c20594309834f023a14dc2e580c1066d086e0b181670056057c142804305a907ce279816302ce00ac0af828500860a8c3a9875f069e05aa015c21b002214c417b802d05d200ac3aa875700b20fdc04f402b85d20a8c02186130a5200ac40087f3102e0c2c1fb8a8c805713cc15182e900aa122c26484970a0a047430985290a420f441f1831900860f7c014836100561f9c3f583f705d6044c31b87ce805713cc0b3816102ca1a3c1a784430af608241ba843f0b760b040f9802b0e2a005c02242e98546010c27987990f121e2c3c88749069e0fdc17442d58e86171c3af421b80860f7c01483d105460d841488283005a086c2d985c905dd0ad615187890bd604743a942a3856a161c151804a856b0ad416a42ef808613cc3a7875f0a861d2216ac16502ce07641488295033e0a2c14180a9048e00a4021821b07d60d6a15cc40d06d10ad61e883d9072e0f4401483df00860d7c15c82ef056a00a416a42b587be0f6415a844c85730ae414f82f0881b103427944278ab21c5c387818f0e210da6279816102ca0da2206c40d01ae035436d440d89e605840b285d501a218fa200c4f302c205942d484f302c205942e14285805a16ca0f8c5b5054d042e2c186f48087109c02184b7052a0a2c1ec8471052207c40cf88190fba1eac14a83e3081a13cc0b0816302ca07a4142843d10061e3438b80fb0b8a17a42f385b90802042c33d443d83261c72142c4f302c205942e7828501a218e2021c16702ca001c004842b030e010c0fd88190fba1eac0f4853f050a06ac323843d03261ce40d78802887b1c140d7871a885701241488167052a05940cf81d90fd9109e14883df087a00a414182170856109c1e8846f052a0a0c014829105160d6c37245c98c820f441f1831b09e605942e4865d01ae034c2f645d18d721c4a2e3c139023916a632180d10bb915de1fa8622823b13cc2ef84d1023914c60b3816300ed048e09186eb009904760a2811d0a6215da2cfc29505061b240e34577828a19bc2f145738fca0fe41c182ea89230e0c248447d86961572203c4f108210d6e141804b052a00b40e381a5053e1b2a0dbc16702c60a2c14a815f036d0b5605e800a8097012c33e802d07a20f8c18d804b02060b541ad81fb068600b4203835b03f60d0c016816702c6123c0af85b2880f00a43b6874f0aee)))) (q (q (q (ReplayFast.packedGroup 6 0xbcc14f8102850b0d4c180804a85070c0c23242818606000416682a684fb01244f4840511f109d602b847482b7056c4dc426b85e60dfc2b6415b937626dc135815b006e09d20adc26b02b609d611380e082b7079c004833f024a14dc2b3856d0ad20dfc4de815b05e509ae02489b084d3080c1214267831e0fa212dc3f707d902b605683f0833b079c3b9845081ab101c22840b3867e1af40f680b309de067406a851e84af1c0c2b6425586861202126c3f705f214ca123c463082104a619f8128848710ec2ba422987ee1042110c4ed147613bc262833f0732033210dc2bd068617c210bc1af0cf504a62ef84c3097100de00482bb00120afc17a803705e100e617a8039025209e2109c1e90189081e19485ae818b064c0b940c380ae031205fc0bf018500ae05d802a813b0cfc04e415980b20562055c0bb015507f616b861483e714dc283852d148600240a180a2805f288c01782ae83df258c1008958805f286c26480d9005e05f20ecc2fd0171075e1fa82f900a612420eac2130675073e0f581e7134d072e100812c838b0cf419a4191871e0bd20a9c3b907160c34025414b8aae078a04ec43108ed00ce0c882c706961bc404e8519040e07f42548a43093600cc2a8817307e6072c0a5824d04f901b60d782f900d903460c980d081e303c407980bb02a5070e1d18367078e144414e40ef838203bc42141c1831a063c42e41bd80a6027a0dbc2fd009506760c7868280770c3401d419b867e07b422e415b86020bf4188806102de012a0a0c0770abe01e2095c12b093e095c0a0415982b6056425d408787f2021a0cac0490015061600d8a5282d70fe4185808682cf015c24b412180a2048203ac1d5051e0a0403a4165883e105a0a1c1e70cb1043e0878336823f03c40a1811e82c7078415284b882c30cfc19c852d0a6a290c0e2415f8af6155431b412f826a04bc12b867e815f0b1c0578550829f0fc421180a6828b09d407b41338376083402140e5872604ca062c30b039d030600a807080d30ee418d4067848e09b40d2406380ce02fc03480630b49019e061859700ce187a05fc0bf0bae030434240bf818a02fc2ec40df81be0392095c1c303990476104834f01b103d60a7814d012e06a412a824681df26dc0c9898e81af06340bd40d383ce25a2068c1e703da275a05ac1e708f102ae00d814d01dd00ae00d802a8153080404dca1908a6036a04cc1e703da212a043c3830c110006000819a810b0004055408380020fba040c001037900de000803680eb00043194061800209aa02fc0010d1901760008228809700041f2404380020a6a01dc2fd05e100b605a822103ad00ae0a684a5005303bc1158106800300ac0b18167005a057c008807705ee00040018529005201743ed824501520dfc3e983f705d500a627980430076080401481e70f3900ee00084970a0a13cc24781e5069608e420d803a805300ac0b18167005a057c008807500ee0bdc000816103f6077c014803b028a0dfc33a81a10261010e0b18167005a004403a8001092e1414148825b09e605840b281d103c61b8c11c841b0ab900b601683e307b2010c183402985520f441f1802b0c56002418b831900520f7c1ae84f3069600040018529092e14140b0816302ca012c122805d058a123c0f180c508510176000805c80970004279816702c202a4329843506fe0e843a74043808600b41f183d900960c1a02ec5730fa5012e015816102c600ec1bf812f0262017401682f700020f440b3828302ca125c2f18505096215f402f82f5061201840ec86c708de012c389874f00da02940d582d2809708e401483df07a20a440f281fb00961a941af404b82ca059c0ec80d1009501860b08163005600ec1bf81310472000427983d102ce0f8c3e78495081e1eda02fc16102c600ac01d837f048a04c202ec733000213cc02f805d0e6e00ac0b0816306fe0e0c09882450e8901760158733000205840b1804300760dfc24b81310a0a08e40f181e70e59010e279800100630d2c0b5402d805a010c01d402d805a00ac0b0816306fe04c417982450bea1cda016c02b02ce058401686070c92017401d837f01ea0bcc01880090102026a02ec02d055200c41bf8042806300ac07a82f3010d00b600084f3005a1d3c02f802b02c2058c1bf813105e609143aa83830ec100b6015800109e6059c0b0816302ca00b424b848b0a0a12ac02e803b06fe04c411c824507061f943fb81d9092a079439187cb03f6029407d803080bb00ac16b80490c5500b6015800109e600b4122805d0151017e2c0803a80bb0dfc2ae834b007500b6015800102c2058c016803b06fe04c417982390fa6125c282869703c500b6015816102c600b41bf8049025d00b615483d107c6192c0164043800211f4279402d89e60d2c016400182c2058c0158001025e0174246804300120bcc18b812a80bb00a41e8802b02c2058c000812f07be010c1ae8009026213cc0b3808301320684324808501ae018402f805d0c36035430b4085810605840b1802b000204bc0048167013207040698303037204c411c86a909e5020e015816102c6000409780830d9e102a041c043005605840b18001025e001c1e8816707c6020c03a811c810700a41e8802b02c2058c00083df00860d74098823909e6059c0b281a1010a0c0c370834b030a) (ReplayFast.packedGroup 6 0x20f444185b1121d03460688973129a25b44bd896312ee07a41fb83d702c607bc4868365009216c441c40d192e6054c0cc894f02f2001c0d0800f08aa0b3c00c8a2b06860d5c15d831b038a03420d0c6271486132c50d81a1107a084c4c241a18b5620da0ccc94d12f6258c4bb81e907ee0f5c0fd81ef011e24320b1c1631299060600780070d1505f6203821282f30fdc4bf416b835e0a4a0afc05702d5054e4ae8973129e054c4be818f1316260c1fb841109e2057a0a9c94f02a625ca0b1c97711020fdc241415382c6054c0c7826912ca0fdc32a841082a725dc0a9896282c725ec4c0816312d1057e0b981e912d500d60c6803482a7080c0af815282df08241ee416384060fdc0c783dc82bf28ec2ba415b831a0f72076c0ed077e03ca08ec3a909da06e451d832481f703ec08e415387ee16220a0c54d0ab900d60be84f9095a133401a407d83ce01f209ec8fb13ee0c2c4f5413b858e140c1e74119884a08b421641118512071a080c011028100a601480f681e3006c20940eb803229ca074c253073e044c0ed821f0275037e003801100160adc35f40db800e294a06cc00700150346165801909ee0c9c2d740cb8d2a06a205ec301036d02ce178815305e502660688098806b00d407d82c10c5a0362058c3490a1d028e1fb88a0814307f429e864c8137015c18582ac811f001c28d82370a1102361a482e48117001c332408989de13e42d5407780360282034c553042500e601c809b01b609bc227808d0bbd00e601c85210562023c04585a68073127430180891431002601c8279061208e40af4007800e268405e80b1001201a400380b307ee269c05181cf00ee02fe19f82248167073c03480070166001c4d340b38b1228ec0f1823909b2296c19f85690166106409b84671359002600480bd800e265a059c1eb067e12fc25185f081630124003899c810b00dc0804009800e01244ce8377000e269c4d080b1001201a44a7833f06a226a4020808503f6061c11a83430be2296c2c483f700de267c041825e810b0cfc0f5854702c60212058c007131e269c4d082010ab6140450d85470c1a02161a18455108101de00384d280d32694003c049000e02144e240638d7a152c2f84007817e001c0c7806301620cfc0f682570d7a13bc26280cd02220de2031c08513be02fc003818f010a02cc12e4007800e02144d7404387ea282a020c2cd02dd00de119822e800f045c0048037000e040c0f982ba800f00dc0048007040e045c02e81bb0196042405e8119016e06fc0fb8085053e0a84021818b0302067c020828700d204f434a806280d30a1c08480bd010a002400383af00ee05040d581a104c22a1c23083c901e20d0c034833b0a4a14b2034c385070e2742021c29f0012001c103811700ba06ec0658109017a046405b81bf030e083402186df022e00240038207006e032c08480bd030e03ac15f806901d2037c150829f00ba06ec08c80b703ee021409e869f083a068403140378012001c103811700ba06ec0658109017a046405b8085006e0a7c179837f02821a7c4ef82fb112500de01b83110502040a08cc009059e115415d83bd050a096205fc08513a9018e05f8063035e224a031c0b500c62242065c1f7022e00240ee8085016207b44ec896711c2032c02b804f1396224c0008303059a09aa065c4970006159429b828c8163277c042c0b102ee0212062c059023102c604280c50162129c0588085031e136c06240b1810a0314058831f0be20d0c06580c503d202c402482210ada15bc228837106fe06340ad89e5090e226a0adc009057a115414f82f310a9032e06281e90092002406582e3067e07dc0bc85f106860af422a82a10332056c33480bb031a20e20bcc6810189056e06581f7018a0cfc02482e303d200240cc8835031a114433484ef054214d410d40cb818a02c414b84ff0942290c28284c5040207a419f80cb0a920dc41cd8515019a10640d68231074a1372062ca09010a031421c828e818b042405e804913e202c40c780c503ee002422a82bd03320b0414f81e701aa114433384eb07f612f2062c179009227c41ac8a128163283405880850ece063c12181fb0406031209bc441067103160f4833f08a213bc276853509b208842f8841704aa0f9a058c1e9136a056c05880c513ea088c2b740c582b602c4062813703d209f421b84890ace1304521825082b701244f482010a8e032c1a180fb08aa216a062c05900aa09f44fa40858092056c04289ef022e021405a80c50afe14dc1458a0c83e70acc0f94259859e11540f9c26b077a19e2062c085016a03143508009000e0e243268207063601a41e08258818b021405a800905760b3c4308037018a27d413a88f8818b002415d82c10326031427584ef095600d40f9836c850b0b3c22a8281850a09ae0048007054e0aec1b78341074e1a82130c26107610776198832b057502160f3804908ea02144f8811711de15fc02b804f0a6e279c44e830304d5021608b847503ce07dc004800703e6033c0ee8057009e081c05e84090afe14dc2b3828d13fe22b401b8311010a0a020eec1e7120a07742bf85370ace0a320f9c1e703e6241447d88bb078615fc19f8645120d07ce02a80570ac607cc145828f928a02ec4c2428d867e17c420c834302060a7c15083e0851715b42f8837f0686)) (q (ReplayFast.packedGroup 6 0x1360dc804c81070b0c041409b800a0d12049c057075501d61fc89be808b059c0db403d839a0d6429380ab007a0dec0154033829a197c2ce4019800e024c0228033015a01d404980190066100c06380e5030a20d203ac075008a024a03ac093003200cc201807501ca2294029809a81cb208c06bc5a1082902b60c681e7023a1142049c015006601e44fb40758022061451b89310e52213a022c01500e900ce00c840301260054022803313aa01d61bc814f00b2030a019c07f0fa21f5401989c6808b016c022805300e900ce44680ad002200cc51b89c08127039406b8015029e024a072c0190806005449181850089035e00c8403002a271c4928847030a0634447805302f606e405380938126030a022c015138e22344228015029e011406140d387ee2182063c2dd01f902ce07d8922815b223413288448137125c044409380b2180c1c285370ada277a045c34b087d00e61fb810a8033005400c80c30072053c47d4039811602cc00a8019018600e405680570616026c0b3843f06c613e41a3848b096a029c0a781b9012502b600a8019018602cc0458039014e0fc40a781b9035624cc2fc806510a9024e06b8a19012602440ff81470646031a045c0d30166005400c80c3015a013c0728015014e053c0dc889f13f2022c0f483a910a903960a789e481bf059c20a40d3802a006406183f10356015c1ff80b2819f092c0d884fd047902ce00a8019018602cc00a80190186053c00a89c702c6274a059c14f11bd00660038018808f0eac42940198032005402380b3018b0fdc47f40b380b20b6a051c3ab1209011e46e80c50cad006600c80550c26177c29484d1014610fc185809b070a0564023834704b60b9c16c832100aa033c40881c28147015400a89cb04ce27da023c38505d9006600c8015014602cc069866500b2011a069c05906f223aa059c8f3018a0de2051c01500aa125c06980b30146280a059c497082a271a051c3f70c45006600a80b3003222a4051809e8033125c2778019019f0934064c49709de27642738a02803327ec00c89f68167016402a842e812f1a442444073809e03fa00ac0b3002a119439d83930192091405383f1012e01cc09840398696080401c40c982ee0e4c12280a702921b9c0e3408f88ca039403983f0802b0054047894e818f0b2427d84e4816f0804172820b099e1274540844a8167097c00a894f04be023e00a896703ce1ba44bc407983ce1ba200ac07902f20052024c20305310056080808f022a005448c8015111201e400d808f0202014424b820b0c060b940fd834300a2177c261804901e604e405b80f903be031a047c0790202005404782c3110a046c48a408f80f2040400a80cf05862214028808e80f302cc1548101002a05dc064801106061afc179830906fe29c4537834301be01e446940df80aa10dc08640c9820202cc00a8119092e180c08a817705ca082c0fd88891232032411c80b6819306a40d381d3038e09fc06540b782720d0c24484c1024207e419980c8816702cc08040838606004406f803b0106115414480b70dbd02ce00a81b306060bcc1bf86bf0612042423d808311960154091808f892e023a041c083000e03ac05941b3802a046444488cf08d60574047c1c5041607ec4ce8919011e26a20cbc0bd0b59064601189188233014402a886c820300544cb407985e60e3c18e83db065a046403c827108b206cc52c4015820200540bcc10901290056080801505520044181871f0d7d05ae379856c823f198420a410d855a14dc16081f08203040408681e70dd22292086c8930203005402885df0986178c26b8003092e13bc1bc810d022a082c17281fb068624ec09c8100821b274c1b889d68203079c52780c7066603e408f40ff83ce085a03ac37913a900660c7862e802b00541618109002a0064041847b00ea02ce1ed83d300220c0c543832e80eb00640458014803300541618018805b06440164019803201d402a80d3092e14140e089d514120eb427081df0ae901d62b5804786f2125c044882e808b10cc0444019802a0b0c00a8191003200b605e80b2803300540bb801907b60b44016800f008a011c07f8075032d0056084801502f202560038094802b05ac0808015021a034c46d882b03d201a437583a8821b23ac4e1884f00aa07a40864015800e16c400a805511d6236c3b388b682d7076c0038101002a0de444d89e902d6213a00ac00f001600541bc8497126212644e1410191e2034c4f6409586061afc52982f3012a04020bcc89d02f227aa0eec0070805076e028805510dd06461888190838b125c286417980a20de2069c05506f100fe2c484f5147600fa068c037033d030e06881c512e6076c0b680070186253c069801702f20fdc41d8977118625bc163809a82f325cc0ee8153118205f441340d382da001c061817901a5030e4af88bf12c625941fb80c305f2132c43f8a2300221a1c36182c7106d07160ed80d112e6261c08b88c5038a25c20eec5f308d1076e4b9817901a2253c0d08966838b0d2421f401d803a294a0ddc34d0d11034e0cc80d2834300940d640d381a606820dbc1e70da506b60f381a18b12104451d84f10cb1066620884f10b1228ec36a416387ee054e0b3862281a325744b980d1129e063c0bc84cb0c4e286c521800712fe18bc4b3839d06ca) (ReplayFast.packedGroup 6 0x6e00e8005023e008400d401d803a195c01b88c5003a03ac2838411007f0fd447f403783ce015401f802587ea25fa00ec01d0cae242402a8988803b007446280f300a200cc00e8007004900ce0f3833f082a131429a816a804b294c43a401d803a00cc11c81a7035615240fd8007004900ce0f381e309fe290c0f3845102ea062c0d5818308da061c1208132804b06240768037020e0f2c1b98144803b001408f801b81860494172834b121d001600d899d00ba0604002801b004a00cc05689ab003a233a019c01b133e233c42080331111006e00d89c50036011c47740638a2e12cc0364047808e006c06f89e6808f006c017804680bf0fd4070402f86061afc17983b9005d011e00d80451139006e023801b11c1017601280da808f001400d804700ba00944e584470039017601280db030221240198892808f00144f0801b800a006c48488ff004a036c43981af07ea019c41888fb080e1542005c193009e002a019c025006500e602788a08037006c01c403b809e06bc07f4039804a001405081ac8037009401c801b004a036c01d886080670174019805e80770094454816900ba017c05285e303720c2429d4039804a001400d802501b6011c0318071114a017402f81bf03260c4404f8055110600e4042815510fa07d401d81e7082a04b41bf85350dc60cea038c3f5115d018e01280db1049011e012809080830fd4434402d804201c2005c0a5012d00160038041138a01044cb88e1004a00140c0800b12ce0fc452981ab0cee021c03f400b804a272c086836a800b009404780db005a002c25b82cd02060d4c012805f061201740dc800510fe00a441b4005800a24a2020c007008101160278656808301044ce88cf008a060402380450196267c4d381cf1082246402b8128808f073c4cf89a9134e0cfc0874045811e253c4d381cf017d01060238025008a017406d802d00ce0b34020810306860d4c3028695034e08e403e86350db2078c29b84ff11f60cdc5218173067e018a03ec02500be0c2402e81b903ce1b640f1853709fe290c22885f100c6217c01488a680c7064c4334045808e00940c08045013223dc41688f3067e1c040c9807d1172018c0a8812c808b0114012809b10b202340cc409b83ce009408a804f00aa002c061801107e2228c44f81ab082a049419f8069013a131429a8567019a106419b83b301d1026606281a0808b00940224047813223bc0f384b7011e25c402a80468133026447486dd11d902660f384b70132015c4f3409990a21c1c4f54047808e1c1c1d589ec8123013c079408d81a6215a043c36d09dd01fe0b8809902e9013637c804c80f7000c4ce4067800e12da026c3b90729012e08c813480770bcc003812e8073009402f8311007600e4179838d00960b341a98102807301341a980bc806706e41848028805f004427486be803b0e0c098401b801e0362004c32d0171000e0038009133e000c48c801b119e0c2c01c89a4803724641a5899700fe100c420801b131e080401785010a5e07940f0875b0d120cec124894f13560e0403d80a7037202a200dc403108224644cb801d1112014c0b6811d1351000e0048033133e233c001894f070a05fc4d24003889221044cf830b0006263c00d80a7037204ec4d0401b933e015c18580871355000e224884100ae0084529888900060294290801b016226a2019c009133e265c0c288890066253c12689a48067267c0c2888900a6125c28280330472073c0f14009932e0024467806712320d2c04680b7131d02361a588cf096e2104068808f129e015409c89a080cf00244678997089202444a7808d131e005403389ab013608ec1c381211111023602a8449108200845298889086e0294046801b13510246154808f01ca26ac444804f092e15dc4d2401b8bbe296c2f1857d089221041be845b0372062c4d38091012e0aac2f84009932e006c48c8009131e00540684009923200240b689a88037265c0c288890036253c0a080511356000c00a898f01c602344d4401b830a100c12f814d029e0c3c05c8607131e0b8400d89a881a30344184806f021503461a582f506fe01bc0ea40cb80420854263845b01a2067c1f8824514a60a1c06540f1817203c207ac3d307960e52068c21506fa116c01084c701a203b204dc09b14a5039600881488053013c082401b8806061400d815900520c2418780f5062a02e412780e5068603dc0fd806f053203e2072c1b900360b94537850706fe0bcc05e835501ee07ec0f084e301c900a617a83b707220f2c1dd802882b30614201814d0cbe053c184830f062a02e41278081042212941a18355032e29ba0a7c2f103b203c2019c1850065023e047825e81370c0c35f81b5013505260e686ee820b0294082848a828f0ca404a8718828308ec0a04143867e148a0a0c3870241026e1798693013504e61638304821f015c0b381d1021e15940b2413180ae048e0a08608823b0814300411b80b2125a08cc23f0d5d045601280f282230fdc4d2801903f904361fb89d8815702ac252822b04e60862080c3f7137103fe24b84ef0aa103ee4dc83f5137d03e61eb80e583ce0392033c1a5034e09b4088806680c3013c04f404d8206142c1888060800b001402f805d06120132079c4890bbe290c51d814281d708ec35640e583d62642056c3f91355))) (q (q (ReplayFast.packedGroup 6 0x5601c800b002a005c5218a1b0b56012e0ee8848801f003c01cc03900c5001e003804a80b7001c51b40438706010a027c0dd002901061a583870081000600081bc80930004123404580020122021c0010245010600081d4807700040b740338002056a018c00101a900be000810a805b000407e40298002153a013c00108ad009600084108043000416d401d8002054a00bc00109950056000862680270004311400f80020d92006c0370017000407040098002137a002c09f000300e4006800900020b0c4d88005000500260008005006d00060048001001a003c04480150016009424b805500260082005c00d002a0024005801385860172005c00d002a000400780890042002c02780168017003400a8001001e063418180110d7e0ca401d80290a26072c0054009800200340078089002a0aa400984970c520d0c1a5800b004a0024017802c801302ec0bb8001004e006c0a684a50156002410880668037001c0c24013800200340078089002a042424b866100a2008404a8016801f003400a806e801b003401c8042801b028400c8111133d000600980610042000400783f5001a004c01b80550191003e03080010026242402a800d006e0de4505400d8072003a000c013006e00e400d80330036004c006800100c2002c016815c8003003400d800107ea007403088610016001c332821d13dd003600083f500c200c44308025001a0302018c061002600dc00d8021008a209403288828037006c000c0390002003e4d78039002600cc01b40018062010400e801300c2000400786ef005900c600e801300620106030805a80630184000800f131227cc0608031128d007603080a0802701840378039008201ac031801300c214e420a801d00da01a420180bb001501b60308433002d01ae030802880830184020886080d30184012c02513110186034806b00c200da035c11700c2263a034c01900f60604420406180320012021c2271371008e0888019006e01ac00f802306d6253a011c007003200dc05381b90996188c50d84970092286402989a90402007c01e8a5310ed000602180230002015c50040019356000447e818f01aa239a021c001013d008e000802313560b0c45780611216240c0f68482804726ac0038a530cca008c5058a1510d21c044a34001800226ac05082c3008618741bc8535005a004418182f301ce0a9a000c1fd14020b0c4d582cd0042010c1bc802d00aa00044c44063800a263a01dc2f30c1e0bc2002c03b00c605b40024063935e00ce01d8063006626cc0c0884303ce01b44df89bb136e0cfc109806909de13b411c853509b204da036c843136e03bc249819d09d613bc11d84ab0a6a059c4ae868911b200f41a1801f1242151415e406380da26cc019c9b900e2079c20a84c5137600cc19f816112ba018c06681130a5501c607d80e080db26c40368101137226dc114862309e201c4063892080e3046c4ae83f100ca06ac2a8884280db01d4070403b807226bc01d8039136600e408080e0807700ec01c89ae807700ec070404f809e0db201dc039135e00ec01c806d01f6004435f8283028e121a036c03901f6222c12f895d0866105201dc039135e00e401d80fb0506020a01dc03900da083c1618181136e210c445803b11ae047c4ad403b80762362036c03901f501ae00c807a80cf197c040406383d606ac0d3823908fe0ff40a5405f82560f4c015405d8dee27ca005c00b1279002603b8009049d016e0208864808f060442240438086281a01fc18d10a900e608b8004806f233c002898f007200dc00a899e8073054c1fb89a4806f265c03d806f0532188c10080370322036a01bc46b111100b6010804f002d002e1fa8946800b00140058002802f01c4454400b80160014007801703290076003813e8017007400588e08053278400dc3f513b1002e00d800b003a27844ec89df08ce0e0c0cd401b803a0014005801b06160fc40d5810d109202bc07e8029002200b4492402993a6018c447400b800a007442489d50552272c017800b1125008601f8908803b006c014801d11ea00dc08488bb0ae2008452980d710e500de0148005003a031c47a4029806e016c01481e90036042401c805702ce19ec1d681d102a614140e483f907ee09ec13180ce807300dc00d802903d200740028039000a028400d8011005a215c0be82a9126e04f408580048073004401683f1035605d427785350ede24da01bc029003a024c01c83aa8053006c0148011005a001400e89ff01162512014c01b000a00740148047006e27f40af8a10808f21640af886a8053219c05381b9008e00a44564047861627fa01bc8ad02ae0be44ff401d803a23fc00d8033003a00dc39f85670286242201bc0331202017c485401d800a00dc00e81e9055200bc0b48126803b00dc00282a9003600bc0f4801d00661cfc0388410806f0014154801b006e00bc455804f016a049a01bc2a9006601cc017805f116100ce232830304bd007602782168037006c4b3801d0036238200ec01d0036184c4ef85370ade272a00ec01b00aa007424b84ef0aca184c2ef8537098600ca005c2c7001500ce4ed80b50ada0e1c128401d800a006c424801d00aa125c28e401d80aa1224257801d112a1afc18482ff13ad007602a80a5035e01aa00dc01b118a006c05180331209) (ReplayFast.packedGroup 4 0x3e0328011001a272c01c80110002018c033800f0005001e0a6800700bd00460058002800f013437c80068003060400180010022007401c869b0c6a013a008c00d000606040344001807200340c080030002004401880148023063c01f40018002004c001800d0302030c00b805b0022224a00bc05b002200e401e801f000a01e4029887b1046080401a4003807200dc006800300c6016c00f899f132e004401188891356014c02140138026005c010800d139e0094031805b00220172012c039001a273c4cd801913c627740eb802d112e006c4964021802e004c472801d001a273a00bc00b1352004e0068039008a265c00c80250186018c1a48039002e004c0108a23099214d4158833b061209dc16f805f0166012a012c045132e259c0238039002614d40c0801902ce009403088290d1206ec02d8343106600440154025807200a42bc80130a6a00942788017143600640c680330c060f142c2803b00a606e40d581a30472009c473892f00362262013c689070610840134047801e011a034c00f10ad019e030815f1051017e0ee801b01e20f541e68395025500ae01580f500bd018e01c807b138a01e44f54061907e0064426405d8002225a022c045007100560078844801b00540068039006e01244ea400d801a005600a82c300f5)) (q (ReplayFast.packedGroup 2 0xe0058997000a000c01c800100aa012446f4003800a00e400680190002016402889d1111a036c00d801f124601040314001802200e400180010092258a000c0010072000c00c800f001a004c00d80068027004400689cb0002018c008802d1251003e008800100c6003c0068277005e001445a80571245) (ReplayFast.packedGroup 0 0x20024001800d133d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17112 : (runProg 6 (evenMask 217) (s17112,get4 s17112 0) p17112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h41 h50 h51 h55 h57 h69 h74 h85 h89 h98 h105 h114 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u98 Z2551 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2554 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2556 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2558 98) 113) 114)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s17112 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z6622,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1374,(R (R Z7814 u55 55) u119 119),Z1374,Z1374⟩,Z2749,Z5053⟩,⟨⟨Z302,(R Z6940 u116 116),Z302,Z302⟩,(R u96 Z1645 96),(R u112 (R u96 Z3300 96) 112),Z5415⟩,⟨⟨(R Z612 u74 74),(R (R Z7164 u118 118) u122 122),(R Z612 u74 74),(R Z612 u74 74)⟩,(R u98 Z1955 98),Z3555,Z5871⟩,⟨⟨Z967,(R (R Z7480 u118 118) u122 122),Z967,Z967⟩,(R u41 Z2306 41),Z3877,(R Z6294 u82 82)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6700 u55 55) u119 119),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1426 32),Z3018,Z5120⟩,⟨⟨(R Z352 u69 69),(R (R Z7012 u55 55) u119 119),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u114 (R u98 Z1752 98) 114),Z3333,Z5618⟩,⟨⟨(R Z643 u9 9),(R (R Z7328 u55 55) u119 119),(R Z643 u9 9),(R Z643 u9 9)⟩,(R u48 Z2041 48),Z3651,(R Z6018 u122 122)⟩,⟨⟨(R u85 Z1070 85),(R (R (R (R Z7553 u55 55) u82 82) u116 116) u119 119),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u48 Z2352 48),Z4793,(R (R Z6358 u82 82) u89 89)⟩⟩,⟨⟨⟨Z187,(R (R (R Z6802 u55 55) u82 82) u119 119),Z187,Z187⟩,(R u85 Z1501 85),Z3107,Z5223⟩,⟨⟨(R u10 Z472 10),(R Z7076 u116 116),(R u10 Z472 10),(R u10 Z472 10)⟩,Z1818,Z3412,Z5696⟩,⟨⟨(R Z723 u74 74),(R Z7390 u118 118),(R Z723 u74 74),(R Z723 u74 74)⟩,(R (R (R Z2185 u74 74) u105 105) u122 122),Z3758,(R Z6090 u122 122)⟩,⟨⟨(R u85 Z1186 85),(R Z7697 u89 89),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u112 Z2435 112),Z4921,(R (R Z6434 u55 55) u119 119)⟩⟩,⟨⟨⟨Z255,(R (R (R Z6874 u55 55) u118 118) u119 119),Z255,Z255⟩,(R u96 Z1561 96),(R (R Z3156 u117 117) u121 121),Z5306⟩,⟨⟨Z542,(R (R (R Z7124 u55 55) u89 89) u119 119),Z542,Z542⟩,Z1887,Z3460,Z5786⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7436 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2240,Z3842,Z6166⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R (R (R Z7729 u55 55) u89 89) u119 119),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,(R u112 Z2484 112),Z4984,(R (R Z6524 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6664 u116 116) u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1380,(R (R (R (R Z7837 u55 55) u116 116) u119 119) u122 122),Z1380,Z1380⟩,(R (R (R Z2887 u116 116) u118 118) u119 119),Z5067⟩,⟨⟨Z314,(R (R (R Z6955 u55 55) u82 82) u119 119),Z314,Z314⟩,(R u96 Z1649 96),Z3317,Z5453⟩,⟨⟨Z618,(R (R Z7169 u55 55) u119 119),Z618,Z618⟩,Z1977,Z3579,Z5958⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R (R Z7485 u55 55) u119 119),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,Z2319,Z4717,Z6314⟩⟩,⟨⟨⟨Z158,(R Z6737 u89 89),Z158,Z158⟩,(R u96 Z1444 96),(R Z3048 u121 121),Z5143⟩,⟨⟨Z359,(R (R (R Z7027 u55 55) u118 118) u119 119),Z359,Z359⟩,Z1765,Z3351,Z5647⟩,⟨⟨Z660,(R (R (R Z7349 u55 55) u89 89) u119 119),Z660,Z660⟩,(R u112 Z2061 112),Z3670,Z6040⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R (R Z7562 u55 55) u82 82) u119 119),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R u112 Z2376 112),Z4839,(R (R Z6380 u82 82) u116 116)⟩⟩,⟨⟨⟨Z191,(R (R (R Z6835 u55 55) u89 89) u119 119),Z191,Z191⟩,(R u32 Z1520 32),Z3114,Z5240⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),(R (R Z7084 u82 82) u89 89),(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,(R Z1844 u34 34),Z3424,Z5726⟩,⟨⟨Z748,(R Z7398 u82 82),Z748,Z748⟩,(R u41 Z2203 41),Z3764,Z6110⟩,⟨⟨(R u32 Z1212 32),(R (R Z7707 u89 89) u118 118),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2472 112),Z4929,Z6444⟩⟩,⟨⟨⟨Z267,(R (R Z6880 u55 55) u119 119),Z267,Z267⟩,(R u32 Z1582 32),Z3176,Z5345⟩,⟨⟨Z550,Z7137,Z550,Z550⟩,(R Z1894 u33 33),Z3488,Z5815⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7441 u89 89) u122 122),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u48 Z2254 48),Z3854,Z6242⟩,⟨⟨Z1316,(R (R Z7782 u116 116) u118 118),Z1316,Z1316⟩,Z2645,Z4989,(R Z6578 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z6675 u55 55) u118 118) u119 119),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1396,(R (R Z7847 u118 118) u122 122),Z1396,Z1396⟩,Z2959,Z5076⟩,⟨⟨(R Z323 u3 3),(R (R Z6987 u89 89) u118 118),(R Z323 u3 3),(R Z323 u3 3)⟩,(R u96 Z1653 96),Z3322,Z5503⟩,⟨⟨Z627,(R Z7307 u82 82),Z627,Z627⟩,Z2014,Z3615,Z5978⟩,⟨⟨Z999,(R (R Z7498 u82 82) u122 122),Z999,Z999⟩,Z2336,Z4745,(R Z6330 u118 118)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R (R Z6744 u55 55) u119 119),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R u96 Z1452 96),Z3054,Z5178⟩,⟨⟨Z380,(R Z7035 u122 122),Z380,Z380⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3375,Z5666⟩,⟨⟨(R Z668 u69 69),(R Z7364 u116 116),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u112 Z2073 112),Z3701,Z6050⟩,⟨⟨(R Z1119 u21 21),(R (R Z7601 u55 55) u119 119),(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R u112 Z2390 112),Z4854,(R (R Z6392 u82 82) u122 122)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z6852 u55 55) u119 119),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u32 Z1534 32),Z3121,Z5250⟩,⟨⟨Z518,(R (R Z7092 u82 82) u122 122),Z518,Z518⟩,Z1853,Z3434,Z5743⟩,⟨⟨Z773,(R (R Z7408 u82 82) u122 122),Z773,Z773⟩,Z2223,Z3771,(R Z6128 u89 89)⟩,⟨⟨(R u32 Z1221 32),(R Z7711 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2476 112),Z4940,(R Z6501 u89 89)⟩⟩,⟨⟨⟨Z289,Z6893,Z289,Z289⟩,(R u96 Z1602 96),(R (R Z3210 u118 118) u122 122),Z5355⟩,⟨⟨Z561,(R Z7142 u122 122),Z561,Z561⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3496,Z5854⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R (R Z7457 u55 55) u119 119),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,(R u112 Z2273 112),Z3861,Z6258⟩,⟨⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z7791 u55 55) u119 119) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,(R (R Z2650 u50 50) u51 51),Z5001,(R Z6590 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R (R Z6690 u55 55) u119 119) u122 122),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1408 u89 89),(R (R Z2971 u50 50) u57 57),Z5095⟩,⟨⟨(R Z347 u69 69),(R Z6991 u89 89),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u96 Z1657 96),Z3326,Z5524⟩,⟨⟨Z634,(R (R (R Z7316 u55 55) u82 82) u119 119),Z634,Z634⟩,Z2025,Z3642,(R Z6008 u116 116)⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R (R (R Z7519 u82 82) u89 89) u122 122),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,(R Z2344 u105 105),Z4769,Z6342⟩⟩,⟨⟨⟨Z179,(R Z6787 u116 116),Z179,Z179⟩,Z1466,Z3078,Z5195⟩,⟨⟨Z405,Z7060,Z405,Z405⟩,(R (R Z1812 u97 97) u115 115),Z3392,Z5692⟩,⟨⟨(R u10 Z676 10),(R (R Z7383 u116 116) u118 118),(R u10 Z676 10),(R u10 Z676 10)⟩,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z3733,(R Z6078 u116 116)⟩,⟨⟨Z1148,(R (R (R Z7623 u55 55) u118 118) u119 119),Z1148,Z1148⟩,(R u112 Z2429 112),Z4908,Z6416⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z6860 u122 122),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1549 96),Z3147,Z5267⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7103 u55 55) u119 119),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1879,Z3446,Z5749⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7417 u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2235,Z3794,(R (R Z6154 u55 55) u119 119)⟩,⟨⟨(R u96 Z1238 96),(R (R (R (R Z7723 u55 55) u89 89) u118 118) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2480 112),Z4959,(R (R Z6512 u89 89) u116 116)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6921 u89 89),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1629 32),Z3264,Z5381⟩,⟨⟨Z565,(R (R Z7158 u116 116) u118 118),Z565,Z565⟩,Z1934,Z3505,Z5860⟩,⟨⟨(R Z958 u51 51),(R (R (R Z7475 u55 55) u116 116) u119 119),(R Z958 u51 51),(R Z958 u51 51)⟩,(R u112 Z2285 112),Z3869,(R Z6272 u116 116)⟩,⟨⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R Z7805 u116 116) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,(R u49 Z2698 49),Z5030,(R Z6606 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R Z6654 u116 116) u118 118),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1375,(R (R (R (R Z7833 u55 55) u116 116) u118 118) u119 119),Z1375,Z1375⟩,Z2750,Z5056⟩,⟨⟨Z303,(R (R Z6942 u55 55) u119 119),Z303,Z303⟩,(R u96 Z1646 96),(R u112 (R u96 Z3306 96) 112),Z5417⟩,⟨⟨(R Z614 u74 74),(R Z7166 u118 118),(R Z614 u74 74),(R Z614 u74 74)⟩,(R u98 Z1957 98),Z3559,Z5872⟩,⟨⟨(R Z983 u81 81),(R Z7481 u118 118),(R Z983 u81 81),(R Z983 u81 81)⟩,(R u41 Z2312 41),Z3878,Z6298⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6725 u116 116),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1431 32),(R (R Z3023 u51 51) u57 57),Z5122⟩,⟨⟨Z353,(R Z7013 u122 122),Z353,Z353⟩,(R u114 (R u98 Z1754 98) 114),Z3335,Z5624⟩,⟨⟨(R Z644 u9 9),(R Z7345 u89 89),(R Z644 u9 9),(R Z644 u9 9)⟩,(R u48 Z2048 48),Z3654,Z6026⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R (R Z7554 u82 82) u116 116) u122 122),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u48 Z2359 48),Z4814,(R Z6366 u82 82)⟩⟩,⟨⟨⟨Z188,(R (R Z6814 u55 55) u119 119),Z188,Z188⟩,(R u85 Z1507 85),Z3108,Z5229⟩,⟨⟨(R u10 Z475 10),(R Z7077 u118 118),(R u10 Z475 10),(R u10 Z475 10)⟩,Z1824,Z3417,Z5704⟩,⟨⟨Z724,(R Z7391 u118 118),Z724,Z724⟩,Z2189,Z3761,Z6094⟩,⟨⟨(R u85 Z1188 85),(R (R Z7699 u89 89) u116 116),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u112 Z2436 112),Z4923,(R (R Z6436 u55 55) u119 119)⟩⟩,⟨⟨⟨Z261,(R (R Z6875 u118 118) u122 122),Z261,Z261⟩,(R u32 Z1573 32),(R (R Z3157 u117 117) u121 121),Z5309⟩,⟨⟨Z545,(R (R Z7125 u89 89) u122 122),Z545,Z545⟩,Z1891,Z3462,Z5788⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7438 u89 89) u116 116),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2247 48),Z3847,Z6234⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R Z7732 u89 89),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,(R u112 Z2485 112),Z4985,(R Z6528 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z6668 u116 116),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1385,(R (R (R Z7839 u55 55) u116 116) u119 119),Z1385,Z1385⟩,(R (R (R Z2888 u116 116) u118 118) u119 119),Z5068⟩,⟨⟨Z315,(R (R Z6967 u55 55) u119 119),Z315,Z315⟩,(R u96 Z1650 96),Z3319,Z5459⟩,⟨⟨Z620,(R Z7171 u122 122),Z620,Z620⟩,Z1990,Z3594,Z5966⟩,⟨⟨Z989,(R Z7486 u122 122),Z989,Z989⟩,Z2329,Z4734,Z6318⟩⟩,⟨⟨⟨Z159,Z6739,Z159,Z159⟩,(R u96 Z1445 96),(R (R Z3049 u115 115) u121 121),Z5146⟩,⟨⟨Z366,(R (R Z7028 u118 118) u122 122),Z366,Z366⟩,Z1770,Z3352,Z5649⟩,⟨⟨Z663,(R (R Z7350 u89 89) u122 122),Z663,Z663⟩,(R u112 Z2064 112),Z3675,Z6042⟩,⟨⟨Z1095,(R (R (R Z7563 u55 55) u82 82) u119 119),Z1095,Z1095⟩,(R u112 Z2378 112),Z4843,(R (R (R Z6386 u55 55) u82 82) u119 119)⟩⟩,⟨⟨⟨Z192,(R (R Z6836 u89 89) u122 122),Z192,Z192⟩,(R u32 Z1521 32),Z3115,Z5241⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R Z7086 u82 82),(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,(R u98 Z1845 98),Z3427,Z5738⟩,⟨⟨Z749,(R (R Z7400 u82 82) u89 89),Z749,Z749⟩,(R u41 Z2204 41),Z3765,(R Z6114 u82 82)⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7708 u55 55) u89 89) u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2473 112),Z4931,Z6446⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z6882 u122 122),(R Z268 u2 2),(R Z268 u2 2)⟩,(R u96 Z1599 96),Z3182,Z5348⟩,⟨⟨Z554,(R Z7139 u116 116),Z554,Z554⟩,(R Z1896 u33 33),Z3489,Z5816⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7442 u89 89),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u48 Z2259 48),Z3856,Z6244⟩,⟨⟨(R u10 Z1317 10),(R (R (R Z7783 u55 55) u116 116) u119 119),(R u10 Z1317 10),(R u10 Z1317 10)⟩,Z2646,Z4992,(R Z6582 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R (R Z6676 u55 55) u118 118) u119 119),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1404,(R (R (R Z7849 u55 55) u119 119) u122 122),Z1404,Z1404⟩,Z2965,Z5078⟩,⟨⟨(R Z326 u3 3),(R (R (R Z6988 u55 55) u89 89) u119 119),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u96 Z1654 96),Z3323,Z5504⟩,⟨⟨Z628,(R (R Z7309 u82 82) u89 89),Z628,Z628⟩,Z2016,Z3617,(R Z5986 u89 89)⟩,⟨⟨Z1005,(R (R Z7514 u82 82) u89 89),Z1005,Z1005⟩,Z2341,Z4746,(R (R Z6334 u55 55) u119 119)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6768 u89 89),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u96 Z1456 96),Z3067,Z5185⟩,⟨⟨Z391,(R Z7054 u82 82),Z391,Z391⟩,Z1796,Z3380,Z5671⟩,⟨⟨(R Z669 u69 69),(R Z7371 u116 116),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u41 Z2084 41),Z3703,(R Z6058 u89 89)⟩,⟨⟨(R u85 Z1124 85),(R (R Z7608 u55 55) u119 119),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u48 Z2402 48),Z4862,(R Z6406 u89 89)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6853 u122 122),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u32 Z1535 32),Z3125,Z5262⟩,⟨⟨Z519,(R Z7093 u82 82),Z519,Z519⟩,(R u98 Z1859 98),Z3439,Z5744⟩,⟨⟨Z774,(R Z7409 u82 82),Z774,Z774⟩,Z2224,Z3773,Z6134⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7718 u89 89) u116 116) u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2477 112),Z4942,(R Z6502 u89 89)⟩⟩,⟨⟨⟨Z293,(R (R Z6897 u55 55) u119 119),Z293,Z293⟩,(R u96 Z1603 96),(R Z3236 u55 55),Z5357⟩,⟨⟨Z562,(R Z7146 u116 116),Z562,Z562⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3498,Z5855⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R (R Z7464 u55 55) u119 119),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,(R u112 Z2275 112),Z3864,Z6260⟩,⟨⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R Z7793 u55 55) u119 119),(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,(R (R Z2651 u50 50) u51 51),Z5007,Z6594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R (R Z6692 u55 55) u119 119) u122 122),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1409 u89 89),Z2999,Z5096⟩,⟨⟨(R Z348 u69 69),(R Z7003 u116 116),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u96 Z1658 96),Z3327,Z5592⟩,⟨⟨Z638,(R (R Z7317 u82 82) u122 122),Z638,Z638⟩,(R Z2027 u119 119),Z3644,(R Z6010 u118 118)⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R (R Z7520 u82 82) u89 89),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,(R Z2346 u105 105),Z4776,Z6344⟩⟩,⟨⟨⟨Z181,(R Z6788 u118 118),Z181,Z181⟩,Z1485,(R Z3101 u122 122),Z5196⟩,⟨⟨(R u65 Z443 65),(R (R Z7064 u55 55) u119 119),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1814 u97 97) u115 115),Z3394,Z5693⟩,⟨⟨Z695,(R (R (R Z7384 u55 55) u116 116) u119 119),Z695,Z695⟩,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z3737,(R Z6084 u118 118)⟩,⟨⟨(R u85 Z1175 85),(R (R (R Z7627 u55 55) u119 119) u122 122),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u112 Z2431 112),Z4909,Z6418⟩⟩,⟨⟨⟨Z247,(R (R Z6869 u116 116) u118 118),Z247,Z247⟩,(R u96 Z1556 96),(R (R Z3152 u117 117) u121 121),Z5271⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z7119 u89 89),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1881,Z3451,Z5752⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7418 u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R Z2236 u105 105),Z3823,(R (R Z6156 u55 55) u119 119)⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z7724 u89 89) u118 118) u122 122),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2481 112),Z4961,(R (R Z6514 u89 89) u118 118)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6926 u116 116),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u32 Z1633 32),(R u48 (R u32 Z3274 32) 48),Z5387⟩,⟨⟨(R u10 Z567 10),(R (R (R Z7159 u55 55) u116 116) u119 119),(R u10 Z567 10),(R u10 Z567 10)⟩,(R Z1950 u34 34),Z3506,Z5868⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z7476 u116 116) u122 122),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R u112 Z2286 112),Z3874,(R (R Z6278 u55 55) u119 119)⟩,⟨⟨Z1360,(R (R (R Z7808 u55 55) u118 118) u119 119),Z1360,Z1360⟩,Z2737,Z5031,(R (R Z6614 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6656 u116 116) u118 118),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1376,(R (R (R Z7834 u116 116) u118 118) u122 122),Z1376,Z1376⟩,Z2754,Z5060⟩,⟨⟨Z308,(R Z6950 u82 82),Z308,Z308⟩,(R u96 Z1647 96),(R u112 (R u96 Z3309 96) 112),Z5436⟩,⟨⟨Z616,(R (R (R Z7167 u55 55) u119 119) u122 122),Z616,Z616⟩,Z1959,Z3560,Z5954⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R (R (R Z7483 u55 55) u119 119) u122 122),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,(R u41 Z2313 41),Z3881,(R Z6306 u89 89)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6727 u55 55) u119 119),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1432 32),(R (R Z3046 u115 115) u121 121),Z5133⟩,⟨⟨Z354,(R (R (R Z7023 u55 55) u116 116) u119 119),Z354,Z354⟩,(R u114 (R u98 Z1755 98) 114),Z3337,Z5634⟩,⟨⟨Z651,(R (R Z7347 u89 89) u116 116),Z651,Z651⟩,(R u48 Z2050 48),Z3663,Z6030⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R (R (R Z7557 u55 55) u82 82) u118 118) u119 119),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R u48 Z2364 48),Z4829,(R Z6370 u82 82)⟩⟩,⟨⟨⟨Z189,(R Z6831 u89 89),Z189,Z189⟩,(R u85 Z1512 85),Z3109,Z5235⟩,⟨⟨(R u10 Z478 10),(R (R Z7078 u55 55) u119 119),(R u10 Z478 10),(R u10 Z478 10)⟩,Z1825,Z3418,Z5706⟩,⟨⟨Z735,(R (R (R Z7392 u55 55) u119 119) u122 122),Z735,Z735⟩,(R u41 Z2191 41),Z3762,Z6098⟩,⟨⟨Z1191,(R (R (R Z7701 u55 55) u89 89) u119 119),Z1191,Z1191⟩,(R u48 Z2457 48),Z4924,(R Z6438 u122 122)⟩⟩,⟨⟨⟨Z262,(R Z6877 u118 118),Z262,Z262⟩,(R u32 Z1575 32),Z3158,Z5325⟩,⟨⟨Z546,(R Z7126 u89 89),Z546,Z546⟩,(R Z1892 u33 33),Z3463,Z5811⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7439 u89 89) u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2248 48),Z3848,(R Z6238 u82 82)⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R Z7770 u116 116),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,(R u112 Z2487 112),Z4986,(R Z6530 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6672 u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1394,(R (R (R (R Z7843 u55 55) u118 118) u119 119) u122 122),Z1394,Z1394⟩,(R (R Z2892 u116 116) u118 118),Z5072⟩,⟨⟨Z316,(R Z6984 u89 89),Z316,Z316⟩,(R u96 Z1651 96),Z3320,Z5478⟩,⟨⟨Z621,(R Z7301 u116 116),Z621,Z621⟩,Z2004,Z3595,Z5970⟩,⟨⟨Z992,(R (R Z7495 u82 82) u116 116),Z992,Z992⟩,Z2330,Z4735,(R Z6326 u116 116)⟩⟩,⟨⟨⟨Z160,Z6740,Z160,Z160⟩,(R u96 Z1446 96),(R (R Z3051 u115 115) u121 121),Z5147⟩,⟨⟨Z377,(R (R (R Z7031 u55 55) u119 119) u122 122),Z377,Z377⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3357,Z5650⟩,⟨⟨(R Z665 u69 69),(R Z7351 u89 89),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u112 Z2065 112),Z3697,(R Z6046 u82 82)⟩,⟨⟨Z1113,(R Z7566 u82 82),Z1113,Z1113⟩,(R u112 Z2385 112),Z4848,(R (R (R Z6388 u55 55) u82 82) u119 119)⟩⟩,⟨⟨⟨Z193,(R Z6838 u89 89),Z193,Z193⟩,(R u32 Z1530 32),Z3119,Z5242⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R (R Z7089 u82 82) u116 116),(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,(R u98 Z1846 98),Z3428,Z5741⟩,⟨⟨Z761,(R (R Z7405 u82 82) u116 116),Z761,Z761⟩,(R u41 Z2205 41),Z3767,Z6118⟩,⟨⟨(R u32 Z1218 32),(R (R Z7709 u89 89) u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2474 112),Z4932,Z6448⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z6887 u82 82),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u96 Z1600 96),Z3184,Z5349⟩,⟨⟨Z559,(R Z7140 u118 118),Z559,Z559⟩,(R Z1897 u33 33),Z3493,Z5849⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7455 u116 116),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u48 Z2261 48),Z3859,(R Z6250 u89 89)⟩,⟨⟨(R u10 Z1327 10),(R (R Z7784 u116 116) u122 122),(R u10 Z1327 10),(R u10 Z1327 10)⟩,Z2647,Z4994,(R (R Z6586 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z6680 u118 118) u122 122),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1406,(R (R (R Z7850 u55 55) u119 119) u122 122),Z1406,Z1406⟩,(R (R Z2968 u50 50) u57 57),Z5089⟩,⟨⟨Z333,(R (R Z6989 u89 89) u122 122),Z333,Z333⟩,(R u96 Z1655 96),Z3324,Z5505⟩,⟨⟨Z632,(R Z7311 u82 82),Z632,Z632⟩,Z2018,Z3619,Z5998⟩,⟨⟨(R Z1036 u82 82),(R (R (R Z7517 u82 82) u89 89) u118 118),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R Z2342 u105 105),Z4751,(R (R Z6336 u55 55) u119 119)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z6773 u116 116),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u96 Z1457 96),Z3075,Z5186⟩,⟨⟨Z403,(R Z7057 u89 89),Z403,Z403⟩,Z1798,Z3384,Z5679⟩,⟨⟨(R Z670 u69 69),(R Z7372 u118 118),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u41 (R (R Z2105 u9 9) u33 33) 41),Z3704,Z6066⟩,⟨⟨(R u85 Z1129 85),(R (R Z7618 u116 116) u118 118),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u48 Z2411 48),Z4900,(R Z6408 u89 89)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6857 u116 116),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1547 96),(R Z3130 u57 57),Z5263⟩,⟨⟨Z522,(R Z7094 u82 82),Z522,Z522⟩,(R Z1869 u116 116),Z3443,Z5745⟩,⟨⟨Z775,(R Z7410 u82 82),Z775,Z775⟩,Z2225,Z3774,Z6138⟩,⟨⟨(R u96 Z1232 96),(R (R (R (R Z7719 u55 55) u89 89) u116 116) u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2478 112),Z4946,(R Z6503 u89 89)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6898 u122 122),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u96 Z1606 96),(R Z3261 u119 119),Z5362⟩,⟨⟨Z563,(R (R Z7148 u55 55) u119 119),Z563,Z563⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3500,Z5856⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R Z7465 u122 122),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,(R u112 Z2279 112),Z3866,Z6262⟩,⟨⟨(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R (R Z7803 u116 116) u118 118),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122)⟩,(R u49 Z2686 49),Z5015,Z6596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z6696 u55 55) u119 119),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1420 32),Z3006,Z5116⟩,⟨⟨(R Z349 u69 69),(R (R Z7005 u55 55) u119 119),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u98 Z1749 98),Z3328,Z5603⟩,⟨⟨(R Z639 u9 9),(R Z7319 u82 82),(R Z639 u9 9),(R Z639 u9 9)⟩,(R Z2028 u119 119),Z3647,(R (R Z6014 u55 55) u119 119)⟩,⟨⟨(R Z1040 u116 116),(R (R (R Z7535 u55 55) u82 82) u119 119),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R Z2347 u105 105),Z4778,(R Z6350 u82 82)⟩⟩,⟨⟨⟨Z182,(R (R Z6789 u55 55) u119 119),Z182,Z182⟩,(R Z1490 u21 21),(R (R Z3104 u116 116) u122 122),Z5198⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R Z7068 u82 82),(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,(R (R Z1815 u97 97) u115 115),Z3395,Z5694⟩,⟨⟨(R Z718 u74 74),(R (R (R Z7388 u55 55) u118 118) u119 119),(R Z718 u74 74),(R Z718 u74 74)⟩,Z2136,Z3741,(R (R Z6086 u55 55) u119 119)⟩,⟨⟨(R u85 Z1177 85),(R (R Z7628 u55 55) u119 119),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u112 Z2432 112),Z4915,(R Z6426 u116 116)⟩⟩,⟨⟨⟨Z249,(R (R (R Z6870 u55 55) u116 116) u119 119),Z249,Z249⟩,(R u96 Z1559 96),(R (R Z3153 u117 117) u121 121),Z5286⟩,⟨⟨Z539,(R Z7120 u89 89),Z539,Z539⟩,Z1885,Z3452,Z5784⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7419 u55 55) u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R Z2237 u105 105),Z3830,(R Z6158 u122 122)⟩,⟨⟨(R u96 Z1242 96),(R (R Z7725 u89 89) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2482 112),Z4973,(R (R (R Z6518 u55 55) u89 89) u119 119)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z6928 u55 55) u119 119),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1642 32),(R u48 (R u32 Z3280 32) 48),Z5413⟩,⟨⟨Z590,(R Z7162 u116 116),Z590,Z590⟩,(R u98 Z1951 98),Z3531,Z5869⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R Z7477 u116 116),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R u112 Z2287 112),Z3875,(R (R Z6280 u55 55) u119 119)⟩,⟨⟨Z1368,(R (R Z7809 u118 118) u122 122),Z1368,Z1368⟩,Z2743,Z5042,(R (R Z6616 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6660 u55 55) u116 116) u119 119),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1377,(R (R Z7836 u116 116) u118 118),Z1377,Z1377⟩,(R Z2864 u55 55),Z5061⟩,⟨⟨Z309,(R (R Z6953 u82 82) u116 116),Z309,Z309⟩,(R u96 Z1648 96),(R u112 (R u96 Z3310 96) 112),Z5440⟩,⟨⟨(R Z617 u74 74),(R (R Z7168 u55 55) u119 119),(R Z617 u74 74),(R Z617 u74 74)⟩,(R Z1974 u118 118),Z3561,Z5956⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R (R Z7484 u55 55) u119 119),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,(R u41 Z2314 41),Z3886,(R Z6308 u89 89)⟩⟩,⟨⟨⟨Z141,Z6733,Z141,Z141⟩,(R u96 Z1440 96),(R (R Z3047 u115 115) u121 121),Z5137⟩,⟨⟨Z356,(R (R Z7024 u116 116) u122 122),Z356,Z356⟩,(R u98 (R Z1760 u97 97) 98),Z3339,Z5638⟩,⟨⟨Z657,(R (R Z7348 u89 89) u118 118),Z657,Z657⟩,(R u112 Z2058 112),Z3665,Z6038⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R (R (R Z7561 u55 55) u82 82) u119 119) u122 122),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R u112 Z2375 112),Z4831,(R (R Z6378 u82 82) u116 116)⟩⟩,⟨⟨⟨Z190,(R (R Z6833 u89 89) u116 116),Z190,Z190⟩,(R Z1515 u89 89),Z3113,Z5236⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),(R Z7079 u122 122),(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,Z1828,Z3420,Z5707⟩,⟨⟨Z747,(R (R Z7394 u55 55) u119 119),Z747,Z747⟩,(R u41 Z2200 41),Z3763,Z6106⟩,⟨⟨(R Z1199 u119 119),(R (R Z7706 u89 89) u116 116),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u48 Z2471 48),Z4927,(R Z6440 u122 122)⟩⟩,⟨⟨⟨Z263,(R (R (R Z6878 u55 55) u119 119) u122 122),Z263,Z263⟩,(R u32 Z1578 32),Z3163,Z5343⟩,⟨⟨Z548,(R Z7127 u89 89),Z548,Z548⟩,(R Z1893 u33 33),Z3465,Z5814⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7440 u55 55) u89 89) u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2253 48),Z3849,(R Z6240 u82 82)⟩,⟨⟨(R u10 Z1315 10),(R (R Z7772 u55 55) u119 119),(R u10 Z1315 10),(R u10 Z1315 10)⟩,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z4987,Z6570⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z6674 u55 55) u118 118) u119 119),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1395,(R (R (R Z7845 u55 55) u118 118) u119 119),Z1395,Z1395⟩,Z2958,Z5075⟩,⟨⟨Z320,(R (R Z6986 u89 89) u116 116),Z320,Z320⟩,(R u96 Z1652 96),Z3321,Z5501⟩,⟨⟨Z622,(R (R Z7303 u55 55) u119 119),Z622,Z622⟩,Z2007,Z3613,(R Z5974 u82 82)⟩,⟨⟨Z993,(R (R (R Z7497 u55 55) u82 82) u119 119),Z993,Z993⟩,Z2335,Z4739,(R Z6328 u116 116)⟩⟩,⟨⟨⟨Z161,(R Z6742 u116 116),Z161,Z161⟩,(R u96 Z1450 96),Z3052,Z5151⟩,⟨⟨Z379,(R (R Z7033 u55 55) u119 119),Z379,Z379⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3372,Z5652⟩,⟨⟨(R Z666 u69 69),(R Z7352 u89 89),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u112 Z2067 112),Z3699,(R Z6048 u82 82)⟩,⟨⟨Z1114,(R (R (R Z7584 u55 55) u89 89) u119 119),Z1114,Z1114⟩,(R u112 Z2389 112),Z4853,(R (R Z6390 u82 82) u122 122)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6850 u116 116),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u32 Z1532 32),Z3120,Z5248⟩,⟨⟨Z512,(R (R (R Z7091 u55 55) u82 82) u119 119),Z512,Z512⟩,(R u98 Z1848 98),Z3430,Z5742⟩,⟨⟨Z767,(R (R (R Z7407 u55 55) u82 82) u119 119),Z767,Z767⟩,Z2209,Z3769,(R Z6126 u89 89)⟩,⟨⟨(R u32 Z1219 32),(R Z7710 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2475 112),Z4939,(R Z6498 u89 89)⟩⟩,⟨⟨⟨Z288,Z6892,Z288,Z288⟩,(R u96 Z1601 96),(R Z3208 u118 118),Z5353⟩,⟨⟨Z560,(R (R Z7141 u55 55) u119 119),Z560,Z560⟩,Z1899,Z3495,Z5852⟩,⟨⟨(R Z905 u50 50),(R Z7456 u118 118),(R Z905 u50 50),(R Z905 u50 50)⟩,(R u112 Z2269 112),Z3860,(R Z6252 u89 89)⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z7787 u55 55) u118 118) u119 119),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,Z2648,Z4997,(R (R Z6588 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z6682 u118 118),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1407 u89 89),(R (R Z2970 u50 50) u57 57),Z5090⟩,⟨⟨Z346,(R Z6990 u89 89),Z346,Z346⟩,(R u96 Z1656 96),Z3325,Z5508⟩,⟨⟨Z633,(R (R Z7314 u82 82) u116 116),Z633,Z633⟩,(R Z2024 u119 119),Z3620,(R Z6006 u116 116)⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R Z2343 u105 105),Z4755,(R Z6338 u122 122)⟩⟩,⟨⟨⟨Z178,(R Z6782 u89 89),Z178,Z178⟩,(R u96 Z1458 96),Z3077,Z5189⟩,⟨⟨Z404,Z7059,Z404,Z404⟩,Z1809,Z3385,Z5681⟩,⟨⟨Z671,(R (R Z7373 u55 55) u119 119),Z671,Z671⟩,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z3706,Z6070⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R (R (R Z7619 u55 55) u116 116) u119 119),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,(R u112 Z2428 112),Z4906,Z6414⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z6859 u55 55) u119 119),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1548 96),(R Z3131 u57 57),Z5266⟩,⟨⟨Z531,(R Z7102 u118 118),Z531,Z531⟩,Z1871,Z3445,Z5746⟩,⟨⟨Z777,(R Z7412 u89 89),Z777,Z777⟩,Z2232,Z3793,(R Z6150 u118 118)⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z7720 u89 89) u116 116) u122 122),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2479 112),Z4953,(R (R Z6510 u89 89) u116 116)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6918 u82 82),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 Z1607 96),(R Z3262 u119 119),Z5376⟩,⟨⟨Z564,(R Z7149 u122 122),Z564,Z564⟩,Z1924,Z3503,Z5859⟩,⟨⟨Z936,(R (R Z7474 u116 116) u118 118),Z936,Z936⟩,(R u112 Z2281 112),Z3868,(R Z6270 u116 116)⟩,⟨⟨(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R (R (R Z7804 u55 55) u116 116) u119 119),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122)⟩,(R u49 Z2687 49),Z5016,Z6598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R (R Z6698 u55 55) u119 119),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1425 32),Z3009,Z5118⟩,⟨⟨(R Z350 u69 69),(R Z7010 u116 116),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u114 (R u98 Z1750 98) 114),Z3331,Z5610⟩,⟨⟨(R Z640 u9 9),(R Z7321 u89 89),(R Z640 u9 9),(R Z640 u9 9)⟩,(R u48 Z2039 48),Z3649,(R (R Z6016 u55 55) u119 119)⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R (R (R Z7542 u55 55) u82 82) u119 119),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R u48 Z2351 48),Z4787,(R Z6352 u82 82)⟩⟩,⟨⟨⟨Z186,(R (R Z6795 u82 82) u89 89),Z186,Z186⟩,(R u85 Z1500 85),Z3105,Z5202⟩,⟨⟨(R u10 Z471 10),(R Z7071 u89 89),(R u10 Z471 10),(R u10 Z471 10)⟩,(R (R Z1817 u97 97) u115 115),Z3397,Z5695⟩,⟨⟨(R Z720 u74 74),(R (R Z7389 u118 118) u122 122),(R Z720 u74 74),(R Z720 u74 74)⟩,(R u41 (R u10 Z2146 10) 41),Z3756,(R (R Z6088 u55 55) u119 119)⟩,⟨⟨(R u85 Z1185 85),(R (R Z7629 u55 55) u119 119),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R u112 Z2434 112),Z4916,(R Z6428 u116 116)⟩⟩,⟨⟨⟨Z250,(R (R Z6871 u116 116) u122 122),Z250,Z250⟩,(R u96 Z1560 96),(R Z3155 u117 117),Z5305⟩,⟨⟨Z541,(R (R Z7122 u89 89) u116 116),Z541,Z541⟩,Z1886,Z3458,Z5785⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7435 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R Z2238 u105 105),Z3831,Z6162⟩,⟨⟨Z1255,(R (R (R (R Z7727 u55 55) u89 89) u119 119) u122 122),Z1255,Z1255⟩,(R u112 Z2483 112),Z4979,(R (R (R Z6520 u55 55) u89 89) u119 119)⟩⟩,⟨⟨⟨Z300,(R Z6935 u89 89),Z300,Z300⟩,(R u96 Z1643 96),(R u48 (R u32 Z3283 32) 48),Z5414⟩,⟨⟨Z611,(R (R (R Z7163 u55 55) u118 118) u119 119),Z611,Z611⟩,Z1954,Z3553,Z5870⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R (R Z7479 u55 55) u118 118) u119 119),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,Z2295,Z3876,Z6288⟩,⟨⟨Z1371,(R (R (R Z7812 u55 55) u119 119) u122 122),Z1371,Z1371⟩,Z2748,Z5050,(R Z6618 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17112 ok17112)
