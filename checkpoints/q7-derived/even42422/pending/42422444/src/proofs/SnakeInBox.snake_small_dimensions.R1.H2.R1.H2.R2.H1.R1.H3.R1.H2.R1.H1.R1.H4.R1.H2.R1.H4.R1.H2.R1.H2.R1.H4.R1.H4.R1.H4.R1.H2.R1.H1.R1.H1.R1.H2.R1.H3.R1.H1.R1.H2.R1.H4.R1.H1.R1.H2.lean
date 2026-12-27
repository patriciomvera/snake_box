import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s24538 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819734301515366416) (lf 90117) (lf 90117)) (node (lf 12819226791) (lf 7895963154052764991516) (lf 12819226791) (lf 12819226791)) (node (lf 133055269994707) (lf 107762944933956) (lf 133055269994707) (lf 133055269994707)) (lf 2039929)) (node (node (lf 9961593097067841052682) (lf 981879282806915107) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8120639529) (lf 8043618172535514284062) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139091) (lf 909805199449767948) (lf 138003542139091) (lf 138003542139091)) (lf 2105597)) (node (node (lf 119857371906203) (lf 8043483056850111528976) (lf 119857371906203) (lf 119857371906203)) (node (lf 17114325175) (lf 7379535393577343860780) (lf 17114325175) (lf 17114325175)) (node (lf 1056857) (lf 9224470993237368012814) (lf 1056857) (lf 1056857)) (lf 3309863)) (node (node (lf 100617059360903) (lf 9371729699350954491928) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044953874766045380) (lf 747674512614801420) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 17047617742) (lf 9076897053841562697766) (lf 17047617742) (lf 17047617742)) (lf 3539297))) (node (node (node (lf 11074117765) (lf 1134986279256612880) (lf 11074117765) (lf 11074117765)) (node (lf 11879686289) (lf 8043618171436002656284) (lf 11879686289) (lf 11879686289)) (node (lf 14295916741) (lf 1098993768604794962) (lf 14295916741) (lf 14295916741)) (lf 2056315)) (node (node (lf 82209907429036952849072140) (lf 900819985864613942) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1414197357364871227) (lf 9298122870339612098590) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 9224371956933029609626) (lf 9002758782482003574796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3449251)) (node (node (lf 14832607389) (lf 6420169582758764707864) (lf 14832607389) (lf 14832607389)) (node (lf 2105535) (lf 7379517383576880857140) (lf 2105535) (lf 2105535)) (node (lf 9445732885817342951584) (lf 9224254827052323602458) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375413)) (node (node (lf 101716168335525) (lf 7600896311467144855576) (lf 101716168335525) (lf 101716168335525)) (node (lf 121509793849485) (lf 747675612126429198) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577880275) (lf 1108013065238921320) (lf 16577880275) (lf 16577880275)) (lf 3457393))) (node (node (node (lf 9740205152083657170948) (lf 756691603313459230) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1387172460663054372) (lf 9371927859933582409756) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 14967038163) (lf 1107963581577674760) (lf 14967038163) (lf 14967038163)) (lf 2072701)) (node (node (lf 116560313385092) (lf 981896874993221667) (lf 116560313385092) (lf 116560313385092)) (node (lf 4094074909) (lf 7600869298665473605672) (lf 4094074909) (lf 4094074909)) (node (lf 16980353243) (lf 909811796653850638) (lf 16980353243) (lf 16980353243)) (lf 3457297)) (node (node (lf 270365) (lf 8043492068447412797464) (lf 270365) (lf 270365)) (node (lf 11953868501719538221060) (lf 8043699252721969889338) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129453998121) (lf 8560172045895129923620) (lf 62129453998121) (lf 62129453998121)) (lf 3178821)) (node (node (lf 1523884) (lf 8043708241229526974488) (lf 1523884) (lf 1523884)) (node (lf 14966972619) (lf 111061480194074) (lf 14966972619) (lf 14966972619)) (lf 139104664576181) (lf 3449251))) (node (node (node (lf 918820095555379332) (lf 774711499381112872) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7986405415) (lf 7379472335485979164702) (lf 7986405415) (lf 7986405415)) (node (lf 14564384921) (lf 945847186716147720) (lf 14564384921) (lf 14564384921)) (lf 1153060609204125884)) (node (node (lf 32437673631771) (lf 1144031961552699427) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 8043618178033072422952) (lf 4228341815) (lf 4228341815)) (node (lf 6375989279) (lf 909834886398377998) (lf 6375989279) (lf 6375989279)) (lf 3293467)) (node (node (lf 125906229469349) (lf 9297915701458217795608) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430052487) (lf 88520081375240) (lf 14430052487) (lf 14430052487)) (node (lf 68726792478797) (lf 882796793678037030) (lf 68726792478797) (lf 68726792478797)) (lf 3277139)) (node (node (lf 11142112670088899641358) (lf 7379409283991684235292) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16174948559) (lf 90170758889508) (lf 16174948559) (lf 16174948559)) (lf 69827109511255) (lf 3359103)))) (node (node (node (node (lf 548875) (lf 918813493921603600) (lf 548875) (lf 548875)) (node (lf 3288719377) (lf 7379472334386467536924) (lf 3288719377) (lf 3288719377)) (node (lf 48933972369477) (lf 115462278226002) (lf 48933972369477) (lf 48933972369477)) (lf 66528306077785)) (node (node (lf 113811198713999) (lf 1135001672419213347) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639129) (lf 9371783745845017919518) (lf 12416639129) (lf 12416639129)) (node (lf 138003676356819) (lf 909811796519632908) (lf 138003676356819) (lf 138003676356819)) (lf 3187075)) (node (node (lf 1286173) (lf 7895918111459421437968) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 9150485875051465343020) (lf 516157) (lf 516157)) (node (lf 1827025) (lf 909817295017377818) (lf 1827025) (lf 1827025)) (lf 3506473)) (node (node (lf 100066833784966) (lf 7896017195049270280216) (lf 100066833784966) (lf 100066833784966)) (node (lf 14631403723) (lf 141300801306636) (lf 14631403723) (lf 14631403723)) (node (lf 17047339182) (lf 111063828627524) (lf 17047339182) (lf 17047339182)) (lf 3260771))) (node (node (node (lf 13221798021) (lf 1134990677303123992) (lf 13221798021) (lf 13221798021)) (node (lf 16174686353) (lf 9371783744745506291740) (lf 16174686353) (lf 16174686353)) (node (lf 134705007206597) (lf 135250735710316) (lf 134705007206597) (lf 134705007206597)) (lf 69827243630683)) (node (node (lf 792721505079378060) (lf 1135007169977540662) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1564859) (lf 9298140884738121613342) (lf 1564859) (lf 1564859)) (node (lf 6241869909) (lf 7748515293456293724172) (lf 6241869909) (lf 6241869909)) (lf 3383707)) (node (node (lf 4228112411) (lf 8043483061248158040088) (lf 4228112411) (lf 4228112411)) (node (lf 1515697) (lf 8043681235024925491252) (lf 1515697) (lf 1515697)) (node (lf 1990885) (lf 1098989370088521754) (lf 1990885) (lf 1990885)) (lf 3424567)) (node (node (lf 128104984289445) (lf 7600959361861928157208) (lf 128104984289445) (lf 128104984289445)) (node (lf 8117504253868195217548) (lf 141300801323022) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1990867) (lf 1126034060818202740) (lf 1990867) (lf 1990867)) (lf 3178869))) (node (node (node (lf 1155085) (lf 837756396606275614) (lf 1155085) (lf 1155085)) (node (lf 12685058213) (lf 6715371534432717832222) (lf 12685058213) (lf 12685058213)) (node (lf 1108007568621101266) (lf 945840589646282760) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 68727732019293)) (node (node (lf 5838921753) (lf 1135019264605519907) (lf 5838921753) (lf 5838921753)) (node (lf 8389107741) (lf 9150395800859894513704) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 7748371179367729233934) (lf 14832803997) (lf 14832803997)) (lf 3227927)) (node (node (lf 1319069) (lf 9371657641756916432920) (lf 1319069) (lf 1319069)) (node (lf 112713432342661) (lf 8855419042361449857082) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789388489) (lf 9224254832549881741348) (lf 132506789388489) (lf 132506789388489)) (lf 3293509)) (node (node (lf 11068316686594672459788) (lf 7896161310237346398232) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13893197967) (lf 1098966830100152346) (lf 13893197967) (lf 13893197967)) (lf 136905641205941) (lf 3162491))) (node (node (node (lf 7527046286980976582788) (lf 918826688060915747) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12819292327) (lf 8043564129339985739806) (lf 12819292327) (lf 12819292327)) (node (lf 16711885001) (lf 111063828299784) (lf 16711885001) (lf 16711885001)) (lf 14093889002893577470014)) (node (node (lf 50029859659787) (lf 1135026961187029059) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228309039) (lf 7896107275837910876200) (lf 4228309039) (lf 4228309039)) (node (lf 17114587355) (lf 945866981952339982) (lf 17114587355) (lf 17114587355)) (lf 3473693)) (node (node (lf 1026915284316102788) (lf 7600833261072361553944) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14362935430) (lf 91270269943816) (lf 14362935430) (lf 14362935430)) (node (lf 68727060930605) (lf 1044946175365283878) (lf 68727060930605) (lf 68727060930605)) (lf 3424597)) (node (node (lf 11142112670088899641358) (lf 8043492070646436053020) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027432081) (lf 882796797234806822) (lf 14027432081) (lf 14027432081)) (lf 1684412239320891446) (lf 3473791)))) (node (node (node (node (lf 1089541) (lf 963849490866397200) (lf 1089541) (lf 1089541)) (node (lf 3288670225) (lf 6862999529118679597084) (lf 3288670225) (lf 3288670225)) (node (lf 12544200349672429731908) (lf 13557309548) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 113643749955258445145505848)) (node (node (lf 927837190414786694) (lf 1135002771930857507) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16711622837) (lf 7896107270340352737310) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356763) (lf 8560027917512914272268) (lf 138003676356763) (lf 138003676356763)) (lf 3252619)) (node (node (lf 10478164998020239958042) (lf 9297915697060171284496) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 499769) (lf 9297996778346138517550) (lf 499769) (lf 499769)) (node (lf 1810641) (lf 7748380193164053757978) (lf 1810641) (lf 1810641)) (lf 3457325)) (node (node (lf 22542605918217) (lf 7600878297068635340824) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 1098966829160628236) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161131920359472) (lf 9224317900536851087428) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3211625))) (node (node (node (lf 13745036271621) (lf 810733698323603484) (lf 13745036271621) (lf 13745036271621)) (node (lf 133053390700724) (lf 9371846795140289593372) (lf 133053390700724) (lf 133053390700724)) (node (lf 1761367) (lf 693632409685573640) (lf 1761367) (lf 1761367)) (lf 13946306040904549089338)) (node (node (lf 936845490254913676) (lf 927851479636181059) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 2056379) (lf 7600833269868454576168) (lf 2056379) (lf 2056379)) (node (lf 6241820749) (lf 1044946173620453388) (lf 6241820749) (lf 6241820749)) (lf 3293449)) (node (node (lf 122608365592731) (lf 6641539518842936737816) (lf 122608365592731) (lf 122608365592731)) (node (lf 2105521) (lf 7896107283534492270646) (lf 2105521) (lf 2105521)) (node (lf 15638241445) (lf 7231871364596804927524) (lf 15638241445) (lf 15638241445)) (lf 3350935)) (node (node (lf 1044931881915957412) (lf 8855337958876459368472) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 990906280989720716) (lf 1098966829294845966) (lf 990906280989720716) (lf 990906280989720716)) (lf 66528305913909) (lf 3228023))) (node (node (node (lf 42334217805837) (lf 981871586225446942) (lf 42334217805837) (lf 42334217805837)) (node (lf 2007221) (lf 7600815249972386922526) (lf 2007221) (lf 2007221)) (node (lf 5973401625) (lf 747687700647411720) (lf 5973401625) (lf 5973401625)) (lf 114852675792889672658288700)) (node (node (lf 152837888065560) (lf 1080977167783411779) (lf 152837888065560) (lf 152837888065560)) (node (lf 16980091067) (lf 7822239234749645635624) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 9224110705267177717774) (lf 1826911) (lf 1826911)) (lf 3424537)) (node (node (lf 319523) (lf 6715371531134182948888) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 9150539933640156676168) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789159081) (lf 1098989370759610404) (lf 132506789159081) (lf 132506789159081)) (lf 3457357)) (node (node (lf 11879686285) (lf 9298140881439586730008) (lf 11879686285) (lf 11879686285)) (node (lf 1712209) (lf 747687708901818404) (lf 1712209) (lf 1712209)) (lf 134705544077493) (lf 3277179))) (node (node (node (lf 43431850270731) (lf 981877083783626787) (lf 43431850270731) (lf 43431850270731)) (node (lf 3825655861) (lf 6863008537417445982238) (lf 3825655861) (lf 3825655861)) (node (lf 67626206978075) (lf 1126007667169984520) (lf 67626206978075) (lf 67626206978075)) (lf 17114816759)) (node (node (lf 10404368998033204142090) (lf 1135039055815114819) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8523341871) (lf 7822347321140702724136) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 1107996568537972750) (lf 14967038111) (lf 14967038111)) (lf 3227941)) (node (node (lf 10846928735012546469922) (lf 7379481339386699038744) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 12101532535098593320968) (lf 10805411848) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 13429788193594314407980) (lf 1126010968658100262) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3539291)) (node (node (lf 1450159) (lf 9371657643955939688476) (lf 1450159) (lf 1450159)) (node (lf 1728595) (lf 91270270517286) (lf 1728595) (lf 1728595)) (lf 136905775308983) (lf 684626312694005776)))) (node (node (node (node (lf 2483134469) (lf 1080943082922860560) (lf 2483134469) (lf 2483134469)) (node (lf 11879702697) (lf 8043600157037493141532) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785989) (lf 137452510781562) (lf 121510330785989) (lf 121510330785989)) (lf 9445854497302812360888)) (node (node (lf 9346855575561) (lf 1080962874132160564) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 8043699237328807100446) (lf 1531963) (lf 1531963)) (node (lf 138003407790235) (lf 7231871351402665394188) (lf 138003407790235) (lf 138003407790235)) (lf 3318163)) (node (node (lf 14832345243) (lf 7379535378184181071888) (lf 14832345243) (lf 14832345243)) (node (lf 1564861) (lf 7822320302841473335342) (lf 1564861) (lf 1564861)) (node (lf 2105561) (lf 909834887203684378) (lf 2105561) (lf 2105561)) (lf 3440943)) (node (node (lf 89462576903014139050622984) (lf 9150404799263056248856) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 114912724082885) (lf 738668406630522894) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846332147) (lf 1108000970611015762) (lf 16846332147) (lf 16846332147)) (lf 3244397))) (node (node (node (lf 40133852274697) (lf 981870486713819164) (lf 40133852274697) (lf 40133852274697)) (node (lf 1482805) (lf 8043744272225569259548) (lf 1482805) (lf 1482805)) (node (lf 7986733143) (lf 945833992576417800) (lf 7986733143) (lf 7986733143)) (lf 1144052860663513274)) (node (node (lf 14295670917) (lf 1080973869248479299) (lf 14295670917) (lf 14295670917)) (node (lf 4094124077) (lf 7600842277067709333544) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 1126010966913269772) (lf 6241755165) (lf 6241755165)) (lf 3211535)) (node (node (lf 8191210140627843104910) (lf 7526983234382605828120) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 680003) (lf 7896107285733515526202) (lf 680003) (lf 680003)) (node (lf 1099005867796758692) (lf 9076545771971115532324) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3473729)) (node (node (lf 12550791341) (lf 7600977376260437671960) (lf 12550791341) (lf 12550791341)) (node (lf 14027448523) (lf 1157515274522755098) (lf 14027448523) (lf 14027448523)) (lf 1675405039931916340) (lf 3342711))) (node (node (node (lf 112711552868493) (lf 1134993975837745182) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 9150341752166807830558) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 1098968476816801800) (lf 8120901657) (lf 8120901657)) (lf 1153060609606975708)) (node (node (lf 5972893705) (lf 1135023662652096547) (lf 5972893705) (lf 5972893705)) (node (lf 12684992669) (lf 7379535391378320605224) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 747675610717143054) (lf 6376087583) (lf 6376087583)) (lf 3162395)) (node (node (lf 10773132748219717271556) (lf 7822176175558769311768) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1026937276696404100) (lf 9298140910026889052236) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1117020815994978472) (lf 9224480012531250675748) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3490127)) (node (node (lf 97318390243469) (lf 6420178592157042720796) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416017) (lf 111061681578020) (lf 5436416017) (lf 5436416017)) (lf 9150688575524852891828) (lf 3416479))) (node (node (node (lf 25840603750411) (lf 810742494416699427) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825639465) (lf 7527109338470707314718) (lf 3825639465) (lf 3825639465)) (node (lf 12765570287955625000986) (lf 134153975529480) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 1056893)) (node (node (lf 120407194837147) (lf 7379382255796850196496) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 8043744278822639026216) (lf 12819325087) (lf 12819325087)) (node (lf 778329) (lf 9224317870850037137422) (lf 778329) (lf 778329)) (lf 3162407)) (node (node (lf 1324087980348203042) (lf 7895990173451506008088) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 15638077641) (lf 738678858970333196) (lf 15638077641) (lf 15638077641)) (node (lf 17114734799) (lf 1044926380263669798) (lf 17114734799) (lf 17114734799)) (lf 3440993)) (node (node (lf 1433767) (lf 6715371533333206204444) (lf 1433767) (lf 1433767)) (node (lf 1522266157712302146) (lf 111063828799556) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 1144050661371822262) (lf 756683906732064784))))) (node (node (node (node (node (lf 286725) (lf 837748699420712976) (lf 286725) (lf 286725)) (node (lf 11745419407) (lf 8043537106642709839900) (lf 11745419407) (lf 11745419407)) (node (lf 133055538430163) (lf 1098986072023400516) (lf 133055538430163) (lf 133055538430163)) (lf 66528440393833)) (node (node (lf 9961593105863934074890) (lf 1080958476085461027) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8120639513) (lf 8855274911780210950174) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139083) (lf 6051225687487578062860) (lf 138003542139083) (lf 138003542139083)) (lf 2105593)) (node (node (lf 981886983952629915) (lf 6862900443329807499280) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819226783) (lf 8043618180232095678508) (lf 12819226783) (lf 12819226783)) (node (lf 106390194915959185433296928) (lf 9224480000436622770190) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326247)) (node (node (lf 819750800968704134) (lf 6715425574329711493144) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 120410416455883) (lf 882794047046451212) (lf 120410416455883) (lf 120410416455883)) (node (lf 17047617710) (lf 9224471006431507546150) (lf 17047617710) (lf 17047617710)) (lf 3162467))) (node (node (node (lf 13221601413) (lf 1143993478645571600) (lf 13221601413) (lf 13221601413)) (node (lf 16174686381) (lf 8855274910680699322396) (lf 16174686381) (lf 16174686381)) (node (lf 16443416787) (lf 1126015366369067090) (lf 16443416787) (lf 16443416787)) (lf 69827377979483)) (node (node (lf 82209907429036952849072136) (lf 927841584031490102) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11585104751533025091610) (lf 9371909846634584522782) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9224362949183415074970) (lf 9076545758776975998988) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3482023)) (node (node (lf 8117414157133615939724) (lf 6862891440528599253016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548473) (lf 8043618184630142189620) (lf 1548473) (lf 1548473)) (node (lf 876611) (lf 945866982757646362) (lf 876611) (lf 876611)) (lf 3391797)) (node (node (lf 128104447402149) (lf 7896044216647034552344) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724033677) (lf 882794047180668942) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023667) (lf 1126027463748436072) (lf 2023667) (lf 2023667)) (lf 3482023))) (node (node (node (lf 1006739467) (lf 783713201077731358) (lf 1006739467) (lf 1006739467)) (node (lf 11363716799950966136868) (lf 6346436652957855711262) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804653068499) (lf 1125977980355592200) (lf 135804653068499) (lf 135804653068499)) (lf 68727732084845)) (node (node (lf 116560313417860) (lf 1080976068271767587) (lf 116560313417860) (lf 116560313417860)) (node (lf 8389107765) (lf 7822230227550390878248) (lf 8389107765) (lf 8389107765)) (node (lf 14832853149) (lf 6125057700878335901710) (lf 14832853149) (lf 14832853149)) (lf 3490065)) (node (node (lf 270361) (lf 8855148807692109463576) (lf 270361) (lf 270361)) (node (lf 11953868503918561476612) (lf 8043708259921224646714) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66527500509225) (lf 882795694166409252) (lf 66527500509225) (lf 66527500509225)) (lf 3195205)) (node (node (lf 1523886) (lf 9150512885654113337368) (lf 1523886) (lf 1523886)) (node (lf 1695947) (lf 141300801421338) (lf 1695947) (lf 1695947)) (lf 139104933028053) (lf 3473785))) (node (node (node (lf 918828891648401540) (lf 783718698635870248) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11437512784544570728486) (lf 8043555122140730982430) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14564368585) (lf 91266713174024) (lf 14564368585) (lf 14564368585)) (lf 2089087)) (node (node (lf 50029859676187) (lf 1080983764853276707) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341807) (lf 7527172394363048755240) (lf 4228341807) (lf 4228341807)) (node (lf 8523603999) (lf 7748515294555805351950) (lf 8523603999) (lf 8523603999)) (lf 3375389)) (node (node (lf 125906229502117) (lf 9371702677753190219800) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430101639) (lf 88520215609352) (lf 14430101639) (lf 14430101639)) (node (lf 68726792478765) (lf 9002893904764476096550) (lf 68726792478765) (lf 68726792478765)) (lf 3293523)) (node (node (lf 1360121175547961382) (lf 7600770212876601507868) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14027448465) (lf 1098968479837356068) (lf 14027448465) (lf 14027448465)) (lf 69827109511223) (lf 3383707)))) (node (node (node (node (lf 1161964990027087876) (lf 927820693310562320) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 7583703087) (lf 6862972507520915324956) (lf 7583703087) (lf 7583703087)) (node (lf 51132995625029) (lf 115462277963858) (lf 51132995625029) (lf 51132995625029)) (lf 66528306077753)) (node (node (lf 113811198828687) (lf 1135001672419401772) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622839) (lf 7527172388865490616350) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 6125057699778824273932) (lf 122610245066907) (lf 122610245066907)) (lf 3195139)) (node (node (lf 51129237069837) (lf 8043492064049366286352) (lf 51129237069837) (lf 51129237069837)) (node (lf 516153) (lf 8043699245025388494892) (lf 516153) (lf 516153)) (node (lf 2105567) (lf 7748371185964799000602) (lf 2105567) (lf 2105567)) (lf 3375405)) (node (node (lf 100067236438150) (lf 6863008534118911098904) (lf 100067236438150) (lf 100067236438150)) (node (lf 14631420107) (lf 945844441829752844) (lf 14631420107) (lf 14631420107)) (node (lf 1974385) (lf 1098989372907094084) (lf 1974385) (lf 1974385)) (lf 3309923))) (node (node (node (lf 11208351879) (lf 711654507528044572) (lf 11208351879) (lf 11208351879)) (node (lf 12550856885) (lf 7896107269240841109532) (lf 12550856885) (lf 12550856885)) (node (lf 14832804037) (lf 137449758998636) (lf 14832804037) (lf 14832804037)) (lf 69827243499579)) (node (node (lf 936836693155233932) (lf 1144014369366499382) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12819325083) (lf 9371927861033094037534) (lf 12819325083) (lf 12819325083)) (node (lf 6241869901) (lf 9076680866765797359628) (lf 6241869901) (lf 6241869901)) (lf 3178761)) (node (node (lf 6375596059) (lf 6198817661073102192664) (lf 6375596059) (lf 6375596059)) (node (lf 1515681) (lf 7379535399074901999670) (lf 1515681) (lf 1515681)) (node (lf 1982692) (lf 1107996569343279130) (lf 1982692) (lf 1982692)) (lf 3473719)) (node (node (lf 128105521160357) (lf 7822320290746845429784) (lf 128105521160357) (lf 128105521160357)) (node (lf 936861435992506508) (lf 945844441963970574) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007157) (lf 1126035160329830518) (lf 2007157) (lf 2007157)) (lf 3277173))) (node (node (node (lf 24740957921293) (lf 918821190502735902) (lf 24740957921293) (lf 24740957921293)) (node (lf 1548469) (lf 6862945487022662680606) (lf 1548469) (lf 1548469)) (node (lf 1777753) (lf 1044919782924828680) (lf 1777753) (lf 1777753)) (lf 68727329366109)) (node (node (lf 5838921759) (lf 1135019264605519939) (lf 5838921759) (lf 5838921759)) (node (lf 12685107381) (lf 9371756729744811786280) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 738668411462385678) (lf 16980353229) (lf 16980353229)) (lf 3277079)) (node (node (lf 1319065) (lf 6346436649659320827928) (lf 1319065) (lf 1319065)) (node (lf 125908377215173) (lf 9150566947541339553850) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474212521) (lf 945866983428735012) (lf 128108474212521) (lf 128108474212521)) (lf 3342661)) (node (node (lf 11068532865974057410596) (lf 8043744270026546003992) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1827023) (lf 1157560354500165658) (lf 1827023) (lf 1827023)) (lf 136905641074869) (lf 3187075))) (node (node (node (lf 1171471) (lf 918826688061136936) (lf 1171471) (lf 1171471)) (node (lf 16577388711) (lf 6862999530218191224862) (lf 16577388711) (lf 16577388711)) (node (lf 14564270233) (lf 945863679390810120) (lf 14564270233) (lf 14564270233)) (lf 115457138711704186634616894)) (node (node (lf 50031738740763) (lf 1144034160575987747) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309023) (lf 8043681228427855724584) (lf 4228309023) (lf 4228309023)) (node (lf 14967070879) (lf 1044946173754671118) (lf 14967070879) (lf 14967070879)) (lf 3490077)) (node (node (lf 1026919682362613892) (lf 6641611576436974796824) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14362984582) (lf 107762944606216) (lf 14362984582) (lf 14362984582)) (node (lf 62129722466349) (lf 111061815361574) (lf 62129722466349) (lf 62129722466349)) (lf 3359067)) (node (node (lf 1360121175480778766) (lf 8855148809891132719132) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 16174948553) (lf 141300801519654) (lf 16174948553) (lf 16174948553)) (lf 1684415537855774774) (lf 3506559)))) (node (node (node (node (lf 872488965) (lf 981863889644052496) (lf 872488965) (lf 872488965)) (node (lf 7583703081) (lf 8043591149838238384156) (lf 7583703081) (lf 7583703081)) (node (lf 12544308438262711230532) (lf 17248632940) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 113643749955257345633878072)) (node (node (lf 927837191354318991) (lf 1135002771931029550) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416524441) (lf 8043681222930297585694) (lf 12416524441) (lf 12416524441)) (node (lf 138003407855819) (lf 9002749775282748817420) (lf 138003407855819) (lf 138003407855819)) (lf 3260675)) (node (node (lf 10478164998020239958028) (lf 7379472327789397770256) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1056829) (lf 9371783754641110941742) (lf 1056829) (lf 1056829)) (node (lf 2105565) (lf 747682207786909722) (lf 2105565) (lf 2105565)) (lf 3506477)) (node (node (lf 57727112241189) (lf 7822239225953552613400) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625468941) (lf 1107974028415385612) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175145169) (lf 1044950575827714130) (lf 16175145169) (lf 16175145169)) (lf 3309929))) (node (node (node (lf 22541129293829) (lf 837755297094647836) (lf 22541129293829) (lf 22541129293829)) (node (lf 16241836212) (lf 8043699236229295472668) (lf 16241836212) (lf 16241836212)) (node (lf 5973401683) (lf 738668406630367240) (lf 5973401683) (lf 5973401683)) (lf 139105067032763)) (node (node (lf 12147990681) (lf 954873077803057219) (lf 12147990681) (lf 12147990681)) (node (lf 16845856923) (lf 6641611585233067819048) (lf 16845856923) (lf 16845856923)) (node (lf 8389369941) (lf 111060070531084) (lf 8389369941) (lf 8389369941)) (lf 3326217)) (node (node (lf 855771900802187406) (lf 6715326495137909162008) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 2105505) (lf 8043681236124437119030) (lf 2105505) (lf 2105505)) (node (lf 16443547845) (lf 909818395200110628) (lf 16443547845) (lf 16443547845)) (lf 3375425)) (node (node (lf 1044936279962468516) (lf 9150485864056349065240) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1695823) (lf 1107974028549603342) (lf 1695823) (lf 1695823)) (lf 68727329169461) (lf 3252619))) (node (node (node (lf 81000833945388945089052676) (lf 981871586225709086) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416622757) (lf 7822176178857304195102) (lf 12416622757) (lf 12416622757)) (node (lf 8120901717) (lf 882795691481792520) (lf 8120901717) (lf 8120901717)) (lf 114852675792889672121417788)) (node (node (lf 152837888065566) (lf 1135020364117164099) (lf 152837888065566) (lf 152837888065566)) (node (lf 12685058221) (lf 7896026211044618059816) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 7231871352502177021966) (lf 6376087639) (lf 6376087639)) (lf 3473689)) (node (node (lf 1351717) (lf 6862945483724127797272) (lf 1351717) (lf 1351717)) (node (lf 1026937276964864197) (lf 9150548940839411433544) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 136904835670185) (lf 1107996570014367780) (lf 136904835670185) (lf 136904835670185)) (lf 3490125)) (node (node (lf 12684992677) (lf 9372062965723380514840) (lf 12684992677) (lf 12684992677)) (node (lf 5436465169) (lf 747687706754334756) (lf 5436465169) (lf 5436465169)) (lf 9298276040563618513108) (lf 3309947))) (node (node (node (lf 25840603766799) (lf 1080956277062393896) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655849) (lf 7379517371482252951582) (lf 3825655849) (lf 3825655849)) (node (lf 67626341195803) (lf 115462277578760) (lf 67626341195803) (lf 67626341195803)) (lf 9445881521099733975230)) (node (node (lf 10404369013426366930954) (lf 1135043453861691427) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8523341855) (lf 9150512894450206359592) (lf 8523341855) (lf 8523341855)) (node (lf 17114587343) (lf 1126010967047487502) (lf 17114587343) (lf 17114587343)) (lf 3260709)) (node (node (lf 10846928735012546469922) (lf 7527055291976643887128) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14027399365) (lf 137449758998536) (lf 14027399365) (lf 14027399365)) (node (lf 13429734148749316948012) (lf 945847188461338662) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3318163)) (node (node (lf 11879702695) (lf 6346436651858344083484) (lf 11879702695) (lf 11879702695)) (node (lf 50033618231379) (lf 1125991177113255974) (lf 50033618231379) (lf 50033618231379)) (lf 140204310421687) (lf 702640709056036880)))) (node (node (node (node (lf 4630618117) (lf 1116971880478433296) (lf 4630618117) (lf 4630618117)) (node (lf 11879702673) (lf 7379535384781250838556) (lf 11879702673) (lf 11879702673)) (node (lf 134705007206611) (lf 141304023040122) (lf 134705007206611) (lf 134705007206611)) (lf 9445854497302812229816)) (node (node (lf 26939175854093) (lf 1116991671687995444) (lf 26939175854093) (lf 26939175854093)) (node (lf 67624059232283) (lf 8043708244528061857822) (lf 67624059232283) (lf 67624059232283)) (node (lf 9224371956933029675210) (lf 909818393589497868) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326211)) (node (node (lf 121506572230797) (lf 8043618164838932889616) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564857) (lf 7896107279136445759534) (lf 1564857) (lf 1564857)) (node (lf 1777825) (lf 7748515301152875118618) (lf 1777825) (lf 1777825)) (lf 3457327)) (node (node (lf 89464347826477860678582308) (lf 9297978751853001097240) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 114912724082829) (lf 738678859104550926) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443662547) (lf 1126015369120530514) (lf 16443662547) (lf 16443662547)) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 1080949679992365084) (lf 40134926016521) (lf 40134926016521)) (node (lf 1387141674337476644) (lf 8855419025868775440412) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14564384979) (lf 1044913185854963720) (lf 14564384979) (lf 14564384979)) (lf 1144052860663316666)) (node (node (lf 98966516727940) (lf 1117002666804314179) (lf 98966516727940) (lf 98966516727940)) (node (lf 4094124061) (lf 7895990182247599030312) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 9224479999337111142412) (lf 8389369885) (lf 8389369885)) (lf 3244303)) (node (node (lf 999903581619609742) (lf 7600770210677578252312) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1613893) (lf 8043681238323460374586) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 9224119724561060380708) (lf 1908841) (lf 1908841)) (lf 3506497)) (node (node (lf 12483674284) (lf 8043699234030272217112) (lf 12483674284) (lf 12483674284)) (node (lf 14027448523) (lf 747686059164614682) (lf 14027448523) (lf 14027448523)) (lf 1675407238955171892) (lf 3375481))) (node (node (node (lf 112711552835717) (lf 1134993975838007326) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825655847) (lf 9297915704756752678942) (lf 3825655847) (lf 3825655847)) (node (lf 14564384981) (lf 1107975676205760520) (lf 14564384981) (lf 14564384981)) (lf 1153060609606975676)) (node (node (lf 10330573028833030774792) (lf 1135023662652096579) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091053) (lf 7600896320263237877800) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 9002758783581515202574) (lf 8523604055) (lf 8523604055)) (lf 3195163)) (node (node (lf 10773132750418740527108) (lf 7895963151853741735960) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276964839556) (lf 9298122900026426048596) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1117024664621220008) (lf 909834888008990758) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3162451)) (node (node (lf 103915460010125) (lf 6641539521041959993372) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965201) (lf 141300801503268) (lf 7583965201) (lf 7583965201)) (lf 9298262528114529304756) (lf 3473789))) (node (node (node (lf 43433863536651) (lf 918828887084204067) (lf 43433863536651) (lf 43433863536651)) (node (lf 3825639449) (lf 7600896314765679738910) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961242) (lf 135253487173640) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056889)) (node (node (lf 120409073885339) (lf 5829873768000938803216) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325179) (lf 9150548923247225389096) (lf 17114325179) (lf 17114325179)) (node (lf 778321) (lf 1098956382189486094) (lf 778321) (lf 778321)) (lf 3211559)) (node (node (lf 100617059377319) (lf 8043564126041450856472) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638143177) (lf 1157515273583230988) (lf 15638143177) (lf 15638143177)) (node (lf 17114734767) (lf 1098969576329019430) (lf 17114734767) (lf 17114734767)) (lf 3473761)) (node (node (lf 12819226767) (lf 6862945485923151052828) (lf 12819226767) (lf 12819226767)) (node (lf 1522266157846519874) (lf 141300801765444) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 1117028513516011702) (lf 774698303698001936))))) (node (node (node (node (node (lf 548869) (lf 900799095143686160) (lf 548869) (lf 548869)) (node (lf 1450033) (lf 9150341751067296202780) (lf 1450033) (lf 1450033)) (node (lf 133055538446547) (lf 1126007669787672644) (lf 133055538446547) (lf 133055538446547)) (lf 66528440393817)) (node (node (lf 9961593105864873598986) (lf 1116987273641295907) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416639157) (lf 9150422816960100646942) (lf 12416639157) (lf 12416639157)) (node (lf 121510733373595) (lf 6125012663782550487052) (lf 121510733373595) (lf 121510733373595)) (lf 2105585)) (node (node (lf 119859250954395) (lf 7379409277394614468624) (lf 119859250954395) (lf 119859250954395)) (node (lf 17114325167) (lf 7822320301741961707564) (lf 17114325167) (lf 17114325167)) (node (lf 1827037) (lf 6125057707475405668378) (lf 1827037) (lf 1827037)) (lf 3424553)) (node (node (lf 100067236446375) (lf 7379508360984463310872) (lf 100067236446375) (lf 100067236446375)) (node (lf 119860593524939) (lf 1157532865769537548) (lf 119860593524939) (lf 119860593524939)) (node (lf 16107815086) (lf 945866985576218692) (lf 16107815086) (lf 16107815086)) (lf 3195235))) (node (node (node (lf 1351813) (lf 756688304778575896) (lf 1351813) (lf 1351813)) (node (lf 11879653521) (lf 9150422815860589019164) (lf 11879653521) (lf 11879653521)) (node (lf 134704738771141) (lf 1126027460996972648) (lf 134704738771141) (lf 134704738771141)) (lf 69827377979451)) (node (node (lf 82209907429036952849055752) (lf 981884780365135907) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548475) (lf 8855419026968287068190) (lf 1548475) (lf 1548475)) (node (lf 9224371956382669815962) (lf 9224119711366920847372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3514795)) (node (node (lf 1302559) (lf 7379400274593406222360) (lf 1302559) (lf 1302559)) (node (lf 1548465) (lf 7822320306140008218676) (lf 1548465) (lf 1548465)) (node (lf 876579) (lf 1044946174559977498) (lf 876579) (lf 876579)) (lf 3424565)) (node (node (lf 128104984289447) (lf 8043618169236979400728) (lf 128104984289447) (lf 128104984289447)) (node (lf 121509793800333) (lf 1157532865903755278) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315731) (lf 135253487173740) (lf 16846315731) (lf 16846315731)) (lf 3506545))) (node (node (node (lf 1812045835) (lf 819741997224189982) (lf 1812045835) (lf 1812045835)) (node (lf 12416622757) (lf 6420223629252828135454) (lf 12416622757) (lf 12416622757)) (node (lf 16577650899) (lf 882790193923571720) (lf 16577650899) (lf 16577650899)) (lf 68727732084829)) (node (node (lf 3691241497) (lf 1117004865827602467) (lf 3691241497) (lf 3691241497)) (node (lf 4094009373) (lf 7896017203845363302440) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 7231862345302922264590) (lf 14832804045) (lf 14832804045)) (lf 3522833)) (node (node (lf 270353) (lf 9150296712871999160344) (lf 270353) (lf 270353)) (node (lf 117111747322053) (lf 8043735281518988918842) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621357445551554600) (lf 9002893903664964468772) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3227973)) (node (node (lf 1417261) (lf 9298086838244058185752) (lf 1417261) (lf 1417261)) (node (lf 13893197967) (lf 945844442769276954) (lf 13893197967) (lf 13893197967)) (lf 139104933028021) (lf 3506553))) (node (node (node (lf 918828892453732493) (lf 819747495654899752) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639143) (lf 6862972508620426952734) (lf 12416639143) (lf 12416639143)) (node (lf 16711885013) (lf 1098969576328445960) (lf 16711885013) (lf 16711885013)) (lf 69827243728991)) (node (node (lf 50029725442059) (lf 1117012562409111587) (lf 50029725442059) (lf 50029725442059)) (node (lf 4228341791) (lf 7600959370658021179432) (lf 4228341791) (lf 4228341791)) (node (lf 14967070935) (lf 882783599538503694) (lf 14967070935) (lf 14967070935)) (lf 3391773)) (node (node (lf 810742502202318980) (lf 6420241640352802766872) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14362984648) (lf 88521021014024) (lf 14362984648) (lf 14362984648)) (node (lf 59930564993069) (lf 9224254833649393369126) (lf 59930564993069) (lf 59930564993069)) (lf 3342675)) (node (node (lf 1360113478899384334) (lf 7822131141761518780444) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 14027432137) (lf 1125990077601628196) (lf 14027432137) (lf 14027432137)) (lf 66528440148023) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 954842291477438480) (lf 1106053) (lf 1106053)) (node (lf 3288702993) (lf 7379481341585722294300) (lf 3288702993) (lf 3288702993)) (node (lf 64327135158341) (lf 141301338685522) (lf 64327135158341) (lf 64327135158341)) (lf 113643749955258445950943320)) (node (node (lf 783713206245908614) (lf 918829986595848227) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416622761) (lf 7600959365160463040542) (lf 12416622761) (lf 12416622761)) (node (lf 138003676356811) (lf 7231862344203410636812) (lf 138003676356811) (lf 138003676356811)) (lf 3219847)) (node (node (lf 10478020867438799962124) (lf 9297870661063897497616) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 516145) (lf 7379508373079091216430) (lf 516145) (lf 516145)) (node (lf 1826977) (lf 7231871359099246788634) (lf 1826977) (lf 1826977)) (lf 3391789)) (node (node (lf 1384489) (lf 7379517368183718068248) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1157540562351046668) (lf 1679437) (lf 1679437)) (node (lf 62129722695761) (lf 1107996572161851460) (lf 62129722695761) (lf 62129722695761)) (lf 3342691))) (node (node (node (lf 1171591) (lf 774704900767768604) (lf 1171591) (lf 1171591)) (node (lf 16308986037) (lf 8043681221830785957916) (lf 16308986037) (lf 16308986037)) (node (lf 16443416773) (lf 639588113840177160) (lf 16443416773) (lf 16443416773)) (lf 13946306041455445885018)) (node (node (lf 7674638256168252850316) (lf 963872580610506787) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16845889723) (lf 9372062969021915398174) (lf 16845889723) (lf 16845889723)) (node (lf 8389369947) (lf 9224254819355742208012) (lf 8389369947) (lf 8389369947)) (lf 3211529)) (node (node (lf 4228112399) (lf 6346391613663047041048) (lf 4228112399) (lf 4228112399)) (node (lf 2105529) (lf 8043618185729653817398) (lf 2105529) (lf 2105529)) (node (lf 16443580645) (lf 1126010967852793882) (lf 16443580645) (lf 16443580645)) (lf 3359035)) (node (node (lf 828759099802173604) (lf 7896107267041817853976) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 990906280989769868) (lf 1044923633766301710) (lf 990906280989769868) (lf 990906280989769868)) (lf 68727597867093) (lf 3162487))) (node (node (node (lf 42333143965709) (lf 927828389891956766) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482917) (lf 7379454321087469649950) (lf 1482917) (lf 1482917)) (node (lf 5973401685) (lf 1098962979258581000) (lf 5973401685) (lf 5973401685)) (lf 68727329366077)) (node (node (lf 152835740385304) (lf 1144026463994478627) (lf 152835740385304) (lf 152835740385304)) (node (lf 12685107373) (lf 7379517376979811090472) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 9002749776382260445198) (lf 14832738461) (lf 14832738461)) (lf 3293463)) (node (node (lf 1319057) (lf 6420223625954293252120) (lf 1319057) (lf 1319057)) (node (lf 125907571875973) (lf 9298140900131284402234) (lf 125907571875973) (lf 125907571875973)) (node (lf 136905372803273) (lf 1044946175231066148) (lf 136905372803273) (lf 136905372803273)) (lf 3424585)) (node (node (lf 90673421238059478307602444) (lf 9150548914451132366872) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972559) (lf 1125988427864424474) (lf 14966972559) (lf 14966972559)) (lf 139104664461525) (lf 3195259))) (node (node (node (lf 17043571204107) (lf 927833887450095656) (lf 17043571204107) (lf 17043571204107)) (node (lf 1107989974287311014) (lf 7379508364282998194206) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711884953) (lf 1044942872669356040) (lf 16711884953) (lf 16711884953)) (lf 14093889002893577273406)) (node (node (lf 50031738707979) (lf 1117024657037197379) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341879) (lf 9150485872852442087464) (lf 8523341879) (lf 8523341879)) (node (lf 14967038159) (lf 111060204748814) (lf 14967038159) (lf 14967038159)) (lf 3178789)) (node (node (lf 1026919682631049348) (lf 6715398552731947221016) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1646665) (lf 115459526115336) (lf 1646665) (lf 1646665)) (node (lf 68726792233005) (lf 1098989370893828134) (lf 68726792233005) (lf 68726792233005)) (lf 3391835)) (node (node (lf 11879702695) (lf 9150296715071022415900) (lf 11879702695) (lf 11879702695)) (node (lf 14027399313) (lf 945847192018108454) (lf 14027399313) (lf 14027399313)) (lf 140204444672215) (lf 3539327)))) (node (node (node (node (lf 2483101701) (lf 981863889644314640) (lf 2483101701) (lf 2483101701)) (node (lf 7583703057) (lf 6863008536317934354460) (lf 7583703057) (lf 7583703057)) (node (lf 119311307530437) (lf 141303620386932) (lf 119311307530437) (lf 119311307530437)) (lf 136905775554793)) (node (node (lf 927837191354310790) (lf 918833285130780707) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16711622825) (lf 9150485867354883948574) (lf 16711622825) (lf 16711622825)) (node (lf 120410684874907) (lf 9076536751577721241612) (lf 120410684874907) (lf 120410684874907)) (lf 3285391)) (node (node (lf 10537361549) (lf 7379508356586416799760) (lf 10537361549) (lf 10537361549)) (node (lf 466993) (lf 7527172397661583638574) (lf 466993) (lf 466993)) (node (lf 1810593) (lf 9002758790178584969242) (lf 1810593) (lf 1810593)) (lf 3359023)) (node (node (lf 57727112241161) (lf 7896026202248525037592) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249052440094493409292) (lf 1157560353560641548) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1153054011328954544) (lf 115462277791826) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3342697))) (node (node (node (lf 40133315338245) (lf 918820090991108124) (lf 40133315338245) (lf 40133315338245)) (node (lf 16241868980) (lf 8043708243428550230044) (lf 16241868980) (lf 16241868980)) (node (lf 6376054867) (lf 882783596853706760) (lf 6376054867) (lf 6376054867)) (lf 140204578660539)) (node (node (lf 14295474329) (lf 981894675969933347) (lf 14295474329) (lf 14295474329)) (node (lf 1548349) (lf 6715398561528040243240) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 1098989369148997644) (lf 6241820701) (lf 6241820701)) (lf 3195149)) (node (node (lf 999887088878043278) (lf 6862900447727854010392) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 9445588753034933305504) (lf 9150485880549023481910) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16443547813) (lf 7748380198661611896868) (lf 16443547813) (lf 16443547813)) (lf 3408193)) (node (node (lf 1044936280432255142) (lf 9298059816646293913624) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 183624750727247) (lf 1125988427059118094) (lf 183624750727247) (lf 183624750727247)) (lf 1675407239156768852) (lf 3277175))) (node (node (node (lf 81000834017446539126980612) (lf 1080950779504255006) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685058213) (lf 7895963155152276619294) (lf 12685058213) (lf 12685058213)) (node (lf 5973385241) (lf 111061680553992) (lf 5973385241) (lf 5973385241)) (lf 114852675792886373586534460)) (node (node (lf 1253401) (lf 1080980466318344259) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 8043600163634562908200) (lf 12685058205) (lf 12685058205)) (node (lf 6376087631) (lf 909818393723715598) (lf 6376087631) (lf 6376087631)) (lf 3490073)) (node (node (lf 29140078370853) (lf 7379454317788934766616) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284611965060) (lf 9372062992111659581512) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1117024664621449416) (lf 1126010968523882532) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3359055)) (node (node (lf 11611185293) (lf 6198817663272125448220) (lf 11611185293) (lf 11611185293)) (node (lf 5436448841) (lf 882795697723179044) (lf 5436448841) (lf 5436448841)) (lf 9298276040563618513076) (lf 3375485))) (node (node (node (lf 43432789811215) (lf 1116985074618228776) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655833) (lf 8043600158137004769310) (lf 3825655833) (lf 3825655833)) (node (lf 67626072694811) (lf 127556905664520) (lf 67626072694811) (lf 67626072694811)) (lf 2105473)) (node (node (lf 10404369013426501148682) (lf 1135043453861691459) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325111) (lf 9298086847040151207976) (lf 12819325111) (lf 12819325111)) (node (lf 14966972575) (lf 945833994321805326) (lf 14966972575) (lf 14966972575)) (lf 3309861)) (node (node (lf 1324083581899038754) (lf 7600842268271616311320) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 14564270277) (lf 725157614727577612) (lf 14564270277) (lf 14564270277)) (node (lf 13429788191944845393964) (lf 9002956955159259398182) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3375457)) (node (node (lf 12819226791) (lf 6420223628153316507676) (lf 12819226791) (lf 12819226791)) (node (lf 12470404365078758056002) (lf 111063828299809) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 140204310192311) (lf 711647908310794256)))) (node (node (node (node (lf 4630814725) (lf 1116971880478695440) (lf 4630814725) (lf 4630814725)) (node (lf 16174686383) (lf 7600896313666168111132) (lf 16174686383) (lf 16174686383)) (node (lf 14832804051) (lf 1044950573076250706) (lf 14832804051) (lf 14832804051)) (lf 9445854497302006923448)) (node (node (lf 26939175854089) (lf 1135006070465789987) (lf 26939175854089) (lf 26939175854089)) (node (lf 67624193450011) (lf 8043735266125826129950) (lf 67624193450011) (lf 67624193450011)) (node (lf 8191345281055680184474) (lf 7748380185467472363532) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3350935)) (node (node (lf 12684861581) (lf 5829873772398985314328) (lf 12684861581) (lf 12684861581)) (node (lf 1564849) (lf 8043681231726390607918) (lf 1564849) (lf 1564849)) (node (lf 2105553) (lf 882790196608270362) (lf 2105553) (lf 2105553)) (lf 3506479)) (node (node (lf 89464347826477860678565896) (lf 9371765728147973521432) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 121509793849541) (lf 738668412871671822) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007283) (lf 127556905697384) (lf 2007283) (lf 2007283)) (lf 3375473))) (node (node (node (lf 40134926082057) (lf 1116978477548199964) (lf 40134926082057) (lf 40134926082057)) (node (lf 11363716799950966136868) (lf 9150566931048665137180) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804250415315) (lf 78072573444104) (lf 135804250415315) (lf 135804250415315)) (lf 1135045111048782010)) (node (node (lf 116558702772356) (lf 1135017065582231619) (lf 116558702772356) (lf 116558702772356)) (node (lf 8389107771) (lf 6715425583125804515368) (lf 8389107771) (lf 8389107771)) (node (lf 14832853205) (lf 6051225688587089690638) (lf 14832853205) (lf 14832853205)) (lf 3293455)) (node (node (lf 1318945) (lf 7822131139562495524888) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 9150485882748046737466) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642313) (lf 909834887874773028) (lf 66528037642313) (lf 66528037642313)) (lf 3522881)) (node (node (lf 12483674284) (lf 7822347312344609701912) (lf 12483674284) (lf 12483674284)) (node (lf 1712335) (lf 882794047985975322) (lf 1712335) (lf 1712335)) (lf 136905641320629) (lf 3408249))) (node (node (node (lf 112711552966797) (lf 1144001175226703902) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228309031) (lf 9371702681051725103134) (lf 4228309031) (lf 4228309031)) (node (lf 14564384969) (lf 882796790993436680) (lf 14564384969) (lf 14564384969)) (lf 9445872513900345000124)) (node (node (lf 118759605141657) (lf 981902372551442467) (lf 118759605141657) (lf 118759605141657)) (node (lf 16980091037) (lf 7822257249148155150376) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 9076545759876487626766) (lf 6376054815) (lf 6376054815)) (lf 3244315)) (node (node (lf 99517413531813) (lf 8043537104443686584344) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430101705) (lf 88520216551438) (lf 14430101705) (lf 14430101705)) (node (lf 8255283307) (lf 7748515307749944885286) (lf 8255283307) (lf 8255283307)) (lf 3195219)) (node (node (lf 846773498580074636) (lf 6715326497336932417564) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448525) (lf 945846092506480676) (lf 14027448525) (lf 14027448525)) (lf 9298276040562678857908) (lf 3506557))) (node (node (node (lf 43433863667727) (lf 918828887084392492) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639541) (lf 7822257243650597011486) (lf 8120639541) (lf 8120639541)) (node (lf 12765696389844770185242) (lf 137452510461960) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 1056881)) (node (node (lf 120409073901723) (lf 6862891436130552741904) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292335) (lf 9298140890235679752232) (lf 12819292335) (lf 12819292335)) (node (lf 761945) (lf 1107963581578444814) (lf 761945) (lf 761945)) (lf 3227943)) (node (node (lf 96218610196615) (lf 9150368770466037219352) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107132035269) (lf 747674506507853836) (lf 128107132035269) (lf 128107132035269)) (node (lf 16174932143) (lf 1107976775717978150) (lf 16174932143) (lf 16174932143)) (lf 3490145)) (node (node (lf 1564847) (lf 7379454319987958022172) (lf 1564847) (lf 1564847)) (node (lf 120410953392339) (lf 945863684692525124) (lf 120410953392339) (lf 120410953392339)) (lf 1144050661371592886) (lf 774698305241579536))))) (node (node (node (node (node (lf 286731) (lf 918813493921341456) (lf 286731) (lf 286731)) (node (lf 3288719401) (lf 9297915703657241051164) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 115462277578785) (lf 1744981) (lf 1744981)) (lf 66528440393785)) (node (node (lf 113809185431687) (lf 1116987273641484332) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416639145) (lf 9297996769550045495326) (lf 12416639145) (lf 12416639145)) (node (lf 122610245066955) (lf 7231817308207136849932) (lf 122610245066955) (lf 122610245066955)) (lf 3162371)) (node (node (lf 119859250970779) (lf 7600770206279531741200) (lf 119859250970779) (lf 119859250970779)) (node (lf 17114325151) (lf 7896107278036934131756) (lf 17114325151) (lf 17114325151)) (node (lf 1827033) (lf 7231862351899992031258) (lf 1827033) (lf 1827033)) (lf 3457321)) (node (node (lf 95668787273862) (lf 7600869289869380583448) (lf 95668787273862) (lf 95668787273862)) (node (lf 13826097355) (lf 111061480079372) (lf 13826097355) (lf 13826097355)) (node (lf 139654084542638) (lf 1044946177378549828) (lf 139654084542638) (lf 139654084542638)) (lf 3228003))) (node (node (node (lf 1613957) (lf 981868287690563608) (lf 1613957) (lf 1613957)) (node (lf 16174686377) (lf 9297996768450533867548) (lf 16174686377) (lf 16174686377)) (node (lf 14564368581) (lf 134151224066156) (lf 14564368581) (lf 14564368581)) (lf 68727731871803)) (node (node (lf 114910844559501) (lf 1080963973643788342) (lf 114910844559501) (lf 114910844559501)) (node (lf 16845873339) (lf 9150566932148176764958) (lf 16845873339) (lf 16845873339)) (node (lf 1810525) (lf 909834886264160268) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 2080595983) (lf 7600761203478323494936) (lf 2080595983) (lf 2080595983)) (node (lf 1548449) (lf 7896107282434980642868) (lf 1548449) (lf 1548449)) (node (lf 194620672196642) (lf 111061010055194) (lf 194620672196642) (lf 194620672196642)) (lf 3506485)) (node (node (lf 128105521160359) (lf 7527172385566955733016) (lf 128105521160359) (lf 128105521160359)) (node (lf 990906280989769924) (lf 111061480095758) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056435) (lf 137452510462060) (lf 2056435) (lf 2056435)) (lf 3539313))) (node (node (node (lf 1812062219) (lf 837756396002107422) (lf 1812062219) (lf 1812062219)) (node (lf 1515701) (lf 6641584558137745408030) (lf 1515701) (lf 1515701)) (node (lf 16577716439) (lf 111061009383432) (lf 16577716439) (lf 16577716439)) (lf 68727732084797)) (node (node (lf 5838725145) (lf 1117004865827602499) (lf 5838725145) (lf 5838725145)) (node (lf 8389107757) (lf 8043591156435308150824) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 909817294212071438) (lf 16980353237) (lf 16980353237)) (lf 3211543)) (node (node (lf 1319071) (lf 9297870665461944008728) (lf 1319071) (lf 1319071)) (node (lf 125907840344261) (lf 8043744288718243676218) (lf 125907840344261) (lf 125907840344261)) (node (lf 1621361843598065704) (lf 9076680879959936892964) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3260741)) (node (node (lf 59926403915789) (lf 9371873814539030609944) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972619) (lf 88521021685786) (lf 14966972619) (lf 14966972619)) (lf 136905641205973) (lf 3539321))) (node (node (node (lf 918828892453707908) (lf 900812289283219496) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16577405111) (lf 7379481342685233922078) (lf 16577405111) (lf 16577405111)) (node (lf 14564368537) (lf 1107976775717404680) (lf 14564368537) (lf 14564368537)) (lf 14093889002893577470046)) (node (node (lf 50031738724379) (lf 1135026961187029027) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 7822320299542938452008) (lf 8523341883) (lf 8523341883)) (node (lf 14967070927) (lf 9224254820455253835790) (lf 14967070927) (lf 14967070927)) (lf 3440925)) (node (node (lf 1026919682631073957) (lf 7379472332187444281368) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 13826064518) (lf 90170758299656) (lf 13826064518) (lf 13826064518)) (node (lf 68727060930637) (lf 945866983562952742) (lf 68727060930637) (lf 68727060930637)) (lf 3391829)) (node (node (lf 1360121175547961358) (lf 7895918118056491204636) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 16174948557) (lf 1157562554194542628) (lf 16174948557) (lf 16174948557)) (lf 69826975031351) (lf 3441023)))) (node (node (node (node (lf 1097860) (lf 963849490866135056) (lf 1097860) (lf 1097860)) (node (lf 7583703085) (lf 8043564128240474112028) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400632900) (lf 141302815080552) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 113643749955258445950812216)) (node (node (lf 927828394321764486) (lf 981880382318559267) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416622745) (lf 7822320294045380313118) (lf 12416622745) (lf 12416622745)) (node (lf 122610245001371) (lf 909817294077853708) (lf 122610245001371) (lf 122610245001371)) (lf 3227907)) (node (node (lf 10478164982626875817996) (lf 7379454313390888255504) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1056831) (lf 8043618181331607306286) (lf 1056831) (lf 1056831)) (node (lf 1810649) (lf 909818394529021978) (lf 1810649) (lf 1810649)) (lf 3440941)) (node (node (lf 26940786663461) (lf 7527091320773662916632) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132458639373) (lf 1044923633632083980) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577380161132188794928) (lf 1126010970671366212) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3178857))) (node (node (node (lf 1368199) (lf 774704902311346204) (lf 1368199) (lf 1368199)) (node (lf 12483739828) (lf 9150485866255372320796) (lf 12483739828) (lf 12483739828)) (node (lf 9003002018649834406084) (lf 111060069744648) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13946297033705294348346)) (node (node (lf 936845490254913678) (lf 981886979388424227) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1532059) (lf 7379472340983537303592) (lf 1532059) (lf 1532059)) (node (lf 6241869853) (lf 945866981818122252) (lf 6241869853) (lf 6241869853)) (lf 3227913)) (node (node (lf 6375596047) (lf 6420178589958019465240) (lf 6375596047) (lf 6375596047)) (node (lf 1450145) (lf 7822320307239519846454) (lf 1450145) (lf 1450145)) (node (lf 15638241477) (lf 9076743924857162055706) (lf 15638241477) (lf 15638241477)) (lf 3391803)) (node (node (lf 8560118009301034123428) (lf 8043681219631762702360) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 990904631520952460) (lf 88520216379406) (lf 990904631520952460) (lf 990904631520952460)) (lf 68727597867061) (lf 3211639))) (node (node (node (lf 42334217707533) (lf 963857187447529502) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443154597) (lf 7527028273677414498334) (lf 16443154597) (lf 16443154597)) (node (lf 8120901719) (lf 1107970178647539720) (lf 8120901719) (lf 8120901719)) (lf 114852675792889672658419772)) (node (node (lf 152837887868952) (lf 981897974504865827) (lf 152837887868952) (lf 152837887868952)) (node (lf 12685107357) (lf 7600878305864728363048) (lf 12685107357) (lf 12685107357)) (node (lf 16980353181) (lf 9076536752677232869390) (lf 16980353181) (lf 16980353181)) (lf 3326231)) (node (node (lf 303139) (lf 6641584554839210524696) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 9371927876426256826426) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803241) (lf 111061681143844) (lf 136905372803241) (lf 136905372803241)) (lf 3375437)) (node (node (lf 11879686309) (lf 9371909843336049639448) (lf 11879686309) (lf 11879686309)) (node (lf 1695887) (lf 747687700647411745) (lf 1695887) (lf 1695887)) (lf 139104664461493) (lf 3219847))) (node (node (node (lf 25839664226315) (lf 963862685005930536) (lf 25839664226315) (lf 25839664226315)) (node (lf 1515577) (lf 8043591150937750011934) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 1107993268392067080) (lf 1794139) (lf 1794139)) (lf 14093889002893308837950)) (node (node (lf 10404224882845128286218) (lf 1135039055815114787) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228243487) (lf 9298059825442386935848) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 1098989369283215374) (lf 17114587351) (lf 17114587351)) (lf 3195173)) (node (node (lf 1368103) (lf 6862972505321892069400) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 127554154201096) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788193594314408012) (lf 1107996570148585510) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3440987)) (node (node (lf 11879702671) (lf 9297870667660967264284) (lf 11879702671) (lf 11879702671)) (node (lf 16174948497) (lf 1044926383820439590) (lf 16174948497) (lf 16174948497)) (lf 140204444672183) (lf 684626310546522128)))) (node (node (node (node (lf 4630585349) (lf 1080943082922598416) (lf 4630585349) (lf 4630585349)) (node (lf 11879702701) (lf 7379517370382741323804) (lf 11879702701) (lf 11879702701)) (node (lf 14564368595) (lf 141303754604662) (lf 14564368595) (lf 14564368595)) (lf 9445854497302812360920)) (node (node (lf 1187857) (lf 981883680853491747) (lf 1187857) (lf 1187857)) (node (lf 16711622809) (lf 9298059819944828796958) (lf 16711622809) (lf 16711622809)) (node (lf 138003407855771) (lf 9224110704167666089996) (lf 138003407855771) (lf 138003407855771)) (lf 3293443)) (node (node (lf 12684861595) (lf 7379517363785671557136) (lf 12684861595) (lf 12684861595)) (node (lf 96718788214909369626001440) (lf 7600959373956556062766) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777873) (lf 9076545766473557393434) (lf 1777873) (lf 1777873)) (lf 3408175)) (node (node (lf 57727112224777) (lf 8043600154838469885976) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114897932) (lf 725164211931660302) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577896691) (lf 1098993771356258386) (lf 16577896691) (lf 16577896691)) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 918820090991370268) (lf 22541666230281) (lf 22541666230281)) (node (lf 16241868982) (lf 8043735265026314502172) (lf 16241868982) (lf 16241868982)) (node (lf 7986667603) (lf 111060203978760) (lf 7986667603) (lf 7986667603)) (lf 1144052860663513306)) (node (node (lf 14295670941) (lf 981894675969933379) (lf 14295670941) (lf 14295670941)) (node (lf 4094124085) (lf 7379481348182792060968) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 1107996568403755020) (lf 8389369933) (lf 8389369933)) (lf 3244301)) (node (node (lf 999903581619609754) (lf 7379409281792660979736) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 565315) (lf 7822320309438543102010) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 9002758795676143108132) (lf 15369543845) (lf 15369543845)) (lf 3440961)) (node (node (lf 1044936280432255140) (lf 9371846792941266337816) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1504253957957607438) (lf 738678859909857306) (lf 1504253957957607438) (lf 1504253957957607438)) (lf 1675407239156768820) (lf 3309943))) (node (node (node (lf 95117487743109) (lf 1116979577059827742) (lf 95117487743109) (lf 95117487743109)) (node (lf 16443154597) (lf 8043537107742221467678) (lf 16443154597) (lf 16443154597)) (node (lf 5973286937) (lf 945846087204503560) (lf 5973286937) (lf 5973286937)) (lf 139105067245757)) (node (node (lf 3825410057) (lf 1117009263874179139) (lf 3825410057) (lf 3825410057)) (node (lf 16980091061) (lf 9150404808059149271080) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 7748380186566983991310) (lf 8523604059) (lf 8523604059)) (lf 3522841)) (node (node (lf 10773096719422698307588) (lf 7600815246673852039192) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1026932878649892996) (lf 8855419052257054507084) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1080992018976014504) (lf 9076897052742051069988) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3408207)) (node (node (lf 12684992653) (lf 6346391615862070296604) (lf 12684992653) (lf 12684992653)) (node (lf 7583965257) (lf 1157532867380150308) (lf 7583965257) (lf 7583965257)) (lf 9298276040563618382004) (lf 3391869))) (node (node (node (lf 43433863553039) (lf 1134999473396146216) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639543) (lf 7379535385880762466334) (lf 8120639543) (lf 8120639543)) (node (lf 12765696389844770185298) (lf 13556875272) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 1056895)) (node (node (lf 102815008792731) (lf 5829855753602429288464) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 7896161319033439420456) (lf 12819325103) (lf 12819325103)) (node (lf 17114587295) (lf 9076743918260092289038) (lf 17114587295) (lf 17114587295)) (lf 3326245)) (node (node (lf 1324087979945549858) (lf 7822203197156533583896) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 15638012101) (lf 725164211797442572) (lf 15638012101) (lf 15638012101)) (node (lf 13429788193594314162220) (lf 9224317884044176670758) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3408225)) (node (node (lf 11745419407) (lf 6641584557038233780252) (lf 11745419407) (lf 11745419407)) (node (lf 1522263958689046594) (lf 111063829061700) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 1144050661371822294) (lf 711647910458277904)))) (node (node (node (node (lf 1155205) (lf 1134986279256350736) (lf 1155205) (lf 1155205)) (node (lf 11879686313) (lf 7822257242551085383708) (lf 11879686313) (lf 11879686313)) (node (lf 134704470319301) (lf 115459526328402) (lf 134704470319301) (lf 134704470319301)) (lf 9445854496202495295672)) (node (node (lf 44531361898505) (lf 1135006070465912884) (lf 44531361898505) (lf 44531361898505)) (node (lf 1414164371881811994) (lf 8043744273325080887326) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 9224371956933029675162) (lf 747674511205515276) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3416479)) (node (node (lf 14832345229) (lf 6198808653873847435288) (lf 14832345229) (lf 14832345229)) (node (lf 1564833) (lf 9150485876150976970798) (lf 1564833) (lf 1564833)) (node (lf 1712289) (lf 9076680874462378754074) (lf 1712289) (lf 1712289)) (lf 3522863)) (node (node (lf 97318121824421) (lf 7379535382582227583000) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713566560397) (lf 747686058359308302) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846348531) (lf 1099005865984163944) (lf 16846348531) (lf 16846348531)) (lf 3408241))) (node (node (node (lf 9740205152083120300036) (lf 1134992876326117404) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1387172460931514421) (lf 9298140883638609985564) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16577667287) (lf 1098956382188716040) (lf 16577667287) (lf 16577667287)) (lf 1144052310303523002)) (node (node (lf 116560313417880) (lf 1144024264971190339) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094074925) (lf 7379508369780556333096) (lf 4094074925) (lf 4094074925)) (node (lf 14832853197) (lf 6125012664882062114830) (lf 14832853197) (lf 14832853197)) (lf 3440913)) (node (node (lf 270367) (lf 7895918115857467949080) (lf 270367) (lf 270367)) (node (lf 11953832472922519257092) (lf 9298059835337991585850) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642281) (lf 7748515306650433257508) (lf 66528037642281) (lf 66528037642281)) (lf 3547567)) (node (node (lf 1425580) (lf 7896134288639582126104) (lf 1425580) (lf 1425580)) (node (lf 14027448463) (lf 1157532866709061658) (lf 14027448463) (lf 14027448463)) (lf 139104664576213) (lf 3424633))) (node (node (node (lf 774704907479523460) (lf 1144001175226966046) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7986470967) (lf 6862963501421172195358) (lf 7986470967) (lf 7986470967)) (node (lf 16711885015) (lf 111061814788104) (lf 16711885015) (lf 16711885015)) (lf 1153060609606779068)) (node (node (lf 1269787) (lf 1135024762163740707) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 7896044225443127574568) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 9224119712466432475150) (lf 8523604047) (lf 8523604047)) (lf 3277083)) (node (node (lf 125905692598437) (lf 9150341748868272947224) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893181575) (lf 137449759055994) (lf 13893181575) (lf 13893181575)) (node (lf 68727060930667) (lf 8560172046994641551398) (lf 68727060930667) (lf 68727060930667)) (lf 3227987)) (node (node (lf 1433647) (lf 6862900449926877265948) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 1044925284308811812) (lf 14027448521) (lf 14027448521)) (lf 2023543) (lf 3539325))) (node (node (node (lf 9961448981879765196810) (lf 954857684640038947) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3825541145) (lf 7896044219945569435678) (lf 3825541145) (lf 3825541145)) (node (lf 121510733439179) (lf 1108019656671526920) (lf 121510733439179) (lf 121510733439179)) (lf 2105599)) (node (node (lf 102265185861787) (lf 7379400270195359711248) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819292319) (lf 9372062974519473537064) (lf 12819292319) (lf 12819292319)) (node (lf 1056861) (lf 9076897040647423164430) (lf 1056861) (lf 1056861)) (lf 3260711)) (node (node (lf 100616656707719) (lf 9297942723055982067736) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668906181) (lf 747686058225090572) (lf 128107668906181) (lf 128107668906181)) (node (lf 17114456239) (lf 1125991174495895590) (lf 17114456239) (lf 17114456239)) (lf 3514795)) (node (node (lf 1433743) (lf 7600815248872875294748) (lf 1433743) (lf 1433743)) (node (lf 119861130461395) (lf 1044942876494856260) (lf 119861130461395) (lf 119861130461395)) (lf 1144050111280234678) (lf 810727101253836816))))))
set_option maxRecDepth 524288 in
private def p24538 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc640ae81dc9c3b049c70e4e238dd21a8c38881c889ff0b1449b81c90e221a8c3748113096a12e425d893d1272251c1a28681191a2e0c27f8c989c43154c30f4e1d821237ec4958e1d125a0b1449b8109017a118c0e487110d461ba408984b912720f941a28c8d0702068c64c4e1f8a6e05b270ec0bb1c37087c169815d16f72dec5bc83349bf704241898dfb0896119c235846d08c229845488a8f152a0b1425a867b1c33044c37286e70d3e1a843bb8769086a1042703c2c11c0d385e0a583130a320cd270ac7c10e49384e2cf852a9c2314b42954e0f8b3214aa6fac0df00d6051c09980df1b76039c6fa4e0d9256382e14680ba9c130aec137828f05260a245238a491c0f0b846f3823a9bf7052c189851908ce11ac0618a4d1bf30b4c10f83349beb0c7c03581350606141c27584f5062625ec03b89c09bb7051c0994dbb863e01ac09a82f90606141c27a83131a87268403b896e9977292c1498934996f1bac18b86a50e7532b6265866097cf051c0a5892a97b700bc0074b9394ce0374497468982c6042404b801100be01840e881d703aa005c00a86890b4e35241cf8d548d13005c00a801117261a241cf800f1a9234c40c0825c8d1334cc5ed8bd90d112e4e11b823305520ac45f28be7172532466ed86c69727091c19a47cd849a08d237dc46706251b6612680ba8d13099413483348aef169c29544ff833e0cd206ec14b08d60372189c14b01b9096e0a382f9026505c66ed86fa82c7004400a8013021200cc01881270aee096c18980170f9a05c40b18cab09fe32520b1c013002e077c01a803100660054000852b038606fc14c80f50db21b6c344868d0f1e1b1c06780cd0862096411985fb02c6180464685470a5e32420b8c011002a004c084857702e21f3629485a3172632541268dc3017605ac233876d852603720b8c003000205c412c8237053237ea189c25b006600c4093857708de0c4c23a801308ee1db237ec6fd0f2f1ecc35d476d996e0e54657431388de096c00a8013002e00cc01881270aee1db418981df04b91db665d8c97195a1d562d184ff8a6e14aa189c127062600cc00180011b750c4e0188033002600541d9807702e209641c58cb9191e169c27f425b806600c40938577006a025c035825b00ee0c4a365c38d00c110d621a84330a0513fe1268232872b168422284048627077c08480df002e005400884ff0626188402f8061072a07540e886cb17ae351c5ea8d3d0b460f0c1cd852b0386161415485950266152454646cb897e0e7c6a984a10946168c2238702872b017c03081d5072a11dc69e4395873e2f646a985a3038614ac154834702662a4a189c109002e0054008805f00c20754189839f072a070a34ac7e30e5915de00182610ea913fe2378109002e005400884ff08ea017c0ea84771aa634f46a585a30ead13fe2378109002a004402f81d5062611de1e1838a8627355412ec2b10385096e0848127006200cc04f8145012e005c00a80110006000427f84af04b60c4c12e81750dfa1bfc34886950d761b2c04280cf09aa11dc6a1425d8212025c00b80150022350c019800304ba1e5c34487cc872b0ac46a4425d84b60b2409380150026051404e8033006205c43b68109012e00446fc425b89fe12bc00a8013028a02740198031024e05c43b6825d04b6042404f8097002e00440018e0302261b94374869f0d461cd43a88df50cfa05d437c86890f2e0e542bb8d428f9b1be40ba44ff828a02740198031024e05c404b8003000213fc3e68dbb810a1aec34886fd02e913fe12e8109002e004c00a8011000600040ba86fb0d1a1b6c07a82bb09fe1aa439682a10aba350e02f806103aa350c1cf8d4e8f9b00cc093800300021f3415d8dfa8f9b00cc0938003000237ec0098145013a00cc018817109fe1aa43f0872d04b6097470182a102e2097413080030cde18b46dd87cc8cdf19dc26f866e9bf737ec07a4e058cee19ba27fc6e30e6613fa701c67909760c5c08987351c031f643724dff8cfa164418b87a10f461ce23b6c2c503921c34388869f0d461cd437484ff89fe37d23abc42108051d5606686cb0d2a1bfc0bb44778aba0ed43aa87570d521a7c3ba876d0a0610cc23b4df99bf201826fec37706c937ee6dd86da9bf30e342ba4df783aa017a6fac25b04ba0c5a6f9c5350a5537c62d1852a9bdf1e746f6c7e30ea9356611782370b46169c1268d589bd71f2c3cb4de99b9205d23c2c7850a4d379e39187250d3e1a8439a86e7062e13fe27f811282e3000c0b880cd1bcb1bfc6f1c79b0d953746340867f1ba11a3e347800a9bc31bb437c47038842100234cc00b0d2f1a6434b469d8d3a1c0a6efc6db0d731f3c35c4ddd8b4a14aa6edc7cf0eb937660228dd7868637563a086890d0f1a1c0054dd383aa05b237bc69d0ded37462d382b10c710fe619c83f89b9f36dc3ad4db1801636c40ad47638ee61d8a3c4c52707f21e246e6c79b0ec1372e012816c9b93149c37d87cf0f09371e0c981769b8b008c0074dc3804a030a6e0c025001d36fe3c485268ddb1f2c3764dbd8f661a3a607cbdb0326303a6ddc68d0df605d26dcc02d001d36de3e587409b6b1a0c33f84450bed36ce0058db18dda1f2c34347878f0e149a6d7c7cf0df536b6342867f03f2160a0bcc15102f10fd619c83f487af0f5c10985410b21) (q (ReplayFast.packedGroup 6 0x2740198031006a049c0b180cd00d6037c18d8ddb026624ac1468931126e004415f82b7125a32ec0e6c00f037207344974133864609bc06f8017002a0004147829305120a5c4ea8a49148e296405a8a530b62114c08e82bf056e290c0778e3d0db6293c34684b10d8e10e4067411d8cf6090c391869f0e6a1ef418b825f0c1d03360938031002a004c00b8145013e0274019803501be058c5308133002224ac0668937001e0d7c08e831d05be24dc0a2807717260bf40be8933036a14ec2a885531286251413b8dfe86bf00540098017028a027c04e8033006200d406f812702c62984099835f00220334007892b063a2f6c4968937057212da5edc15d17b538f60a484cd00ba048a1afc0150026005c0a2809f013a00cc018803501be049c0b18a6102660d7c4984e39889a0fcc28184110efb1ddc3b3c7d90ecd1d4e352877d0a051c4e17b871312691c2e28187750d521f84702435f819a049c01880150026005c0a2809f013a00cc01a80df02c6298409989370022003c385835f0e270b7c17e830512662524387c6771c0d1c2e00a8013002e051404f809d006600c401a80df024e058c5308133126e033425bc93505ee0d7e5c981cd80ee04761af893a819b049c01880150026005c0a2809f013a00cc01a80df02c62984099891d019a24dc4958011016e24f408e892d039a12da32ac35f001d12de0188035006624ac48e82d502920cd410c8011002a004c00b8937016e04740df41cd8d021a0c3428947128a250c25982c70b5a114c2b48413039a1da43e0870e823b0b5410f8e1b02ba01745eb81b70a960d6a066c127006200540098017028a027c04e8033006a037c0b18a61026624c449b892b123a004406682b5064a0b6416e811d125a251c25b893907ca19543858345068e24f40b685b3036e324c2a985dc8e1732341c0854b02d91956225845d08d2118c49f8945127a09f42d884b3087112de25b856d039a0e5c389877f0ea503360a2809d0062049c0b180150026005c04f8033006a037c5308133126238e448e8149126e24ac0088335043e089c10c892d12862e4c15f867d00ee24ec066870b0246129c26484cd099e24f449c89470b6615b40e686550e221e8c3ed470b8292047c71e40cd8cfa0afc00980150002134427384f309da25044a4893f05e2391406686c70d1a1b6c077862b039219b471f870a9c8b09c42f38e43862e3814720c7331c7f1f8c3f04e3d87be148471dc463018138e600a80010cea19fc34086831292251c4a282c30b5e09f412187230d3e1cd418b82e705da03bc0668e378db638d63e786c69c6719d433f86810d0625244a3894505e238be161827d1b7716bc6f34133802a004c00b8145013e02740198031006a037c093816314c201ac0a38133026a0be417f8303060e36ec16f84f5152e37d433b8e07124e38bc4a6807712ad38c64b88077135138be18e8e091c5b38640d64e278bc6179c4e64e0982ba06ea703c2b704e21d4618b8751047537ee3ec87229beb260403b89c6952f25b403b89909517003c1bb802f0369249e4b58077130d24864908077124d2986035814b0626112c283850f0a32119c235846d08c204d45268a91151e2a544f0867b016629b42d8827d0c1a10e425884b315162a5c16e833502460b7c02e8a61057e379e12183170ea31c8c3ec8734887319ec20987670d3e1ddc3de85030872183a306c21f14c20afc12187250d421c3c0e44163824e037c0188033013a05140358013002a058c137831b1bb61834495828d050e24c449982c11c0e32ec11d87251bce1a84174870f125e0724344c1b912591836137828f05260a247048a4b1492291c160823b0e4a379c35082e90e1e29140e484ff8372290a0b1c68902c6049c01a80310066027404f8145012e005c0098015002237d4306892b1bf624dc3108109002e004c00a801109fe389c64687510179389e1268e269c570bd417b8e19805e062a27fc0170026005470c824b1c3613fa70cc1091a891d7e07a875f0dbb1ecc36e44ff89fe24b26fdc0311bea049c01a8011002a004c00b8097028a027c01986890c1a24ac70c831d1bf62f6e5ed81ac8ea30c8418e8319085610b43a8865d0592251a70cc0311bea00d449b80331256042404b8017002a00446a28dfb02123864169805e9c33042470c821f00bd38660848bd71c3202f25ebcbd717aa0cd270cc1091c1b0d140304dfb821237da6a2c0110175183631081090626112c287851908ce11ac23684611bf6030c5268a91151e2a5418c831d1c3212d433d8c97036e14ec64c8d450b56104c3b3869f0eee1ef428184390c19351632e8d450b5a2a5a64cc52f06b1325e0ae805e8d13058c09380df006200cc04e814500d6005c009801500221a2464b831b1bb60424706832d06460424147829305120a5c7048a4b14b2291c0618c9902ca3234215842d192616bc3308a5a993332647158c8a993305ac29b8c991c5706e40c24e2983ea070a3a8c42b068a10b449c84b902261ba43518751072e19844a3856712860fac70ec5510b29325e00880150026005c0a2809f013a00cc018803502c61a246fa8e1d0212049c70c80bb049a325c7128c8a9c4f042405d4e25855a09a42d382369c330424189844b08ce11ac2368461018629345488a8f152a12d433d8e2514c20b1470c4e25863a) (ReplayFast.packedGroup 6 0x30c0b08e1682330c4c23584670a32052c04b811881ef325c07b4161859603fa098c13100ee01d45334131951a01cc58b4119818637e402f80f6821f06dc64c8d0681f3017c6418e1f190d03de6418c8702c20d62077c0cd006a00c4019809d013e0514035801700260054008814701de03e4137831b1bb604ec26884eb09e213d427b810f01ee04644b1895d12b6254c33b82e70c5604c4145828512be253c2f082b7030319ac0bfce41062d04c64b1867712b612dc4ac895106be02dc4a741198a120cb41948145051a0a1c0b18e1d0b01043e0358147063604ec27b84f109d61414268832d06460514705891f12c625744ad8677095e12dc08789590dc61b94354869f0ed61ddc2818435089e11ec4af86210c461b9c4b040f981de00d40188033002205fc18180f912aa253403b810d8caa255a07cc10d02fe0c1c17f82f906420c7418c82df01de051c01a8031013a027c0a2806b002e004c00a8011026213d409a80f90caa26dc4cf898d02c626bc33b862b02320e5c29084ab1366178c0c044ab88ca117c4d584b713590e5e26b867707c20f744d889a7095619b43f086a90e9e1e741cb85910ad614ec4b382a382ba06da098c17f060e0c0c17f82f906420c7407780cd006a00c404e8145002e00540088a971c6237d46a1867706be249c151850709e204c44e98e270bfa16f65458d1e854700c4077817f060600540a2809d05f2350c17f8a97060e37d433b835f124e00d4718831d021a0c840a3806b002e004c0088135054611742348e270bfa04547048c94854737d454b82a30b7a1efc49083e50bc61ba2490c5fd0e5b0d8400746e9816e045465589f3192916f608c85208547154c71081b50c3a16f40c583610bfd04360bf830706060bfc17c832105be03bc0a380cd006a00c4019809d028a004c3748955123e258c4a98951129a19dc15d8077021a255c37186e509ea0f7c354869f0e5a1cd418b827712be0a8c234862b0c4a14844ae84c112c11ba60bf830705fe0be4190831905be03bc0a380cd006a00c404e814500d6004c37489f9124213d44e8813492430c1c18182ff05f20c8418e82df124127e649289b7133e263433b82bb021a1b8c37286a90d3e1cb439a831704ee26cc15186210c5618944d789b50b8a130432e49d193a2118c00880bc93a30f7c2908011020a12f405e4921828a2a5c7188df51a86248433b82bb021a1b9434f8735062e09dc3df8553036e11a412b8e208f7f270c03b897c82c7058c4db417f81de051c01a80310066027404f814500d6005c00a80111bb604ec283850b09d613c427a84f70f7e03dc0bf89d112c625744ad8677096e02dc4ac49d185aa0cd46fc82190375060611b8d590b3a169c31586250cba27420bfc14502fe253c4b1895712a6003c33b807706be25344a8818113ef09b44fac5a3046905fe0bf86770e4a27d44db417f828a27dc10c89271a860d7c54b82350b46003c0bf826c93ef045c19a49f58aa6388430e859704691efe0358147027613dc27884eb0a16141426880ef019a00c4019809f028a005c00986e90f7e247c4b1895d12b619dc25784b7021e256437186e50d521a7c3b587770a0610d4227847b12be188431586230b96254c4b082cb0cb91efe00a8013013a00c406680ef0dd21efc0358ddb028e04ec275810493e705841ad49d38aa6388430e85bd0bfd1efe0358147027613d4285814505960cd410f821912421efc4b4c2c51c4604323dfc96500ee25a2392c6770cf6274a388c6a70f011ba600880ef01751b9e2e1865c82c719dc4c6898506be267a077c147019a00d4019809d013e051403580170026005400880ef04de0c6c191832d051e0a4c14482971bb604ec268850509d613c427a84f70dce058c07b80b50dd21c441af8ad515a612dc568471195be2b8425b8adc8dd32b1c56184b71589058e01986e702c60412373c6770cf62bfa0b1c0cd0066027404f8145002600540b186e90dce043450089f713f22814227811d0b5e16ac50382b30cb91b9e00a86e50dce1a7c35087350e4a0c5c11d8acb05da2af2374c6e913ee0afc0dc89f28e1b1a843df46e985822b1c5648ac5095e113c346c10f0a061b943ec877682c705140b1868d0db70b0408686e70d421c9411d468d93fe01dc4fa4163956601dc56040ef828e0c4c22585070a1e1464233846b08da118409a813b05be0be417f8303060e058c07c80b30d1a1b1c07786770cf62d52077c6db095203bc5938e0716611b6e5948e0716651b1e5a88b25165e19ec703468d967a19ec59b8b39167612de25480ee82c70b7c0b18ad915da2b344fe82bb0cf609dc12fccb70219058e061831d05be058c50b8a31145628bc50d85e50cee09dc12f815d14120ae418b81c90e6a0c463ec870c84bf06dc64c85fd1a8d058e18e8163021a1b9437386e90d3e1a8435187770ed21c44716815d04be12d420881c9160e2c2433d843484bf07245824163863a0c6418882bb05920b1459b8b39167a2cfc58084b5087205742d581ad1c4a1972099c4a7098613244a0893d01df134c71c40cd828a027c04e80330062049c0b180cd00d6037c18d8ddb026624ac14a8945000200541468931050e24cc33d835f01de1b6c34686c7019e113c48e832d064609bc12f811d0b5616c42d7893d128e1324330435f85c2381a12fc145013e))) (q (ReplayFast.packedGroup 6 0x2724138867b0b620d7c08e89a3056a03da121c2190292032c4cc89930cf609f412185b1096e0cd421c8997096211ec4c7410f937e152c087418184321b1c36483df0c1a0d742a58149030226544e6867b06be268c16782f7066a19fc2fe89cf0bc61c3a0c0c0cb1332090c0c0867f133a17f42f0870f97961b9e08a8b948303052419a830505ee26744c585e10302265c34fc4c30dcd090e13e867b056a0b7418b899b0e6a16bc34f872304851b2610c81490a96264413886c90faa270c33d835f13420b3c19a86810d222712364c30505ee271c38789a08d8f261c1ae866f9312032c4c1854b85fa152a306c2190d06154c71087d506ba18742cb830505fa17fa099c07302920514371896b07be04cc22585070a1e146422e846908c625e44be89770cf609f42d884b7087225ec2588973070606a41d3413387be01cc097812d028a04cc4be867b04fa0d744bc80cb023219bc306868112fe1a461618dba8c1b052430685208cdf130c264897b096e25da306c27d0cf6139c279897b130217840c0896f124e087c3638964830309f433d818082670f7c039812f025a05240a286830aa638841ae861d070216ac4bc85df0a66032c255811912f617bc4c08677096e25dc2e1860d12fd033e00880150026005c04f809d006600c401a80ef00d204c40668145126204cc0ef82190e26152c49980cf128a11a43ea40cf80d205240778031013a051400a80010cf609f41af866f126a021416786bb066a1a4434086c9128e033c16185af089e04722a5c21902f606d4136854b1be119be13e867b02920d7c49a82cf066a19fc3408949128e0bb42f182c302fe19ba3eac1490d06154c7108335036e14d416c816c8267051437181331725183616184ad0c46097e33586510fc21f8c3ea41339c7605244988e3304be251433d83df06ba24fc306891f0266148248fc27d0cf6134427384f3128225242f082f1123e249c49a8181856e18ac0c0492782920b3c17a8334923f0bc413e867b043e24b4363c2bf1c85183649881491c66097c4a2867b04fa0f7c49f844f0c1a24f42d88439096e129c37389408c1b2514499893f0bca0ba433d83df12620524264852109a213cc4a485fd0c1a087c49682bf1c8918362de8115151632aa12fc3df08d2154c7108381085a0302098c1450626037405980b50896141c287851708da118412f8073025a04c410c891f0db61834363827104fa2cd236dc2fd02f627da363c60d0db61b1c33d8b5301962cd248fc2cf05ee385a363ce070d8e0adc59a85b11bcd1b6e59580cb1671183659080cb164d04c60a2813116322c6c5868b1f0b6209f433d8439096e12c458e8b1507060e5c08a83ac872f03e424e425f8626118423680b5016603740848a91151e29845368a950b62045c13e867b0c1a12dc70b8a9305be03ec53b82b71bcd01a607780cd006a00c4019809d028a004c034826f04be0e5c4aa8a4d13fa0a3c14b812d157e249c576439784de0a341498295130a24dc492892f1365097e034826f01de03340188033013a0514009801500220e5c36d892b123e01cc0968075129a255c4ac825f05760b144a981b91295256633b857f12c51b6e1378145051e0a5c36d812d00ea19544ac495f8a6e05aa4aec53102d525665608af3124e27fa36dc9d50db6291a497c12d124f0b0433d825e8d1b01dc03a892e872f01a4149828d1a890c6623183e5068a341c0d5838080d303bc0668035006200cc04f8145002601a418c8955149a27f4189812f0896119c2368ae715da12d433d868c863301a407780310066004406e892b021b01d408640f785ee0cd2034c0ef019a00d4018809d028a025c0098015002203dc0348397126e01cc0968971124a02ec493895906320c8418282f705fa27e24acc9691c36259a493c05f037203fa373c4e70a410e5e07b801100d203bc1cb8031006a03fc17b89208dc71b8c21a44ab89ce12ac0d44397872e01a407b80ef006a00c404b8017002a004405e86e71242249c07f494f89ca1482493c2190026005c00882cb02fa1d3a2cac68507d616520bec21902f9248637187bf8caa10d23a7cb83170a0cd2373c05f00c2087c0ae82d3068a2f5a23dc4e707be0c8418f84bf0a420dec23d46e58d0a1652371c07700ea2e4a255c4bd097e0d6a0b1c30505ee0bf40b1447b83ea06d221ac93b00e625d20b0c735062d01a607b80ef019a00d4018809d028a004c00a806905be0c641908161126e01cc4b8830505ee0bf44fc816282c30e5c07b80cd012e005c00980150022058405e8e0d086905f61bb800f02fa06d221acdf71a0d0e5e07b8d44821f032c4c8406981ee033401a8031013a05140098015002201a449280bb12d2259c0ae8bb9021d01a607b80cd002e004c00a801100d202ea0d4c3df06ea1482034c097017a01a40b0c24d19050466499807312d901a60348161177101a6087811900d105865df815d068a01a208cc46307ca0d146838381177a09540d48334821f05745db8df881ef03bc066801700260054008831308ce11ac08c80f7055603fa07cc3ff0802169425040f7863a043c04b80f701f2057c1ac8df7190d0466189846b08ce146428b850f029603bc0668035012e005c0098015002204640618df900be058410c81310202005c009801500220934646835507060eb20b0c31308ce) (q (ReplayFast.packedGroup 6 0x148225cc02512b9044e0a2804d0972044a362c59b0846100a361c3ad06a91b06016866e8d7f07dc0e1455586ee1552355c5a90a551aa6140819c8d4f16846da46a5873e0182351c77f0d85028610a83db01411a862cb8e108d3f1dfc37546938a6614aa33ac675148228a407589f08ceb19d454480e3169d1a361e183868d130d141d8467581ce0384555466f804e003a306c53706b117f625d8141022517960a184bb096d17763d187068baf007c0ea81688bab1f0436843338a3a0ccc1988089015d16f639b83168aab14bc2aa454b879e161a096c1430259146602483b089ff1dfc36a44b78592044a258c6a502861b5406d447b8d461b02227c7cf0f5d112e349800a887314d42ea40b98172003a21ac53502d50ea639187d90f790c66297837706ad09de1a1811902b1097e35386c4848714d412b8dca839b1e0c293417d8d461e820b1c5dd0a52175a099c02706b504c600f800e825f07e40c5412d814a1afc35086d101b504763ec87d682331bd4086c7730e9103be35386d6819f149c3a087cb0f0503362948236816b002c3b0879b0d2501a601f86f90f961aaa01ac21f02ba06b2019c035006200cc04e809f002e005400880cd01de01a406780b5021a02d41438119023a01d4096898d04be26a2096c12d0caa1cb44df412d850e032c32a8990823b0a54143828d04de051449b89311266251433d835f197604b449e84530b62047415f8688825b0a544a2812d089e003c1b0893e825b132414a8945050e24cc1468931065a0c8c1378145012e04b40e6892d057e0acc08e85ab0b5e19744a3412d89920c8c0a48123063206e40314119850e02d43468119086a04b403980cb12e20d744bc412d816a24dc34687be816b0cb41378145051e0a4c1448297025a04c4097807502662afc5668aed0cf60d7c56c80b515ce114c2d8811d057e06e45574133852e0a24149828f065a09bc23580b502c60f7c099817d06ba2b1457d8af715f219ec22985b10952090a0bec0cb15aa2af45688ad70952114c2d8843882c709bc5798ac1159e2bc433d84530b620d7c08e8adb057e06e45584131852e0a24149828f04de291c5248a590cf60d7c05a8cbb14a6114c2d8811d057e13fa096c12d149a01cc55b412d825a051423580b5026201cc55a80cb06ba2aea098c3df026629645298a5706ba19ec25b8a54825b04b40398075157104b6522807714a1033e03480ef006a00c4019809f002e004c00a8011019e04b4086c92b021a2552096c149028a0c4c06e80b3016a112c283850f0a3211b42308a4d157e2b9c5768ae900e601d42d8867b04fa032c25b8ab715ca10e45668aeb096612c417e8aef15c60b741c18335072e085c2bf81f3022a05941368c930b3a17da067c069029203bc01a80310066027404f8145002e004c00a80110262033c49b8073025a04bc03a8971135208640b182d502fa0cd417e898d04bf032c4d6818186c6003a0bec6750d021a0c4da89b3016e09dc4d54163843205244c28163021e0cd433a86810d0626d471789b2821f0b3c07bc2d90381033e00880150026005c04f809d006600c401a80ef00d204c40a480cd028a033c16a80f7025a04bc03a817d0896146422e846908c6248410c810f066a0c1417b82fd0bfa179412f8995139e268c71386c7139611ec0c0425f860a0bf42fe87250432032c1d4899d133211ec2f081818dd206020bec075025e04b40a2817d04be19d43408683016e152c1ae89c3138a26f413bc45304ed152e10c854b0d0619fc2fe85bd132a273c713870e8b7b1a0c33f80cb133a26642f086e70b7917964c980cb1391097e10c82d502920cd418282f705fa097c39285e506ba271c4d089911386178c05b89bd08a61b1c4e084c309ca14841f2860d1371179616a814904320cd418282f705fa097c392810f07be04cc05b83a9132a27344e789a31392272c2298e270d8d0ea60658993096e265a12fc5531c42172c4e9861d0b5617141ae85df138a271c4d089bd0cf2097a0bec12f00e60514371835d12f202dc4bb844d02fa19d4340868312fe25f413bc5ad0966090e281877d082505f61ef813312f612dc33c867b12fe25f42e28e2081ef0b540a48145124208642a5893301ee146422e8469066a24fc4a283050bca17f40c0817d022a32aa0c0c17d1a3d03de2a5893304ee24ec1ae893f01ee25142f28243030224fa13bc54b126608641d486750cfe1a0434186851292251c4a2894309be0bb413b85e31c0a1f8435487330f3a0c5c2c882c70a760a8c49643a98a9624cc10c82d502920cd416f830505ee252449a84df07521a7c4a285e3016e24f4229866f0d8e2504261894e8d8f19dc254862b056b140c15a866a8d3f19dc2a98e210b9618742d585c5127a177c4a3825f857a1894259825e87530b540a48219066a0c144a4867705be152c499893f0bce274c4a285fd089e02dc49e84b71282130c33785210b7a123c374817d022a0ea2337c4df0cee0f9449c860d89621c2a15ace3f0ee9090e33f85fd0e1d06064a2867b07be04cc4a084b7016e24f2099c1490d3d03de1ef81490d06154c71089d30b9617241c084f306b6133429040cf802200540098017013e02740198031006a03bc0348131019a0514067812d025e01d409981810896146422e846908c619bc087854b043205241218995139a) (ReplayFast.packedGroup 6 0x33460b83cf0d4e2ea424d813b065a1e5c0838bc3008e0212196c9cb1b5a2fac0a8867f0d0214a40c086391836033460b86a7181a0ce4609855d0f0d03366d683210302177c19680cc830337444e58c13183615740c085370a5e14cc60a86431b5a272c342867f0b06077c3408331065a2fac0d78c0f10ee1c4a0c0c9cb0d0a19fc2c1818103fe2ea20c0c9cb17f6147428983a718261a1433f858303020e445c481b90e0e1a1433f858306661602383c01f00c5060628e867f0d0a272c28983a70b0606e452282af1396306c609867f0d0a160429485130a161284383874903021012522c9cb1b5a2fac0a886850cfe160c2c08bfb066e077c1d98011055e1aec5e147078d0a1a043834a43803a0cfa520c70d0ee928c60178188945f15941a14a2b83be06fa514c127008e03d471b80d294370abc0834a0994fe29c40648934940f07740e04a05873e0e1a500c423080127fe32687108e0716a438149f9805e0da24fbc02d06cd27ce21883fa93e300741a149d3832605d24c0c01d1301274634e8794939f096411c8232939b04640ad49cb8d0a19fc1e18580939310c43d449c7823a1cea4e2c123017524c60218930938700740ab49c18dde36bc0bb45d58baa036a258c4b1062d1dde145861c8117022c09d4315828a1ddc3ba847b0baa028c18a80da937f048c16a80c0859f0b3c09149bd897a12824dcc5a70f9926de0148356936b118c22d836493672e8c5d285209363169424b8402935f10dc1fb49ad84c205da4d5c2d3042e0cd24d4c63f0c7213044c449a7971a2e2c19a49a3881a16ea2dbc6030b6d266601485371332089c1ab89a187ce1b9249ec5a7049224f24cfc7830dfd259e21b8966933b0f841b3417f82fe19b24cdc24f0465266601485370b2a089c1118168932f08a4048499588620da24c9c02f005a330a4c8c02f005a335a4c7c407080526361de8964931718fc31b82d10cc1262616b8660930f0a2c30d4985877a0de41b34983830e15442c24981867e04640ab497f84c224be0bc85eb03be24ba4bec19502ed25ee20e840289131204244852092f31bb43e74977883e10024bac5a5080925ce6ea833e92e300bc098496f804e32620d2c1f3034a061a08dc1010292046c290496d8b3238424b5c40707f125a6017894e92cf0984069496586e60d9a4b1c37706cd258601383548f9f06443e7495d802a1a624acc26102f1255e2d3894892a7009c1ab494f86ee0da24a6c52f004632641ab845b098a14824a5c45f0c352526297852a928f06443894945831a06224a1c77f0a4d24fe0688de3089524f6153823492770fa4057425584aa05b23dec7bd023a194249cc1f3033e061a499c3a506b524c604c80548fc70f843f1492f8cc616223f1c2270dc91f660cb87cf802a055a3e5c2db0cc11f060ef858b0b091ece00c81568d27166434947ab889e17a23d4c40d07ed1e8e3a987ea8f37045403347998b1616023c8c53700520d6a3bfc76307ed1dce2cc8df28db70a1c36d47598282380a375c4550dd51b4633c86d0896f050425b473f851a37e2341c6831c410d0e19b83428c2719ec30946118cf61842088c141022119ae33b866a8cdb19dc33646678cee199a334c6770cd10cf619b833c86830cdc1a0433f866e0cfa307c67b0c1d193e33c864e82af053c0ab415b829e056a0acc14f02b102960a280a481b7050c06d46518cf21942329c6790ca5163e33e858e8e3f1cfc38f47318efe1d62005c73100151b3e39886ce8d671cc435946e18ee61b82366c7730d991ac63b986b08e371e8c38d47698f821da23a6c7c10e991ca63e087288e5f1f64397476b8fc61daa3c7c79b0f551b7e3cd86de8f171ecc3cc46b78f661ada3c0c7cf0f211ab63e786ac8ef71f2c3d447798f961e3a293c78b0a4d140e3c085028eef1dec28147758ef2140a39dc7770a051ce63ba8502862f1cec18b469b8e720c5a005c69b00151a2e345800a87ef0ce41fb43fb86720fea051c145014505de0a8817682e705440b9417582a205d2373c6810dcd1a9601186a48c1b00a430640a1828a028201ac28d006924b60108df692571a0465640b1829a02c2055c14d015502a60a680a8815f053405740ad829a02b2091c149024504ee0a3813a826f051c09b43d78cfa0f5a330c6810cc1187e341861e8c3b1a0c30e461b8d06186a30cc6830c31185e3418616826b051c09a4139828e04e2339c67f0ce5197e340865e8cbb1a0432e465b8d02196a32cc6810cb11ba60a686e88e7b0b6471e47058f821c12388c3170a061c4439e4921822a0412399c733062d247e18b873f0e791f861e787d7805a0daa3eac1511b8d1aee02386ba8fa3166c29547158fc61c523dfc2af03851ed60fb802b03151ebe15981c2819b09b40664085824e021235ec7730d791e8630185e88f1b07541d847838f361ed23bec79b0fa11d86157823684ef053c13b4749981a11d45e14741805205a239bcdaf0e851a5e00586970e011cd6293800b0d2e1e2a396cdc902ed1c963c685268e471574389c1511bd11c3e03a807714d11c1e5ac8b570ad22c2a35dc127010a002c6de86ba8dd7050413f80da8b7f16fc2e6852a8dd30fbc11480ae8dcf0b7432f46e387ca12fc29045918cfa164236bc6810522171430d46d58b461012368c2c90ca51b26282850907591b1e22e84ed07be)))) (q (q (ReplayFast.packedGroup 6 0x5cc19b801100aa05244aa86ad007e1b640ac86f50d76257236cc0110296051c19b8055029208e405f840706821d2c00586bb93fa2dd403886bb0db22dda4fec00d071d25560a4814b0dde1d0c5064925880e02fa487c14702962934062895482e7009c5c18011065605340a38327065e0c7c0a58b7f124a2d840128b7b0322243c526895513fa2cc40628172966305240a587010df2043450bc6ed141b0d040ac8407047202fa4fec00d029a051c0ef8073011a2dd2492c32b065e2cc247fc32b029a0524197814b11fe249401b89fd141a285c0bd8b31804a06b250bc14b029224940a389e1018a285a506c149028e27840a688ff001a0234506807316e90a9e2d382a70c712c1e1f18b06965f0a341428188963b0dbc3018341163a151a25cc24d097109560e98254965711d41fd4b29842a0f6c2c84b27850e08640bd81b4964b13dc09d4b218b522c8412d8236964316a417f8ab5027213ac2024b1f88ea0fe2527c46308b60da20edc4490b52293a0ecc1d903b60cd258ec10d0f251b1e1ae86c7136e1314306499d8b2a26743724b1b805e2b541b5845d07010f261e483869633117c30b4b1787da02ba58ac11501fd2c4e1428084962307540e04b0d860e13dc09c4b0b8982197a584c1f506692b5e0ea8ad7037d0ebe26583ae960f086c04480ac960b103405c4b018c4a18ac4734aff89d218d43394afb8c762be631f85990cc12bde014853715b50ebe52283af0cbd2bce2798af1860219ca577c817070d2bb62c08aeb8b122ba610e86e48d8f1b1c276860d08b6148240bc0290a6e205a573c38707162b761b3836b158713945614ad783fa070401081d50bae2b5c56e816c95cb190c2dd49c7938e194256fc00d15b707040df816902da2b6c1658ade88db11b41894add85962b72571c1c1037e2b7e17b8add84320cd256dc16d051a05a256cc36f067d2b5e0ea80210bae0a340b64817936e12ac1c447fb8ff6207c2b4881695ab00bc1b346b38d6600fa569c64315a3222441f804b103d2b3e0128164959712fc1d84ac9898a148255dc00d031124ee017836a91df074c0e048c380be24ec03343af85a207021d5c3af0a220eaa441c883118621ec2b488c89107220c2b585671111220e441856d11dd1ace359874a8d7f118418941f783ee00ac55d86be859b070c16681be958f07b411181be958b07e40df4117822e03fa561c45d0dc52b060fc8186957f0f2c1b5485990b2189442e4abd873a0dd42904ab7805e2ada55dc187037e0bd455cc28710052ade0c3828703860bd4403c80703852ad617f84f102752ace275813a907707e441d8a8d155f0be409d483b89ea13dc2c4482d83ea06ea407c1d70381201e0df8803843e0b3419a47f583ee00ac0c347f3850e0cd23f7c83b0096220a3a2c1cf037d0156195814d028e0c9c197831f029e054402a811117a22a44006801f071e2dec5cd8ab30fea1c9c0938bb68e4f051c0a486d9855e03fa1c7c14d028e2aba02ac11100aa009c55a800e80ab101c28d832b029a0524193851f0a2a0cbc18f814b029e000c292805502222f545bd801f00c202ec02f838d04a207141a1842f17c624ac5f083a70e8a16a43c585750c862f9424982b10c79015602a8111804a05240a586d881732a5c1a14055956a20b40a78bd5038a101c02a8ab30a1a05340a381490a2a052c0a788070fea1fcc3f7838f17b20e2405c87ff058209ec11d87270d3e031c088880f01be03841fe88030562127a55ac14f02a200bc5e84055829e2f540a88bd1000e000c1c683430e8a1adc02a8ab300562e6c04c8b669567053c0a88bd1029a051c5b3809917362abe0fb808c905b012441685150a3e0ec2416c14d02922abc43d87fb009a20b2557c14d155e0144558c04b100d2abe0a68149106a013c3f94aab803e017a54bcdcf07f125e60c8817512f21be254ac02701792a460a4814b01792a3e2d48400951b07e40e14a8b89e204d2544c45b14db13b42904a638ce217da3f1c5830b121f8c0c34a6180aa00fc35686b494bf169c11a4a5985f213ac07e813694a7093c1184a5188be1872527c2d3059a08d2341c2950d05292613e85af0c1d291e27783010bea19ca522c2db0cbd28ce11480b093a306542a389d102ed275e37289cb8cbe26ae4b6866092a3007c05d45c18b8214aa1bfc37f0ab125362498388924f12fc26284028f0f019c0308221015d1d26287811f083a030c05e828f06251cfe1d08386810b02144d5472d810a253208dc0850235122604284888dc7021437146c7810a1b1a255c08509551c1e042873e8d4f021449341a9810a06a2290c0850a410cd604283348d0b0604554468181c6289a33fc0430d31152e5888b130c462c3a28ec02100cd046600e834102320562042c9cb01090ad627182f30569033e06783428a2728cc54c80e11681142e4eb8a6301ce297a199c2b30381033e0a780ce86630544396432d832a05d2190c02502d503365248ad3018e2542042c0cd03fe0212066c0850d0a19fc2a54085810a1aac0664181969a038451f40cd8a263744285849b18362ea460980850d020c8409d80cd055e2f0c3a481271552190c60a81078b3a14aa066c5131ba2142c24d8c1b0d0219fc0838bc30e92049c5558aa90c4a2a02042c6850d0219fc289850b064214a44e585810b060ecc0ef81810c72) (q (ReplayFast.packedGroup 6 0x52c4d2814d1236146c19583db16521c4429d84590c3a2d2a4f9c1471502138c179814b134a053448d86770a360cac09e827f04ea0a0c13d8ae1165a2d2c591868516920f6c4f9861d1232177c2f88b451c0a2d1c22687a293e714ec2a9859116761e9422b87528d0b147c197854f0dc911ee051847b0d3518ae0a381490c56189434249b3828e052431186818d022a1a4d3c6390b4e08dc52f8301132b0a141364983842e07724c0c2a5038103c636e80f092ab377c03f445388a616b430749458986048a499c96d0ce5246614885cb0c3d02c611080b08853011c0054425884a10a4290491586d20f7c1b545638ac616ea3afcb2b08ea1d7a483c389120b0f741c548f9897e0eb23f9c2af004a093411782350a521efc0e0816b042e0bf40e987f289ef0abc0e041fb89ee19ca0f7c1fb03de0cd240bc02312651ece11a8285046d1e661c18816886b0bd40b68ab908691e261ee85a5124e16944ba8a890805033e19b80ce8e9f0ce43c4407186ee14bc2ab400180021454286879907e2127424d8149028e0acc07f406f838e1eca000c3c3121e0002036c6710b0100061c3838d11f205340a4800100da2eb40218b8f0d4a2ffc4c08915068501b60a6814900da1a94482806d029a0524352890680db0e1c1c6879906560c9c197831f08de01b40388043123201bc3a7491980860e1c1c6879908de01bc03d8b9080df05340a4892d00dd01c628d850d0a3e14544d9807b176101b61c3838d11f2146c286814d0292147c28a80710a6a0ec403789b300da2e6c4a2805f038a2552037c8f90a3e0cbc372804700de260c60089171231260e1c385150a3e0ec41c68149029600044c08343080e24424c0c7471b9a1e6423783f9122b101c0a4814b1223007c05e407192220e1c1c6851b0a1a05340a4851f0a2a24b403889b3173624544a289559302065c5b149458a2a147c286851b13660dbc5b1406d8a2a147c286851b136601241c08b6306de01b248ac14d02920714555407180de05340a4892d11f2147c19786e5070e0e34000807117c2300448a833f0e8636bc4e9891717e12456600836f16e101c60378047029a052449688f90a3e0cbc3728387071a1e642378917123224542ae807117e612645dd407191f20cac197851f0dca245c0d78e0f00e124560038009000207346df8db71b9a27cc48a40718aba01bc0a683270a2a000432f8be513a6064c37c80710dda158c0ab491980122f545de8be90932064c3918c04922f07e42c24915867e0db41b248f991f2041e296810692232414483c043008e1c9c5bb490596ea011448348f98f3223e44828387071a0fc428d850d08de1124487836512220ddc5c8807b170524460228043120f1c9c5cb4905870e0e340a681490d4a243c48248f9870e0e343cc83f10a36052428a814b0d42168c4a488f9085e241448a805b017924164828bb1008e1c9c5e449058a2a1e6428d850d0a3e11bc03d89b3008e1c9c5de407b80022c12037c14d028e01e403d806f120d23e628f851512920ec23ccc799120a244448b8043121e23e2488c799120a011c0228b75121f05340a3802d078a023a47ccbab092a2e5a3ccc955128a24140a68149125a1a943cc8bab008e2f1424c8c1f1846157419385150cbe2f745b6851f078623e44878bed005e07e458d898315a9243e5b68c1f17ba146c195814d0a3e0cbc0b78191035a01c43218c210d421b941c08c1d0b020d941b785f5121e2b32038caf500e2244247cc50d063e0024339858903be07e44a38bec8f3325544a28905029a0524496850d063e00242498799008e2e6c5d78b63176a15741e18387071a23e422286730b12077c0fc8947173d23e60a6814906d60d94006802f06da017c5cf81c512311e664828495092625540a68149178e26543cc838311f11e665dd814d029224b45e6855d16ca2edc352851b0a1a147c18f8387071a1e640e2805f001a16a41b583670a5611141c086730a9216023ccc50d063e24643e7836d0de20d943c584450ae619cc3cc499592262b14017805b001d25564a28905029a0524352851b0a1a147c28a89b317fa011c24a8bbc928b24140ff86b2927f2dac5ea897917d124de6f08156923306444c0491786560c9c197831f134e12545bb4915829a051c0a4805f00ca00341c1808e922705340a488f8920b02345d3804711ff1c9c5e048f9803e0182046c14d028e00b40ff808c8db307fc0e146bb8b4214aa359c14d028e05240468093001a0e0c030406d803e01b20b9c2c90ca105562ce823280db05340a3806d120a05cc35d8a7311f224dc526817b14ce00340468b7500de009c5c1801106560c9c197831f004a2dec19b80550292052c00586870e96285a036c8f9004e2e0c5b088ff02e61b640aa8937063e0cbc1958327004a2dec5b08337002201540a4814b00da257400586f50e9628320aac6bb029a245c48c8155045624520aacb6102e6009c5c18025001a00440a4814b047202fc20381550d660d020aac31f065e0cac1938b7b029a06340c381550372244a49bc03716c123e60138b83066e00340a68147029623e449b81730d762654008805500da24fa36cc14702920a6407080ff16ed1aee0b9800d04b21b640ef89450d751b66006818a8d77009435d8b6080db01b44fe8b748d77009c5c1831f065e0cac1938b7b028e) (ReplayFast.packedGroup 6 0x2aa429d85ab0ca21f6c0be8b2889bf146c286832b063e17bc30e8933130d0a8618a80e1028e0c340a482a105c60b841738a6914ea19d426f857f0a9e143418f86730b4e18f22a7c6710716306226fc3270a2a197c33084530a9d0a8618a80e10a9605340a3890b061a04f40a483270a2a0a84104821514d22a94320857d0af62a4c54d867515f60f6426f865f0cda25043d144138ca22aa2150c31501c204f42a582bb0e661a54150411381b6044c209803112e50a8618a82bb061a0a82320c51f065e154437246118072036a2a5c1470cfa19ec5528685154d12ce0a4814b12490c560a483270a2a052c18a8a3f0cc212cc2e285c3017d12c601b8211096112ce28a832702920c5451f865f0cc216640a389e905ca18ac28f832f147a12cc3728a3b0a96184415b8a130c4f173c295461182920534480821508b20a0c33d85ab028e27a409e891f0e661f1c38a86130a7e280c308807300ea283c2bf8a348c23051c0a489e9018a079c50c8a0f0a9f0cac197817b0ee606ba2a5c149062a28fc28a832715f2197a259c515064e197c33085990c7e114e286831f0d4224ca18ac147029227a4172814d120218ac32082bd062a28f4141845908a618ec259853b0a96082410a8a0f0af628ea2a5c6410c760a0c33c8149029a24040a389e9027a247c39987a70e2a19246ff8a3b0af215ec51a8a0f00ea079a259c28308b2114c33c8149029a240409e851f065e1b9451d821507b6247c6ff87df0c820c34259864f0c0630a4289c59f0c7912ce0a4832f0a3e1b9451d853d145a053448083db08b219e40a389e9027a159c28984b30256140a259c1490a3e14542598a37068a11dc1d344538cf205240a68901028e27a4186850d027a147c197831f1856114c339867509c6152c29d86e5147608540bf454b828e05244f484e30cf20534480813d0a9628ec10a83db123e1c443e3864b0c25152e0a3814913d2138c33c814d120204f433687e70fd61fb4386891f0c2608243258a0f0ea615f41e98a3488a719e40a4814d12020c340a3813d0bbe114c29d86110f761f1c71f891f041208545078a3b0af619a433a44538bbe0c34615867902920534480851b028e04f428f8515065e1b946128a3b042a14f42b3891f145a144c3f687c70cd2183c22986750b5628dc1a2842f0b4608dc2fa86d4862b0af433c8641028e05244f482e5029a2404315830d0a360cac09e851f065e0c5431d86750a961b9430e861f1476177c2d582150cd21f943f6811d123e194413d84b31426172c51b454b861a05240a6890116e600e401b8a2d0aa6280a238c03716e50c56320851b0a1a0cac18f83150ce6186c2cc863c862b051c0a489e90c5617bc0628a18861b14340a4831f0c420c54339830d0bde17b4238854b0c56153c0708a39019628622a7c14714ea032454f454b828e2a045a380cb165911c63108515064e197c0a3814b08e20c3c2a580e31411152e0a3814913be11ce0628a1488e3051c0a48470861b0c5428a83270c42197c0a381490a960c34238c0eb01ce189c4f7430d8c42143418f86730bbe05340a48923061a11c432280e311fa0f6c1e98a230af22872238c30f08b20a0c28a83270c42197c340867908e611c40a6813d0292147c197854f0ea614ec3e286e50c1e191c38887c301c623f410a8a228f8705340a38903042a2a0a186c515064e188432f8681061e143418f86730bbe1f0c1864923828e052454280e314491a060a381490d011f0e0a681490c8a038c17788fd14160f6c2bd8a228c8b05340a3890307b60f4c541857914f50c3e0a381490296248c0718934861b0c34185830f08e611c40a3813d0292147c19784590a9e1d4c29d87c50f4a1b9430786430b1e2a0c0718a228a971884286831f062a19cc2ef8515064e197c0a68147027a147c197814b0a961b9449487c31502246c5a689a516962d2433c82c90506116410a83db0c8a04a448f47c3829a051c09e829b053a18ac0708aa71552242c3e18aa49253053409e81490296288451f8a3d120224a451d829b053a1f0e33c828308b208541ed891f0c8b1f1c3d3860f0c86163a2a5c6210a1a0c7c18a86730bbe1454193865f028e052429d854b05360a7432287c3147a038455347c38c56177c09e867b0506116430887c30f8e05f448f89b30a9e04ac0a6814712162ca41048aa50af629a24d9c14d028e1924070890b16520f4c5528579153519260a6814912022ca41e98a3b0af228d2322c515064e188432f81470292250451f86450c921a84613494181c212ec554462b828e05240a5894101c224a22a7c67b0506116452086108a9705340a3813d0292052c540891b169a28844d28b4b0cf212ec14184590c221f0c3e2817d16522d242bc8b4309c20f4c3a943158a2a0c9c310865f029a051c0a4851f065e052c33a86770c5626cc540891b169a28844d284e3097627cc10a821104122d24570854b0dca153c2a8857d16962cec5a1845900720f6403a831493e705245108515064e188432f8b4d09760b240a38a8109c60bcc0a589a5029a246c33b813d0a3e0cbc4f98317123e1fb470285df13fa2d243728a0d1696153459d83d908ae1c42506c1491442145419386210cbe2d3425d81471502138c0a589a5029a246c33b813d0bc211645a3875307b20f4c59d835d168527f609e891f0f4e))) (q (q (ReplayFast.packedGroup 6 0x29ec2bf81c281cb14ec0c081471506042c18780a512461164141814913be12bc0a68903061a04ac59486810f4a1e7c164869f023a0bac36885ad0b5e159c2b48a7d14d629e40b9850a814b06740a38181021605240a980a501ca134c26b8a7f08f619d20cec14703020524193851f0a2a0cbc33e86770cf22a0c33a8a870dca114c33040a5828e06040a489df02160c3c28d832b08aa114422b8a7d14fe29dc23d867502261f0c0ce80a50c3a187c48c85f10b8629ac5388681058609ec1768758814b044c3e181471506054c0a689030a76154c5258037014a1a8c3d28590833b051c0a689030292277c28f8515009201343448a788227147c197811282a7051c0a689030a3e0cbc1ed83d9150629dc089c54d0dc903960858147029206044ef84af029a240c187813d0a3e0cbc3a9873b0a061f743848e010ece03bc0728a830dca1a142a68a4b14ee09fc30840e58216051c0a4818113be0394257814d12060c3c186851b06560c9c28f85150b16085408985ab0cc2187c340853b0da2159c2b48a790a16054c53e817314d609ec2f2861100921a2453b4173828e05244ef82c902e601242fe4173864e147c28a832f03ba0ec4298815d068a155a0a9c147029a240c0a489df064e0cbc2d984b714d601240ee815302ba292c01b827f0339044e0a3814d120605244ef884900aa0c9c28a8173150e19842e185c514fa29ac13d82c10c22044a0c0c14d0292042c07188fd03d2288c1ed8215028e060433a867702521364187830d0a360cac09e83270a2a19b43f487eb02fa164429d82b50cbe1a04256875308b2248c12f861e856b0c9c28a8afa84bf16ac3f2811d0fd604f40a484ad0ca21d4c16184551422172c50f41e9828e05240c086750cee04a40a6810b01c623f426c830f061a147c19786e50a7604ac33686810c761f9c3f587ed095a30ac38681e912461a1423889fa83d305340a488fd027a0a0c22c86130ea619341e9891f143a08242be8a0a830304a40a681490216038c47e84d9061a146c1958147027a147c197818114461b942bd85790256282c50e8093056a1a04104807307a62ebc5da86790ce225b45d9861b1762248c302860713fd060609481490216038c1878181061605340a480e311fa282c03983db042a19f441980e909b20c3c02a813d08b20ad43a985030e3a1e9412f81e90b22028c29f80c502ee00c434b4181821605340a480e311fa1364187857f143a01d415a81810617248c26f8472830311640c042b582920c9c28a84ad0952289c50f82a18b7e19820c0c14d029223f41ed867d027a1ce46f683b68217051c0a482a11502042c5a4818105e60bbc33a857b161d06060a482a11442051c540851f065e042c5a486e50256060416484bb0296269415a8b4b08b20a0c185814d12360c3409e83150cea138c33687eb0fda1d4c48f83d304122d0c2be8b0e862b053448d8147150204f42bd8579161e2d0c10484e107a61c42175c7bd0c2504ae19385151395042e0a582a1134a0ad45a5845905060c2c0a48a21029a246c0a38a81027a0c9c28a82eb0302197c33085990256042c1608627164504ae0a381291501042e09583db042a1c4418b810b0d46049c05042eb82560b2425d83db042a116414181290e210ad618582a1029626940a48a21029a246c0a38a81061a146c195813d064e145427c82eb04fe09d413d8ae1165a2c8c34284df169219d41ed84e3062a198430d86830302177c59d84bb08ae0ad218ac14b134a05245108147150204f42d585cb0b8a2d140c084b508aa271a185c2a1028e2a041868149064e147c28a832f0cfa19e45af8b49030226ac37242eb85420bac27c830b029626940a48a21029a246c0a38a81061a146c195813d064e1454197831702c216f435184ff082604743828b3b09622b8401b86eb168a0c54330861f030214ec2a684bb0da206745a4815307b615a40528b0300920772258c2a105d613e4185814d12360c3434284b107b62d22175c1471502052417982eb0cea137c59644f982920a84510814715020c9c28a82c105922c8c2f781808963052c4d281491442053448d81471502146c09e831702c204742098b3b0d060c545a284b508aa04ac388441389fe115c30843158b56170c0c084bb0ca10c2e0a6891b04220854570868516910a86186814d028e04f40a4862b062a038415d890b054213e428084fd08aa114422b8459153a2a7c5498aa7061611ec33a84130962247c108821514ae190455244b18a36051c13f827b14ae29bc2e586828827146c19581470fda1f7c33585df0c3616ac2e1841288f7146c286832b063e17b430e89330c350c2e0a3814905c20b9c53a84df0ce90a860a3831501c2053448582bb0c5604f40a482a114ae00dc108827f061619d423d8aa50cfa0f6c25882e114ea137c553853f025a09fc1088037028e0524193832f0092012c28580db03ba1b4c0a985dd0d5112c613f84b088f705340a3890b027a15e42bd8a9b012629a41e9870f05c62d7423d430b8c5609fc0a6814701c2242c15d813d0cee0b9c25842a1828e0c54070814d121618ac186813d02920c9c28a854b05420c2c13a828304f629d45538a6f0d0a2a941ed84df0cea153c2ef85f1153e136c33587eb0ea625042f7c5c50cc1153e0a380e1029a242c15d851b06561b5c30e89871282) (ReplayFast.packedGroup 6 0x336c5cf83f519ae121c249852119be155e32c843b136a190c5ad455381aa153e00f80c087770eec1cd83868a9733a4289c2b102e5142e0df81df02e9140e3ad8db713e114060c887cf02ea13fe0e28a2a895f11542948cc3199e33345cd807b080e103466484af003e10c421d84410182030c20180d50986098429083bd01a2378c36686ff0f6e24ba03dc151198e332c19b83c3070e0e2c1c68c33002e01ec1a18cc9021a124c293855d19a113f6249894d0f120e2a23dc4bd0a4105c60b883f688ab115423d44fb832230e227cc2af0469137e0c88c3688f72e9c23d44d7802e30ca269c1590b62151a25dc0cf09760d0c3a587470dee1e3c2b1815a897715942b0815b097616ea067c01d029e0cdc6df8725019e1e3c37b85bb0ada056a25dc78f0de512de679855d19d912c667c855d19e912be2038400895b11bc23b44a987421482252c21b00bd128e18980dd08c311841b240b581761bec061407b866e33341e1840d070e0e2c1c6846f18660fe403d8017016911663b28b1e88ab14a4239845902a2115425184a508f62e6c5d58baf0aba007419b85290e6a12a4000898e8953007419b8735019e00041c68388894b33e45da84a4894711541f883c307161cfc23d850d0e4e127a23dc4730a52128c23985290386070411881fd03ae11ea22ac5290ce20ac431c84550381114e6688d01003a114a22cc52919862e7c22c8cd7094b05cc251c23305520a9423dc267066911ce0e8847183e206fa22cc01d029e114c66d44558c7e13043e54453881a0cdc1e1838b070e11bc1c6807b016a0fe2228c5a7134d10d600b8b1c8827004c53043d98672250a170c33712e503be077898881cb0b8407240cf803a033a1bfc53508690c5e29b86c6862b0dcc55e430f803e1d22186c14f12b909de19b82768617004c4984309956e3862183c52f06fd0bb60f6874485d714cc013842d06b106ce2d48404836306cc19481b085cf007c3cd41f783ee1ed2164c59f14c50b0e2ce8a52856b07e42c442a18b521f32141c14b0ed909ee232891883f70c1c0fd425f860e2c920cfc3ef1465067617d8afe8303132c522417f8b5208da0bec537136d05ce2d4823482a7133c373413d88de10c4202412b802e0dbc1a0411d8312062c0d0819f1611044e1f180ac82170b6c263865e8207129428284a281db16742ec40eb89821972073c14304f60582072c2b704e21a6a06dc02706b102962ce8251046900c60a38149020600c423b8bc08063146c195814d028e04f40a483270a2a052c186810b014a03ac073891d11f6036c4f5867d042a0f6c07280310cea0ad4173865f0cda27bc3f287e91c7e12b415e811d02fa1ce4328859108b216ac29d861f13d900c6072814902160294075814d028e039c47d80db13d60f6c33e813d064e1454089803116521e940a987528063042c05280eb01ce044c0728149029a051c47d80db13d60f6c10a867d02962474076830d0a360cac09e83270a2a0cbc29d80310bbe19c432f8c2b13de12b415e85690e761dd43a9850b023a1c3432885ab0c3e27b4141853f14920c5c4ea89db05c205744ee826b035d00c629d81130292051c0a5891d0a36143419583270a2a0c7c339861d13da0a0c29e89e1006204ac0a9c4ad095227bc15089e48257044c0a4814d028e23ec1ed867d0296247409e85d50ee900c60a4814d028e23ec1ed867d0296247441580550a3604f4193851f0a2a00c41c086990d2619844f784ad057a149c39d855f023a194a089c149028e052c48e845108b2279c23d89ec81cb052408580a501ce03ac0a383270a2a039415e82b713de276c33080ef8b9e1702072c0a5021603ac07381470292135c33a84d513c615fc4ec82e30296247426989e708f627b4141814d11f6036c4f583db042a04f46ff853d06ba278206dc10b014a039c07581470292036c26b84d50cea15e44f140db8216029407580e702a603940a381490a3e0cbc372812b13de0af42568679029a23ec0a5891d061a146c195813d0ea6140c3ee80ef0ca216ac08989e10072036c4f6861b0a262dca06dc1470296052448e828301b5044e0a981470292053447d814b123a044c32089ed13aa0a0c01b80da82a7051c0a58149123a115c22c89e1022627b2072c0a5028e042c07580e70292147c19786e5025627bc15e8679029a23ec0a5891d061a04f427d83d307b2278c4f085790afa044c33a89d913da0b9c104828302fd0296085830d029a051c09e8149064e147c28a832f061e06044ef8903033a0294491828301ca13ec1ed83d3150629ec2bc857d13ae19d4532868105e20824164817e81cb042c18780a512461164141819d028e05240c089df095e0534481813d01ca19d426b850301de054c308817314ee00dc3208a4a82a7042c18780a51246116409e8147029206044ef84af033a039433a84d70ea61e943ee87eb029a240c18683270a2a2a0c59482b50cda199c32f83090c06194434040e5828e06040728a7b033a042c18780a5124611640a489df095e04f40a981e98e7237b41da40e5833a042c18780a5124611640a381490302277c257813d02a6140c07787530f4a0a0c0a689030a361434195851f065e0c7c2bc857f15061f0c07285910c2214fc53b8a4b036e0e040da85371c3214ac2f985a70ce505ce07780da82a7042c0a3818109aa)) (q (ReplayFast.packedGroup 6 0xc4e189850f02450426084823901851bae0168130878b00b41e246e7805e370236fc6010ab11b5e1c88ca08d2f1b3c34e86968c5f157431746d5893e0e22369c437077503a607486988da305440a78d048d9732441fb40e9886e1b343b180e888fb11f439046c7824e03d2354c40d0e9d114e23a84528d3f27040ab445188a2055a34ac3a104ba07140ef855e81d303a44b3444b808e049c34a844a8ca3011c0938651089505c64ac843702e11a5e4b3895900f2002a34acde301a51856288850907ca127c1c245d98b2e18542ec4689886e1dfa2adc01b0ab51a1659780848d072b5c0ea85fc84070f3c10185848d03176c33ac5d30522294225dc1510975156e19b855a8cdb0db420383408ccf007433343cd888a0daa1dfc3cd077e1482333c14f0ccd02e61e180b88cd7011464045cf8b9e18e2334c3370722010c6eb4667866e1cd232ec647091a120c0674653808e0b82257c3cf04061fd425780908ca31b7c07a46478716191c1c44649802e31521e2c3c5121e2b9a1ecc43707b118d61c58591070d03a607483fa8243048405f462b8c02198c2fb459187062b54561893a8adf0a2c30f45618a52262a2afc193126e274a2adc3911bb1152e11186e488fb1dac23e45038d7201fa27fc7790a8d13ee24c838a89af0644269c9c102b112ee02387348963064c37a870102ae13fc4e944af844a12921c7c6710b0507de1c781f6894b061c0c58287036d11560cb84d288a710342c844518c5615ca1fac78b0add0e8615881c08737064c0cb8c60868719c4575806c84ef375409540b987160e1c237838d0171063e0eb898080f725c403d40b789ce26f203dc18f00f602dc2948407080609dc200863b0882007c18780bd1312045422884a085ab045405e42778a52100421d8441080611fc31d80cf02922442067c4a90a420ee41c340b78472033c663801d19aa33bc25d8c3d032205643778daf02ee098403d8529019e331c678844508020cec29c801f016e09dc0e884a5037d09de00e82391186071401a815b0dea194c086860113e2156c36540cf80f608e416a834304720f0c00e838b070e124c1c68277032230f461f80cf18850d0e66d84bb19b10b5619b8cc3199a2e6c26b8ccb02a213f41a18cd10aba073203dc07b0a9601ec11c8cef198e12ec676407b847201ec00e82d50c920e6c0c881590dde36bc0ba81df0c92115403d814f066e113c2ae83c30716070c2c4863508a612c21cdcc39081a30fa16ac39b00f60cec29482d505220a142fd85030ac10b5619d801f05aa19341d0847306690e8628a8650873701ec00e82390862007c007836307160e1c237838d07420e6c4f882770e8e37341fa84fb0abd01ee66184af00f5194e379878f0b7233ba2adc6e9015e0de42ad46518a3610bc548464f801a0b52326c529055208dc2fac2fd03850b4e15282d30381114629482b1135211442fa82368c970e2c1c384e5097e127a324ccdb081a335a323c3c10951191608a84a08c830a4430f463b851e1afa08cc36f032e04622fec149029a017a079c10901e50b5616a82d30bfa0c9416a82d3015e017a317c6430c5d15d60ad85750c571e2c37845bb848e0cd225dc01d09750d0e6db877b068616ec1c68643129a3342313c1f10669158e29485628c270bf404246118ce226a2303c9cd13e1047e08f80668c0b0e9c3c345fd80ce0fa402f44a9873612a20c7c971031d17ce294843b149e10022f7c38b120e29b22f6c6710c6d17962758134819f157406745d5860604ea2e1c14b029202ea2e0c21b015d16fe21d837b13f10b360fc82cc861307e41844591952e0d022bcc1f904b9158e33885f889bf0f0c57344b3852a187a257cccd081a3322227c14f0e4a1bdc227445599ea103467d444f83221f3c27f871283cf12f42628388831f079c67784af03ce063c22a8cf109be152c25984070a52007c200854f018610c4220843b023e14842278ceb0aaf064c1dd454b99de103467444df8966101c19d852919b6103466b801f0802153c06184410876047c2908539089f0de42c9828306260a5c2ad418f88aa12bc0f3818f19e2335413083f1089e152c25b444f829e0cdc392869d09be05da0c7c18f19e210dc674418f99e23354677818f19d10eee1308177133e1e820f3c4af08aa0cec29483bb03ce101c227855707861cfc1c5853909660dc41b2843109ca158c290843b0801158e20385790ac630fa2bcc407081a30e42b1c19104c205dc2a7870101aa1b340684557880e0eec2948b9f19b610341e18cd70e7e0e2c20084870aad113e1dd833b176633fc227840d078633dc39f84410aaf10ec29041e7895e115419d856103ce10c4281c44f06760f0c1c383650a720e342a489f10b0a1d0c0ef8daf12b1113e1dd8bb307861cfc1c583650a720dc61bd85490a4213a42c041e78ac2079c1b883c3070e0e344f887431b5e113c4bf437187762ecc67f83c30e7e0e2c67e8487092614842ab8d0283cf158c28183c3070e0e344f88c390e8606446d789ac831f007413083f70eba1d6c71a8daf089e36dc4b380d112b205dc3d089f106820bbc22b8191031e0f540f383710e9a1c622b1ccf70a070f0c1c5838708de0e3428183f48ac30eec19d8cdd173e0f0c39f838b070e14e41c689f10e8e37342af8431086e0d9466b837b090e14822afc46f19b2) (ReplayFast.packedGroup 6 0x26e452822f0142026c09bc72b0e3602ca07bc15d110102ce01a806b02a207fc0f5888e814300d417481ff111d026e15482af01ca2144064813709e2237201ac09b006a028412481288143026c1268035045e028402a82a9066a026c01a80b3037209140708dca81cf059c070c529046500d604d80b3014201540a882fd027e0cd4132824505160a24143889711ca209c4388035115e0ac40dc816702ca14d4010865b0152239c40985af006e319201ac0a101660bf402a809b027e0cd414588e50cf603dc42882450512209c44b8035056e0b9407380e10e5e0a7a09fc2a511dd04a6152822e81c3214409f80b305fa026c01a80a100aa0cd4137824505160a1c44b88e50376239c07082b10372059c29a865a81c3214450d88af1622038441c84cf024503de17e80550fe6376a04dc14f02a2026c661812901ee2ad413581b311ba333c21b8cc88253026c0a78a1b197a21445ce815119862e640a280350166028402a812902be0cd41378265114a03144138297051e0a4c472889710e2058415b82bf115e06e44404161829e054434d81610b7a17746fd8729033608f430182628377053c348415f8136053c50d8cbd10a20a9445780e1021e20e20aec2bf0475026e04d81f9016503de0a280a100aa096c117824704960cd204dc1450142015404d885101ee057419a815f055e0ae20afc8a5029e054411b822f0b46169c1488d3903f623942f188ea82bb0a9407b81c1054a22bc19188a5029e05445e98bcf028a00d40598055010a0d7c44b40f7828a028402a814f02a22ad40d988dd1a6a057c19a82a501ee05720afc14f02a2099c21b8d3882bb04146ed409b824a286c04d41458166053c0a8830303ea286c26e88508137049c3684035816607f401a8813042221c4059820d110206e40ae8145014201540a781510e0e0cd40eb822f02f6330c04d8c8a828b0a340a2415d816600d4409820d110206e410a88e3042221c4050815d02be07540b981bb050e0a540d588a511ca1b942bd8df10a12145c47584490bc60b7a0ddc0351026083444081d30166028402a81fd066900d605086e911c6083c109888110e200d40ea80a8806b02cc0dc8055006a05ec0fa8707045d00d605981b9014206b401a8145850e08ba059c88f0166082c10488e30dd2204a059c88f03c6028402a814f02a2072440982bb10a201cc0f087190e0a1ca405982a505520cd413780e5114a0a1c1448871104e00dc0cc40e584de054413180cb018a177c46e8827052e23942f188eb09de1d62059c88f02a2078c0e488130576214403981e10e2e1cbc38a81450142097402a88af039620e4072815311ce19e415e873304de02cc19a40e585b206ea059c88f03c60aec42881510392204c03981e10e2e1cbc45781cb10721c6c38a814504ba0a0445288af02a6239c33c82bd01ca1ccc44b82750166209a140c8af111e078c0e48813057621440398a1b04ba0544180826911d632fc66f80e105022c0215dc25b03850ae618d8dda84b70abc12d41e385e20b8c17788eb115e21441578b0c8393223c0a881e304ba1c543ce80a1037e072405741cb81c20aec14f41c98a220f441f483ef1182238c2c78567148a239a050c31d040a0c940f880a1102608a4110822509b621c40e48ddb10a1072626d8881111e053c0a8813f05de078c38b81cb062201240e483a1058e0b14473828182a620e20e5c8e30cfa22040a787170e2a0c4415c8839058a1ccc0e481cb04f20a040288569112e239446088e70b8a24aa15cc881029e048c26684cf11ce220c16381ca814307c44478325040a054415c8871043e089c44084db11c60f4c428807305de078438e86a301420124025804f10722304266812285730c7415c813b04be0edc47542b986521c7c0f8888f029e214403982b918651c7e01b8751104d0ae60f8888f02a20814428807305de078438a8145039e22041768ba1057222940628273104e1c7c39942b9910207c44478151040a214403982ef03c21c540c68145012e2e8415c822b112e0afc13c8732857322040f8888f10a20bbc50d88af0572204c4388145029e05443988897049a13723a8c03b01ba22d2398c205029e09e43a8471f857e0b1444b80b3107113ce126816489bb1b440938cc287a70c746ed43b789a213d446783b703e2223a1dbc3d3040a054403b82f103c61c7439883b689b70abc0dd42df91ba05443ad84dd19ba328c04d84f309ea17543df888f161a04e447582df09b638140f1871f0fd913ce0a88a1b10a2049c68b44dd82a207e441d888f10a20824177807309ba079438d8a8d0fd2381447584f30eb11d6e0a8893b19ba328c04c8c668eb30aa4158867286ff0dfc11a46178b36100a234c4690c2d021e03083e3010e1e1a2f7c38908061014262845b0bdd1d4e25e845b09ca14823a7c35906b62b0c201474d86b20d5c22d8ac88e9311d4328473f855e1cfa371c3e506c918561ef86148c9f00b43274255804a0952323c59b12ed11ae08a89b508c202f2067c0cf091e191a230c46b08c10dee1bd86e28e7f04540e1892101fe07f4247813a819f191c24280ce8e730f1c1c54203805e080c3fa8737844e2672390c1f9025e291c3f1471392fa1cdc095470f83261a7a386c3c30ce20e1c37dc06d0b120f9c574468380421a0a378c1c5053206ea0fbc02f03ed))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5c08ec1bf02ca08cc2988b26800704dc05082a5055201540018335039e0472001c00301420abc15280350092251409b82b100b209141458297028a127c25e80be8007028415782a5006a054409b82b100b202cc0e58d131afe0aa402a81c903c62bbc0eb8d61039e0cd40018d79035612e2001c15118c6000c301836f1afa114c0c18d7283af00d405082af056204dc05982a50b5603ac0e48049128a075c58381be83af2b442d7824d03ae1ffc025883083cb21ec558883483c705446b541cb897e0e0c25041c981420abc152803500922514059813700b20ac441e8055049a370c01289bd097a02ec1c18467118a148402683e3103502ce09b805901420ac415482a5055e00d402a80a303920cd41228145050e02cc0e541d790f222142d788888397028415482a500aa072419a8035055e0ac402c80a3026e09140a28289037e07544a280bb004a04da0e4c137039e11c20d3c02109e5060e12282670289057e127853502cd04de01a80a1055e0ac402c81a7014616a415481830272045c0a78151198634ec36882a50532057c0ce8151029e34e4093885d03920964136828b026d072611988450bce178c42788570522117c52881070c35057e2d48055000e149409380f50dc21f4c31886630b02162410e833504ce057c11941a7822e0f0c0ccc14f02a234ca0c1c1ff03060f3c01680948147028c08141838142296401a415f852217e208bc11701420aa401a8055033a04a60fc85a304d60614403828d0465045e0fc80a105520a9402a82b50b060f84563833504ca039e0c281a70dc9016601a84e709d20ad407380a105520a9402a81bf0c4e028401a84e709d213ac02c811701ce06fc15786d10252051412c8299029e0544133828b1a7204dc0ff8cc2826f28a4093885d0bc2215a073c0a1006a139c27480e68253028401a84e709d20aa41528129037201542c382230b7504a6123811d81420aa4152805508e20cd208bc24d05520a9402a814501ce2b3c14383350432089c2c34059806a13a427380a100b2039e0dc858880b30164073803509ce028415882af02060e1c12280f70466016402a852915be3702073c0a105620abc01a810309ce0e1c02c80f705520a9402a8335039e2b8c12680e681ef0aa41528055045603dc143880315c503de284850501ee14dc3c683b10042059207bc5090a0a059c0b580290f19024e15482a500aa0bb419a826505520a9402a811d001a024c294822d15be05ac0dc81a1100d024e02a82a5055208cc122813680b300d402c84e709d20ad202cc151029e028415882af0da200d408184e509d613a4273850900b2330c09381991be216041b285890a922ba202cc38703fe024c2c381bf00b2067a050c0350386028436c8a8d030607f40f886210252053c0a88cc300aa057c0938d05022e03fc0e08335098603dc3d98d39033614a42ce8d3501d610dc0e586730936072422484df0786145c22e800d070e1d3439f83b0839713a427281c991be238431288ac82bf053c0a881fd03e218840e080f71a72066c69a8437109e057c27284490a1e126a0afc19b0c4201540cc8117091e0cd433987b302be1674075419b82fe26540b940f780aa168c07b89f4833305440a78d3500aa34e421b884f0c960d8c26f4183838604a40a78151151a34ec54681c30b4e01540f881fd046e297c142826d066a19c416b82a682c3169c11b8a5f050a1844136415f90b2211a0aec2db1301050e1228265045d04a6126822f046a14a436d832081ef2c4c11b40a18db20282051c49f097e0e1a050c1c306062acc01a409b9aca190c6b04035806a1b64051809b006a015415282a90252028407b813785da0cd2094c2a9054a015413381ef0e8a0cd207bc09b055209b4050c2b101ee223c09482f105de0282094c09b050e21c407b888f040e0a2441381430516239433d826f0456225c158803500d605440f081bb0e2a239c3998153058220e207bc09b050e08ac05180b383722b3a051c03503fe026c07b822b112e0aa4152803500d601540598267066a06fc1028055029e05444018221044621c440988e304f21c7c1ed819901461a8c38440b3911e026c07b822b112e0aa4059803500d6053c0a88d3904da053c0a8826f05160a1c4728871040e079438c87051c2a066c301824081ef1b6401a40b383ee00d204dc03503ee02cc0a280f7006a097404d814f02a234ec69a81290b461efc0e18d390da20a6409b412982a2026c0a780b3028a34d401a80f704ba34ec27c82310da20a640948137886e04da0a2c5a9046504de035814f000e05443af812513260f3c04a4129914a03dc44782e90166225c1388151026e098a07bc1ff006902ce12380b3006a015416981ee81cb0aa40e140b3813600d4059828d00aa070c15488068167229444782e900d6053c0a88871040e09cc0f087190e0a1ca40cd82630166091c12885df0a76053c0a886191a6e180c47240b38056060a04dc24d01350286094885081372294050809b0e3202ca04dc09b104e229411780a10562225c13881510e52098c2ef80f7052e039447288510bc604a60fd88ea81ef2294117889704e23854154812900aa053c19a81cf01ed026e452822f01420aa444b8271025200d4035805502a2050c04d81ef066a223c10281cf03c222040738715057e089c399867d11c5) (q (ReplayFast.packedGroup 6 0xf6001832f065606b4000846f066e066400b803d173606ec093829905c21a3c0e1879703be01fc01c803b17cd00f60018017066e05340a3814b05c21a1c37687cf13862e7c01d803d024e23da0ccc001066e2d9c00e8003033106ee001865083570cec0d3c51f0a2a0e9a0cccdb10472170a0c4c59f0bd906160cb819517a1060e001874882d3109c215852082cf168c119415f8b3a266a070c1a1048a2aec070816a82a314bc2ac40ed885a14cc076414f8c3a294423284008287062410c818a827f00bc0f98187044e161207bc65b161603dc32f41378b060f2c339412988be190208fc53702d1045e267866082271674127837e81ef106c30b40f585121afa075c5fd0a4212a408f40e7824e210205dc3390d3102ce14283a10c260972049c267048e08ca045c0bb0182132409140558b3a08d2028c0470d8d00d60fe8626800f0ac44dc4003806a001c001846f0562169c31f825d0afe0e2c4dc8198806b014400385a70562015401a81f503da0cd4132823680a3001c2d3800308de0ac40ae863c806b0974003c00300aa053c01a8051000e024c07280e7028a05fc15480b30115039e0a78003006a014404980e50b5211bc2028a47000e09ac134826500b2116c02a80e7056a03ac2768335054a076c0de40e7800e09a4132805503da03dc19a40e59a12355423a8d4a81270394073800701260154094867281cf001c049800308de241c02a80f501ee0cd413281f901ce160a07bc2cd000d03d60f680eb958e160a072c00308de1ce2059c1f9000d024e1548e288117061438381be800f014401a800308de01540a781510da234ec23a8d33000e34d2028c00308de015450d808b0126014417f87bf010a13da049c24701170abc001846f020a286c01a8055029e054411782ff0f7e070410b82d9066a0994699838b09ea022a01ac0550fe600d2033c28b046500d601a82450166019c1438ace80cf02cc01a809300ce0914001846f00aa05440a280a107122bdc48383b101c22b5a059c0350126091405980a700ce0a4c014832303aa2712059c0350646024c03381d502460914001846f02a202cc1c480a1028a0a2401280ba816707543c689050755029e014895e8127024c0a1409b9ad6356c1c88c9a80cf00d4122800308de02cc1c481e7099a370a01ac055006a026c03382a505520cd4176865f000611bc0a884cb098e0e240724067806a019c05340e580b20282053c8ef0cb5026e02a87f2806b01543f9803480a3000c2378a1b055e015411787bf03820c0c0424035806a01540e081c311de073c0288334806b026c01a824d055201541528335039e029c2948ae302cd029e1548055054a0cd4176800308de054411980a7014203dc1c440a7880a110c136409b80aa019c15282a90135019e0e1824f0b3a08d40338055054a06e419a821902bd019e15482fd058500d602a8035039e074c19a82a901ca014617e824d045d00d609f803500aa0bb419a82a9105900d6001846f00aa054401a8067014216a420280590166116c290805107d2029c49683ab005214dc02a8ada814f015409181a7049a0a840a282a90d4e0864403405180ce02cc0a88003014201440918021049a0a840318145014e1a9a028c1510a3a01446b840b3800611bc0a880a10b5225ea028c1511ad6326c32180508143359c6b884751a1d019e001846f00aa05441c4890703822bdc57181bf05520cd410d821d034e0ec426681e700b2019c0508d7f194a35943fd8ad1081a1fbc2b4887e8143054423a8d1315a63212033c1511ae635dc5698c9c80b316a42014035800611bc02a81511b06345423a8d751ada001e2d485ee800701540a8803501420abc15282a90562016409b80b30396019c4a28117000603d40038335039e03ac0898ca11af6358c1c8888304520792089c13701420aa41528055000e026e19a81cf013503ae09b80a105520a9402a8007066a073c158803501d6026e571815e800f028415882a5006a2c2c09b824500aa00d405082af0562016405980f5022e000c1528067128a072c0a88007013605140dc828702be06ac6bd40f583961e644de8790813709141378151000e16a40c18145033a0a1c1458a59013610e46bd86d71ac5026e4648835112a22344668869118a212c33c814105e6081c0dd4007893e12f46e1400381420ac415280350b5603ac1578067128a016405981cb000e000c04d888300a2190c07a819f03c903d601a80a1055e0ac402c80b3039604dc02a8151072235c45778d6480a320fc46480511111026e0038003026e00d405082af0562016405981cb054a16ac0758067128a0aa402a81cf066a091407a89bd02061e440a2809b0516227446c85b111e503d609b80a105520a9402a81cf066a001c0018035055e0ac402c80b3039616ac0758067128a2bbc04d80f507c602c204dc24502a2026c1c888950b5e23140128297017503d641f88c9009a207a003c137006a028415782b101660a942d580eb00ce2514154829900aa001c0a8852516fa2e046428ca5193e18bc32187d30f9220fc3708deb01ea06ac0e281b9039e15c4448833505de082c1378245113a0b0434d871b03c201ac0398113103d06ae01a80a1055e0ac402c80b30396220c2be81be80cf00d405082af0562016405981cb026e01540ea802100ce130c24f85a9049a) (ReplayFast.packedGroup 6 0x166c5004297852e11b2169c4c507ca03aa140c2cb05ee033208fc029005e061c51880a7023e0bf414042cd805e26142df80eb08822afa163c41501d50b0e1fe85da85830ef40754291804e108414842bd8ec213e415787bf048e0aee0e082fd01090ae649d891509ce03aa15bc1791bca034a153c3dd06fa0d5a05bc401016e10120a4c52f06ae0e8c0a4429f86460a34045429185221002089c195086900060008112852300043a7428180021a1201ac001006909e6000874c82d300040b440b3800202ca13bc0010ea509ce000837a819f0004067426780020c2211ec0010b2108b60008634842300041df420d80021972105c00109f9078e000837083b3000426f41b9800210920d4c00115b9069e00087f2830b00040ec418380022b0a0b0c001062d053600088028297000418a4085800202120a4c0010e59051e000848882370004255411180021c1a077c001035103ae0008520819b000419a40cb80020dac2738915080217cc23d40c98aba190c0e5878f0efa16d4315862c811f0004046838707160d143a9836480b3000404680591bf902361cc838680b31d4c1c5403d8a6e1d02000c727000100463c881b68003044400080110a361434195832f063e016422480c904da06b4047803d01190326286851b002201642248001065e00bc4b481f90949023e286851b08920004195832f063e09b40d6808f007b03242978377129e00f42ac800d0b3a08742e58232819306145b78b6703262da2047c14702960332046c08d019603245f3408d828e052c4ad80c514a90046000823d002100c60e387d8802300442d180010a3e00c44a4867107862bb2018c0110a1a145424e8266802337c4000823d00020044046800d0292052c15b834f0179004602c820b011a00b42868515094200c414c801103050236337800080cb19c42b1817b0b05016611e800080230164008850d0a2a00040a4814d0d4a023411e849d0062019454885c3069e08b4295408d800208f410640598222016400c801516c101661958327065e0c7c5bd801316cd00f628d850d06560cbc30d84490ab227e40d6400181de0164000803d0a36143428f85150762007c075400180b2069c2568059034e00044878ba28003046c5c180ef011e17f40008bfd02c22ef40938059180214340a6814702920c9c28a831f125a2f5404688530fee0e0c249884d180a197c03b885b1086190c0dc8c031092166c312885f02e605fc3398a470d761744200408d82362e0c077808f0bfa07140008bfd02c22ef4023806b011a09cc0f18299047205ca047c11b003e2e0a046c00117fa01640468ba3011e2ef40b081a6811f037c02c8127034e30040358011000a00045fe814d028e05241938515029602f42118c030cc22dac019808f121a124c3218c048237145428f851900b1000628a851f00b2146400080ef834e0162000cb8316d6243c00083390a3614340a3851f0236023e5d18031053205340a38bbd04e6049c019890a800300040a68149125a2f5400a8b6a800305340a4892d00b20e0c0a6814700022e8c359808f04ee077c01581c5127d000660080010672016c0778bbd09323014102c55d035503be19c800100161d945ea8149029606ec14c81c1038a078c11c896b017d01960a6814900c10166077828100b2019413c8b8680cb01641408065040a007414f420580ca0a0402c8205071211bc19b829103760f245ba40658502081406f838908de0adc2d48337052205340a48065125a084400881bb054e003400881c50002078c0eb82390dda08d40ab81b9031a1acc5b187cf030e2e7a102c68d11fd0166346872700b201145e040598d1a1c9c5e082810d1a1c9c286851509420ae400d8c190576302402c8407040a304215dc147029611d41208a99018e26ea15cc3911821060e5e08ba71812060c60c42b78a1a145436a42b5886e0902153c90f17350a7e0888b7885230a640888913064e0cbc50340f1824e03c40e942818d1a2fda13cc01f042305340a4821084ef05340a3808f001a17f212ec01903c50846030803d0bf9058624a821081df03bc12e82b1020e07e418f816084eb1bd43e74273977a06ec5d140ef8af214341958515063e1c9c2d382b1006209c4136870d0ce2127431c80ef0a2509c62d382b1046d09ae158817e81d30ce4074406980d205da133c2b1006102ee02380ba84c7011c23a824084b700341ac418584b606145f7425b832206545ef424186720902122c01d02b1090610b83fa847b05240a58421152908ee1a8840282eb020c37e817484630a64317420984120562110c045017508761bb8c98842f002c3b242138f421e0c0e54211828e0524080420d8a1a051c0a48515020203fc159849a84170ce4604420980b61bd2001c0030cfd02ee00180ba840f000c34b40e9800603a2102c0030ab507de00183d883eb000c35441ef8006112a0f6c0030cd107ae001865283cb000c21441e3800636c20f0c00304ed0776001873483b7000c34541d780061a1a0e9c0030d1d073600187248397000c6df41c9800607320d5c0030a4d0666001878480b7000c34c400b8006002a01ec33b0a3e14543c68327065e07740d5847700020cec28f85150f1a07141c6805b001e00bc016803d03321c9c5b241998006003c0178337002e06646d987cf0e4e2eea0ccc727176d))) (q (ReplayFast.packedGroup 6 0x82c184830507860e1c25f838d045a0f1427284e9091e0d942c4836d03c6077c18e8df114861d0c6d7838912b226440f58d10871333dc0f58d2e863b33240f58d0a861714c4341430587860e1c25f820b011e0c0424f841b05f90c0627483c685fb023c1e1827307ce08f2147c32d0f820a3a169c50709ca0e041b24273811e0f0c2c2858106020b8212bc48708ed091e2748aec83fb07f4105c3c3070e023c1e1820b06ca0f941c5848704e60b4c12b823d847a2bb2105c08f07861114220843b071610a41f382fc83fb0f0c1c5868d011e0f0c25f820b091e07f4046825b029603ac5768365087e08f617086730b0a0c744d041fd8d1a082c0fe812501ff123c25f808f078611fc6f887bf055e0b8407f8581022a0f9c1d841fd98d6123c1e282af19c60e340e081c3038a077c0fe813b01fe045465480430616026428186b484170f0c34684bf047a11bc04783c50c96179424f83650a1213a42c083c704b6078c2a88d1b19c60ec46c88d5d18d6049c1d785d71a7e00540c8884114b6297431281ba821f09844d6899f0bd5023e1e18387021e091c1e184fb021e079c106820b001e023c05e873d0c9e0c12184c01d002e315a179c19107b10a3e0ca8544848b10340b8420b8786043c0f384fb041a023c1c5848305e5079e14784a282470644122410f841a048c047810f0185023e1e1808e824708341e18123011f26d4105838b011e0e1c0f3848d085e0e24224896d0611083600681d882470f0c27d80c1018611841068123128a13341c24301878613a41c5425b87860ddc297830104b6258a180c3c300b100ae015837707310ba627083b4855b169c156817f02e60c0417489a8894b0ce46c2447f810a0c5424f42378a522bc43ac8236827b14a40f7813d03750d0e29482a506850ae601782b888871d0c3a58daf0dee14a421ac1930faa273c12242e58ef21bb41b78197088610d2168c33703920734376869d048a05dc11c825902890b1e243847f058e2a3a125c40d086e085a090c24b083a0482145c529080614b411a82d1029d07ce0c9826109a5061e523828a826f033409f81f3030e0b9409b428b95e60daa065c4450195090e14c824282c71bd43808500810b14a43268084829f16a4200814502c60a2c2f8814e893b008c1d1835489330a1c1468144835b0a1c0d640ab87d202aa24ac0470619124e2948289051e08ca245c5350fa1021e0438130868706f40888234866714e433885330a5e0c241a185110a120e1c2b08529093a0acc31c87cb066512262d885e885bb0dd421d836884bb011412e411785ba045a23dcd3d0a6a362a12ec1c704b903ee07d80c288ef11fc075447187321ba2236c01509ad06b610c817b03590ca60688de502f10ae625e8a4f0571057e0128531049a0ca425c816702be05b2233c197002a0562094c5c9025103c602380f087130f0c1c441818a6a06020f0c33703c10ae601782b8805700ac25742a3851a0a8a02fc01f00bd115620f861681db094407644538a5a17620afc28702bd0e661e789f685a30b441cc43218b420c82169c46305a5112e00e86068887005422a41e1802e07820f1c37903c5085e19c8216887b07fc04a443989da13bc2c0442b887e03aa17cc01508a104e60a3897481fb13ac17c80fd02710a8e10f82a2885312fc27280ea884f0f64636819318b91096222836485e30edc167c48b01d502ce13580b30a25021615787bf010a070207dc2f108010156128805505ae108c36280bf0a9e03ec26182ce879b00b41e643df8266254c1ef81688837168c15e43c78a120f1a1fbc2af045d0f8e017818680bf045402f42a786ee0a9a171c2eb004e0d54265898905c624aa1edc6770e150f1e1e38aec835f089c0d743d998a635040ca8d3087a733140c88c34873318cc5854149804605221c1c39901d50a060c984d283170ce40e44143828a050c0bf408d87720232065c5290195050e0a1818b165e0a02165c2cb005e38ac0a18382879314c4012814c877f04544a840fb87fa03ec05f43b7880a100c1c8c441083203aa1c4c36505a60e1a1c1cb2f01990dfe24986c48587166c31982c286fb1694148c53305210dee014821c83db006c0f642a78a5e0da41b382a70a5e0c7a1b8c4bd01d50c46297831086bf16a4148423b8a66107c2cd835304760d6219ac359065f14a420042c187960b02195c4370d96259a044c3e3011105561288154865309344fa43278d9e1ee217fc2f505fe03fa100c2010fc60c040c542b784c20ada070c26501c10c562d3831486430034222840508020dac48a84e7097a293c07541db8672076a18fc4ed04f10c5e298852a829b0bd40b6816b050e053210bc21707ed0c561588243846a090c11b4311929e258c1bb82bb89da041212bc5a10806100423f843d01d5022604485c084870a1415d81c281530894054418184ae090c2cb81810bb50c2633886fa860b00d40df4105804e0d5c1ac83dd02d102b611280ac8203040455781048607007c08a89211b722abc08042fd8b0a0b842c04087801a021a065c0cb08090bde21189b085e726fc05e42f18c7602f2043c115010d0ba6294822b0b9d021611a87b30109086e10d8b1685cb089c14380cc85c70b74061415d82ba196a170c3050ce50b7e20c81330a5225ea16cc3530a52100a0afc2f502990006000815e85af) (q (ReplayFast.packedGroup 6 0x205c015823d0f2100ae19c8caf18e60cdc252818d000a352c0d8806f0dde1ab401f802b0145004619c8337094a01b46cc8d931b2a012c6cd8d971632190c30188f50cb2131c32d84cb064a0c8c00840bf867201b46cc8d93066e12946ca804b1b3602fc6cb8b190c86180c47a8659098e196c3068323018902fe19b82eb094901b619c806d1b260cdc252818d18e60bac19b84a50a660ce4223804b06da0dcc0dc82030266023e2cb84cb0ba6176c30082390a8e1e5437b84670302352a036c339087e111c6ca804b1b36365c32184b300da023c0178363005a06d467483250432089432d8893104201dc469408f8096111c21f84b300da0cdc252898d011e01944cc81ae811f0ce419b84a5131a080c21f84b31b2a012c6cd8d970c86023c47688f50996196c46382db0ad6221a047c339066e12944c682030096111c21f84b300da36546cd8d970c86364c6058c070c12023c06e835d02d2129c08884cb0cb61e4405f4111866e0ce447888db11a6227c2c682a3111610442b5876711961cec0d484d511d1037619c8337094a26346ca804b1b36365c3218d9306ce058406288f10a7a22f2062c65b017f0c940db408f8672080c6ca804b1b36190c11c85b1011e02fc29e88f1098e235205fc8bd098e22ca047c203088e0cdc25280dd02d202fc26788da80db0ce46ca8d9b1b2e190c19b84a506360c8c1438293051a196c4548829113e23d406285b110b6236c09d802d131a05a2025c13f01ce023c0a08337094a00bc4c6804b00cb1b94574822707c5012e19b80e7027e12940138141011e00bc100898d0672364c6ca804b1b2e10e40b4806d02520d74082835505c6019422f8b1908520622032c33902fe01946cc860311ea08342b48111110d04a648b808e80db04fc19c80e70282364c0258d97025201b46cc8b19029d04a619b80e7027e1294047802f131a10e40b488d50282012c19c8d9706ba041417188f10b5a16cc47681291131066e19b84a50046028a0a0c08f005e0cdc073813f06221292047c33701ce04fc25289570672039c09f81411b320cdc252804b1b2e10c404783391b26359c2ab8d4a8283050409f833901ce359c19b84a50b3e384c4a485371b26352c0cd81df071e152c15881bc833700142af81c50741050609f80e7009605042cf8337094a384c4a483bd0a6e0cca0a0c5170a12112409fc04b0b4a10ec22084450a56050409f80ea82ff05fc47688bb0a8221d20bfc17f10ce14f4439417f8a8614fc45c413f877a0ab4158817f02e6066c09f8285005e03344c68985127a14e2115c37306b20d4c00683dd12c9083646b889b0b6623d2101c4470855053e30188ec81e703cc061404b92da096c19b804b0d26361a025c5990096096c12284450cc60cdc21886930a5636340a7802f0406013467085eb0f6e1b34069812705ee34620a7c5ab066e14cc23d8d8d1ab6064c08740e786720762025c24506fe09142cc8e0f009626c424b85cd0c6d012e707852d0a6a0cdc0a78d19009600bc01681b1041a2a2c0738ce0809704c4025414f86fa0912025c2450b320a4419b825b048a11142cc85ab12da361c36283fd009618e4137847b029e0cdc6c68005047208ac16581f31ab509be1fe85990cea0b0a025c24504b61b1421d8147092e195c4a283ab066e329c6c483bd0ee616242c08d3d13060fbc0e3804b0ff9096e1bf82458066079e19b8693094906ee0028523038e064c228414b873a0e0a0a0c5a5090225ea07fc3371b160db46c6837907da361c23486030f42027440e87ad006e13fa026c337094a096413081431ab5012e07f804b009a21f207fc837009e20ba051c339195e31cc04c8ce8813f0b7c075409d81a20c9c2f4408f8a6e15da028c4010572101201ac395088a0ae4200403380660f0c1c58035060203fa01ac3c3071600cc07f83c307160e1c25f84e506ca078c274858903be0db4019833b0a120ec4185826703b2041c6f88035003a005c6288c5b048a316201ac03303b20f0c1c3838d071611bc01a840d04ce0cfc3a1874b0e8e36bc37b8dcd07f610dc6c08d570a0231fa01ac3f91b9e0cf2019c14b03b20fc419c808f07860f1413383870716028c325838d08de179428484d109d20d940f385890b0228140ef821b0b162ba42a483af0a9a0c2c01a803319ce334c67283d30e4500ce0238032806b34846868c451a3a341c2ae894680670c2c12d8035048200540198d07024e242201ac30b03be0ce4219843700a20a640e0880f038a00d4137809d1a4235946a4849504e9027604f81270139027e6868d1d1a0e06442ae82f8813b0ce414d829d0376005400581db01e21d9435c8141163e01fc25a809d013e0f6c388867b155906ee6f88d4680a306ec0938050837737c468f405183760144019895484b73114638812704b610dc6f88c6e84b71d7c55086251545052e1e1838b070e123c242814b019e0ec41f3841b04e5083612d8426819f08341e1846b019d096e1ec82f3032e357a0f3c3c3060a096c1c38301073a052e1e1808d04b6052c0758365087e0bf205ec0c303ce02f2182c1d907e2023c1e183650c2a0e2c5658386845b09340b341d9878607641c541eb8aa21cda0ecc30507860e1c25f81fd067603fc28481d906160ec207fc3c3070e12fc105833b011e0f1424f87bf0baa03fa0ecc1d903fa) (ReplayFast.packedGroup 6 0xee01b802b007601b4024403b802200ea036c11107ca0d141ba82cf07fd00ee2d5802b01ce012c222803900760f941f38071163205fc062403b8b5600ac0738445007214441f283e707d2196445e8071104200ec0364039805601641bb8038809300ac0138421066900de015803700920f941bb805880930404073802b006e2a2c22284410022012c01c851107ce1284038823b163219640bf8ceb1a4a0314047403781ce00ac01b80dd084212fc2738396806f0d940158dfd07ca0d14073811107fe091c07c402b80560f7401b402b806e1b8c01b83dd005500de0738337067236141d5830f074d00ae07383ab00920cdc19c8d85088a36340088431020233841e883e507ce0fa456a8d5b04c200ac55a80ff00ee085401b884d00fa0ada01bc07300ea0ca443688b1006e115c13f812c80ef202c40287f90fee0f5c6f782e880570984451880100ee00aa080c3cf02021f5a088c4bf098a0ffa080c101005a258c4b280588203039c0168131075500ee01d887680fb01f403b87f681ff234442a80751031030614b80c081bb10841ff40db801202640ca817481b32064402853d1039030e006894e813b040409a408f824e216a02cc039068a0d2422e835d00b2110407f80ea80b300e41a2834708ba0db4008804b0672016422382030296132c6398d931b36365402f8877011e190c6cb405f832e06546a5811f1acd016601c835d03060e2c02c803906ba012c364823c80b300e41ae845d074a03ac2778aec8073004419c80c308b60d3c1a884c5063e00e406c839f07222b541018d931ace3664130805902fe1ddc45388a10a82219202cc473134100e606184c508b603ac277834f06a20c7c13b838d0022012c218839115aa01c410181510b1611c430080590672148c6cd8d951ace31cc6cc8261013a17a401c805f0f62188c1fa40d9818613141a78351063e09dc1c583ac818725bc07380c30c1a0e3456a80d911f21b2406d84030a520d9c006827881b70ce40028d4b1b2a364c6b38caf0376071c2c5855f03be161206cc0c315aa039c306804b067210c401183a506b2080c294853301b2100c6a58d931ace36646cb839b07750366272849b087610a2061c33903b20bac06c83391b2a012c6cd860d1a9613b40088d970c86030c075865908be0c1c43b88bd11ea150c6c940c3871a0ce40028523099a0e9465781c70aea08e401380c281b313b406d80d9124d036e276843b01d5036629481048073205401c88b680bf017c45f40bd887611040a580ad088210ec0a583b906ba0e4412b82d8815b023412b83848153216c311885e805701d415b401181ce003e02584310022003c0158441088a00b4054835d03d60374331858081530e64007402b802210ec008802b083202a406d802b002210641ae8111002200ac20c81330153004401584190a2214a41db84c301520d741a680bc815300ac0088529124e10644b0402b801e00ac00840698a5e0d7a015c441005a08444b280ea801f004421d8283001e02a405680110056110421d80a901d60cdc2228d8d001e329c1d58ce10096363c034836306ba0134094866518d2129c19b8bf517f20ce404c87f11012201406c83d50e7610743b38411101904a60158337002211146c6800f194e33846c4818d000a10c408785eb1ab61edc3d686b10dda01bc69e81a3034231a46c3806514a2026440c881d0a7a00fa034c0110056110421d80a901d6129c19b84451b1a003c65383ab19c2012c6c78bf517f20634002843101ba19940948ad51ab631a4130809900d21fc4404880b08ae0f540f441298862012c01580110882111406e866306c207ac2c040dd866e36340c6810f1ab600bc56a81eb009a1614170817b115502a60158337002211146c6800f194e0eac670804b1b1e36245fa8bf907a231a405480990fe2202406c8393077a202c0f4866509c2208c0fd87f680570044210802a80db012c63e8c770c8631ec58c806d18e900ae0088441087600ac1ae837301d60374088c34901ff133405e40dd80560044220843b06e603ac1ae81330a520d3420180d5898602f2069c5330b361a042608454805700440078027005503166d18d9d0c86367a015c60d19320d641aa81b10a52249c56a83dd0d85003e0088445001e00aa05fc35d0b0900ae008833718d202fc015400f80220314007802b88761104210830f093a03aa007c01f00560cdc6c380111b1a0634218800f005e06c46ad83bb0916362a062c0110056110421d804b066e10c41b0835d017e36341c0804d0a2203fc211801f0d8a191405e40bf86c23712036c60311e900ae19b8011088200ac6708d8d031a10c40368d5b04c226b438086cd01a2034c06a8127003e346416a83fd060501b618782cc80bf00e4411402b86ee0522008c339066e129400883770a5e36540258d9b073200ac2238149014602a4175802712a6365c10e84c50c861964410402b86720cdc252801106ee0e64674852f1b2a063429184311b3200ac2c585930dd201b44b18ad5001a359c1ab827904c226b41c686c90e021be43668deb01a615cc09381c500be348a036c337094a00441bb852f057500ae19b84a500220ddc2aa829505d6252a008c337094a0044216806d017e0d840f58011066e12941b9835d08ba0db4025802b087203aa015c337094a14cc19c8d950a0a)))) (q (q (ReplayFast.packedGroup 6 0x3462006c33701ce012c634802d19c2003400281c50056025c04c8063194d004619b80e70096008c0088d5b00b20dac1b48915151e06cc01b805080b3003c01185a9066e039c0258431088a363415b81250a56021468c812700b23382008c0110045001619b80e70096008c0028d5b005e004601c801115810016007833701ce012c02981790df21bb4011800500ba144c11c815b049a34f202ec05d00462a3c20385a9001e0cdc073804b00a605e437c877b0dda00146c7805f09f208e40ad8d3d049e36245728d8a80bf039c011805d03662a3c2d480b7137a142428384e9009616041b2852b0a920e0202ec00f066e039c0258023086211146c682b7024a16a429580851a32049c670802d00b30f3c21e4053866e039c025802300a6111402c4053866e039c025805300b309846c6405384b2039c01185a10bfe2a3c13581b30ec213a44de405189ce0dc2026c5f70ade17fa025c023005600f2011c04b07660ce4073804d19d20cdc252800f005631cc011801100a2014c1338d670362036c29b8683195d014606183188047039c19c8c7300960cdc252805100be014c011857d00e1014607383390096013419b84a5001e218c2be808903f201c43fc8d6700a6066c02c80a28097039c19c804d066e1294007802b000a31cc028800d005e0c646b38053032a0174288837302fa0d5c1b28d4b03623654299804b0abe21ac32c856d10ed0176073802b066e12940268051001a0c6402e81bf0a96161202ec00f01ce0ce40158337094a31cc0268051001a0c64029802f1ace0cb438086b1032a00140f880af00b2028c01f87f906da00441b2405981ce003c0158339000a018c0e281d50abe352a028c0e706720cdc2528c7319d2003c1b3836b131a258c008805315da017c431886d04361fe403a825f1081013619b80e70d82129201ec04d004e00f4210844106aa0d6c1b9835d0a520edc06a80ea809b009c210832f06b500e62d48050801f0cdc00780e7067236140ef803919c200b41e787e1079a02542c4804b03f500e600780e703be070c19b83391b0a16a429587bf056200e42228395151e02dc25e89bd06ca078c01dc50905a500e619b82b11b1e0a943df8d19067236142d4812700d62c84295803908de06cc22080f7046e02a201cc3371b1a0a6468c812706723614429819d0b1202dc2188363009a28a201bc46308ba2a3a007c1df00560ce401180370072014c01d837502fa016407389f91a96003c1cd83990b0605fc437829704be20940638840807700e401b81df00460174032803b069a077c32a85848077077c01b802b00750196015805302fa27e40d8817f00ca0d5c006836880cb14a4299864100ce187a02ec1df007200dc05f805980220f8c025802300a6039c01583391b2a359c639819510e621ac2b3856b10ee218408582db06a614cc32d4053866e0ce40fe8d92807300ac01e803906e6014c294834d06961004201844101d6130c07d403b80761612029c421005604ca01cc02b007a00e41a98357001a26341c88368801f003c4fc81b0807300ac01e8039006e077c2948053001a0d5402c83bd0b09016620c839102720bc405b836480a714cc294802b007a00e401183690196012c008844116320f8c0bf8d691b4203144c6858304c20edc0758a47098222a201ec41506ea0d4c1aa800d0be500e604680ad04ae0f0404f4037806e077c01181df037e070c111854b0b2a14241f0858906ca109417d804b0ce500de0ef802300560ce40738d93007233a401b802f0dd231cc6b38195037e070c111854b0b2a14241f0817d155e06c403e886c80770f2c1ef4037931a0ce40ef80391b26152c4ce8065044e08a401e8d4b073611cc01b4039805a0f3c4b289970dc9008e0158337067214bc1bb835306ae05f4006802312c6253c527801100e20f8c0cf83e1072207f419c8c731a96359c1e78191006f028c3fc402b806e00ac01c83771bfa14bc1e58104806f00dc07383391b2600ac02983a500da00ec02c81b10a6e1a0a02cc03900b200aa01dc03701ce0ce401583a5007200ec6b3805993f224ec1e580ee8077039c19c8037005631cc02f887300b20404674800508e602bc01d80771a960204430855f00ba077c0398585038621041e580fd01390206239803701ce0ce40158d95004604040e28569118621dc08b81e702a501de29b85d680db014c02c84730dc9014e0738339006e31cc6c981010156028c01d8053044e268201dc0e7067200dc01d802a80a704040558039006e039c0518811005601b41a2880d089a0d241a3836d10320ce46578c731b2633a46058c07071a0cdc0048005031a00fc20986af0d62083c35b87970f26014c2a384b5058a01dc49d83b302360204041881509b20bbc07184790ee21dbc48f87690c16103a03bc18d006e039c19c836d18e604040518005007e1ac43808009071a32bc20981c50a16359a036c101015600dc07380a310320ce46c98039005627e440280d90a821fe40d882950a6e00a430681b504f6087c0b64059807201261ee86e28073039c19c803700560404008803907460f9c1f480711b2631cc051803b80be1fe201bc02b006e00ec1f2837700b201b201dc03b0056040407380490022111401c83a307ce0fa4038808f19de32d458c8076811f14cc20f822a80ef367c63c809901b1) (q (ReplayFast.packedGroup 6 0xbc100802a804700142ef80b300460322015c02f01c2014a011c5df01590036002802f01c2050c13480c4800b0014006808d017a0b1c0d9400d81660014048803c800b00cc0118cc70166003400280671aa5003605985a9000a02dc6a94005816600346998d3d0b52098429586490009008e0268ce1062a003466a802b096e008c0338cf0804709840118c368057003466a85a919d600ac6788445151e101c61b80830e2500ae0c98261096e00aa026c0b301a20134030807901220074008804700ce36ac6d2805b012901e60338d8c80c302cc2d48061057a01e2041c9cf023101e600e85a9002200ec0238d6f1b4201e402d86ed0e0210d2030c0b30b5202dc6c6404d81a202cc2d48083057a0074008804d003a004406a8d6b00fe018206ac04d1ae1020e0598d5b1b1e3624130855d004631a2026c07f01061d2c218804c81a715746b540d181660032026c5a9009901862ae807480930124030408780fe01d2024c4450091018608a808705ce018421281d1162d032e11c85b68013169418b80088193003c2d4824d0542009411982f504da0c8c24c849302ca009412682bd03aa022a063c0a9068100266ee85a5088a002205bc2bd0075019e22285a91be20af405b8066809b02dc02640058b520af400882430009019e1ca85a1088a100425e80668093044402483a6818b0bb40668249054a05ca029c93900a50136547866d06c900ee026803a81630a4c14f4097802e2b62049c5a3012501ae2948096801b16a4017800d028601ac29540918b520af202bc5090c0900b66dc83cf073207fc0168585012206fc1f58057016102be15987af12422c5424885d480cf078c21240098802019c004406f815e01ba061c1df0de10306023866a817f101c1f980f2815f016c37a408384c2020a056c02f0e422b0409781f913f207ac0c3858280d709a4132802f03f22b041a1813680a31eac035404d80a211142d08395080210544de84e9009902ae239818f0c9a0332054cdb700e100ee22285a1072a02dc200803b13790016002813c8147001424a409f800a082204ec00504b902660028212812f00140644095800a0812047c00501e1000e0028002811300141034083800a07ba040c005097501fe00281e480fb00141864079800a075a03bc00503a501d600281cc80e700140e54071800a0722036c005035501ae002819880b7001402d400b800a002a034c00503b9019e2e382c8807b16a401e84210eae249c5478441094101960c686de80c700140e686f703220054011805f939e056202ec005089d0146028864680b3064c0154023832200aa008c2670022008c3aa8d090046343c623801500b2349402e8d0f1a4e157434a8d2c80bb00140c881cd00561bdc12c84670472059a02cc0110a5e37c40114039880e1a22011cd2b007201646948c471a1e008c02e8d25032a1b4a02ec011005214dc687802306f60a9c203802d02e20cac660843700f2085c34180131911016601a8010807300446238d09002a343c0c880231a5600d4694843704c226b426987010dfe1d8c3c18489135d00d601380ed04a210b4060402b800a0cc2008c0111a32311c6878023005634a420680351a1200e412c871302be349201ccc47006a08b468440358046103401c8259000a064400b81770d3e1c046d7810d033200d44f84039804610342d181670472048c37a86f30ec61e3c2dc8601139217ea015c0111a32012c2d585df188e005c68780231a12055412c86a11a4a0dbc389870f0502274420482bf04fa183c1d4823e8023311c6878d2b1a3200e4684802300b234a420681131a4a14c4130802b0a56169c008402b800a01646948023081a044c69280391a1206646d7802b02ed016601c8d09009700940004039800a06440118017086e09844d6810f08da1a7c3808daf057e1b343b1819912ce03444d787a907f6138c06b840b047e18a423e400f804a003a01ac5651a4d008e691804b004600e2008c0111a59008e02580351a32008c6928d23086211140288d29000a34ac01782dd0b52050c12c82131a4e26342ae83b7028e34b202ac5370d55012e6878d23006a34640118703088a34ac2188d25009601462228441087614cc20f80d3045603aa01ac0510dce00d2029c93d019901460118d231a1e0144029400f849a003a029cd25151e06cc20384bd188e0dbc0958743082e36bc3c082c1051d01466878d23088a34ac21880231a4a00d4245804b9a520eec0ca8c46806b348c2d48d09004634940258039005e00d421881431a5609640288d290f421eb41728c4680a300bc0a1803901ea0152025cd230b52008c6928d0f0a56110c0258d2900a21004203812b188d014621884450aae34aa025cd2300463494687804b1a56111416b404b832616a400e81f304c226b411c82d10e1e1c04086852b0516349c2038a2e8047348c01180691a31008e69180231a1e00bc0a1826504d200e422085bf034a261406680eb01ea0482011c0231a12348c01bc5a9062d00ae0c684b88047348c2d480231a5611141ca8401097a105c160842503c637c2011c261188e064423682d10472349c2ae85131a5900462ae8d26801f05140a68172801b168401a40098ce20b24232804c800b00140e2833701ce012c0078009002200b40178ce11ab6014c0bc87010d7a003403f812709ee) (ReplayFast.packedGroup 5 0x58c01d8022801f0144002800d005a003c25b405180ae00cc0284057862a00cc63e405581a635c2026c001003e0454022c055009a0c0a01ec0011acd00ee021807c80731bb400cc19300be0162002c025049a00140d380390a5208d411982a501160a2400c4039804a093400281a704aa00e400c4005800a0754294811c803300640454039804a094c058816a805f09340128115077e124c05a4019862602d2004c3150011005601680168013000401e80330011003e0518162801300d40048d9b007200ba001c003186d002600c802f008a00240b781b100ae040c0168057002211d40c98027001e00dc0ae8afd0076005463b864318f100ee01d84b1008e03a4678400f801e030401d40578326106c02b8c790da631ea01dc4750326016c03b800b0482027c37a87010dba1d9411c815713a62c7c06180be80330024022802f005a33ac00c8da118ea005402b801108ea011c15a4019805a33ac0138037083632c400880191b3a11d401d809d011e101c08440459b5200bc0048da30326018401b841b1972004400c8da7008a01ba030c6d31b55002601780091b3600e66398d950aba0172004c02f001214bc6f8802700c215746d2803918ed01866d58c7d0073087401c816280af1efc15781df038207144bc40098a5e37c402e852f18f60ddc004402f805e00f629b8255004e09340b681cf034e029c00280b1019a0aa42fa822e805f1b0400b400f807a003a00bc0170066331a00bc001002e00ba02ac50500ad00be0198d4a802f099c00b80331a65005e00b80550066005c0308d3d0c9200cc0178011001a021a030c035002d014e00f8115077e0a2405a4017862a005a01bc0531be1005e03080331aa2355469e840d18aa005c01d8011010a00346a78073018e00dc321878f06da35344d185b5047218041fb8559035a1efa030c001006635546a8800d1a9e01d4039869d0efa01940ef8c55065a35342978df100c101963df81c301ca08c2030c9591aa5015615880a480a7024c05540518aba31da026c49b0a2212fc3c34003800630ba007c00f18a901260548096807b006400a8c2e807701fc22c403786de031a017c59d0579003e0098c8e801b35542ae8d4e801310dc03a869d04c226b40328050800f011400840058042374a000c02d0416001c0008004800f001c0024001801a00246798005088a0c841ca800f151e0004237840719de01ac676400d801a0322004c00500aa001401b80088057011c0084009816600240b780050b520af401d80c8804732e42ae8cb28013008c00482671ade35ac01d8d5b0b4211142008407064207b40248c9a8013008c00280091ade))) (q (q (ReplayFast.packedGroup 4 0x14c11940298026356c1268d3304721034013801d0496106c6b740218026356c2d18d6f0b3a35b40108d33003a00a412540318062169c6b840318c4200341f880df014216740098d6d03ea356a014c02f067600a2017cc9b008600ba013c33b0052009c04d844a80531bac02a80470051009e64d81c71ad5001e1198235000e014c37580268017317c00e8035006201f40ed800b0dea1ab43a58251006e101c2298d6906de065c19f87d9007e013c0208553193500de62f812b020e35a201ac01d1ade10dc0528315055e35c40088263005d00c60528037000f0abc0038c9a8057003403a402780560152009c03d1ad6003401a8d6d002635bc01380730f1e01b43b18d6907e210dc04c83fb04b209c46b880a10c86032c1fb4027801a004c6b7802700a20872009c0011ace168c4a48d6b006e35a40098c5e805f00b402a400f80aa010c0074029802202bc026402180420454126802f02d60efc0b68293030a0aac17f822e8027003464d8013031601a43768029006234ca014cc5f1936010c02a80491ab600a46dc4049801a0cec04d804880af0034038405580663352028c40703ed00ee006806c8073003402e4023801a001400b806300e200e461d400f80d200360198315001a099c02a400d805a12dc0288005001200340078011009a) (ReplayFast.packedGroup 3 0x1bb40028017001a00ec01180bb189500660008c72802b001400c80148013002400540198072002e133800a802710346264007802600240678267000d004e0678001022a007c37580af008900360068018801f0034040400b8066001e01e80070026356a003c007001e002c6994007800e35b2007c00f009635b2007c03d000f004c6ad840d003634cc012824d001e00440188007046608d41e48d6903c2317a00dc01b0bbe009a00dc0131ab6103400d801d049635ba00dc0131ab6006c017803100420042013c00d0026356c2068d6f0b46199c00dc0270472001a007c0131ab600a401a8c9b003636e400740358042)) (q (ReplayFast.packedGroup 2 0xc624807f1871001e0068003800e00b401d8033000a005c00e8002801b002c002802d002e007400785a3001a006c00880b91c22004a00dc00b005a001400b801d001e168c006803b017608846168df11c2201ea007c00b000a00b400b803b0056007400d800f01d2310200dc00b18620224627400d80ae) (ReplayFast.packedGroup 1 0x5802d000a005c01c8033001231a400a800700020f1400c40018002001c002802b0612))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24538 : (runProg 6 (evenMask 217) (s24538,get4 s24538 0) p24538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h37 h50 h51 h57 h68 h69 h74 h75 h85 h89 h99 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u119 (R u113 (R u99 Z2613 99) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s24538 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4003,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u119 Z1192 119),Z5082,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6550 u118 118),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3052⟩,⟨⟨(R Z322 u3 3),Z4349,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1431 32),Z5263,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2327,(R Z6893 u37 37),Z2327,Z2327⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4763,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1605 96),Z5454,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2466 48),Z7171,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3505⟩,⟨⟨Z979,Z4978,Z979,Z979⟩,⟨(R Z1870 u68 68),Z6051,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7630,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4043,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1241 96),Z5143,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2171 74),Z6642,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3105⟩,⟨⟨Z377,Z4475,Z377,Z377⟩,⟨(R (R Z1488 u21 21) u25 25),Z5301,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2345,Z6968,Z2345,Z2345⟩,Z3333⟩,⟨⟨(R u74 Z716 74),Z4907,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1647 96),Z5588,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2487 112),Z7452,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3563⟩,⟨⟨Z1017,Z5004,Z1017,Z1017⟩,⟨Z1959,Z6119,Z1959,Z1959⟩,⟨(R u113 Z2933 113),(R Z7806 u37 37),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3829⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4191,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R (R Z1331 u10 10) u25 25),Z5186,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u99 Z2226 99),(R Z6746 u68 68),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3158⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4601,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1531 32),Z5344,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2377 112),(R Z7074 u37 37),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4932,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1736 u50 50),Z5720,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2647,Z7525,Z2647,Z2647⟩,Z3632⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5031,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u99 Z2014 99),(R Z6318 u37 37),(R u99 Z2014 99),(R u99 Z2014 99)⟩,Z2979,Z3861⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4255,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u11 Z1380 11),Z5212,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u112 Z2275 112),(R Z6811 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3210 u118 118)⟩,⟨⟨Z621,Z4689,Z621,Z621⟩,⟨(R u32 Z1573 32),Z5368,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2410 48),(R Z7129 u37 37),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3447⟩,⟨⟨Z924,Z4950,Z924,Z924⟩,⟨(R u99 Z1800 99),(R Z5954 u68 68),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2742,(R Z7592 u118 118),Z2742,Z2742⟩,Z3703⟩,⟨⟨(R Z1169 u21 21),Z5063,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u112 Z2064 112),(R Z6382 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3005,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4015,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1209 32),Z5092,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2138,(R Z6602 u37 37),Z2138,Z2138⟩,Z3066⟩,⟨⟨Z336,Z4361,Z336,Z336⟩,⟨(R u96 Z1445 96),Z5267,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2333,(R Z6938 u37 37),Z2333,Z2333⟩,Z3318⟩,⟨⟨Z671,Z4778,Z671,Z671⟩,⟨(R u32 Z1627 32),Z5470,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2474 112),(R Z7403 u37 37),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3514⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z4985,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6072 u37 37),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z7743 u37 37) u118 118),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4115,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1247 96),Z5147,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2179,(R Z6682 u118 118),Z2179,Z2179⟩,Z3119⟩,⟨⟨(R Z400 u68 68),Z4507,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5305,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2349 48),Z6994,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3341⟩,⟨⟨(R u11 Z736 11),Z4916,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u96 Z1652 96),Z5612,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2508 113),(R Z7465 u37 37),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3575⟩,⟨⟨Z1028,Z5013,Z1028,Z1028⟩,⟨Z1972,(R Z6140 u37 37),Z1972,Z1972⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7816 u37 37),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩,Z3842⟩⟩,⟨⟨⟨Z247,Z4211,Z247,Z247⟩,⟨(R u89 Z1338 89),Z5196,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2238 u75 75),(R Z6786 u68 68),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3166⟩,⟨⟨(R u11 Z522 11),Z4613,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u32 Z1535 32),Z5349,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2387 112),Z7088,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3425⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4936,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1751,Z5743,Z1751,Z1751⟩,⟨Z2666,Z7530,Z2666,Z2666⟩,Z3639⟩,⟨⟨(R Z1116 u21 21),Z5036,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u119 Z2019 119),Z6338,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2987,Z3865⟩⟩,⟨⟨⟨Z299,Z4277,Z299,Z299⟩,⟨(R u89 Z1397 89),Z5230,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2285 112),(R (R Z6840 u37 37) u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3233 u55 55)⟩,⟨⟨Z633,Z4703,Z633,Z633⟩,⟨(R u32 Z1577 32),Z5376,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2430 112),(R Z7145 u37 37),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3455⟩,⟨⟨(R Z932 u81 81),Z4958,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u115 115),(R Z5978 u68 68),(R (R u99 (R Z1815 u97 97) 99) u115 115),(R (R u99 (R Z1815 u97 97) 99) u115 115)⟩,⟨Z2749,(R Z7606 u37 37),Z2749,Z2749⟩,Z3710⟩,⟨⟨(R Z1173 u55 55),Z5068,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2071 112),Z6410,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3023 u51 51) u57 57),Z3884⟩⟩⟩,⟨⟨⟨⟨Z35,Z4027,Z35,Z35⟩,⟨(R u32 Z1218 32),Z5116,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2158 u10 10),(R (R Z6610 u37 37) u118 118),(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3077⟩,⟨⟨(R Z349 u69 69),Z4413,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1452 96),Z5271,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2337,Z6953,Z2337,Z2337⟩,Z3322⟩,⟨⟨(R Z694 u10 10),Z4797,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1632 32),Z5540,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2478 112),Z7416,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3531⟩,⟨⟨Z992,Z4994,Z992,Z992⟩,⟨Z1943,Z6090,Z1943,Z1943⟩,⟨(R Z2865 u55 55),Z7753,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3794⟩⟩,⟨⟨⟨Z152,Z4137,Z152,Z152⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5156,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2189,(R Z6733 u68 68),Z2189,Z2189⟩,(R Z3131 u57 57)⟩,⟨⟨(R Z405 u68 68),Z4559,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5319,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u48 Z2359 48),(R Z7010 u37 37),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3357⟩,⟨⟨Z766,Z4924,Z766,Z766⟩,⟨(R u96 Z1656 96),Z5666,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2552 113),Z7491,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩,⟨⟨(R Z1038 u68 68),Z5017,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1976 u118 118),Z6158,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2962,Z3853⟩⟩,⟨⟨⟨Z267,Z4233,Z267,Z267⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5200,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u48 Z2249 48),(R Z6793 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3181⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z4635,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u96 Z1549 96),Z5356,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2401,Z7094,Z2401,Z2401⟩,Z3434⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4940,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,Z5771,Z1756,Z1756⟩,⟨Z2673,(R Z7543 u37 37),Z2673,Z2673⟩,Z3675⟩,⟨⟨(R u85 Z1124 85),Z5049,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2030,Z6350,Z2030,Z2030⟩,Z2992,Z3870⟩⟩,⟨⟨⟨Z304,Z4293,Z304,Z304⟩,⟨(R u32 Z1414 32),Z5247,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2305,(R Z6847 u68 68),Z2305,Z2305⟩,(R u119 Z3248 119)⟩,⟨⟨(R Z640 u9 9),Z4715,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1581 32),Z5390,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2434 112),(R Z7150 u37 37),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3491⟩,⟨⟨(R Z957 u3 3),Z4969,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R Z1843 u35 35),(R (R Z6010 u68 68) u118 118),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R Z2756 u50 50),(R Z7611 u37 37),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3741⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z5072,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z2083,(R Z6430 u118 118),Z2083,Z2083⟩,Z3035,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4035,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1232 96),Z5133,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2167,(R Z6626 u37 37),Z2167,Z2167⟩,Z3100⟩,⟨⟨Z354,Z4455,Z354,Z354⟩,⟨Z1466,Z5280,Z1466,Z1466⟩,⟨Z2341,Z6961,Z2341,Z2341⟩,Z3326⟩,⟨⟨(R u74 Z704 74),Z4849,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1643 96),Z5544,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2482 112),(R Z7445 u37 37),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3539⟩,⟨⟨Z1010,Z4999,Z1010,Z1010⟩,⟨Z1951,Z6113,Z1951,Z1951⟩,⟨(R u113 Z2924 113),(R Z7801 u37 37),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3813⟩⟩,⟨⟨⟨Z159,Z4169,Z159,Z159⟩,⟨Z1307,Z5178,Z1307,Z1307⟩,⟨(R u11 Z2208 11),(R Z6741 u68 68),(R u11 Z2208 11),(R u11 Z2208 11)⟩,(R Z3153 u117 117)⟩,⟨⟨(R u74 Z505 74),Z4575,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1521 32),Z5332,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2363 48),(R Z7015 u37 37),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3384⟩,⟨⟨Z774,Z4928,Z774,Z774⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5711,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2574 u118 118),Z7499,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3617⟩,⟨⟨(R u85 Z1070 85),Z5021,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u99 Z2004 99),Z6296,(R u99 Z2004 99),(R u99 Z2004 99)⟩,(R (R Z2970 u50 50) u57 57),Z3857⟩⟩,⟨⟨⟨Z289,Z4245,Z289,Z289⟩,⟨Z1360,Z5205,Z1360,Z1360⟩,⟨(R u48 Z2261 48),(R Z6803 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3205 u118 118)⟩,⟨⟨(R u11 Z574 11),Z4665,(R u11 Z574 11),(R u11 Z574 11)⟩,⟨(R u96 Z1559 96),Z5363,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R Z7102 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3441⟩,⟨⟨(R Z907 u50 50),Z4945,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R Z1762 u97 97),Z5809,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2678 u115 115),Z7566,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3686⟩,⟨⟨Z1133,Z5059,Z1133,Z1133⟩,⟨(R u48 Z2048 48),(R Z6370 u37 37),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2996,Z3875⟩⟩,⟨⟨⟨Z314,Z4317,Z314,Z314⟩,⟨(R u32 Z1424 32),Z5259,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2317 u37 37),(R (R Z6860 u37 37) u68 68),(R Z2317 u37 37),(R Z2317 u37 37)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z648,Z4741,Z648,Z648⟩,⟨(R u96 Z1601 96),Z5403,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2457 48),Z7157,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3498⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4973,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u99 Z1850 99),Z6046,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u119 Z2821 119),(R Z7618 u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3760⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),Z5076,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6539 u37 37),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R Z3047 u115 115),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4005,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u119 Z1193 119),Z5083,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6558,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3054⟩,⟨⟨(R Z323 u3 3),Z4353,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1432 32),Z5264,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2329,Z6932,Z2329,Z2329⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z668 u69 69),Z4773,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1606 96),Z5459,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2471 48),Z7172,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3506⟩,⟨⟨(R Z983 u81 81),Z4979,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1899,Z6062,Z1899,Z1899⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7631,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4047,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1242 96),Z5144,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2172 74),Z6650,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3108⟩,⟨⟨Z378,Z4483,Z378,Z378⟩,⟨(R Z1489 u25 25),Z5302,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2346,Z6969,Z2346,Z2346⟩,Z3335⟩,⟨⟨Z721,Z4910,Z721,Z721⟩,⟨(R u96 Z1648 96),Z5603,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u49 Z2500 49),(R Z7461 u37 37),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3564⟩,⟨⟨Z1019,Z5006,Z1019,Z1019⟩,⟨Z1963,Z6130,Z1963,Z1963⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7807 u37 37),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4199,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1333 u10 10),Z5193,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2227,(R Z6747 u68 68),Z2227,Z2227⟩,Z3163⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4605,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1532 32),Z5345,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2378 112),Z7082,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4933,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1737 u50 50),Z5727,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2648,(R Z7526 u118 118),Z2648,Z2648⟩,Z3633⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5033,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u119 (R u99 Z2015 99) 119),(R Z6320 u37 37),(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,Z2984,Z3862⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4259,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1382 u25 25),Z5217,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u112 Z2279 112),(R (R Z6813 u68 68) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3211⟩,⟨⟨Z622,Z4693,Z622,Z622⟩,⟨(R u32 Z1574 32),Z5373,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2411 48),Z7130,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3451⟩,⟨⟨Z927,Z4951,Z927,Z927⟩,⟨(R u99 Z1809 99),(R Z5958 u68 68),(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨Z2743,Z7594,Z2743,Z2743⟩,Z3704⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z5065,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u112 Z2065 112),Z6390,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3006,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z4019,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u32 Z1210 32),Z5104,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2141,(R Z6603 u37 37),Z2141,Z2141⟩,Z3067⟩,⟨⟨Z346,Z4363,Z346,Z346⟩,⟨(R u96 Z1446 96),Z5268,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2334,Z6946,Z2334,Z2334⟩,Z3319⟩,⟨⟨Z680,Z4779,Z680,Z680⟩,⟨(R u32 Z1628 32),Z5476,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2475 112),Z7404,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3527⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z4991,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6074,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2840,(R Z7745 u37 37),Z2840,Z2840⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4123,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u89 Z1281 89),Z5151,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u74 Z2180 74),(R Z6686 u118 118),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3121⟩,⟨⟨(R Z401 u68 68),Z4511,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u89 Z1504 89),Z5306,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2350 48),Z6999,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3351⟩,⟨⟨(R u11 Z737 11),Z4921,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u96 Z1653 96),Z5653,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z7466 u37 37),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,Z3577⟩,⟨⟨Z1030,Z5014,Z1030,Z1030⟩,⟨(R Z1973 u118 118),Z6142,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2946,(R Z7817 u37 37),Z2946,Z2946⟩,Z3847⟩⟩,⟨⟨⟨Z261,Z4217,Z261,Z261⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5197,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2242,(R Z6787 u68 68),Z2242,Z2242⟩,Z3175⟩,⟨⟨(R u11 Z531 11),Z4615,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u96 Z1546 96),Z5351,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2388 112),(R Z7090 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3427⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4937,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1752,Z5744,Z1752,Z1752⟩,⟨Z2670,(R Z7539 u37 37),Z2670,Z2670⟩,Z3641⟩,⟨⟨(R Z1117 u21 21),Z5042,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u119 (R u99 Z2020 99) 119),Z6344,(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,Z2988,Z3866⟩⟩,⟨⟨⟨Z300,Z4279,Z300,Z300⟩,⟨(R u89 Z1401 89),Z5236,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2286 112),(R Z6841 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3234⟩,⟨⟨Z634,Z4705,Z634,Z634⟩,⟨(R u32 Z1578 32),Z5377,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2431 112),(R Z7146 u37 37),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3456⟩,⟨⟨(R Z933 u81 81),Z4966,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u115 115),(R Z5990 u68 68),(R (R u99 (R Z1817 u97 97) 99) u115 115),(R (R u99 (R Z1817 u97 97) 99) u115 115)⟩,⟨Z2750,(R (R Z7607 u37 37) u118 118),Z2750,Z2750⟩,Z3733⟩,⟨⟨(R (R Z1174 u21 21) u55 55),Z5069,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u112 Z2073 112),(R Z6420 u37 37),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3025 u51 51) u57 57),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4029,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1219 32),Z5122,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2162 u10 10),(R (R Z6612 u37 37) u118 118),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3078⟩,⟨⟨(R Z350 u69 69),Z4415,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1456 96),Z5272,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2338,Z6956,Z2338,Z2338⟩,Z3323⟩,⟨⟨(R Z697 u10 10),Z4803,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1635 32),Z5541,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2479 112),(R Z7418 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3533⟩,⟨⟨Z993,Z4995,Z993,Z993⟩,⟨Z1944,Z6094,Z1944,Z1944⟩,⟨(R u119 Z2872 119),(R Z7797 u37 37),(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z3799⟩⟩,⟨⟨⟨Z153,Z4147,Z153,Z153⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5160,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u11 Z2193 11),(R Z6734 u68 68),(R u11 Z2193 11),(R u11 Z2193 11)⟩,Z3141⟩,⟨⟨(R u74 Z497 74),Z4563,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u85 Z1512 85),Z5327,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2360 48),(R (R Z7011 u37 37) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3359⟩,⟨⟨(R Z771 u75 75),Z4925,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1657 96),Z5667,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2556 113),(R Z7493 u37 37),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3614⟩,⟨⟨(R Z1039 u68 68),Z5018,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1977,Z6162,Z1977,Z1977⟩,Z2965,Z3854⟩⟩,⟨⟨⟨Z269,Z4235,Z269,Z269⟩,⟨(R u74 Z1347 74),Z5201,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2254 48),(R Z6796 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3182⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z4643,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u96 Z1556 96),Z5357,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),Z7097,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3436⟩,⟨⟨Z883,Z4941,Z883,Z883⟩,⟨(R Z1759 u97 97),Z5776,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2674,(R Z7544 u37 37),Z2674,Z2674⟩,Z3677⟩,⟨⟨(R u85 Z1126 85),Z5055,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2039 48),Z6351,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2993,Z3871⟩⟩,⟨⟨⟨Z308,Z4299,Z308,Z308⟩,⟨(R u32 Z1418 32),Z5248,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2311,(R (R Z6856 u37 37) u68 68),Z2311,Z2311⟩,Z3260⟩,⟨⟨(R Z643 u9 9),Z4721,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1582 32),Z5394,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2435 112),(R Z7151 u37 37),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3493⟩,⟨⟨(R Z958 u51 51),Z4970,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u99 Z1845 99),(R Z6026 u68 68),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2757 u50 50),(R Z7613 u118 118),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3756⟩,⟨⟨(R u119 Z1181 119),Z5073,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2084,Z6446,Z2084,Z2084⟩,Z3038,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4037,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1235 96),Z5138,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2168,(R Z6628 u37 37),Z2168,Z2168⟩,Z3101⟩,⟨⟨Z356,Z4459,Z356,Z356⟩,⟨Z1476,Z5287,Z1476,Z1476⟩,⟨Z2342,(R Z6963 u37 37),Z2342,Z2342⟩,Z3327⟩,⟨⟨Z706,Z4854,Z706,Z706⟩,⟨(R u96 Z1644 96),Z5545,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2483 112),Z7446,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3540⟩,⟨⟨Z1011,Z5000,Z1011,Z1011⟩,⟨Z1954,Z6114,Z1954,Z1954⟩,⟨(R u113 Z2927 113),(R Z7802 u37 37),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3823⟩⟩,⟨⟨⟨Z160,Z4173,Z160,Z160⟩,⟨(R (R Z1328 u10 10) u25 25),Z5183,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u99 Z2217 99),(R Z6742 u68 68),(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R Z3155 u117 117)⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4579,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1522 32),Z5334,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2364 48),Z7036,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3385⟩,⟨⟨(R Z775 u75 75),Z4929,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1712,Z5712,Z1712,Z1712⟩,⟨Z2628,Z7500,Z2628,Z2628⟩,Z3618⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5024,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u119 Z2006 119),Z6298,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R (R Z2971 u50 50) u57 57),Z3858⟩⟩,⟨⟨⟨Z292,Z4247,Z292,Z292⟩,⟨(R u11 Z1368 11),Z5206,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨(R u112 Z2269 112),(R Z6804 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3206 u118 118)⟩,⟨⟨(R Z591 u10 10),Z4667,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1560 96),Z5365,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2407 48),Z7104,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3443⟩,⟨⟨(R Z908 u50 50),Z4946,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R Z1763 u97 97),Z5841,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2679 u115 115),(R Z7589 u37 37),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3697⟩,⟨⟨Z1138,Z5060,Z1138,Z1138⟩,⟨(R u48 Z2050 48),(R Z6372 u37 37),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2997,Z3877⟩⟩,⟨⟨⟨Z316,Z4333,Z316,Z316⟩,⟨(R u32 Z1425 32),Z5260,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2318,(R (R Z6861 u37 37) u68 68),Z2318,Z2318⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z654,Z4751,Z654,Z654⟩,⟨(R u96 Z1602 96),Z5405,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2458 48),(R Z7164 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3500⟩,⟨⟨Z967,Z4974,Z967,Z967⟩,⟨(R u99 Z1852 99),Z6048,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u119 Z2822 119),(R Z7624 u118 118),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3761⟩,⟨⟨(R u85 Z1188 85),Z5077,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6540 u37 37),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,(R Z3049 u115 115),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4011,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1201,Z5085,Z1201,Z1201⟩,⟨(R (R Z2135 u73 73) u97 97),Z6566,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3055⟩,⟨⟨(R Z326 u3 3),Z4357,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1440 96),Z5265,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2330,Z6933,Z2330,Z2330⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4774,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),Z5466,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2472 112),Z7398,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3510⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4981,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6064,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7741 u37 37),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z3767⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4059,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u96 Z1244 96),Z5145,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2176,Z6670,Z2176,Z2176⟩,Z3109⟩,⟨⟨Z379,Z4493,Z379,Z379⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5303,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨Z2347,Z6970,Z2347,Z2347⟩,Z3337⟩,⟨⟨Z724,Z4911,Z724,Z724⟩,⟨(R u96 Z1649 96),Z5610,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u49 Z2501 49),(R Z7462 u37 37),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3566⟩,⟨⟨Z1022,Z5007,Z1022,Z1022⟩,⟨Z1968,Z6132,Z1968,Z1968⟩,⟨(R u113 Z2936 113),(R (R Z7810 u37 37) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4205,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u89 Z1335 89),Z5194,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u99 Z2229 99),(R Z6783 u68 68),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3164⟩,⟨⟨(R u11 Z518 11),Z4609,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u32 Z1533 32),Z5346,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2385 112),Z7085,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3399⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4934,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1749,Z5733,Z1749,Z1749⟩,⟨(R (R Z2651 u50 50) u51 51),Z7528,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3635⟩,⟨⟨Z1095,Z5034,Z1095,Z1095⟩,⟨(R u99 Z2016 99),Z6322,(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z2985,Z3863⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4267,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u89 Z1388 89),Z5224,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2280 112),(R Z6815 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3223⟩,⟨⟨Z627,Z4697,Z627,Z627⟩,⟨(R u32 Z1575 32),Z5374,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2428 112),(R Z7132 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3452⟩,⟨⟨(R Z930 u81 81),Z4952,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R Z5970 u68 68),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨Z2744,Z7596,Z2744,Z2744⟩,Z3706⟩,⟨⟨(R (R Z1171 u21 21) u55 55),Z5066,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨(R u112 Z2067 112),Z6398,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3009,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4023,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z1215 32),Z5105,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2144,(R Z6604 u37 37),Z2144,Z2144⟩,Z3073⟩,⟨⟨(R Z347 u69 69),Z4385,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1450 96),Z5269,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2335,Z6949,Z2335,Z2335⟩,Z3320⟩,⟨⟨(R Z692 u10 10),Z4782,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1629 32),Z5511,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2476 112),Z7413,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3528⟩,⟨⟨Z989,Z4992,Z989,Z989⟩,⟨Z1924,Z6076,Z1924,Z1924⟩,⟨Z2852,(R Z7746 u37 37),Z2852,Z2852⟩,Z3774⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4129,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u89 Z1287 89),Z5152,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u74 Z2182 74),(R Z6713 u68 68),(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R Z3126 u57 57)⟩,⟨⟨Z403,Z4529,Z403,Z403⟩,⟨(R u89 Z1505 89),Z5311,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2351 48),Z7000,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3352⟩,⟨⟨(R u11 Z741 11),Z4922,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u96 Z1654 96),Z5658,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2550 113),(R Z7467 u37 37),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩,⟨⟨(R Z1036 u68 68),Z5015,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1974 u118 118),Z6146,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2958,Z3850⟩⟩,⟨⟨⟨Z262,Z4223,Z262,Z262⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5198,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u48 Z2243 48),(R Z6790 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3176⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z4617,(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u96 Z1547 96),Z5353,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2389 112),Z7092,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3428⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4938,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1754,Z5745,Z1754,Z1754⟩,⟨Z2671,(R Z7540 u37 37),Z2671,Z2671⟩,Z3654⟩,⟨⟨Z1121,Z5044,Z1121,Z1121⟩,⟨(R u99 Z2021 99),Z6346,(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z2989,Z3867⟩⟩,⟨⟨⟨Z302,Z4283,Z302,Z302⟩,⟨(R Z1411 u75 75),Z5237,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2287 112),(R Z6842 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3235 u55 55)⟩,⟨⟨Z638,Z4711,Z638,Z638⟩,⟨(R u32 Z1579 32),Z5379,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2432 112),(R (R Z7147 u37 37) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3488⟩,⟨⟨(R Z934 u81 81),Z4967,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1818,(R Z6002 u68 68),Z1818,Z1818⟩,⟨Z2754,(R Z7609 u37 37),Z2754,Z2754⟩,Z3735⟩,⟨⟨(R u85 Z1175 85),Z5070,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2074 112),Z6422,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3031,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4031,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1221 32),Z5127,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2164,(R Z6620 u37 37),Z2164,Z2164⟩,Z3080⟩,⟨⟨(R Z352 u69 69),Z4433,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1457 96),Z5274,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2339,Z6957,Z2339,Z2339⟩,Z3324⟩,⟨⟨(R u74 Z702 74),Z4828,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1636 32),Z5542,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2480 112),Z7420,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3536⟩,⟨⟨Z999,Z4996,Z999,Z999⟩,⟨(R Z1946 u37 37),Z6096,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R Z2892 u118 118),(R (R Z7798 u37 37) u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3800⟩⟩,⟨⟨⟨Z154,Z4153,Z154,Z154⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5167,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u11 Z2202 11),(R Z6738 u68 68),(R u11 Z2202 11),(R u11 Z2202 11)⟩,Z3147⟩,⟨⟨(R u74 Z498 74),Z4569,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1519,Z5328,Z1519,Z1519⟩,⟨(R u48 Z2361 48),(R Z7013 u37 37),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3373⟩,⟨⟨(R Z772 u75 75),Z4926,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1658 96),Z5669,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2557 113),Z7494,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3615⟩,⟨⟨(R Z1040 u68 68),Z5019,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R (R Z1998 u35 35) u37 37) u55 55),Z6166,(R (R (R Z1998 u35 35) u37 37) u55 55),(R (R (R Z1998 u35 35) u37 37) u55 55)⟩,(R (R Z2967 u50 50) u57 57),Z3855⟩⟩,⟨⟨⟨Z270,Z4239,Z270,Z270⟩,⟨(R u74 Z1350 74),Z5202,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2255 48),(R (R Z6798 u37 37) u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3184⟩,⟨⟨Z565,Z4659,Z565,Z565⟩,⟨(R u96 Z1557 96),Z5358,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2403 48),(R Z7099 u37 37),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3437⟩,⟨⟨Z894,Z4942,Z894,Z894⟩,⟨(R Z1760 u97 97),Z5787,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R Z2675 u115 115),(R Z7545 u37 37),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3680⟩,⟨⟨(R u85 Z1127 85),Z5057,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2041 48),Z6362,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2994,Z3873⟩⟩,⟨⟨⟨Z309,Z4303,Z309,Z309⟩,⟨(R u32 Z1419 32),Z5253,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2314,(R (R Z6857 u37 37) u68 68),Z2314,Z2314⟩,Z3264⟩,⟨⟨(R Z644 u9 9),Z4723,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1599 96),Z5395,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2436 112),(R Z7153 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3495⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4971,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u99 Z1846 99),Z6030,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2759 u50 50),Z7615,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3758⟩,⟨⟨(R u85 Z1185 85),Z5074,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2105 u9 9),(R Z6537 u37 37),(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z3044,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4039,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1236 96),Z5140,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2169 74),Z6630,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3103⟩,⟨⟨Z359,Z4461,Z359,Z359⟩,⟨Z1482,Z5293,Z1482,Z1482⟩,⟨Z2343,Z6964,Z2343,Z2343⟩,Z3328⟩,⟨⟨(R u74 Z714 74),Z4904,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1645 96),Z5546,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2484 112),(R Z7448 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3542⟩,⟨⟨Z1015,Z5001,Z1015,Z1015⟩,⟨Z1955,Z6115,Z1955,Z1955⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R Z7803 u37 37) u118 118),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z3826⟩⟩,⟨⟨⟨Z161,Z4177,Z161,Z161⟩,⟨(R Z1329 u25 25),Z5184,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2218,(R (R Z6743 u68 68) u118 118),Z2218,Z2218⟩,(R Z3156 u117 117)⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4583,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1523 32),Z5340,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2375 112),Z7068,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3388⟩,⟨⟨Z777,Z4930,Z777,Z777⟩,⟨Z1734,Z5714,Z1734,Z1734⟩,⟨Z2645,(R Z7523 u37 37),Z2645,Z2645⟩,Z3619⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5029,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u119 (R u99 Z2009 99) 119),Z6310,(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,Z2976,Z3859⟩⟩,⟨⟨⟨Z293,Z4249,Z293,Z293⟩,⟨(R u11 Z1377 11),Z5207,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨(R u112 Z2273 112),(R Z6808 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3207⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4673,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1561 96),Z5366,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2408 48),Z7105,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3445⟩,⟨⟨Z920,Z4947,Z920,Z920⟩,⟨(R u99 Z1796 99),Z5883,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u49 Z2686 49),Z7590,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3699⟩,⟨⟨(R Z1147 u118 118),Z5061,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2058 112),Z6374,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2998,Z3878⟩⟩,⟨⟨⟨Z320,Z4335,Z320,Z320⟩,⟨(R u32 Z1426 32),Z5261,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2319 u37 37),(R (R Z6862 u37 37) u68 68),(R Z2319 u37 37),(R Z2319 u37 37)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z660,Z4757,Z660,Z660⟩,⟨(R u96 Z1603 96),Z5410,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2461 48),(R Z7165 u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3501⟩,⟨⟨Z968,Z4976,Z968,Z968⟩,⟨Z1856,Z6049,Z1856,Z1856⟩,⟨(R u119 Z2823 119),(R Z7625 u118 118),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3762⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),Z5078,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2110,Z6542,Z2110,Z2110⟩,(R Z3050 u115 115),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4013,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1206 32),Z5086,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2136,(R Z6601 u37 37),Z2136,Z2136⟩,Z3056⟩,⟨⟨Z333,Z4359,Z333,Z333⟩,⟨(R u96 Z1444 96),Z5266,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2332,Z6936,Z2332,Z2332⟩,Z3317⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4776,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1608 96),Z5467,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2473 112),Z7401,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3512⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z4983,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6070 u37 37),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z7742 u37 37),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3769⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4101,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u96 Z1245 96),Z5146,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2177 74),(R Z6678 u118 118),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3115⟩,⟨⟨Z395,Z4499,Z395,Z395⟩,⟨(R u89 Z1499 89),Z5304,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2348,(R Z6993 u37 37),Z2348,Z2348⟩,Z3339⟩,⟨⟨(R u11 Z735 11),Z4913,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R u96 Z1650 96),Z5611,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z7463 u37 37) u118 118),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3569⟩,⟨⟨Z1024,Z5012,Z1024,Z1024⟩,⟨(R Z1971 u118 118),(R Z6138 u37 37),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7811 u37 37) u118 118),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4209,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5195,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u99 Z2232 99),(R (R Z6785 u37 37) u68 68),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3165⟩,⟨⟨(R u11 Z519 11),Z4611,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u32 Z1534 32),Z5347,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2386 112),(R Z7087 u37 37),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3424⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4935,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1750,Z5738,Z1750,Z1750⟩,⟨(R (R Z2652 u50 50) u51 51),Z7529,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3637⟩,⟨⟨Z1114,Z5035,Z1114,Z1114⟩,⟨(R u119 Z2017 119),(R Z6330 u118 118),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2986,Z3864⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4275,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u89 Z1390 89),Z5225,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2281 112),(R Z6816 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3232 u55 55)⟩,⟨⟨Z628,Z4701,Z628,Z628⟩,⟨(R u32 Z1576 32),Z5375,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2429 112),Z7136,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3454⟩,⟨⟨(R Z931 u81 81),Z4956,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u115 115),(R Z5974 u68 68),(R (R u99 (R Z1814 u97 97) 99) u115 115),(R (R u99 (R Z1814 u97 97) 99) u115 115)⟩,⟨Z2748,(R Z7605 u37 37),Z2748,Z2748⟩,Z3708⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5067,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u112 Z2070 112),Z6400,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3018,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z4025,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R u32 Z1216 32),Z5110,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2157,(R Z6608 u37 37),Z2157,Z2157⟩,Z3075⟩,⟨⟨(R Z348 u69 69),Z4401,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1451 96),Z5270,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2336,(R Z6951 u37 37),Z2336,Z2336⟩,Z3321⟩,⟨⟨(R Z693 u10 10),Z4789,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1631 32),Z5537,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2477 112),(R Z7415 u37 37),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3530⟩,⟨⟨Z990,Z4993,Z990,Z990⟩,⟨Z1942,Z6078,Z1942,Z1942⟩,⟨(R Z2864 u55 55),(R Z7747 u37 37),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3793⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4131,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5154,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2183,(R (R Z6723 u37 37) u68 68),Z2183,Z2183⟩,(R Z3130 u57 57)⟩,⟨⟨(R Z404 u68 68),Z4533,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5317,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u48 Z2352 48),(R Z7009 u37 37),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3353⟩,⟨⟨(R u11 Z742 11),Z4923,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R u96 Z1655 96),Z5665,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2551 113),Z7472,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3591⟩,⟨⟨Z1037,Z5016,Z1037,Z1037⟩,⟨(R Z1975 u118 118),(R Z6150 u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2959,Z3852⟩⟩,⟨⟨⟨Z263,Z4229,Z263,Z263⟩,⟨(R u89 Z1342 89),Z5199,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2248 48),(R Z6791 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3180⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z4629,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u96 Z1548 96),Z5355,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2390 112),Z7093,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3430⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4939,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z5746,Z1755,Z1755⟩,⟨Z2672,(R (R Z7541 u37 37) u118 118),Z2672,Z2672⟩,Z3671⟩,⟨⟨(R u85 Z1122 85),Z5046,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u119 (R u99 Z2022 99) 119),Z6349,(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,Z2990,Z3868⟩⟩,⟨⟨⟨Z303,Z4291,Z303,Z303⟩,⟨Z1413,Z5242,Z1413,Z1413⟩,⟨Z2295,(R Z6846 u68 68),Z2295,Z2295⟩,(R Z3236 u55 55)⟩,⟨⟨(R Z639 u9 9),Z4713,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1580 32),Z5380,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2433 112),(R Z7149 u37 37),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3489⟩,⟨⟨Z936,Z4968,Z936,Z936⟩,⟨Z1834,(R Z6006 u68 68),Z1834,Z1834⟩,⟨(R Z2755 u50 50),(R Z7610 u37 37),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3737⟩,⟨⟨(R u85 Z1177 85),Z5071,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2076 112),Z6426,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3032,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4033,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1229 96),Z5128,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u74 Z2166 74),(R Z6624 u37 37),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3099⟩,⟨⟨Z353,Z4449,Z353,Z353⟩,⟨(R u96 Z1458 96),Z5275,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2340,Z6958,Z2340,Z2340⟩,Z3325⟩,⟨⟨(R u74 Z703 74),Z4839,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1642 32),Z5543,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2481 112),Z7421,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3538⟩,⟨⟨Z1005,Z4997,Z1005,Z1005⟩,⟨Z1950,Z6110,Z1950,Z1950⟩,⟨(R u113 Z2921 113),(R Z7800 u37 37),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3810⟩⟩,⟨⟨⟨Z158,Z4155,Z158,Z158⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5173,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u11 Z2205 11),(R (R Z6740 u37 37) u68 68),(R u11 Z2205 11),(R u11 Z2205 11)⟩,(R Z3152 u117 117)⟩,⟨⟨(R u74 Z504 74),Z4571,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1520 32),Z5330,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2362 48),(R Z7014 u37 37),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3375⟩,⟨⟨(R Z773 u75 75),Z4927,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5710,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),Z7498,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3616⟩,⟨⟨(R Z1041 u68 68),Z5020,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z2002 u35 35) u55 55),Z6294,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,(R (R Z2968 u50 50) u57 57),Z3856⟩⟩,⟨⟨⟨Z285,Z4241,Z285,Z285⟩,⟨(R u74 Z1353 74),Z5203,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2260 48),(R Z6799 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3191⟩,⟨⟨(R u11 Z573 11),Z4663,(R u11 Z573 11),(R u11 Z573 11)⟩,⟨(R u96 Z1558 96),Z5360,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2404 48),Z7100,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3439⟩,⟨⟨(R Z906 u50 50),Z4944,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R Z1761 u97 97),Z5807,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R Z2677 u115 115),Z7564,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3682⟩,⟨⟨(R u85 Z1129 85),Z5058,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2047 48),Z6364,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2995,Z3874⟩⟩,⟨⟨⟨Z310,Z4307,Z310,Z310⟩,⟨(R u32 Z1420 32),Z5258,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2316 u37 37),(R (R (R Z6858 u37 37) u68 68) u118 118),(R Z2316 u37 37),(R Z2316 u37 37)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z647,Z4734,Z647,Z647⟩,⟨(R u96 Z1600 96),Z5397,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2437 112),Z7156,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3496⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4972,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u99 Z1847 99),Z6042,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2760 u50 50),Z7617,(R Z2760 u50 50),(R Z2760 u50 50)⟩,Z3759⟩,⟨⟨(R u85 Z1186 85),Z5075,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6538 u37 37),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R Z3046 u115 115),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4041,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u96 Z1238 96),Z5141,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2170,(R Z6634 u118 118),Z2170,Z2170⟩,Z3104⟩,⟨⟨Z360,Z4463,Z360,Z360⟩,⟨(R (R Z1487 u21 21) u25 25),Z5298,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2344,(R Z6966 u118 118),Z2344,Z2344⟩,Z3331⟩,⟨⟨(R u74 Z715 74),Z4905,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1646 96),Z5548,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2485 112),Z7451,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3543⟩,⟨⟨Z1016,Z5002,Z1016,Z1016⟩,⟨Z1957,Z6118,Z1957,Z1957⟩,⟨(R u113 Z2930 113),(R Z7805 u37 37),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3827⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4181,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5185,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u99 Z2223 99),(R Z6745 u68 68),(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R Z3157 u117 117)⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4587,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1530 32),Z5342,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2376 112),Z7069,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3394⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4931,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1735 u50 50),Z5715,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2646,Z7524,Z2646,Z2646⟩,Z3620⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5030,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u99 Z2010 99),Z6312,(R u99 Z2010 99),(R u99 Z2010 99)⟩,Z2978,Z3860⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4251,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u11 Z1379 11),Z5211,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R u112 Z2274 112),(R (R Z6810 u37 37) u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3208 u118 118)⟩,⟨⟨Z618,Z4685,Z618,Z618⟩,⟨Z1572,Z5367,Z1572,Z1572⟩,⟨(R u48 Z2409 48),Z7106,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3446⟩,⟨⟨Z922,Z4949,Z922,Z922⟩,⟨(R u99 Z1798 99),Z5951,(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨Z2736,Z7591,Z2736,Z2736⟩,Z3701⟩,⟨⟨Z1148,Z5062,Z1148,Z1148⟩,⟨(R u112 Z2061 112),Z6378,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2999,Z3879⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4341,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1430 32),Z5262,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2326,(R Z6881 u68 68),Z2326,Z2326⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4758,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1604 96),Z5416,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2463 48),Z7170,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3503⟩,⟨⟨Z970,Z4977,Z970,Z970⟩,⟨Z1858,Z6050,Z1858,Z1858⟩,⟨(R u119 Z2833 119),(R Z7626 u118 118),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3763⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),Z5080,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6546,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R Z3051 u115 115),Z3997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24538 ok24538)
