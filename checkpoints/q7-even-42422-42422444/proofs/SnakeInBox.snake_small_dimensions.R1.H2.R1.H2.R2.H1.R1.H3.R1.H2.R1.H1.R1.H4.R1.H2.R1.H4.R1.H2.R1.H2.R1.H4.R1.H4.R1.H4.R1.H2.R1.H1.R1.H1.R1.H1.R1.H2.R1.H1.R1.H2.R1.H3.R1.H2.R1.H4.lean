import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s15303 : Store4 := (node (node (node (node (node (lf 286731) (lf 96718788214909369626001440) (lf 3244315) (lf 1125974681820758024)) (node (lf 7674638256168252850316) (lf 14430150867) (lf 3309941) (lf 9076536751577721241612)) (node (lf 1324083581899038754) (lf 876579) (lf 900819985864507427) (lf 945840589646282772)) (node (lf 33538661834789) (lf 9372063017957968363702) (lf 88520215658510) (lf 7305658340891777351716))) (node (node (lf 13355786375) (lf 1638532) (lf 3457325) (lf 7748380183268449107976)) (node (lf 1253401) (lf 12617996333166656897094) (lf 3473789) (lf 8560235083095773691916)) (node (lf 92919941079177) (lf 1621361843598065704) (lf 7379400270195359711248) (lf 1107976775717404692)) (node (lf 12819292327) (lf 16980598971) (lf 747686059164614682) (lf 9224263839749136498724))) (node (node (lf 6198790635083801870468) (lf 14027399367) (lf 3293511) (lf 9076842994153359736840)) (node (lf 15944730714125) (lf 14564368585) (lf 1116971880478695440) (lf 7748326143371455447054)) (node (lf 1351112876781576204) (lf 201218144944174) (lf 900805692481929244) (lf 1099005860212703252)) (node (lf 9150418326558640242840) (lf 1056889) (lf 115459526115378) (lf 8560235097389424853030))) (node (node (lf 774704907479523460) (lf 1630351) (lf 3228003) (lf 1044912086343385100)) (node (lf 1319065) (lf 1810645) (lf 1144000075715076124) (lf 1044913185855258638)) (node (lf 3288703017) (lf 139104664576213) (lf 725157614727577612) (lf 891797393312727066)) (node (lf 16980091061) (lf 3449251) (lf 7305541231908302716936) (lf 1108019656671526962)))) (node (node (node (lf 1204357) (lf 1564833) (lf 3195173) (lf 7748326140072920563720)) (node (lf 1728659) (lf 16309182611) (lf 3277175) (lf 9076545758776975998988)) (node (lf 127005875314855) (lf 16577798375) (lf 102259682205754) (lf 1125984577425457172)) (node (lf 64324987297813) (lf 113643749955258445950812216) (lf 891801246435426318) (lf 9076545771971115532324))) (node (node (lf 1630343) (lf 179225227747394) (lf 3277107) (lf 1044909887320375304)) (node (lf 972878685320454280) (lf 16577667287) (lf 702640711203520528) (lf 9224416948942327840780)) (node (lf 128104447402121) (lf 1117024664621465800) (lf 6641530511643681980440) (lf 127550328553492)) (node (lf 1515577) (lf 14020102025499227422780) (lf 1044923634571608090) (lf 9224317882944665042980))) (node (node (lf 1812045835) (lf 128107668906183) (lf 3162451) (lf 639588114242846732)) (node (lf 990895282853224602) (lf 14564270233) (lf 1116976278524944408) (lf 6125057700878335901710)) (node (lf 1417381) (lf 1153054011328954544) (lf 7379481348182792060968) (lf 1126034055449444372)) (node (lf 16845873339) (lf 2105593) (lf 945864784204152902) (lf 9224471006431507546150))) (node (node (lf 9961448981879765196810) (lf 7583965257) (lf 3178857) (lf 693631311784656908)) (node (lf 417827) (lf 16980353181) (lf 92364077555752) (lf 8560181040999756775438)) (node (lf 11879702673) (lf 1117027414004367540) (lf 1157515273583230988) (lf 1107970178647736346)) (node (lf 8523341883) (lf 3178765) (lf 639585915219591176) (lf 9224317901636362715206)))) (node (node (node (lf 11074084997) (lf 1515697) (lf 3162407) (lf 6125057697579801018376)) (node (lf 1243039680132513813) (lf 14564368595) (lf 3162491) (lf 1044912086343630860)) (node (lf 1035927981128999046) (lf 16577781927) (lf 1117010363385823267) (lf 945846087204503572)) (node (lf 134152768102564) (lf 9445854497302812229816) (lf 10804936724) (lf 1044925280483164196))) (node (node (lf 40133852274697) (lf 15503794375) (lf 3408193) (lf 7748524298456525225992)) (node (lf 10404224882845128286218) (lf 1108004270019068102) (lf 783705504496336912) (lf 891790796242714638)) (node (lf 8560118005452542083208) (lf 1007723) (lf 7379517368183718068248) (lf 1044943972181000212)) (node (lf 12416639129) (lf 9445872513900345000124) (lf 1098968479837356068) (lf 945847186716246054))) (node (node (lf 24740957888523) (lf 14027399305) (lf 3293523) (lf 7748272099076415275020)) (node (lf 12819095707) (lf 1810587) (lf 774704902311346204) (lf 9002749776382260445198)) (node (lf 3154436111) (lf 16846348531) (lf 9371846801737359360040) (lf 7305649328194964455450)) (node (lf 1126004373065261210) (lf 3219847) (lf 1126008769299300422) (lf 1098987168514752562))) (node (node (lf 11745222791) (lf 1712273) (lf 3244399) (lf 9076491715581447454732)) (node (lf 1315079681179164706) (lf 1810649) (lf 810743594935025710) (lf 9002956941965119864846)) (node (lf 16174686381) (lf 69827109511223) (lf 945844441829752844) (lf 9076689881661633511450)) (node (lf 12819325087) (lf 3244303) (lf 738665108095533064) (lf 9076843034835289964626)))) (node (node (node (lf 1351813) (lf 581699) (lf 3309863) (lf 9002749773083725561864)) (node (lf 963870386419859602) (lf 16443482325) (lf 3244411) (lf 7748524300655548481548)) (node (lf 57727112241189) (lf 66528037642313) (lf 1144046255204073539) (lf 891803990382395412)) (node (lf 65425170161715) (lf 1702428837122228282) (lf 134151224066068) (lf 7748524313849688014884))) (node (node (lf 1188989886728896521) (lf 1035945575462789254) (lf 3162439) (lf 9224263824355973709832)) (node (lf 12550643867) (lf 14564384981) (lf 79169938022416) (lf 1125977980355641358)) (node (lf 1425580) (lf 1966252) (lf 6715425576528734748700) (lf 1044950569250865172)) (node (lf 16711622837) (lf 140754603163838) (lf 891803996489564198) (lf 1125991174495420454))) (node (node (lf 42333143965709) (lf 8560262142083443769480) (lf 3375457) (lf 693631310173995020)) (node (lf 270361) (lf 137453719142554) (lf 900805692213452828) (lf 7748380186566983991310)) (node (lf 11745419407) (lf 1675407239156768820) (lf 725164211529007112) (lf 747682203894595610)) (node (lf 12685107373) (lf 3293443) (lf 1126015366369067090) (lf 1098993765584617522))) (node (node (lf 9346855575561) (lf 1728595) (lf 3342703) (lf 7305649320498383061004)) (node (lf 98967322140804) (lf 1777825) (lf 963865983540813870) (lf 9076897040647423164430)) (node (lf 1378133375302656034) (lf 1684412239320891446) (lf 1107974028415385612) (lf 9003056027753991962650)) (node (lf 17114325175) (lf 3277077) (lf 945830694041583624) (lf 17114325175))))) (node (node (node (node (lf 548875) (lf 1564861) (lf 3277083) (lf 6051225685288554807304)) (node (lf 7674638256168252850312) (lf 16309199059) (lf 3342709) (lf 9224110704167666089996)) (node (lf 1324087979945549858) (lf 194620672196642) (lf 963870381587218467) (lf 1044919782924828692)) (node (lf 29140480991253) (lf 9372063017957968232630) (lf 725164211931660302) (lf 7748380198661611896868))) (node (node (lf 1171591) (lf 14228717700) (lf 3162419) (lf 9224119709167897591816)) (node (lf 10330573028833030774804) (lf 119311441748167) (lf 3359103) (lf 9076743917160580661260)) (node (lf 128104447402149) (lf 132506789404841) (lf 7822230214356251344912) (lf 1125991174495322132)) (node (lf 16577454263) (lf 16846315707) (lf 88521021210650) (lf 8560235096289913225252))) (node (node (lf 7379382255801213173892) (lf 14564270279) (lf 3342663) (lf 9224416946743304585224)) (node (lf 33537050976269) (lf 16711885013) (lf 1143993478645309456) (lf 8559982882616152113166)) (node (lf 11879686309) (lf 201219084468270) (lf 6641584558137745408030) (lf 1108013059601661972)) (node (lf 1531963) (lf 1056881) (lf 127554154201138) (lf 9002956955159259398182))) (node (node (lf 85771571798148) (lf 13960265870) (lf 3260771) (lf 1107962482066096140)) (node (lf 1319057) (lf 2072797) (lf 1144000075715338268) (lf 1107963581577969678)) (node (lf 7583703081) (lf 139104933028053) (lf 88520081440780) (lf 945840589646479386)) (node (lf 12684992669) (lf 3178761) (lf 7748263089678137262088) (lf 8560235114981610897478)))) (node (node (node (lf 1204359) (lf 1548473) (lf 3260709) (lf 8559982879317617229832)) (node (lf 46731190542357) (lf 1089988771796639890) (lf 3342711) (lf 9224119711366920847372)) (node (lf 127005875364007) (lf 15638257863) (lf 1144016568389681187) (lf 747687700647411732)) (node (lf 134702591025317) (lf 136905775554793) (lf 945844441963970574) (lf 9224119724561060380708))) (node (node (lf 13356032135) (lf 1468220762355195970) (lf 3309875) (lf 1098953083654127624)) (node (lf 1269787) (lf 14430134471) (lf 756683904920084496) (lf 693632409685622798)) (node (lf 6789194545579406164104) (lf 1080992019110232232) (lf 6641584554839210524696) (lf 135247849472020)) (node (lf 8120639513) (lf 16980599029) (lf 1098966830100152346) (lf 9224416962136467374116))) (node (node (lf 1812062219) (lf 119310502125705) (lf 3195219) (lf 6051171644292049518604)) (node (lf 990895282853224588) (lf 16711884953) (lf 1143997876691820568) (lf 738668407570071566)) (node (lf 1548461) (lf 16577896691) (lf 7822230227550390878248) (lf 1126035154961088532)) (node (lf 12819325083) (lf 2105585) (lf 945864782056669254) (lf 9224480013630762303526))) (node (node (lf 1215997189231337482) (lf 5436416017) (lf 3309929) (lf 7305604284502109274124)) (node (lf 1351717) (lf 8523604055) (lf 1144006672785104936) (lf 9002902898769591320590)) (node (lf 16174686383) (lf 1135041812513849524) (lf 747686058225090572) (lf 7748524308352129875994)) (node (lf 8523341855) (lf 3244301) (lf 7305550239107557474312) (lf 9003056051943247773766)))) (node (node (node (lf 1122437) (lf 1515681) (lf 3211559) (lf 738665109035188232)) (node (lf 14429905043) (lf 134704738771155) (lf 3187075) (lf 1098955282677383180)) (node (lf 1035927981531652230) (lf 15503777959) (lf 1144031961552699427) (lf 1044925280483049492)) (node (lf 134153036538020) (lf 9445854497302006923448) (lf 108862456250388) (lf 1098968476816916516))) (node (node (lf 40134926016521) (lf 13490512007) (lf 3473729) (lf 8560181037701221892104)) (node (lf 1270031589472165898) (lf 1777753) (lf 810727102260609040) (lf 945833992576466958)) (node (lf 8560118009301034123400) (lf 16980517037) (lf 6641584557038233780252) (lf 1098987168514752532)) (node (lf 16711622839) (lf 8523833463) (lf 1125990077601628196) (lf 1044926379994791974))) (node (node (lf 42333143932939) (lf 15638143177) (lf 3342675) (lf 8559928838321111941132)) (node (lf 12819095695) (lf 2056403) (lf 783712101566103580) (lf 9076536752677232869390)) (node (lf 11879702695) (lf 16577880275) (lf 7822239241346715402292) (lf 7748371185964799000602)) (node (lf 8389107757) (lf 3227907) (lf 1044950573076250706) (lf 1107994367903711282))) (node (node (lf 11745353871) (lf 16174948553) (lf 3260783) (lf 9224065668171392303116)) (node (lf 1315079681447600162) (lf 1810641) (lf 837765192699297838) (lf 9076743918260092289038)) (node (lf 16174686377) (lf 66528440148023) (lf 1157540562351046668) (lf 8560235090792355086362)) (node (lf 17114325179) (lf 3260687) (lf 747672307484491784) (lf 9224416987425234813010)))) (node (node (node (lf 9597689991) (lf 680003) (lf 3326247) (lf 9076536749378697986056)) (node (lf 963870386017157254) (lf 1098999269854716114) (lf 3277179) (lf 8560181039900245147660)) (node (lf 57727112241161) (lf 66528037642281) (lf 1144050653250650147) (lf 945847186716147732)) (node (lf 65424633258023) (lf 1702429936633856058) (lf 135250735710228) (lf 8560181053094384680996))) (node (node (lf 1188989886728962057) (lf 1646665) (lf 3211591) (lf 8560235080896750436360)) (node (lf 12550660251) (lf 14564384969) (lf 963849490866397200) (lf 6051225688587089690638)) (node (lf 1523884) (lf 16913399980) (lf 7379508363183486566428) (lf 1098993765584617492)) (node (lf 12416524441) (lf 140754603131070) (lf 945847192018108454) (lf 7748524314949199642662))) (node (node (lf 42334217707533) (lf 182525104881741) (lf 3514795) (lf 738667307118788620)) (node (lf 270353) (lf 6241820749) (lf 85767007789084) (lf 9224119712466432475150)) (node (lf 12819226767) (lf 1675405039931916340) (lf 88519813251080) (lf 7748380193164053757978)) (node (lf 12685107357) (lf 3318163) (lf 5239505895649074839560) (lf 1099005860212703282))) (node (node (lf 26939175854089) (lf 1522263958689046594) (lf 3482023) (lf 7748371178268217606156)) (node (lf 98967590576260) (lf 1712289) (lf 1080959575597277230) (lf 9224480000436622770190)) (node (lf 1378133375436873762) (lf 1684415537855774774) (lf 1125976880844120076) (lf 9076843004048964386842)) (node (lf 12819226783) (lf 3293461) (lf 1044909887320129544) (lf 12819226783))))) (node (node (node (node (lf 141841429446666) (lf 1564857) (lf 3293467) (lf 693629112761401352)) (node (lf 7674638256168252833928) (lf 14295916691) (lf 3211639) (lf 747674507313201164)) (node (lf 1324087980348203042) (lf 1990887) (lf 1080963973643681827) (lf 1098962979258581012)) (node (lf 64324987412517) (lf 9372063017957162926262) (lf 738678859104550926) (lf 8560036937906308562980))) (node (node (lf 11208351879) (lf 1736836) (lf 3195187) (lf 891787497708077064)) (node (lf 14563877001) (lf 14564384979) (lf 3383707) (lf 9224317869750525509644)) (node (lf 101716168335497) (lf 136905372803273) (lf 7379517363785671557136) (lf 108856349179924)) (node (lf 16577388711) (lf 1144052860663513274) (lf 891801247240732698) (lf 9002956954059747770404))) (node (node (lf 7379454313395251101828) (lf 15638012103) (lf 3457353) (lf 9224470989938833129480)) (node (lf 846764701413228684) (lf 14564368537) (lf 1143993478645571600) (lf 9076491716680959082510)) (node (lf 1450157) (lf 1974385) (lf 7379454321087469649950) (lf 1126027458379579412)) (node (lf 67623924949019) (lf 2105599) (lf 135250735710258) (lf 9224317884044176670758))) (node (node (lf 94567664820356) (lf 7583965261) (lf 3309923) (lf 1125976880844013580)) (node (lf 303139) (lf 1810589) (lf 1144001175226703902) (lf 1125977980355887118)) (node (lf 11879702701) (lf 1135043461982863572) (lf 725164211797442572) (lf 1044919782925025306)) (node (lf 16980091053) (lf 3211529) (lf 8559919828922833928200) (lf 9002956972751445442630)))) (node (node (node (lf 9798992004) (lf 1548465) (lf 3309861) (lf 9076491713382424199176)) (node (lf 1243022086335823893) (lf 1744981) (lf 3424633) (lf 891789696731332620)) (node (lf 819750800968704134) (lf 15638257831) (lf 1117002666804314147) (lf 90163309215764)) (node (lf 103366442524836) (lf 136905775456473) (lf 88521021014036) (lf 891802890870865956))) (node (node (lf 1122313) (lf 179226167271490) (lf 3326259) (lf 1107960283043086344)) (node (lf 17044376608779) (lf 16577650899) (lf 756683906732064784) (lf 738668406630416398)) (node (lf 8560118009301034123428) (lf 1117020816129196200) (lf 6715425574329711493144) (lf 137447141163028)) (node (lf 12416639157) (lf 16980599005) (lf 90170758414372) (lf 9224480012531250675748))) (node (node (lf 15944059559947) (lf 128106595147913) (lf 3227987) (lf 639588116256112652)) (node (lf 1302559) (lf 1810643) (lf 711654507528044572) (lf 7305649321597894688782)) (node (lf 1417357) (lf 16846332147) (lf 7379517376979811090472) (lf 6125057707475405668378)) (node (lf 16845889723) (lf 3162371) (lf 1098987171535028294) (lf 945864778902454322))) (node (node (lf 1215997190170861578) (lf 1712329) (lf 3162479) (lf 7748326142271943819276)) (node (lf 10773132750418941878306) (lf 8523603999) (lf 783720897659125804) (lf 9224263827654508593166)) (node (lf 11879686313) (lf 1135043461982617780) (lf 88520081686540) (lf 8560181047596826542106)) (node (lf 12819325111) (lf 3162383) (lf 7748272096877392019464) (lf 9224416980828165046342)))) (node (node (node (lf 11074117765) (lf 1450145) (lf 3227943) (lf 7305649318299359805448)) (node (lf 819742003801768070) (lf 16443416787) (lf 3195259) (lf 1107962482066341900)) (node (lf 1384489) (lf 1108013067185733798) (lf 1117024657037197347) (lf 1107975676205760532)) (node (lf 1499191) (lf 2056315) (lf 115459526115348) (lf 1107975676205875236))) (node (node (lf 40134926082057) (lf 15503909063) (lf 3522881) (lf 9002902895471056437256)) (node (lf 1270046982634954762) (lf 5973401685) (lf 837748700024881168) (lf 1044913185855012878)) (node (lf 8560118009301034107016) (lf 2064624) (lf 7379454319987958022172) (lf 1107994367903711252)) (node (lf 12416622761) (lf 115457138711704186634616894) (lf 1157562554194542628) (lf 1098969576328544294))) (node (node (lf 42334217674763) (lf 14564270217) (lf 3473751) (lf 9076437672385918910476)) (node (lf 855771900802187406) (lf 1728667) (lf 810733699330375708) (lf 9224110705267177717774)) (node (lf 11879702671) (lf 16846315731) (lf 725156514947497992) (lf 8560027925209495666714)) (node (lf 8389107741) (lf 3252619) (lf 1098993768604794962) (lf 1126008766681628722))) (node (node (lf 783713206245908614) (lf 14027399313) (lf 3285391) (lf 6125057699778824273932)) (node (lf 98967590600869) (lf 1810593) (lf 900815587818102830) (lf 9224317870850037137422)) (node (lf 16174686353) (lf 69826975031351) (lf 1044923633632083980) (lf 9002956948562189631514)) (node (lf 12819292335) (lf 3293455) (lf 74770146295816) (lf 9076897078030818508882)))) (node (node (node (lf 1122439) (lf 1736904) (lf 3391789) (lf 9224110701968642834440)) (node (lf 963870386419859590) (lf 1761367) (lf 3309947) (lf 9002902897670079692812)) (node (lf 57727112224777) (lf 66527500509225) (lf 1144050653250650179) (lf 1044926379994693652)) (node (lf 12416639143) (lf 17114833147) (lf 137449758998548) (lf 9002902910864219226148))) (node (node (lf 92918464454789) (lf 57729259986953) (lf 3227975) (lf 9076743914961557405704)) (node (lf 12550627475) (lf 16711885015) (lf 1080943082922860560) (lf 693632411296284686)) (node (lf 1523886) (lf 2064556) (lf 7822230220953321111580) (lf 1108000964973576212)) (node (lf 16711622825) (lf 1056895) (lf 1098969579348983846) (lf 9002902911963730853926))) (node (node (lf 42334217805837) (lf 1712327) (lf 3162467) (lf 891789696731086860)) (node (lf 1319071) (lf 6241755165) (lf 963856087936163868) (lf 891790796242960398)) (node (lf 855780697969049742) (lf 1675407238955171892) (lf 945844441561317384) (lf 9076545766473557393434)) (node (lf 16980091067) (lf 3326211) (lf 6051162634893771505672) (lf 1108013059601662002))) (node (node (lf 79724190736521) (lf 185823102918722) (lf 3178869) (lf 8560027917512914272268)) (node (lf 1368103) (lf 1153042465383121056) (lf 1116988373153112110) (lf 84665750994964)) (node (lf 1482805) (lf 136905775308983) (lf 1125988426924900364) (lf 9076897047244492931098)) (node (lf 17114325167) (lf 3326229) (lf 1098953083653881864) (lf 17114325167))))) (node (node (node (node (lf 1106053) (lf 1564849) (lf 3178789) (lf 7305604282303086018568)) (node (lf 1269907) (lf 16309215443) (lf 3252619) (lf 7748380185467472363532)) (node (lf 100617059377319) (lf 1982694) (lf 1116992771199516707) (lf 1107970178647539732)) (node (lf 64324987412501) (lf 66528440393833) (lf 88520215904270) (lf 9002758795676143108132))) (node (node (lf 1368199) (lf 1630279) (lf 3227955) (lf 945830694041829384)) (node (lf 14564139161) (lf 14564384967) (lf 702640709056036880) (lf 9076842996352382992396)) (node (lf 128105521160359) (lf 132506789159081) (lf 900799095412162576) (lf 115454224252948)) (node (lf 1107989974287311014) (lf 2072701) (lf 945844442769276954) (lf 9076743930354720194596))) (node (node (lf 1006739467) (lf 13490512009) (lf 3539277) (lf 9224479997138087886856)) (node (lf 990879889489084556) (lf 16711885001) (lf 783709902542848024) (lf 9224065669270903930894)) (node (lf 11611185293) (lf 16175145137) (lf 7822230222052832739358) (lf 1108019656671526932)) (node (lf 12685107355) (lf 2105597) (lf 945864778902454305) (lf 9076897053841562697766))) (node (node (lf 94568470151309) (lf 5436448785) (lf 3342691) (lf 6051225687487578062860)) (node (lf 319523) (lf 16980353237) (lf 783718698635870248) (lf 7748524301755060109326)) (node (lf 11879702697) (lf 1135043461982863540) (lf 738678858970333196) (lf 1098962979258777626)) (node (lf 16980091037) (lf 3293449) (lf 9224002615577585745928) (lf 9076743949046417866822)))) (node (node (node (lf 9463472261) (lf 1548449) (lf 3326245) (lf 9224065665972369047560)) (node (lf 1243039680132481045) (lf 64327135158293) (lf 3506553) (lf 945832893065084940)) (node (lf 1035923583082487942) (lf 16577781959) (lf 1144024264971190307) (lf 891802890870751252)) (node (lf 134153036562613) (lf 136905775325369) (lf 90170758299668) (lf 945846087204618276))) (node (node (lf 22541666230281) (lf 14430052551) (lf 3350935) (lf 1125974681821003784)) (node (lf 32437673631771) (lf 16577650887) (lf 774698305241579536) (lf 78068681179150)) (node (lf 8560081976655523119240) (lf 1117024664621220008) (lf 9150395792063801491480) (lf 945864778902454292)) (node (lf 12416639145) (lf 16980549853) (lf 945846092506480676) (lf 891803990382493734))) (node (node (lf 42332338626571) (lf 15638077641) (lf 3277139) (lf 7305550241306580729868)) (node (lf 10671579279) (lf 2056413) (lf 756690503801831452) (lf 7748371179367729233934)) (node (lf 1433647) (lf 16443662547) (lf 8855337967672552390696) (lf 738675004639838234)) (node (lf 16845856923) (lf 3195139) (lf 1107994370789785670) (lf 1044943972181000242))) (node (node (lf 11745239183) (lf 1974481) (lf 3211631) (lf 8559982881516640485388)) (node (lf 1315075283132653602) (lf 106390194915959185433296928) (lf 94563100811308) (lf 8560235084195285319694)) (node (lf 11879686289) (lf 69827109511255) (lf 891801246301208588) (lf 9002902905366661087258)) (node (lf 12819325103) (lf 3211535) (lf 9224011622776840503304) (lf 9003056058540317540434)))) (node (node (node (lf 1155205) (lf 9445588753034933305504) (lf 3260711) (lf 7748371176069194350600)) (node (lf 963857191877623942) (lf 16443449557) (lf 3219847) (lf 1125976880844259340)) (node (lf 22542605918217) (lf 1908841) (lf 1144046255204073507) (lf 91262820859924)) (node (lf 34638307680295) (lf 13946306041455445884986) (lf 127554154201108) (lf 1125990074983792676))) (node (node (lf 1188972293469110281) (lf 15503777927) (lf 3547567) (lf 9076689871766028861448)) (node (lf 1270046982769172490) (lf 8120901657) (lf 900799095143686160) (lf 1107963581577723918)) (node (lf 12550791341) (lf 16913399980) (lf 756690504405811228) (lf 1126008766681628692)) (node (lf 12416622745) (lf 1153061709118619838) (lf 91270270042150) (lf 1107976775717503014))) (node (node (lf 24740957921293) (lf 15638012041) (lf 3318163) (lf 9224011624975863758860)) (node (lf 270367) (lf 2056347) (lf 837755297094647836) (lf 747675606824828942)) (node (lf 12819226791) (lf 2007157) (lf 88519813005320) (lf 9076536759274302636058)) (node (lf 12685107381) (lf 3260675) (lf 1108000967859552338) (lf 1044950569250865202))) (node (node (lf 1187857) (lf 16174948497) (lf 3309935) (lf 738667308058443788)) (node (lf 94569275629700) (lf 1777873) (lf 95662612439086) (lf 9076842997451894620174)) (node (lf 1378131176279400482) (lf 1684415537923154006) (lf 1098966829160628236) (lf 9076743924857162055706)) (node (lf 12819292319) (lf 3178773) (lf 891787497707831304) (lf 9224480049914646020200)))) (node (node (node (lf 11208302727) (lf 14228717700) (lf 3440941) (lf 747672308289945608)) (node (lf 963870386419810438) (lf 65426781003847) (lf 3416479) (lf 9224263826554996965388)) (node (lf 101716168335525) (lf 1621357445551554600) (lf 6641530507245635469328) (lf 1098969576328445972)) (node (lf 16577405111) (lf 139105067229371) (lf 738678859909857306) (lf 9076689887159191650340))) (node (node (lf 110512261243017) (lf 12101532535098593321030) (lf 3260743) (lf 9224317867551502254088)) (node (lf 837756402579759250) (lf 14564384921) (lf 1116971880478433296) (lf 7305604285601620901902)) (node (lf 1417261) (lf 8523751471) (lf 9150395794262824747036) (lf 1126015363751493652)) (node (lf 16711622809) (lf 1056893) (lf 108862456250418) (lf 9224263840848648126502))) (node (node (lf 9887652997286160605194) (lf 1712271) (lf 3195235) (lf 945832893064839180)) (node (lf 1319069) (lf 8389369885) (lf 1080949679992627228) (lf 945833992576712718)) (node (lf 1450033) (lf 136905641320661) (lf 1098966828892192776) (lf 9224119719063502241818)) (node (lf 12685058221) (lf 3350935) (lf 630578717978099720) (lf 1126027458379579442))) (node (node (lf 7674566190327676371080) (lf 185823237136450) (lf 3277173) (lf 9002749775282748817420)) (node (lf 10846928735012546469922) (lf 876611) (lf 1144009971319988270) (lf 891797393312530452)) (node (lf 31339638579237) (lf 135805189939383) (lf 1125976881314611212) (lf 747687701452734500)) (node (lf 17114325151) (lf 3490073) (lf 1107960283042840584) (lf 17114325151))))))
set_option maxRecDepth 524288 in
private def p15303 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x215a17ec8230949085e41188448417208c17e41939046085a0c8c19304160642465c34902d623260a28138918f208c09c810f022605140d78216918b070c09e48c3808e0f62460c35d04fa114424042ef88ca09f2176c13f027107ae17681eb05dd073e0e7813a90c3039c43048bf8236040245ec23b089d22ee15781a6917305ec21287fb103922de1f7806a88e311c442f48b580560442459c42902ed15460a781388a9f009c087441381ce104c40e43bf87660efa2a4c01f00190cfe2a78551067e1522458c02b04710dde1d98376871300841c448af82320402456c18901d9041614e81950209207e40f8178915720ec080443b887608b2454c1510201229e16982d503a1229602583d89147053409c446181ce1182450c2ab0471207e40f827c913f03bc1c9c4090ff6040a0d9c1b30725227609e8073112d226e00c8220913300ac089489783f6035244ac03f037602a2195c23b0655224e14f822c91230afc054488f832a0442446c1df02ca085a2b9c5730ae2085a07fc19b01fd222e04a82bf0561222611e844e910f0a7c078456984ae15a2442c1b30721220e0a787f89103046c081487f852a21f61458009044921ee1868127033a044243cc23b043921de147827a808b004c0224813851a09f2407c02b092d1ff608b80ee8ad3004c11144978616091411c449384760a341114487822a044223fc38706b511f61108225047611ee14680f1087710ec13d42e9830e05da0f3c2e903ce032a23ac23b01e111a608e80ee88cb1144206445b8306113222bc185089b05dc217c81301e50f1600c82248783091c0108042877f086c22641ff878a07fa1c4c01308b507561df81d484570f041c440ef81ca03ba078c219045503b607280f081b3039407640a381b2028a002c42f000910b6217842c87fb10bc1fe440588ae10121fdc45707f50f9e22b83e6884311ec210443788ea11fa201c47508050fe623a83f887d7121c1f543e5892e0f92219c49308f90f76249846886071194181420188660802002c3dd000909ee10d827a84ff086c13f43cb81d2203a0bcc0e902f1040e073810281ff039c07f410181ce0402116c21904590f261e485688753038c1d443c7802e018a1dac0190445018607283b4802b0054030408581c6021203fc0e300fd020e07180828103038c04040c781be031a062c0df01890d261e583488153038405443bb878a0eea1c9c3c907250e461e4839081ab037406a43b9878a0ee21dbc3c5076d0ec61e383b0886b080421b843488e30c0c3fe847086ab0d54183485f8662217a20dc219083521d63ff84088837039c20d4873838604fc09d482181d22082438c01304b121be0a6813a807b04d401e807490db056401281129007073c09e43d586620ecc1ea4229900608a21fac45707e9101e072840690d70a7404f4831803e20c21bcc38706f121a6044809e891311d424440f381ca03ca24dc4750935219e009882882f703a40bd444f843208a2203c0f30606113c203410584320412431c48708e112661d9839a87ab0e6c1ea849887b7008c431410581ce0f6c0824865829e0f42226c39b089a09fa431c087019e027a402c21910092186209810290bf0ecc1a1446f892e11ba233c4670605217600d883090b7005c110483d81ce20f2400c23b06062004114436186c20c1a1d4c16f0101032e06f80ca83ab07541d441ff83fe0eec1dc885986a2212a22ec01308b9215e15d826d05f92156011807490a706140c487248837106c081485182b204f2427c18f01f521361a5884b86120c1a424c2ab012d211e0098247044120e61a58306891f0c4c183445b848e01121ffc48f08b60ffa251c0250019121624b848488bb095c110445988ba0c0a222c47b0889113e249845c87af09fc002844f08ea0f5a1f1c49307c5106e20d883904550ed60c480f28193037c06442ef85de0ed42518458908b037c17282fc90870d3418345b585820a6a252c26d091a0bf424fc2c1044912361708224886310c41004385846600321c1c383060a0e121f0c3e10919107624f841c8943108423d84a0894712942514569858e0e4a200c4870801159e2b48567042d16ce2d985b5042d21061a88306907f0c3418343f1890e0fc2226c44d028f121c24c4061828e018241ec4130201117e22f83028883115c220483b902210421efc3df083520e61ef8442905b086c41643ef892e0fba41bc2ab0052027a1e8c0e707a2041241ac44108ae1062419c3d7000920c6009800c905f086c14f882d845a09fc21dc43b092e112a1e6c3cd0009205e0738816881f0f7c207482b802e089213ec21b04f92026002880901e50fde24983f687b710641ed8441045902d602480c101692076073881c90530074006445188ae1142231c30304fa118c413c475089d20960ae813c90470f2c1e3833488270c0c209849708bd208610d827f02f6207e2288457085520760a881049037005c00643d188260f44212817a903303040484817833605ea40ac4630605204e21188118926101a407c18502f10fa624983e8885311d421443d387a60012406c30308ca0f661ed83d90009202e011800c9013101c24983cc900f006c0064805845a200e21d83d1079f0f3c002480188be1ffe24b843a87ab0f54230c46106051ff624384608ff7125c20947f981ce04120bbc0e902ed) (q (ReplayFast.packedGroup 6 0xeee0d5822a876f007404f437785820ae411c427584de0d220d0c311108104a601381a10225048e13a808280db054c09b8123027204ec03680f502ae06b4094437584de232a1b8c2e3066907ce0f983b886870c24465403782d201bc040401f806e007c12541f383fa07cc09e430183ea23620fcc1f9076d092e00c81bf844a226c16082e104da082a0dec1490679051e422815c8253075c0c9412587d20fb205cc273069101b6091830d01ee001c088403f83ae04ea01bc0e501d2039c3bf803f062202e40a38111006e184c094811302a6007c0ab81250326052c09d81dd02d60cea01bc0e501d2039c3bf80b9007e0c4443686cb028e044c0a78111022a00dc03680790cee01dc0a6801700c901b6000806b00720f8c1f6403781d20394073877f007e0c4405c814702220454089814f10da1b2c03680010476088400480170cee01e403583ed07c600dc0508094828f039407480e7004e1dfa01fc0e901ca039c3bf8027028e03a407280e70efe055c1dd81bd01ca03a43ca80b9007e06fc125837106de140a0dfc1bd01d203943ca80e70efe051c1d9879702ae054c05c806d003e03240c981bf013100fe0de814701ca03a4073877f029e1e5405c806d06020d0c28984770a160f9c3c683130472026401f81108497141c28883750a3506f60a380e501d2039c3bf815902ae054c3ca80b9003e0eec1258313045e04441bb8797037a10f43c8816b093203240c981bb024a184c261850d099200c425f82710105130e18c850f06e2140224cc5050a2e0dc428a443d824e03240c9437781d20394073877f0172092c1898111045e051c0ab83bb053a0564365814f0f2a00041d9885f0a1e11dc23983f5091201ac1bb843d0252049c30980311122132a21ec0e501d21e440b583190a2d092e14e814701ca03a4073877f02b2053c3ca824b0f1906f615e8111037a210c1c8414781d20394073877f0f2a130c01380e501d2039c3bf80b909c21e34285822d087a051c00f8301021a04f41b381c3039a12643cb44c381ca03a43ca80e70efe02e4270878d0986142e05c806d01d20394073877f053a0a7c3c7802710d1130e07280e901ce1dfc05c84e10f1a08b421f88270a161e3c261827a8a1702e403680e901ca039c3bf802701120434272c1bb01291386189889889870394074879501ce1dfc1468027017203a407280e70efe04340898115024e06f40da8125060a0c4c3c883690c261e343c9823d045a0e1c467832089570b2444a40b981ca03a400f80e70efe02e40368159004a235425584c3021e0d9c0f688508987042409c81d911b605bc0c944ab81d20394073819d0efd072618688428173039407480b90f1a039c3bf81a50f2a072424ac82f0f1d072607480e501ce1dfc0d2819d034201b400f8089095607640a781c90276078c05f874f05a60394074879500da1e5c1db83b309ca1384057850a8393039407480e70efe06943ca8301038607243cb854b076612541cd41d9827a076409c44ab8326054c453813c893b071c05f837b83c604ea125c22d087a218c42f879704c60bdc16982b0817302e407280e9003e097414e824b089609fc3c782a3059a082a125c0e501d2007c073877f04ba0fcc0a7854b0f2e0b3c153820a842f0ecc1bd40c98296072409d403f822a08ec07280e9014200fc01d8612817303a407280e70efe00ac189823904da007c1f9814f02a6055c08380b9042e082c16787970772091c07480e50d96039c3bf861301060f1c33b807909860ecc24e40b981ca03a4073877f00560c4c11c826d0d96000417882c70492092c3c88613010602e423b83f500d601e40338676817303a407283010682019c33b807909560c6c25f4067829a21bc03381db017203222a5c0e901ca039c3bf846f10be12760d2879487e70c4c015810f035e04f40f6836791c204f2036c00101d203941b386cb019a127409e814f00da0fd423b80e70efe054c1f981f701aa152c16b879510be1e5a1f9c01f01d20394073877f06ce238c0ab8897019a1b2c0a782d707721e5c16a878f093a04ec013808702a6000403683f307ea209c23b827f10be0a743ca809b070606fc0a5819291c704f424ec367072f07c405d80d486cf03a407280e70efe214407280e901ce1dfc1cb811502b2009418081c311c6049c09281bd036a06bc3c8861302260c1418983110f1a1e5411e88e508d612741b348e58882113a471c1f101ca03a400f80e70efe0e5c0ac88e18272237e0b681d903250e5e07480e501ce1dfc0ac8025003e043446d8851027207640ce814503250d9e19083870f260d9c1d383ab0f2e0ecc1cb48dd82460c3419648db821a23660f6813c8287050c09c48d1804a235200fc01f01d2039c2db88d1004e129e04381218032003200fc0e901ce16dc468801f0ab6037c07180150ada16442d180270182235c25380790b0d007e07180e1003e0044090804091af038c06e88d582b201d2469c009017d234607480e50b5905ae137816b0691233e220846a87cb002400387ff07ca1fec078803b02060a74050819501352336042888582d204e21bec37d1109223604482ad06a60a2a165c2cb037e02a20bac1750109215e16582bf0705152e0d2815c8a5714ac2a5808b0a650276129832c81330264005809c908b04e40f7813a9047208c44644a59046) (ReplayFast.packedGroup 6 0x6fc0a4820f0426213a074c0e907b123ce198860e837f00240df48f185ea0b62255c30f0016021c25540fb829203ea477c3310e450f5e0c383d691db0c3c42048e9902a122410b41b5836a208a467c19b11c5039e07388ce895712ac26188e9112d23ae0c3879c91d312ac03984c2895706941578575022212ac04c415b823a236201fc18d02b600fa457c119115d239e2bc80ee88e30cc423848658272070c43248e5851e09f2286c3df085a1432225c04b0cd903960c180e504320f64225437b829e21520edc0470d75031606281db06f5238e20c842b0a192386215817887270e4c46c48db830603ca46cc18301d923561c980ec919f012c406444b881a10ac225486d830621b2452c2191149233614f819b117b22c408148bb8232103420c88af81de15e445748b38856103423148b18b02106244cc113035e043a44ac2190a1d2246221822c911f056426148258f22046c3bf440f881e2092441c11d0b43152c2d0487b88ca22b243ac875089d21b60bb844d084a04fc3fd8883027121a622180f083db07b40c94849874207741d844e5804e06742728110810705a4041484581da22cc205483d83fa0ee21adc43706b520d6206842b105303b408a888f02ed20962168462900f0cc435c480181ca119c20781170ffa15e441e45a98052092415382388b431034076458584c60bcc1388066854b0a941454581888208b2007c00f105115f608b87fd020215e609f8550849b008412682388aeb0abc2b5c0290471159e25f84668acb140c3fc4563902210a422543d7838a207a0f5c0e907ad035e06b81ea8ab303a4287454b81ca0f6228ac34f0ab112fe10c84be89c3055c46d43f3810a23321ddc3f309c1050e0a981428263009428a412f8262084409742df856e0eea0eac2df03a9130e013854a86fb00a426142bd862622c213bc2bd06f905d613b81748ac3009c43d4559852a0a2c2aac0090445153643184148a970c440d281128a8b0b8c1d8439f83ba0e7c1d8432382e60c8c13a454186220c1a298c209042a2092293c56500f21562292c213041e063a290c01705fa088228dc443089d0dde1bb820a8a2f0b14054451582b2043a042c16f0109143e025800485330a5c14c820a897f039c00244a784da08e20adc1df031905560ad81550325118e0c1844b81e604964398178820b011c03c806b024a017a05ec00f100d01c610d846280c700240314001800201c4082828d017a09f422587ff117a088205ec001017a01c2082c071000202f411240d981ba03840038009012d02f606e80e1000e002405e882c80e301c425f8517020a00ac28784a701b1121e0a7885e81b301c425f85170a2a12fc03885170a360004287801b020a0c4c01580dd01be03840c180d9051a089400480bf038605e42158451017a09fa06cc27d103e112422981c3102210b409d8177027e065424380d88a37084c10782150412159c02385848a2f038c06e88d0817b0a7404b407180e2098410a820902ba12fc05e45158ac6011c2c04513907622a2038c4bf0b72038c06e80df020a15bc02485a50b7e01c42b78049010e1692038c0bf0386215406e80e1029e01c402983d0817b04f428780bd0a23084c06e820901c200a404a88bb012d143e287804700961592287c5610092160a286c7f902f6140e0a788c48993025404c802905610efe19883be867f03740708027010e069404a41058ade011c2c4404d832a026200dc56d008e161a008c115065900060828011061212fc109820f042a0824026833f04c2143400080030092013c00d85a705ae1764198880105f20bd414d821c80370414008830900350cfe19f8049008e140a19fc4bf0ac2012c264404d8ae6006e1a983068023143425f821301c6037417a821501c20cfc26480470a062344026801b0a1604b400888070086089414285b4809b0cfc25f84c9008e140c130804f05f20bec12c804c8a1b041425f82f905f6213419f84c9008e140c130850d04b2013c026c04d0a1e0b542d4823d0ab1013e26585c8809b038c06f804f0a4e01342a0450f8aba08f42e9450d81c60374082884d067e12fc26480470a0623441308213042a038400d850b00ea0454096814f0022201c021823b044a0a142e485bb0202141e41a844e867f12fc10980e301ba083c17d82150412038402580490ac215cc13088d105a615bc2b583b906920cfc03a814f0a0e142c08a812d0202004420c8043088222f2285c0e301c2004c0204507809215ac2b7857505f2084c06e80df05f608542aa813304b2046c11e8535015a151219fc56b0ade15d417c821305f6085400d80710aaa04cc12c811b047a0cfa082c4bf0426038c06e820f042a0824082804b009215842b988d105a615f42b585790046038c06e80e100ea053c42f847907be1fe40ca80890129041625f80e301ba038426480470a060984468850705aa16942d0802310aa022404a814f020a025a283c5c9042608240d382f901ba0384113850585620262281c58b05aa160a280c23b0085132e16a85a48993084c1078215041215cc16a8564885f10bc0bc44c381ba03840448848897f038c17a806689330ab40d3447781c603842a68531005e1492029c1950129013e07180df009e014c290443d8362044201bc271006d06d60da81ad02210f9e06782e5810e02fc065c2e50195))) (q (ReplayFast.packedGroup 6 0x23a026c1c9006a0c24421403585f2084c06e820901c20ac40d38098806308640264011802200c404388f1006a02b41878842815b00d401880870022084c06e820901c202b40d38099046a023a057c8c502f100d6018808711e200d400580090022086c17c821301c6037417d820901c216940478121013202bc0d38109061a042c020807504b216242ac822308a6204a057c2fb042a02ba090c2f905f6085415880af86120d2447c4031806a0374070803102ce0262018c0af002200d410d80dd01c2065413b81a50b72048404b829d06fe00c4047412180461624000812084ef0be410980dd04120384158818d834e009c04b412187b2237a057c011006a037407080290a22025404b829d032a00c4056c8d711e100c606e80df017e070c4104011806a0be417a829b0062164c008858d078a16641078213031e038c06e80df042a03842c781850782155c05780090242165c09a811d0a8614cc07680ad03a61032090c245044502be07080e30782155c2cc8185005203742888095012e0c4c0ca8277108a045408e8597048a0cb2008c0290b32037407080870a22025404b83130956065414e82770b3604842c7818502ee109424283790b2e21141228010806300d406e80e10062021c05781870b9a00a40bec09702cf0a7400081ea815f021c01a80dd01c2024c2e68029012a025c0ca829d02ee10ac228827e8127021c06e80df051e02fc0e1881e8063083c109818f05ea0be414d803501c600c42d285ab030e0a3c29180e301be0384130858307820f1c2934063811609f2018c0350062061c0c180630b61022e002845280c70bd417c829b078900c61078213031e0bd417c829b01c6037c10a80e100c60a3c2e683c10abe022c294851f005e00c4295853b048a0f1409a408b81c6037c06083c70aed018e06e80df0a7a151c057881e806b084c07180dd041e03842e480350116065424d80870b4e23c42ca88d7078217540c7855d030e23442c5809300c615c2049c0e301be01e4060851e8117165407080e30782157401a84ab0052084c06e80df041e0854104808b012e0a7404988d711e2206c2b988d10b16003405f804700f200640e185af031a05ec0c184b302070f6421540938bae0c4c17c82130baa0e4417484250846121440883790ba6091446e832d0b5e0454456408b806a0c4c043808b011f210c478408b806a12ac2eb802905f2084c06f820f05ea03842ea829b031e0e441748187084610cc0478093092e174c1c3847f0a7e022c297408f81be0384047403585f2084c06e80df041e0bd410480e10a2216ec00480870b4e16540b385d7034e066c04c822f006a175414d818f030e023e2a9852d011614e201ac5bb0336038407183c10aba084c10a8223051a00d408a813302060c2c20b842902f6071442185d8806b11dc0be8177084a10ac3fd83fb020600d4047416781c2038c28883c10aba165400485bb0426037410a8575055e09140b380990ba606544408417085205dc0bec17d030603e42d7441b81c6038400980410086095c20d45cf800a21a2026c0870b4e002c0d080e301ba16ec2e7858b00ea053c0268001079d173e0a8804b009a0f3a280c37d055a173a255c02b01ba038425582af012d106e10980e3042a038408a81330a02106a026c0dd01c21ffc3fd822d0ff20a74026490f889e0014221406381c6037c03148c387b2103200fc01f1185074e00f81d28453007c11448e9803e23a22b3c01f0acd143e00f850e9013007c40448a5803e229244ac01f11290ef600f83bc901b007c4064071803e01c2238c01f08e10f5600f83d4879f007c1e743cd803e0f321e9c01f07a520ce00f883288cf007c2334815803e205222cc01f08b1117e00f845e800b007c0024805803e2012247c0e301ba234417d848f04c508de17d823704c50f6600f83d882cf091c122813282270b1404c41118222059c08942bf857e0b14145490d84b2004c11243b185720b9c10541f783ee026a0f0c1e107611286011809a83db007404a41d5835a07b20e9c21b07b1058614788ad00c22064048835d02c2074c0a084a103a90f5e14783d68737217c1d9839a9217069401381109157045c45580ec9213054c464437786ee098a24dc027012911ce00c80f887370e6c24d8472920f0b8c16c490582ba059409d410d804a0432481c339066a079417383b092030d3c14a828a845308f411448f585c20ae410548df883220721dec21907b107ae10d81ea81af0ef406b43c180260f0243fc34f10fd16a618585a8849b0c2c1264575861e15d246bc34d091d049e012830d024d04c647a8130866f0eac19e432b82920eac19b41318ffe1fec227832b0201049e46b815910a204c409c81cd024e237a437c3a710dd143614f819b0a1a2242437c13f06790c0e00f830284f70a7c13d43bf853e0efa1cfc8ff10de0b8c1cf48ff829a0cf247ec2f105b115061a5854091f70cc43df479786621e5a3dcc3310f7123e61d58334915f1fec40888ae91cf052c0e3813a90db066c436486590ca04ea41dc28d10310cae08a832a902f053443783a1067915962b2881681ff239c40b81c3027604f409f814f01de20ec07f48e7884a108c3fd881111ce03fa47bc14d067123a619888e891eb0d141a0436b87560daa470c19b1039213e198861c81d303a447041bf8012) (q (ReplayFast.packedGroup 6 0x22d423980f703ea000207cc0f9044108de136825883b701240ed423581a6033c039813d03b20742111c825022e04743d9421f8e16046c3894215823217ca027c117009d07de0fb80d48427084c0c181890fb5084e3a081850e51083e0fa810284170c141454093812e027c16280928413008c067809683d700a445041d58662104a0dfc1b50c2618640c385f0836b06d431581890be906d60c281830bf9064e4588100800300040da418f80020ec20c6c00111e905f600081d482ef00041bb416780020a620aac0010a4104ce000815480db0004036412d80020d9a090c0010775042e000824a8213000446341038002208a07dc001094903e600082fc81e3000410540e98002064a06fc00104160b9c06f400b800e002c071c38504410386000821d048a090c120820b05c6037e19a833d02e202e206ec0810752221206cc097012706c4054408b848a0882031c009050a0892026c13f066d010613e844f051a21e201ac21b051e018a018c30b060d006e1f183cc8023225428d400180220be410980e301be0bec10a80410ab6006c2df82190b22000404380890b4623c42e083c70ada012406083cf0ffe00c444385c501e221642db85c304b204cc08d8534806300440008089010e23c400d85bf001201042ad82f905ea08ec11e82230b86013414d40018022006c2df80410ab60be417a8001047608f401a85c301b200c4426884b04460d4c14d40018022006c2df821900020f3c3fd80dd01c2024c14e80d9013200c44058195034a022c2c340938022006c2df82190002173a01ac29d0022006c2df8001100900c610980dd04120384018401b80220df42e080e101ba00a40498097053a098407180df078e006c01a4093802201042ad82610b0e0df42e0821b01c6037c04385910b46012c1e783cd078e0fbc1f4856d00f20304035805f8af2017a020c0930272053c008801d05f2038c06e80df01c20f1c1e080130ada16fc0068041010e022408a85a311e2012402785b70342041c282404f8432013c08040938022024c0a485ac8127007417c821301c60bd410a80e101d6004c22e8225001a01040438089025a23c414d834d091d022e40e85b6809f0f6420c40358436022c13f4015816a10041e94011802a00441be808901ba038401a849b032a132c02781c505a61742027c0e301be05ec2158405078e164c05a856e806b0054008837d0126008c2c485b9006a09e416985d1009e071445c40938022022410980dd041203840498096806b005400880dd01c206540cd85010131005600880890426037410480e1002a00740f68013012e0ab42a481a6802b0054008820f0412229a00ac01105f20df417d801504b200d404480dd01c214c40138097050e20fa06bc2190b9d00d600880890426038c06e820901c2008c04b8095055a23440d34031831a026200ac015006a035c008808901ba038407482ad0132240404b801d041e084c0c78001032a0d4c10c8215109604cc07c8103006103a600a803501ae004410980dd041203840d380990502087a06bc0110112084c06e820901c2001c06c80938932025201ac011011203740708027093600340ca8019006210ac10c800107b100c60bb817b05a600c40c1859d038a1632018c213041e085410485b3038a167a00ac2d500230044049803501e216ec01885d504320be410980e301ba037c10782f5042a0824070829b0b2a035c07485a7002a15cc02483d9097e10ac22182e9032a02641da829d08e903a601880930baa16540c380110432037406f8087017e070c00080e881af00c404985d50b2a061c1078213031e0bd417c829b002200d407885bb01ba038406b801d01f6021c04b8095053a065420d40fb8126004401a80f10b760bd401882f90536083c109818f0b2a17540c380d7003a16bc2d380fb022a142a07dc0e301ba22b4204840d0ff6229411a40d78b5e035c2ae40f1867e068447840d78426037c10a80e101fa045c095852a815b045c2d0409381ae008c0058007015a00d401880110432037406f80f1017e070c00085250126042407d858e8213040c1e54093830e024a078c23701e1035e01a80310022089c06b808711e20684078830905ea0be414d800904260bec10a822304b2142c0df812c81e3210447840d781ba03840be40ad81ba02b40008011006200d419f85bd043203841ec88e3032a035c04c40ad802200c4056822701ba0bec07080f10216025a078c031006a23c405680dd01c221041bf8095004608da06bc29d03d502b617c82f500120a6c11240358022089c01a822701c6037417d88d104c5023e1b780d68063004411382f901ba038401880870212023c011834b046e0c1a047c0310696021c06e80e1012a025c1bf830680630044478808f01c203740568099053a048404a816710860c4400480e30062010408a80f108fa110c2dd83df115208d6080837b0b1500c642183090012089c17c82fb0062096423d822282cf002411d822300620a3421d41218022089c17d810a815b004411382fb015a042e0118262815b023c0d288f10426038c17d821501c202b400980410086095c0968349065502b604788f1069a004411382f905f602b412c830706fe0364110408f8022089c17c80e301ba038415880350132009c047810b00ea0bec1138262821309dc26440ad8612) (ReplayFast.packedGroup 6 0x31c000816b01c2059c481400180020a64085805b092e211c12e821b01f601d425884e702e600bc01984c709ea038416280de8003055442380c7043603ec015863f0dea097403a86a500fe01e42588001020e04aa000c847018e086c07d802b0c7e1bd4352807904ba01fc256805b0016125c3f9811b023a1f1400087a88057044c06380fb00ba09740aa807f0056016c083800103f2086c15e880f048605ac0d9817502ee12ec26084bd098a12b418d836f0fe105d610d81750c7613ac28c831b0a3905de10d81af00f21bbc13481770d9d06be10d86a30d4219ec1d98177823a13aa015c05d062600ac12e815500fe044c06381f9043603ec03a889900b613fc25882bd101e13e4134817500f20f24351836f09f90176085811300ba07d40ae8211034d017607d807504360dac185815504ba04bc03f84e7096201740b980790d0e046c3504175876618f20b9c6210c76046430b412b80b60062089c30f06d5031e07082d700b609741c380c7112e00a442383770125031e07d805b05ae0b8412e8075070e13d41bf82c309fa05540148075043608e40bb81130d421dcc06382b90e71044e03a8319063a13ec19184e681f704ac13082d3022605d40b9812b018a03ec1498215027505d60b9812b018a04f41498214822705cc09582d500ea044c46284f303b20a141cb81d1060220da089c12b02e603ec141833b006205aa07dc12b05aa225c0b2825d02e6031407d8387057a0574180811282e704ac12e82df05aa09840b98174832308340ae4175854615ac182887c82e70a8c118823305920c1c144817183ee025a095c2d300ea086406c810b011609bc16f826b043a094c0c881ab02d613c205cc1c502f101d603a80b905a6022c05c80d9852a036410e410f84be03c205cc075066a02e410d821900ea0ce409f83a7029e0bfc085813d0f320e840e1872f0fd20e6424887cd1022236a05cc14f0172038412e813d02ce085205cc0750669022e19c833503ca151202ec6d90bda046c377405780ae12e4254805d095d006642380190216022c0974019800e006424b812e80eb01d407b8377113605cc02d810f04ea117411082590256001c0d7809a80eb043c0ff8017002600640ba817100ea086c10c86310f321eec10c821b0d32053c08b84e9095a076402c80cb099d01d603a8273029e0b340788253119202e2112c30b119501d603a817183fe001c0b8826f05020d2203ac1ff0026005c0ba8007029e089418b821d04de016c170826304d601d40784225874a09d20ffc1ff044105c60b8855083ff08941398386821f016c0a781ff01f2001c087830d06e9082e105810e83ff03dc15e8173029e09bc13a832310b6088418b845d043a05d400382e101e205dc1358075856601d40ff80cf047d03ee15180c481b30b3407d887e813f036404f428180b6125a135c29105bd09a637a83b30de508fe10d82190e5e1a643b580c70182137427184d905d60a8422a8445047e09a413584df02ea12a2128c25101e1092600b833e818b097416f405b831e031202bc05b00ae0164277405b89b6016c268418f81c209740c640c58492086c10c82810562055434c80c50ed60b4407880fb07620ed412f826f04e218c414d86e7066a01e44268363097a12dc26083190fc50316055821904360a04124810b0562055439780c50d3203040c7834b0f9a064414384d4831f092414082b10432086c3cc830710960c443f187bb0232133c191812f066a004c1d8818f04490eee28484b500b2135a140c24905be0a041dac26d04390ec6128801304410ae606084d284930aec15c821c84730c2c25382490471084e023804b0cb106d610981b48493092407843a986f6089424682fb0535044e15c8112874b053c464439b853e22421c9c40d083215f21c8c8c30ff907760f781dc870f0b8416080f0870b066c2b2401b803600ea1b4c8ad08ca21da0ddc1bb08790cde08c833711b10d9606480e8869b21ec47243378a961032196c11b11510b7e16680f081db0474076421f8432243a104c08704110856171884882d308642b3414782d2051a0e0c1910381028e15b80a2838304bc0e041ab83fa1f44429878c814706ac05182de83fb07f40c181850e6507f6475870e83bf051407441b9842a0da410f4103865a0cdc1a683ab06ca06e408141cd82e20d22081c1df028a03a40e683a5027a07f4081437f859e097407840a387fe028a1bec029094d0dee24f822086f30cc41cd437780120882177c2f910de0bbc030436b84c2002c12e80e105c205da114c21904510da608b811d0e390d9e3d281870f1d084e08e8212842b17ec10a85f086bb1c4439d81850e4d0d4e40c835d07fa120a19fc221105609b40b3432d869a0daa195c2cb01350c9e10d845885fb086418142fb84be059a17cc28f0312230200ac04900290bd6182836885d3008c40d406f84e201ba173c04904320052157c0cd10d5075e198830282fb075c0be420f914605ac47b4083801203e2037c06f010506b60d6813d041e04ea14cc313116909de11e887508d1071e09d81390396071c13b42878f3206143f2427782a603a2091c169024508de0d780e8845f0aec117823684b306ec095425783a207bc09c424b83360e4a122c22510e20872120c2bb01e107760ee80e881ef05cc19380b8800300640158313021e)))) (q (q (ReplayFast.packedGroup 6 0x219409f82d308b6197a07fc04f01fe0a560278001052a143415082990cc20ace45d82a38882114402042a190b2198c14cc40f03e90a56027807700020a5434888bb08820b3c01b88890bbd0a5642c882f0d29013e000804905a60a54128810507f2013c10d82810542216439c82990fdd0a86024810507f20a82027c727009209443eb845d0c4e0b9c281804e85431fd439e82998206060c41d429580020a0e024827b800a07d6229844300810236169865e80ef00040fa808d00ee194c45d8441050e22242ed40778096094408383f102a2099c0f1821f00d601dc2f241f580920234128810707e207d416986ef02a2099c0f1821f00d601dc31d41f5809212fc22980b3844e098c13e828d0769023604688590166193432a82d30ca223340fa81170026176a059c08d10b2012c05980ff0502099616986a281ff0b4c34740b38096023442c80ff016507d6467844108a209ea07fc85900ea0a04206842b08c6198a059c695014322541cd408d811a012442c82d303ea012403a842b081a12fc046885907361b8c23186b6811b012442c810507f2023416980a1050203fc13381830c7a099440c40a18092041c1f8815104ce078c10f806b00ee189a046c049020a0fe4083840100ea12fc42c839b0506238c4488195053a0a540c180c1011a028405980cd0131086e03a842b030a086c1e542958092041c1f8815104ce078c10f806b00ee17fa141c049097e0e6c42c8049020e0fc40a8826703c6087c035862d00ef0454022c01d047601dc022427b84f6124c4434265851a15a20fac6f305021b7a07fc72704e61cf2000c8170002098407f837f000103fe00081f50b52099447682830092176c3268655022e03fa141c2510dc20a0437b426584ca044c02582670c5209cc320426986160daa0fac8470001078e02581f4800300040f18843073e0c1a0f1c26903c60a54024827903a6103420c842b0afa0ea400985f708c61892134c00103c62104134403790ba00dc1bb40018506205c0f182950092000214ac2790752197400985e1022e0d34144869c80030a0c0f182790002020600483a88003020414181e310ba097c4658339066a04fc1d383ab000218d417c85f681030a0c40b81e310ba097c16780f104a6087414682fb04fa06ac224808107ee178440c85f685130bec0814283902e078c1418269061209443748267050e18ca134c28303a6103420c857d050e09a42f54287802603e2141c0490096193a139c04b050109a602582670c4a0a0431b41e384e60b4c0f1830b061e205c1308283050e09941348650850f1a843f8828580920a02141c7d704ca1b7a0f1c2d30f9a0b4c13988170d32012414187e303c61cba141c04906121f9c140c075119d09ce4218355060e210413987e50fce1f340cd8457027e0e8c09d427384c22104421881704e60a043788651030a012404088470bd90a06025826700ea106447088470c7909ce36f804b108e099c313426980920942133c11703eb07d445442658096094212dc75106261d3212ac76d061e1dea128c0751175093623187028467037c11980be847f054442f42398196060c2b180de846710a4092423184321c1202ec34b00b906ee0dd8134843721cc0bb405d8716017210cc18503ff04dc41a4109804e056409481d9021107e6482813c83ef04fc0bb41f580ea10620f4c0af0185079606188af0195000600083908037000400d41e380020cda0ebc00111050056000801483ab00040eb41b38002075200fc001003d06be00088e881cf000407341898002143a0bbc001101105d6000855882e700042384165800211820b1c00107a904de000854a826300041e7412b80020f32083c00107a50416000883281f7000423340df80022052065c00108b1031e00083028187000422f40058002001205fc001080d02be2378130815b0a34038408f8ec2092c37f4085822e1c14125876681030004056407f8002200203ac00107b1010e08b804280e70a340814069912e025202ec311070220f4261405b9156102c0a78429015d01661478189115a0da446a840b06e60d6a02bc29d0499010e0008860806f09541284033858a0b04021402f83ee024a005c23d0a0e22fa001c80d000301d410d821905fe03ec000800b00060cd41a2826f021605ac3cc826308ba0d040ac863108da11e43dd881107be15f2001c00101f6086c10c80030ed6055401781e7074e04fc005869900b600cc1ca83ab0fca042c09b8037073a1e6444e872f018201840c484e309b612a426684dd08160d4c133843705b60ad40478358806703ec483800381f6086410d800102aa00bc0f281e70016059409f86990b96171c03a800305ae0ccc085872f006e20f43cc8137077600cc37380f90012004c05f8631019a07ec03c810500d203a425c84bd098a0b7406183ed035209940f4825b1022111c0778163086900ce03988d3075100be07d80010432086c0aa8699005e015c0f3833c805f002c0aa8036801704e407d821904360004005845d00ea13dc0aa8699005e12c402c84d303c6032a017c2710109002e03a84f701f6000410c821b02aa1a6400583350672079c2698059096205bc1388085010200ae00983a880170bb41378075039a13b2000c26104ba211c000815500fd0006005800100330c4c1b5400180b6006402d849704ba) (q (ReplayFast.packedGroup 6 0x89c4268255044e20b414e80bb10ce098c07c82f7000e027a05dc0d1017607e2117c85d004608b411a882d053a23f404f422d85d22174067849d04be0fcc42a8133033e0f6c14e882c83d307a410bc8310a820694013881b042e0a7404d82cb03e60e0a10bc22d100a10fc02388270cfe21dc32d41e9911e20c42a086d1034a130c01381570d5a0a3c1dc843b053a0cac1c1407980f207a2047c2e9011d01e600080790f1220bc3c141eb8092001203cc1eb042e017e418881b045e185c33d87110092030408383eb05061b3c03c805f01ed0a0e024812704521e8a117c82f05061a020f5c2d705421d4a0f4c1eb03d2085e00380f883d3206c10b87a903d219ea10bc2170f5a1c5400a8680842f0a7c448800500921a0c0e283be83d70a4c3a987a70f520a943c1822f033600bc367848b03d6085a152c1d3004e206c33d82a5008e09ac36742a581fe1ea2149c27b05260a86417875685270a4c4178155044e1a0402386d3034e033c14e849d11220f9c21681c302f6065410542939062009c40d882f0d02011c369826b819e08fe12f83f311a108be470854d047d07b614982a4814b07b41db80a50561082e01180cf11160f6a0b5c195055d03de03c88b7026100d601a870c80c70364045806304de0b7c131826b004a0874129822f01ee05ac1054015838a005202ec1a500b90a2e14f821684e712543ca42678e2a1d5c00a868080831ffc413804084af0124082425585b20bc417982e1048909361ba808a8497085419e421f8f221dfc3c682870c26000410486cb001605540a7825f046a0fcc42a420982a2002a06bc23d01ad07fe33a823d0092087a0fac21b0f8507be0c1871a82ef060c0ff4125826e10ac092817683d70a740d341b181d2055c09440c584c203120d3c20907b606c418081a6823719f408d85dc83d3012407f418783d2060c0c34191827204ec0f7819104ad075602380fe81c7011c00140c581c6002400382ab03aa0c1416a828b02e20b1406241d58012001c155837d03d60b540ea82de81c7022407141898662062407d4187830e1e1a0f4c70b030a1c7a0eac2c902e1048e188890a823303ac0004103851e0bba07fc07503a9023e067849d07cd021603a88b280cb05440f4405b843618d2022c1030dd500de049828a805f0f7c21683848057048c032400185a6205c000802f0cf60b5c3a9804900b61e8c01582610f320b3c01b82290c2d00ae000802f00b61e8c01587990d9e054400582870c2d00ae000802f0d9e0b5c3a9804511da00aa02dc001005e0b5c3a980450cf6012414088590f4d00ae13987a680030b5c1698001005e023c02d808500561dcc130876b0542182202dc2d700b5023e40b82d7000200bc02d82d30cda1b04023821b050209443ba8777109a1dca042c70110b221b43bb405b800200bc1698762805f205c16b80ff005e021402d874f0a1a1d5c1a8884b0eaa09e41d482a10026180a042c02f01fe021416b8666810b0b5c01781db04f6016e01780ff00b6098416b875080b70b5c07f802f0d761d44333874f008e0dfc12182810aea1d5a017c2d7005d016608b889e805f03fc02d802f00b209e4040405990ba016404281170542097c38188cb069a0cd41d58778810b0acc305405990ba216408c808f022e016442c825f059e03c4129834d043a0bec3be4059822e01641448084811f1814286860c80b703fc017826104f2016c015860680b71bfc3b08183022e023c3b8835110961db402d80ec82331bf42868706805f0b5c08c802f01fe19a4286867106a2212c159866e82330b5c08c802f01fe14340fa80470d8a0d4442582b30d8507d603a8251081a10ac12680750a1a2164459870682330b5c01780ff0d7a011c00282510eca21641cd8768805f03fc01782d70231074e04388668233074c0fa837f0b52090c32c866f0aea0464125867083eb074c0fa837f0b52090c35586c30aea046412586c483eb074c023828104a20dfc2d482a7048609542b541d38cd61afc0238281043609443b8876f109a1db2017c2d701fe1d84014825d059e03c41538243043a211c1bb82c5005d0456023826681ff205c0e98279008a03fc00081f50a1a045434085dd06a2212c33e82a184be232c0058335029e0e8409e411583a6012408a41f584f20a820e9c27901fe011400082610cf20124150861503ea0d4442581d30f36106445f814f027a232415ac3a104ea0cd2150c02b01fd0a5614681030f3907d633c82850f3d03fe0aa81f501fd09961d685b483eb00040278115897e07d207fc04502aa000402781d3083203fc12e828101ba045447686d2822b0a0408383f1000205440f18115071223b4340861b00d701e403540ff8d9a23843cf835110961e6c19682870c29013e024804b0c95011640b80010f1e013c022867701fe00ac30940ff8002012425f839b0f2a0d4442582290f21023617e80778882224a027c045000209843c64045902e00043c780010d9601dc027804b00021e440e98419009604c41f7815103c60cb410f806b022a01143094077809e00043c786cb009621643ca84bf0735013e00080fd009e1b2c3c6825d01ba078c08a82230712184a027c00104d21e32000c817000201dc027829501fe0b4c132808d0d42046446c84090102008c42e800d0bc608f41f242658542216413242a18336) (ReplayFast.packedGroup 6 0xb4c3594037802e006402085e90d5600dc188830d0d6e1ad414f80d70092205c3244037802e006402086ab044e00dc044c0490b0a192201bc017003200da020c019002e010404282d3015e016e36080490ca1010614c8016806f00141cd821b1082210c37c4019802e089c00c803705a61c0430481830082161401240418436075c3ba81c90ee500de00c80170096010402d8305061a023c0448805053a00dc06a8171040a0afc054408f8bf208a439c405b84360b4c421873a8083023c00b4019802e010400c831100b620bc383405b830622cc0928077008e016a00cc01902ee22cc02380771082016e0aa86708033205c42180188083012c44a844300820c44186805b011f22944594041914a10ac20688950886012c0bb8829030a010202dc8930e8608a42ff40418342210c44987468033084c11840178002010400c80170dba1f5419880e30b0a1a32020c0170032010435880750dd9010600c858500b60064020808100321a7410d804b0cd6023c16a8698811f006434e81030cb90206186830704c60ed4127826f06be0ca203ac18300e9016e0ea805a80eb0cc4119405b8032005c39b869f008e0212020c0170032016c19880e30081016e34f87ed00b60a1c31c405b808e075c0c1873680a7071413f817b02d602da026c20f0bcd00d64088034808b0ec41d58032802f020c00b8045009a0b4c3e6404d802e01143c686dd05ae20c43b08625009604dc20681070802013412481c90d1a1f3c392846910e602d2026c017008a1b7416b876100961e3409583f7026e120420683950fa21e340d581610e49011616b8121112e054c0ab831309ca0d9200bc083002d010611c865c802f000400c8016804b011c2254017802e1ac4012864f004e206a012c2d70d7e0b4c373818311660fec40c828d051e011200bc83105ae005c0c181fd0bee1bfc0e4804b0e6201d408e840d009a03ba00bc83105ae009400b804b008205540e4821b0d39005e41880170cd5010602082490bc2075c34d40259062009404285f703ae1cc4186884304361cca020c05b03ae086c3f54025808e012416b86be8043009416980250112009416a8020807b1f5c31382770f990096012812710a2242415a403581de06d40794033867a073419a402981be010406140258102098401a402182b20094251813d0212076418681d1040a081c27081f10079005614b821c801b0bc4158809e8003000416980148003005401480010042004c123826104ba0554006837f01ba00cc2aa40018052004c00580150002014c3c04029811e00a400a800100321dfa047c08f0052005400c82690126002c12e800111961c2c058810507f2205c070836b05ae19d447c828d04b603040c380908163000402582d70e99024e00086c8811f0984014c01500161e343cc802900161b3438782d70ea205d4229827d11ca0a52014c00b002a00a4000878080531e3407e81590212200c12d885103861c3c0aa86790092030411f80cd016210042138179051207f200ac00b002a03143d080930d9a0b540c48750802b0a1c0478029012600543c786cb0e9e012c027c00508a609f414680e0802b024c01480150e221ea43678753009607140828403016a055433d40158052023c04980bb01a203dc0aa80150d5a1c2c0f18269037100561eb80f7038a005402786750c9619fc14081e304ce213408d40f7838a04840aa814f06f204342f886ad01ee196a086c3d7038a005413385410cfd0346014808f0126180c35d80d10e9a054407b81550ccd03460908155029e03dc33340bb8daa187408680d10f15024e130808f80161e3438787a100521d4400a81550cf100a60e9802880a7020c2a44029811e014c00c80870052097416880bb01e2090c15380930439034601480d102aa1eac341832d003e1062086c6d50c3a05540908683029e03da047c26100a7002c3d080530b0a19e400581d50d99014e005878d021a1e04168808705d2008c067808f04be043c24e81c307e621540a7813307a2029c029410d82aa09aa068c18f092d02be11385848017002c16980ae817309c41f940af8016089c05780d9040502be03c800a814b02241a782cd03da043a03cc0d9049a0b34087829104a60872032c14f00c9013e02781db0ccd01a60a688a3028e019a015c06502a6239c01540658ac20c34094812d0a9d017e0ca819f0346077c432403582b2076409c8851006a0c040ce81d101d2033c0b788d0806b0424186815903b204e4428888f041604340e8816d040a07c405281348017020c005803500021dfc01381a105ae1d3c000805f0efd00d63c7822704e6019410f884d10961e4c045839f04de19dc1318035045a01243a7406584e6223c10b86ca8057158418681b08017020c0054017802e216c0a6802b1145002e03c800b06a20b5c000884b00ca0d4442582d70002219c03486110e9a1e14364804b045101a618881a50986048c0138111037601a2032c88f10ba18443a6878505d207fa005c07901a21ea419888670c2e002c36780af0f0608243d1830900c902be2618027029e206c07b867a8017219c30b87a90662223c17487830e22097c11a83f310aa053c00587a3061221340578367084a02e40bc87530386023a068c07903d208bc11380d10407022c137826283f3080c106815d03b103de02380f681a3))) (q (ReplayFast.packedGroup 6 0x72c005804680471b6c020868a801708440a7810b00260574011833105a2043c13080a70016009c0ca83d10005008e06780230216004c0438017005a1ee43cb82d1004a045c08782610202029c20a8097004e218c14e82a9032a22f43e980310fa9011e09c814f039e042c00988e7002e04cc000802500921ee41c983f500a20cc434b804700d5014619886e48093042c00988e70272073c0a78133000204ec0e580e9004a057c0e18017000622ac0248183100e045400b4049802e01744558117030205fc0808411082e204421487fd02821084198857f0af608040cb817a804f021c013402b8026050c0a48139027601b40de81dd023e03d40c5802a8083011c0428722802f042c00b4039849604ea01bc0350031006e062805a802f0cc400d8013006a009400c805b050e17bc2f3863f002e18e200dc2870035002e00587a08037004c01a884f066218bc31180250bce006c479804904a2086c14086430072191200dc03500360b5431f401b806a0b4447380ab04c218e4286801b0c8e008c04380cf00be20f404a8857021d00d602580058216001200dc0410c1d005e023827a800b0004001c01b000a223c00140058036044c00287af003603ac143861f00b61ec401286850e2e040c3da884d0f66005c0978223045209dc0f3805500a214da002c0050226006a002c01b006e216406480eb002e016c1d583ad042a0e740028187006a04f409d80f104c604cc09f838f089a065442b81c0806f014c47d803680a7014c198805b11de0a643e2405380b6031c1518064809f0124029401b81d6004c00d804f00ce055434280c704c2018c36b4067809e03ac009801b0f6e1ebc02d808d0f6101960f7823280c7011c09b405b85a6036403c8202809f006c0758013009e08cc0758183030e036438d404f8036013c05680e0809f006c0758013006e023411c8720806f08e438c4031819e121c014401b81d6004c018801b0f5e1edc3dc882f05a61ec200dc0eb0026006c012c8a311fe0b8c033806900fa01ba00dc04f05a6006c0758013009e009416b86870eb6012414481f4804b0b4c16b86870e361d6c0128183043600dc03987c2809f0cc40758013003601744778183009e1f1416a805d00c6012410d80a50f91013e19887c50db60b5402381f70321006e0aa80eb002600c413c801b05ae0b3c01a82630512013c417875d0d120124417821b0f8d013e38c81030f7900d617b826f076a23e414d401b84f2020c075801300620174477801b116621741d48451000e09fc14e81a7046a003416c401b86621efc3e5801b0db500c60758013018a00c43dc87b1102e1a1416b87590092013a018c0c501d6004c01883310f8a205c34382d70eb6012438d818304d2211c3e081d70c4100c602d8019006209741bf88cb108e03841468297067209f409f80350891006612e801902ce0382031c3310ebd0176198868a80b70c141b5404d859a043a025c119008b042c0004041819e00a201dc301046d00de01b825680732134323403787f22062019c13301d2034c014402b86720d2417981e1037900a605c8854804f033c0118094804b009402d4021809205a2001c0eb0005004e0108012803309741b582250115005e19a826f0065004e00b80030015004600c842e800b0ec4009822106f600cc02282651219000e143801105aa001400186df002e004416b86e5066200a2001c01105aa009c2a080170022001401382d7000600ac4848227010209d419c813f04ee0cc43ef402b866218ba001c003008e089c2c2868f011a1a52002c02b000a009c00b80370d66150441786b6806f009c0028017006e08e42a083310dea20bc37d4005800a00ae16a801080370a7c0238804800b00dc0138017000a089c00180470056006c01c884d00761614351403b844e010401d4039818e011c1138441111200e200dc0470036213411380c7047201dc2c286628037011c11380c7088201dc4448541003500ae113802b0b0a178a020c06502e500ae063823900ee15042ff4005802200ac002403b8b0a1a92002c0170022001401340398b0a1a8200dc5850d4d0016002804706ae006c0238227066200e42c286a88073011c08e823d04ee113c09f8439087e071c09d83e310220f7421481a9038600e401d80ed063e0c840bd80db00f60adc0c083c30282107c20e83e108620664115401b86620132002c227010204940c1808f000a0d5c1cd80410036150419887f6808300141cd83310a82191a00dc1310ffe0ef4235840d003500de16b8010804f005c113801105ae080a008c011004e005c01b80410ec500de35e804b008e05543344027804e004400b822700ba00dc36f405d8022005c025804902aa1932025c105104e02ca013c0270022005c2a080d900ba005c06c85410096089c11480810fba20bc3eb405d8c5a02843134027804e010600b8227006f0b4c0314027802e089c13182f305ee0a6c1da401b82b608f408e8887047a0c84051801a8033060c35c4011804e005c1138019002200dc3558585042500de113804b0111004607f8010803301d4008c017003200dc35c86010e1205d4221804b00222014114823b053a1d1418682190e92145439f889300ba1d2a01bc019002e089c01b80410d8e01242c286568083089c023804b0b0a19ca01bc0e5002d006600c8041006e) (q (ReplayFast.packedGroup 5 0x20e442682fb06860874122833905760b1c0a282f5009a0e0a003c00500960064005800f000a03f40fc810b00360a1c07c8263000e0bdc13783b504da0ac419a833906c60d840a28315065e096401d8050801f00140258202801700140258203000a03f40fc8025001604ec09e814502ba081418081fb05ca003c002804b0012098a005c84d0006098c1cb826f067204fc0088287076a0a340058183006a00f2008c00501fa07e402582d503a20814180800f855a223402985170131003602480038086001408580010006011c01488110ff615f414385f480070014085800100220034001800f109a0014008810b050e06fc016400f850e17ea006c043021600040208005023200cc0108031005210044088429104e1fec2be8017001a01142ff87070e560074007804f0cc5005e00280290ff600c4244802b002e00bc396850d11c2017200bc017021617fc0078663003e1adc13080130e6a0a742c0402f800a015401785f480ab001402a805703361abc0a8817280af0a2c40e81af00ae1ac202ac055019e016417281c302c50106002810b0002046400187450e861ca40188029033610a43fd817b103a06bc0e286b5053a004c381400d800a04643848005023200a43fd8021102215f4300800f0cca0104006805d8d72098439b40438036000c08580010e72010c426810b0e4e0d7401640438036042c00080050e7a1c9c0cd81190e7e042c02181b3035e17e4359829d001e197c00982850e01000e0018004804f009c030404f8106013a02dc08309410166041849c80ab020c05e405381060eda028c0830135003e041800e8027004c0d3404582e6140c0b1400380060112026c17d0359000e00181e48093000c11c40438006010a023c003064d010600180e6806b000c038403380060592018c00301bd00b600182328057000c07d40298006030a013c8110043000c06540178006031a008c00300fd00360018020801702fc001c0f9006a002c001801904c6016c004c2f305b1000e08580350056009400b802d004e0024003800b009a0984087825f046a0044000800d0052027c00183431072053c14e81171156064c0d54027806a002c011c2f1004601e416c402385ee0bc413180c505b100461b882d880170b5c19880230062002c09f804501de10243fd8101029e04f40e180270066004402840338016008c018813f008a144c0774031801604fc022802301de10340a680270216004c02e833100c61b6a011c00b029a009c00b80450216004c08b833100461ee2013c045002e00b4005813f11ce05340a282d10066043c0538027032a000c02c80168017073c09c813b0386) (ReplayFast.packedGroup 3 0x21600040018037001a002c00d8005002200e409f80270fc220bc3ec4005800e001400482f705a2002c08580150482004a004c2d1021d001600d800500120cd2002c00500960ebc16c4009800a012c00d800911960d1c0078007006e002c08582fb05620874192836d007e01340db805a801f00140258022801700340018007006e001407e80250096006c12f81f30016022c01c834311960d1c09f814b001e043c16882e1043a08ec008844f0872110c40880610d2607ac3b340118fa2040c3e6400f84a60e3410e809d031a00ec1c1400b84be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15303 : (runProg 6 (evenMask 217) (s15303,get4 s15303 0) p15303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h55 h57 h69 h74 h75 h85 h89 h98 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u102 := (R u118 (R u101 (R u98 Z1956 98) 101) 118)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u113 (R u98 Z2554 98) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u103 := (R (R (R u101 (R (R Z1920 u69 69) u97 97) 101) u102 102) u117 117)
  have u109 := (R (R (R u101 (R (R Z1922 u69 69) u97 97) 101) u102 102) u117 117)
  have u39 := (R u103 Z1977 103)
  have u45 := (R u109 Z2295 109)
  have u111 := (R u112 (R u109 (R u103 Z2429 103) 109) 112)
  have good : Claims4 f s15303 := ⟨⟨⟨⟨⟨(R u1 Z13 1),(R u32 Z1642 32),Z3445,(R Z6763 u74 74)⟩,⟨Z403,(R u109 Z2110 109),Z3848,Z6957⟩,⟨(R (R Z959 u3 3) u51 51),(R u49 Z2501 49),Z4473,(R Z7195 u74 74)⟩,⟨Z1312,Z3047,(R Z6102 u74 74),Z7492⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114),Z3531,Z6811⟩,⟨Z565,(R Z2211 u11 11),Z3877,Z7016⟩,⟨Z1018,(R (R Z2652 u50 50) u51 51),Z4758,(R Z7225 u74 74)⟩,⟨(R u75 Z1403 75),(R u109 Z3141 109),Z6298,Z7538⟩⟩,⟨⟨Z188,(R u98 Z1845 98),Z3649,Z6872⟩,⟨Z676,(R u112 Z2279 112),Z4039,Z7075⟩,⟨(R (R Z1119 u21 21) u54 54),(R u55 (R (R Z2810 u39 39) u51 51) 55),(R Z5148 u102 102),(R Z7280 u74 74)⟩,⟨Z1463,(R u48 (R u32 Z3283 32) 48),(R Z6506 u89 89),Z7612⟩⟩,⟨⟨(R Z294 u69 69),(R u103 (R u101 Z2016 101) 103),Z3769,(R Z6911 u74 74)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 (R u109 Z2375 109) 112),Z4185,(R Z7122 u89 89)⟩,⟨(R u32 Z1212 32),Z2978,Z6030,(R Z7435 u89 89)⟩,⟨(R u96 Z1558 96),Z3333,Z6722,(R Z7730 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 Z1646 96),Z3489,Z6786⟩,⟨(R u75 (R u65 Z447 65) 75),(R u109 Z2128 109),Z3855,Z6969⟩,⟨Z971,(R u113 Z2603 113),(R Z4519 u102 102),(R Z7201 u74 74)⟩,⟨Z1327,Z3075,Z6134,Z7499⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R (R (R Z1788 u3 3) u39 39) u51 51),Z3559,(R Z6833 u89 89)⟩,⟨(R Z617 u74 74),(R u75 Z2225 75),Z3979,Z7026⟩,⟨Z1025,(R Z2675 u114 114),Z4908,(R (R Z7242 u74 74) u89 89)⟩,⟨Z1413,(R Z3182 u54 54),Z6326,Z7551⟩⟩,⟨⟨(R u1 Z199 1),Z1852,Z3697,(R Z6884 u74 74)⟩,⟨(R Z720 u74 74),(R u112 Z2286 112),Z4109,Z7082⟩,⟨(R u118 (R u85 Z1128 85) 118),(R Z2891 u119 119),Z5330,(R Z7291 u74 74)⟩,⟨(R u85 Z1501 85),(R u112 (R u96 Z3309 96) 112),Z6574,Z7631⟩⟩,⟨⟨(R Z321 u3 3),(R u48 Z2047 48),Z3793,(R Z6935 u89 89)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u112 Z2390 112),(R Z4279 u102 102),Z7139⟩,⟨(R u96 Z1235 96),(R Z2996 u114 114),Z6048,(R Z7442 u89 89)⟩,⟨(R u32 Z1576 32),Z3372,(R Z6731 u74 74),Z7781⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1652 96),Z3498,Z6793⟩,⟨(R (R Z484 u2 2) u9 9),(R u98 Z2164 98),Z3865,(R Z6986 u89 89)⟩,⟨(R Z986 u81 81),(R u113 Z2616 113),Z4681,(R Z7208 u74 74)⟩,⟨(R (R Z1357 u74 74) u89 89),Z3101,(R (R Z6190 u74 74) u89 89),(R Z7516 u89 89)⟩⟩,⟨⟨Z159,(R u103 Z1797 103),Z3615,Z6849⟩,⟨(R Z639 u9 9),(R Z2236 u111 111),Z3995,(R Z7044 u74 74)⟩,⟨Z1039,(R u55 (R u49 Z2692 49) 55),Z4992,(R Z7259 u74 74)⟩,⟨(R u96 Z1445 96),Z3207,Z6390,(R Z7581 u89 89)⟩⟩,⟨⟨Z255,(R u98 Z1857 98),Z3704,Z6894⟩,⟨(R u75 Z762 75),(R u109 (R u101 Z2330 101) 109),Z4131,Z7092⟩,⟨(R u55 Z1167 55),(R u113 Z2930 113),Z5381,Z7402⟩,⟨(R Z1515 u89 89),Z3320,Z6598,(R Z7702 u89 89)⟩⟩,⟨⟨(R u103 Z345 103),(R u112 (R u103 Z2065 103) 112),Z3821,Z6944⟩,⟨(R (R Z907 u2 2) u50 50),(R u112 Z2477 112),Z4371,Z7155⟩,⟨(R u96 Z1242 96),Z3006,Z6074,Z7459⟩,⟨(R u96 Z1601 96),Z3385,(R Z6750 u74 74),Z7821⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R u49 (R u1 Z1675 1) 49),Z3505,Z6803⟩,⟨(R u75 Z561 75),(R u98 Z2179 98),Z3869,Z7002⟩,⟨Z993,Z2645,Z4719,(R Z7218 u74 74)⟩,⟨Z1373,(R (R Z3130 u45 45) u57 57),(R Z6222 u74 74),Z7532⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),(R Z1815 u97 97),Z3642,Z6855⟩,⟨(R u109 Z654 109),(R u112 Z2269 112),(R Z4015 u102 102),(R Z7052 u74 74)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u118 (R (R (R Z2783 u102 102) u114 114) u117 117) 118),Z5115,(R Z7272 u74 74)⟩,⟨(R u96 Z1452 96),(R (R Z3261 u111 111) u119 119),Z6414,(R Z7587 u89 89)⟩⟩,⟨⟨Z262,Z1869,Z3758,(R Z6902 u74 74)⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R u109 Z2344 109) u111 111),Z4151,Z7100⟩,⟨(R u85 Z1186 85),(R (R Z2968 u50 50) u57 57),Z5970,(R Z7412 u89 89)⟩,⟨(R u96 Z1547 96),Z3325,Z6650,(R Z7715 u89 89)⟩⟩,⟨⟨Z354,Z2083,Z3825,Z6950⟩,⟨(R (R Z933 u81 81) u114 114),(R u112 Z2483 112),Z4399,Z7170⟩,⟨(R (R Z1279 u9 9) u57 57),(R (R Z3023 u51 51) u57 57),Z6094,Z7476⟩,⟨(R u96 Z1605 96),Z3417,(R Z6757 u74 74),(R u96 Z1605 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u96 Z1643 96),Z3446,Z6779⟩,⟨Z404,(R u109 Z2115 109),Z3849,Z6958⟩,⟨(R (R Z960 u3 3) u51 51),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z4489,(R Z7196 u74 74)⟩,⟨Z1315,Z3048,Z6110,Z7494⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),(R (R u98 (R Z1762 u97 97) 98) u114 114),Z3553,Z6817⟩,⟨(R Z588 u11 11),Z2217,Z3880,Z7020⟩,⟨Z1019,Z2661,Z4831,(R Z7226 u74 74)⟩,⟨(R u75 Z1405 75),(R u109 Z3150 109),(R Z6306 u89 89),Z7546⟩⟩,⟨⟨Z189,(R u98 Z1846 98),Z3651,Z6873⟩,⟨Z688,(R u112 Z2280 112),Z4045,Z7076⟩,⟨(R u85 Z1122 85),(R u55 (R (R Z2813 u39 39) u51 51) 55),Z5195,(R Z7281 u74 74)⟩,⟨Z1466,(R u48 (R u32 Z3284 32) 48),(R Z6510 u89 89),Z7615⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R (R (R u103 Z2028 103) u111 111) u119 119),Z3771,(R Z6915 u74 74)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 (R u109 Z2377 109) 112),Z4187,(R Z7126 u89 89)⟩,⟨(R u32 Z1219 32),Z2984,(R Z6034 u74 74),(R Z7437 u89 89)⟩,⟨(R u96 Z1559 96),Z3351,Z6724,Z7776⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1648 96),Z3493,Z6787⟩,⟨Z472,(R Z2133 u97 97),Z3857,Z6970⟩,⟨Z980,(R u113 Z2604 113),Z4549,(R Z7202 u74 74)⟩,⟨Z1348,Z3080,Z6142,Z7500⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1789 u3 3) u51 51),Z3560,(R Z6836 u89 89)⟩,⟨Z618,(R u75 Z2230 75),Z3985,(R Z7038 u74 74)⟩,⟨Z1036,(R Z2677 u114 114),Z4939,(R (R Z7246 u74 74) u89 89)⟩,⟨(R u32 Z1432 32),(R u118 Z3189 118),Z6338,Z7556⟩⟩,⟨⟨(R u1 Z205 1),Z1853,Z3699,Z6887⟩,⟨(R Z723 u74 74),(R u112 Z2287 112),Z4117,(R Z7084 u89 89)⟩,⟨(R u118 (R u85 Z1130 85) 118),(R u113 Z2921 113),Z5345,(R Z7292 u74 74)⟩,⟨(R u85 Z1506 85),(R u112 (R u96 Z3310 96) 112),Z6575,Z7632⟩⟩,⟨⟨(R (R Z323 u3 3) u39 39),(R u48 Z2048 48),Z3799,Z6937⟩,⟨Z883,(R u48 Z2407 48),Z4311,Z7142⟩,⟨(R u96 Z1236 96),(R Z2997 u114 114),Z6050,Z7454⟩,⟨(R u32 Z1582 32),Z3375,Z6739,Z7784⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u96 Z1653 96),Z3500,(R Z6795 u89 89)⟩,⟨(R u75 Z554 75),Z2165,Z3866,(R Z6989 u89 89)⟩,⟨(R Z988 u81 81),(R u113 Z2617 113),Z4689,(R Z7209 u74 74)⟩,⟨(R (R Z1358 u74 74) u89 89),Z3103,(R Z6198 u74 74),(R Z7519 u89 89)⟩⟩,⟨⟨Z160,(R u103 Z1798 103),Z3617,Z6850⟩,⟨(R (R Z640 u9 9) u45 45),Z2242,Z3999,(R Z7046 u74 74)⟩,⟨Z1040,(R u118 Z2775 118),Z5075,(R Z7262 u74 74)⟩,⟨(R u96 Z1446 96),(R u55 Z3222 55),Z6398,(R Z7582 u89 89)⟩⟩,⟨⟨Z256,(R u98 Z1858 98),Z3706,Z6895⟩,⟨(R u75 Z767 75),(R u109 (R u101 Z2338 101) 109),Z4135,Z7093⟩,⟨(R u85 Z1175 85),(R u113 Z2933 113),Z5591,Z7404⟩,⟨(R u32 Z1534 32),Z3321,Z6630,(R Z7703 u89 89)⟩⟩,⟨⟨(R u103 Z346 103),(R u112 Z2073 112),Z3822,Z6945⟩,⟨(R (R Z908 u2 2) u50 50),(R u112 Z2478 112),Z4379,Z7156⟩,⟨(R u96 Z1245 96),Z3009,Z6076,Z7468⟩,⟨(R u96 Z1602 96),Z3386,(R Z6751 u74 74),Z7822⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u49 (R u1 Z1679 1) 49),Z3506,Z6804⟩,⟨(R u75 Z562 75),(R Z2185 u74 74),Z3870,Z7003⟩,⟨Z999,Z2646,Z4725,(R Z7220 u74 74)⟩,⟨Z1375,(R (R Z3131 u45 45) u57 57),(R Z6226 u74 74),Z7533⟩⟩,⟨⟨(R (R Z165 u2 2) u3 3),Z1818,Z3644,Z6863⟩,⟨(R u109 Z660 109),(R u112 Z2273 112),Z4027,Z7068⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u118 (R (R Z2784 u102 102) u117 117) 118),Z5117,(R Z7275 u74 74)⟩,⟨(R u96 Z1456 96),(R (R Z3262 u111 111) u119 119),Z6422,Z7598⟩⟩,⟨⟨Z263,(R (R (R Z1945 u34 34) u37 37) u54 54),Z3763,(R Z6903 u74 74)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2359 48),(R Z4155 u102 102),Z7106⟩,⟨(R u85 Z1188 85),(R (R Z2970 u50 50) u57 57),(R Z5986 u89 89),Z7416⟩,⟨(R u96 Z1548 96),Z3326,Z6713,(R Z7720 u89 89)⟩⟩,⟨⟨Z359,(R (R Z2107 u9 9) u57 57),Z3830,Z6952⟩,⟨(R (R Z934 u81 81) u114 114),(R u112 Z2485 112),Z4407,Z7172⟩,⟨(R (R Z1280 u9 9) u57 57),(R (R Z3025 u51 51) u57 57),Z6097,Z7477⟩,⟨(R u96 Z1606 96),Z3418,(R Z6758 u74 74),(R u96 Z1606 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R u96 Z1644 96),Z3447,(R Z6782 u89 89)⟩,⟨Z405,(R u109 Z2116 109),Z3852,(R Z6960 u89 89)⟩,⟨(R (R Z962 u3 3) u51 51),(R u113 Z2512 113),Z4497,(R Z7199 u74 74)⟩,⟨Z1316,Z3050,Z6114,Z7495⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),Z3555,(R Z6830 u89 89)⟩,⟨(R u75 Z600 75),(R u75 Z2219 75),Z3881,Z7021⟩,⟨Z1023,Z2671,Z4839,(R (R Z7239 u74 74) u89 89)⟩,⟨(R u75 Z1406 75),(R Z3153 u117 117),Z6314,Z7549⟩⟩,⟨⟨Z190,(R u98 Z1847 98),Z3656,Z6882⟩,⟨(R Z718 u74 74),(R u112 Z2281 112),Z4047,Z7080⟩,⟨(R u118 (R u85 Z1125 85) 118),Z2840,Z5198,(R Z7282 u74 74)⟩,⟨Z1485,(R u112 (R u96 Z3300 96) 112),(R Z6526 u89 89),Z7617⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R u48 Z2044 48),Z3773,(R Z6916 u74 74)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u112 (R u109 Z2378 109) 112),Z4249,(R Z7127 u89 89)⟩,⟨(R u96 Z1229 96),(R Z2993 u114 114),Z6042,(R Z7438 u89 89)⟩,⟨(R u96 Z1560 96),Z3352,Z6725,Z7779⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u96 Z1649 96),Z3495,Z6791⟩,⟨(R (R Z480 u2 2) u9 9),Z2136,Z3860,(R Z6983 u89 89)⟩,⟨(R Z983 u81 81),(R u113 Z2605 113),Z4577,(R (R Z7204 u74 74) u89 89)⟩,⟨(R (R Z1354 u74 74) u89 89),Z3086,(R Z6174 u74 74),(R Z7513 u89 89)⟩⟩,⟨⟨Z141,(R (R (R Z1791 u3 3) u39 39) u51 51),Z3561,(R Z6837 u89 89)⟩,⟨Z620,(R u75 Z2231 75),Z3987,(R Z7039 u74 74)⟩,⟨Z1037,(R Z2678 u114 114),Z4979,(R (R Z7247 u74 74) u89 89)⟩,⟨(R u96 Z1440 96),(R u118 Z3192 118),(R Z6358 u89 89),Z7566⟩⟩,⟨⟨Z249,Z1854,Z3701,(R Z6890 u89 89)⟩,⟨Z724,(R u109 (R u101 Z2326 101) 109),Z4123,Z7086⟩,⟨(R u118 (R u85 Z1131 85) 118),(R u113 Z2924 113),Z5353,Z7398⟩,⟨(R u85 Z1507 85),Z3317,Z6590,(R Z7698 u89 89)⟩⟩,⟨⟨(R (R Z326 u3 3) u39 39),(R u112 (R u103 Z2061 103) 112),Z3818,Z6939⟩,⟨(R Z905 u50 50),(R u48 Z2411 48),Z4315,Z7144⟩,⟨(R u96 Z1238 96),(R Z2998 u114 114),(R Z6058 u89 89),Z7455⟩,⟨(R u96 Z1599 96),Z3382,Z6741,Z7786⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 Z1655 96),Z3501,Z6797⟩,⟨(R u75 Z559 75),(R u98 Z2170 98),Z3867,(R Z6990 u89 89)⟩,⟨Z989,(R Z2626 u119 119),Z4709,(R Z7213 u74 74)⟩,⟨Z1360,Z3105,(R Z6206 u74 74),(R Z7520 u89 89)⟩⟩,⟨⟨Z161,(R u103 Z1808 103),Z3619,Z6853⟩,⟨(R (R Z643 u9 9) u45 45),(R u48 Z2243 48),Z4007,(R Z7047 u74 74)⟩,⟨Z1041,(R u118 (R (R (R Z2781 u102 102) u114 114) u117 117) 118),Z5078,(R Z7263 u74 74)⟩,⟨(R u96 Z1450 96),Z3234,Z6400,(R Z7585 u89 89)⟩⟩,⟨⟨Z257,(R u98 Z1859 98),Z3721,Z6899⟩,⟨(R Z774 u111 111),(R u109 (R u101 Z2339 101) 109),Z4139,Z7094⟩,⟨(R u85 Z1177 85),(R u113 Z2936 113),Z5954,Z7405⟩,⟨(R u32 Z1535 32),Z3322,Z6642,(R Z7704 u89 89)⟩⟩,⟨⟨(R Z347 u69 69),(R u112 Z2074 112),Z3823,Z6946⟩,⟨(R (R Z931 u81 81) u114 114),(R u112 Z2480 112),Z4383,Z7157⟩,⟨(R u96 Z1247 96),Z3018,Z6078,Z7471⟩,⟨(R u96 Z1603 96),Z3388,(R (R Z6753 u74 74) u89 89),Z7830⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114),Z3528,Z6805⟩,⟨(R u75 Z563 75),Z2189,Z3871,Z7006⟩,⟨Z1005,Z2648,Z4727,(R Z7221 u74 74)⟩,⟨(R u75 Z1394 75),(R u109 Z3134 109),(R Z6230 u74 74),Z7536⟩⟩,⟨⟨Z179,Z1828,Z3645,Z6867⟩,⟨(R u109 Z663 109),(R u112 Z2274 112),Z4035,(R Z7071 u89 89)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u118 (R (R (R Z2785 u102 102) u114 114) u117 117) 118),Z5120,(R Z7276 u74 74)⟩,⟨(R u96 Z1457 96),(R u48 (R u32 Z3274 32) 48),Z6438,Z7602⟩⟩,⟨⟨Z267,(R u103 (R u101 Z2004 101) 103),Z3765,(R Z6908 u74 74)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u48 Z2363 48),Z4167,(R Z7119 u89 89)⟩,⟨(R Z1199 u119 119),(R (R Z2971 u50 50) u57 57),Z6002,Z7421⟩,⟨(R u96 Z1549 96),Z3327,Z6717,(R Z7721 u89 89)⟩⟩,⟨⟨Z380,(R (R (R Z2108 u9 9) u45 45) u57 57),Z3842,Z6953⟩,⟨Z936,(R u112 (R Z2487 u111 111) 112),Z4411,(R (R Z7191 u74 74) u89 89)⟩,⟨Z1307,Z3035,Z6098,Z7486⟩,⟨(R u96 Z1607 96),Z3420,(R Z6761 u74 74),(R u96 Z1607 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1645 96),Z3488,Z6784⟩,⟨(R u75 (R u65 Z443 65) 75),(R u109 Z2121 109),Z3854,Z6964⟩,⟨Z967,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z4501,(R Z7200 u74 74)⟩,⟨Z1317,Z3054,(R Z6126 u89 89),Z7498⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1765,Z3557,(R Z6832 u89 89)⟩,⟨(R u75 Z601 75),(R u75 Z2224 75),Z3977,Z7025⟩,⟨Z1024,Z2673,(R Z4859 u102 102),(R (R Z7241 u74 74) u89 89)⟩,⟨(R Z1408 u89 89),Z3158,Z6322,Z7550⟩⟩,⟨⟨(R u1 Z195 1),(R u98 Z1848 98),Z3679,Z6883⟩,⟨(R Z719 u74 74),(R u112 Z2285 112),Z4067,Z7081⟩,⟨(R u85 Z1127 85),(R u118 Z2879 118),Z5240,(R Z7290 u74 74)⟩,⟨(R u85 Z1500 85),(R u112 (R u96 Z3306 96) 112),Z6573,Z7630⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R u48 Z2045 48),Z3774,Z6932⟩,⟨(R u49 (R u1 Z846 1) 49),(R u112 Z2386 112),Z4259,Z7138⟩,⟨(R u96 Z1232 96),(R Z2994 u114 114),Z6046,(R Z7441 u89 89)⟩,⟨(R u96 Z1561 96),Z3357,Z6730,Z7780⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 Z1650 96),Z3496,Z6792⟩,⟨(R (R Z483 u2 2) u9 9),Z2146,Z3863,(R Z6985 u89 89)⟩,⟨(R Z985 u81 81),(R u113 Z2615 113),Z4585,(R Z7206 u74 74)⟩,⟨(R (R Z1356 u74 74) u89 89),Z3088,(R Z6178 u74 74),(R Z7515 u89 89)⟩⟩,⟨⟨Z158,(R u103 Z1796 103),Z3613,(R Z6838 u89 89)⟩,⟨Z621,(R u75 Z2235 75),Z3991,(R (R Z7042 u74 74) u89 89)⟩,⟨Z1038,(R Z2680 u114 114),Z4988,(R Z7258 u74 74)⟩,⟨(R u96 Z1444 96),(R u118 Z3201 118),Z6374,(R Z7579 u89 89)⟩⟩,⟨⟨Z251,(R u98 Z1856 98),Z3703,Z6892⟩,⟨(R u75 Z761 75),(R u109 (R u101 Z2329 101) 109),Z4127,Z7088⟩,⟨Z1148,(R u113 Z2927 113),Z5378,(R Z7400 u89 89)⟩,⟨(R u85 Z1512 85),Z3319,Z6594,(R Z7699 u89 89)⟩⟩,⟨⟨(R u103 Z336 103),(R u112 (R u103 Z2064 103) 112),Z3820,Z6940⟩,⟨(R (R Z906 u2 2) u50 50),(R u48 Z2471 48),(R Z4335 u102 102),Z7152⟩,⟨(R u96 Z1241 96),Z3005,Z6066,Z7458⟩,⟨(R u96 Z1600 96),Z3384,Z6747,Z7820⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R u96 Z1658 96),Z3503,Z6799⟩,⟨(R u75 Z560 75),(R u98 Z2176 98),Z3868,(R Z6991 u89 89)⟩,⟨Z992,Z2628,Z4717,(R (R Z7216 u74 74) u89 89)⟩,⟨Z1371,(R Z3127 u57 57),(R Z6210 u74 74),(R Z7521 u89 89)⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),(R u103 Z1810 103),Z3620,Z6854⟩,⟨(R (R Z644 u9 9) u45 45),(R u48 Z2261 48),Z4011,(R Z7051 u74 74)⟩,⟨(R u85 Z1070 85),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z5079 u102 102),(R Z7264 u74 74)⟩,⟨(R u96 Z1451 96),(R Z3259 u119 119),(R Z6406 u89 89),(R Z7586 u89 89)⟩⟩,⟨⟨Z261,(R u98 Z1860 98),Z3756,Z6900⟩,⟨(R u48 (R u32 Z787 32) 48),(R u109 (R u101 Z2341 101) 109),Z4147,(R Z7096 u89 89)⟩,⟨(R u85 Z1185 85),Z2946,(R Z5962 u74 74),Z7409⟩,⟨(R u96 Z1546 96),Z3323,Z6646,(R Z7712 u89 89)⟩⟩,⟨⟨Z353,(R u112 Z2076 112),Z3824,(R Z6948 u89 89)⟩,⟨(R (R Z932 u81 81) u114 114),(R u112 Z2481 112),(R Z4387 u102 102),Z7161⟩,⟨(R (R Z1278 u9 9) u57 57),(R (R Z3020 u51 51) u57 57),Z6090,Z7472⟩,⟨(R u96 Z1604 96),Z3412,(R Z6755 u74 74),Z7842⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u98 (R Z1760 u97 97) 98) u102 102),Z3530,(R Z6807 u89 89)⟩,⟨(R u75 Z564 75),Z2203,Z3875,Z7008⟩,⟨Z1017,(R (R Z2651 u50 50) u51 51),Z4755,(R Z7224 u74 74)⟩,⟨(R u75 Z1396 75),Z3138,Z6294,Z7537⟩⟩,⟨⟨Z187,(R Z1839 u34 34),Z3647,Z6868⟩,⟨(R Z665 u69 69),(R u112 Z2275 112),Z4037,Z7073⟩,⟨Z1095,(R u55 Z2796 55),Z5124,(R Z7277 u74 74)⟩,⟨(R u96 Z1458 96),(R u48 (R u32 Z3280 32) 48),(R Z6498 u89 89),Z7604⟩⟩,⟨⟨(R Z268 u2 2),(R u103 (R u101 Z2007 101) 103),Z3767,(R Z6910 u74 74)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2364 48),Z4175,(R Z7121 u89 89)⟩,⟨Z1201,Z2975,Z6018,Z7422⟩,⟨(R u96 Z1556 96),Z3328,(R Z6720 u89 89),(R Z7722 u89 89)⟩⟩,⟨⟨Z401,(R (R (R Z2109 u9 9) u45 45) u57 57),Z3847,Z6956⟩,⟨(R Z958 u51 51),(R u49 Z2500 49),Z4419,(R Z7193 u74 74)⟩,⟨Z1309,Z3045,Z6099,(R Z7490 u89 89)⟩,⟨(R u96 Z1608 96),Z3437,(R Z6762 u74 74),(R u96 Z1608 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15303 ok15303)
