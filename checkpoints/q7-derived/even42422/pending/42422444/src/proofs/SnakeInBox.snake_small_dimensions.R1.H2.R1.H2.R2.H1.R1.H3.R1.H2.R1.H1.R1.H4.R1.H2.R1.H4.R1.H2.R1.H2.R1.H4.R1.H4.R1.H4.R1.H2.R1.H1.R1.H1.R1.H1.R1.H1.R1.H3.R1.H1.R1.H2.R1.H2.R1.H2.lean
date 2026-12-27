import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s18767 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 7895990173451506008088) (lf 548875) (lf 548875)) (node (lf 104465417232526) (lf 141299190513714) (lf 104465417232526) (lf 104465417232526)) (lf 14564384921) (lf 3375405)) (node (node (lf 1171471) (lf 9371765731446508404766) (lf 1171471) (lf 1171471)) (node (lf 16711622837) (lf 84671790792716) (lf 16711622837) (lf 16711622837)) (lf 1810593) (lf 3342703)) (node (node (lf 50029859676187) (lf 9371864819434403758126) (lf 50029859676187) (lf 50029859676187)) (node (lf 1450145) (lf 90170020102166) (lf 1450145) (lf 1450145)) (lf 69827109511223) (lf 1116979577060089886)) (node (node (lf 1319057) (lf 9127862280) (lf 1319057) (lf 1319057)) (node (lf 14027448525) (lf 884774) (lf 14027448525) (lf 14027448525)) (lf 3293443) (lf 5756068777307456864272))) (node (node (node (lf 1188972293469110281) (lf 6862900449926877265948) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1466419) (lf 16778535034) (lf 1466419) (lf 1466419)) (lf 138003676356819) (lf 3506497)) (node (node (lf 82209907429036952849072140) (lf 9150566932148176764958) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 855787295844221082) (lf 9396142092) (lf 855787295844221082) (lf 855787295844221082)) (lf 197920146653224) (lf 3391869)) (node (node (lf 981886983952621706) (lf 9371765743541136310324) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 112163609419908) (lf 82471291830294) (lf 112163609419908) (lf 112163609419908)) (lf 68727731871803) (lf 1116987273641484332)) (node (node (lf 1384489) (lf 88520215658510) (lf 1384489) (lf 1384489)) (node (lf 119861130461395) (lf 13154238532) (lf 119861130461395) (lf 119861130461395)) (lf 3293453) (lf 8043483056850111528976))) (node (node (node (lf 1006739467) (lf 8855274910680699322396) (lf 1006739467) (lf 1006739467)) (node (lf 103915996995749) (lf 675614718278418440) (lf 103915996995749) (lf 103915996995749)) (lf 16980353243) (lf 3391829)) (node (node (lf 46732801155093) (lf 9371765736944066543656) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058205) (lf 134149948997646) (lf 12685058205) (lf 12685058205)) (lf 62129856929871) (lf 1116971880478695440)) (node (node (lf 1302559) (lf 9372026953419035902006) (lf 1302559) (lf 1302559)) (node (lf 14564270277) (lf 137449289236506) (lf 14564270277) (lf 14564270277)) (lf 114852675792889672121417788) (lf 954863182198366262)) (node (node (lf 7181033483) (lf 2105364) (lf 7181033483) (lf 7181033483)) (node (lf 121510330785989) (lf 16778215534) (lf 121510330785989) (lf 121510330785989)) (lf 3424537) (lf 9371765723749927010320))) (node (node (node (lf 9887797121270329483274) (lf 7895963155152276619294) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 104465954169010) (lf 107761266884616) (lf 104465954169010) (lf 104465954169010)) (lf 14967070879) (lf 3228003)) (node (node (lf 117658348617879) (lf 9150539918246993887276) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819226783) (lf 134148203528212) (lf 12819226783) (lf 12819226783)) (lf 68727597867061) (lf 756690503801831452)) (node (node (lf 105014031999119) (lf 9372026965513663807564) (lf 105014031999119) (lf 105014031999119)) (node (lf 990906280989720716) (lf 115459727441956) (lf 990906280989720716) (lf 990906280989720716)) (lf 1056895) (lf 1080977167783411779)) (node (node (lf 846773498580074636) (lf 88521021702170) (lf 846773498580074636) (lf 846773498580074636)) (lf 119311441748119) (lf 3227941) (lf 6862900447727854010392)))) (node (node (node (node (lf 9463472261) (lf 9150404799263056248856) (lf 9463472261) (lf 9463472261)) (node (lf 7583703081) (lf 141300398473284) (lf 7583703081) (lf 7583703081)) (lf 16711885001) (lf 3195187)) (node (node (lf 43433863667727) (lf 9297996769550045495326) (lf 43433863667727) (lf 43433863667727)) (node (lf 1531963) (lf 90169349013516) (lf 1531963) (lf 1531963)) (lf 2105553) (lf 3277173)) (node (node (lf 10404224882845128286218) (lf 9371873826633658515502) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 565315) (lf 82470754369558) (lf 565315) (lf 565315)) (lf 1684412239320891446) (lf 819747495654899752)) (node (node (lf 160532187643941) (lf 88520081440780) (lf 160532187643941) (lf 160532187643941)) (node (lf 14027432137) (lf 16778215462) (lf 14027432137) (lf 14027432137)) (lf 3416479) (lf 6641512492847125954576))) (node (node (node (lf 84122371432581) (lf 8855148809891132719132) (lf 84122371432581) (lf 84122371432581)) (node (lf 168229171806259) (lf 137449758998636) (lf 168229171806259) (lf 168229171806259)) (lf 999920078253867162) (lf 3195205)) (node (node (lf 97316511015053) (lf 9372080983420424912926) (lf 97316511015053) (lf 97316511015053)) (node (lf 8389107771) (lf 1125976880844734476) (lf 8389107771) (lf 8389107771)) (lf 8255299691) (lf 3539325)) (node (node (lf 51129237069845) (lf 9372080995515052818484) (lf 51129237069845) (lf 51129237069845)) (node (lf 1695945) (lf 738675008532152346) (lf 1695945) (lf 1695945)) (lf 139105067032763) (lf 927837185984978990)) (node (node (lf 2751766537) (lf 738678859104550926) (lf 2751766537) (lf 2751766537)) (node (lf 14631485651) (lf 107759522381892) (lf 14631485651) (lf 14631485651)) (lf 3457297) (lf 6862900443329807499280))) (node (node (node (lf 122891) (lf 8043699236229295472668) (lf 122891) (lf 122891)) (node (lf 1098981675520925874) (lf 7231862342004387381256) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 14832803997) (lf 3391835)) (node (node (lf 1243039680132513813) (lf 9372080988917983051816) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228341791) (lf 78073245319182) (lf 4228341791) (lf 4228341791)) (lf 69826438094895) (lf 756688304778575896)) (node (node (lf 34636696870927) (lf 9371864826031473524794) (lf 34636696870927) (lf 34636696870927)) (node (lf 114912455598217) (lf 882795691481808932) (lf 114912455598217) (lf 114912455598217)) (lf 1153060609606975676) (lf 1080966172667043898)) (node (node (lf 1342130966160048138) (lf 141297310810134) (lf 1342130966160048138) (lf 1342130966160048138)) (lf 134705007206597) (lf 3244315) (lf 8043744265628499492880))) (node (node (node (lf 95118293049483) (lf 7527046288075924013086) (lf 95118293049483) (lf 95118293049483)) (node (lf 104465887019158) (lf 134149546344456) (lf 104465887019158) (lf 104465887019158)) (lf 14966972575) (lf 3178857)) (node (node (lf 13745439023113) (lf 9298276000423524368428) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 14093533204) (lf 1564861) (lf 1564861)) (lf 1675405039931916340) (lf 954848888547205148)) (node (node (lf 8191075032088930599054) (lf 9372026973210245202010) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 990906280989720716) (lf 11006820388) (lf 990906280989720716) (lf 990906280989720716)) (lf 2105599) (lf 1117009263874179139)) (node (node (lf 103365704188044) (lf 90170758905892) (lf 103365704188044) (lf 103365704188044)) (lf 14430134423) (lf 3162407) (lf 9371657641756916432920)))) (node (node (node (node (lf 13221601413) (lf 8043744270026546003992) (lf 13221601413) (lf 13221601413)) (node (lf 11879702673) (lf 2105452) (lf 11879702673) (lf 11879702673)) (lf 1794139) (lf 3326259)) (node (node (lf 113810124955787) (lf 8043699237328807100446) (lf 113810124955787) (lf 113810124955787)) (node (lf 8254873651) (lf 1098955282677284876) (lf 8254873651) (lf 8254873651)) (lf 23757406274) (lf 3252619)) (node (node (lf 102815008776331) (lf 9371927869829187059758) (lf 102815008776331) (lf 102815008776331)) (node (lf 1459212463588810818) (lf 9224254824853300346902) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 8121131065) (lf 1080956277062393896)) (node (node (lf 98967590600869) (lf 882794047046451212) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027399313) (lf 11946262578) (lf 14027399313) (lf 14027399313)) (lf 3547567) (lf 7895891089861657165840))) (node (node (node (lf 110512261177481) (lf 7527046286976412385308) (lf 110512261177481) (lf 110512261177481)) (node (lf 12483739827) (lf 76974940848136) (lf 12483739827) (lf 12483739827)) (lf 8389369947) (lf 3391821)) (node (node (lf 114908697043081) (lf 7895990182247599030312) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094009373) (lf 90169483231246) (lf 4094009373) (lf 4094009373)) (lf 68727060930637) (lf 3539327)) (node (node (lf 85837127663781805736280084) (lf 9371846809433940754486) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1646665) (lf 84670314496026) (lf 1646665) (lf 1646665)) (lf 1144052860663316666) (lf 1135002771931029550)) (node (node (lf 96768365985928) (lf 10805690382) (lf 96768365985928) (lf 96768365985928)) (node (lf 64327135158293) (lf 134154512400466) (lf 64327135158293) (lf 64327135158293)) (lf 3277077) (lf 6420241635954756255760))) (node (node (node (lf 10403045515) (lf 8855419025868775440412) (lf 10403045515) (lf 10403045515)) (node (lf 1499191) (lf 801715503818391560) (lf 1499191) (lf 1499191)) (lf 1826911) (lf 3408225)) (node (node (lf 47832447000599) (lf 9150368781461153497132) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341855) (lf 10334978068) (lf 8523341855) (lf 8523341855)) (lf 1974385) (lf 900803493190197272)) (node (node (lf 52228882882575) (lf 9298140900131284402234) (lf 52228882882575) (lf 52228882882575)) (node (lf 44535388872717) (lf 90167872634916) (lf 44535388872717) (lf 44535388872717)) (lf 2089087) (lf 1080973869248479299)) (node (node (lf 3020201997) (lf 141297311465494) (lf 3020201997) (lf 3020201997)) (lf 1098999269653364932) (lf 3440925) (lf 6862891440528599253016))) (node (node (node (lf 95118293082253) (lf 7895990176750040891422) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639529) (lf 738667307118788620) (lf 8120639529) (lf 8120639529)) (lf 1827037) (lf 3342697)) (node (node (lf 101715094462601) (lf 9150404811357684154414) (lf 101715094462601) (lf 101715094462601)) (node (lf 2105535) (lf 966676) (lf 2105535) (lf 2105535)) (lf 136905641074869) (lf 1144000075715338268)) (node (node (lf 1318945) (lf 10805583892) (lf 1318945) (lf 1318945)) (node (lf 14966972559) (lf 1125990074984284196) (lf 14966972559) (lf 14966972559)) (lf 3162371) (lf 1135024762163740739)) (node (node (lf 3154436111) (lf 1056806) (lf 3154436111) (lf 3154436111)) (lf 5973385289) (lf 3309863) (lf 7895963151853741735960)))) (node (node (node (node (lf 22541666230281) (lf 9371909843336049639448) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686381) (lf 16375881844) (lf 16174686381) (lf 16174686381)) (lf 12765696389844770185298) (lf 3375425)) (node (node (lf 927837191354318991) (lf 8043744273325080887326) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 138001394393267) (lf 882782500026875916) (lf 138001394393267) (lf 138001394393267)) (lf 8120770601) (lf 3187075)) (node (node (lf 837756402579759242) (lf 9298276001523035996206) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 117111478853765) (lf 134150485868566) (lf 117111478853765) (lf 117111478853765)) (lf 140754200232120) (lf 810742495423397932)) (node (node (lf 1324087980348211239) (lf 141296640294924) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1522263958689046594) (lf 137450899849266) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3227913) (lf 6346382602065745772560))) (node (node (node (lf 900812294115631236) (lf 9371729701549977747484) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64324987412501) (lf 74769340989448) (lf 64324987412501) (lf 64324987412501)) (lf 6241755165) (lf 3195219)) (node (node (lf 7674638256168252850312) (lf 7379517376979811090472) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107373) (lf 882783599672721422) (lf 12685107373) (lf 12685107373)) (lf 13429788193594314408012) (lf 783705504496336912)) (node (node (lf 990879889489084556) (lf 8855401025763917086774) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5436416009) (lf 10335649818) (lf 5436416009) (lf 5436416009)) (lf 68727732084845) (lf 1116991671687995444)) (node (node (lf 3154485259) (lf 1157559254183215118) (lf 3154485259) (lf 3154485259)) (node (lf 102762089264516544363790356) (lf 16375513196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3277079) (lf 7379481334988652527632))) (node (node (node (lf 42333143965709) (lf 9372026939125384740892) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633159703) (lf 1098953083654029320) (lf 65424633159703) (lf 65424633159703)) (lf 8523603999) (lf 3514795)) (node (node (lf 1252047979033116695) (lf 9297969755648862617644) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 17114325179) (lf 90167335747604) (lf 17114325179) (lf 17114325179)) (lf 17181843632) (lf 1080947480969371672)) (node (node (lf 86441664369572614550765582) (lf 9150539933640156676168) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12249124504285802504204) (lf 801730901544681508) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 140754603163870) (lf 981896874993221699)) (node (node (lf 59926403915789) (lf 10335035418) (lf 59926403915789) (lf 59926403915789)) (lf 65427317907539) (lf 3408159) (lf 6198817661073102192664))) (node (node (node (lf 7527046280383705464964) (lf 7896017198347805163550) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416639129) (lf 6567716507153875517452) (lf 12416639129) (lf 12416639129)) (lf 1826977) (lf 3162479)) (node (node (lf 7969822190145161576584) (lf 8043618181331607306286) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105533) (lf 693636813906198550) (lf 2105533) (lf 2105533)) (lf 136355885252788) (lf 900806791725080606)) (node (node (lf 270353) (lf 725157614459142152) (lf 270353) (lf 270353)) (node (lf 5436465225) (lf 1098976173398310950) (lf 5436465225) (lf 5436465225)) (lf 3227907) (lf 1135039055815114819)) (node (node (lf 104465417232526) (lf 17247879206) (lf 104465417232526) (lf 104465417232526)) (lf 8120901657) (lf 3244331) (lf 8043555118842196099096))))) (node (node (node (node (node (lf 17314627594) (lf 6715425574329711493144) (lf 17314627594) (lf 17314627594)) (node (lf 12752117902) (lf 13154656324) (lf 12752117902) (lf 12752117902)) (lf 14564368585) (lf 3391789)) (node (node (lf 25840603766799) (lf 8043618172535514284062) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416524441) (lf 693631315676971020) (lf 12416524441) (lf 12416524441)) (lf 1777873) (lf 3482023)) (node (node (lf 32437539397643) (lf 8855364992568851546158) (lf 32437539397643) (lf 32437539397643)) (node (lf 2105521) (lf 738672809643114518) (lf 2105521) (lf 2105521)) (lf 66528440148023) (lf 1134993975838007326)) (node (node (lf 1351717) (lf 141296371859464) (lf 1351717) (lf 1351717)) (node (lf 14027448521) (lf 901158) (lf 14027448521) (lf 14027448521)) (lf 3318163) (lf 5829855753602429288464))) (node (node (node (lf 1188989885655154697) (lf 7526983236581629083676) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 32439284441139) (lf 17249026170) (lf 32439284441139) (lf 32439284441139)) (lf 122610245066907) (lf 3522881)) (node (node (lf 82209907429036952849072136) (lf 9298140884738121613342) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1126004373065261210) (lf 134149814779916) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 7449976939) (lf 3416479)) (node (node (lf 1286173) (lf 8043618184630142189620) (lf 1286173) (lf 1286173)) (node (lf 116561655931012) (lf 1125982378402889750) (lf 116561655931012) (lf 116561655931012)) (lf 69827243499579) (lf 1135001672419401772)) (node (node (lf 22542605918217) (lf 141296773791758) (lf 22542605918217) (lf 22542605918217)) (node (lf 119861130461395) (lf 134153572876356) (lf 119861130461395) (lf 119861130461395)) (lf 3293455) (lf 9371648630159615164432))) (node (node (node (lf 1812045835) (lf 9150422815860589019164) (lf 1812045835) (lf 1812045835)) (node (lf 134702322573477) (lf 675614718815289352) (lf 134702322573477) (lf 134702322573477)) (lf 14832853149) (lf 3424597)) (node (node (lf 46732801187861) (lf 8043618178033072422952) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091061) (lf 9530425358) (lf 16980091061) (lf 16980091061)) (lf 69826572574799) (lf 1134986279256612880)) (node (node (lf 17044242358287) (lf 9372062982216054931510) (lf 17044242358287) (lf 17044242358287)) (node (lf 13490495625) (lf 84670315085850) (lf 13490495625) (lf 13490495625)) (lf 114852675792886373586534460) (lf 1080963973643788342)) (node (node (lf 7181131787) (lf 17247862804) (lf 7181131787) (lf 7181131787)) (node (lf 134705007206611) (lf 16375529588) (lf 134705007206611) (lf 134705007206611)) (lf 3473689) (lf 8043618164838932889616))) (node (node (node (lf 9887797121271134789642) (lf 8043537107742221467678) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 855785096552530070) (lf 115457848393736) (lf 855785096552530070) (lf 855785096552530070)) (lf 14967038159) (lf 3260771)) (node (node (lf 117659959230615) (lf 9298113870836938735660) (lf 117659959230615) (lf 117659959230615)) (node (lf 17114325167) (lf 7919157268) (lf 17114325167) (lf 17114325167)) (lf 66528305913909) (lf 774704902311346204)) (node (node (lf 122606218043535) (lf 9372062994310682837068) (lf 122606218043535) (lf 122606218043535)) (node (lf 114362968211596) (lf 11006738468) (lf 114362968211596) (lf 114362968211596)) (lf 1056893) (lf 1117005965339246659)) (node (node (lf 103365905588388) (lf 1157562553523453978) (lf 103365905588388) (lf 103365905588388)) (lf 14564384919) (lf 3260709) (lf 7895918115857467949080)))) (node (node (node (node (lf 11074084997) (lf 9371765728147973521432) (lf 11074084997) (lf 11074084997)) (node (lf 7583703057) (lf 1126007669787672644) (lf 7583703057) (lf 7583703057)) (lf 14564270233) (lf 3227955)) (node (node (lf 9961593105864873598986) (lf 9371783745845017919518) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4094124059) (lf 738667312084975628) (lf 4094124059) (lf 4094124059)) (lf 1712289) (lf 3309941)) (node (node (lf 10404369013426366930954) (lf 8855401021365870575662) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 680003) (lf 97866601611286) (lf 680003) (lf 680003)) (lf 1684415537855774774) (lf 900812289283219496)) (node (node (lf 160532187676709) (lf 141296639574028) (lf 160532187676709) (lf 160532187676709)) (node (lf 16174948557) (lf 134148338384934) (lf 16174948557) (lf 16174948557)) (lf 3449251) (lf 7379382255796850196496))) (node (node (node (lf 110511187370117) (lf 9371657643955939688476) (lf 110511187370117) (lf 110511187370117)) (node (lf 102816619602099) (lf 10805493870) (lf 102816619602099) (lf 102816619602099)) (lf 1126021967399051418) (lf 3293509)) (node (node (lf 114908697059469) (lf 8043555127638289121320) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094074925) (lf 9529622542) (lf 4094074925) (lf 4094074925)) (lf 909419) (lf 3359103)) (node (node (lf 33537051025421) (lf 8043618185729653817398) (lf 33537051025421) (lf 33537051025421)) (node (lf 1761481) (lf 801725399423041562) (lf 1761481) (lf 1761481)) (lf 140204578660539) (lf 963865983540813870)) (node (node (lf 97318121808009) (lf 88520215805966) (lf 97318121808009) (lf 97318121808009)) (node (lf 1744981) (lf 107760059269188) (lf 1744981) (lf 1744981)) (lf 3490065) (lf 7526983229984559317008))) (node (node (node (lf 221195) (lf 9371864809538799108124) (lf 221195) (lf 221195)) (node (lf 1098979476296319140) (lf 90169080578056) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 16980353229) (lf 3490139)) (node (node (lf 1237015) (lf 7527055302971760164908) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 10066509844) (lf 8523341883) (lf 8523341883)) (lf 13503584177088541573166) (lf 774702703288090648)) (node (node (lf 52228882915343) (lf 9371873833230728282170) (lf 52228882915343) (lf 52228882915343)) (node (lf 119310502109321) (lf 11006165028) (lf 119310502109321) (lf 119310502109321)) (lf 9445872513900345000124) (lf 1116994970222878778)) (node (node (lf 1342130966965354506) (lf 1157522970835828758) (lf 1342130966965354506) (lf 1342130966965354506)) (lf 990910679573217476) (lf 3277083) (lf 9372026932528314974224))) (node (node (node (lf 112710479093899) (lf 8043555122140730982430) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825639465) (lf 9127772168) (lf 3825639465) (lf 3825639465)) (lf 17114587295) (lf 3211625)) (node (node (lf 84628054252200188107210772) (lf 9372080991117006307372) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564857) (lf 884756) (lf 1564857) (lf 1564857)) (lf 1675407238955171892) (lf 1080949679992627228)) (node (node (lf 8191210140627843104918) (lf 9372063014101892137072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1695823) (lf 137449960325156) (lf 1695823) (lf 1695823)) (lf 2105597) (lf 1144030862041055299)) (node (node (lf 846773498580074636) (lf 141299189956646) (lf 846773498580074636) (lf 846773498580074636)) (lf 14967038103) (lf 3211559) (lf 6420223625954293252120)))) (node (node (node (node (lf 13221798021) (lf 8855401009271242670104) (lf 13221798021) (lf 13221798021)) (node (lf 16174686383) (lf 1319022) (lf 16174686383) (lf 16174686383)) (lf 67626206978131) (lf 3391797)) (node (node (lf 783713206245908618) (lf 9371864810638310735902) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 67623924949019) (lf 97865930522636) (lf 67623924949019) (lf 67623924949019)) (lf 8121098313) (lf 3277175)) (node (node (lf 120407194820747) (lf 9150666020136072118318) (lf 120407194820747) (lf 120407194820747)) (node (lf 1459212463857246274) (lf 115458787917846) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 140754200461528) (lf 1116985074618228776)) (node (node (lf 94569275629700) (lf 10805673996) (lf 94569275629700) (lf 94569275629700)) (node (lf 16174948497) (lf 11946278962) (lf 16174948497) (lf 16174948497)) (lf 3383707) (lf 8043465042451602014224))) (node (node (node (lf 110512261243017) (lf 9371720694350722990108) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482805) (lf 7748263089678137262088) (lf 1482805) (lf 1482805)) (lf 6241869853) (lf 3440973)) (node (node (lf 6493974569610265067656) (lf 8855220874082240544808) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8389107757) (lf 9529769998) (lf 8389107757) (lf 8389107757)) (lf 68727060930605) (lf 684626312694005776)) (node (node (lf 85837127663781805736280076) (lf 9371864823832450269238) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5436416069) (lf 97866870046746) (lf 5436416069) (lf 5436416069)) (lf 138555311210682) (lf 1144009971319988270)) (node (node (lf 101166412497032) (lf 17248141326) (lf 101166412497032) (lf 101166412497032)) (node (lf 51132995510293) (lf 14093828178) (lf 51132995510293) (lf 51132995510293)) (lf 3293461) (lf 7600833256674315042832))) (node (node (node (lf 84671925944459) (lf 9150566931048665137180) (lf 84671925944459) (lf 84671925944459)) (node (lf 30239992635415) (lf 882780298319020040) (lf 30239992635415) (lf 30239992635415)) (lf 6376087639) (lf 3440993)) (node (node (lf 47832447049751) (lf 9297942734051098345516) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325111) (lf 90162503909396) (lf 12819325111) (lf 12819325111)) (lf 7584211053) (lf 918817891968114712)) (node (node (lf 52231030431767) (lf 9371927876426256826426) (lf 52231030431767) (lf 52231030431767)) (node (lf 51132458639373) (lf 1125990074983694372) (lf 51132458639373) (lf 51132458639373)) (lf 69827243729007) (lf 1117002666804314179)) (node (node (lf 7315234853) (lf 738678859909857306) (lf 7315234853) (lf 7315234853)) (lf 1098999269854716100) (lf 3490077) (lf 7526974227183351070744))) (node (node (node (lf 112711552868493) (lf 8855220868584682405918) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639513) (lf 9395404812) (lf 8120639513) (lf 8120639513)) (lf 1827033) (lf 3178861)) (node (node (lf 119307280507017) (lf 9371765740242601426990) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548473) (lf 16778215444) (lf 1548473) (lf 1548473)) (lf 139104664330421) (lf 774706001822973982)) (node (node (lf 270367) (lf 17247862817) (lf 270367) (lf 270367)) (node (lf 122059751022734) (lf 1098968476951674916) (lf 122059751022734) (lf 122059751022734)) (lf 3187075) (lf 1144031961552699459)) (node (node (lf 7449468967) (lf 2105382) (lf 7449468967) (lf 7449468967)) (lf 8120901717) (lf 3326247) (lf 7379472332187444281368)))) (node (node (node (node (lf 40133852274697) (lf 9372080980121890029592) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879653521) (lf 17248977012) (lf 11879653521) (lf 11879653521)) (lf 12765696389844770185242) (lf 3408193)) (node (node (lf 927837191354310794) (lf 8855401012569777553438) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 105015911276699) (lf 882782500697964556) (lf 105015911276699) (lf 105015911276699)) (lf 197920146980936) (lf 3219847)) (node (node (lf 981871590655615114) (lf 9372062977818008420398) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111747289221) (lf 10067296278) (lf 117111747289221) (lf 117111747289221)) (lf 2056315) (lf 918828887084392492)) (node (node (lf 161631296618535) (lf 88520082178060) (lf 161631296618535) (lf 161631296618535)) (node (lf 1522266157712302146) (lf 97863917731890) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 3293449) (lf 6420169578360718196752))) (node (node (node (lf 900812294652502148) (lf 8043591149838238384156) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 64324987297813) (lf 9126969352) (lf 64324987297813) (lf 64324987297813)) (lf 8389369885) (lf 3277139)) (node (node (lf 7674638256168252833928) (lf 7896026211044618059816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107357) (lf 115458251046926) (lf 12685107357) (lf 12685107357)) (lf 13429788193594314407980) (lf 819734301515366416)) (node (node (lf 990895282853224602) (lf 9150548930943806783542) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 5973286921) (lf 10335666202) (lf 5973286921) (lf 5973286921)) (lf 68727329366109) (lf 1144013269854871604)) (node (node (lf 7181017099) (lf 1157562552718147598) (lf 7181017099) (lf 7181017099)) (node (lf 102762974726248130400518164) (lf 966764) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3293463) (lf 7527055287578597376016))) (node (node (node (lf 42334217707533) (lf 9372080982320913285148) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107957911) (lf 1125974681820905480) (lf 101717107957911) (lf 101717107957911)) (lf 14967070935) (lf 3539297)) (node (node (lf 118209782161559) (lf 9371765739143089799212) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292335) (lf 90167872618516) (lf 12819292335) (lf 12819292335)) (lf 140753663295664) (lf 1116976278525206552)) (node (node (lf 87421577519247) (lf 9372026963314640552008) (lf 87421577519247) (lf 87421577519247)) (node (lf 114912724033677) (lf 107763145932836) (lf 114912724033677) (lf 114912724033677)) (lf 1153061709118423230) (lf 1080976068271767619)) (node (node (lf 90673421238059478307602444) (lf 10805788698) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 65426781003799) (lf 3522847) (lf 6346391613663047041048))) (node (node (node (lf 7527046286980976582794) (lf 8043591150937750011934) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16711622839) (lf 7231799293808627335180) (lf 16711622839) (lf 16711622839)) (lf 1810649) (lf 3211631)) (node (node (lf 972878685320454280) (lf 9371783754641110941742) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1515697) (lf 738672804811276310) (lf 1515697) (lf 1515697)) (lf 138554908508340) (lf 918821190502998046)) (node (node (lf 1319071) (lf 141296371138568) (lf 1319071) (lf 1319071)) (node (lf 5436448841) (lf 13153894438) (lf 5436448841) (lf 5436448841)) (lf 3252619) (lf 1144046255204073539)) (node (node (lf 12752126127) (lf 17247944742) (lf 12752126127) (lf 12752126127)) (lf 14564384981) (lf 3260715) (lf 9371720692151699734552))))) (node (node (node (node (node (lf 1138821) (lf 7896017195049270280216) (lf 1138821) (lf 1138821)) (node (lf 7583703085) (lf 107762944933956) (lf 7583703085) (lf 7583703085)) (lf 16711885013) (lf 3457325)) (node (node (lf 43432789811215) (lf 8855274911780210950174) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622825) (lf 738667307253137420) (lf 16711622825) (lf 16711622825)) (lf 2105561) (lf 3506545)) (node (node (lf 50031738724379) (lf 9150512897748741242926) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105505) (lf 738672810179985430) (lf 2105505) (lf 2105505)) (lf 69826975031351) (lf 774711499381112872)) (node (node (lf 29140078370853) (lf 1157559253780561928) (lf 29140078370853) (lf 29140078370853)) (node (lf 16174948559) (lf 16375513126) (lf 16174948559) (lf 16174948559)) (lf 3326211) (lf 6346364587667236257808))) (node (node (node (lf 1188989886728896521) (lf 7600770212876601507868) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 168228903354419) (lf 141301337931858) (lf 168228903354419) (lf 168228903354419)) (lf 138003407855771) (lf 3547567)) (node (node (lf 82209907429036952849055752) (lf 9371927861033094037534) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124085) (lf 9396207628) (lf 4094124085) (lf 4094124085)) (lf 8255283307) (lf 3473789)) (node (node (lf 15944730714125) (lf 9371864822732938641460) (lf 15944730714125) (lf 15944730714125)) (node (lf 116561924366468) (lf 1098960780370280470) (lf 116561924366468) (lf 116561924366468)) (lf 13946306040904549089338) (lf 810743594935025710)) (node (node (lf 2751782949) (lf 725162012908371982) (lf 2751782949) (lf 2751782949)) (node (lf 14363033811) (lf 13154304068) (lf 14363033811) (lf 14363033811)) (lf 3408145) (lf 6346391609265000529936))) (node (node (node (lf 106507) (lf 9297996768450533867548) (lf 106507) (lf 106507)) (node (lf 846777897163571364) (lf 84671522357256) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832804045) (lf 3539285)) (node (node (lf 1243039678521868309) (lf 9371864816135868874792) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12684992669) (lf 137448483930126) (lf 12684992669) (lf 12684992669)) (lf 69826572574767) (lf 702645109250031640)) (node (node (lf 34636696870935) (lf 9372080996614564446262) (lf 34636696870935) (lf 34636696870935)) (node (lf 14027399305) (lf 1125984577426210842) (lf 14027399305) (lf 14027399305)) (lf 139105067245789) (lf 1116992771199623222)) (node (node (lf 1342104577880981514) (lf 141303619682324) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 134704470319301) (lf 137455329034356) (lf 134704470319301) (lf 134704470319301)) (lf 3490073) (lf 7600977371862391160848))) (node (node (node (lf 95117487743115) (lf 6420241643651337650206) (lf 95117487743115) (lf 95117487743115)) (node (lf 101167352135830) (lf 9127690248) (lf 101167352135830) (lf 101167352135830)) (lf 17114587351) (lf 3309923)) (node (node (lf 117659959279767) (lf 8043744281021662281772) (lf 117659959279767) (lf 117659959279767)) (node (lf 17114325151) (lf 11945787412) (lf 17114325151) (lf 17114325151)) (lf 68727329169461) (lf 900805692213452828)) (node (node (lf 122608365592719) (lf 9372081008709192351820) (lf 122608365592719) (lf 122608365592719)) (node (lf 120960239378572) (lf 11006754852) (lf 120960239378572) (lf 120960239378572)) (lf 1056889) (lf 1144027563506122819)) (node (node (lf 96768634421388) (lf 90170758316068) (lf 96768634421388) (lf 96768634421388)) (lf 14967038163) (lf 3309861) (lf 8043492068447412797464)))) (node (node (node (node (lf 13221568645) (lf 8043618169236979400728) (lf 13221568645) (lf 13221568645)) (node (lf 11879702701) (lf 14094180434) (lf 11879702701) (lf 11879702701)) (lf 16711884953) (lf 3277107)) (node (node (lf 113809185431691) (lf 8043681222930297585694) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228341787) (lf 801717702841647116) (lf 4228341787) (lf 4228341787)) (lf 9445732885817342951584) (lf 3342709)) (node (node (lf 10404369013426501148682) (lf 9150548926545760272430) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1613893) (lf 107762206408726) (lf 1613893) (lf 1613893)) (lf 2039929) (lf 918826688061136936)) (node (node (lf 99517413531813) (lf 738678858970333196) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027432081) (lf 107764085456946) (lf 14027432081) (lf 14027432081)) (lf 3482023) (lf 7526956208386795044880))) (node (node (node (lf 110512261111941) (lf 6346436651858344083484) (lf 110512261111941) (lf 110512261111941)) (node (lf 12215287987) (lf 17247944814) (lf 12215287987) (lf 12215287987)) (lf 1810525) (lf 3342661)) (node (node (lf 97316511015049) (lf 7379481348182792060968) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094074909) (lf 82472901722126) (lf 4094074909) (lf 4094074909)) (lf 1007723) (lf 3383707)) (node (node (lf 51129237069837) (lf 8855337975369133785142) (lf 51129237069837) (lf 51129237069837)) (node (lf 1761487) (lf 882790193923670042) (lf 1761487) (lf 1761487)) (lf 139654890217690) (lf 1080959575597277230)) (node (node (lf 828759099802157192) (lf 141296773939214) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 64327135158341) (lf 14093746258) (lf 64327135158341) (lf 64327135158341)) (lf 3522833) (lf 8043492064049366286352))) (node (node (node (lf 9597722763) (lf 8043735265026314502172) (lf 9597722763) (lf 9597722763)) (node (lf 1098981675319574692) (lf 738665113061720072) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 14832738461) (lf 3318163)) (node (node (lf 30238650343447) (lf 7600842279266732589100) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309023) (lf 82470754238484) (lf 4228309023) (lf 4228309023)) (lf 13503521126143666798638) (lf 783709902542848024)) (node (node (lf 52231030431771) (lf 8855419042361449857082) (lf 52231030431771) (lf 52231030431771)) (node (lf 972891882211803272) (lf 90167201546276) (lf 972891882211803272) (lf 972891882211803272)) (lf 1153060609606779068) (lf 918844280247222339)) (node (node (lf 1342130966965370890) (lf 10805755926) (lf 1342130966965370890) (lf 1342130966965370890)) (lf 1098999269854716114) (lf 3293467) (lf 9372080975723843518480))) (node (node (node (lf 86321394720901) (lf 6715398556030482104350) (lf 86321394720901) (lf 86321394720901)) (node (lf 3825639449) (lf 137448081276936) (lf 3825639449) (lf 3825639449)) (lf 778333) (lf 3228009)) (node (node (lf 84628054252200188107210760) (lf 7600878309163263246382) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564849) (lf 901140) (lf 1564849) (lf 1564849)) (lf 139104933028053) (lf 1116978477548462108)) (node (node (lf 8191210140627843104910) (lf 9372081028500401651824) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1504253957957607438) (lf 90167336337444) (lf 1504253957957607438) (lf 1504253957957607438)) (lf 2105593) (lf 1080981565829988419)) (node (node (lf 1433647) (lf 311329) (lf 1433647) (lf 1433647)) (lf 999917878962176150) (lf 3227943) (lf 6715371531134182948888)))) (node (node (node (node (lf 882795696314450053) (lf 9150548914451132366872) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11879686313) (lf 1056878) (lf 11879686313) (lf 11879686313)) (lf 52232909905947) (lf 3424565)) (node (node (lf 927828394321764490) (lf 8043735266125826129950) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8254873627) (lf 801717706868277260) (lf 8254873627) (lf 8254873627)) (lf 8121098281) (lf 3309943)) (node (node (lf 120409073901723) (lf 9298239972726016966702) (lf 120409073901723) (lf 120409073901723)) (node (lf 117111747322053) (lf 10067214358) (lf 117111747322053) (lf 117111747322053)) (lf 140754200461496) (lf 1134999473396146216)) (node (node (lf 98967322140804) (lf 17248124940) (lf 98967322140804) (lf 98967322140804)) (node (lf 8855378520966094717072) (lf 134152364916786) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3178761) (lf 9371630615761105649680))) (node (node (node (lf 756688309946753156) (lf 7527055294175667142684) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 29140480991253) (lf 78074452492296) (lf 29140480991253) (lf 29140480991253)) (lf 6241820701) (lf 3457357)) (node (node (lf 7674566190327676371080) (lf 9150368779262130241576) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107741) (lf 97866064740366) (lf 8389107741) (lf 8389107741)) (lf 62129722466349) (lf 756683906732064784)) (node (node (lf 85837127663781805736230924) (lf 9371900852629469298742) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5973286981) (lf 107762474844186) (lf 5973286981) (lf 5973286981)) (lf 139654822838458) (lf 819754092724666420)) (node (node (lf 101166882300040) (lf 88520216395790) (lf 101166882300040) (lf 101166882300040)) (node (lf 64327135043605) (lf 137453047332946) (lf 64327135043605) (lf 64327135043605)) (lf 3211543) (lf 9371720687753653223440))) (node (node (node (lf 1155085) (lf 9298140883638609985564) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 9127116808) (lf 65424633258023) (lf 65424633258023)) (lf 8523604059) (lf 3473761)) (node (node (lf 1252030385236410391) (lf 7822230229749414133804) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819325103) (lf 11006148628) (lf 12819325103) (lf 12819325103)) (lf 111225898279995991998988336) (lf 927825091357073432)) (node (node (lf 86441664234464075638292494) (lf 9372026955618059157562) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 59928551661581) (lf 97867541135396) (lf 59928551661581) (lf 59928551661581)) (lf 69827243663423) (lf 1135017065582231619)) (node (node (lf 7315365933) (lf 88521021112346) (lf 7315365933) (lf 7315365933)) (lf 1761367) (lf 3522845) (lf 7895909108658213191704))) (node (node (node (lf 6346382602072256233604) (lf 9371729702649489375262) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416639157) (lf 76973061865484) (lf 12416639157) (lf 12416639157)) (lf 1827025) (lf 3195245)) (node (node (lf 972865490711134344) (lf 7527109347266800336942) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1548465) (lf 84672461881366) (lf 1548465) (lf 1548465)) (lf 138555110105300) (lf 783713201077731358)) (node (node (lf 270365) (lf 725156514947497992) (lf 270365) (lf 270365)) (node (lf 1712209) (lf 882803388063301670) (lf 1712209) (lf 1712209)) (lf 3195139) (lf 1080983764853276739)) (node (node (lf 7449468943) (lf 17247862822) (lf 7449468943) (lf 7449468943)) (lf 5973385241) (lf 3162411) (lf 7527046284777389129752)))) (node (node (node (node (lf 40134926016521) (lf 6346391615862070296604) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686377) (lf 1319030) (lf 16174686377) (lf 16174686377)) (lf 138003542139091) (lf 3440961)) (node (node (lf 1187857) (lf 9371909846634584522782) (lf 1187857) (lf 1187857)) (node (lf 138001528610995) (lf 115458116829196) (lf 138001528610995) (lf 138001528610995)) (lf 197920146980904) (lf 3244411)) (node (node (lf 981886983952629915) (lf 9372080992216517935150) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 116561924391109) (lf 137449020801046) (lf 116561924391109) (lf 116561924391109)) (lf 69827377979483) (lf 954857684640227372)) (node (node (lf 161631833489447) (lf 1098966829160628236) (lf 161631833489447) (lf 161631833489447)) (node (lf 1522266157846519874) (lf 115461874925636) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3326217) (lf 6641530507245635469328))) (node (node (node (lf 900812294652559497) (lf 9371765730346996776988) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 93091568025198314593222676) (lf 6567716504954852261896) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14832853205) (lf 3293523)) (node (node (lf 29139004497941) (lf 8855256902879259574312) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091067) (lf 9530343438) (lf 16980091067) (lf 16980091067)) (lf 13429734148749316948012) (lf 900799095143686160)) (node (node (lf 8117414157133615939724) (lf 9371909859828724056118) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12101460473106039078920) (lf 134150754304026) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 114852675792889672658419772) (lf 900819985864613942)) (node (node (lf 3959808011) (lf 10804838420) (lf 3959808011) (lf 3959808011)) (node (lf 119311307530437) (lf 16375513198) (lf 119311307530437) (lf 119311307530437)) (lf 3326231) (lf 8855220860888101011472))) (node (node (node (lf 42334217805837) (lf 6346436652957855711262) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642841239) (lf 97865662087176) (lf 105015642841239) (lf 105015642841239)) (lf 14967070927) (lf 3162467)) (node (node (lf 118209782210711) (lf 8043618180232095678508) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 97859890626580) (lf 12819292319) (lf 12819292319)) (lf 2007157) (lf 1134990677303123992)) (node (node (lf 122606218076311) (lf 9372081006510169096264) (lf 122606218076311) (lf 122606218076311)) (node (lf 121509793800333) (lf 882795694166409252) (lf 121509793800333) (lf 121509793800333)) (lf 140754602934462) (lf 1117004865827602499)) (node (node (lf 97318390243469) (lf 10335821850) (lf 97318390243469) (lf 97318390243469)) (lf 12618104422856315822102) (lf 3178789) (lf 6420178589958019465240))) (node (node (node (lf 7527046286980775231620) (lf 8855256897381701435422) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416622761) (lf 82472767504396) (lf 12416622761) (lf 12416622761)) (lf 1810641) (lf 3244399)) (node (node (lf 1269787) (lf 8855337970971087274030) (lf 1269787) (lf 1269787)) (node (lf 1515681) (lf 6567779563046216957974) (lf 1515681) (lf 1515681)) (lf 1135043461982617780) (lf 981871586225709086)) (node (node (lf 1319069) (lf 9127075848) (lf 1319069) (lf 1319069)) (node (lf 5436416017) (lf 107760058925094) (lf 5436416017) (lf 5436416017)) (lf 3260675) (lf 1135043453861691459)) (node (node (lf 11812593806) (lf 11946696754) (lf 11812593806) (lf 11812593806)) (lf 14564384969) (lf 3309867) (lf 7379481339386699038744))))) (node (node (node (node (node (lf 1130628) (lf 8855256894083166552088) (lf 1130628) (lf 1130628)) (node (lf 3288670225) (lf 1157559257807093828) (lf 3288670225) (lf 3288670225)) (lf 14564368537) (lf 3162419)) (node (node (lf 43433863553039) (lf 9150422816960100646942) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622809) (lf 7231862344203410636812) (lf 16711622809) (lf 16711622809)) (lf 1777825) (lf 3178869)) (node (node (lf 50031738740763) (lf 9298086850338686091310) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445588753034933305504) (lf 10066640918) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1684415537923153974) (lf 783718698635870248)) (node (node (lf 160531650773029) (lf 725157614727577612) (lf 160531650773029) (lf 160531650773029)) (node (lf 14027448465) (lf 966694) (lf 14027448465) (lf 14027448465)) (lf 3350935) (lf 6420151563962208682000))) (node (node (node (lf 1188989886728962057) (lf 8043492070646436053020) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 168229171789875) (lf 17247879276) (lf 168229171789875) (lf 168229171789875)) (lf 1126021967399051474) (lf 3178821)) (node (node (lf 79724190736521) (lf 9372026940224896368670) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124061) (lf 137448349712396) (lf 4094124061) (lf 4094124061)) (lf 893035) (lf 3506557)) (node (node (lf 33537051025429) (lf 8043744285419708792884) (lf 33537051025429) (lf 33537051025429)) (node (lf 14430101705) (lf 90170288537626) (lf 14430101705) (lf 14430101705)) (lf 140204713140443) (lf 819750794189783086)) (node (node (lf 2751782921) (lf 725164211931660302) (lf 2751782921) (lf 2751782921)) (node (lf 14631469267) (lf 137452107808836) (lf 14631469267) (lf 14631469267)) (lf 3440913) (lf 6420178585559972954128))) (node (node (node (lf 1812062219) (lf 9371783744745506291740) (lf 1812062219) (lf 1812062219)) (node (lf 9002857885867424759972) (lf 738665108229881864) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16980353237) (lf 3359063)) (node (node (lf 1243039680132481045) (lf 9372026945722454507560) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16980091037) (lf 1125977980356362254) (lf 16980091037) (lf 16980091037)) (lf 62129856700463) (lf 711652308504789016)) (node (node (lf 52228882915351) (lf 8043699252721969889338) (lf 52228882915351) (lf 52228882915351)) (node (lf 14564270217) (lf 801730896981180452) (lf 14564270217) (lf 14564270217)) (lf 1153060609606975708) (lf 1135007169977540662)) (node (node (lf 1342130966965370924) (lf 17247944724) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 134704738771141) (lf 16778215542) (lf 134704738771141) (lf 134704738771141)) (lf 3195163) (lf 9371864802941729341456))) (node (node (node (lf 112709673787531) (lf 6862963501421172195358) (lf 112709673787531) (lf 112709673787531)) (node (lf 104465954168982) (lf 9127706632) (lf 104465954168982) (lf 104465954168982)) (lf 14967038111) (lf 3342691)) (node (node (lf 1253401) (lf 9372026947921477763116) (lf 1253401) (lf 1253401)) (node (lf 96718788214909369626001440) (lf 13153894420) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1675407239156768852) (lf 918820090991370268)) (node (node (lf 7010483411371519295630) (lf 9372081013107238862932) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 120960037978252) (lf 134151425392676) (lf 120960037978252) (lf 120960037978252)) (lf 1056881) (lf 1080980466318344259)) (node (node (lf 103365905588364) (lf 11007172644) (lf 103365905588364) (lf 103365905588364)) (lf 122609976631447) (lf 3326245) (lf 8855148807692109463576)))) (node (node (node (node (lf 11074117765) (lf 9371864807339775852568) (lf 11074117765) (lf 11074117765)) (node (lf 11879702697) (lf 1319020) (lf 11879702697) (lf 11879702697)) (lf 9150562459341049888920) (lf 3309875)) (node (node (lf 113810124972175) (lf 7600977379558972555294) (lf 113810124972175) (lf 113810124972175)) (node (lf 3959840795) (lf 9395552268) (lf 3959840795) (lf 3959840795)) (lf 876611) (lf 3211639)) (node (node (lf 102815008792731) (lf 9371909855430677545006) (lf 102815008792731) (lf 102815008792731)) (node (lf 1459208065542299714) (lf 882787997719232534) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 8121147509) (lf 927833887450095656)) (node (node (lf 99517413499013) (lf 1157515273583230988) (lf 99517413499013) (lf 99517413499013)) (node (lf 16174948553) (lf 115460666966066) (lf 16174948553) (lf 16174948553)) (lf 3514795) (lf 7822104113566684741648))) (node (node (node (lf 110511187435657) (lf 8043537106642709839900) (lf 110511187435657) (lf 110511187435657)) (node (lf 12483723443) (lf 137449758998638) (lf 12483723443) (lf 12483723443)) (lf 6241869901) (lf 3424585)) (node (node (lf 114908697059465) (lf 7600842277067709333544) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107765) (lf 84671925010446) (lf 8389107765) (lf 8389107765)) (lf 59930564993069) (lf 3506559)) (node (node (lf 51129237020685) (lf 9150485880549023481910) (lf 51129237020685) (lf 51129237020685)) (node (lf 14362984648) (lf 10335076378) (lf 14362984648) (lf 14362984648)) (lf 139654890217658) (lf 1116988373153112110)) (node (node (lf 101166882300068) (lf 801729253887852558) (lf 101166882300068) (lf 101166882300068)) (node (lf 46734814781461) (lf 14093762642) (lf 46734814781461) (lf 46734814781461)) (lf 3178773) (lf 6420223621556246741008))) (node (node (node (lf 10403029131) (lf 8043744272225569259548) (lf 10403029131) (lf 10403029131)) (node (lf 1098981675520925860) (lf 738665113598590984) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16980353181) (lf 3375457)) (node (node (lf 47830836387863) (lf 8855220876281263800364) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243487) (lf 82471291109396) (lf 4228243487) (lf 4228243487)) (lf 13503584176538449985582) (lf 819738699561877528)) (node (node (lf 34636696838159) (lf 9150566947541339553850) (lf 34636696838159) (lf 34636696838159)) (node (lf 1679437) (lf 1098968476816818212) (lf 1679437) (lf 1679437)) (lf 1153060609204125884) (lf 954873077803057219)) (node (node (lf 1417261) (lf 141297311383574) (lf 1417261) (lf 1417261)) (lf 1098997070630109380) (lf 3391773) (lf 6346382606463792283672))) (node (node (node (lf 95117487743109) (lf 7600842271570151194654) (lf 95117487743109) (lf 95117487743109)) (node (lf 8120639541) (lf 78074720927756) (lf 8120639541) (lf 8120639541)) (lf 106390194915959185433296928) (lf 3309929)) (node (node (lf 84628054252200188107194376) (lf 7896026214343152943150) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564833) (lf 16375513108) (lf 1564833) (lf 1564833)) (lf 139104933028021) (lf 1134992876326379548)) (node (node (lf 8191210140627843072142) (lf 9372081032898448162936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14027448463) (lf 1125990074984267812) (lf 14027448463) (lf 14027448463)) (lf 2105585) (lf 1117010363385823299)) (node (node (lf 4228243495) (lf 1318950) (lf 4228243495) (lf 4228243495)) (lf 5973401673) (lf 3260711) (lf 7379454317788934766616)))) (node (node (node (node (lf 1122313) (lf 9298122867041077215256) (lf 1122313) (lf 1122313)) (node (lf 11879686289) (lf 2105454) (lf 11879686289) (lf 11879686289)) (lf 67626072694811) (lf 3350935)) (node (node (lf 927837190414786698) (lf 9150539910550412492830) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 103916399648923) (lf 107761535320076) (lf 103916399648923) (lf 103916399648923)) (lf 7583899689) (lf 3449251)) (node (node (lf 120409073868939) (lf 9372026949020989390894) (lf 120409073868939) (lf 120409073868939)) (node (lf 112713432342661) (lf 10067230742) (lf 112713432342661) (lf 112713432342661)) (lf 1153058410180837560) (lf 1144006672785104936)) (node (node (lf 98967590576260) (lf 88520082161676) (lf 98967590576260) (lf 98967590576260)) (node (lf 1728595) (lf 11946344498) (lf 1728595) (lf 1728595)) (lf 3211529) (lf 5829873768000938803216))) (node (node (node (lf 900803498022609028) (lf 7600842270470639566876) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 64324987412517) (lf 738665108095533064) (lf 64324987412517) (lf 64324987412517)) (lf 8389369933) (lf 3440975)) (node (node (lf 7674638256168252850316) (lf 9371729708147047514152) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107381) (lf 107761669537806) (lf 12685107381) (lf 12685107381)) (lf 68726792233005) (lf 774698305241579536)) (node (node (lf 121506572230797) (lf 8043744286519220420662) (lf 121506572230797) (lf 121506572230797)) (node (lf 4899512329) (lf 115459056353306) (lf 4899512329) (lf 4899512329)) (lf 2072701) (lf 1080962874132160564)) (node (node (lf 828759099802157192) (lf 1098966829294845966) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 102762974726248130400632900) (lf 901228) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227927) (lf 6715398548333900709904))) (node (node (node (lf 24740957921293) (lf 9371927859933582409756) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258007) (lf 945830694041731080) (lf 65424633258007) (lf 65424633258007)) (lf 6375989279) (lf 3490145)) (node (node (lf 1252047979033067543) (lf 9150395803058917769260) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325087) (lf 90167201529876) (lf 12819325087) (lf 12819325087)) (lf 17181843664) (lf 981868287690825752)) (node (node (lf 86441664369572614550798350) (lf 9371864833728054919240) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12249124504285802504260) (lf 801730901007810596) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 115457138711704186097745982) (lf 1144024264971190339)) (node (node (lf 7315234829) (lf 801729254693158938) (lf 7315234829) (lf 7315234829)) (lf 65426915254355) (lf 3359007) (lf 8043483061248158040088))) (node (node (node (lf 7526974222789667537028) (lf 6715425577628246376478) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416639145) (lf 6051207673089068548108) (lf 12416639145) (lf 12416639145)) (lf 2105567) (lf 3244397)) (node (node (lf 972878685320454294) (lf 7600896323561772761134) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1548449) (lf 693636813369327638) (lf 1548449) (lf 1548449)) (lf 138555110105268) (lf 819741998096760862)) (node (node (lf 270361) (lf 1157502079175065608) (lf 270361) (lf 270361)) (node (lf 5436465229) (lf 11945787430) (lf 5436465229) (lf 5436465229)) (lf 3219847) (lf 1117024657037197379)) (node (node (lf 61026049777679) (lf 10805428262) (lf 61026049777679) (lf 61026049777679)) (lf 8120901705) (lf 3195179) (lf 7822194189957278826520)))) (node (node (node (node (lf 40134926082057) (lf 6420178592157042720796) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686353) (lf 2105462) (lf 16174686353) (lf 16174686353)) (lf 121510733439131) (lf 3473729)) (node (node (lf 9346855575561) (lf 8855419026968287068190) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001260109979) (lf 9396125708) (lf 138001260109979) (lf 138001260109979)) (lf 197919609782312) (lf 3342715)) (node (node (lf 981886983818403978) (lf 7896026217641687826484) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 954875284611965060) (lf 1098960780236013590) (lf 954875284611965060) (lf 954875284611965060)) (lf 69827377979451) (lf 1080958476085649452)) (node (node (lf 161631833538599) (lf 1157559254048997388) (lf 161631833538599) (lf 161631833538599)) (node (lf 120410953392339) (lf 13154222148) (lf 120410953392339) (lf 120410953392339)) (lf 3178765) (lf 7600761199080276983824))) (node (node (node (lf 1138699) (lf 8043618171436002656284) (lf 1138699) (lf 1138699)) (node (lf 101716973740197) (lf 82472499068936) (lf 101716973740197) (lf 101716973740197)) (lf 14832853197) (lf 3342675)) (node (node (lf 46731190542357) (lf 9150404808059149271080) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058221) (lf 9530359822) (lf 12685058221) (lf 12685058221)) (lf 69826572574827) (lf 1080943082922860560)) (node (node (lf 990895282853224588) (lf 9150666024534118629430) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14027399365) (lf 10335731738) (lf 14027399365) (lf 14027399365)) (lf 114852675792889672658288700) (lf 927841584031490102)) (node (node (lf 7181131823) (lf 1318932) (lf 7181131823) (lf 7181131823)) (node (lf 134704738771155) (lf 966766) (lf 134704738771155) (lf 134704738771155)) (lf 3408153) (lf 9371729694952907980816))) (node (node (node (lf 9887652997286160605194) (lf 6715371534432717832222) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 855785096552530070) (lf 801715508381892616) (lf 855785096552530070) (lf 855785096552530070)) (lf 17114587355) (lf 3195235)) (node (node (lf 100066162573463) (lf 9371864818334892130348) (lf 100066162573463) (lf 100066162573463)) (node (lf 17114325175) (lf 311316) (lf 17114325175) (lf 17114325175)) (lf 68727597867093) (lf 1143997876692082712)) (node (node (lf 122606218076303) (lf 9371927886321861476428) (lf 122606218076303) (lf 122606218076303)) (node (lf 120960239378628) (lf 882795694300626980) (lf 120960239378628) (lf 120960239378628)) (lf 2105473) (lf 1135019264605519939)) (node (node (lf 103915460010125) (lf 17248239642) (lf 103915460010125) (lf 103915460010125)) (lf 14564384979) (lf 3195173) (lf 6641539518842936737816))) (node (node (node (lf 7527046286980976582788) (lf 9150404802561591132190) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416622745) (lf 6051225687487578062860) (lf 12416622745) (lf 12416622745)) (lf 2105565) (lf 3285391)) (node (node (lf 32437673631771) (lf 9150485876150976970798) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105529) (lf 7231862349700968775702) (lf 2105529) (lf 2105529)) (lf 69827109511255) (lf 1080950779504255006)) (node (node (lf 1319065) (lf 10805641224) (lf 1319065) (lf 1319065)) (node (lf 7583965201) (lf 14093533222) (lf 7583965201) (lf 7583965201)) (lf 3285391) (lf 1144050653250650179)) (node (node (lf 104465417232526) (lf 97867340365874) (lf 104465417232526) (lf 104465417232526)) (lf 16711885015) (lf 3326251) (lf 7600842268271616311320))))))
set_option maxRecDepth 524288 in
private def p18767 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24940c685bf00fb1224182830300fe01f402680b880e3202c0078055030615b42b489630ad625942448485060a0c0c17f86130f8e02e40268071109601f421d82b5031a2494137846d017a173a236c1750ba101c62448303060a02e4040880b00aa060c2b4856b12ca15bc4b0855f090a11fc17f82f900e2237c10284b3056625cc4c181db0c0218142c9858d0bae1a9407d89c30276150c40780e901fa11b44e7815502b6224a309c80b001e11fc18282f9013a184c0c6807f00f2013c09d46138ad2121418282ff124a173c0a7c5691016003c23f830505f2053c05e884b0b7f04ec157c04f000d053e2b6856912c60fe4137856b12ca0abc2b7896106fe082c0bc880b00aa060c2af8477060a0bc411e86130b1216942df861b014203ac17380810196053c0b7889290170c0c17c81e7101520f611e8c470b7d202e2b4856d12c615bc4b0849312ae1254462883d0f8e15ac4b2847f060a0be446f84b31332015c405483d89120c1418180310175202e09f884a8f83189c18946318cba124230fc56d0ad2258c2b5896505fe0be426e84e1049e24922e7c0fb101d162e28d85690ad6259423f847705f20bc4151842b129214844af44fd86060be40f141238246073c259805700fe266221bc009000d0da6181827185fe08260d781b50016001a099c56f0ada15a44a089430266124c4984153831a078a099c5690ade250409980170ada250c18182ff092a06d446041338ad215b44a1856f128215ac4a28489090a0c0c17f8495118204cc4c1834d036e12cc25888db1266063418a892109fa13844c241338ad215bc4a0856d12861254460856b128a0824019803110161f040bb837f026624cc21b84b102a6015405285a50b1218c41ac41538ad215bc4a0856b128a12c44cc80590b9d04ce2b4856f128215b44a18495118200c43e08033101600b41388209091211fc0998369062a054c2c588db00ae173e637883c8b1715a42b789410ada250c24a88c10ad60c0c17c81eb1436063427e41538ad615a44a2856d128624d426f856f12820c0c17c8999133e12cc27e8c4511b504ce2b4856f12820dfc2b6894307f205dc02a80a50b4a169c2d485890b1616342e785c10c3e19540768133107a01ac0034133819615ac2b489450abe11dc18282f108760ad4237813305ce054c07e816b110109c61388273118200cc40542098412082c46080310f8131c62f2862b8c9a18aa50dc56b0ad225142b68943126a137c50d49c78a1e271a4f1c1050a42278a313c4910c4e1a6432e4c6f88fe0c1417c813e98db0a7c118463b80a204821cec39d0afb000c31d867f0af931ae14f811898d3056c08d4c67891212140088009069931962f485958d321652631cc13033d3186028800698bf08ec0c5411185ae04440b64c5d85e211dc0b64c5b82fa04ea62cc3a50851315e10681e698a311746288c4c89b715bc1c784da98ab0c54222836098a715bc26d4c51887a10fc1924bd589222f540e44c4f89a61332626c38306821232355c6ab05cd312e0c681b6981b013c03a46578b22196a2dacc0d0b69190635186408b1f163c32b846e8d57186435686aa8b8f171c624c69b0b69311e35186128b931a442e4498f842a0afc0c6898f131a0c1a622c18d03c1174609a823d0ba2185634b86149887100c1c4831506993106225854e8b97172c61fc67f0bf503e60bf80f882cf05ec16b81668c8f1ab43234c3d897630ee2fa86738d3219ca2b9c5730ce612e261ccc130335197e32f8490986f17bc2dcc67f0b7124062b7856b0ad2247448b84b1120130d601f80068b0f17cc1ce85870c7d30ce02481f1039930c65fc85e8985f01346044c2d801e2f92615c5870bfd30a62c085fc984f161c2f94c2587d203922bbc577033d301e12a8c0717f915fe306857f184715f40014c21801a001a49fc56f0ada125c24c893e8af715ac2b4857b0a59307e1898c1d8c4e15cc2b8c5710005306e18583ad0cc5179e2c385e6983312ac5f0439b86160e6a60bcbf90be92f5e2558bd697cf000c5f3818a8b5f1a642d7410b8086049408544c18982124231ec64d0c79198e248839b0cc619fc31d457b8af611fc23b8428982b07cc0e44c13892217ac34d865e982318f4326860e981f07dc0cf457b8ad615a42bd852e981b1a6c3044c0b84aa2fb62488bed0451302600880068aef17ac2bb86090451032609280c8980f067c602cbcd0c11300e1128609180315dc2f5819c93a3094c4e84bff878a13d25fec25504512fee331849097f31a642ee459f8d32167a5f6c663179319fc306457b942e0a242bd49158a0a246a2bdc9150cc215ec2fc8bc8922b12ac178830303f607cc5f648d38ade15ac48a88d2979312ac5e489de97ef15dc2f581988af315e40014bf584a2067a5f9c6990c4d2fc618a835e922b15bc2b584b5096e24525f7c19f17c72f8c2f54bed8ada15a417f82f1143e1244399872f17da13fc13383e90e55234e46984b1119d2fb62b685690e4e1ccc280872e8b07124433285818b0616040014beb83122fa60018be78bba1a642b84063824a018a5f2c04d000d2f8e2bb85758aea000a5f0c49117aa07325efc6910bf12f762bd8bdb8cc212425ecc3e907512f5e5e4849117ab17e45e9c6910cc12f460cf8bcf8bee2f3634d85ea9797012c0f984ab03992f2602581f30399) (ReplayFast.packedGroup 6 0x14c50881f50b560a54469806b11e901a62bd80810ba20be417882a3060615ec04081ff142e014c03485aa8af726cc02889f30af626cc026847f05f201442e189df060a04f4048856908ee0bc4151842b1446176c2d68a168ba3122423b83728b8726cc02885c30b9f15ec4f945c3942e014423f82f9060a013409e830305e20a8c0fd85ab93be288c14a847f08ee10ac2d585ad8aa6287a2d5c56900ca1814263894a8b531a6c11885eb17e9164e3dd87c501121eaa2c6c56b0ad214bc08b852c8b1715bc489856b12320c0c17c84b303d623422afc8f1122a2432236c2550522067c21ccbcf038d0fce1c4843f091904fe0be813e87670ad42a040db81b609e405642b387fa118c1c1848c82b311bc2c6815882a305e402c8439026904ee237858b01d502b620080f680e302b40d58038805b01c40168be5027500b60a88009001e00b2038c47f091205441b0856b0ad20c0c17c896503ce23ac038805d18de216a0c6c365063d05462b585690ada25bc03282b3068615ac2b4830305fe05440da88c882a315ac2b4856d12de1254032402d805a15ac2b48305090a11fc17f82f9049e03ec2d583d31252206c0a889c4827704ec2b585690ada25bc032830305fe12540d788c882a303044b3413b8ad615a42b6896f00ca0c14244830302761f3405c82b30ad615a42b6896f00ca00c4347413b805a15ac2b4856d12de0194182848508fe0be42c9800b027604fc42d865306860f4c2368967138a267c061849500ae24a4464818d11d504ee00b806506fe082c0bc856b0ad215b44b78055014a16b42d486250d06196c2e182b3002e00b42b585690ada25bc032855f060a121423f847705e20d0c1e9896707e6173c23689b9140e12541d988c908de00cc40d813b04e60544076446d8ad615a42b6896f005a173c236850f1411164e30f800f0b2600b42b585690ada173c4b745938ad615a42c9895d060a0bfc24280fb10360274016856d12de019423f85d110b602fc4b383d30d421a3a30fc5690ad60c1417f848501f6206c0c1802d00ca11fc17c813f0d4a216c05f80bd12ce24a41e986ad00ae01644758965031a0c5430f88c88d5b15ac2b4856d12de019417f82f112ee124c00c895d11920c544c780708d4b262c4bd809f13451a86016856b0ad20bfc17c885b017e02f44b38929062a093c0c6807e88db00b42b58569090a11fc18683b508d916ae016856b0ad215b44b7848508fe0bfc17c824f07a624a4271896688db0f4c4b341db8cb216aa050c20b06fe02820a8c16f02a222a209dc5690ad6206c182848508fe0be4157813b10b602fc4b383cb07d2001c0ed80e0805b15ac2b4856d12de0194159830505f211fc016813f0276013c633800680fb013c21b402d8ad215ac2b6896f00ca1224242807d08da15a42b5885b02ea15b44b7806505fe0bc400b86a104e60fe4249849512ba2324016803102461f3402a820b06fe02942d486830b8603b4065800703b622a4066826712891a862b585690ada25bc032881b0d42194e2b4856b0ca501f62b4856b00fa194e4ae859380ca15ac2b4856d092625ba03ec5690ad6194c494885b0ada25bc0328305090a0bfc1a180fb1036048c00886a500fa164c34746a58ad615a418a8967017e2702350c0330d1f125446446538ada15ac11984f68c3f125c4ae460187d20382038c60100e1187600683430641174e32c85d28c270d0c01d45db8bb6215c42381071055176e309888b0202254a091c30305f2079c09145918b22176a091c48908fe0d9403881231421186e1a180388c27041407f88a48c0b15a441c856b0ad2247448889e311f5175e2eb87a300ba1ed22ebc05900b620ca032c56f0ad211fc18282f900ca175c09f88588c070d0c01b4601824626622ebc065091211fc2eb83651015175e032830305f2175c30089988baf01942b7856906060be402e85d68c03079c09145d783ce239a2e8c2af08fe0c1417c813a8b9f271c4e245c18d2e1702102c61d05cd076e182804d040901960ed80070ade15a4182830305e2013402785d103f2317448b88a701061f2c033806500e2048c2e789f483b70c0c17f800f001206b463381da8ba315ac2b4856f12da11fc23b82f905e2013402789ad0af60a8c21589bb12aa14844b445cf8ade15a418182f1010207e40f889168b8b05dc07780a50b4f170434b85a68b7f07d44fc45a58cb217122c9c30305fe312a2c6c5890c9d162e2e086970ca5162635685d68a7b1a6c34744fd98220892102c04f18b9048e2b7856b0ad2048c102896c88db0d34159c49312b9081625a88ea824715bc2b4812283b715bc2b6856912d6231c24c895a829f28044e889fa824712c425b88e680e301c427e80710ad215b44b1856b12ca15bc4b0830305fe237c249849512ae23140db8017006200b43e38123109631bc2b7856912c21f1c1bf856b12ca237c259897305660814038855f00aa01e430f80a5009e16942c585890d4214f2038c56d0ad2258c2b7896100e2125446240718ad215b44b1856f12c201c4249895680e3202c02a81830ad215ac4b2856f12c201c400b80310f8e05e4105837f014a16942c48603029e24940c688df09660acc0ed414f8ad201c4019880f00621f1c2b689630ad62594270814e80e3202c00785690ada258c2b5896508fe0c1417c807109c2)) (q (ReplayFast.packedGroup 6 0x3da407c21918a5202e11981948f9b04cc2f746ab8d56155a3e5c27d03691f1e121822c8f8b004c26d821d0432064a030c1d700c101fe615868080f701fc002807a8f7f2fa40c347bd8a6a14b415e854c8f770b0c2a647b598e2061a3d1c5e117be072a134c209044d099613482eb04c91abe1478bfc8d5b069c0ce46a5878a0c92351c41d08421232350c5330a9a0ba42a5469f8ce618c234ec3c507491a6e60e830e8d331544285469789a6127a09bc11b02fa04dc246469384b20362348c3ab0d1f00341a183228d13154429846878346061a341c1f5039119fe0fa8bd48cfb0e04190467b84b2067a33bcc4901b119ae12a82708cd307c40cf466787fe145a332c33107560c8a330c28904a208c232ec1f10391185e30b85568cb7029c01c454f8586153a32bc013039e195c32cc1a10325195e1a784b506420cc424f46558a1e13a22ffc5ff0921194e07485b981ae16e461146518b02183c112464f853208ba326c2390449192e22782c7027d19261ae83248c87074c31dc1a9030d18d62bc857117be2fe40e5818b0bd70a242f5462f876208e427ec4fd02e5189614783688c47013c6044621851e089c0e58233039e065a30fc50f0cbe186e29e85088c330eb40b946178b1e1aba309c2430c09184600983248c1b0c2c0014605853e08ba2ffc63d02e517e600981968be7003c15745eb846608ba2c3c30b0b0d01ae264806a8bbb003430945d5801a186a1d9c56307650c4e1848312826305d4098413582ea04d22abc5610aad0c461848310861f0c2418740a582f20292077c17701dd03ae0bb80ea81db05dc076453f8ac614fa2a1c5630a8515062b1854089ab159c26a45d18c4a17522e7c6590c95000e30b80028b9b185c30845bd8c2e16f22cec6170b39170e32685cc8b7719342dd45b38c9a16ca2d0c64d0b41166e326859a8b7f1a0c31a45b18d2e190a2d6c6970c5d16ae35186488b4719fc34445978cfe16c22c6c6910ced162e34d866a8b0b1a6c2cb456f8d321a1a2b6c6990cd11246332849088df196c237456b8caa11ba2b4c65108dd0e66327846e85cf188417340038b0a000a0b9c30b073105560b9815482af05cc0ab40a382f2028a056c17f0159157600983228ab70ae462b4071801601c2050c179014115661c48c548a9f15ac62040bb830202ea05ac181016902ce0c080b28173060405c40b7830202da09cc17d027104f60be813c82df05ec0b7416b82f605aa26cc56f09b1135e2b784d681f705fc07d40f582fe03d207bc17f01ed15362b5854e8a9715a42ae45198ada146228bc56d0a2d14562b685148a2715b4289416982f605a20b6c17b02d915262b4855a8a8f15a42ac45218ad61532260c56b0a9512262b58548890b15ac2a340db82fe036a1b4c2290412072a181c2e708de195c31142ff892211fc32e42f98c320b9a178c2e70c4a188a138c229039a082661f860c8407056c04a41ff82b618ea08bc051022d07f62488bd30cf9053e0fe82ed0405048e25481fe822712a42a982f880cb19342d1402d86060194016827080cb287c18182f1022602040fc8065005a15b424484850b7e16ac0a7858d0656001c29083a518ce0c641a6800b0246174427f858b144d08062878508826719fc349406586d2287c089808105e20c0c10082090b560bfc2d680650ada15a44fd858d0ba2170a032c5ad05fe044c2d5820907aa02041788303040215a40998251181e17cc30b86670b9e17440328733098117462b7856d09fe130c48945cf8ada15a448484ff1209170e032891b092a22da2d6c1130b560204178830304020ca40a742ff822616ac10483d501020bc41818201145a27e45128133061601241288bee84130c0c01682ff041216b22dfc113010217422d6c1130b560204178830304021484195814e8a43044c04082f106060804290414f8ada053a2c6c56f0ada240c4828495115d053e0a7858d116a124c45645ab83e216fa1b4c02d06d115ee49d849511751496348867c88ff1a642ee818688ef2f3431442f98a4a2f7434e414f8ade15b42bd41138ad215ac089852d0a5e26cc23f830305e207ec01682ff05f20984150811501360da4194832d0abe053c23b447f8ad215ac297829f0b9d053e23f89c9029e095c4f545218ade15b4290458d892a125c47f457b922622cc24c88fc8abf056c0724521921a22c424a890a8a0717fc29286170d3d11de2b7856d08ee24fc4968495125d11fe0a7825504b2272a23bc56f0ada22f445f849311710c16609819c8227285c4f981f306060bc40fd8a23005a15b42b48a1f0aa60194089891a83ff154c26741338ada15a42af81330a0213fc47741338ad215b42af81330a06243a08bc15b0135044e24a8369116d044634d867a80d3199c248405380220c82016c02d0b1a173a016c3030af6020417881ff0ade122423f8053009e26542e88a1703ea00b41b28a111202075c034402d80a6285c255857b03ea288c04085d106060c14244804f016e0bc40ff803f0ad211dc0e781c90bf21a443308113143e154c48487bf005a02140888874805b15a401689110a4223ea089ca2301020c0c1828489009e02dc2b7856b022e044c2d5806b120e147c47b45ab8ad21ccc248406b89861ef4042887280d3233c26188cc80a701a417c82f105460c0c2bd808103fe277c2e88a171446) (ReplayFast.packedGroup 6 0x494052420782f6159c0dbc909113d04d60bd818301fe122c18081350ace314c44f4135830605ec07f87e503021eb400d888d017a0a9c0b8817d0916120417385d302a2212409a8bf1112904d62458481086a04d402a836483071f9417e818102f605c40be82f709020c0441387a105920aa442a854d09ba0a2c27784ed10762134152826d01820fd44b88207105e2424428820b040a170430a80ef047a005c0c181b6840f0064103898f01dd0a2e145855788f20bbc2a5428b82fa06043d0830109161f94429827318a62144105856502f6209c164852302e2176c22c828b05e21ac42ab84d3141d0aa60bd817d104e0b243f282a9108a214c13986ab0a6e14ca355c56302fa06043d0817b104e148c23c817109160c041778a290a92176c22c8c5310a2082c26986aa908b121c17e85188a4711e4177851b0a92148a421c17b02fa221c08088428fc305ec0be88448fa305ec0be817f0fa204043f0488981420494075443b81fe10ec45147e582f605f40bf87e501fe1f5a291c48105ee146c290818102f605f424583010bb6148c44487c312a2082c4a6495182fa20fc24082f70a3614844a8843b056a05ec441845905a21584245830113be27444a6cc53129927460b8817f101a06043e1848705fa0dfc18183f913a1277e0bf880d090e0bf413989d18a32253a484c48b0602314a291c17b02fa148c28f8908911305ec0be851d108b2114444466b83e619aa4e7c27504cd19760e8818682f3012432e405f82ea05e4022805e9397101c07d40dd81ba119c0b544f1850213c428b49c9842e02ea1e4c3c707920c1a4e3c04b0005271621f83649387162c2ef49c1800a31a24dec3ad0ca926ee255849092cb10fc2ae838912c919260088648937311cc23a834d065d256e169819712b606524d9c341064526b625186308bc70744064818b0b2e178a4d1c00917c91f0618487c08cc70c2c33141e3830205f417b848b09020c041af807b03c606040be800f00ed24f617e817b05de05fc13080de9273090c0ca469f89461a7a44dc17b02fe24e444d80cd102522760bd817f127a22740668818933326644cfc049136126660c0803f02f6024c177830103f518060bd817f0c0126560228992931f1704102415788b20b440ab498b8456037a2bfc57f045126165f98bf9062203040c44983876a19ba4bdc3090b0119be19b850f062219bc25045a780a2056c0ff81e98232110c09f41e593de09644e640ed83ca0bd40f440a384e60fe407685a7014525ce13b820f0369059e4b9823102ce0b5c0b6897787ce25ba4b9c2dd12ae05b44b7c4610751077e238847d06e507760ee81df049925b616f84650a9519be315866e92d70ffc2894969888214824b3c52109f5259622d830707fa0fec2ae43f388b60fca4b1c4d3097925862228306857f064c15f819486cf0e041b9436386ce11f41b1495f8b3a18b24aec0e9004d00ce205803287e70ff41f9495b84ee25524abc2dd01ba119c0b74955842a0ae4126495393aa04944de494b8092000a4a4c385128f084c629438f871e135a4a2c46702d123ee25688fa92870b5c230811502d525061628c5a927f0ffc28c493587f60e7c1f64285850a145a499c46505be1522288c4a70a211036206828701f5087e10f80ba9263069c25088df033924be20680f6826f10fc22283a6805b00b409b46a3805a1a8a1f9c02d07e50ace01682b2925b00b4628448d805a3132183c02d09190936016830684970934179824a92132424451484582022112494c0410b01071e32c81c6924b127c32c84bc924306840ca491d8612160a48dc36500220d7a48cc2391205224632f858b0d2d2126424889101fe251a435c4250235219e40e886b020a219a053c0a7006d245e0d3819a922b004c0c94913852a0732488c1d3030d243e1298224921b30ac0e5468797d21a1a485c50f09a61dda101c051040524264a880ff10a907f662d807a824707f4091490786620c42482c3ad0621240e5fd8bc90449240624b81868f6b1ed418845c78286011c08685c701b123fe6098c0e91fb2fcc18948fb85222fb20f3c04d03cd16462c8846e91ef15bc31848f5834a066a478cc290a2123be11d818891d706940c38c310335239e0cd88df984e19c246dc25111a708cc116480b8342202a468c4ab0a21140e28181cc919f07dc0cd46278c4e0c42466c1f30335063e0c7822e80db014408c806d012521f60f9819e900f201c067887c8d0b061c2aacc010bbd150e32f858b094115060f98bd48a2301140e442ff83a20bfa26ac20b06fe0ad421d81750d4e1a142a0854309aa14442aa82e6919309ec28c40b5800a02dc05a821b0075231e23d8473080e100462c48c5887a10aa460c013064100ce019828301f522fe1e38341117b0044191469f89a61a7c25e48b9884a0e9a24ec50f093922de117822d0512094445acbd1179522ce04d80951163084405d45018a02132a457c27504c519ae147866a915309540ce48a784b20672452c3ab0749224e0e7819704660d3c25b8325075613aa445c425075121d6234816c8cb3073c32c487384ae08a242dc5350a5e11043dd485989e614ca42bc2550331212e12a8224908f07240e781930342066a3e2c0130f8a0874190838b18a520e65fb85f690670904327482b832a064c11981cf044a08240e4481b880e))) (q (q (ReplayFast.packedGroup 6 0x954334446d861211b20dec2530cbe160c5f68bcd037a067a2e9c5d310e503160ba80c4844708cc1118866818b05dc06241c7887208cc11386090c162f345ef81c7033510e60ca81970342073c21c819a8a63151429848e7895612b45e040b9843602e22bbc4650a8d060e2a981828387070c0e0857691bb08cc0d08c0285cb0b942a54877895621da052c4a90149233e0d088569187011460f41538956054a45bc14303ee21b245ac255181d228e5f18c0e914312ac5df489f81d2035a2dac5b5044922560228a6e8d5712b45da410d82860432323c25305221aaa1eec64707b9133e34084ce91270a4411348918c5604d2446c4ab162d22262a5852c89ab13540c348878096244a312c4a703a6012c31248858d622e1a441c4a3110502965fd81330149076e2fe81da859f0c2416789ac9107134c492487d81d208cc063487b866e069c09a895f12b921e612887c6908f07cc42343cb89f213dc2a283ca83b7183c0ed48778cbe09645e6887c90cf24840ce480b9826202a16cc2d90a95202e129890310160672431c4fb10ab13d4140893e90a72f6c0348bdf0b9a076a428c331065d2136147825303e622d2424c25317dd181e303856f0ca918361d781350c1a18b23f0c1a50fc1148e184852284530a24114484584a61942421c04b051e15fe129857e908312ac5db483f8956247241dcc3b097920be0f688298946313a413c1d3039120861da8134901b03a40634803866e25723f2c9c30d2d1f865f188ce8fbf0dc41b783068fa3304c33441238952048a3e1c04314dd1efe0228a808f5b07b447547a9852208a23d0c63d0d291bf61478bca8d630f6c0db46ab83e615da354c1a50f7d1a9e1d681b68b8b012c2e2469b876a307a173c3b505cd19de0d2865c8b9f074462f452383a20d5429145c18b9e1a9a146c28d180a17021fcc23907f119c625381ca8aab1554322449f89a6069c473849e8cd7128c2c14645846a0622313c1a30c4315540c44615808e160a2ffc0490b0517860d281888bb7129c2558ba88b8306942e045d38cee18222e2c28f03951706129819c8b4b129c2558b9a894b129425184a916dd12965b684a516e10a1e0d482868a4712445ed86310c5616345fc8523061d135626a84bc89e318ec278830e8b3b179c477458f880203d2096c3ad075e2bba01cc12d0071155e07f81ca89d313a44774107899a041c47a4549834a06a452b4541875e14ae0d480e9066e04d44af80268a47240425e4511983a04d2281c2e102d513ce1d881b689e312d424f44ef88ba231203ac17d030201d2274c59b0bc913562c685e088e712b431844718612189a236c9c708ab12ac034443b86620c4431589ba88671a3432a43f9851e089a1e8c47108e60f4a1e7c47d09060f4a1ddc91f10ee033c4014393872621e40668804876709e407b439381a603443ef42c580ee0b1403c42f1874a0bc41d4437f85c205ba181c4a309210bc621e83d285cf2fe45f9856f03120c4424c84e8859f2fcc09a42cd83e623d2164c1a505610ade2028512856309640ce87cd04010ab62ce86708553129c55e42a587aa06da146c237121d0a2e1e8847b079d0a1e0c484e3094108f66188188843f12b42538ac6840f1c4c2a1420583e622da0edc04b0c4106de18585fe8367004c44941b1894622420c1c4ad0a0500b6027802c82f312b42364153809619aa030c04500c1029e00480a682a306cc17d81b0829b116c49a414b83ae1442082c2d90209037616e80dc8293101427841478726087a0a2c287125d04d619b8310825b0a0c07b412b870e02da094c2b7049d049e1d88662820f14942f641058a56117c2a4410389561502075cbdb17be05e2052c5530a15028e08884ca814305ec0be811d13b611e4177854b02fa0284051810702f6041448488290a4614d405240a3830205ec245830101d61ea4093890902f6060407587a901421f440be8821108a210c1fc8103086605c42ab85db08aa22142c7852305ee120405185350a41028e0bd817d0bb61f8429880a309a9040e0bd80eb09160c042b38102824f0dfc081cc53110903ae24082f701d614842ab853481d705f40508101121221042ab85230a62029651480a389a628ba050c0a509160c044a6817f014a2034422894f07f209cc081817d107e06043e1817b110605c417b830104160dfc05180a1055a0ac4093812b124623742e2801902a6230a051c17f101a06043e1817b110605240a282cf059a028c47c892b002e00644b988c2814304d41bf820b06060b9c094812d03b61694050814301d504d6105814d0296051c17381db0b4a2222081c0a509160c042b3894c814b05ec3f2818301fe02941fc8102814b05ec0c180ff014a218c484889f108a125445040a582f6060c07f87e5014a09cc081c84511410296146818301fe06040bd87ad014a082c0db40a5830603fc103817b054e148c243817105e21aa409a887b014a228414284dd09de10ec29f88a2814b060c07f817b026a21ec3f281810f5a05c410382a7040a170417381db014a242444f85d305e2191435486fd02060bdc240823d0a9a13742798895086a054209ac171030603fc10382a7040a17043f280bd026a03ba0a8c0bf02a21a6c1dd423d83060a9c07f852302f605f417b83010876228c1d9853f09c212cc43d815310cd029600d837d01de) (ReplayFast.packedGroup 6 0x97c40489a713aa275c42e825303c90186245848106be018228fc871019a2002275c0830452016402ec05d0f0908a60c0817d02fe020c3e7805b0f0101860308a0282332f5c0f98575051216a2030c4eb023201841aa8a0e823301544ca40618a3e0464404806100d6020c2c380cf019a276c184817b02fa01444358c6b141a08a44fe45878bae161a041c17d02fe1a6c3e94061936201ac184857917be15c42cf8a0f03ae278c03080830b0d1a6e0c0817f0fea015c3c645d7830205ec0be85d71046015c3d545d7830205ec0be805d00b61e5a28fc4eb00d605f44df8a0f024a0d540eb8830823306040be851f02321edc4c841198f3e04622c3c18102f605f4434881d00b21e9208cc51f0232282c25680450af22f7c0e581d71409147e08c818102f613ac02281e70bae147c4d88051012607b40e685fd008a25ea28fc5d700d613ac08c84790916020428f81ed06e6161a32ec04503a21e8c32e45d7895a288228fc04506122f82275c18102fa01ac03d8992823320d4404848708f20604240817f051202844cc8839045e08c41288119000a22bc3d9879d0f3e1ffc50184eb131a261c121898905e226741ea83b51296194c316890712e913ae41a82890f661e743ff8a0300d61e7c1448839045e08cc1188999090e06040be8a211362279c12189bf05e22864499869b076a252c2eb868d0a3e13aa3ffc8350512028408c879f045e11e424088af13321ffc1198be703a6265a3ffc99903a2288425686348f670a2423c84810ffd046614480a102f605f408c87b290bb07cc4f04839814211e42408426906b27f4510879f052220244cc85810c1e21cc50e482d80ae1baa404c03513991fae03580748f3b05ec0be87ea8f1306040be817f0f1202fc3ce47eb80a204623d7c3310ab91e6e0358c0c8c032024067893a885300d44d589a5135e26dc14689a883c70d3c46041c5834606220c8cbe3033500d621480a1051205ec0bf8191007e037c1288035009a27bc4d886690be217b42c08bdf091e30ca01ac035132506460038035132600440f14035830205ec18082ef0c0200d40fd8092806b07140bf819105fa06041808005035e00d23ccc17b02fa23b20e2c97f13de1e640f6819102f605fc06f825100aa265421480a10512279c0e881a3107207123ccc17b02fe180406f819100d610a405081810126014449e822b06020bf40d6879913ca274c10289e88f3307443cd897f030205f40bf81a312a61e6400c87ce8f3705ec0be88ab10ba20b408089da8c0306444d889e703a227ac4f7419180d610a4050817b02fe064406f800b0c0224f20c8c17b02fa10a43cd811b03211e6e0358429014205ec0bf8005127a037c300c22b032d064603582fd060218040da81908c030bdc21480a105de0a840bd817f1315164e45687af00361faa0f2c18102f607922c3c18102f605f43cd85930b0e232c02b88348b0f020c043888e885324f4208847902f605f4240817f0c0210a42138c6b18da014412880e107aa28344f789b10b0e19a23c3c78718651ede035807a8f6711e4240842a86370c6c1d347b183462faa114c39d0b021044307822901411e7e1848a028f3706040bd879f0f661e6c02e87a501121ec23cdc18102f605f43cd80890f2d1ece0bd817d00b6021402c881c8f3f1e7c02c87b68f3f06040be87b300ba1e7a476c051023521be4bf80e9137d20de129825913fd209628789308f0f2f3c334401d803e00743c347dd81a2034c3ee47b782f605f441b80831049079e23c82f709020bbc437406b80d6284a0f2c8ed0f6e0214436406b85ee0c040f281e700d521be15187ff88560282035c06b13610796035830105de07ec0c0817b012626c2035c48b03ca203c03541e582f605fc06f825103ea02044cf81cf095607242fb8bcd181e27ba035c2ef08f2152c0fa848b01020dcc18081fb05fa05ec0bf826700d61ffc43788ed019a2732035c2fd05de099c0c0817b00d628740f288f28d0712ac34149eb83e223aa483c907006d1a6e184869a93c7129c0e449df854202824e8c34303690a0e14180ac879b11141e649cf848613e210bc0130356085c01e492f85ae24ba4c7c96501ed1226244854d083a111c1d34985857a260e2448969078614824b8c27f0459259620084070749250610d80ba915f013c215416985ba038c0b445ab845622ba2b4c4491281106e2b485ab08352586227854c8b2b090c2ca4217842e064a4afc2c1027d0f0e1e183a68b8b01142ba4269851e09a42e248c38616160241dc83b0391200e35681a718ca200a43ec355118521ee1da887a8b2f069c4c143bb8ca6308c128859710fa08b21c9c3930775117e21e845f060d0436023810c92b72cd45ce8417174d25460098194929f2e045bd8355151d25361218190926b08c44e7822e925f0b74118492b8892316a2cac95b045d009e2ca81a3130a009a204c4090a25248e4918322924b09d413d84f692470c941f983a692431174183491f81c603942038469060d244e191832107f62582487c1d311d515fe02088a2837b094c2bf81c303790e76185839c920725943084887895a221a301c00d0c05196e004865a909307cc2558c628cff12ac33f457f8b0615fc0df884891bb065c46e81928ba7095c2e94901894e2e0247cc6ad08ee04d2433c1a50d09182e1d78ade8c13)) (q (ReplayFast.packedGroup 6 0x6c22b9c4a3135a134c2b94683833a236c0c444ef919a2f3c27745458a8a0d92281c049104d078e19881e289db0254281809685570014114407f83ea1a0c03f882884d7001401b41859492069c5a440ef84d60aac0c280ee86fb0df451b40ef818220f407742b789da0ada180c301153d1a3629489688b3b08ec32a81a50b3a1a3233ec36f0cdb0cfc1974643834a18820a4c405029223241164641861618c2319c3c5074d181e3e388c9139d18061f4805d074917661d483a70b830f942d8c3c10141119e47b8654876f14a41db438387060e4404a43e1878a0c7418d832285770f8407980e283ff119c0ff82bb027d1656116822f051209443c34591894e2992150c2590541161e02587be8afb12a4248419588ba0e04050415f85a6065c0ca827702bd15ee2be81728ac308e4303884a8a87263c20383b312e114fe00985f9032608cc0d0880d12ba0eac3d741f9841e07e417581b48a3f143c2a144ef83e62342059c21b016513ae12a86ac88f30cdc153411b823611e408f44a193861282153c255104903fe15380fe82630fa458d40ff81fe04c20bbc2eb05d204fc62d807d01f504ee0bb8435017e04ea26dc29d0a6a0b7c11844c188ba0dca246c2550aa9008e01187c68917087426d448786e226e2240c46102d90bf617e8a7f03ae2ca223cc2d702dd119e4e08c6088bf1114136c3890141034e136845f0fe2034c3f6445f819a033c45d426d90c21f64068885e81df09b40774419886214fc2e08418889f0f945ec846101c110a626984a30d2e12f42c6866c87e706a43f28642870f0e1c4a043ed94a2296411b8a4687932c64580823716150ede1cf84fa873b069c569437d834a28e2194c1d111e105a60b4816c860f2b5c0eb8a7081df0304077430183a62a2217ec1d103a62a0a17cc5b10c650bde22e89b8820b117421e83bd0142041433e405d81c20394203805c85df056c07042d1808a2a3a15ac46108ce0ea2159c2530543067c137cc3701b1097e25488fe8147134c051865e849b113c1638c5a84570e9427783a884530f140f3c1e70749082e0d3866e8047008c2ca41e78046248a0f2c02312250776011845e835b008c48f418180461f7a0bfc023079105f601181dc82f7008c1f941718046240a0afc02312a9055e01186a2825f008c1594105804624b205ec0230919028601183068107008c12640758d3214d2039c073139101ae028815f11650186070805d84f203ea01ac2db013100b6011800d06860fa4197802d06462f6409b8381077a2482011c1ad00c205f40c080750902008c24583648047264c0bf80610302180c4bf806100d6008c0bf81810c06202404f886f030205fc041805d0451008e0bf80610302180c011898712f220240c0817f00d6268407484ea804706b40bd817d00a2046c2088035004501d6008879a806b0f540f3402d86520c82011c023035a05ec0be802d03ca01444ca886b006900b6011817f00c20604301899f00d606b401a8425101221bc0164035873a2832011c0a1133e01ac0bf80610302180c4048479090226c4437802d0046264c00888af00e9008e0bf80610302180c4bf880910de00d404f86b30f221e142ba814d03a216144f387af004500b60d6848708f206040bd817d091605fc01687d70f261fe402b899281430184404818102fe0284301886e814306b4050879d0f320144040806101fa121c17e818102f605c40be82f7090205fc04a8093020a02f434e87d50fc61e4440c84c10a2e31844a4856105a2055c40b88150026204c2c482b5049e082c402826f05f102f60d68051030205ec04a87990f3a04140408061006a0534193806b137e30bc09780bd132504be030855d072e06b407e830d05fa06040bd817d05ee05fc3c787950f161e0c3c0843507e2030c3c48157049e176426e8641076d02f60d680fd02f605c40bf80bd025e015c3ed87fb0fee1fcc2b0845902ae0fc41be8590817b122c24083650451028623c8481084e02840d68809006a121c23c82fd030205ec0be848b05de05fc1f687c91022226442780cd126e098c115802d124e01ac05e88e500ae26220f2c061002201343f541e1846617e20d6c2f7035a0bbc15080a10602018428f80110026078417e8245000a00d41318809090e06040bd851903ce07ec0a6832d012613e40f289ef0852097c41b88b68a3f06b417b82ef13be018401a81e7029a0cac19141e786020bf40bf80610302180c0da851e835b01840d6801305fa05fc0c08603060206d40358192835b11e401a848703ce0fb40bf80610302180c17e8301035a147e17e82ef006a099c23c83010a9607ec48485870af61e5c3c684c50a3d15ee24382fd0a3215ec24382fd0a320bbc23c854b02f61804436888110fe131427f8a2a8c03121c17e8519101205fc0678601092a1fb22c3c80902f605fc34d88071135147e404817b02fe161c28f478d90121e344fb4797901205ec0bf889d01a603443f4425f933627844fb825f13691e3612c8a2a8d3720240bd817f1136034c06887e68b0f20240bd817f0fb9079e0f38061006a0bf417b82ef0b0e0e9c1e285d7849e16a6133822c8b3f129c4204587890e0bf40308519006a0bdc177893504ce14a41168bff049d097e18082ef03f620240c0817b02fa050c0f887a7103e015c43241e586020bbc0fd803505fa) (q (ReplayFast.packedGroup 6 0x91427c406f8612134c3a886ff0e5a1ddc3b083f708ae12641bc80890e220db40da8637002e16b419e4053803e11941858bad175e25b42a582d917662dfc17684d309b21d0c12a8231171d007e05f830900a62e941f48b0d003e0f54573806f0d362e3412b80c3055d01be05f830915ce014c1f480ef00de02b40a2827f09ed01be18480bf166a014c5d283e9161a2e7c00f83d500de251455b81430d8e03a4530800901b2174c5c640d98612001c5d081cb01b101be18480bf00a60fa4586801f00de268c0748a6080df007c02680bf0612014c1f483e5173e2f946168b5b03a61b2c037832d09d903be1268309017e2cd45738053174a0fa458683df003e0f540778b8d01ee2e840e381cb84b22dea0e3c053061202fc59a83e9161a2e7c00f8001091e0f5406c80070012003c5308b5b01d2227c0e986c50d9e16dc06e8bdf0aae1b1a06cc309000a01340118ab716b6050c0fa846b01b216ec2fe40ef8612095c0618be5156e050c2e940c3861200240078a6116b6227c11a85b4817f007c02983c50022079a00fc053038e0f1443183c51172192c319817103ce0034076801f01de1c7406180bf14e5030e0e580bf817e030c365871907be1e720e5c37d15be13bc57640ef85fa0c040928306803f137437486e307d20cac2c781510dca1b14370801f01de292c5358a3f091229520e3c30900a62e7c0e381cb0a5e0e7c42a83b68397014c1848b9f07d2071c1cf83df152e0f5429b8ba109a60cac0eb8309161a2e945bd8259091e12ec433867516b62f3429e8607033a142413284990e79071e1848a970a6a14b429b828906122e842698001091e075c61e81ca80a70c24029848307fa0ffc1fd8669117e13d42a2831c80a70c241858b9d00a6137428d81c705120ddc1a7846308b6114423a830b175a2ebc000830b091e134c26b877b0ec21dd426481cd0b5617d40ea8673083212e21bbc61d06162ebc531837716fd071e029845b0a69014e0e3843900a6110c1858b7f06b62a741a78baf175a00040eb81f309a616aa221c0a10f0a14c221cc3090cd10fd624781d9034a13520e3c30b175a2ebc5bf81c716c207cc48743b9834a12320e3c289038d0ece26981250dd5071e184866900260c2c24781f3038e10e41218b8e86ef000424781f3039a17dc1abcbcd122d014e18486690c3a0cac1968053063a230419080050e19043614a88870b96043217cc5530dbd03de1d9897101ed00ee005803a830f10b42c7831d06120c2c204805b15de2bc428787630eba1da436d837707ea0d5c17c83b880b70c74204858f064a0044198861100b6061c0d484a0830f29ac534850f0ed21b6c05f86ed08860e9a02dc05b149629ac0c38a6880b7016c250cb6716022da428780e90db5016e274805b1632061e25088ee80b703a44ae86d30d9216144a085df0d66061c477805b154513a60988bc309d22572080ca7315122a3c552859d1545016604e876b003201643ac874d0df61b4c080801b148900665188aa114de2a3c0fb80188ed71b8437284990dd91c360a8830b153a2d845748b7f17660694246870d0e162e3c0a4871309261c440a386b50e76016c3d680968e770c2c54e8a63013e2aea2e9c28f0ba51bc63b580c1017e1cec4af86f08943143c250451d8dba147436f47a38a1e1bb21f3c0a102ae0f9c1d44783984e30ac21a41858f0606a40c2447f987218c40dc847e8e07305c31d46f38de61c0c25b86fa8f430964401468784b21a1c33d479f84b2229c343c7cd0a151a0e0d382b0879b0c8c1e683208cdf002c0c9440b8056102c1a6466986162e722e3c2590b8d193e0d286208147154c051462d80060cc43168904850f15b45fc833703520a1c3374621861218c40348bf9184e1a0a30cc8db033917461178231126a09d4174824e8ac718643d082008913069412c862088df1224161864e886b30cc330866887e3158c2b284e6863f0744343417580220d6c18f40ff886a05d41f880c308de174407f479d84fe03ea3cdc27704fa08b20c8c04903e206423ccc0450b051e5e184845489c7069c466447b8b662032200c40108f6238427288e888f7138c27088e28803236446b84df11a9063623d8401014e0632251c53917210fb60698393035206941f640a38946028a3cac1a90d311e4e1ae831e858f0b1c4b0421384261362137c14304dd164e0d285928dfb12b45d3459397d21912104c6fd04120fe203fc1d300fd15a62b48076803b012460c40198b2600743dc80190ff91e4611b818889f713dc27d840511911a3620181dc8cff024443a40d781ae30dc0cf448787220c5424341898352062209dc3f502750ca602283288b57129c41d4511809219fa077c3f501dd01fe024807e80d711d4035450386121442235c4a70a050d2e006834a88bf0b4c2d542bd857a1a320cac43f03290e46201845e85cb11ac17240b98956211a018c391006202e23c7c30910f91e3626d88888af70c2c2bd478b80962cba3c4c0e915cd037e17082db01bd1e1e0f98ab287bb0bd40fd4307860e07440e98a74873b055c1d442d787ba0e620b6c46105ae04540b642d988ca0b621bec37d03520e723c2c43f08b60282122c55d04891e0e0c281a514a51e062ec842388460282351c4a312c50d2e1a5855d080e00da34dc4251172181414f88588d33134c198838f0e22) (ReplayFast.packedGroup 6 0x1af424986c083d71dfc3b785050e8907662a9868683ab069c5bf41cb865603b6058830b01da0fec22280a10b820fac5bf8bb31626096426b805311921d0c39e84970e1103b62ae80b1117a27141d3830b16c22eb45bf8a9d034a0764076870482e304dc1b2414596d62c045258b6715aa03a436e853916c504f61fd85b0825312c438f40cd810a0a8205fc3090e521ae439986f50aa6021455c40b18342033405f80cd07be033405883c1065604dc18e40b1819a02c409483e501420cfc0b84129825202c409e80cd0342007c1ea83c5090a170419f8151050a1f140a2817b031a05ae0b58bc3003e2f142bb82f9177906360c68539178e0ac45c4418d97760ac45c0417b82f62c62094c3e9019902c609e80b1038e04a400683fd07f60632094c0b1027a071c06685c10251071e0068349015e00da094c129019904f606683e9050502fe00f830907aa2e9c1f48b0d01662e92058c0b1061203345d283e9161a0684184801f174e0f54059c30916f62e842a9879e816303341ef83e9017e170414180b10c060e3430e40b1819a0f7c05f85c1067e0fa4141801f078a0f0424280b1016605d409e81c701fe072c0bd80e912d61b6c2878bc70a722eea0e5c6dd00361d5207fc01f14da299429c8a6b12d603fa0e3c6c30d6605ec0748a6d0a7229920bdcb150a722c720bacac114d22a8c0b5809f0d6502fe0668175017e05ec1d3413d95d62bcc5398a3b155614e409e40bf82ea03341f283df067e02840d7840901621a3c05983e9035e016c5788a7314762aac577850f017d06be43184410c6505d634781718aba05420b5cb1914d203a457741458efa1d542498778827b027c3614129801a079a07cc011078a1a9407c826d064502c6066813d025205ac1ef83e907ca0d0c0a280a101620a0c301416b82d603340d08309174a2e7c5ad83e9161a2dec12c81d30d0905ae09e8129001203340d0830907aa05ac5d28ab716f60fa458682af04b2229c1378b3482d704f409480cd0686157446083fb073e0d6c2ec4129819a0c2453083df07ca04a40b5413d819a005c1ef83e5065604f40b5c14501420d6c4608150828b00441e0879282870bd410a81fc827b005c09e800f02a104f61848ab7019a0fa45868ba5002e06841ea82af128a2cd40a1815116f60ac412c8ba30dee008c132412987ca0f7c19f80f9014103fe287877c81f30f0432440cd8656033207bc30b17662eb400f80f7176903360d080cd06162ecc1848669175a007c5da8151175e15dc3e280d8819b0c24334830b17662eb400f8bb507aa003430e8b7f019a0fac0f2838b01ef2ebc2bb80d989a6154c3bd40cd86162ecc589879f0aa62eba056c30b03e62dfa00fc01906162dfc056830b00322ebc5d98bad003e2ec44b584d30a1e0362056c30b003207cc5d7405380a61ddc3a984970e25014e029870b09261c42029c499092a1d4200cc019083a0e9c056830900a60fa45868b9f0032111c22280cd039e074c5ad800f185a0abc55b8945166a050c37940cd815a0c240298ae707d22c345d2801f1746123c1ea80cd171a095c11c80c304d20abc59a40cd8032111c20e83e50f1902b600c841d0612014c57383e9161a2e7c5d28a9703ae02b459a88b9088e03345c6829f0a650336000848f04ae0da41448532815b0c245cf8a9703ae0d8c09283a708fa111c22486e30dde1b9c40784b10dd5014e00c841d08fa0f7c2ec401987ca0fa400f830901de0e7c00c896d05b2152c293823105d20bac3338053048e05c45d18ba5161a2e3412b816a80a700641f2854b003e0bac33382ed05d203bc293839f07be028426c80f7067e05c40ba81af03d605145dc8b67154607640e54019803e0f94077839f084a0f7c05083e907aa02b429780cd067e05c44b58175038e04a400c82b9053205145ca8bb9167a2d9c58c8bc304ae189200cc425073e007c1f483df07ca02840b883d512d60cfc0ba81c702521a3c07c828908220cb4029831d000a0e342768019167a2c645e18ac10b8e2e1200cc13d028a03fc2ad81eb042a143c3b58019167e049457841c785f60bcc26c81eb038e051413f827d0bba072c0e68b6916962c043418a4a839b07340ec8bbb17020b2458a41cd94fa2a941648a8e83971c7c39084950e09071e17982fb03d613645dc8bbd16ce2a8c26981d90e3d051620080ff0a1e2eec5b481d9154903fe3b4873909ca1df2066c52f06122e845d18b35174a2c340a280ff038e0c245868ba516f60964066820504c9071e184828104ea071a07fc309161a2e945d1852f0a2e03fc22f81c796f609640b5c7450e8e137c3a0414586120a745c6813b82a62dea07fc5a906122c345d28b8d04c6095c066c7470e82139439a40ad803e0f94077842507be02841f487bb0a9a11bc17482f505e605ac131801f07be145c15e82c7073e0dd41f484d901ee0cfc05681450aca033424987670ef61bfc3a4873701fe1baa066c5650eae1b443a786f90dca1cf422c8273019a04ea0a2c7770e021d2c3bf87690e721bb43a9856701ff116407f40f786122e845d18ba512162e7a077c7bd05b21a8206cc72f04261dda05fc09f0d8101be144868880a70c940bd8322803f007c0378052811307cc343406f88ca0c24196832b12da152c16c82e505d20bac17682e3046224fc26c8089173e01bc5d04089878a))))) (q (q (q (ReplayFast.packedGroup 6 0x7c1ef83e9071e135c0768bbf162e23045c18bbd05922d9204fc01b0d3a2ef430e83a517062efc53383ab077a2bb40d3850f0a2616743898b6509162302030c06101c9021e12c882480430c2c5d7401b819e027c185801b010e2aec01080d5001a0d0c191832f175e077c5bf8bb303ee03640cf867b04a206b458940d98616021c04f80d500420d0c197801b16fe2aec5d781f706d617b4292882917590356043830b01aa2eb45bf801b15762ebc0fb84d3029e1cb206ac30b010e298c067801b1576314c4a3821d16fe07540f88706819f027c1c0826e813f0c2c0438021003602c406a835b071a1754531873b03aa1ad2043c021010e027c1c481cb01b5027e06780210036036400f80b107be03541ad838b071a17540768ac1154625ac04f40ed88fa0f14136409f94d2027c0fe40cf810e008407680b1019d03b606d80d881c7128c5cc40db848a0e2418a834108460e8a067c4dd01aa0e241c580ce81b303641c0832e81b3008404383a5077a09143c040d583960082043c021010e03541c481ca81ab008404383e50162007c076847d071610ac1f080cf92d6014a066cb1b016607aa05fc0bf0a1e029a05fc0cf0edd02ce58d850f1631021e0438381003602a626083a8810f021c19740a794d603a4578408781b20082042ca6717262ef41538b8280e713045ec4021861201cc1c0802106162e74122835e80e70c2400d8ab700422dec5d081f7065e01cc586808506162e7412283a507520d841c88c43082201f42108b35021a2e9a039c073010a0c240108b7b00362adc1858b9d17b20384122832f174a2e844b2840b000e0d841d281f7073a07740338ba7029e02fa039c02106120c2c5ce8087161a2f64197846100e5021e1848ba10612006c55b8b7b03ee032c1858b9d174a096415a837f02de0b743934085804209ba02bc4d3173d0086184830b173a0fa45868ba501620f5400d8ab715ce00841c08389071a2dec02b895701b600f453080e9010a1aca02bc2590e7e1aec04380cc80430c241858b9d07be0d7c3c2844506120c2c1d38b9c80370c2405983810036008402b801f01620c9c1ef83e906c60d7c5d3865b0aee1e14586844b14c203d43c4824c80e70e441d240578612008400d80b307022dec5d28057074210fc1af405781660c24010837100360e041d5844506c202841df8ae7174616746168b5a804302cc1c081cb003600841de819507510086059801b0702072c1d2401b81660e041b58309061619a41b88baf00ae2dfc5d9801b00420284053855d0d1e01cc5b0815109a21524029840d0d91029e1848669061605fc2028407048e2ec2039c30b16fe2ebc1848669091e15745b081f3020d00861848669069e0c2c1ae8445175a2a742ae84d307ea2d8200dc021061602cc184866900ae0e040768ae9175e039c1778b3700360d742268bad09ae0ecc54e401b86160c2433480b30702015c0768b7f01ce029c53181a700420bbc59b837115d2028400d817f117e157454e813902a20494370401b81ce00841858057061219a4059838101da2ec400d840f01c609ec28a401b86160c2433480b30702015c5d9850f16fe039c0538a63034e2ba41d584050b3a1d4c3898b6100361b041c3807301521f2c2fc40a786160084184866901660e0402b80ed05de2cdc1b88ae917661a3c053844502fe2a7405081391762049420287a280430c2c02b83090cd202cc1c080ed17660dc45898021001a1a3c222817f01422ec420384050a1e09a43b786db019f033c3804021861602cc1c08b7f16262ecc12c8ae9175e0dac53181a701d21ab42f885ed0b3616ec292802101aa02740a080f7009a2eb4417809281ef0c2c53181a715d22c4c0748bb304b21ab42f8859b004217a4339830b153a2ebc1a78bad06ca135c26986a3089a20b202bc30b01662ebc184866907020d3c1a083430302298c1ae844d175a135c54e84d30dd6075426983310d3210a41c380570d7d02ce059830b061219a407b834314c62dfc0d38baf062e2f9454e84ef03ae2eb207bc32f061219a40e5838b01ed030e0ab83a0816702cc06180d9065d09b6136851905e60a044b3426d89f209b427a427f94d22ee45c2849f1779091621f8445074504de1de83a481b30c541d240b387d202cc00f80c3026e04c458e8b1507ca072c1c5854701b22c5a059c01f018602cc5c88b9907ca2e5c0e5838b1726151c06c41378162007c06183e507be072c23e835b07120e2c1c685d50a8e03d409b8171878a0a6209bc01f07aa0c8c0028095012e05040f682b3170e2e2456f82451705030e0598309171a2e9409b83d507d20d8c586804d04ae001c18480c315cd04de1978389026e0e940b88360816702cc1d2832f0ab205c64d1848681670c240b88ba5026e0f5400f80b107d20d7c1b18ba7161a0e2432d8c2d030a02ca0b8c28302e2014413f867d18c20fa404b809506360b8408a893484ff014413f417182e209fc0b8828308ea19f41f484ec82e30aac0b8848307120e2c33e80b10533144c0294171809a05c2141c137071a0a0c026836485070e3413fc007026e246a13ec00d18c109d626484c70ef5021636380850da909ce3b984c30ed909be1c4832e84db0b0c2904269811e00da131c6d90dbe131436642458aa60912126c51d0dad091e28786da848b1bc436f41fd8d7e) (ReplayFast.packedGroup 6 0x5a4070401f8956006e00085828033000434f81e30361000624783090042009400d80531742007c1d28001099a00c426540018612006c5bd8019171a00945d0801f00022e9c4458b35040a08cc1d283ab174a008433c86810ade309c32a88f51746090c5ad4001804a0c2400d8b7b00322e3400f83a908222e945d080530042000424785530306132c14486810462309c5fa401f8612006c5d28b7b1742009401083d5003e0fa45d381d916190066010848f00020c2400d801904e209545d240198612006c012828f05222cd45d38019111500c6012830900362e945d08553174e00641b58053173e00c41c7832e80630094184801b174a154c5d380190aa200c40e7805904e60adc27f877680a70c2400d8057174100ee4b280f480672a5c0648ae680630c2400d8b9f091e000401081c90bee04442c58bcd0612006c0188331174a2e845bd84d3033e140424d40318612006c0188b5b0612006c01088eb16f500c62478001004207242fa8673006212ec184801b09a62e82018c48f000200840e485fb1792006c0128309006608cc01883ab00762e9c00c83a4807708cc00d83090a722e8c1218893171900ce2478001004207242fd8bc90bee2f34184801b00662e9c5bd848f000200840e485f7179a0c2400d819f04a208b45c68179174900ce184801b004a008400c888b166a2dec0cf8251045a2e343578ba4806317f42d985f7179a0c2400d802116f62b9c0cd81a7018e068453080e70075006e00d80250062187406780b1013a00cc1f280530b820284308831d035e061c02d8aed14761e5456a4053867e006c460847d0066007c1ea8025019e00c430e80b101ea0c741e2816b090a144c07f814500ee06a40c6871480670274336801b004a00c430e80b1019e03d434e8513013a135c029814f065e0e941e083190142021401982e305b602a4066403380a607ec17a82fb04ce093c116803281530ba4175816505b6093c11680bc810b24544a882bf041a07ec17582db05aa08c4124405380421c1c39784950e5900ce029833104ca021401980bd05ca02a43b686d901a21d0a054c0a909861d8c24a870e815303b438b409d804a02b404e80a8815b02a400d802507820c9c18e40a9803600940678031015a02a41f2832701420e1414c40a98036009405680cf0302144c05980a8817b034c125837d07da0e4c5b3823916a902ce018833f016502c600d80250062187406783e9009e1a74289807908d202c405080bd01670e1402940b1804a0fa404ec3c1074901e61f4832f17b20cfc23085b10749013e1f4806080670f2405987388063006c30e8151003602c401280cf0d3a0a1430e81a1002623043088331067e00cc1e080a101b600c40278c61030225bc04c839d075225cc06a81dd046201e4066404f804a006c06780b10d3a0a144608611067e0f04027861d002600c405080db006600840ba81f90e561cbc36680b301a20274132872680f3121403c409d8036230419f8025019e18441e080a1006602c434e82850c3a00843cd82b513a202fc10786cc80f3008413f8265010a03ec03c87710dba03443a340798042066c2f78bc90bd215b4071869704a619345754077816605ec3be404f803602c430e80250d3a033c14288c10662004c308833f078200c403c8077009e050c1ce84850f9600840fc827f0e5e1c94270873080ef006c30e80130c22230419f8031058a01dc157892a80f3006c0268c610ad201e2018c03117ca2502012c30b020e0c2c1848669003604345b088c10686298c19880d9013a0084000848f122a07540e7802503922f7c2cc410d861219a400d861d0616298c08681d3175904360108001091e1c0c0e440d986160c24334802100362eb406c88c106620d0c5318b7f093e2eba06cc30b175a0c2433480210002123c5b081d3039217d45fc8baf0c7603642ea8a62820f2ebc06cc30b00360c24334861d14c603641988021175a127c5bf40d980360c2406c866881db12543bf40d585aa0f7415140ad878a1a74097831c80b3006c02c80ad096612dc3ad40ad80361d7c25a8778813f0a4c113405980361c8c094871a8043027c02c80ed003602b4067802102e20c72010c01b013e02b4198861d067e03541d283190752006c04f80ad019e0164010810503ba09d43b284c50ec103ee52a8b0717022b7c34b82ad12b903de0fa878681db02b404f801b016218740a888c106820cfc3088059004207b41e080330142036c07b8a5515be2c1c07482630d1a176202cc09f0036016424580d9918218740a84059871e027c06c800d0022051c009800503da006c0768097065e0f5400f831d0e1a13641e283c107f60f941f4839f05da0bd417d821912d6153409f80fb023605bc0ba8059028a073435b40f783e60082076c38509ad036604f801b071e0c82056c0ad0041027e184802103e62dea010c30900422e82043c40307fa0e92010c021013e0d0c19f83310036033c06a869d01b218441e080a101b62ef45df8a671706021c58b40d9813e0cc419f834301aa1a7406c83ab16ca2ef45df8aed0b3a2e0a06dc97700b9036606a83a4810b02145df40d58036033c24780b107ca0fa409e80a10c2206bc02d896b15e22bbc1be850f040d027e00d80cf013e230430e831d078a144c0a88052819f0ef41a0831c813f008404f801b07aa)) (q (ReplayFast.packedGroup 6 0xaae01f8437055500865ec83e908420e94010805d13960bac24042b58432229a159c28f025d0ac60d884ab0f0507d608381f4847b07c40d2823c83eb17c40fa423d8b2a23d4119823c842f069455e82a9042d07d60d281f4855f216c11742ad87722aaa0fac19d11b607d2155c0470f850a9e19b8168821b01140864169834e05a206cc60501b231b2151c1d102f5088e0eb82228543054c5824077827e01dc034429d83e602f433081d88533129c0eb80ea8517069c14141838956060a0e5c1f3039503ee14480fa839712ac0e542858bb6006a141c1f30956015a140c4a7003505d60e8817484ff129c10b41d3894e074a13dc1a504eb230c0fa85f10c3109ce0b581b08233012c08c4271808e034a137c1a5032109a610c819c84cb12ac131c04b0035043625581d1021a062a07dc1a501f608c2113c22711dd097e11982510c8509761b5885108e1096e12a81ec82ab07440aa424f83a20212126c257025d091e128824684970eac1074249875e04d20e4c2910391091e30d8138848b1e44113c5e700d103ee12880fa81b3094406c422380d230ac338421d859a086608385f0842f050c5fc891083a7074c0aa421583e60762000c00108fd083e0008466840f000417f420580021e62051c001014507f6000847283f300042c94191800206420fac00117d507b600087d083d7000460941e980020c7a0f2c0010c3d078e000857283bf00042be41dd80020c0a0ecc00118310756000851e839b000412f41cb80020ca20e4c00117c104660008118838b00042e241c380020eea0dec001125106d600088448363000422a40a5800202920d6c0011085066e0008852832b000443b40eb800203aa0c6c0011015061e00087e08307000430a417f800219aa0bdc0010a2105e6000891882eb000435441718002271a0b7c001137505ae000894a82d300040d841238002048a089c0010225059600085b882bf00043294155800218d20a7c0010ae905260008570828f00042bc4069800201a20a2c00117f5050e0008630827f00045ed413d8002124209cc0010cbd000e0008002825f00045f6412b8002302a094c1f3019104860d380fa82370964433411180021ec2086cc171829041e00085808207074c43340ff84aa02f207ac1a501f503b60d180fa81b308cc31340c7800217fa058c001037902b600683430d1e18741e683e30696101c1978067042e0384048812a80330064056800d000e00fc00080ed0b0500660588b3f165e02b44ec89dd148a031c00c8b3d01b22ccc12a84eb034e0a9c28785f10bd217bc07d833106720cec31e856d0ade2f2409980cf0aba12745fe82010a0e0eac25f82cb07b20e6c27384310c2d036600c8b3d015a004c003803f01b225442fc8215036a09dc11640d9800202c41198ad10762000c2194019965e291406c8b33034e2ce459780ad0026095446e81cf00322cea06cc0ad0026008a063cb2f148a2cfc07a8b26815b2cbc06c80c7015a2ccc0058007007e2cfc071c00101c502b65938b3f165e031c0568b32818f036459780ff018e02c459a8b3f167a041c57a800b072e001c081825104b6097428a828b000202c42b183d707b20f5401f81070a1e0eb4316803f15ea27644ee8959065e0ccc33f8b3b01c2225c06980f302aa2abc2c48181085a0e62083c3db04b2158a081cb35167a2cfc058800b000e00fc00085810d16234c4de40c7818e2c9a07fc0d9018e2c9c07cc00b0045031e07c8b35018e2cba07cc0b101f22cd2063c1a501fe067407d86850be218ac06340ff8002094411682330bc22fe4076863081f7000418240c7818e0c4a06ccb35148a2cbc59f80d916662cbc12a8a45016223e407cc3af15a1036659a80d9167a02c41d6820a81b303d459380b100462b441d7800f01b22a0207ac001034603d412a88a90be22f342c081c30cbd03d659980e701db129c59c40e78002068c32f8631179a2fe40ce88db0389038e12a85750b0219445e6860f04462ff206cc78f1671034612187c7045e0af427d40cd895a1882063c4af167102f60008848816302c459a8b37165e02f459f8ad1019a2cf40688b2701b22ccc06385610d22291206cc00100262cec1d280a9075608cc255846681a322942ce40cd966e02c459a8b2f017a1a72063c25509d617bc5e4864d15a102f61ea83df07ca0fa457a8b3f06560cb459d80c7167a02f41588b27034e004c4608a4500720e340f240c780022cfc57a8259078a0aac0d780f9063a0284540838d0afe13b455740b1818e2cdc59780cd167e02c459e830d074a0eac1058a450016001c17883cf07a2100c01b832f011a0dca058c001167e2cec0688b3304aa02c40008bd9074a10f41d583bf11f229140058007007e034c557818108760cba069c001114503460008b3f074a0ea41218149082208bc27b82890a52044c5a040cf800223ea066c001165e2cdc1f48af5167e09644248b3a818f2c9c0638b33165e2cfc056c1a50159032609a8477122d031e5938b2f167606942558620817f060419740bd87aa0b2459f40b387a22312058c1bd15e902b612a855515a102a6116815f045d02760ab85d8810b0004081407797be309c21a405b883a0f0a00ec1f50002007201bc407080600da02cc3e9074500e601c803680af000461c405383d20482018c3df030100960f98bbe8043) (ReplayFast.packedGroup 6 0x2b140108ac315622acc0d28abf095201a461388a7155a00b451a84eb01ce2ad2020c04116d2011c020802100ca2dac5b2822d00ae2c040d3802d149501960238041004206d410b819516c90106023804100122f1c0d28057177d010602380090082239c03b4041808e002401080cd07d200b434e83a517b20eac1de805d01b623140a080790c460dac080804111ce04f403281f10115033600480d3019a2c2c58b82371639034e1e2869d03320702066c0a3045a2e4c1468bbc814700245cc828d1789011e5a58b87008e2e0c5c480f701462e02023c0470572060c00c404796962e0c0238021019a034c25481c916ed034e0bd862303a22a9a066c021084a22e431983ab03762dda023c019008e0b82046c34f011901fe00481d3170100860fb80d317b210440108b6515622da45a5807f16d6044c33081cc80ff2d2c55882b902ce00640c38c24804307dc0108ba1170600240d280cd178100860fb80d317b210440108ac304362acc5628113095203ea010c1f701a60fa41d283ab00420ae407b807f01ea12a4076823d170d03d65c484ab047903b6254825d024501fe5bd8ba7095208f2010c0d303ee059c612825107d20e941d580ed004208ac1978331062218a43158bcd03be303c5c4402183ee034c01083e90012059c0708965073a0d14197836b00fe2e02076cb7b001207345d340d383ee034c0768b6515622c045a58b69057208b45b540ed81da2b0c07a80ed177d03d60fb82b1170e03b60fb80d3057203b455f8aad15662b1425480f481db09cc58b8b8304b207b45e040d38032034c5b28ab101da2da20c3c25104e103b65808b4b04b209c2069c01901a62b0c00c8047177e061c5c340d381a62afc55b8aad04362acc5628259095203b448e82ab1469034e0c180d3008e09d6256801a81a7011c5e08b1d01a62e220c1c00903062e0a137c205152509b6553824f91ce08120fbc24f04da2ad202bc1f70952015a136c24f04e62e4a0f6c4ad03d9093e1278b65049e2efc5c1825f87722bb2127c273156209cc56182ad1565092e45a8c27036108ee1b58122839301240e442398b3e031a11bc255039908b612c81cc83932e0c07b81c8843b08d456f401d8522007210dcab300122ac210bcb0100122c1a0ddc217170e2e0c5c284ab0375079612c81e481670ea405983a4816f02dc17d821b103617720fcc239169d07d6569823715c105b61f4888b02d902d6121800b016a08ba0f7c7c7048608bc169826705e6260c49240b98be217f405c416d82ce0fa40da8bd901c20e9420e80d112ca0f4a061c32b018502d65ec816d0c01019e1a1861d0c06001c1c68067016901ce1f483a505e20f3c2018073065d06463e3824309f62614117406187d2004c01683a900c2079a075c0eb0cb2064207ac25901e907a6473801a81a7096406941e1912204f20e1c1e70466092a0e0c3df04d904161f483a517b2231401680da80c304141de807900c106ee11b820e8373073c0f041b587d200b44458020835f003c01140db87d2036a0ccc3c5035d05de11d82e682eb0ef42e04165895630520acc44902ed04c622d82f6824b0ed40e141118f02107c2ec40d9883e0f0a046c3ab0f8100de01b808d065d02f612980bc8183233446f869681030f6c12981b502ca03042bd400981b200240888acb01022f642128af10032054c57641118222002606c8009010206941dc8645024a2ebc0fc804b003204c444541258bce06c2088c00915d1036605880818102036410b810905962a4c6178ae5171a1e845cb410d97b210741f4867d056d036606c80811725036600481110032049430280d904660432092cb8f057a2c2a06cc009042e036415c8a9d1346298a088c04b043901560f5819e8013002410b8c2f00aa002408881a504fe05640f48a648223085c61089a3007e07e416140098212015410b8001024a2a5c162800914c22b9c11a8110824b0494000c1a5000206ec0e088ea824b01540d28217024a05d4306828315d905d651d848d05c9056613f8a9e824b015410b89a314e606942468aa480ab015410b8081061a042413740558102015410b8b8d02120b2c2a08ae4821301140ba408183ea012c00c860504be31b2031c04b0031015602a81a504fe2e4202ac055042e30bc03180510582308453e81e9147d018e10b8c2f0b0e07d202ac055034a09fc5cf405585aa085c02a83af034a017c04082ca80bf01141278b9280ab085c02a80631346017c53e4063875e06940318081866e032430681b90f69018e1d7851b130225f42c8813d04f603f415f405f842e0b040d2858704e9015610b8055008a0744042805f00320b0458b405f83a201141d78081024a178c119822d045e094414481a50cee1ed42ef85e506660cd45e685a10b86066402f80630216042450a81ef06a610540ac42e3834a081a16ac2e3002e2b9416a827b8032012c13d42e385c6085a172ca6b13462a92165c2cb14b90b8e51d89a30587069453982c3040d0b862cf801a83d301140f442d9817a299a16aca3b01b22b92165c9a315250b0614f860500a2056c2d382c118d50b2629682d90a650b165f28a968587129c575426f971a30bc549421784de085a10cc2190c110afe315863d06260c440b9839b08a610bc1f7837b08350af61f4888a8573109434d829f08de14ca15bc3bd07cd))) (q (q (ReplayFast.packedGroup 6 0xc403780970572010c473814317e6018451f8acb10422c62030c259032a01ec5334043812e01840214097812a00c40218057000a00840378c2d0032025c51f8acb0b2e2c6204bc04b04b2041c0a385f10b9219ec04b801b01420f541d48411023206fc576810b1541028608386950401025e3568a68800b01bc00281ee812b010c038c00b00e2016e003803f03d1015e0188021008630b402d8c610016025c58382d1012a0e941d58056812b01bc1ea8094812f010c02d806180de0ae40c8405b806200840378043185a016c03081ef01660f545478045160e025656f8a55024a2e12030c05b006200840218c2d000a2a3c5c28adf14aa0114030400580de034400283a880b7010c0058071000e00fc13a8b88806300c45bd8021008630b454b8b0d14c201140d382b480632dec010806f0086002c0388c61004600c45d18b0d0dfa0f540f2403187520344059400580de008415c802304861f1c02d8005045e0b4c06e803104ce026c17d81fa80e30084037800b000e008c054823f131e01c41d2803785e2021c01b4071801602a411f88330042001c1ef832b00e209ac04180af02ae136a046c2d1003501fe0738a3e80f7200c5764043808601ec04b88e700fe0254525407f80f6025c473806f01ce010c03d809700de008403f83d507520e942088131087a23140288c61002a02342e8828914ce044c536407f947e096403f4097808601ec03780090572025c03180a1014a0e941d580a704b223e2053c1291605029603d806f0086002415c8063014200641ea8b0104b204640af8ad881430a745264097819a2d7a04ac069012a309c2718b02812b0964090407f94da0294533407b9696010c03f8b7b0116025404b808b00d2050c2f380a1015601ec05340ab83a218ea053c287152101ee045813d0c5601ec05383a480f7022c09e862b00f6107c1d380a7875604d2050c14314b205dc51c4097811601d204acb7b0086008403a805118c2036400a808d01b201ea046c06f00420ea41d28131077e02840c080ab012a24bc4a1893480f70084028806f07be0f9401880a10156025c04a892f126a07ec08a810f041a0e9c046807a80ff01bc15c806300fd02262a980888087029c03780bd0186010c47380d716c6075c1aa80450f1e04fc09e83ab17be163431583a50ce212f418783d5051208c4249824681af239c171404380120ae400c804305022d8a061c0bd014e030c06b8aff032a2d7a06bc1d101ae12b417140d782362c42061c00916b502f60538021134602f406180d714ee065454540d780de035c55484ad0c9d035e0d2827e8187002454440bd94f62a645438259020502d614480b1921a01a2053c02113462a3c5c08b4b16f6129c29140a3843a2d2a045cb8309522e22023c293008d02160eb808480eb018c00d407383ea08d40fc406f804201bc03980750c46318406d80d30026239c09c8069179a179c04580a3152a19dc5ab40a3814e065406b408b96f22a3456e85cf168d01d603980b5172501ce037802100e601d4630827d01b6034c00988e7011602c458f8a41048a2c0a045c1f3014604e404583571485022e12a808a8147191c0518b6a80eb01cc03a8bbf017a06b400c407580de01cc0f9807501ea048c57c828f0096076203ac0090186004c03a80f501f62be45678209164903ee255818c81eb054c00c40ef9056068442b85ed0bde2f7c5e481650372089203ac3c500e9030e00c884d054101d6009855d13660cfc061407380de01d43118b0700e60b4400f40db9116109445c83e50c660f04077407597061e2c00f406f80de01d458540a78362309c2718a3d00fa002c53c81cb15f901d60378b9300de008403a8c61014e12ac0ca81eb01af138c1668a5f00162d62053c06f16ed01d603a806f03e62e5c33d8bcd0032012c0a7407580de2dd42368b2a80df00840378075161e2c2459080bd18c2029c58f84791482002c56683b91605029e5908255111a01a461384eb014e033c59140bd95ee0a3c446812a80eb01bc58d80ff00e9029e07d8a3e80eb2c1c037c06f00e702c45c1406f80ea01cc0588b8700420144053888b084a0f5412b84ab036204bc0a285cd051204cc08f82c700dd01ce03a80bd00e62e2c5988b7d0f2e17341fc8ae280e70654039407581ea01d40538b870c8e2f1a053c19504ae036a03ac88b084a03ec1ea8075170e094c0f980a701ad01d62558074824721343238b4480e71e2c039883f165903d607a8b87109a006207ac4ab01e904060d5866e80e712ac039407584ae09340a28289026601d207dc0d9004201f4028888b07be0f94196832b01420d8c057809704260e5207ac25705660062076c045154902d6132801880df095c439806f0a1501ce147824c80cb0a5410a4061876a140a010c021047203b4032801300c2079c11480a9155a2aac56183ab0a862b04119865500ce1a2c23d8a3480cb08e40768021158601945568073016a008a032c23900ca087c0108069184e2acc12c86ad146a006c0058c3480cb03b4032823915662ab45618195157d03b611c8ac304722ad40768aad156603d45628291043e04aa07ac3e90472222c00c8ab302a62afa076c239157e065455940db819e2e22066c1190031022e58c8179159501960b6802080af140c52a4047978a05e457940418092041a010c0410436) (ReplayFast.packedGroup 6 0xaba019c6ab123900ae2558aa080530a24013c1cf0161007e0d48337027a01a40a1862b0bce15b4278401d82e2006200bc01f175d000e5b280051696000c01a84ab03e60a740318c6d04a20152001cb61000612940638ab08007000c5b58b4b00c6019400c4003894a2dac00180cb002e2da41ed8088802f00ac6178a85003a2d32001cb6916022dac252800315aa2d2c5ad81f3075e005c11d8028802f00cc525400396d6154c252827d185e009c1b58b4b002e07cc00184ce806b0024525828b169500ce0f08b5a805f0ebc0f0402b80562bec3588b5080572b4c1d78b488053318408b8203042200a406f81fa804f045c101806b116211f421381fe802f012402280171561009663080748043129c0228222803b01140bf4017985e2a22006c6ab00350026006800916ee009c00c800b000e014455a807d15260a645c8400d801a00245aa8027003201f4549800900bd00365bb8009804e002400e800b003201f46308017001200340058027003200746308007007e167c015825b157d0076004800d0686002c460855d004e0064480800516fe0eac03e8c6100ce101c1e6802101e200941b382a5065d00360138019001200340058007007e0144005801d005e228400d402f84aa086455f82a903e61e5c4158c27119d007655b8ba104962e9200bcac3154a0a645dd400d8012002c013801900fa001c028802d16f62a3c5598adf075e27b44f88b83170e12ac00e87c108e206dc331835306a20cd41ec841a8013005c0178009001a009c00c807d000e2a240288033156100260178017001a002402d402f9696005c0138019001a01f40038051151e2e0c1518ab2805b00145bf4017802e2da400b8b5b004e0064016802f000a01f4544803315622b541d7804504aa0204580803b07aa0f8c0b984fd0c5e18e431f823316ce14f42e685090f5214341e58b6a806707c40de85fd02962d8a00bc027003200b403e8017001206945528bc7095a081a00bc255019e005a017c00516c2002403e8bb50d562a7414881a50cb900b60138019169601f454781d10146062c2f381b1170500ae0f9825501dd00961f5815d065e039422e826105a6056408e4021801a0d0c1e38039071a02da00bc009009e2f1a00ac4ad178900160028021002e00dc00b800507d20e941d480150099005e002801707d20ea41d2843d07560054010802d134600ac11588c50032239c197816306620384017809901aa08bc119814308e216bc0194017804a005c00c4025806a00f200bc03501fa005c01280130086012c0034017806a005400283e9004a1a7400b8b9916aa2e545c98a5d15ca12a40d48226802f00141f4869d002a005c023801514d62da45df8bc3178e12a41224025806a0092023c047094a013c254825e809f0ee4579404784aa011c0954035804200141f4803b006901360828131118900ae00283e90042318417780f3005602fa025c00507d20084048813700f1010e00283e901c2013c02e88c700b100f6010800507d2056c0288c6105de157c13c826105da0b6c169809b012601b41b780ba806b00545ec83a5045623141978163089e3094078802f006a098201dc15b00a23184177855f01e200a413082db012500de0ad8600804b005400283e900422f641d28131118a056c02e4017802a022c00b8143028a2fe45e4809f16a6062452d4017800a0fa434e8072802b008400283e9074a04341d5888b002a006400b80630076002401e80370086009402584ab0416299a012ca6b004a0322025c00507d2222c03a4043977a04a4534403d96ca2da45b384ab03e6054c01e8b54807700141f4888b00c6005401083a50756043400b8b83095605bc315813514aa268c01b8a8f1696055401d401780322e945d08b7b1746005c25581f300c62e3401ec20f0bd6076201dc021000a0fa41d2810d05e20aec079834701c20cbc0b0808f04c209dc01e4037804200141f483a5021a002c01b8006802b008400283e9074a04341d583a9083a222c1df83e703020cbc19883450b3e0054068801900762ddc52e8b9102d22e4a01dc471002f2e9409d8ba0802b00141f483a9083a0e941df83e70042060419783450662043400b800916ca2d8c00a82a71495005e52a8b8316960fcc5c04015830a2d740608b5e800b001400a801300b601bc002801303ce0ef405482290042027419f867d118205342a782c8802b00540108005185e005c5358b69154a03b40e881070bca18ea00bc01500de00840028c2f0062014415c801701a60f541ef811106de239c2e882970536175c17d81fb0136050403485bd0076000c34982d080772c0403f8b0680630064013c04b05c1005e01083a50cfa0ef4088401580de0084002868f06860f041de85430302071c0ba832e800b0014018806f0042005461680170076009c5358b1b178621ec57840279536011414e8baa802f01c400ac0050062005400b803b008629ac58d8bc3004e2bc2021cb0515b6293c43d8b72807700c45c34027876a14aa00ac031174900160028031163600c40218b87004e0054003803f16d2041c2f286771549009e018806f00862e1c5d28151007600840268af114d62da40d183370a5603a440180270fde0eac1288149010e0d341c183a704620454031404380de03e400bc021002e00c45c38b6902120b92018c09500ae)) (q (ReplayFast.packedGroup 5 0x5c5c240158442005400c401b956601240838b8303ba2e0200cc59f011900560088b7700462e1400a8b82802f02a40e18b86802b167c5c0813f0b1a04e42c584d3002a2e2429c81e30cae12ea00ac59f170201a452a801516fe0ae400e40158b3e2b7c09f858d028a168c09e85b30272162c2c2801113e227b4279812708a6005c0e781b30326065c29f888303c60684119833b067214ec00a82d6802f00440bd8be515650056107866503a9003e5c08b8301ee11aa006c59f001a0054007819b0031003600a800f001a16940128038802b005c006c00d002a184c03187c704a2167c026894d1272073c05a818e802b003400a860500610056018800d047e005412080210086006c63640218b3e01d42cf823f04820034636829f00ee00dc160805104ce0b74029401b85be00d200ac59f00ea167c0068c6d04a2048400a859100e900560068c6d04a20b62006c00d002a012c00d894d03421f1c1288023001e00fc134401b8046003c01f8243005208ba00ac00d035e0154006801500360ebc01187c704a2009c4a681a1004230040e24027801a090c1178289039e009c02288e70161009e0068055002a1f1c12880230043002c47c8a308037001401e801b129a0684027401b800a090c11782890d56009a00ac015035e2a5a00ac243045e0a240108b9e801b006c00a800f001a2f9409688e700d2198c0b58ac5082e00662f980188037005400680550dfa2e8c0028ae7001e049c09e895b18c2010455b4015802a00fc00d4015806600ec0158015123900ce006802b025a09b425680470c821a9c60d806908e216bc2b78453082e104c0b5837b07de03141f880190ad616fc1028a6f06b231840058aa1059e28c2015c05500550036002800d001e00cc024806318c22aea019c05500ae00140194057800a2e7202ac01300b5013e0028a9d038a2f3443c819c8037012c00d400d800a00f4006404d834209a2021c08302fa040200bc009002e010a01fc04514e5005e00b803f002630d42cf8013020e038c07580b903b62b246308b42807f00fc14240438b4a09ba015c6fd007e006a00bc04d005628c451d80170a3616441d78263027a11c433181b70f8216cc1bd83ef08a60d4c06289810835005e0028017146500ae0158a93005601142d2801a8057010c0278a73075e00ac0f0404f800a2a72021c045020e17c4307801b0086228200bc045000a005a026c24f15262a9c1488aa103e6301c552404b895a2bca023c1fd076a23f2021c25517fa06fc0cf403f808a2a5a01cc039156900f60228a9c8077011455140398b4a03aa01bc037157a2afc0428a6e806f012444a4035853e) (q (ReplayFast.packedGroup 2 0x2c1a003c00f000e2952007c59f003e2e02005c01900222f9400d40078c16167c18687c1129e04fc4d18bdf001e2aca002c0050026005c00a8023015a001a002c59f16f600745c2802300162b7c52a8005005e2dfa00ec02d0b3e2dec1d6801d03c2295400580a8803b167c119820f170d005e2cf80130046) (ReplayFast.packedGroup 1 0x5c2000c00080048007000c0068005805a00140058b7a800b167c0038b4b027a18ac56f83af049229540048005110a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18767 : (runProg 6 (evenMask 217) (s18767,get4 s18767 0) p18767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h52 h57 h67 h73 h74 h85 h99 h101 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u119 := (R u115 (R u113 (R u99 Z2613 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u83 := (R u115 (R u113 (R u99 Z2617 99) 113) 115)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s18767 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4973,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1199 u83 83) u119 119),(R Z6528 u123 123),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,(R u112 Z2275 112),Z3527⟩,⟨⟨Z300,Z5257,Z300,Z300⟩,⟨(R u96 Z1452 96),(R (R Z6938 u37 37) u101 101),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2480 112),Z3825⟩,⟨⟨Z622,Z5558,Z622,Z622⟩,⟨(R u96 Z1655 96),(R (R Z7312 u37 37) u101 101),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3006,Z4243⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z5999 u37 37) u101 101),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2058 112),(R (R (R (R Z7607 u37 37) u83 83) u101 101) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3325,Z4733⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5062,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1254,(R (R Z6626 u37 37) u101 101),Z1254,Z1254⟩,Z2333,Z3618⟩,⟨⟨Z377,Z5304,Z377,Z377⟩,⟨(R Z1513 u85 85),(R (R (R Z7012 u37 37) u101 101) u119 119),(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u52 (R (R Z2652 u50 50) u51 51) 52),Z3874⟩,⟨⟨(R Z670 u73 73),Z5597,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z7393 u119 119) u123 123),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,Z3115,Z4359⟩,⟨⟨Z989,(R Z6102 u74 74),Z989,Z989⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R (R Z7744 u37 37) u101 101) u119 119),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3378,Z4763⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5144,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1338,(R Z6775 u119 119),Z1338,Z1338⟩,(R u112 Z2377 112),Z3708⟩,⟨⟨Z475,Z5362,Z475,Z475⟩,⟨(R u96 Z1557 96),(R (R Z7149 u37 37) u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2790,Z4039⟩,⟨⟨Z724,Z5704,Z724,Z724⟩,⟨(R u99 Z1846 99),(R (R Z7467 u37 37) u101 101),(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z3182,Z4487⟩,⟨⟨(R u21 Z1058 21),(R (R (R Z6204 u37 37) u74 74) u101 101),(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨Z2167,(R (R (R Z7814 u37 37) u101 101) u119 119),Z2167,Z2167⟩,Z3434,Z4848⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5202,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R Z1408 u83 83) u123 123),(R (R Z6840 u37 37) u101 101),(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,(R u112 Z2431 112),Z3769⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5491,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1606 96),(R (R Z7224 u74 74) u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2959,Z4127⟩,⟨⟨Z767,Z5813,Z767,Z767⟩,⟨(R Z1972 u101 101),(R (R Z7539 u37 37) u101 101),(R Z1972 u101 101),(R Z1972 u101 101)⟩,(R u48 (R u32 Z3274 32) 48),Z4635⟩,⟨⟨(R Z1142 u85 85),(R Z6334 u119 119),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2219,Z3491,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4999,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1219 32),(R Z6564 u123 123),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2285 112),Z3555⟩,⟨⟨Z320,Z5266,Z320,Z320⟩,⟨Z1466,(R (R Z6951 u37 37) u101 101),Z1466,Z1466⟩,(R u112 Z2484 112),Z3847⟩,⟨⟨(R Z639 u9 9),Z5565,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7328 u83 83) u119 119),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z3023 u51 51) u57 57),Z4267⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6034 u74 74),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2067 112),(R (R (R Z7611 u37 37) u83 83) u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3331,Z4738⟩⟩,⟨⟨⟨Z178,Z5069,Z178,Z178⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6686 u118 118),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R Z2343 u101 101),Z3633⟩,⟨⟨Z382,Z5312,Z382,Z382⟩,⟨(R u32 Z1523 32),(R Z7030 u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u49 Z2692 49),Z3879⟩,⟨⟨Z678,Z5652,Z678,Z678⟩,⟨(R u115 (R u99 Z1797 99) 115),(R Z7406 u118 118),(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,Z3141,Z4391⟩,⟨⟨(R u52 Z1005 52),Z6114,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7759 u118 118) u119 119),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3395,Z4773⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5160,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R Z1356 u74 74),Z6796,(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u112 Z2387 112),Z3735⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5417,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1575 32),(R (R Z7168 u119 119) u123 123),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2807,Z4059⟩,⟨⟨Z738,Z5724,Z738,Z738⟩,⟨Z1857,(R Z7491 u83 83),Z1857,Z1857⟩,(R Z3206 u118 118),Z4539⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),(R Z6244 u83 83),(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,Z2179,Z3445,Z4889⟩⟩,⟨⟨⟨Z281,Z5213,Z281,Z281⟩,⟨(R (R Z1412 u83 83) u123 123),(R (R Z6860 u37 37) u101 101),(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,(R u112 Z2436 112),Z3793⟩,⟨⟨Z567,Z5506,Z567,Z567⟩,⟨(R u96 Z1643 96),(R (R (R Z7265 u37 37) u74 74) u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z2970 u50 50) u57 57),Z4163⟩,⟨⟨Z772,Z5865,Z772,Z772⟩,⟨(R Z1976 u118 118),(R (R (R Z7544 u37 37) u101 101) u123 123),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u112 (R u96 Z3300 96) 112),Z4663⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R Z6386 u119 119),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R u99 Z2230 99),Z3498,Z4936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5042,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1235 96),(R (R (R Z6612 u37 37) u101 101) u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2295,Z3561⟩,⟨⟨Z341,Z5280,Z341,Z341⟩,⟨(R u21 Z1484 21),(R Z6968 u83 83),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3854⟩,⟨⟨Z658,Z5580,Z658,Z658⟩,⟨(R (R Z1736 u2 2) u50 50),Z7361,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R u52 Z3067 52),Z4299⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6062,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u112 Z2074 112),(R (R (R Z7707 u37 37) u101 101) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3339,Z4745⟩⟩,⟨⟨⟨Z186,Z5093,Z186,Z186⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R Z6723 u37 37) u101 101),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,(R u48 Z2351 48),Z3672⟩,⟨⟨Z392,Z5334,Z392,Z392⟩,⟨(R u32 Z1533 32),(R (R Z7087 u37 37) u101 101),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2748,Z3886⟩,⟨⟨Z694,Z5671,Z694,Z694⟩,⟨Z1818,(R (R Z7421 u83 83) u123 123),Z1818,Z1818⟩,(R Z3155 u117 117),Z4415⟩,⟨⟨(R (R Z1038 u83 83) u116 116),(R (R Z6138 u37 37) u101 101),(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨Z2146,(R (R Z7800 u37 37) u101 101),Z2146,Z2146⟩,Z3417,Z4799⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5183,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1360,(R Z6807 u83 83),Z1360,Z1360⟩,Z2401,Z3759⟩,⟨⟨Z522,Z5428,Z522,Z522⟩,⟨(R u32 Z1582 32),(R (R (R Z7194 u37 37) u74 74) u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2840,Z4083⟩,⟨⟨Z742,Z5745,Z742,Z742⟩,⟨Z1937,(R (R Z7499 u83 83) u123 123),Z1937,Z1937⟩,Z3211,Z4575⟩,⟨⟨(R u21 Z1101 21),(R Z6288 u123 123),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R Z2187 u74 74),Z3454,Z4910⟩⟩,⟨⟨⟨Z287,Z5229,Z287,Z287⟩,⟨(R u32 Z1431 32),(R Z6903 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2472 112),Z3800⟩,⟨⟨Z599,Z5529,Z599,Z599⟩,⟨(R u96 Z1647 96),(R (R (R (R Z7270 u37 37) u74 74) u101 101) u123 123),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2988,Z4187⟩,⟨⟨Z777,(R Z5887 u74 74),Z777,Z777⟩,⟨(R u99 Z2021 99),(R Z7563 u119 119),(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z3317,Z4687⟩,⟨⟨(R u21 Z1160 21),(R (R (R Z6419 u37 37) u83 83) u101 101),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2253 48),Z3505,Z4946⟩⟩⟩,⟨⟨⟨⟨Z158,Z5046,Z158,Z158⟩,⟨(R u96 Z1242 96),(R (R Z6618 u37 37) u101 101),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z2316 u37 37),Z3614⟩,⟨⟨(R Z351 u67 67),Z5298,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1499,(R Z6996 u118 118),Z1499,Z1499⟩,(R u52 Z2648 52),Z3866⟩,⟨⟨(R Z665 u73 73),Z5584,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1753,(R (R Z7374 u37 37) u101 101),Z1753,Z1753⟩,(R (R Z3103 u116 116) u123 123),Z4319⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6084 u118 118),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7711 u37 37) u101 101),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3353,Z4753⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5114,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1317,(R (R Z6751 u74 74) u83 83),Z1317,Z1317⟩,(R u48 Z2363 48),Z3699⟩,⟨⟨Z404,Z5353,Z404,Z404⟩,⟨(R u96 Z1547 96),(R Z7133 u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R Z2755 u50 50),Z3995⟩,⟨⟨(R Z719 u74 74),Z5694,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u52 Z1837 52),(R (R (R Z7463 u37 37) u101 101) u118 118),(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z3163,Z4459⟩,⟨⟨(R u21 Z1045 21),Z6160,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z2158,(R (R (R Z7809 u37 37) u101 101) u118 118),Z2158,Z2158⟩,Z3427,Z4816⟩⟩,⟨⟨⟨Z262,Z5189,Z262,Z262⟩,⟨Z1380,(R Z6815 u83 83),Z1380,Z1380⟩,(R u48 Z2411 48),Z3763⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5441,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1602 96),(R (R Z7211 u74 74) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R (R Z2888 u116 116) u118 118) u119 119),Z4107⟩,⟨⟨Z749,Z5771,Z749,Z749⟩,⟨(R Z1948 u37 37),(R Z7520 u123 123),(R Z1948 u37 37),(R Z1948 u37 37)⟩,(R (R Z3258 u119 119) u123 123),Z4603⟩,⟨⟨Z1114,(R (R Z6317 u37 37) u101 101),Z1114,Z1114⟩,Z2201,Z3462,Z4921⟩⟩,⟨⟨⟨Z296,Z5241,Z296,Z296⟩,⟨(R u96 Z1445 96),Z6921,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2476 112),Z3818⟩,⟨⟨Z616,Z5537,Z616,Z616⟩,⟨(R u96 Z1651 96),(R Z7305 u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2996 u114 114) u121 121),Z4215⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5958,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2035 48),(R Z7585 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3321,Z4715⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z6436 u83 83) u119 119),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u48 Z2261 48),Z3521,Z4961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4979,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R Z6538 u37 37) u101 101),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,(R u112 Z2279 112),Z3528⟩,⟨⟨Z308,Z5263,Z308,Z308⟩,⟨(R u96 Z1456 96),(R Z6941 u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2481 112),Z3830⟩,⟨⟨Z626,Z5562,Z626,Z626⟩,⟨(R u96 Z1656 96),(R Z7316 u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z3009,Z4247⟩,⟨⟨Z883,(R Z6012 u118 118),Z883,Z883⟩,⟨(R u112 Z2061 112),(R (R (R (R Z7608 u37 37) u83 83) u101 101) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3326,Z4734⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5064,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1255,(R (R Z6628 u37 37) u101 101),Z1255,Z1255⟩,Z2334,Z3619⟩,⟨⟨Z378,Z5305,Z378,Z378⟩,⟨(R Z1516 u85 85),(R (R Z7013 u37 37) u101 101),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u49 Z2682 49),Z3875⟩,⟨⟨Z671,Z5603,Z671,Z671⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z7394 u119 119),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,Z3121,Z4363⟩,⟨⟨Z992,(R Z6104 u74 74),Z992,Z992⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7745 u37 37) u101 101),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3388,Z4767⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5145,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1342,(R Z6777 u123 123),Z1342,Z1342⟩,(R u112 Z2378 112),Z3710⟩,⟨⟨Z478,Z5368,Z478,Z478⟩,⟨(R u96 Z1558 96),(R (R (R Z7150 u37 37) u101 101) u123 123),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2795,Z4043⟩,⟨⟨Z735,Z5706,Z735,Z735⟩,⟨(R u99 Z1848 99),(R (R Z7484 u119 119) u123 123),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z3184,Z4499⟩,⟨⟨(R u21 Z1062 21),(R (R Z6216 u74 74) u118 118),(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z2168,(R (R (R Z7815 u37 37) u101 101) u123 123),Z2168,Z2168⟩,Z3436,Z4854⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5203,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R Z1409 u123 123),(R (R Z6856 u37 37) u101 101),(R Z1409 u123 123),(R Z1409 u123 123)⟩,(R u112 Z2432 112),Z3771⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5492,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1607 96),(R (R (R Z7225 u74 74) u83 83) u123 123),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2962,Z4131⟩,⟨⟨Z768,Z5815,Z768,Z768⟩,⟨(R (R Z1973 u101 101) u118 118),(R (R (R Z7541 u37 37) u101 101) u118 118),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,(R u48 (R u32 Z3280 32) 48),Z4639⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z6348,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u99 Z2224 99),Z3493,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5001,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1221 32),Z6566,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2286 112),Z3557⟩,⟨⟨(R Z326 u3 3),Z5267,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u21 Z1474 21),(R Z6955 u119 119),(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R u112 Z2485 112),Z3848⟩,⟨⟨(R Z643 u9 9),Z5573,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7345 u37 37) u101 101),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z3025 u51 51) u57 57),Z4275⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6036 u74 74),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2070 112),(R (R Z7630 u83 83) u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3333,Z4741⟩⟩,⟨⟨⟨Z182,Z5072,Z182,Z182⟩,⟨Z1281,(R (R Z6694 u119 119) u123 123),Z1281,Z1281⟩,(R Z2345 u101 101),Z3639⟩,⟨⟨Z383,Z5322,Z383,Z383⟩,⟨(R u32 Z1530 32),(R (R (R Z7045 u37 37) u74 74) u101 101),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u49 (R u21 Z2694 21) 49),Z3880⟩,⟨⟨Z679,Z5658,Z679,Z679⟩,⟨(R u115 (R u99 Z1799 99) 115),(R Z7412 u83 83),(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,Z3147,Z4399⟩,⟨⟨Z1027,(R Z6118 u83 83),Z1027,Z1027⟩,⟨Z2136,(R (R Z7764 u119 119) u123 123),Z2136,Z2136⟩,Z3397,Z4775⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5164,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R Z1357 u74 74),(R (R Z6798 u37 37) u101 101),(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u112 Z2388 112),Z3739⟩,⟨⟨Z512,Z5422,Z512,Z512⟩,⟨(R u32 Z1576 32),(R (R (R Z7180 u37 37) u74 74) u101 101),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z2809 u51 51),Z4063⟩,⟨⟨Z739,Z5731,Z739,Z739⟩,⟨Z1859,(R (R (R Z7493 u37 37) u83 83) u101 101),Z1859,Z1859⟩,Z3207,Z4543⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z6252,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,(R Z2184 u74 74),Z3446,Z4900⟩⟩,⟨⟨⟨Z282,Z5217,Z282,Z282⟩,⟨(R u32 Z1424 32),(R (R (R Z6861 u37 37) u101 101) u123 123),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2437 112),Z3794⟩,⟨⟨Z588,Z5508,Z588,Z588⟩,⟨(R u96 Z1644 96),(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2971 u50 50) u57 57),Z4175⟩,⟨⟨Z773,Z5870,Z773,Z773⟩,⟨Z1977,(R (R Z7545 u37 37) u101 101),Z1977,Z1977⟩,(R u112 (R u96 Z3306 96) 112),Z4671⟩,⟨⟨(R Z1147 u118 118),(R Z6408 u83 83),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u99 Z2233 99),Z3500,Z4938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5043,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1236 96),(R (R (R Z6614 u37 37) u101 101) u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2301,Z3564⟩,⟨⟨(R Z347 u67 67),Z5284,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1485,(R (R Z6984 u37 37) u101 101),Z1485,Z1485⟩,(R u52 Z2645 52),Z3855⟩,⟨⟨Z659,Z5581,Z659,Z659⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z7370 u37 37) u101 101),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,(R (R Z3099 u116 116) u123 123),Z4303⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R (R Z6070 u37 37) u101 101),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u112 Z2076 112),(R (R (R Z7708 u37 37) u101 101) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3341,Z4746⟩⟩,⟨⟨⟨Z187,Z5101,Z187,Z187⟩,⟨Z1307,Z6724,Z1307,Z1307⟩,(R u48 Z2352 48),Z3674⟩,⟨⟨Z400,Z5336,Z400,Z400⟩,⟨(R u32 Z1534 32),(R (R (R Z7099 u37 37) u83 83) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2749,Z3975⟩,⟨⟨Z695,Z5679,Z695,Z695⟩,⟨(R u52 Z1830 52),(R (R Z7436 u37 37) u101 101),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R (R Z3156 u117 117) u121 121),Z4419⟩,⟨⟨(R (R Z1039 u83 83) u116 116),(R (R Z6140 u37 37) u101 101),(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z2154,(R (R (R Z7801 u37 37) u101 101) u123 123),Z2154,Z2154⟩,Z3418,Z4805⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z5184,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1374,(R Z6808 u83 83),Z1374,Z1374⟩,(R u48 Z2402 48),Z3760⟩,⟨⟨Z531,Z5429,Z531,Z531⟩,⟨(R u96 Z1599 96),(R (R Z7202 u74 74) u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u52 Z2841 52),Z4087⟩,⟨⟨Z743,Z5746,Z743,Z743⟩,⟨Z1942,(R Z7500 u83 83),Z1942,Z1942⟩,Z3222,Z4579⟩,⟨⟨(R u21 Z1102 21),Z6294,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R Z2188 u74 74),Z3456,Z4912⟩⟩,⟨⟨⟨Z289,Z5231,Z289,Z289⟩,⟨(R u32 Z1432 32),(R (R (R Z6909 u37 37) u74 74) u101 101),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2473 112),Z3810⟩,⟨⟨Z600,Z5531,Z600,Z600⟩,⟨(R u96 Z1648 96),(R (R (R Z7271 u37 37) u74 74) u101 101),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2991,Z4195⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5934 u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z2027 u101 101) u119 119),(R Z7564 u123 123),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,Z3318,Z4691⟩,⟨⟨(R u21 Z1161 21),(R (R (R Z6420 u37 37) u83 83) u101 101),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u48 Z2254 48),Z3506,Z4956⟩⟩⟩,⟨⟨⟨⟨Z159,Z5056,Z159,Z159⟩,⟨(R u96 Z1244 96),(R (R Z6620 u37 37) u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z2319 u37 37),Z3615⟩,⟨⟨(R Z352 u67 67),Z5299,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1504,(R Z6999 u123 123),Z1504,Z1504⟩,(R u52 (R (R Z2649 u50 50) u51 51) 52),Z3868⟩,⟨⟨(R Z666 u73 73),Z5585,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1756,(R (R (R Z7375 u37 37) u101 101) u123 123),Z1756,Z1756⟩,Z3105,Z4335⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6086 u119 119),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7723 u118 118) u119 119),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3357,Z4754⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5122,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1327,(R (R (R Z6756 u37 37) u74 74) u101 101),Z1327,Z1327⟩,(R u48 Z2364 48),Z3703⟩,⟨⟨Z405,Z5357,Z405,Z405⟩,⟨(R u96 Z1548 96),(R (R Z7145 u37 37) u101 101),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R Z2756 u50 50),Z4003⟩,⟨⟨(R Z720 u74 74),Z5695,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u52 Z1838 52),(R (R (R Z7464 u37 37) u101 101) u119 119),(R u52 Z1838 52),(R u52 Z1838 52)⟩,Z3175,Z4467⟩,⟨⟨(R u21 Z1052 21),Z6168,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z2162,(R (R (R (R Z7810 u37 37) u101 101) u118 118) u123 123),Z2162,Z2162⟩,Z3428,Z4817⟩⟩,⟨⟨⟨Z263,Z5192,Z263,Z263⟩,⟨Z1389,(R Z6817 u83 83),Z1389,Z1389⟩,(R u112 Z2428 112),Z3764⟩,⟨⟨Z548,Z5453,Z548,Z548⟩,⟨(R u96 Z1603 96),(R (R Z7213 u74 74) u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2892 u116 116) u118 118),Z4111⟩,⟨⟨Z761,Z5785,Z761,Z761⟩,⟨Z1963,(R (R Z7523 u37 37) u101 101),Z1963,Z1963⟩,(R Z3260 u123 123),Z4607⟩,⟨⟨Z1121,(R (R Z6318 u37 37) u101 101),Z1121,Z1121⟩,Z2205,Z3467,Z4922⟩⟩,⟨⟨⟨Z297,Z5242,Z297,Z297⟩,⟨(R u96 Z1446 96),Z6922,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2477 112),Z3820⟩,⟨⟨(R Z617 u74 74),Z5541,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1652 96),(R Z7307 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2997 u114 114) u121 121),Z4219⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5964 u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2041 48),(R (R (R Z7589 u37 37) u83 83) u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3322,Z4719⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R Z6444 u83 83) u123 123),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,(R u112 Z2269 112),Z3522,Z4965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4985,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1216 32),(R Z6550 u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2280 112),Z3531⟩,⟨⟨Z309,Z5264,Z309,Z309⟩,⟨(R u96 Z1457 96),(R Z6946 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2482 112),Z3831⟩,⟨⟨Z628,Z5563,Z628,Z628⟩,⟨(R u96 Z1657 96),(R Z7318 u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z3018,Z4255⟩,⟨⟨Z894,Z6020,Z894,Z894⟩,⟨(R u112 Z2064 112),(R (R (R Z7609 u37 37) u83 83) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3327,Z4736⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5065,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6640 u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2340,Z3620⟩,⟨⟨Z379,Z5306,Z379,Z379⟩,⟨(R u32 Z1520 32),(R (R (R Z7014 u37 37) u101 101) u123 123),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u49 Z2686 49),Z3877⟩,⟨⟨Z676,Z5624,Z676,Z676⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z7395 u123 123),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R Z3131 u57 57),Z4371⟩,⟨⟨(R u52 Z993 52),Z6106,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z7746 u37 37) u101 101) u123 123),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3393,Z4769⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5146,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R Z1354 u74 74),(R (R Z6785 u37 37) u101 101),(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R u112 Z2385 112),Z3715⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5389,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1559 96),(R (R Z7151 u37 37) u101 101),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2796,Z4051⟩,⟨⟨Z736,Z5707,Z736,Z736⟩,⟨(R u99 Z1851 99),(R Z7488 u123 123),(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z3190,Z4503⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z6224 u74 74),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2170,(R (R Z7816 u37 37) u101 101),Z2170,Z2170⟩,Z3437,Z4868⟩⟩,⟨⟨⟨Z276,Z5208,Z276,Z276⟩,⟨(R (R Z1410 u83 83) u123 123),(R (R (R Z6858 u37 37) u101 101) u118 118),(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,(R u112 Z2433 112),Z3773⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5494,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1608 96),(R (R (R Z7240 u37 37) u74 74) u101 101),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2965,Z4151⟩,⟨⟨Z770,Z5816,Z770,Z770⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R (R Z7542 u37 37) u101 101) u119 119),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,(R u48 (R u32 Z3283 32) 48),Z4647⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R Z6350 u83 83),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,(R u99 Z2226 99),Z3495,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5007,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1229 96),(R (R Z6602 u37 37) u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2287 112),Z3559⟩,⟨⟨Z330,Z5272,Z330,Z330⟩,⟨(R u21 Z1480 21),(R Z6960 u83 83),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u112 Z2487 112),Z3849⟩,⟨⟨(R Z644 u9 9),Z5574,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1712,(R (R Z7354 u37 37) u101 101),Z1712,Z1712⟩,Z3052,Z4279⟩,⟨⟨Z920,Z6046,Z920,Z920⟩,⟨(R u112 Z2071 112),(R (R Z7689 u37 37) u101 101),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3335,Z4742⟩⟩,⟨⟨⟨Z183,Z5073,Z183,Z183⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R Z6696 u119 119) u123 123),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,Z2348,Z3641⟩,⟨⟨Z385,Z5330,Z385,Z385⟩,⟨(R u32 Z1531 32),(R (R Z7060 u37 37) u101 101),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u49 (R u21 Z2699 21) 49),Z3881⟩,⟨⟨Z680,Z5668,Z680,Z680⟩,⟨(R u115 (R u99 Z1808 99) 115),(R Z7413 u83 83),(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,(R (R Z3152 u117 117) u121 121),Z4407⟩,⟨⟨(R Z1036 u83 83),(R Z6120 u83 83),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2144,(R (R (R Z7798 u37 37) u101 101) u118 118),Z2144,Z2144⟩,Z3399,Z4779⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5173,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1358 u74 74),(R Z6802 u119 119),(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u112 Z2389 112),Z3756⟩,⟨⟨Z518,Z5423,Z518,Z518⟩,⟨(R u32 Z1578 32),(R (R Z7184 u74 74) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2810 u51 51),Z4067⟩,⟨⟨Z740,Z5743,Z740,Z740⟩,⟨(R Z1870 u116 116),(R (R Z7496 u83 83) u118 118),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R Z3208 u118 118),Z4555⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R (R Z6262 u37 37) u101 101),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,(R Z2185 u74 74),Z3447,Z4903⟩⟩,⟨⟨⟨Z284,Z5223,Z284,Z284⟩,⟨(R u32 Z1425 32),(R (R Z6862 u37 37) u101 101),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2456 48),Z3795⟩,⟨⟨Z590,Z5524,Z590,Z590⟩,⟨(R u96 Z1645 96),(R (R (R (R Z7268 u37 37) u74 74) u101 101) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2984,Z4179⟩,⟨⟨Z774,Z5871,Z774,Z774⟩,⟨(R (R Z1999 u35 35) u37 37),(R (R Z7557 u118 118) u119 119),(R (R Z1999 u35 35) u37 37),(R (R Z1999 u35 35) u37 37)⟩,(R u112 (R u96 Z3309 96) 112),Z4679⟩,⟨⟨Z1148,(R (R (R Z6417 u37 37) u83 83) u101 101),Z1148,Z1148⟩,(R Z2238 u123 123),Z3501,Z4940⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5044,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u96 Z1238 96),(R (R (R Z6615 u37 37) u101 101) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2308,Z3566⟩,⟨⟨(R Z348 u67 67),Z5293,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u21 Z1486 21),(R Z6988 u119 119),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u52 Z2646 52),Z3856⟩,⟨⟨Z660,Z5582,Z660,Z660⟩,⟨Z1749,(R (R (R Z7372 u37 37) u101 101) u118 118),Z1749,Z1749⟩,(R (R Z3100 u116 116) u123 123),Z4307⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R (R Z6072 u37 37) u101 101),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z2079,(R (R Z7709 u37 37) u101 101),Z2079,Z2079⟩,Z3351,Z4750⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5106,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1315,(R (R Z6740 u37 37) u101 101),Z1315,Z1315⟩,(R u48 Z2361 48),Z3675⟩,⟨⟨Z401,Z5337,Z401,Z401⟩,⟨(R u32 Z1535 32),(R (R Z7120 u37 37) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2750,Z3987⟩,⟨⟨Z697,Z5692,Z697,Z697⟩,⟨(R u52 Z1832 52),(R (R Z7445 u37 37) u101 101),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R (R Z3157 u117 117) u121 121),Z4423⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R Z6154 u119 119),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z2156,(R (R Z7802 u37 37) u101 101),Z2156,Z2156⟩,Z3424,Z4812⟩⟩,⟨⟨⟨Z247,Z5185,Z247,Z247⟩,⟨Z1375,(R (R (R Z6810 u37 37) u83 83) u101 101),Z1375,Z1375⟩,(R u48 Z2404 48),Z3761⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5436,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),(R (R (R Z7207 u37 37) u74 74) u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2864,Z4091⟩,⟨⟨Z746,Z5749,Z746,Z746⟩,⟨Z1943,(R (R Z7514 u37 37) u101 101),Z1943,Z1943⟩,Z3226,Z4583⟩,⟨⟨(R u21 Z1104 21),(R Z6298 u83 83),(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2189,Z3458,Z4915⟩⟩,⟨⟨⟨Z294,Z5234,Z294,Z294⟩,⟨(R u96 Z1440 96),(R (R Z6912 u74 74) u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2474 112),Z3811⟩,⟨⟨(R Z613 u74 74),Z5533,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1649 96),(R (R Z7299 u37 37) u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2993 u114 114) u121 121),Z4199⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5954,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2030,(R Z7578 u83 83),Z2030,Z2030⟩,Z3319,Z4695⟩,⟨⟨(R u21 Z1164 21),(R (R Z6432 u83 83) u118 118),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u48 Z2255 48),Z3517,Z4957⟩⟩⟩,⟨⟨⟨⟨Z160,Z5058,Z160,Z160⟩,⟨(R u96 Z1245 96),(R (R (R Z6622 u37 37) u101 101) u123 123),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2327,Z3616⟩,⟨⟨Z353,Z5302,Z353,Z353⟩,⟨Z1505,(R (R Z7009 u37 37) u101 101),Z1505,Z1505⟩,(R u52 (R (R Z2650 u50 50) u51 51) 52),Z3869⟩,⟨⟨(R Z667 u73 73),Z5586,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7376 u37 37) u101 101),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z3108,Z4343⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6090,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7741 u37 37) u101 101),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3359,Z4755⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5137,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1333,Z6768,Z1333,Z1333⟩,(R u112 Z2375 112),Z3704⟩,⟨⟨Z471,Z5359,Z471,Z471⟩,⟨(R u96 Z1549 96),(R (R (R Z7147 u37 37) u101 101) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R Z2757 u50 50),Z4011⟩,⟨⟨Z721,Z5697,Z721,Z721⟩,⟨(R Z1840 u35 35),(R (R Z7465 u37 37) u101 101),(R Z1840 u35 35),(R Z1840 u35 35)⟩,Z3180,Z4475⟩,⟨⟨(R u21 Z1056 21),(R (R Z6182 u74 74) u83 83),(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z2164,(R (R (R Z7812 u37 37) u101 101) u119 119),Z2164,Z2164⟩,Z3430,Z4822⟩⟩,⟨⟨⟨Z267,Z5193,Z267,Z267⟩,⟨Z1398,(R (R Z6831 u37 37) u101 101),Z1398,Z1398⟩,(R u112 Z2429 112),Z3765⟩,⟨⟨Z557,Z5459,Z557,Z557⟩,⟨(R u96 Z1604 96),(R (R Z7216 u74 74) u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2946,Z4115⟩,⟨⟨Z763,Z5788,Z763,Z763⟩,⟨Z1968,(R Z7526 u118 118),Z1968,Z1968⟩,(R (R Z3262 u119 119) u123 123),Z4611⟩,⟨⟨Z1133,(R (R Z6319 u37 37) u101 101),Z1133,Z1133⟩,(R Z2214 u35 35),Z3488,Z4923⟩⟩,⟨⟨⟨Z298,Z5254,Z298,Z298⟩,⟨(R u96 Z1450 96),(R (R Z6924 u37 37) u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2478 112),Z3821⟩,⟨⟨Z618,Z5547,Z618,Z618⟩,⟨(R u96 Z1653 96),Z7309,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R Z2998 u114 114),Z4235⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z5997 u37 37) u101 101),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2048 48),(R (R Z7595 u83 83) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3323,Z4723⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R Z6502 u37 37) u101 101),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,(R u112 Z2273 112),Z3524,Z4969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z4998,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R u32 Z1218 32),Z6560,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2281 112),Z3553⟩,⟨⟨Z310,Z5265,Z310,Z310⟩,⟨(R u96 Z1458 96),Z6949,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2483 112),Z3842⟩,⟨⟨Z634,Z5564,Z634,Z634⟩,⟨(R u96 Z1658 96),(R (R (R Z7324 u37 37) u83 83) u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z3021 u51 51) u57 57),Z4259⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6030,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2065 112),(R (R (R (R Z7610 u37 37) u83 83) u101 101) u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3328,Z4737⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5068,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6676 u118 118) u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R Z2342 u101 101),Z3632⟩,⟨⟨Z380,Z5309,Z380,Z380⟩,⟨(R u32 Z1522 32),(R (R Z7015 u37 37) u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u49 (R u21 Z2688 21) 49),Z3878⟩,⟨⟨Z677,Z5638,Z677,Z677⟩,⟨(R u99 Z1796 99),(R (R Z7403 u37 37) u101 101),(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z3134,Z4375⟩,⟨⟨(R u52 Z999 52),Z6110,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7747 u37 37) u101 101),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3394,Z4770⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5147,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1355,(R Z6793 u83 83),Z1355,Z1355⟩,(R u112 Z2386 112),Z3716⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5414,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1561 96),(R Z7166 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2797,Z4055⟩,⟨⟨Z737,Z5720,Z737,Z737⟩,⟨(R u99 Z1853 99),(R Z7490 u83 83),(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R Z3205 u118 118),Z4507⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),(R (R Z6228 u74 74) u123 123),(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z2176,(R (R (R Z7817 u37 37) u101 101) u123 123),Z2176,Z2176⟩,Z3443,Z4875⟩⟩,⟨⟨⟨Z277,Z5211,Z277,Z277⟩,⟨(R (R Z1411 u83 83) u123 123),(R (R (R Z6859 u37 37) u101 101) u119 119),(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,(R u112 Z2434 112),Z3774⟩,⟨⟨Z565,Z5505,Z565,Z565⟩,⟨(R u32 Z1642 32),(R (R (R Z7249 u37 37) u74 74) u101 101),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2967 u50 50) u57 57),Z4155⟩,⟨⟨Z771,Z5852,Z771,Z771⟩,⟨(R (R Z1975 u101 101) u118 118),(R (R Z7543 u37 37) u101 101),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,(R u48 (R u32 Z3284 32) 48),Z4659⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R Z6370 u37 37) u101 101),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2228,Z3496,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5028,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1232 96),(R (R (R Z6610 u37 37) u101 101) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2292,Z3560⟩,⟨⟨Z335,Z5277,Z335,Z335⟩,⟨(R u21 Z1483 21),(R (R (R Z6963 u37 37) u83 83) u101 101),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u49 Z2500 49),Z3852⟩,⟨⟨Z647,Z5576,Z647,Z647⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z7358 u119 119),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R u52 Z3054 52),Z4283⟩,⟨⟨Z926,Z6048,Z926,Z926⟩,⟨(R u112 Z2073 112),(R (R Z7705 u37 37) u101 101),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3337,Z4744⟩⟩,⟨⟨⟨Z185,Z5083,Z185,Z185⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R Z6698 u119 119),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,(R u48 Z2350 48),Z3654⟩,⟨⟨Z386,Z5332,Z386,Z386⟩,⟨(R u32 Z1532 32),(R (R Z7074 u37 37) u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2744,Z3885⟩,⟨⟨Z689,Z5669,Z689,Z689⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),(R (R (R Z7415 u37 37) u83 83) u101 101),(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,(R (R Z3153 u117 117) u121 121),Z4411⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z6126,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z2145,(R (R (R Z7799 u37 37) u101 101) u119 119),Z2145,Z2145⟩,Z3412,Z4785⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5178,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1359 u74 74),(R Z6804 u123 123),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2390 112),Z3758⟩,⟨⟨Z519,Z5427,Z519,Z519⟩,⟨(R u32 Z1580 32),(R (R Z7186 u74 74) u123 123),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z2813 u51 51),Z4075⟩,⟨⟨Z741,Z5744,Z741,Z741⟩,⟨Z1924,(R Z7498 u83 83),Z1924,Z1924⟩,(R Z3210 u118 118),Z4563⟩,⟨⟨Z1095,(R Z6276 u118 118),Z1095,Z1095⟩,(R Z2186 u74 74),Z3452,Z4906⟩⟩,⟨⟨⟨Z285,Z5227,Z285,Z285⟩,⟨(R u32 Z1426 32),(R (R Z6893 u37 37) u101 101),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2471 48),Z3799⟩,⟨⟨Z591,Z5526,Z591,Z591⟩,⟨(R u96 Z1646 96),(R (R (R Z7269 u37 37) u74 74) u101 101),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2985,Z4183⟩,⟨⟨Z775,Z5872,Z775,Z775⟩,⟨(R u99 Z2010 99),(R Z7560 u118 118),(R u99 Z2010 99),(R u99 Z2010 99)⟩,(R u112 (R u96 Z3310 96) 112),Z4683⟩,⟨⟨(R u21 Z1159 21),(R (R (R Z6418 u37 37) u83 83) u101 101),(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R u48 Z2247 48),Z3503,Z4942⟩⟩⟩,⟨⟨⟨⟨Z141,Z5045,Z141,Z141⟩,⟨(R u96 Z1241 96),(R (R (R Z6616 u37 37) u101 101) u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2314,Z3613⟩,⟨⟨(R Z349 u67 67),Z5295,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1498,(R (R Z6993 u37 37) u101 101),Z1498,Z1498⟩,(R u52 Z2647 52),Z3861⟩,⟨⟨Z664,Z5583,Z664,Z664⟩,⟨Z1751,(R (R (R Z7373 u37 37) u101 101) u119 119),Z1751,Z1751⟩,(R Z3101 u123 123),Z4311⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6082 u118 118),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z2083,(R (R (R Z7710 u37 37) u101 101) u123 123),Z2083,Z2083⟩,Z3352,Z4751⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5107,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1316,(R Z6750 u74 74),Z1316,Z1316⟩,(R u48 Z2362 48),Z3683⟩,⟨⟨Z403,Z5339,Z403,Z403⟩,⟨(R u96 Z1546 96),(R (R Z7129 u37 37) u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2754,Z3991⟩,⟨⟨Z706,Z5693,Z706,Z706⟩,⟨(R u52 Z1834 52),(R (R Z7461 u37 37) u101 101),(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z3158,Z4455⟩,⟨⟨(R Z1041 u116 116),Z6158,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2157,(R (R (R (R Z7808 u37 37) u101 101) u118 118) u119 119),Z2157,Z2157⟩,Z3425,Z4814⟩⟩,⟨⟨⟨Z261,Z5186,Z261,Z261⟩,⟨Z1376,(R Z6811 u83 83),Z1376,Z1376⟩,(R u48 Z2410 48),Z3762⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5440,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),(R (R Z7210 u74 74) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R (R Z2887 u116 116) u118 118) u119 119),Z4103⟩,⟨⟨Z748,Z5760,Z748,Z748⟩,⟨(R Z1945 u37 37),(R Z7518 u119 119),(R Z1945 u37 37),(R Z1945 u37 37)⟩,Z3235,Z4587⟩,⟨⟨(R u21 Z1105 21),Z6306,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2192,Z3460,Z4916⟩⟩,⟨⟨⟨Z295,Z5235,Z295,Z295⟩,⟨(R u96 Z1444 96),Z6918,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2475 112),Z3813⟩,⟨⟨(R Z614 u74 74),Z5534,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1650 96),(R Z7303 u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2994 u114 114) u121 121),Z4207⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5956,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2032 48),(R (R (R Z7580 u37 37) u83 83) u101 101),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3320,Z4711⟩,⟨⟨Z1167,(R (R Z6434 u83 83) u119 119),Z1167,Z1167⟩,(R u48 Z2259 48),Z3519,Z4959⟩⟩⟩,⟨⟨⟨⟨Z161,Z5059,Z161,Z161⟩,⟨(R u96 Z1247 96),(R (R (R Z6624 u37 37) u101 101) u123 123),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2328,Z3617⟩,⟨⟨Z354,Z5303,Z354,Z354⟩,⟨Z1511,(R (R (R Z7011 u37 37) u101 101) u118 118),Z1511,Z1511⟩,(R u52 (R (R Z2651 u50 50) u51 51) 52),Z3872⟩,⟨⟨(R Z669 u73 73),Z5592,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R Z1760 u97 97),(R Z7392 u119 119),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z3109,Z4355⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6092,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2110,(R (R (R Z7743 u37 37) u101 101) u118 118),Z2110,Z2110⟩,Z3372,Z4760⟩⟩,⟨⟨⟨Z194,Z5143,Z194,Z194⟩,⟨Z1335,(R (R Z6771 u37 37) u101 101),Z1335,Z1335⟩,(R u112 Z2376 112),Z3706⟩,⟨⟨Z472,Z5360,Z472,Z472⟩,⟨(R u96 Z1556 96),(R (R (R Z7148 u37 37) u101 101) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2789,Z4035⟩,⟨⟨(R Z723 u74 74),Z5702,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u99 Z1845 99),(R (R (R Z7466 u37 37) u101 101) u123 123),(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z3181,Z4483⟩,⟨⟨(R u21 Z1057 21),(R (R (R Z6202 u37 37) u74 74) u101 101),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2165,(R (R (R (R Z7813 u37 37) u101 101) u119 119) u123 123),Z2165,Z2165⟩,Z3433,Z4825⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5196,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R Z1407 u83 83),(R Z6837 u123 123),(R Z1407 u83 83),(R Z1407 u83 83)⟩,(R u112 Z2430 112),Z3767⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5480,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1605 96),(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2958,Z4119⟩,⟨⟨Z765,Z5810,Z765,Z765⟩,⟨(R (R Z1971 u101 101) u118 118),(R Z7527 u119 119),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,Z3264,Z4615⟩,⟨⟨Z1138,(R (R Z6320 u37 37) u101 101),Z1138,Z1138⟩,(R u99 Z2217 99),Z3489,Z4924⟩⟩,⟨⟨⟨Z299,Z5255,Z299,Z299⟩,⟨(R u96 Z1451 96),Z6932,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2479 112),Z3823⟩,⟨⟨Z621,Z5548,Z621,Z621⟩,⟨(R u96 Z1654 96),Z7310,(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3005,Z4239⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z5998 u37 37) u101 101),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2050 48),(R (R (R Z7605 u37 37) u83 83) u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3324,Z4727⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z6526 u123 123),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u112 Z2274 112),Z3525,Z4971⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18767 ok18767)
