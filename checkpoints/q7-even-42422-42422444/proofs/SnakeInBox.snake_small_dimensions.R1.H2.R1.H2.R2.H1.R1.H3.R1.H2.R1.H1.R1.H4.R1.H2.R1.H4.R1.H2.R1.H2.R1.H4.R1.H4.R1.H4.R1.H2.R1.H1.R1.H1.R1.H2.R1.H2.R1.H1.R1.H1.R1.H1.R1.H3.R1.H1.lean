import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s40993 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293453) (lf 8781541969884674048014) (lf 90117)) (node (lf 128105521160357) (lf 927848737836482614) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 9150404802561591132190) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827037) (lf 10805673996) (lf 1827037) (lf 1827037))) (node (node (lf 918828892453732493) (lf 3391797) (lf 16509747226) (lf 918828892453732493)) (node (lf 3288702993) (lf 819734305474789392) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491791) (lf 918826691416653864) (lf 131406606491791) (lf 131406606491791)) (node (lf 1135037413930401964) (lf 1157562554328760358) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 47832447000599) (lf 3260771) (lf 8781695121958818873412) (lf 47832447000599)) (node (lf 135801968320663) (lf 783709906502271000) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443482325) (lf 900818889976905780) (lf 16443482325) (lf 16443482325)) (node (lf 139104933028053) (lf 7748263089678137262088) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 105014031999119) (lf 963849490866397200) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 8043555121041219354652) (lf 12819292335) (lf 12819292335)) (node (lf 52232909905947) (lf 9150666036628746534988) (lf 52232909905947) (lf 52232909905947)) (node (lf 2072701) (lf 7305649320498383061004) (lf 2072701) (lf 2072701)))) (node (node (node (lf 22541666164741) (lf 3326231) (lf 8781695092272004923406) (lf 22541666164741)) (node (lf 163831125229578) (lf 1117004865827602499) (lf 163831125229578) (lf 163831125229578)) (node (lf 128107132035271) (lf 9150485867354883948574) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990891) (lf 1157555955648282638) (lf 1990891) (lf 1990891))) (node (node (lf 113809185431691) (lf 3342661) (lf 8560181053094384680996) (lf 113809185431691)) (node (lf 16308953269) (lf 8043483061248158040088) (lf 16308953269) (lf 16308953269)) (node (lf 5436416017) (lf 783720901618548780) (lf 5436416017) (lf 5436416017)) (node (lf 131957436268718) (lf 1062958374515998790) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 48929945346057) (lf 3408241) (lf 8707908146763358076998) (lf 48929945346057)) (node (lf 12416622745) (lf 7379535382582227583000) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748167) (lf 954863185017077814) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684412239320891446) (lf 7231862342004387381256) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1319057) (lf 711654507528044572) (lf 1319057) (lf 1319057)) (node (lf 1564857) (lf 9150422815860589019164) (lf 1564857) (lf 1564857)) (node (lf 6241869901) (lf 1117009264277127252) (lf 6241869901) (lf 6241869901)) (node (lf 139104664527069) (lf 9076680866765797359628) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1138699) (lf 3490077) (lf 8707745990788493377558) (lf 1138699)) (node (lf 130304812884109) (lf 1080981571400237142) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 1116979577463177246) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835670185) (lf 270362) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 44531361898509) (lf 3490125) (lf 9076870031144286797860) (lf 44531361898509)) (node (lf 12685058213) (lf 711652312464211992) (lf 12685058213) (lf 12685058213)) (node (lf 1522266157712302146) (lf 7600896323561772761134) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 132507192074449) (lf 17248977012) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 32437673615371) (lf 3424633) (lf 134156391448686) (lf 32437673615371)) (node (lf 4094124077) (lf 9298086838244058185752) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061571270) (lf 927843786276061242) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077785) (lf 115457848393736) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 30239724216359) (lf 981871586225709086) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 1080949680932519964) (lf 565315) (lf 565315)) (node (lf 16980353229) (lf 141296773898254) (lf 16980353229) (lf 16980353229)) (node (lf 1056895) (lf 137448349712396) (lf 1056895) (lf 1056895)))) (node (node (node (lf 81000834017446539126980612) (lf 3408169) (lf 11006148634) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 7895891089861657165840) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472097415308) (lf 8043600163634562908200) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1639378441600868428) (lf 11006148641) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 7674566190327676371080) (lf 3391835) (lf 134151559610406) (lf 7674566190327676371080)) (node (lf 65425170161687) (lf 6420241640352802766872) (lf 65425170161687) (lf 65425170161687)) (node (lf 12544200349672429731908) (lf 954858786970566702) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16846315731) (lf 1126027460996972648) (lf 16846315731) (lf 16846315731))) (node (node (lf 14832345229) (lf 3539325) (lf 14832345229) (lf 14832345229)) (node (lf 12684992669) (lf 6862900449926877265948) (lf 12684992669) (lf 12684992669)) (node (lf 8120901657) (lf 9150548940839411433544) (lf 8120901657) (lf 8120901657)) (node (lf 68727731871803) (lf 8559928838321111941132) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 57727112224777) (lf 1134999473396146216) (lf 57727112224777) (lf 57727112224777)) (node (lf 116561655931074) (lf 7379472335485979164702) (lf 116561655931074) (lf 116561655931074)) (node (lf 14967070879) (lf 17248092168) (lf 14967070879) (lf 14967070879)) (node (lf 3318163) (lf 891790796242763790) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597579) (lf 3293455) (lf 127552879132686) (lf 1597579)) (node (lf 6789194545579406164104) (lf 981886979388497978) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933166964745) (lf 7600896314765679738910) (lf 48933166964745) (lf 48933166964745)) (node (lf 1826977) (lf 1157554856002420748) (lf 1826977) (lf 1826977))) (node (node (lf 43433863553039) (lf 3350935) (lf 1071984262045827098) (lf 43433863553039)) (node (lf 7583703057) (lf 918813497277120528) (lf 7583703057) (lf 7583703057)) (node (lf 1071978771065200782) (lf 8043744278822639026216) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 69826572574767) (lf 13154394180) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1252047979033067543) (lf 3211625) (lf 9076861041537218084932) (lf 1252047979033067543)) (node (lf 3825655833) (lf 7896017195049270280216) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254355) (lf 963869284760207412) (lf 65426915254355) (lf 65426915254355)) (node (lf 1135043461982863572) (lf 5534662808028219293704) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 999887088878010510) (lf 1116971880478695440) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 516157) (lf 8043564128240474112028) (lf 516157) (lf 516157)) (node (lf 12765570287955625000986) (lf 1117004866230616140) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 68727732019261) (lf 8781388846397831544844) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 40134926082057) (lf 3473689) (lf 7231862349700968775702) (lf 40134926082057)) (node (lf 3020201997) (lf 963883583041880142) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035269) (lf 7896134291938117009438) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 10805755926) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3260743) (lf 9076689887159191650340) (lf 96217938911371)) (node (lf 133053390700724) (lf 6641539518842936737816) (lf 133053390700724) (lf 133053390700724)) (node (lf 16174948559) (lf 918828890439909420) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 14093533217) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028833030774792) (lf 3506545) (lf 129756465823826) (lf 10330573028833030774792)) (node (lf 16711622809) (lf 7600959361861928157208) (lf 16711622809) (lf 16711622809)) (node (lf 119311441649815) (lf 9298140897932261146678) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775308983) (lf 9224110701968642834440) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 29139809902597) (lf 981870486714081308) (lf 29139809902597) (lf 29139809902597)) (node (lf 1548473) (lf 900805695837372444) (lf 1548473) (lf 1548473)) (node (lf 8389369941) (lf 1117010363788755030) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 8560181039900245147660) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 122891) (lf 3178789) (lf 8560181045397803286550) (lf 122891)) (node (lf 1062952877965025420) (lf 1135026961187029059) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12249124497688531337228) (lf 6715398561528040243240) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136355079848104) (lf 115459526115354) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 44531361882121) (lf 3490127) (lf 7748515307749944885286) (lf 44531361882121)) (node (lf 16443154597) (lf 6715371531134182948888) (lf 16443154597) (lf 16443154597)) (node (lf 133605361377491) (lf 7600959373956556062766) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445818464107210014928) (lf 16778535034) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10404224882845128286218) (lf 3539321) (lf 137455463252086) (lf 10404224882845128286218)) (node (lf 4094074909) (lf 8043744270026546003992) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061472918) (lf 9150566947541339553850) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950812216) (lf 134149546344456) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 161631833538599) (lf 1134993975838007326) (lf 161631833538599) (lf 161631833538599)) (node (lf 1630403) (lf 6420223629252828135454) (lf 1630403) (lf 1630403)) (node (lf 6376087639) (lf 141303082745889) (lf 6376087639) (lf 6376087639)) (node (lf 2105597) (lf 9076743917160580661260) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112709673787531) (lf 3522857) (lf 11140382746) (lf 112709673787531)) (node (lf 131403384938639) (lf 702640715162943504) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104501263) (lf 7600896320263237877800) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057873101) (lf 1157552658589745188) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12147990681) (lf 3539291) (lf 8781695105466144456742) (lf 12147990681)) (node (lf 12416639143) (lf 6641611576436974796824) (lf 12416639143) (lf 12416639143)) (node (lf 14564368595) (lf 9298140893534214635566) (lf 14564368595) (lf 14564368595)) (node (lf 68727597867093) (lf 1157562559026380908) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 17044242358287) (lf 3441023) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341815) (lf 7822131141761518780444) (lf 4228341815) (lf 4228341815)) (node (lf 14564384921) (lf 981894678385999944) (lf 14564384921) (lf 14564384921)) (node (lf 139105067229371) (lf 82472767504396) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 97318121824421) (lf 819750794189783086) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027664488512367419458) (lf 6862972508620426952734) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1004422578034032798) (lf 1071945231127920648) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3449251) (lf 7231862345302922264590) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 4630585349) (lf 3457297) (lf 135249460641806) (lf 4630585349)) (node (lf 8560118009301034123400) (lf 102263037648954) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259970569) (lf 8855274911780210950174) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810593) (lf 1157515273717448718) (lf 1810593) (lf 1810593))) (node (node (lf 43433863667727) (lf 3473729) (lf 7305793448880598712356) (lf 43433863667727)) (node (lf 16174686383) (lf 1116971880881782800) (lf 16174686383) (lf 16174686383)) (node (lf 5436465229) (lf 9150666016837537234984) (lf 5436465229) (lf 5436465229)) (node (lf 1648386740367253550) (lf 1157554859760517188) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 118209782161559) (lf 3342697) (lf 127556637229126) (lf 118209782161559)) (node (lf 3825541145) (lf 7600878297068635340824) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907539) (lf 7379535399074901999670) (lf 65427317907539) (lf 65427317907539)) (node (lf 1135043461982617780) (lf 9076437670186895654920) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1318945) (lf 878288798956634136) (lf 1318945) (lf 1318945)) (node (lf 499761) (lf 8043600157037493141532) (lf 499761) (lf 499761)) (node (lf 1126021967399051474) (lf 9150666037728258162766) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 114852675792889672658419804) (lf 91268860657676) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 110511187435657) (lf 3244315) (lf 9076536757075279380502) (lf 110511187435657)) (node (lf 59926403915789) (lf 1135020364117164099) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 8043744273325080887326) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 1157559254720086038) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 783713206245908618) (lf 3424585) (lf 129753378816036) (lf 783713206245908618)) (node (lf 1482805) (lf 7526983234382605828120) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1080958477025542188) (lf 14027432081) (lf 14027432081)) (node (lf 62129722695729) (lf 15570108449) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14563877001) (lf 3309941) (lf 137453047332946) (lf 14563877001)) (node (lf 4228341787) (lf 900803496814116888) (lf 4228341787) (lf 4228341787)) (node (lf 122609976631447) (lf 1135007170112225334) (lf 122609976631447) (lf 122609976631447)) (node (lf 1117028513516011702) (lf 7305793433487435923464) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1315079681447600132) (lf 819741998096760862) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1515697) (lf 8043735265026314502172) (lf 1515697) (lf 1515697)) (node (lf 8389369885) (lf 1080983765792981082) (lf 8389369885) (lf 8389369885)) (node (lf 69826975227999) (lf 9076689873965052117004) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1155085) (lf 3309861) (lf 130851950936086) (lf 1155085)) (node (lf 3154436111) (lf 131949851967555) (lf 3154436111) (lf 3154436111)) (node (lf 114912724033677) (lf 6715425583125804515368) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846266603) (lf 130852689133594) (lf 16846266603) (lf 16846266603))) (node (node (lf 82209907429036952849055752) (lf 3277139) (lf 8560181054193896308774) (lf 82209907429036952849055752)) (node (lf 12685058213) (lf 7600815246673852039192) (lf 12685058213) (lf 12685058213)) (node (lf 1089990970819895490) (lf 8855337970971087274030) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 9445818463007429755056) (lf 1126015366369067090) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 33537051025421) (lf 3277179) (lf 9224480052113669275756) (lf 33537051025421)) (node (lf 8389107741) (lf 1080947481909264408) (lf 8389107741) (lf 8389107741)) (node (lf 5973401673) (lf 1080966173606936634) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812360920) (lf 8781596009781667708936) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11678318759) (lf 900812289283219496) (lf 11678318759) (lf 11678318759)) (node (lf 46734143692805) (lf 7379454321087469649950) (lf 46734143692805) (lf 46734143692805)) (node (lf 6376054863) (lf 1157502079175065608) (lf 6376054863) (lf 6376054863)) (node (lf 3187075) (lf 9003083041655174840332) (lf 3187075) (lf 3187075)))) (node (node (node (lf 95118293082253) (lf 3260715) (lf 1107993268392067098) (lf 95118293082253)) (node (lf 1071953480082833550) (lf 6715371526736136437776) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12322848423588720590862) (lf 7822320299542938452008) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 130307900154029) (lf 1157562554194542628) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12080873624) (lf 3440993) (lf 127556503011396) (lf 12080873624)) (node (lf 12819292327) (lf 7527055291976643887128) (lf 12819292327) (lf 12819292327)) (node (lf 134704470319301) (lf 1080959576537169966) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675407239156768852) (lf 1157562559563251828) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 52228882915343) (lf 684626312694005776) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309023) (lf 9150296715071022415900) (lf 4228309023) (lf 4228309023)) (node (lf 16711885001) (lf 9298276015816687157320) (lf 16711885001) (lf 16711885001)) (node (lf 138005018534075) (lf 738667307118837772) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 97318121824393) (lf 963877534318641198) (lf 97318121824393) (lf 97318121824393)) (node (lf 118211393167559) (lf 8043564129339985739806) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 1157560353292206088) (lf 761945) (lf 761945)) (node (lf 3383707) (lf 8560027918612425900046) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1122313) (lf 3211543) (lf 8781596013080202592270) (lf 1122313)) (node (lf 1342104577880981514) (lf 1135017065582231619) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 114912455614661) (lf 7527172388865490616350) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105553) (lf 17248141326) (lf 2105553) (lf 2105553))) (node (node (lf 81605370723245044590043146) (lf 3178821) (lf 9076680879959936892964) (lf 81605370723245044590043146)) (node (lf 11879653521) (lf 6420169582758764707864) (lf 11879653521) (lf 11879653521)) (node (lf 5436448841) (lf 1116985075021316136) (lf 5436448841) (lf 5436448841)) (node (lf 132507192090799) (lf 1157562556342026308) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117659959230615) (lf 3244399) (lf 135253218738246) (lf 117659959230615)) (node (lf 12416639145) (lf 8855256894083166552088) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003799) (lf 9150485880549023481910) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440148023) (lf 7748308125674411048968) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270353) (lf 878301993096364056) (lf 270353) (lf 270353)) (node (lf 401441) (lf 7600896313666168111132) (lf 401441) (lf 401441)) (node (lf 137453719216338) (lf 963886876946251860) (lf 137453719216338) (lf 137453719216338)) (node (lf 114852675792886373586534460) (lf 7748515293456293724172) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 109961364504713) (lf 3375389) (lf 7748380190965030502422) (lf 109961364504713)) (node (lf 130304007577741) (lf 1117009263874179139) (lf 130304007577741) (lf 130304007577741)) (node (lf 7969930299079227113608) (lf 9150566932148176764958) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621361843598065704) (lf 141298250317850) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 927837191354310794) (lf 3375437) (lf 137449960325156) (lf 927837191354310794)) (node (lf 1387172460931514421) (lf 8043492068447412797464) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1728595) (lf 810743598894448686) (lf 1728595) (lf 1728595)) (node (lf 111225898279994892218925104) (lf 15839010924) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50029859676187) (lf 3277175) (lf 135255500439656) (lf 50029859676187)) (node (lf 16845889723) (lf 7896134288639582126104) (lf 16845889723) (lf 16845889723)) (node (lf 135804653068487) (lf 918836587021303866) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440393833) (lf 9076680864566774104072) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11544101029) (lf 900827138461597726) (lf 11544101029) (lf 11544101029)) (node (lf 2105521) (lf 8855419025868775440412) (lf 2105521) (lf 2105521)) (node (lf 14832853149) (lf 1117024657439916144) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711704186634616894) (lf 129751768203276) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 42333143965709) (lf 3227943) (lf 8560235088593331830806) (lf 42333143965709)) (node (lf 7449468943) (lf 136352529105016) (lf 7449468943) (lf 7449468943)) (node (lf 1062970472298815684) (lf 7379517376979811090472) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68727060930637) (lf 1157516374705487908) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 97316510998665) (lf 3424597) (lf 115459861659686) (lf 97316510998665)) (node (lf 1499191) (lf 8855193843688383250456) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 8855364992568851546158) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007283) (lf 1157555961688080488) (lf 2007283) (lf 2007283))) (node (node (lf 10478164998020239958042) (lf 3416479) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16980091067) (lf 6346391615862070296604) (lf 16980091067) (lf 16980091067)) (node (lf 8120901717) (lf 8855365006862502707272) (lf 8120901717) (lf 8120901717)) (node (lf 9445854496202495295672) (lf 8781695088973470040072) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 26940786663461) (lf 963862685005930536) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953868503918561476612) (lf 8043537107742221467678) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6375989279) (lf 1157516372826439688) (lf 6375989279) (lf 6375989279)) (node (lf 3252619) (lf 7748308128972945932302) (lf 3252619) (lf 3252619)))) (node (node (node (lf 774704907479523466) (lf 3440941) (lf 15570108442) (lf 774704907479523466)) (node (lf 3288719405) (lf 774698309201002512) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967695) (lf 9298059825442386935848) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127393965) (lf 1157552658723962918) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 116560313417880) (lf 3539297) (lf 135253084520516) (lf 116560313417880)) (node (lf 16577388711) (lf 8043564126041450856472) (lf 16577388711) (lf 16577388711)) (node (lf 14564368581) (lf 819754096684089396) (lf 14564368581) (lf 14564368581)) (node (lf 139104933028083) (lf 6051162634893771505672) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 52231030431767) (lf 900799095143686160) (lf 52231030431767) (lf 52231030431767)) (node (lf 8523341855) (lf 6862945485923151052828) (lf 8523341855) (lf 8523341855)) (node (lf 67626206978131) (lf 954875279644983372) (lf 67626206978131) (lf 67626206978131)) (node (lf 1135045111048782010) (lf 945832893064888332) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 128104447402121) (lf 95665967882286) (lf 128104447402121) (lf 128104447402121)) (node (lf 117661570228418) (lf 8043591150937750011934) (lf 117661570228418) (lf 117661570228418)) (node (lf 1056857) (lf 1157507577001721868) (lf 1056857) (lf 1056857)) (node (lf 3293449) (lf 107761669537806) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 548869) (lf 3162383) (lf 9076689875064563744782) (lf 548869)) (node (lf 128104447385737) (lf 963877534855512118) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 819742002056183838) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827033) (lf 17248124940) (lf 1827033) (lf 1827033))) (node (node (lf 1171471) (lf 3424565) (lf 16778215450) (lf 1171471)) (node (lf 7583703085) (lf 8043618164838932889616) (lf 7583703085) (lf 7583703085)) (node (lf 1071978771065200838) (lf 9150512894450206359592) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1135039063399170220) (lf 1157533969039278148) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 47832447049751) (lf 3309923) (lf 9076843027138708570180) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 6715425574329711493144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443416773) (lf 918833288486420532) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028021) (lf 8707493781512778776584) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 122606218043535) (lf 963877532305375248) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 9297933718055750565916) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195803) (lf 9298239989218691383372) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084845) (lf 90169349013516) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 22541666230281) (lf 3375385) (lf 9224480000436622770190) (lf 22541666230281)) (node (lf 1417261) (lf 1135019264605519939) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 9298059819944828796958) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925315) (lf 1157559254183215118) (lf 1925315) (lf 1925315))) (node (node (lf 96217938927759) (lf 3162439) (lf 8707755005684329529380) (lf 96217938927759)) (node (lf 16308986037) (lf 6198817661073102192664) (lf 16308986037) (lf 16308986037)) (node (lf 7583965201) (lf 819749698637578284) (lf 7583965201) (lf 7583965201)) (node (lf 1080995317913600174) (lf 1157554859894734918) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10330428900450345598984) (lf 3441009) (lf 8781695123058330501190) (lf 10330428900450345598984)) (node (lf 16711622837) (lf 7600896311467144855576) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415315) (lf 8855401025763917086774) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684415537855774774) (lf 90169080578056) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1351717) (lf 878288799225069596) (lf 1351717) (lf 1351717)) (node (lf 1564849) (lf 9297996768450533867548) (lf 1564849) (lf 1564849)) (node (lf 8389369947) (lf 1135023662786642004) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131228) (lf 9224254819355742208012) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1812045835) (lf 3359007) (lf 9076680872263355498518) (lf 1812045835)) (node (lf 846773498580074636) (lf 117660831432790) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59929625468941) (lf 1134993975972691998) (lf 59929625468941) (lf 59929625468941)) (node (lf 136355549880520) (lf 1318938) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 26939175854089) (lf 3359055) (lf 9224471005331995918372) (lf 26939175854089)) (node (lf 1548469) (lf 6346436649659320827928) (lf 1548469) (lf 1548469)) (node (lf 1522266157846519874) (lf 8043618181331607306286) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 132507192074417) (lf 16510099574) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50029859659787) (lf 3449251) (lf 135255903092846) (lf 50029859659787)) (node (lf 4094124061) (lf 927825094578389016) (lf 4094124061) (lf 4094124061)) (node (lf 8191327264458147414166) (lf 8043735281518988918842) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077753) (lf 127552476479496) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1324087980348211239) (lf 981891931754414110) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 581699) (lf 1116978477951549468) (lf 581699) (lf 581699)) (node (lf 14832738461) (lf 10805583898) (lf 14832738461) (lf 14832738461)) (node (lf 1056893) (lf 8560235083095773691916) (lf 1056893) (lf 1056893)))) (node (node (node (lf 81000834017453136196747268) (lf 3424553) (lf 945846087204503578) (lf 81000834017453136196747268)) (node (lf 131403519221903) (lf 5829873768000938803216) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 9150404808059149271080) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639378441600868396) (lf 11007172644) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 7674638256168252850316) (lf 3440987) (lf 135251071254566) (lf 7674638256168252850316)) (node (lf 65424633159703) (lf 7379472332187444281368) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262711230546) (lf 9150548926545760272430) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2056435) (lf 1157562558757945448) (lf 2056435) (lf 2056435))) (node (node (lf 14832607389) (lf 3359103) (lf 14832607389) (lf 14832607389)) (node (lf 16980091053) (lf 7379409283991684235292) (lf 16980091053) (lf 16980091053)) (node (lf 14564384981) (lf 963880279876485192) (lf 14564384981) (lf 14564384981)) (node (lf 69827243499579) (lf 6051207673089068548108) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 89462576903014139050622984) (lf 878297596391964716) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 116561924366530) (lf 7895981169550786134046) (lf 116561924366530) (lf 116561924366530)) (node (lf 14967038159) (lf 1157540562082611208) (lf 14967038159) (lf 14967038159)) (node (lf 3326211) (lf 9529671694) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1589386) (lf 3375377) (lf 129751902421006) (lf 1589386)) (node (lf 8560118009301034123428) (lf 981891933633462330) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259986953) (lf 7822257243650597011486) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810649) (lf 1098966829160628236) (lf 1810649) (lf 1810649))) (node (node (lf 25840603750411) (lf 3375425) (lf 7231871364596804927524) (lf 25840603750411)) (node (lf 11879702701) (lf 927820696531877904) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125265038) (lf 9150548923247225389096) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856700463) (lf 17248583748) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1252047979033116695) (lf 3228009) (lf 9224434994127162933316) (lf 1252047979033116695)) (node (lf 8120639543) (lf 6863008534118911098904) (lf 8120639543) (lf 8120639543)) (node (lf 48934106587159) (lf 1080962875072053300) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135043461982863540) (lf 6051171642093026263048) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 999903581619609750) (lf 1134986279256612880) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 516153) (lf 6862999529118679597084) (lf 516153) (lf 516153)) (node (lf 12765696389844770185242) (lf 1135019264740130892) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 68727329366109) (lf 9002749775282748817420) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 9740205152083120300036) (lf 3490073) (lf 7305649325995941199894) (lf 9740205152083120300036)) (node (lf 7315234853) (lf 1080977167783411779) (lf 7315234853) (lf 7315234853)) (node (lf 114912455598217) (lf 8043708244528061857822) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 17248206870) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113810124955787) (lf 3293511) (lf 9224263839749136498724) (lf 113810124955787)) (node (lf 16241836212) (lf 6715326495137909162008) (lf 16241836212) (lf 16241836212)) (node (lf 14027448465) (lf 8855364991469339918380) (lf 14027448465) (lf 14027448465)) (node (lf 62129856946281) (lf 14094180434) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893321) (lf 3539313) (lf 130855977467986) (lf 10268893321)) (node (lf 1531963) (lf 8043681219631762702360) (lf 1531963) (lf 1531963)) (node (lf 135804250415255) (lf 981884782781349942) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805995245751) (lf 91268592222216) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1315079681447624741) (lf 981891931620196380) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548465) (lf 8043699236229295472668) (lf 1548465) (lf 1548465)) (node (lf 6241820701) (lf 1135024762298269782) (lf 6241820701) (lf 6241820701)) (node (lf 9445872510601273245884) (lf 8707754992490189996044) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 221195) (lf 3195173) (lf 115458787917846) (lf 221195)) (node (lf 1062952877763625100) (lf 119855223881795) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12249124504285802504204) (lf 7600842277067709333544) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1117024664621220008) (lf 115457378631706) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 82208726765350394861289480) (lf 3162451) (lf 8781532975879558823974) (lf 82208726765350394861289480)) (node (lf 2007221) (lf 6862945483724127797272) (lf 2007221) (lf 2007221)) (node (lf 8929206034056162730178) (lf 7822320302841473335342) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9445818464107210014896) (lf 17249026170) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10404368998033204142090) (lf 3187075) (lf 8781695129655400267858) (lf 10404368998033204142090)) (node (lf 8389107765) (lf 8855401009271242670104) (lf 8389107765) (lf 8389107765)) (node (lf 9076798001593970114710) (lf 9298140900131284402234) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445145505848) (lf 135249057988616) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 100617059377319) (lf 86869874860062) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 6641584558137745408030) (lf 1728707) (lf 1728707)) (node (lf 6376087631) (lf 141303619682337) (lf 6376087631) (lf 6376087631)) (node (lf 2105593) (lf 9224317869750525509644) (lf 2105593) (lf 2105593)))) (node (node (node (lf 95118293049483) (lf 3162411) (lf 13153894426) (lf 95118293049483)) (node (lf 131404458745999) (lf 6862900443329807499280) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197523471) (lf 8043618178033072422952) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057873069) (lf 1157554857613033508) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295474329) (lf 3318163) (lf 108864805060676) (lf 14295474329)) (node (lf 12416639127) (lf 6715398552731947221016) (lf 12416639127) (lf 12416639127)) (node (lf 121510330785989) (lf 981880384734838830) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867061) (lf 1157559260625666158) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 34636696870935) (lf 3473791) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341791) (lf 7895918118056491204636) (lf 4228341791) (lf 4228341791)) (node (lf 14564368585) (lf 9150666034429723279432) (lf 14564368585) (lf 14564368585)) (node (lf 139105067163867) (lf 7748308127873434304524) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 101716168335525) (lf 900827139535339566) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468216364308684866) (lf 7379481342685233922078) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 778333) (lf 1098966828892192776) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 7305649321597894688782) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 2483134469) (lf 3490065) (lf 137448483930126) (lf 2483134469)) (node (lf 8560118009301034107016) (lf 954873077803057219) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485877828) (lf 9150422816960100646942) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1777873) (lf 1157516373229092878) (lf 1777873) (lf 1777873))) (node (node (lf 9961448981879765196810) (lf 3506497) (lf 107763145932836) (lf 9961448981879765196810)) (node (lf 11879686313) (lf 1134986279391297552) (lf 11879686313) (lf 11879686313)) (node (lf 5436465225) (lf 9298239969427482083368) (lf 5436465225) (lf 5436465225)) (node (lf 1648379043718479918) (lf 1157559257807093828) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 118209782210711) (lf 3178861) (lf 129755660517446) (lf 118209782210711)) (node (lf 8120639529) (lf 7822239225953552613400) (lf 8120639529) (lf 8120639529)) (node (lf 52232641470487) (lf 8043618185729653817398) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023543) (lf 6051207670890045292552) (lf 2023543) (lf 2023543))) (node (node (lf 270367) (lf 878294296514854936) (lf 270367) (lf 270367)) (node (lf 1056829) (lf 819740902544556060) (lf 1056829) (lf 1056829)) (node (lf 122060556427474) (lf 1080977168723214414) (lf 122060556427474) (lf 122060556427474)) (node (lf 114852675792889672658419772) (lf 8781397853597086302220) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 110512261177481) (lf 3277083) (lf 9224110709665224228886) (lf 110512261177481)) (node (lf 90673421238059478307602444) (lf 113258154016835) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035209) (lf 8855401012569777553438) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361844068098120) (lf 1157560354231730198) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 927828394321764490) (lf 3457353) (lf 130852890460196) (lf 927828394321764490)) (node (lf 64325524299813) (lf 7600770210677578252312) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948553) (lf 9298276000423524368428) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279995991999184944) (lf 15570575464) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7969822190145161576584) (lf 3162487) (lf 129757942218856) (lf 7969822190145161576584)) (node (lf 8254873627) (lf 7600977376260437671960) (lf 8254873627) (lf 8254873627)) (node (lf 135804116164807) (lf 7896107285733515526202) (lf 135804116164807) (lf 135804116164807)) (node (lf 136356019486902) (lf 107761266884616) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 99517413531813) (lf 837756396606275614) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515681) (lf 954848891365916700) (lf 1515681) (lf 1515681)) (node (lf 14832853205) (lf 9298276025712291807322) (lf 14832853205) (lf 14832853205)) (node (lf 69826975227967) (lf 9224263826554996965388) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 15944059559941) (lf 3326245) (lf 134150485868566) (lf 15944059559941)) (node (lf 7449468967) (lf 131954482593904) (lf 7449468967) (lf 7449468967)) (node (lf 130306960629957) (lf 7379508369780556333096) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846282987) (lf 141303216979994) (lf 16846282987) (lf 16846282987))) (node (node (lf 79724190736521) (lf 3293523) (lf 8707755006783841157158) (lf 79724190736521)) (node (lf 134702859460773) (lf 7822176175558769311768) (lf 134702859460773) (lf 134702859460773)) (node (lf 1089990970954113218) (lf 9150485876150976970798) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 1157562557281550418) (lf 16577896691) (lf 16577896691))) (node (node (lf 51129237069837) (lf 3342715) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107381) (lf 1116976278928293912) (lf 12685107381) (lf 12685107381)) (node (lf 8120901719) (lf 9298276008120105762874) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302812360888) (lf 9002956938666584981512) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12215189671) (lf 900827139132686376) (lf 12215189671) (lf 12215189671)) (node (lf 11953868503918762827842) (lf 7527028273677414498334) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 8523604055) (lf 1157503178686709768) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 9076870017950147264524) (lf 3195139) (lf 3195139)))) (node (node (node (lf 112710479126669) (lf 3309867) (lf 13288128538) (lf 112710479126669)) (node (lf 1071961176731410574) (lf 8855193839290336739344) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12322920488879407095822) (lf 7896107275837910876200) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 139104396091597) (lf 1157532867514368038) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14228357272) (lf 3473761) (lf 129755526299716) (lf 14228357272)) (node (lf 12819292311) (lf 7600842268271616311320) (lf 12819292311) (lf 12819292311)) (node (lf 14295916741) (lf 1116988373556199470) (lf 14295916741) (lf 14295916741)) (node (lf 1675407239156768820) (lf 1126035157578367094) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 52231030431771) (lf 711647910458277904) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341879) (lf 9297870667660967264284) (lf 8523341879) (lf 8523341879)) (node (lf 14564270233) (lf 1117002667207360584) (lf 14564270233) (lf 14564270233)) (node (lf 138004481663163) (lf 882782497342177292) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 128104984289447) (lf 1080959575597277230) (lf 128104984289447) (lf 128104984289447)) (node (lf 963883583378350274) (lf 6862999530218191224862) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 761937) (lf 1125988426656464904) (lf 761937) (lf 761937)) (node (lf 3178761) (lf 9076536752677232869390) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 13745036271621) (lf 3227927) (lf 9002956941965119864846) (lf 13745036271621)) (node (lf 163831125229612) (lf 109959619084355) (lf 163831125229612) (lf 163831125229612)) (node (lf 119310502125765) (lf 7822320294045380313118) (lf 119310502125765) (lf 119310502125765)) (node (lf 1712289) (lf 1157540562485264398) (lf 1712289) (lf 1712289))) (node (node (lf 9961593105864873598986) (lf 3195205) (lf 9224254832549881741348) (lf 9961593105864873598986)) (node (lf 16174686377) (lf 6862891440528599253016) (lf 16174686377) (lf 16174686377)) (node (lf 7583965261) (lf 1134999473530830888) (lf 7583965261) (lf 7583965261)) (node (lf 132507191861423) (lf 13288874054) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 963870386419859607) (lf 3285391) (lf 137452242026566) (lf 963870386419859607)) (node (lf 12416639129) (lf 9150404799263056248856) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907479) (lf 900819989488533558) (lf 65427317907479) (lf 65427317907479)) (node (lf 69826975031351) (lf 882780298318921736) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1319071) (lf 927848735823216664) (lf 1319071) (lf 1319071)) (node (lf 1056817) (lf 7822257242551085383708) (lf 1056817) (lf 1056817)) (node (lf 137453853434066) (lf 981901275455766612) (lf 137453853434066) (lf 137453853434066)) (node (lf 139105067245805) (lf 8560172032700990390284) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 109962438246537) (lf 3391773) (lf 9076545764274534137878) (lf 109962438246537)) (node (lf 103915460010125) (lf 1135023662652096579) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262142083443769480) (lf 9298140884738121613342) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 91270269943834) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1187857) (lf 3391821) (lf 8707809048879858073636) (lf 1187857)) (node (lf 11363716799950966136868) (lf 8855148807692109463576) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 50033618231379) (lf 7600878309163263246382) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192107241) (lf 17248911468) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 32437539397643) (lf 3309943) (lf 137454523727976) (lf 32437539397643)) (node (lf 137451705696443) (lf 8043708241229526974488) (lf 137451705696443) (lf 137451705696443)) (node (lf 122609976533143) (lf 8043708259921224646714) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440393817) (lf 108860778528776) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12080971941) (lf 927828389891956766) (lf 12080971941) (lf 12080971941)) (node (lf 2105505) (lf 9150566931048665137180) (lf 2105505) (lf 2105505)) (node (lf 14832804045) (lf 1135039055949430896) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186097745982) (lf 130851279847436) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 42334217707533) (lf 3260711) (lf 9076743922658138800150) (lf 42334217707533)) (node (lf 61026049777679) (lf 138546921832515) (lf 61026049777679) (lf 61026049777679)) (node (lf 990906280989720716) (lf 7600878305864728363048) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727060930605) (lf 882795697723179044) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697043081) (lf 3539285) (lf 127554489745446) (lf 114908697043081)) (node (lf 65424767508519) (lf 9150341748868272947224) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327672045651) (lf 9150512897748741242926) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846348531) (lf 1157559260223012968) (lf 16846348531) (lf 16846348531))) (node (node (lf 85837127663781805736280076) (lf 3441021) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 6420178592157042720796) (lf 12685058221) (lf 12685058221)) (node (lf 5973385241) (lf 927851482857455688) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 9224434961141814099976) (lf 2056315) (lf 2056315))) (node (node (lf 22542605918217) (lf 981877083783847976) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 9150341752166807830558) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 1157532865501102088) (lf 8523603999) (lf 8523603999)) (node (lf 3260675) (lf 8781325797102559870990) (lf 3260675) (lf 3260675)))) (node (node (node (lf 918820095555379338) (lf 3457325) (lf 15838576666) (lf 918820095555379338)) (node (lf 3288719377) (lf 6715398548333900709904) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491847) (lf 900812292907139112) (lf 131406606491847) (lf 131406606491847)) (node (lf 1135039063399416012) (lf 1157554857747251238) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1237015) (lf 3162467) (lf 137452107808836) (lf 1237015)) (node (lf 16577388695) (lf 8855220865286147522584) (lf 16577388695) (lf 16577388695)) (node (lf 16443449557) (lf 8043618184630142189620) (lf 16443449557) (lf 16443449557)) (node (lf 136905641320629) (lf 7231754255613330292744) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 52231030431759) (lf 918813493921603600) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325111) (lf 7379454319987958022172) (lf 12819325111) (lf 12819325111)) (node (lf 51133398278171) (lf 8855419052257054507084) (lf 51133398278171) (lf 51133398278171)) (node (lf 1135045110511911098) (lf 1062926485121351692) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 97318121808009) (lf 1080962874132160564) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 6863008537417445982238) (lf 1646665) (lf 1646665)) (node (lf 729121) (lf 738678858970333196) (lf 729121) (lf 729121)) (node (lf 3326217) (lf 7748515294555805351950) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548875) (lf 3211535) (lf 9224263827654508593166) (lf 548875)) (node (lf 128104984289417) (lf 100064014393398) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729796874311) (lf 7379535385880762466334) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827025) (lf 1157540562351046668) (lf 1827025) (lf 1827025))) (node (node (lf 25840603766799) (lf 3359031) (lf 1044950569250865178) (lf 25840603766799)) (node (lf 3288670225) (lf 8043681215233716191248) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378695822) (lf 927833890671411240) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1957999) (lf 13153894433) (lf 1957999) (lf 1957999))) (node (node (lf 1252030385236410391) (lf 3342691) (lf 9224416979728653418564) (lf 1252030385236410391)) (node (lf 1515577) (lf 7379508360984463310872) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 927840487741177908) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641074869) (lf 8781280757807751200776) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 122608365592719) (lf 981863889644314640) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 774704906270769180) (lf 12819226783) (lf 12819226783)) (node (lf 67626072694811) (lf 1080976069211586636) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084797) (lf 7748371178268217606156) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 40133852274697) (lf 3408153) (lf 738672804676976662) (lf 40133852274697)) (node (lf 7315267629) (lf 112158642372675) (lf 7315267629) (lf 7315267629)) (node (lf 128107668906183) (lf 8043699237328807100446) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990851) (lf 1157560353694859278) (lf 1990851) (lf 1990851))) (node (node (lf 113810124972175) (lf 3211591) (lf 8781541981979301953572) (lf 113810124972175)) (node (lf 16308986039) (lf 6346391613663047041048) (lf 16308986039) (lf 16308986039)) (node (lf 14027448525) (lf 8043618180232095678508) (lf 14027448525) (lf 14027448525)) (node (lf 131957436039342) (lf 1157559257941311558) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 10330573028833030774806) (lf 3457393) (lf 8781713137456840015942) (lf 10330573028833030774806)) (node (lf 12416524441) (lf 7896044216647034552344) (lf 12416524441) (lf 12416524441)) (node (lf 119311441748119) (lf 9150548930943806783542) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775538391) (lf 7748371176069194350600) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 29140078370853) (lf 837755297094647836) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564833) (lf 837755301054070812) (lf 1564833) (lf 1564833)) (node (lf 6241869853) (lf 9150566962934502342742) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345131196) (lf 108861046964236) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 106507) (lf 3408159) (lf 9224254824853300346902) (lf 106507)) (node (lf 1062952877965025444) (lf 1080983764853276739) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12249124504285802504260) (lf 8855211866882985787432) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 136355549880488) (lf 1056794) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 44531361898505) (lf 3408207) (lf 9224480012531250675748) (lf 44531361898505)) (node (lf 16443220149) (lf 6420223625954293252120) (lf 16443220149) (lf 16443220149)) (node (lf 120410953392339) (lf 9297996778346138517550) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507191877809) (lf 17248993398) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738740763) (lf 3473785) (lf 137454926381166) (lf 50031738740763)) (node (lf 8389107771) (lf 7896161310237346398232) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571222) (lf 8043744288718243676218) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528305946681) (lf 129751499767816) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 161631296618535) (lf 1080950779504255006) (lf 161631296618535) (lf 161631296618535)) (node (lf 680003) (lf 1134992876461064220) (lf 680003) (lf 680003)) (node (lf 16980353181) (lf 2105377) (lf 16980353181) (lf 16980353181)) (node (lf 1056889) (lf 8707809035685718540300) (lf 1056889) (lf 1056889)))) (node (node (node (lf 86321394720907) (lf 3457321) (lf 1071946878649925658) (lf 86321394720907)) (node (lf 105015105872015) (lf 6862891436130552741904) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 819747499614322728) (lf 1695823) (lf 1695823)) (node (lf 1639371844329504812) (lf 11006910500) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 7674638256168252850312) (lf 3473755) (lf 137450094542886) (lf 7674638256168252850312)) (node (lf 11437260579666835849238) (lf 7600833261072361553944) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 12544308438262711230532) (lf 963865986225324078) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1990867) (lf 1157559260491448428) (lf 1990867) (lf 1990867))) (node (node (lf 990895282853224588) (lf 3383707) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091037) (lf 7526983236581629083676) (lf 16980091037) (lf 16980091037)) (node (lf 14564384969) (lf 9150566955237920948296) (lf 14564384969) (lf 14564384969)) (node (lf 1702428837122097210) (lf 7231799293808627335180) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 89464347826477860678582280) (lf 1116987273641484332) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630279) (lf 8043555122140730982430) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 1157552656710696968) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 945833992576516110) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 872488965) (lf 3408145) (lf 130851414065166) (lf 872488965)) (node (lf 8560081976655523119240) (lf 1080966172667043898) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120437257) (lf 7896044219945569435678) (lf 44535120437257) (lf 44535120437257)) (node (lf 1810641) (lf 1157559254048997388) (lf 1810641) (lf 1810641))) (node (node (lf 43432789794827) (lf 3408193) (lf 91270471270436) (lf 43432789794827)) (node (lf 11879702697) (lf 954842294296150032) (lf 11879702697) (lf 11879702697)) (node (lf 1071978770998018190) (lf 9298140890235679752232) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 69826438094895) (lf 945863684692525124) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 100615985504407) (lf 3260777) (lf 9076870048736472842308) (lf 100615985504407)) (node (lf 3825639449) (lf 7379517368183718068248) (lf 3825639449) (lf 3825639449)) (node (lf 48934106488855) (lf 1116991672091082804) (lf 48934106488855) (lf 48934106488855)) (node (lf 1117027414004367540) (lf 78074452492296) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 999903581619609742) (lf 79173293465616) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 516145) (lf 8043591149838238384156) (lf 516145) (lf 516145)) (node (lf 138003542139091) (lf 9298140911126400680014) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 9224110704167666089996) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9740205152083657170948) (lf 3522841) (lf 90170020102166) (lf 9740205152083657170948)) (node (lf 7315365933) (lf 1117005965339246659) (lf 7315365933) (lf 7315365933)) (node (lf 128107668906181) (lf 8043735266125826129950) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 1157552657650221078) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198697611) (lf 3342663) (lf 115459727441956) (lf 113811198697611)) (node (lf 16241868980) (lf 6862900447727854010392) (lf 16241868980) (lf 16241868980)) (node (lf 14027432137) (lf 927836089694666796) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946257) (lf 14093918290) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12416393367) (lf 3178869) (lf 134154512400466) (lf 12416393367)) (node (lf 4094124059) (lf 9150485864056349065240) (lf 4094124059) (lf 4094124059)) (node (lf 122609976631495) (lf 1080963974583681078) (lf 122609976631495) (lf 122609976631495)) (node (lf 136356019716310) (lf 7748380183268449107976) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 1315075283132653572) (lf 1080949679992627228) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1548449) (lf 918820094346887196) (lf 1548449) (lf 1548449)) (node (lf 8389369933) (lf 9150666044325327929434) (lf 8389369933) (lf 8389369933)) (node (lf 69827243729007) (lf 8781541968785162420236) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 9597722763) (lf 3227941) (lf 127553416003606) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 1117024657037197379) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 9150368779262130241576) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117024664621220008) (lf 141302814277658) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 82209907429036952849072140) (lf 3195219) (lf 108862791794726) (lf 82209907429036952849072140)) (node (lf 12416622757) (lf 7379454317788934766616) (lf 12416622757) (lf 12416622757)) (node (lf 981902380739748034) (lf 7896107279136445759534) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9445818464107209818288) (lf 1157552661676752978) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10404369013426501148682) (lf 3219847) (lf 9224416987425234813010) (lf 10404369013426501148682)) (node (lf 4094009373) (lf 9150548914451132366872) (lf 4094009373) (lf 4094009373)) (node (lf 1777753) (lf 981886981804605498) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 137448081276936) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 100067236446375) (lf 774711499381112872) (lf 100067236446375) (lf 100067236446375)) (node (lf 1613893) (lf 6715371534432717832222) (lf 1613893) (lf 1613893)) (node (lf 8523604059) (lf 134151224172660) (lf 8523604059) (lf 8523604059)) (node (lf 2105585) (lf 8707908114877520871436) (lf 2105585) (lf 2105585)))) (node (node (node (lf 112710479093899) (lf 3195179) (lf 1044942872669356058) (lf 112710479093899)) (node (lf 855780697969049742) (lf 7895918111459421437968) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61029271330831) (lf 9297996775047603634216) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104127639757) (lf 1098968479837356068) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14295670937) (lf 3375457) (lf 8781541999571487998020) (lf 14295670937)) (node (lf 16577405111) (lf 6862972505321892069400) (lf 16577405111) (lf 16577405111)) (node (lf 134705007206611) (lf 9150666020136072118318) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528305913909) (lf 1108016361022341230) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 52228882915351) (lf 3506559) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341883) (lf 8043492070646436053020) (lf 8523341883) (lf 8523341883)) (node (lf 16711885013) (lf 9298239987019668127816) (lf 16711885013) (lf 16711885013)) (node (lf 139105067163835) (lf 8559964867118130970636) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 92919941079177) (lf 927848737299611694) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468220762355195970) (lf 7600842271570151194654) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 778329) (lf 1157559253780561928) (lf 778329) (lf 778329)) (node (lf 3514795) (lf 90169483231246) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 4630618117) (lf 3522833) (lf 8560235084195285319694) (lf 4630618117)) (node (lf 3959808045) (lf 1080973869248479299) (lf 3959808045) (lf 3959808045)) (node (lf 99135754527527676485877768) (lf 9297996769550045495326) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105561) (lf 1157532865903755278) (lf 2105561) (lf 2105561))) (node (node (lf 9961593097067841052682) (lf 3522881) (lf 8781532974780047196196) (lf 9961593097067841052682)) (node (lf 11879686289) (lf 5829873772398985314328) (lf 11879686289) (lf 11879686289)) (node (lf 7583965263) (lf 1080956278002286632) (lf 7583965263) (lf 7583965263)) (node (lf 1648386740299874350) (lf 1157560357318737988) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 100066162573463) (lf 3244397) (lf 130855172161606) (lf 100066162573463)) (node (lf 8120639513) (lf 7896026202248525037592) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003847) (lf 9297996782744185028662) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511255) (lf 7231799291609604079624) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 270365) (lf 878297595049787416) (lf 270365) (lf 270365)) (node (lf 466993) (lf 7379535384781250838556) (lf 466993) (lf 466993)) (node (lf 1126021967399051474) (lf 1117005965742243918) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 114852675792889672658288700) (lf 9224119711366920847372) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 110512261243017) (lf 3293467) (lf 7305658333195195957270) (lf 110512261243017)) (node (lf 97318390243469) (lf 113262784921678) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906121) (lf 963857190132301854) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621361844068098088) (lf 1125988427595989014) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 927837190414786698) (lf 3490121) (lf 134151425392676) (lf 927837190414786698)) (node (lf 1387141674337476644) (lf 7822131139562495524888) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14027399313) (lf 1116987274044571692) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279995991998988336) (lf 15570313320) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 17044376608779) (lf 3211639) (lf 130857453863016) (lf 17044376608779)) (node (lf 11585104751533025091610) (lf 918817895323631640) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 118211661586583) (lf 8043681238323460374586) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928128694) (lf 8707745983091911983112) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 98967590600869) (lf 878304192522305566) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105529) (lf 8043744272225569259548) (lf 2105529) (lf 2105529)) (node (lf 14832853197) (lf 1117012562812010586) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186634747998) (lf 115458116829196) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 24740152582149) (lf 3162407) (lf 135249997512726) (lf 24740152582149)) (node (lf 4228243471) (lf 1135043453861691459) (lf 4228243471) (lf 4228243471)) (node (lf 121509793800333) (lf 7600869298665473605672) (lf 121509793800333) (lf 121509793800333)) (node (lf 137454927315179) (lf 141303619682330) (lf 137454927315179) (lf 137454927315179))) (node (node (lf 97316511015049) (lf 3342675) (lf 8781541983078813581350) (lf 97316511015049)) (node (lf 16443220149) (lf 7895963151853741735960) (lf 16443220149) (lf 16443220149)) (node (lf 1744981) (lf 900815591442022446) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 1157554862176436328) (lf 16846332147) (lf 16846332147))) (node (node (lf 10478020867438799962124) (lf 3375485) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12685107373) (lf 1134990677437808664) (lf 12685107373) (lf 12685107373)) (node (lf 5973401625) (lf 1116994970625966138) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302812229816) (lf 9076743914961557405704) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12215238823) (lf 918826688061136936) (lf 12215238823) (lf 12215238823)) (node (lf 11953832472922519257092) (lf 7822176178857304195102) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6376054815) (lf 725162012505718792) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 6051207674188580175886) (lf 3219847) (lf 3219847)))) (node (node (node (lf 112711552868493) (lf 3326251) (lf 1107994367903711258) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 7600833256674315042832) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967751) (lf 8043681228427855724584) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091565) (lf 11141390374) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14228553880) (lf 3490145) (lf 130855037943876) (lf 14228553880)) (node (lf 16577454263) (lf 7822203197156533583896) (lf 16577454263) (lf 16577454263)) (node (lf 16443416787) (lf 1135002772065714222) (lf 16443416787) (lf 16443416787)) (node (lf 1675405039931916340) (lf 1157562559697469558) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 34636696838159) (lf 756683906732064784) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 711654511487467548) (lf 4228243487) (lf 4228243487)) (node (lf 16711884953) (lf 1135017065716875336) (lf 16711884953) (lf 16711884953)) (node (lf 1135045111048913114) (lf 891789696731136012) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 101716168335497) (lf 1116988373153112110) (lf 101716168335497) (lf 101716168335497)) (node (lf 113263121064130) (lf 7379508364282998194206) (lf 113263121064130) (lf 113263121064130)) (node (lf 1056861) (lf 725157614727577612) (lf 1056861) (lf 1056861)) (node (lf 3211529) (lf 9224110705267177717774) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 22541129293829) (lf 3277079) (lf 9076743918260092289038) (lf 22541129293829)) (node (lf 163830319906826) (lf 109964250038344) (lf 163830319906826) (lf 163830319906826)) (node (lf 128106595147973) (lf 7896107270340352737310) (lf 128106595147973) (lf 128106595147973)) (node (lf 9445732885817342951584) (lf 1157552657113350158) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 87420906365067) (lf 3260741) (lf 108862657576996) (lf 87420906365067)) (node (lf 16174686353) (lf 7379400274593406222360) (lf 16174686353) (lf 16174686353)) (node (lf 5436448785) (lf 7600842279266732589100) (lf 5436448785) (lf 5436448785)) (node (lf 131407411798191) (lf 17248600134) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 117659959279767) (lf 3342703) (lf 8560235114981610897478) (lf 117659959279767)) (node (lf 16711622839) (lf 9297978751853001097240) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 918834387998048310) (lf 65426780905495) (lf 65426780905495)) (node (lf 1684415537923154006) (lf 9127018504) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1319069) (lf 963877532842246168) (lf 1319069) (lf 1319069)) (node (lf 96718788214909369626001440) (lf 8043618171436002656284) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810525) (lf 9298239993616737894484) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 8707745985290935238668) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 109962438312073) (lf 3440925) (lf 107762206408726) (lf 109962438312073)) (node (lf 130304812884133) (lf 116556688949315) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443753096) (lf 981871588641816606) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803241) (lf 107762944606234) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9346855575561) (lf 3440973) (lf 8781596025174830497828) (lf 9346855575561)) (node (lf 1515701) (lf 9150296712871999160344) (lf 1515701) (lf 1515701)) (node (lf 12470404365078758056002) (lf 7896026214343152943150) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 132507192107217) (lf 15973228654) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 50029725442059) (lf 3342711) (lf 135255768875116) (lf 50029725442059)) (node (lf 1548349) (lf 8855364980474223640600) (lf 1548349) (lf 1548349)) (node (lf 135804653068439) (lf 8855364999165921312826) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528440295513) (lf 7748524298456525225992) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12081004709) (lf 954849988058832926) (lf 12081004709) (lf 12081004709)) (node (lf 9445588753034933305504) (lf 9298140883638609985564) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353237) (lf 1135043453995942008) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711701987074490430) (lf 134149814779916) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 42334217805837) (lf 3309863) (lf 882795691481792538) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 138551552360572) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062963875027648652) (lf 7822239234749645635624) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129722466349) (lf 1157532867380150308) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114910844559497) (lf 3359063) (lf 129753513033766) (lf 114910844559497)) (node (lf 65424767508503) (lf 9297915701458217795608) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135158341) (lf 9298086850338686091310) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 1108013062487457896) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478164998020239958028) (lf 3473789) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685058205) (lf 6641539521041959993372) (lf 12685058205) (lf 12685058205)) (node (lf 8120901705) (lf 9150539933640156676168) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979483) (lf 78074720927756) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 57727112241189) (lf 1080956277062393896) (lf 57727112241189) (lf 57727112241189)) (node (lf 954875284611965122) (lf 9297915704756752678942) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070935) (lf 1157533965012746248) (lf 14967070935) (lf 14967070935)) (node (lf 3285391) (lf 738668406630465550) (lf 3285391) (lf 3285391)))) (node (node (node (lf 918828891648401546) (lf 3506477) (lf 15972810778) (lf 918828891648401546)) (node (lf 7583703087) (lf 7600842263873569800208) (lf 7583703087) (lf 7583703087)) (node (lf 122609439662223) (lf 8855355982071061905448) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135039063399415980) (lf 1071947981584711718) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 30238650343447) (lf 3195235) (lf 8560235113882099269700) (lf 30238650343447)) (node (lf 105015642742935) (lf 9150368770466037219352) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206597) (lf 7822320306140008218676) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576181) (lf 7305541231908302716936) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86441664369572614550798358) (lf 927820693310562320) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325103) (lf 8043537106642709839900) (lf 12819325103) (lf 12819325103)) (node (lf 67626206978075) (lf 9150566957436944203852) (lf 67626206978075) (lf 67626206978075)) (node (lf 9298289549712696230074) (lf 6125057699778824273932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 128104984289445) (lf 1135006070465912884) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120453701) (lf 8043600158137004769310) (lf 44535120453701) (lf 44535120453701)) (node (lf 1056849) (lf 1157515273583230988) (lf 1056849) (lf 1056849)) (node (lf 3195149) (lf 108861181181966) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 141841429250052) (lf 3244303) (lf 115458251046926) (lf 141841429250052)) (node (lf 128105521160329) (lf 107214598553654) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745223) (lf 7527109338470707314718) (lf 57730333745223) (lf 57730333745223)) (node (lf 2105567) (lf 1157552656979132428) (lf 2105567) (lf 2105567))) (node (node (lf 43432789811215) (lf 3359035) (lf 1062964968028782618) (lf 43432789811215)) (node (lf 7583703081) (lf 900799098767605776) (lf 7583703081) (lf 7583703081)) (node (lf 1071971074416623758) (lf 7896161319033439420456) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 69826572574799) (lf 13154656324) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1252047977422454807) (lf 3178857) (lf 8781713136357328388164) (lf 1252047977422454807)) (node (lf 3825655861) (lf 7600869289869380583448) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 954862085505450036) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 9224002615577585745928) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 855771900802154638) (lf 1080943082922860560) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 860289795624386718) (lf 6862972507520915324956) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12765696389844770185298) (lf 9298276018015710412876) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 68727732019293) (lf 8707601870102859120652) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 40134926016521) (lf 3424537) (lf 10066542614) (lf 40134926016521)) (node (lf 4094009381) (lf 112163273293900) (lf 4094009381) (lf 4094009381)) (node (lf 128106595147913) (lf 918821193858514974) (lf 128106595147913) (lf 128106595147913)) (node (lf 16242262210) (lf 1157562552718147598) (lf 16242262210) (lf 16242262210))) (node (node (lf 113811198713999) (lf 3227975) (lf 9002902910864219226148) (lf 113811198713999)) (node (lf 12483739828) (lf 6420178589958019465240) (lf 12483739828) (lf 12483739828)) (node (lf 14027448521) (lf 900814491930394668) (lf 14027448521) (lf 14027448521)) (node (lf 131407344681134) (lf 1157562556476244038) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 84628054252200188107210760) (lf 3482023) (lf 127557442535506) (lf 84628054252200188107210760)) (node (lf 16711622825) (lf 8043618169236979400728) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415303) (lf 963870384271835190) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775538359) (lf 8781388844198808289288) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 24741763391493) (lf 878304192388087836) (lf 24741763391493) (lf 24741763391493)) (node (lf 2105535) (lf 8043681221830785957916) (lf 2105535) (lf 2105535)) (node (lf 6241820749) (lf 1080981566769725526) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 7748524300655548481548) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1812062219) (lf 3490079) (lf 108861718052886) (lf 1812062219)) (node (lf 1062946280693858444) (lf 1117012562409111619) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12249052440094493409292) (lf 6641611585233067819048) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 131957033337000) (lf 2105370) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 26939175837705) (lf 3457359) (lf 107763280150566) (lf 26939175837705)) (node (lf 1482917) (lf 6641584554839210524696) (lf 1482917) (lf 1482917)) (node (lf 133605092925651) (lf 837765196658720814) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507057856721) (lf 16778215457) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 50031738707979) (lf 3506553) (lf 137455329034356) (lf 50031738707979)) (node (lf 4094074925) (lf 954846692342661144) (lf 4094074925) (lf 4094074925)) (node (lf 9076770979996205891734) (lf 8855419042361449857082) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643749955258445950943320) (lf 130851011411976) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 161631833489447) (lf 1116979577060089886) (lf 161631833489447) (lf 161631833489447)) (node (lf 1614019) (lf 6346436652957855711262) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 141302814277665) (lf 1826911) (lf 1826911)) (node (lf 1056881) (lf 8781596011980690964492) (lf 1056881) (lf 1056881)))) (node (node (node (lf 95117487743115) (lf 3506473) (lf 1107975676205760538) (lf 95117487743115)) (node (lf 131404458746023) (lf 8043483056850111528976) (lf 131404458746023) (lf 131404458746023)) (node (lf 61029271330887) (lf 7379535391378320605224) (lf 61029271330887) (lf 61029271330887)) (node (lf 1639378441399271468) (lf 17248321572) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7674638256168252833928) (lf 3490139) (lf 9076743931454231822374) (lf 7674638256168252833928)) (node (lf 93696104730989123407757334) (lf 7895981166252251250712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530437) (lf 8855419035764380090414) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 1126029660020228204) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 3408255) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 7600770212876601507868) (lf 1564735) (lf 1564735)) (node (lf 16711885015) (lf 9298140907827865796680) (lf 16711885015) (lf 16711885015)) (node (lf 1702429936633724986) (lf 7305586270103599759372) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 89464347826477860678565896) (lf 1135001672419401772) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12027664488512367419458) (lf 6715398556030482104350) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14966972575) (lf 1157554855733985288) (lf 14966972575) (lf 14966972575)) (node (lf 3416479) (lf 1107963581577773070) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 2483101701) (lf 3440913) (lf 134149948997646) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 1116994970222878778) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166948361) (lf 8043618172535514284062) (lf 48933166948361) (lf 48933166948361)) (node (lf 2105565) (lf 1157507577135939598) (lf 2105565) (lf 2105565))) (node (node (lf 43433863536651) (lf 3440961) (lf 8781397866791225835556) (lf 43433863536651)) (node (lf 11879702673) (lf 1080943083862753296) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 981877086199955496) (lf 1712209) (lf 1712209)) (node (lf 1648386740367253582) (lf 1157552660737228868) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 118208171548823) (lf 3309929) (lf 115462009143366) (lf 118208171548823)) (node (lf 8120639541) (lf 7527091320773662916632) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470535) (lf 1135006070600597556) (lf 52232641470535) (lf 52232641470535)) (node (lf 1135041812513849524) (lf 8559928836122088685576) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8191210140627843072142) (lf 711652308504789016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 499769) (lf 6863008536317934354460) (lf 499769) (lf 499769)) (node (lf 138003676356819) (lf 981897976920883278) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727329235005) (lf 7231871351402665394188) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 92919001391241) (lf 3195163) (lf 7748371183765775745046) (lf 92919001391241)) (node (lf 7315234829) (lf 1117005970372755534) (lf 7315234829) (lf 7315234829)) (node (lf 119310502109321) (lf 954849990877544478) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 1157554856673509398) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113811198828687) (lf 3408201) (lf 127554355527716) (lf 113811198828687)) (node (lf 16241868982) (lf 7379409281792660979736) (lf 16241868982) (lf 16241868982)) (node (lf 16174948557) (lf 9298140892434703007788) (lf 16174948557) (lf 16174948557)) (node (lf 62129722695761) (lf 17248698450) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416393353) (lf 3277173) (lf 135254024044626) (lf 12416393353)) (node (lf 67624059232283) (lf 9298059816646293913624) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804653068499) (lf 1116992771602710582) (lf 135804653068499) (lf 135804653068499)) (node (lf 136356019716278) (lf 8781397851398063046664) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 1315079681179164676) (lf 783713201077731358) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 2105533) (lf 8043708243428550230044) (lf 2105533) (lf 2105533)) (node (lf 6241755165) (lf 9298239996915272777818) (lf 6241755165) (lf 6241755165)) (node (lf 69827243728991) (lf 9002902897670079692812) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 9530605707) (lf 3260709) (lf 129752439291926) (lf 9530605707)) (node (lf 1433647) (lf 1135039055815114819) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 783718702595293224) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 141303082745882) (lf 16040960235) (lf 16040960235))) (node (node (lf 82209907429036952849072136) (lf 3227987) (lf 7748524314949199642662) (lf 82209907429036952849072136)) (node (lf 16443187381) (lf 7527028270378879615000) (lf 16443187381) (lf 16443187381)) (node (lf 1089988771796639938) (lf 8043681231726390607918) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9445818464106941382832) (lf 1108000967859552338) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1286173) (lf 3244411) (lf 9224444021117626990696) (lf 1286173)) (node (lf 8389107757) (lf 963853891597418520) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 9298239979323086733370) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554793) (lf 8560235080896750436360) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100067236446375) (lf 783718698635870248) (lf 100067236446375) (lf 100067236446375)) (node (lf 46734412161093) (lf 6862945487022662680606) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087583) (lf 137449759055994) (lf 6376087583) (lf 6376087583)) (node (lf 3162371) (lf 9224416948942327840780) (lf 3162371) (lf 3162371)))) (node (node (node (lf 112711552835723) (lf 3244331) (lf 1062957271447273498) (lf 112711552835723)) (node (lf 1071961176731410598) (lf 8043492064049366286352) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12322920488879407095878) (lf 837761898123837480) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 139104127639725) (lf 1157559255659610148) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295670941) (lf 3408225) (lf 115461874925636) (lf 14295670941)) (node (lf 101717107859607) (lf 7379481339386699038744) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804051) (lf 9298239972726016966702) (lf 14832804051) (lf 14832804051)) (node (lf 68727329169461) (lf 1126030759531855982) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 34636696870927) (lf 3539327) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309039) (lf 8855148809891132719132) (lf 4228309039) (lf 4228309039)) (node (lf 14564368537) (lf 1080973870188331080) (lf 14564368537) (lf 14564368537)) (node (lf 139105067032763) (lf 8781325796003048243212) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 128104447402149) (lf 963865983540813870) (lf 128104447402149) (lf 128104447402149)) (node (lf 1468220762757849154) (lf 7895990176750040891422) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 778321) (lf 1107974028146950152) (lf 778321) (lf 778321)) (node (lf 3547567) (lf 7748371179367729233934) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 4630814725) (lf 3162391) (lf 8707809036785230168078) (lf 4630814725)) (node (lf 3154485259) (lf 1117002666804314179) (lf 3154485259) (lf 3154485259)) (node (lf 99135754527527676485861384) (lf 837756400565698590) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1777825) (lf 10805690382) (lf 1777825) (lf 1777825))) (node (node (lf 9961593105863934074890) (lf 3547567) (lf 9002893903664964468772) (lf 9961593105863934074890)) (node (lf 16174686381) (lf 6198808653873847435288) (lf 16174686381) (lf 16174686381)) (node (lf 5436465169) (lf 9298275998224501112872) (lf 5436465169) (lf 5436465169)) (node (lf 132507192090831) (lf 1126007669787672644) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117658348617879) (lf 3211631) (lf 134153707094086) (lf 117658348617879)) (node (lf 12416639157) (lf 8043600154838469885976) (lf 12416639157) (lf 12416639157)) (node (lf 47834326425623) (lf 7822320307239519846454) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511223) (lf 82472499068936) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270361) (lf 878300893584719896) (lf 270361) (lf 270361)) (node (lf 1056825) (lf 7527109337371195686940) (lf 1056825) (lf 1056825)) (node (lf 137453853442267) (lf 1135020364251758670) (lf 137453853442267) (lf 137453853442267)) (node (lf 114852675792889672121417788) (lf 107761535320076) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 92369178460297) (lf 3326235) (lf 91269531746326) (lf 92369178460297)) (node (lf 130304007577765) (lf 1080980466318344259) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769540) (lf 8855419026968287068190) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621357445551554600) (lf 90170758299674) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 927837191354318991) (lf 3539273) (lf 135250937036836) (lf 927837191354318991)) (node (lf 11363716799950966136868) (lf 7895918115857467949080) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948497) (lf 1135001672554086444) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991730552880) (lf 17248878696) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 32437673631771) (lf 3252619) (lf 134155988795496) (lf 32437673631771)) (node (lf 16845873339) (lf 7822347312344609701912) (lf 16845873339) (lf 16845873339)) (node (lf 135804116164759) (lf 8043699252721969889338) (lf 135804116164759) (lf 135804116164759)) (node (lf 2039929) (lf 8781532959386884407304) (lf 2039929) (lf 2039929))) (node (node (lf 98967590600869) (lf 900806791725080606) (lf 98967590600869) (lf 98967590600869)) (node (lf 1450145) (lf 963856090620674076) (lf 1450145) (lf 1450145)) (node (lf 16980353243) (lf 9298276037806919712880) (lf 16980353243) (lf 16980353243)) (node (lf 115457138711704186634747966) (lf 127552744914956) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 24740957921293) (lf 3211559) (lf 137449020801046) (lf 24740957921293)) (node (lf 7449600047) (lf 136347898544195) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 7896017203845363302440) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 141303753916442) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059465) (lf 3391829) (lf 9076689888258703278118) (lf 114908697059465)) (node (lf 16443154597) (lf 8043537104443686584344) (lf 16443154597) (lf 16443154597)) (node (lf 48933972369477) (lf 918829989951537198) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662547) (lf 1071984265468428392) (lf 16443662547) (lf 16443662547))) (node (node (lf 10478164982626875817996) (lf 3391869) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12685107357) (lf 6198817663272125448220) (lf 12685107357) (lf 12685107357)) (node (lf 5973385289) (lf 918844283602698312) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302006923448) (lf 9224317867551502254088) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1384489) (lf 927833887450095656) (lf 1384489) (lf 1384489)) (node (lf 11953868501719538221060) (lf 7895963155152276619294) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8523604047) (lf 1157507576733286408) (lf 8523604047) (lf 8523604047)) (node (lf 3227907) (lf 82472901722126) (lf 3227907) (lf 3227907)))) (node (node (node (lf 112711552966797) (lf 3391789) (lf 14093533210) (lf 112711552966797)) (node (lf 1071961176664227982) (lf 8043555114444149587984) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858267791) (lf 9150485872852442087464) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057627309) (lf 17248337958) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14228553884) (lf 3514795) (lf 134153572876356) (lf 14228553884)) (node (lf 12282290327) (lf 7895990173451506008088) (lf 12282290327) (lf 12282290327)) (node (lf 134704738771141) (lf 7379517383576880857140) (lf 134704738771141) (lf 134704738771141)) (node (lf 1675407238955171892) (lf 5534653800828964536328) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 52228882882575) (lf 819734301515366416) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 6420223628153316507676) (lf 8523341871) (lf 8523341871)) (node (lf 1794139) (lf 927853681880711244) (lf 1794139) (lf 1794139)) (node (lf 1135045111048913082) (lf 9395453964) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 128105521160359) (lf 1135002771931029550) (lf 128105521160359) (lf 128105521160359)) (node (lf 117661167575234) (lf 7896017198347805163550) (lf 117661167575234) (lf 117661167575234)) (node (lf 729169) (lf 1157503178955145228) (lf 729169) (lf 729169)) (node (lf 3227913) (lf 91268994875406) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 40133315338245) (lf 3293463) (lf 9224317870850037137422) (lf 40133315338245)) (node (lf 163831125213194) (lf 1080976068271767619) (lf 163831125213194) (lf 163831125213194)) (node (lf 110514274869385) (lf 8043681222930297585694) (lf 110514274869385) (lf 110514274869385)) (node (lf 2900034) (lf 1157554856136638478) (lf 2900034) (lf 2900034))) (node (node (lf 96216999387275) (lf 3293509) (lf 7748524313849688014884) (lf 96216999387275)) (node (lf 12550856885) (lf 7600761203478323494936) (lf 12550856885) (lf 12550856885)) (node (lf 7583965257) (lf 8855220876281263800364) (lf 7583965257) (lf 7583965257)) (node (lf 131957436268750) (lf 1157552660871446598) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1253401) (lf 3375473) (lf 8781596043866528170054) (lf 1253401)) (node (lf 12416622761) (lf 819738703521300504) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215052822) (lf 927841587252805686) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1684415537923153974) (lf 945830694041632776) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1319065) (lf 83571339976728) (lf 1319065) (lf 1319065)) (node (lf 1564861) (lf 8855274910680699322396) (lf 1564861) (lf 1564861)) (node (lf 6241869909) (lf 1080980467258097748) (lf 6241869909) (lf 6241869909)) (node (lf 139105067180221) (lf 8781532961585907662860) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 900812294652559497) (lf 3473693) (lf 8560172038198548529174) (lf 900812294652559497)) (node (lf 130303739076749) (lf 981902379597906006) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1080950780444147742) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 141300398063642) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175854093) (lf 3457357) (lf 9224317882944665042980) (lf 26939175854093)) (node (lf 16443187381) (lf 9297870665461944008728) (lf 16443187381) (lf 16443187381)) (node (lf 1522263958689046594) (lf 9150404811357684154414) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 132507192107185) (lf 17248927854) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50031738724379) (lf 3408249) (lf 137454792163436) (lf 50031738724379)) (node (lf 4094124085) (lf 9150512885654113337368) (lf 4094124085) (lf 4094124085)) (node (lf 135804116066455) (lf 9298086856935755857978) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440295481) (lf 8781541966586139164680) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1368103) (lf 963877533244899358) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 981870489130188828) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 88520082333708) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 135249326424076) (lf 2105473) (lf 2105473)))) (node (node (node (lf 81000833945388945089052676) (lf 3326247) (lf 891802890870751258) (lf 81000833945388945089052676)) (node (lf 97318524477583) (lf 6715299469142098378768) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472298815628) (lf 7896026211044618059816) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 68726792233005) (lf 1157533966891794468) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6493974569610265067656) (lf 3359067) (lf 130853024677926) (lf 6493974569610265067656)) (node (lf 65425170161703) (lf 756688308737998872) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726248130400632900) (lf 927837189206294574) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023667) (lf 1157560359734657128) (lf 2023667) (lf 2023667))) (node (node (lf 12684861581) (lf 3506557) (lf 12684861581) (lf 12684861581)) (node (lf 16980091061) (lf 6715326497336932417564) (lf 16980091061) (lf 16980091061)) (node (lf 5973286937) (lf 954873080621727816) (lf 5973286937) (lf 5973286937)) (node (lf 69827377979451) (lf 7748272099076415275020) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 57727112241161) (lf 1116985074618228776) (lf 57727112241161) (lf 57727112241161)) (node (lf 112163609419970) (lf 6862963501421172195358) (lf 112163609419970) (lf 112163609419970)) (node (lf 14967070927) (lf 10805641224) (lf 14967070927) (lf 14967070927)) (node (lf 3293443) (lf 882783596853805070) (lf 3293443) (lf 3293443)))) (node (node (node (lf 918828892453707914) (lf 3359023) (lf 16375513114) (lf 918828892453707914)) (node (lf 3288703017) (lf 810727106220032016) (lf 3288703017) (lf 3288703017)) (node (lf 131405532684431) (lf 9298077839840896450600) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080994218401956012) (lf 1157559255793827878) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 47830836387863) (lf 3228003) (lf 8707908145663846449220) (lf 47830836387863)) (node (lf 135802505322647) (lf 9297942723055982067736) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832804037) (lf 7896107282434980642868) (lf 14832804037) (lf 14832804037)) (node (lf 134706483601589) (lf 76974940848136) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 86441664369572614550765582) (lf 954842291477438480) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325087) (lf 6862963500321660567580) (lf 12819325087) (lf 12819325087)) (node (lf 67626341195859) (lf 981896877409255500) (lf 67626341195859) (lf 67626341195859)) (node (lf 1130536563082215610) (lf 7231862344203410636812) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 101716168319113) (lf 927841584031490102) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 8855256897381701435422) (lf 48933166964805) (lf 48933166964805)) (node (lf 106390194915959185433296928) (lf 1157532865769537548) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244301) (lf 7748524301755060109326) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p40993 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48fe078923d85260d6c0d98dfd1bf60ef291dc29306b606cc1215229829e03ec28692290a9a15bc2b985750ad22f8460e8c1b18420d342d587c52473057441d883d0fce1fa447788d90a1613822fac3490be948de1ed8504a46b067c2868615077948ce0ae82bb107a250c44152318db6189a912c0830336061c90f813f244948be551922d863e03c2915c343060a0c84192831b17962f342fac3690bea0ad2914c19f0a1a18542b7857301ee2f44913c35b05260ef2912c3a5010606241c286030bc2179c2868af901122cea911c19b030d48863288626a43f0e94041818906fe0e1430185e70a1a4866591808915d948565e7832515594836420839d0fda224a63ccadd100a31e28ffc2cd03d606ea764c0f11d9203da5f5cbeb100a2a9a3eec3c723fd07360e6814f02d203ec00d800f0032000c3ee86df0dc61b9490690c5217e146408384c3234f469c40c520d858e03c407b81bb064a3b228f5c22304391f768f781690036003c001920d211a1f7412791eb03a91f760e681690036000c3ee91eb85b204148f588188fbb0004157832b029a20cc3ee8871044148360e681690036000490682d9020a20643ea882f029a0cac905c2c705593b262b7850c84330b1c07841cd8432093c8f7814f01f6003c00c81cd0dc6439476490b9242a482a907c6250015482e8728ec9039e0b1c0f5920e839b086409f91ef02d2003c0e680092432461c85c8259241642ca90ac2c72429483e078920f01ed486600d800f0002088c90f9218839b086409f91ef029e05a400d80bb0022003c000807900f6088c910921f055e0d54849824f08ae42340e68244a443053c05d8079044604fc0b4801b0002483490fc2d9020a20643ea886d043d48761e3800aa437194c8dd4805833e15cc099450d833e04ca10cc13f23de05a4007850d04321b8c87290b903aa0b1c0de82a704760df419d450d8036000416c810510321f5443682208433086400485a5027e05a400d80c50332003c00082ab058e3994110886d0faa201440c809b020e11942e585070a1a0fe484e5219855e0aac1a9920d211a42e47338e6306720af41de828b039b0a4c0e64219827e053c0b4801b01760044007800100f2088c10c886d0faa206408282d900160f1c312920d2125485e0cd837f030d485607b80f105d2483a42bd1a710ad484e04d8513114d48461a89204a41f15bc0994513926e201a285c5130a1617fa906c2c70555482e329862687e70f241f95209924e20fa3dec7c10bae1ef2903c7c10f7948163e185b1073a0574446920392b220ea900c39d124a249c44851ff89e613428fec959124147ee46791f9926e253a286c5170a1a161c2ff88df12ca23b28fbc6df0c4d230e4b288c2a3eb21ac489c94b122547ce3e889130cc147c616b81bca3df0074128800323db46bc0e251eb8faa23f647e861e8beb220444187e70fd2223441e839d0bea05728f4c85b103b246c40e51c78b0a471a8f3c61907760ee403a80e2838706fc3e687c90c1e181c1dc83a70386194c37187750d3e1a8413680ad0b260f2c00548ab91d622aa8f2c04b23b645e23ebc7d7000d478e020800aa3c301241288220a3bf45ac8bc51dda34221523f2c7e510e9476e43991d9800e1f7e3f087dea3af1f9442f51d590be0fbc8e9c7e5115947463ea83c3114a0fba8e7c94d100947361e187cd0f96190c32283fb03ae0fac0e288ab11d621728e5c6d50e11471e1e291c6a3931f3434f51c78a2a0fbc26191c5914a469e4a688cc83871f240e191a70dc61dd28e1c3d9238322643e887cf8f9e001a8dfc017036121be43781ad0fb221328dec3c509ba46b2429c7e510a5469e3078607234e164a8ddc6e30c4d13061e284c0a373468443551b7a31e232a8bfc00722fe06c28dac8eb11a546ce48d88d0a363094c10e51af8c3e215c4a688fca35b13048d5c8d10fba24028d4c25b0391469e0e191a58dc2394a8d1c1dd038d2406480861ea343252c424519f8f961f2427a8708a33b24dc3eb5199879646628cdc04d0169466627983e2a32f1c6c67951958f961f24164870a9ca70f2c3134c9990da1f5442b81c499231f343e58c9919221a2462641c38f9218843288e5303861de28c9c7d510ae464615782d90391463e4a58898a31b1f2c299872ca317013406980b4a3130b6415749ef87b611620e1c60f0c0e164c0df83a7077209bc31087cb1c8e3afc75d804b04a6070c4f7872d0e5e14dc28382d91c56072442b885b0faa1f74436881d043a042c11781691c0645f470c49ef837e1f2c1da83a71d8a187c8ac89f913ea462438a83030a6a27ba0e1c04b11fa23fc3ea87d910ae21bc10e82230456399c15781b905b2075c0e14e53837e0e9c1dc826f0c421f2c1958e530e5e391c75f8ec504a6456c43787d911fe187c8c4c7cb13d227e438b89f4a30f0b1c0de518585961c2a8c1c1af2303001c8bfc84912961f3a8bec62322f70134005517980960882729d16d1ca545de47e9175929a22928b9c61f22d208828b2c93710dd394e16c832b22ca394c02591610441459616c832b22ca391a8b8c7d922df23fc30f516d84a63afa8b5c61f22d321bc8b3c93711fd45961299163a2b645860e4915f90da45764a68856a2b7012c1298220a2b30f0c74e515784a63b6225ec3c5097945561dc83b50396082a8a9c3f1086d) (ReplayFast.packedGroup 6 0x592082c019001e00340088199018a030c00e801b003e05a40e68255030e2abc07d8f8b155249545f5808915660e9c1d1839f152a06745518105154a0d1c1c38abb247248940b285bf0b862ad49288ab0870f18fc0de8212820b3e2c1cf816900360064007800d0022066406280c3003a007c0e68255030e2a540ce9259156a04140b2859d0b72170c2e28ab915622afc92d87c30dde49743b0879512ba1fac45f8446820b05a400d81870032003c0088199018a030c00e801f039a095492c8ab5155e03ec7c5925517d6022455984a7074e2a540ce800102c201dc55885a724b649741958ac1070e1f0416c810510321f54417814b0b9a498c55b85650bc61872931c54f097617fc270926191de497e4ac88d6a4bb0d9c0008aad02920dec4178aab15821f5418387c110320e7408388930a9e174c47ac7ed11ea17fa92ac37d24aa2ab292dc5a7030e0064007800d0022066406280c3003a006c00f8169039a09540008393067e05244178ac10faa2064083854f0ba617fc47787e71176111a92ccf8b073e05a400d8019001e00440cc80c50186007400f81cd04aa061c54a819d132216fc0b2925780d6002a92ac36707022aac560921f8f820ad27c5c16900360064007800d0022066406280c3003a007c0e68255030e2a547c5835d033a2a8c4c880ef156a396c5528879077a0a6c55d921f24a22ac4929c5c3249f493c0b252518b4e197443e524f80da002a90fc0190036007c07d801d15462a541ae819d077a0a345f5829b1576003c0068011132203bc72d8aa5156a00041a0834f155a052455f882f0b8a1f5440c81070a0e0b2c16382a30f561e9c26786510ede2ae456084bb0d121a8485e48798f921f2c3e68abf157a2aec2d4834f0dd2156432d84e5046623644a188789cb70d74149923d036601dc1f18e5a9f1705a400d8019001e00340088199018a030c00e801f039a09540c38aa9155e2a8c54a921f067a0eac1b0836502be2a9455f923f1562493c1ed8ab5037a1bbc1098f8b0c821c42927c1bd1efd49362a685650ae215ac55b8abd156a0c3c37685a90e8d48fe2d6865f10fb08cc226887d118323dc460521f8332030c00d8169039a0064007800d0022031400e801f04aa061c554921f152a06745578aa301f60ef4149829b051a2a9455d8beb068e1f1c0448ab3247248940b2859d0b7e170c2e28ab515622afc377865f04661e6443d892712b948960ce8161244948e63e383470002171c2f18ac1156e0ddc3449239020a20643ea882f042a052291cc3070e3648be1ce92072457222c914c96512c54896253861d0ad603d290fc00f00021efc3e487cb15822afc55e834b0dd60c3c15d88810fce22341ce836d06e60524082882f23df253440c50978f7e1f243e58ac1157e2af41bb8e5d86960c3c611c6eb1ef9061e00c800f0022066406280c3003a006c00f8169039a095407d80830336061c0c48383070a487c1b385e717c22fd43e082b5153e308c562808915a12ca657780891651308e1d18019058e30860ea8208983b1c5c38d8b4c98370f1c90e806d07c50ad619f8307073a397415a4c1992b222025facb0101122d0a5f0caeb01122c4254fcae901122c1a54cca9901122a7a12ac0fb0106067c286854d0c06182c30a856f0ae615d42b4818917a2307460d8c2116c61f140748bf50dda0c3c12a87470b4e16a460c8c2306ca0ef40b2836700ee2f841a38f7d85760e7472ec88112b222323a3c7c509ca235c3f388ef127e17fc28d874884ab0a4c1468be117d60d1c15d88810fce223412a839c839b05a407d801b003a030c0cc8083001a003c0e6875b0e8e0c141d083a924463974551831f06322aa455585f50676485272ec3a907420c94915833b179d2f762b88756937305344678831926e20c23a3c019003603ec9128169003e003c00680110332031400e81cd0e8e2abc55189b90746492416382130c820b1c3ad814f01e62f7455e8333155a0dec1518aab15821cbc38b909897bb0e9c1d1839f09fe140c8f787a706a22afa4dcc019003648940a780f117ba0d4c4dc4bdd8eb62f7272dce5d1cb60ef25eec33b13730ccc55647478eb6053c07d850d0a9a182c30a856f0ae615d42b4922901ee26e45e88c1d183630841cf83a30b561f1416382130c520f845ee86e709ca235c3f388ef127e17fc28d874697bb1e9c84b86e9184507360b480fb003e006c00e80c30332020c008800d001e07347be83a12446053c91783b507620ea40a78321064a0ca45e88bdb17960d2407b9239036a2f1c7bf84ff07b6140c5e98f8b0b5e1bac0ae8bdd107e1eac3f5865710f608ca91cc1bb048547be27f83db0a062ac42d7815d107e1fac45f844d0cae1eac55f8659157612cc31f86d09efb0064007800d00220664062801d0036007c8f781cd01f6489491f814f02d248e47be80f0a49719443404f8d869a13fc1ed8ab10b5e057441f87eb10f608cc32b865f0f562afa7bec2c71f1a491c7be5249829e03c2923c33905e2491637182aea473053c07d850d0a9a15bc2b985750ad203dc4dc8bd1183a306c61085ab0f8a49145f0834d247149160d983e11efd48fe0b4923ea48719043ac523f829e48a45518aaf247e490a904d20910f5490e0788aa501e60b1c1618dfd1bf63dfc7c683bd07b60a6c5588abb0cba3e1c920c6510cfd)) (q (ReplayFast.packedGroup 6 0x2b54285c5e307e212120aac0fb100a2a5c0788e3715960d0c0aa883b107e1f9c3f5888d11de21ec07d8805152e03c471b8acb0686129c07990751b860a2c469806f0a16140c56787bf0f9639542d7839d15b61d142ff4dc39586020411983db0b76195c22c450b894e0a2c469835b00de38fc1de84f3159e12147248dc30b5e0fc42858ad49c6f0d4c07982c71c6e38e482e83bd07b60a2c04050758ad6129c92c807b1f1b0f6c21c4f8b8bbe18725facbf516192f861e385df17c2494a7b9c5dd0c391b463e684b30da138fe3038609077938f61ed85bb08b533f62ef84a7074e0e942da861d0912121421282670421306e3e686d097eb02240438bea97c316cc2da83e296430df41c08cfc961b2acc0428af295c722341ce4a998c3e45a410e48d39c7e41747b98e3d17e907f65f08189020a007c00d80c30332003400781fd06ce0e7c1d388d3155e0214577837d07022c8467e48d395c607f45f0810501760044006800f0032234c90c84a701e615ac1d383a50746020c54c837d0702496c82e843d087206cc0f7808104e216ec23d861c95332c3407948d397c203cc2b584d515c607f41d38189020a006c0618011001a003c00c800318363dc47b981b305ae0f1c27992431ef22a641c0861f12061f8446984bf0a0e145c28c873307f241d254cc3a7073e066454c8f8b1f1a02149154c1b81e615ac1d383a50176306c1be838124b641740d982d700f2020400484ad0b76187421c85050a5a0fe292dc3a3074e0e7c27f850307b602040d982090426091415792470c7e18843d3867a983702ec586cb0d058e4172586c3a307b602040d9820905e23082571cbe101e12a7635586929073040c58841fd97c20624082801f0036030c0cc8083001a003c0fe8aaf153a02140ba817715de03c441c8ae3036638e460d4839851a0d340aa883910761fc43f38963111a09b413981cb0d0a2c3459887c1240e0b741ce41fd97c20414008800d001e00640fe80f0a4a7129c92d861c83fb02ec07981fd24330b1c7b84aeb9556021457541fd83fa486471c41fd983607f4040522b810e2bca90cce3f03660f6c04041fd8ad612b41ed905d087a38f416881fd0779306e0d98e37244d2fd611d83bc97c3041407d8011001e0064286856f0ae62ca45e9c2c701ed2cae26684cf0dc2165a594d05d078e0f8482e4a9f878e0f820c4c0fb01062f4c0c448878f722066915839c831320640cd80fb003600740419253070a0624562808924c62b420c4c19b01f6020c9318188866b06cc1094189866a494c1c2838306fe0e9c1cf88190336041400f801b01860664008800f17c22ca45fa92190f820da454f81890c02180c2f286fb183a1ccc0b280ef0beb306c8384189833603ec0418188866b494c1c2838306fe0e9c1b388190336041400f801b003a030c0cc800d0bea2b3454b8adf15962b2456287c1068602240aa8ad1107220ec2f384a70fe21f9c443888d073a0c2c56d83350ae21d8c3af861d15ae16dc56e45f5a4a620640cd810501f6007c00d80c30106003400c85f51656498e2f3818896570e141c1837f074e0e8c1b3926296432a745988b21161a1f041a18155107220ec3f887e7110e22341ce830b165a0cd43ad87630ebe2cac59787030b6e1e9a931c19917c22ca45fa921915321f041a1815510761f9c446839d0616498c32082130ae20b5c9215263967e022457e45f5a4a60e141c1837f1032006c0618083001a003c2fa85e724c533f667e8b30a4c703ec92ec19b0311496e20d8484a4b30f2400545f583322f8490c8a99153e0c1c2fa525381f6020c9115251879210ea91cc303241b1b7c15646fb8c82490c3ab86fb0e693e2e570808915c935763e087c516a5345e3f788f899fb1f045eacb0d160a0da4590481981f6020c00c881917a70e849114bc783a609b243ec7e91281055e0ab882f8bfe20ec4ac88ee9033066c07d850d0c0606223eacd5d19fa345c3e282b4839b167c0e64769a41a0552170c59d0b7216fc55c8ab5039b1724931410583320314061801d003605a40e68105010603ec1d0922305c22a8c1938abd0002003c18f8aa906322aac3e28369029220bc3ea8819020e154c90a8a95076a0ea4182887d030e1b9c37686eb156a2afc2df87a70ed20aaa1b4c369056921f60cc80c50186007400d8169039a041404180fb0742488c1708aa3063e2aa454a83b307520d1c1a58aa5157e17140b2839380d6264400542e187520c14008800f00020c84192831b06522d5c5e68bcb17b603ac5ea86ed0ab2061c1a3833f178e05241c3882f17a61f542d388190e8e041a0c3c7c5057622043f3888d127e0e741708748820b04147c583a707460e7c0b4801b0032003c006801103320314061801d003e073412a8187152a06745578aa301de2ad491c8aa524a62ac443e834f07262afc2e2816490fb169c9288abb096618fc368865710f90e4e9298019001e0034008801b003e066406280c3003a05a40e68255030e2a545518f8b073e041491c816101de2ad455885a7154a03ec000839306820d3c5568149157e0df44178ac117d61f5404488191566041c2e992631572177c3b78596a4a705a400d8019001e00440cc80c50186007400f81cd04aa061c54a8f8b073e06744c89252a47303bc0b4899103660e1c1f192571efd0e1e0ce85c300ee) (q (ReplayFast.packedGroup 6 0x1bee0818b13039a2c5a25dc64124861c1437d87570dce1c0c574871316822d0c5918b370f8612ea43cc177010a03ec0cc808317ea142c57b80ef15ea153c43c87bf0f921f2c57f8afd152f1ba42d489978bfe49842724879894e1ef457c81cd0f861f1457f8afd0e06490a183c1990106264443c8acb15da2aac5588ab315d22adc1838abd0e322a5c4cb8ab695632bb4555828d15621efc3e487cb0f9a2b0455f8abd1576175c1b9830b0e2e1a1c90389630fe2222c48f839d0d6e0d3c314833515492ac65768aab051a0d740ce83bd06ce0df45608aad0bae2bc458e8abd0e2e03bc55a855915622fac55c85b91ee52fae3e0859f0ec62b862ff8ae10f712c763e0864124861c143ab86e70e062ad43898abf09770d143af85a909752bc656087c115da2aac55b871b0df61ccc0778ab5039a2ae42dc85f586ba06742fa81649563175c3e084ad09662ac455d85a70d0e17fc9038ae1a45223b243cc9910332020c5fa88791597180c30585650ae215ac55b8abd156a1f140e68255157121e625389910a162adc5658abd0f8a03bc55a81cd15721ef41d388791cb62a92565c4a70f96490c38287bd0e062ad455c8abf0f86073254bc7331cad265e55e87c5094e1ef455c81cd01de2ad23dec19d17d50c1e3e586fa856b0064007800d00220314061801d0036007c0c4815502ae04140cc8083056a05d40bb80870f7a265c2a686150aca15c42b58af110722bb4146819d152e2c545a68b45060e1f143768369030e2c9419e8aca952f0a340ce810316362c4c3e2830f163a1bb40e683bd0e8e2c5c2d38cfd161d20e659c8aed1071265e14680fb132e2a5c2538ae115d22bb46114ae98bc60fc45748c478796150a611c19d18462c545a687c506d22c941ab837d077a1ccc5a787171cad308e0818b1b163a308c58f87330e2a395a611c19d077a0df458f8b0b0e2a1f5458b8beb8b723e2a58ec30f0f8a0cf41b2839d163a22343758b018fce2bee44082ba95c3129c320925115c12a5e146819d15da2c441838b01152e2cfc3e2836916460d5c1de87c915f62d02580c37d1686487c591499781f6265c5838ae915e32c240818b0315db0e045f54ae9894e178c1f885430a92122c36e869d0c4d2b8614687cb0c82490c54b87690eae1b4c1c087348f7b02140ce80fb0332020c5fa8ae9094e1ef42a686030c1618542b285710ad62bdc57e8af5061e1bb43a385a715e2494c22d8077037a41723dec4a7010a05dc0ba819901061ef457e87c5061e142c57b810315d62bb457087c915fe2bee1a58c2295c30674570861c95db16e42df8af9039a2bd2570c553061e1f142ef8af916021c543ea8aed13d60a4c14d8ae115f60d1c443c39d1116223444787f10fce1fa44b188771282481c11987d98d561d2a3eac30f0f8a221a285c4a70a151ef62538085132a05dc0ba819d0332020c3e5864124861da43ab843d0dce2bdc3898be115f22c043e081cd15ea1c043ea8afe856b00640078011018a030c00e801b003e06240aa8157020a06640418aa9056a093c146925517d62aac3de8a9715791ef60aa819d0312006c0618199001e00043e2830f06d21ef4556809b06ae201c1de87d90f92206c55f810706961bac2a9818697d70a345e3c1cb04d91ef618787c5033a0da45568357077a1f243e68ac1157e2aec1b9871706961a1c40c87bc952f06743e58641077a084c1b081bc856b03ec0cc808317ea0ad45f547d58696168c3ae84bb8f721e544b1896512a90ad65549097033a0ad4301860b249a2afc1b2922502c90b862d3838715610ad60ce8aa9212e0ad455e87c5094e26443b48ab709761f54170861c8fab0c3c3e285c70bbe2ae4560871506ee1f544f58aad110f0cfc3b1888693d706741ab837b07791f561bb830f0f8a0a4c14d8aa515760d1c344922e8ed3129c0ce85e307e2187421c85bf0adf170c1f144bb9552067484b82b5157a1f145558369155a0c3c2538ab70aa612ec55a86ed0e8e07342ce8f8b157112ee55e8aab156e1c6439983570b7e06740b2906720e2487403581bc856b129c4c885710c82490c21e843b0eae140c1f886d317c22ad455b84cb157212ec72581cc82af03ec0cc850d100a03a407586030c1615d42b48157010a05d42b7828d0faa27ac3b482b5060e0c3c68c49eb8702072c91c42b58ed227ac15a87c51ac2040c68c47d586ae0df491a42b5856a1f5419f8d190dda3df24f5cd11020634ca3b4ccf7020633fa2b7c199199633344f58cd30f8a073466782559656164a0abc14f04a905560aa83b107420c140c48105003600740618199010600340ab856f15462a5c0428175158a2f443b48349158e0c5c5e34bd18f822b7a2b7c30501060c8418d83290ade0ec41d08bc697930ea41d08b7b86762dde37182aa8adf06645bd808502ea311c5bb856f18992dee5ab8bcb17b62f345e483490f8a0dbc3b4456f86921f143b441fd8112021c553415782aa0c9491641558312041407d801f003600740628199001a00640fe8155159a2f445bd850d02ee15342b7857518e231dc2d587c502ad05560fe8189020a03ec00d801d018603140cc80bb01060044006800f00322014551808502ea05dc0438ac502aa2b42565c37d0779234e36a862682ab03ec4028aa302aa3dc443dc2c70375055607d880502aa129c1c08ac90206) (ReplayFast.packedGroup 6 0x6437387c91a621efc30783bb075e264437f8cf9069604a441288270fce1fa44ab880f0f3203442d88051132705945c949918f9634bc2b083150f9a34b4251828903321b9c31587c91a6228143df8d210b5204a4412882710561f9c3f487ed11ae203c478894709ca138c06885ff0e9200541ea85110e4622644a5893292c71f343e487d90cf619f469687cb1a5e18ac68d862d18ca18a43df86150c1e181c1dc83b5079a0f6c38487111a421b4c36a81b30b22084c6958033083e2a042a081990946073469348d18f9a1f2c3e486190c8a190c0d98e3d0d05221e2d8815c8fb3188432887d890f3005c42fc3d50fe7187c44c894b11f51f661d783a706760aba3eace09045239aa3dec60f07760ebc0b247699c4618641dd83b91bda039405e8a808e8f1b648ca46fb8f9a1f2c6be86591b5917d63e687c90c9e19ea2e4c4c30adf001c468891b0fb512ee4a587f2872746bc0e4436990be474c1f643478a6a06d219ec5b902c90c1e1bf818c860b18f43ac42e185c20d141a08b8285c32dfc1a78ba2856b1f142a985c90bfd07f62a987c506160dbc38c839d0e9621f444741b587920fe20c4c4ad1f19061e417815c82af181c2424155874e181c0c64105803e006c00e80c3018a06640418011001e0064082818902aa06740ab8305076a0ad40c38aa3159a02140438ac515a22f4425381fd15a612ec2a686030c1615942b88ad515b6040c5648317158e1bb43a385a7159e494c22d8077036a41720fec4a7076a06742df856b0c3a178c56a810315920ec41d082e904d9061e15a819901060c7c18c832703fa0cf40ba8177010e061c59687c517922f520c3c32706320c7c1da830501f60b841b4830707261f6458a8b09169a15643768187068e2b9c1938b4d06322c544ce83b107520e8413681eb04861ccc5a780770e2e0f8c84c43938aca2ba2183c32706320c7c1d883a907420c144cd8b0716222cfc59b85590dda061c1a3830715c90da60ce850702061f645888b03163615643768747094e1f142ce85a70df62c3c2ef925308b601dc3998b1f037a1c5483342e1864e0c6418f80fb0ad60e4c2b78ae9162a2c245a687c506d20b84592456f864e0c6418f8b0716222cfc3e2836905c22c8a1c9c56b064e0c6418f83b502062c445818b1b094e1ef458b8b1f0e2a1f541708b0a867b0c9c18c831f03322aa45558abd0f8a0da41709214860f09b40f5824300ee0f8c82e42e186320c7c5e441fd86320ad404181fd15d62c34170808502062bbc2858af685c30ad40fe8b0d06322bac193831f076a0ea41828199155e2aa455e87c5060e2ad42ac86ed030e0d1c552833d0aca2adc1708746867b129c4c887690f7a2adc0e68ab8860f07f4586899106322bac19383b50ad61da455b8ac10e661c6c2df831f075206740b29067072606f215ac19906420c9418d8329056a05dc043830718a6316463b87c506d22f24633430786520c6c1928321076a0c1407d857301d60c1c25387bd0ade17d42f183f1188e0cf22facc571916321c64487c50ab21bb42cf89968adf040c6308c5118ba318c2cf85590dda1d1a183cc8318aa316c3e28369179231a215ac32906360c941908bcb179a2f6c3e28369179248520abc1550312041407d801f0036007406180c50332020c008800d001e00640ab82b515462b34042817502ee021c5628ad1060e15bc3df87c90f9631e456d80ef12c62b4a2b7c99317a203bc56984bb0c06182c2b28ad5039a095456b430781f62b1c18387bf0f921f2c63c8e5d15b50c1e5638acd094e264c0ce80fb17a20c1c56984bb0a9a180c2b2857115aa2b6c081830f0dda2b243a383810b522b741b283bd09121a7413086270dbe0c0a25dcad3094e264c3de833d15ae073456a4307959a15ac183433d894e06742f183f10c3a15bc21c4307958e2b34253819d01f616fc30e85e315be2b543e0810315920e0418383bd05160a440da8ac315b20d1c19e8adb061e1c542a98886867b4174279850320c61d6428b841d20bd0c1e566833d06c20d940da8ac318f248fc56783db20b90ad607d81990a1a201407586030c1615d42b489d318e231dc63987c5039a095463a415782aa0624082801f0036007406180c50332020c008800f0032055c15a8aaf010a05d4577830701de0b1c5944307851a06745828b21060e0ef43df87c90f962cbc72e8b2c860f2c84146835706ca2cbc3e18bc717a90ad600c800f001a004406280c3003a006c00f818902aa055c0ce810501f6066415a835d060e05d40bb84bb0a9a180c30586150aca15c42b585f5051a0ef41be83810fb221e44ce8b15169e2c9460e8beb04aa2d2243cc3811aba040c37d899904a917d60428199132a2bdc57e8af50f8a073412a8af88977021c0bb817501f60664041887909761efc3e487cb01de17d45748b3f16822cdc4b1c559152d20e693085fe8beb2bb43e587330bea2c545a78c1d1cad17d63e5860f02062c7c58d87150be91f665898103168912ee146835d033a03ec1de837d070212ec6ae883915d22d0c5918b11167e1c5c18580ef166e15645f58b3b0b72177430e84ad09662ccc59e85a70bfe23b447788f10fe21f9c3f489631176250490387d9089920e61ae819d051a0ef407d837d070212ec6ae8839094e1ef407786fb162a2d345a78b25168a2d242ac8c1d17d5)))) (q (q (ReplayFast.packedGroup 6 0x2afe55f89938ed2347435980190c320eec1dc8992958f1da468e86b3003218641dd83b9158e264e073899315012b1e35980190c2a186421c8abf957e1f3469687c91a621da468e86590d66006415b861907760ee402681551c9e039470f8c03150205a40438e2f1a3e0fc408e47698d6600643e687cb0c3218543b48ac707b6191421e4ac78f9a34b43e58d2f0ed231943168313056e1f2469887bf0c32183c69086e90ab216a43a6893f0fce235c27283cd08b11da63b482b7158e3b9456587cb0f922b3636c870895970adc30c860f13dd2b1e15b87cb1a5e1f2469886190c1e1ba44f78d208ed30adc30c860f0ed2116255fca07001526463e48d3106a216c43e68d2d09460a240cc87cb1a5e1efc1dd874d127e25043f387e91076203c478815b019a17fc0b8808302aa300a3b4c7c91a622b1c3e58d2f0f7e0f341ed8d210dd215642d487690c521d3449f87e711ae13923b4c7c91a620f6c69085a90f9634bc2ac86e90f9a34b435980190cb6328c5528a810946066415b87bf07760ee41da83af042608440d981d519f21c441a58edb0d563bac13482491c461da403b8b931caa05540c3817118051ace15b87cb1a5e1f3469687c91a62186430a83b9076a1acc314862d18ca26446f3843d0426196c32c8ca31a3a06cc1ed8cf90e221bac6f649918f9a34b43e58d2f0d6618b463287c91a622afc01a8033163e2a040cb84a3132234742d6865913260144068880d15631f9c45d844a93271f3469687c91a62196415b83b9075e382402d8249194526463e68d2d0f9634bc359862d18ca00cc5408035163e2ac455f82b70c32183c1dd83af1596118c1ed8acd1322328c02b8992959b1f2469887cb1a5e348437482b70f9a34b41dc83af1c12383432d8711194606cc1264acb8f9a34b425187cb1a5e15840cb8051155303444cbc80f0fd2209c094417981f61f2469887bf0c0e0eec1d385b106a217fc1ce81790316300a359c2b70f9a34b43e48d310c32183c359865b0cb2328c68e8ac71552265c231805100ea01dc5408b9303320a242d883510fb220343f3883b02b92b1e3e68d2d0f9234c432c8d1d0cb6328c15b87cb1a5e281c1dc83af06260c3c6328cf903660934562c06f00152aa63e58d2f1a4215643e48d310dd21f3469686b30cb2347432d8ca3056e1efc1dc83af0e9a25043f4880f155237945528ded15020a2438887d9049a06cc3224aa98f9634bc69085590f9234c437487bf0e9a25143f5886512821fa440787cd1a5a1acc32c8d1d0cb6328c15b86190c1e0ee41d78abf0fb2118c126843103463b6c0f38711036631923ecc05100ea2a040cc87d88d670adc3e58d2f0f9a34b43e48d310f7e379c76a842708622afc35989230fd225045588aa91a421ba42ac874c95531f2c69782b71bce2ac476a842708621f346968abf0d66248c3f488631d223a8c1fd8a0509aa2aa42a98561163e00d463281e7002e0fb41eb8ac3a31e228a558c313062a319401a8b1e95530adc6f38ed5084e10c43e68d2d157e1acc49187e91282209c6e487cb1a5e1f2469887bf0e9a1d2c3758ab119f2049c55446b3856e1f3469687bf0c32183c30386b90d66126c24a84a30d0a347468f8a8108c6034c2454abf850e0a24632803315012ac607d8713056e18543038ed5084e3a8c2a4851d1a4d265e15b87cd1a5a1f2469883db1a3a19646f384311da91f6625180d0856f0adc3ec86570f9634bc3e68d2d0f9234c43df86150c1e181c33e867b132e2ac42f885f70aa615642ae85611a4e348468d8b1f07b6141437380eb01da2e4c38583510da61e642a2895702561f9c552892115022ad614486b89563265c3e687c90fb219ec15b86570f9634bc69887bf0c2a183c3038ab10dce1ba43758d2119f2141407680ef079a0f6c58f8b931a36065c2d88351156a1f9c41d895702b21e5c2c98d2b0b0a3aba55ac7cd1a5a127c3e58d2f062a065c3df86150c0e2094457893f024a104c3a580fb0a3a1c4c2a28d2695630adc32b87cb1a5e1f3469687c91a621efc30c83bb07722ac45c981950b620d445578799072a0c4c18a895712be319458f87e70fda248442086b902ba127c25180511a362a0401a80e695631f343e487d90cf619f415b86570f9634bc69687bf15621d3449f8941128e1f9c3f487ed12ae248c4158ab5163e065c0948019154a2a0455ec28909461ae255ac7c91a621efc07580e91a4233e42d48ab386961e62558c315061e2c7c0748cf8955f0d442d8874d0f3224fc555c95912ad2aa60768b1e954b18641dd83b900ea039a551c7cb0f9a191254bc6d7233d274e8ee81c6933b21444ccc8eb113d265e3ec8a070dca189a4b1c6d70c4d0ade15b87cd1a5a1f2c697862d18ca1f6450386e505561f343e4867d0cf61bfe005806f24750ade3e68d2d0f9634bc3158d1b0c5a319431487d90cae1f2469887bf07720ed437f867d0cf6258c22b83db1a421ba42d489910426068c0d98cf906960c3c15b8799110626564a1895a93231f2c69787cd1a5a18ac68d862d18ca00d491d80f492c71f3469687cb1a5e18ac68d862d18ca18a430c86150c1e0ebc282843d006a0e1c079482d8fde20b237fc7cd0fb2195c50387c90cf610fc4b186270f9634bc3e68d2d0c56346c3168c650c3218a430a843d006a2c7c2b0831500662a0425182890332) (q (ReplayFast.packedGroup 6 0x1440d187cb1b121f246c5861907760ee44438a8901ca01340388bad00fe16c41a881b31a060c3c567c195246501c63b487850f92362c3e68d8500e22b3a443c7850f92362c3e68d85110e06cc654865b05ae3b92443c7cd1b0a128c14481990ed201440d187cb1b121f246c587bf1a060d2c1878ad7166a0aec44088830fce1fa4406888d107a03341ce8add110e2eb256ec0830f961f241dd80eb02aa1c44613816f1ca92b5e3e58d890ac20c3c3e48d8b06961f346c284a3051206643b4805103461efc30383bb074e0aec44087e7101a209444680cd024a0e7404180fb02ea063c61347698f0a0ee41d782490ed12b562b081288ed31da43e68d850f0a1f246c58acf9952196c8f88ee48ed31f2c6c487cd1b0a2b3c3158d570c5a320456a8a890f0a1f246c586eb0dd2340c6bc81b319521da456b4ad58c320eec1dc803301cd2b3e3c287cb1b121f246c587cd1b0a2b3c6818add15be06cc56a8ca9175a196c77280ef0dd235e256fc78507720ebc12481b895bb2b3c16b8d0295ab2b3c6818ad50f0a1f246c587cd1b0a18641dd83b90366080c65480e70ed22a2256dc7cd0f9607bc3224acf8f0a1f2c6c487c91b161bac56787471dc92b3e3e48d8b0f0a1f346c283b9075e2b3a56ac3af0f0a0ee43e68d850f92362c76a8acf8cb609246544a078fe60f62468c8fb0c3d1e163e687c907720ebc3418a070f0a1d1c1214785940e1f243e6868307720ebc56782430f9636243e48d8b0dd235e456a8a070f9a1a0c32b8d850f7e0ee41d381a30366320433d85f506260a1c316865111a2371c76c8ee30f0a2b6c00c81e710c61fa44478923073a1ae412b84950946335c6bb8a89014e09ca56dca0715aa1f343e4868311a21f2c6c48d8503663204316861907760ee40738de51512008c0768b34959f2b5450387c90f9a1a0c3e58d891b0a2b3c0d98ad9990218b43228eda95ab1f243e687cb1b12362c6818ad50dd619ec32889911de12b3e3e487cd116f22dc3414ac7933a06b2503c7cd0f9636246c28051140e00645698acf158e340c1878ad51db6372c315862d1aae3204019803515122cd414484a30ac22aa256ac7cd0f961f2438586210cf52b1e02887c90f9a281c00c8ad30cae1f2c56a867b0c4219443848ac715af03bc5d64ad580a21f243e68683140e00645698acf144e1f2c6c48d8b1b0a0eec76d8dcb0c5618b46ab8c81006600d40058a89166a01340358289062a055472a8e23175a48440b78c2695a71f2c6c487c91b161bac3748d031af203bc0768bad166a06542d8835102ba158418a812915a320ec4ac8824940f1f2c6c487c91b162b443758a071a052b463e487cd0d0608fc3e58d891b0a0ee41da8acf04263204316867b0ca226447714acf8f921f3434180510cae36143df86190c0e0ee41d386290cf617d43288ac7175a01c454481990512128c35c89290fda204c066808304e6122466b80891aed2b1e3e48d8b0f7e183c30383af074e06542d883510f32257c3f6884102b60cec2cb8d39027e35fa55fc7eb12492a06033800a940f1f246c587cb1b121ba46bc80ef175a0d4432b85b10f7e0654028815d10821fb44af879713231d6c3e48d8b0c1e181c1d783a70676165c69c87611afd22de1dc83af04851f661dc83af04891da60a782230cb6015c0408e088d671f343e58645006a190a326cddd1bb610046f242b7847e19f20bcc7cd1a5a1acc68d849f0f9634bc31587c91a621934651865b0f7e0a0c35c89250fd623cc44889230fd2209c50382b71dca1bac67c8991163e0c540cb87690aba03bc0928179172519363e68d2d0f9634bc3598d1b0c560adc3e48d3107720ebc56386eb19f21f6468e86591daa09143e687cb036619323ecc7cb1a5e264458f8315032e1acc68d855d0f9a34b424f8abf116e01dc03a8b9315020a243ec880f10221fa43f58827112223cc0bc8126916f2afc3e58d2f0f9234c456386eb19f2264458f83150f9a34b43598d1b0c56157424f82b70c32183c1dc83af08c609341e681a30366105c63288b7050e079c3f78868958f1f2c6978991163e0c5450387cd1a5a1acc68d862b0aba127c15b87c91a621efc30c860f1dca1d3432c89451a3a1fac4598abf082e2b1c1e68462957f264458f86b31a3600640128aa5150126463b487cd1a5a1f2c69786b31a3618ac2ae82b70f9234c43df83b9075e2b3c55f80ed01d633e45c9834b061e1d344c8893f049a1f9c0d18afa957f1da43e58d2f0f922afc6984acf940e1da43e68d2d0f9634bc15b87c91a62328c32d8ee5157f1bac55f4a078f9a1f2c3598643140d2b1e02887cd1a5a1f2c69786b31a3618ac2ae849f0f7e0c543a689410fd226440cb880f172601c4540828901a1264602887cd1a5a1f2c69786b31a3618ac2ae87c91a621efc55789910cb22a0403a8d1c940f1b9c3b487cd1a5a1f2c69786b31a3618ac2ae82b70f9234c430c860f1daa196c32c8ca31a3a281c231805100ea01dc5408b9313220c541878b1f157f03b467c4a078a061da63598a0707c234843078619056e1f2469887cd1a5a1acc68d876908b234724c9c7cd0f96190a3b4c659079e3a42359c6190d66006430a8abf087618a456383cd0f9a34b43b48d1d09361f2469886590b5a281c3df83bb0772264c028844d11761f9c49086b905122a04565d17b01c9) (ReplayFast.packedGroup 6 0x3a3c6f28edf1d9a100c28a8d62870f185430c84390f9a0ee41da8ded1d263a942018d6f070e0f9c63d899d04250f9e3e687cb03ae18b43258eda83fb07342ac86e902fa119c21f84d50c3218540fe84370dfe372c76d8e931d4a2bc420083e71cde0e1e16383af01ee0e1c0de43e78f9a35bc0eb83c10b5213543df801707aa226444f87d10fc2228c42881af035a0ac41f380f5094600bc54346ff8f961f243888b0516221bfc30c860f0076479c069845a83fb2b940fe4b138fda065c415812883fb10fc7498ea50f1e39fc1e08dcb0c521f343e586430c8a0fec0eb82031cde005c1ea8899113e1f443f08855114621440e381c507da06bc0d68279069607f2588c7cd0f961f243848af98c4219f2578c7cd15e218ac57c4af18f9a2bc46b74b0b87720ed419a4ad78c5a2b5a52cc16501e5235e2ff8843904e250c47841cd839a1f2c52c817d08ce16a430c860f0776210c5e183510016235c620845b15ff01340aa48d78c32183c46b801908b61f2c3e68db900a201bc034815d196a2a4441f8283094603444cac7eb1021235e3e587cd1b721efc30c86150c1e181c21c8d730aae127c22d8051009a061c24285d91b29210e3e58a590c1e0eec1d7924e839b1f2c0ca819717862d4c57780e91b961bbc686417d88ce13543e5861907760ee41e3845707c22bfc0be819703322d4c548803101cd05f657f87cb039a153c6d4855b16a617dc2f683c709aa0f8423384570c1e181c1dd83af02ca2f0c0be85930b2e1324910417d8f9618543038db502fa15242a186dd09a105f63e587cd1b721efc30c861507760ee407d812b0222043c073843b02f23104548862906e204e414486b902fa247c4b28842839b1f2c57f87cd1b72119c1e685a90f7e18643038b0b11ae073458885fe839b119c1e68aff1616115c30783bb075e17bc0b285a90f961efc3078607039a36d42c9859709721d6c2708797132a23620e6c4d50f961efc30383bb074e07342e78da91882062c08780f2962312542518d951522120c24280a7161f193c35048d78b521f2c3df860f0c0e23bc3f388d712ae13843cb84b90eb616446da8b0d8b0a391a585c7cb075e0d441a78bc3070e32d257fc4d508ce115c3e687cb0f920ee41d786e91d821c4438482d70c42090c33e446789aa119c359c3c707c5143e57f884888cf2b943e487cd0d0601c426a87cb0cf6188c76086e90dde343428784671d15143e3e687cb0c3218543228643247610e4359925701e5119e3e586190c2a0f341e784371ae50f9e141834f0f32255c4ad87e70fd223bc49088d90bfe1ad427184670a1e0f9a584c12915a2057249ac94d126902a61dd81d5022a02a40aa4b07877606d408b80ab02a92c163e587c90c4a1c22581c1ed03752c063f983d695ff1f44468456f8ade12fa3edc7db000d2b9e095811893230f1c4c84a898c9a10445444a278f9a1f245138ae71b752b963e587c915c92bf6310870895f71f2c3e486d90e152be63188c9495eb45ec2444af18c5a31ea577c7cb0f9203ac074871095a7186430a843d0f9a1f2c5a88b5315a62cc2575c7c90f9636f43e68dbb0c32185421e8d750c5600946f24ae98f961f246de87191b552b9e32e8cb6944f1f345134ad38c5619347478a8988063a7a513c6590cbe32c24cec7cd0f96186430a84390c85264628183e280ff0c0439940718f92362c03887850f9a361403f865b0fb232a203fc78515be01443e587c915a601fa43bc43107bd20564ce81ae8f1f1f343e581f90c8901fe56f80710f0a289c1dd88150f1e0bdc00587d9009a01fc4c881551dd2045437180e905551e3e56f8a2722f61e3a40ac7851bce01c473583b9076a20523c7c8770c521f346c2861907720eec0728a8905121efc25186b9124a1fac479889112461fa44a087851c3e37243e58d890f92362c30383b5075e0e9c7179235031e2cd46138561062a05dc0ba874d0bfe1e3c1ce4ad380322b4c7728ae58db2461240ac2091cf6076c64047ef8fde205256fc3b900e21e143e48d8b0f9a36141d7824d1952196c3ea4add83b639e256bc0231bc9221e0b48e1c90ef01c443b87850fb121de03887850f9636243e48d8b0f9a36141dc83b51952196c76a862b0c5a355c6408213003200cc3ea87cd1b0a2a2425187850f92362c654865b1b920d3c14187bf00a22b4c068880d13221f9c4ab87928ed30f9c12bd1770c3d01c603882d710ed01c63b487cb1b121f346c28071190218b43c28a270f92362c44386e91af22b5c76a87830f1a3b8c12b8cd724360ee41d38ad9a2f609ca12bc7cb1b121f346c28071190218b412782570ca63b6412981d11cf1095e12787cb1b121f346c28071190218b46e38877050e0c4c3b480510f92362c3508ed904ae03bc9028bac95af1f2c3e680710c89221e3e58d890f9a36140388ad890ef06ec038c76900a2068c3e58d890f92362c3e68d850f7e01c46ab855d093e18ac43b8ca90366340c375834b061e1d34580893e90ef0a0c32d834f04661ae48fe887680e31da402881a30f92362c3e68d8500e200640198a8903320a2425180d1101a1f9c43b88871a0606cc654865b069e08ca443c071006a2cd40198a890f9636243e48d8b0dd62b5a038c7690f9636243e48d8b00e21bac3748d031af206cc077807f8c320eec1dc808100fe013407240718ed2))) (q (ReplayFast.packedGroup 6 0x36ec3df86150c1e03bc2828bc106a20e6441d87e7104a049407f8da707e213146c98db1092e10220b7c7cd0c320ee41dd8a530596002c02680e5151e25044428c3f0f9636e40758b510ac2065c02887c91b761efc303816f090a364c2ec80870bfe388c47786e90fce05ec6cf48659052249c4324a1d832e2c224a0c7c90f9a36ec2d885a9178203bc6cf49238f961f2427886d70e11223e1ce8127111e24864a18826913318641dd83b9014e0392442c7f10f9a294c0054861978216c41cc8ad1024920be447839c8fe30eec57f41558f9a294c0aa800a8f0b1d6c2ca8db082ab1f343e483bb07720e9c02687f104da05546788c3f010a2a3c034806700e21a0c51387851cf51fc63e487cd1b76183c30383af074e013470981c30676165c71387eb9aa21d846d847d188fe1a923c2c7cd07720e9c041826d04a233c20abc7cd0c32055c35246ff832e2aa2326c8271286203a0bdc0ef10760e645e0416f8f9a18641dc83bb01ca2a3c3038497090a364a075c17b0f9a294c005804d01d62f041728ae502dd0b963e487cd1b761f2c6dc86e90dd6367c0768d0a84ff2594442416f8f921f346dd83510b620eec0aa8c3f01f61f2c6dc87bf0c1e181c72a8e23027205bc6d885970eb6070c3ca8e7f12aa0bdc3f88179110a0c2c172417b87720ed41d783a702f648d2075c7c90f9a36ec3e580eb1b7105ee3e68a5300160eec3e487cd1b761f2c6dc8607074e01340c78c3f02f62f04075c0eb15de01b40358d9f00e21a0c65886e903c7197c772417b8326013400c80510f921f346dd87cb1b721efc1dc83a70b620d441cc883b0fce2184446864d196205ec64a831304fe0e741ba837106d633c40bc8d5104da06fc14f81e3034a342a0bdc7cb0f9a36e401a802f1ade2a3c140817a8c9b1f243e68dbb0b62064c028839910761f9c406804d00320ee41d783a700ce01bc5478071093a034413d828519e23254139826d03da17d4122417b8f9a1f246dd85b109421efc2ae819511de17fc2ea8da7111a20341a88615076a03440668019004a05ec5a8839d0a1a0c2c08881788813065409c85cf105e056a1f3c6190467183c22d41fd91ee20aa0e6d1571cf105f63e687cb0c3218540fe84390c86185430c81fd08722b940be87cd0f960eec1dc81cd143a35bc6b98d5f07ce3b6c3758d0101da2b4c1198c7b15ae2a1c56580e6846707f40e683b9076a08ca1f3c1fd0c2a186421c81cd0f9635cc1dc83b515e208ce109817d0c2a18640fe84391abe1f2c6b98ae504661f44680423383461f346b787c90c32183c07781b317521a0c65381950b620d4422d828300a208cc904839883fb1f2c30c8615078e07f421d83df07c2115c27983e71ae6102437f864d1bb91bfe2058e9c88130ee43e587cd1b72186430a843b1ae60eec0738a910512066424f87bf0c1e181c74f8de51d9a1ae42048025124224945a987e70fd603b4075883b11e634345e1834b0b6205642c985ff0b0236d21f3c3c70c32181c1f384850906193c37f47458f9a09a435046ff8f9a1a84056800a87cf1f341f384678c9e1a7a1f3cae503fa186430a843b078e0f841dc83bb07be115c07384670f9a0ed41f3821304223adc37f8d6f1d7e1a2c66a81cb0f9a1f2c3e48ec10dd61ce46808ec503662be439746ff8f9a18ac547864d0f9a3a946ee86eb004a342c0768b508c9b102c6f044678f9a356c6c98a8b0c56379476d80250dd62d0c0768d0487cf186430a843b15e23ada0fec7cd0f96190c0be87cd0f961f2430a860f0c0e07f46d0818909e619ec32885911b6a3b2c15acb0d1d5d07f6314817d0f9a1efc30c861507760ee41da82b503fa0f9c3c284570312039c6cf8d99151a066425182890d72248449189250fce1fa43f58957104e250444884671a0e19343a286ff062a0c2c5a381790fc3044428646ff8f7e1854303874b0e26152407d81250dfe2d1a3a2c7bf0c2a0ed42b08745168e143437fc0e9021e04445d98c2f02f20d441b8839c8c9b1efc2338d070dfe1e641c783510e9a2ecc2b0864c8dff1efc2f885b10e9a2ecc18a864d81d22d1a233c6eb061e0e1c2f8874c87cf18a41e683c715ca1f343e587c90c32181c1dd83b9087e1a0c1f185f509e6120c32284670c9a1f9c4908dc507ce039c91d86ff0fa31bac76046ff8f9a1efc53f8ab51a150f9e3e487cd087e1a0c2d687cb0f7e185430383b9076a014411f844d041222fc3f5883f12ba0e1c1cc83e70a861504180872e87cf34240778bb687330d440ae41fd82fa0ad431483cd078e1f343e486190c2a183c30383bb07720f9c0c484f300e21a0c33d85f50b5a1944241859108ce19343f388ef124207f454080e683fb154c3e687bf03fa17442ff819907321ae454741fd9b1e2a2c0cc81fc8c9b119c2d688bb0889119e3e6849b0922364a1f3c507078e1f343df86190c1e181c1dd83b91b3e0f8c22b80e7151a066425182890d7224943f588f303fa366c2678592856b18a43e687c90f7e1854310867b0cfa06245528d9f151a066425182890d7224943f588f307ce366437182b487cf185430386e50dbe15021c3c6eb15650ad6307860703fa366c372859083fb168c15a41cd95121934741840b1d1d05f63e587c90c32185430384d508ce05f40e686e903fa10e41c387110e12267458886d30dae2c2c2a08af11d3e) (q (ReplayFast.packedGroup 6 0x1fa601a8b548e6734c439985588fcf1f2452e800a8e9316c41cc87490f310aee3e687c9057601c23c2c0bf0f92196c02b8bc48ee30f2420f83de8ab31f2457485591b551d264af858391ee21022acc1011c650b961728bbf174a05145ba42e585ca305c09c8d4c8aa71b6416582ac8a370f6c23144e38f92183c30385970b261944370877681d71f343e480710d06289c07543e7a4021ae21b8c41f00750c2e05f87cb1aaa18b463742e5827e04dc61e41558666087a075c3b9075e382412480eb14d2017453c40eb80b2016c5c240bf8f9a183c1dd83af01d602fc0b28bc0829f107c01c40bf81d61f243e68dbb0f9636e430c83bb07720ed41d783a7017e03ec0aa80e7246a2a3c5a8814f00e201646e88023192a2b9470686eb1a1648ec15dc683144e38220a7c7cb0f9a36e41dc83a7075e0ed405f80fb02aa48d45a883150ac218641dd80eb01ce2a3c3e48dbb06a216c40a786e91b3e0aec71e8d6f004a0b920a7c30b0c3203ac307845f0cae1f2c3e68db907720e9c1d783b5017e03ec0aa923516a20c542b083bb01ce2a3c0a787c91b761efc6f68aaf1c1a0094011862900ae35bc64a8cb11c7a2c2c07c430b8c3203ac307845b08be195c3e587cd1b720ee41d383af076a02fc07d8155246a2d4418a85610776039c54787c91b760d442d881950f7e185430386e712461e644ab87e711de24fc3a487130a8a369c28c851b1c0a378c06485fe82ab1f243e68dbb06a216c43e58db900320c2c6cf82bb02aa2d442b084e285cb06541f3415585761f243e68dbb06a216c40ca80eb0f9636e43df86190c1e0ee41d782e501da342c0ac883d10821fa43f6888312be05543cc81a30cae09341b842bb817e03ec3e6860f0c0e0eec1d3818b187e04dc09c8d511b62165c2c987730ee20aec5a882e5233e3b02185c0bf01f61f243e68dbb06a216c43e58db90f7e183c30383bb074e1ba42ac8553031630fc09c8db10b2e164c3ad84b90f2a256c3f4830a8aa71f2c3e68db90ab21f246dd86e906a216c40ca80eb0f7e18643078159107a21043f487ed11b2257c2728799079a116c0388ae508823832271c195062a0f9e0948ad102b105f632b817c8617236427142bb8f9a0e9c30380bf01f60eec0c58c3f14a6185407f80fd1b4e05e426285450e56189a05fc7cd01d60ee41d782bb017e090c65840bf817e1f9c4ab83e704460c2a1f3c2bb01d61f341dc83af00e20f9c1268cb1144e017470443e785761f243e680eb116d0dc622f8a2700e10c2e3e487cd1b760d442d880eb0f7e18643078607075e0e9c22f86570cfa1e5c328859706761faa15dc1a3017e1f9c44087c90f9a36ec1a887cb1b7205541638d0a82ab1bac18782ba81df16c4060c19502b902fe3e681950f9636e441280bf16a2158418a8124817f1f3405f8d0b01820b941658e30818303ac3e6861907760ee40608a8f0256039a060c7cb0f9a36e40aa8da70aa623bc42287c91b7616c40ca80eb0f7e03bc1c5830b02f204340958c3f0baa17fc0bf80c501823742077c93f0f9a02fc68587cb1b7205546d3855301de22343e48dbb06a206543df839d05ca1d2438c8179021a30fc1b5829f1aa103be3e68395050a0a0464a8cb10f961f346dc87bf05ca04ac077874c82ab1f3405f8d0b127e22343e48dbb06a2065407587cb1b721efc30c83bb0772043c0888c3f02f20c2c1b8839d05ca04ac07680e71b3e2a3c2ac828505021d3464a8cb101df18a458540bf911a211441287c90f9a36ec1a8819501d61f2c6dc87bf0c320eec1dc86eb061e03bc5a881550bda154c2ae8da71ade160c0878111187e05e41b8839d02fe020c0718a8f07ce1f3430a83b5071a0a1405f8c9502fe00d461f810f0a190f9e3e687cb1b7205542ae8d6f0aa6369c2f6882501de2d44187888d108a1f246dd8351032a03ac3df8df9021e044461f817906e20e740bf82850186325401a8dd082ab1f2c3e68db9061e1f246dd86eb0f7e24fc3a6882501de2d4447781550f921f346dd87cb1b721bac1f3858395ca38c21f3c6290f961f346dc830f0f9236ec37582b106a216c40ca814f01d61efc30c860f0c0e0eec1dc83b50256039c547805915be10246b78af10942084c2ff81a301ee0aec1f3888309e61fa441e895b02b21e542c187848813186430a843d07b603da0aac6290f961f346dc830f0f9236ec37583510b6203ac1dc83b51bf22b3c09581a31ba2084c0f08c9481df0c3c0ca8561024903ae3e487cd1b761f2c6dc805101d62d440cb8561062a055443087cd14a603bc00541e3832e16c41cc40ef8f921f346dd87cb1b7203bc68586eb00d601b4658868300e22b940f141558f9a03ac5a88885187e03fc6d380fb0f9236ec3e58db901de342c375815514a61854303817b0a8a1b940059249178201ac0368cb10d06467c0f1807082f71f2c17c816f8dbe1cba077c0ef0f961f346dc80eb16a20c542b0819700a21f246dd8a53058e2504005804d02de04a441288270fce1fa441d880f07322f04035806500da32c4547807105021274068416f8f9a18641dd83b9076a006410980e5192a008c54740ef8f9a0b2c0b780ef1b3d05be3e487cd1b761f2c6dc86e91d8103be3e587cd02aa190c3c7816f083a18641dc83bb14a60b2c005804d01ca2a3c4a08885187e36e40758b51062a15840cb80510f92) (ReplayFast.packedGroup 6 0x1f2452e800b00fe18641dc83bb0062039454981a3074e02f444387f112ae310a443c1d715ca1f243e58dbd14b60ed41d38dff1c1a004401687fb111222841ea83d7087e1bb415d923d1a1d17de28f80a90f922974005807f0c320ee41dd803101ca2a4c3e58dbd017e18541da843d0422326c0dd81b90c5a03b470e83e3017a01bc703451f8c320eec018874b0c2a181c1d38adb087a17dc1f8818d15b602a43e48a5d0a3e002c03f861907720eec01880e515262b943e58dbd017e310c08e83010baa02f40428cf50396326c0dd81b90c5a03b4703806f07c517de56d874b0152147c3e4861907720eec01880e515262b943e58dbd14ba365c1fc810f0a7e310c04385d59c46387439c8e2481531f2452e851f001601fc30c83b9077600c40728a930e962d5401280231aea326c2ea8b0707e222140e580a88bab1f2430c83b9077600c40728a930332147c07d87cb1b7a158418a8125105623dc494807f0046326c05f84a305121efc30383b5074e084431486b70d0a09d424488848a3f01fc3e4861907720eec01880e5152606643a583e50c2a181c1da83a70266063c5aa8c43004a008c6ba8c9b0a3e0fc46cb8885010e383c07e8bc71a61147e3e487cb1b7a158418a8ae5076a0e9c6d580ff0baa38c4092882312ca237428f87130e722ba47168d3115b60c0a03fc0310e961f243e58dbd077618541da807f02662d542b083150bed01fe03f8adb110e241620e8992910f01fc4138535104e1f343e5864503ae37643e48a5b108237c45748869a35e071a432c9050c3d210636e8840904f376c5728ded0f9218543078de30f0b141426e8da280ff2b946f687c90f9636f405f83b9076a37943168739193637c4108853f00fd17de05f87c90c320ee41dd803101ca2a4c251828903321f2c6de83a7023e04a437f882b11ee24a42fb86290c5618b45758d7519361e1434282731ba61f2449245f7817e1f2430c83b9077600c40728a9309460a243a587bf1bca1ae44c9841d0f7900c60d187c90f9636f405f80190bee29e441380330062326c5aa862d062625040cb856110ca04a2413c5f70e96107c0398a7900322b943e487cb1b7a02fc3df83b9074e2a4c0cc88690c5a326c01a81ed16aa209c73f83150ac204a437f8e2310561ef447b8929110e1ad2413c7c90bee1f2c6de80bf10d218b464d803516aa07b454981990e96107c0398a7900321efc1dc83a70e861d0409486ff1056209c47b89431252203c06787bd0d6a1a1413a892584b233d23dec0510f92186430786570f7a118c5e2888d80b2362a434c7c9152606642fb807314f200640d187cb1b7a02fc3df888d0d0a1adc492892b124e225c41488691282289e64d803516aa0c5456a49418626079a446c74b0bee109c1dc83a7108a07b413981d0908b3b6470e87c907720e9c4228e788bef00643a583e50f921f2c6de80bf0f7e0ee41d38d75093e18ac2ae8415116a23dc49489931c3a17dc549803b051207b435b8e79110f1a14422c25b110d17de4c987c91aea29741dd86190772038c44685f7108922363a587c914ba22341fb45f78bee0f7a422c0bf0f921f2c6de862b15ca18543078e8f0a0a21146d1488d8e96264c05f87c90f9636f46ba862b14ba14d400587ed1c5921163e48a5d079e17dc6c547eb8dba46323a5c7c90776181c1d38a270f9218641dc83bb0e9603945498607090a365c0438e188e971f243e58dbd017e00643a5862b0c5a35d464d8a79006a00cc5aa8a93062a158425186ff0f9202fc3e58dbd0e9618ac6ba862d193600cc54980350c321854314843714f200643f581ed111a1a143c2c051017e128c3e487cb1b7a2d542b08315032e1efc094882b11ee24a435a87bd178a1e1402c8cb71b1606cc1ed88448fd7014405f87c90f9636f43a5862b1aea18b464d8033152600d430c86150c5210dc1dd860f075e1fac52c48458f7a03e23f5c0510f920ee41d783db1b16016c1218cb68e971f243e58dbd14a61fac529874b0f92211454981990032250447b882b0f9636f45348c9b006a2b545aa4a6983ae2a8a4a0c7c9108a2a4c529874b00e629e400c87cb1b7a02fc3df886712521adc342888d037e07e464d831303c9211652980190f921f2c6de83bb0c320ee407180330062326c5aa83130f9225046c587cb1b7a15840288a5d001601940338bc5196e16bc42249418f9229742fbc069001501d62d58a1c80e700643e487cb1b7a02fc1dd8619077217dc2f984a309362a4c6c580e3006600c403a807300a2326c5aa8cb7178a0c4c422c34d14391d2e5298a79017e1f243df86190c0e387474f8a690e961adc24a84851b2d1d2e00c87c9124a249c3a58b55025625023a5c829128a371c74f87c90f9636f43df86150c0e0c542b0874b024e1c4c28e80fb108929e605f87c9050e0a2464d8033152529a63e486190c0e1a14235848b1b2d223630c860707720e9c4464a5393263ada513c18d18851f6670887c90fb232dc1158e1e92af02141368cf492831f2430383a70776063c6218e1d1c5a22de0b48e4c911b122c13a8884910f09d467a48858f92365c05f8cf50d161f246cb87cd19ea1a940448e20910724a4440c8f71025218614484a3019921162a48daa90831f2c39644478b42111a41dca9315ae326a3f6c7c90fe2013462188871c991fae18983151936))))) (q (q (q (ReplayFast.packedGroup 6 0x20446c7875f1b19209e72388138666477a408c7c91a7635043ae8d3e8fe30ccc76547ed806233ac3b08cc68fd3327c3438c9c8fcf32943af8cae8fb31a3434580be8f7b187c8bb83ea8f0b33246ad86891ab11d2e0b4809b000e46744034733832a0c4409446b7804a0a0402b86fe8d2332fc8cb8ce28bef1a44316871e8bab457c10d455985e60abc1bf81148a3f12dc14e80e489370d943d44409895a16d430e43e38f8e1ada1ddc4b501c50da638385bd0f4d0aee3e483230e061d52119c3510f2d0736300860508bd06262b285e3094e18720bbc64f0d4d05d633c83e282bb066402c85af02b903ae0ca834d00ae0572039c6d7079613d4268405d862a15842ff8843024900c602e8031009a1f9a02ec60f0c3201cc22d805c80ff1b6c3bb405d8f920eec30783b9075e362c03f8249196e0aec02e8165178901fe05f87c91b16126c03f87cb1b7a1f341dc83af074e195c34182430bea03ac54981750066080c0f68d7504de18ac0e68cf482eb1f243e58dbd017e1f3464d86450c5a3ada075c07f003200c404187c90f9636f405f87bf03320a240678813102223dc493892910522af4315862d144e35d203fc0730f921f2c6de80bf0776186430a83b9075e039c54980eb02ee09240ba843d00fd05de3e48d8b196e016c15d41758f9203ac1dc87cd075e0e9c34182430bea2b6c1378cf522da39da075c619046601ce3e4860f00621f9c1d783bb009a05945e2861907721f2c3e6807302ea039c54980bf032a020c3df862901d6195c55e892911ee204c4308057196e01646c589050c2a05dc3228189247603da075c6190c1e0ee41d7824908be03aa0bbc99300e505d6218864282670da40e3407380e61f9a054c199015101ce039803101061f243e58dbd017e0eec30c86150c1e0ebc0268165178a065475b862b0c5a35d464d843b0066006453c803515262d5425180a9862a15844cb80ce80e71f243e58dbd017e01cc03fc07f1ae901ce20f83b507721f243e58dbd017e02a43168c9b042200c40398a5d0776183c1d7917b02ca1f343e483b9076a0ebc1638ec9037a102417b82490cf6188415540a98062107c03987c914ba0eec30c860f07720ebc163917b01ce381c5498165178a1024446407380621f243e58dbd14ba02fc1dc83b5075e084c64d862d1cd245ec7038243045232da018c7c90f9636f405f83b9076a1d2c01880730152241470e862b0c5a35d464d841f042502a6039874b15ca1f243e58dbd077618641dc81330fd617540548a9301ca109c4c940a980e600c46e080bf0f7e18a405487d900a2195c4308883157904ce0398e1515ca388c3e486150c1e1e1470d40a980e637dc3e483bb0c32183c1d78165178a016422d8d8a80e70eec30383a7031a1d2c0548073084e0eec3e486190772039454983a71886021467a826d0f92310c054874b0c320ee41dd8073084e039454980871b2e0fc41da861502ea04cc08e808519ea072c55141758f9218641dc83bb0e9602a4039842701ca2a4c20e80310c2a181c1da83a716aa05d44138023193608240bd8177031e15146218559010a34c40e58cf482ef00c41da83b90e9602a403984270f922d5430c83bb01ca2a4c20e8175104e008c64d82090c0e0e9c17b818d022905d63e48b550e960eec30383a702ea14d40c6811682eb1f2430c83b907761d2c0548073084e03945498607076a0e9c0c78c43010a021c67a8d9707e236ac42080ff0ab2375c69880230606072c64d4073815200c43a587c90f9636f405f83bb0c0e0ee41da83a702ea18b464d8213006600d45498b5500e6063c6218085010e33d46cb915507e21cca039c0bf00620ee41da82130e96107c3e48033152629e403980190f9636f401a8b550ac20c5437f87bd0f7e0664094882b11ee24a435a8685041629741d3800b02ee455444283f1160d05de13981d482eb02a401887c9077618541dc83b51cd205d45aa81771bca04cc109851f15ba326a0bac7c90f9636f42b081748a3f00c45728edb0f921f2c6de83b9076a05ec17b8edf03a61cec10981750fd105de3e483bb0c0e0e9c095818f1c5a22dc621417582ee0064039817482ef00c43e487cb1b7a02fc1dd861907720ed40728213107505d63e487cb1b7a0c540188e691b8e0fec3a58a5b017e1efc6f2812914f2107c4158e8f11ee005c43389290d721adc34288450c3e06fc48188fb03ca23ac4a5889f10920f5432e81ac81531d2c1f287c90f9636f405f8d75093e18ac2ae80a9082a22cc49388291326371c0ba8b55062a04a20bac7c902ea343c05f87cb1b7a35d431580a91326371c6f2849f0aba1d2c1f284151162250c47887bf0776181c1d3812b01da03a40c78e2d1b462f1462181770b5617fa0bac0a9017e1f243e58dbd1aea18ac4c98de50062371c5728edb1cd2127c2ae874b07ca10544598927105222d447b889314ba1efc1dd86190c0e0ee41d3830f056604a45aa812b0016063c71687ed188605d4071839d05122a4a054c7c91aea00c43e587cd077618641dc83b50032039454980271936190c10940318f921f2c6de80bf006235d44c9807f8c563ada018c0a9023e01fc3a58ae50f921f2c6de8a5b0f9a0fec2fb841d0c8a075c0188e231c2a004401687fb111222841eb86ed058e343a018c7cd0bee1f2c3a58645083a147c1fd80a9023e) (q (ReplayFast.packedGroup 6 0x31060f981d0987f20244394c2f8eaa1912613c4d50981308e171810a983b107c54f4bf588320fd23bdc41d07e91de63bd86210ef124be0ed892e97d712941ef4bdd801e47625edc25117ab0b8c0e44847908e0e725e8c25103912f3616f82db11292f2e46388ee979310741fb4bc791fa187c8ba91b5097e47641e883ec978b095c1f64bc1953e0f7c2b185bb0c392efe3238643064e2ede2b3875497670fec5d6c4d5153d2ea60ed91ec974b0f243134b93865646225c2c25104392e0e20083ec96eb1f041b98a810f752d56069803a96a704ac01e4b5188160fb2581c2d716052d361118b4d03ae06e25a6c43f0cba0f7c1fd86369693194c1e391ba968f0bdc1554b4583da06da5a1c7390de925664ac861e96830fb459fd1c5097d2cf6084881d0fb52cee0958036966f00448ec4b358ca62cce1e491ba966315d407a42d185a206f2597c4550d652cb627f86b2965708ac5904b29953e0fec1f64b2588060fb2591cf13002240a2590c1e1125f003c0d647d78a0e25923e7c7d70f9e45948d0821f03620cac4974b1d83ae074258bc26903a12c2e0ea81d3049e075c5854b0d88ca0fd2585c86f04392b561278ad496130bdc0ea4b078dc60bdc1574b05843a075c57fc24f03a12be600981ac95e30f1c4694aef8e7223f4575c9350e412ba632983c911a52b7e1aa82488d63137425f42258d6208943324aaf825603ca540c8f512d9259623281b492b346d425f494d8fa645d41f6494b897e46dc1ec494386560ac449bc6e3055924be15882ac925b2afc4774917878a245a0c3c195030d1ade25086b680bb065c02e4749832a1d22493c7c3155d246e1e58b2a922b065490249098d0a2a0203ac55b00e923de0ca92108e67156c3994175878e05d2119c7c304650e1e3e28386873306541cc417d82fa00c2182c7cb060923ae18f922691cf1f2c92143d387820f4a1ecc3c107b11d363e2874c82b706540ad4159832a05623dcc7c10f711eee3e087ba8f6b1f043da47b78f821eda065c19901950f5e1e083d687ab0f041ea47938f861e4a1f4c3c307d10fb61e183ec81a3066406840cd8332033235cc7c70d7104a60cb8128824b065c0924123832e048a093c197024d1e563e187948f331f0c3cc47918f861e423cbc7c30f2d1ad63e386b4919323dc47348b591ee2322444c8f71169211e47b8846800f22240034837911220da410c88910411fee44487fa906b23ac41a481f91d6207a400c8eb10011fe647587f8918f249c46348bf924e22fa46cc94311b122c64a188b091c3256447048bb92b222ea46fc96511bd241e48d892e9067246c4194903926e24523ffc9370ffd23e64a689088feb25343fa48f3929624b2478c94b120d187e481861e8bff23e42ff48ef91e617fa476c8f10bfd224e47785fe912323b42ff439d91260e723f1c8910739001e3f180068fa71f4c00344bf878a12fa261c3c509850fbe1e3917a819f0664067419387860fba0bfc19302fd0da63e4836895bb1f2c5ee449b8f92126a1ddc1a1077521860cc8860957b1f1c55e433d833a0cf2183c19b060d2b5e2568e3c81cf068407340e18342038206fc1a101bd03960d080e487bf0f1c1ef40e38342038a0b2c19d02c9063e0cd818e8317066c0c546cf8f9a1b3a366c7cd0d991b2e3e686ca8d931f3436444cf8796133a266c3cb0999132e1e584ca87bb0f1c1ee43f787920fda1fac3c907e913461e584d089a70f2c26947ab8f921eaa3acc7cb0eb11d5e3e587568eab1f2c3aa47538f961d4a3a8c7cb0ea106360cd818c8f531f243d447a78f921e9a3d2c7c90f491e8e3e487a28a3f068428f4877878e21da431c94310c522561ce85ff1a2e225256ac6a90d45215642488549233274c0d6488b91160e7244bc39d112e2252246c04d01a601f21fcc3c908fe0fe2243c61f22ce246213bc48d0c0a121a138c271074609da3a5c0470e9526763c7899c82670f0c099487f92ca21fa569c1cb0c892b3e8ba884a9597075c4344ab59d8a14547574a8195023862559c3c304ad20ae3d6894e80ff1f2403f4811902220ec3e4882a9553011c0b49212901323ac4044aa58a3a0fba551c7cb0f9235c43ae8d64900f24dc0b48047100e026a549c7390e412a463748ce09273246c49c495192362542547c7cd0f96312c66d862d19b12a36044809114d92a2e1d783a703860cea540ca811d7d2a261e183ef150f45d44364a8188d63a721f5c3c307d529fe28781b094f31f2c05f8db50c5a323a534cef50e723bc2420c60f0c0e165a0bcc84110761f240bc88410ebe34a252ec7cd0f9202fc6d7875f1a8d23fe3c1861f0eca47e447f4845878621123c2c7cd0f09296649b89189093252c42481ac94a7457444d47678f5a1d9a513c43f0cf5253e3b39171129d265e0e487df800e1f7c42e49578c3e001c3ef890292a7365466d86891b21250617b811c9167145c459492588ca093c35248438f9a1f2c3e48842922f1d9c8fd84c291f70f141c948dd8c5a18bc66948b78fb21f3469e86891a8121d643a87671112254a459c3c307de229600388a5129a1f4a44fd1ab098522361298e808d2b1eb434a46918f961a4444687170e2a32f2446c7cb0d2205e438c8ce4910f476c1104885929a245a422d1d50391210e6db8c930c6235b2420c7c902f2344c3ae8d1490771d8c3b080309057) (ReplayFast.packedGroup 6 0x1c5c6244a91958a32840ea82531ced22363e582a30e5e08540ea83c90c4e194439c8a911cee33a447e89f5111a295a674cced03aa221467486951d9533a649a88f9111a070438e8cd5999e18e2446c7ad1119254e67687cd0f96254a562c215161e2b143f582f905b23afc7578e77078a32e61298392958b2c3c75f82a305b22a443e587c9230a3b02548c21507920a8c3138651120a1f2c75b8ec51d961ce43d68a5715212a663438cee95231ce43d6871f150f24e448042a3842a1f343e486150c0e0ee41da83af0c4219ec33e82a303aa074454c8457048648ec0f686df0dca0bdc2a2850d07ee0f6c07a472b8e562a1a151ce771942094c36f87c90f9a188433d8a91042a0a8c0ea86150c0e0ed437282a105ee15141fb841f07b6143407a4a91958a328454886df1d2a1eb43718e9895230a8c0ea8ac50f9600c46798a910db23a4a548c6eb054232e2151cac5042a1f2c30a860f19d200c467982a30fd61b4c5488215120a3adc627c9050f9633cc05f83b9076a313a151c7cb19d233cc05f8ac5042a0ee41da82a31d2a24146278ede85471b8c6748ac5042a365448282a2989f18b43158c4f1a1a3352151c60f0c0e1b6437285911d821f2c67980310dd61ce465c8ee305461fb26cac7cb19e600c430a860f0db21b94548ce930a0a2a42674c6e31d96328436f87ad1d8933063af8ce897ff0f148d584bc96332c6407f8bfe9957005c0d64ac5879a2a663e687c90c4219f433d8215079218643078ac508b52a3e1ec89990782187a543c6150c0e1b942a248b78e721fa647e88f90c7108565878ebf0f961f3410a864503ae190c1fd8619161e181c24183b9075e3a7445b8e670fd2090c54387d904b238648c5919b1bc202ec007802b07d61fec4564a87875e085445b83b90fd2090c1118e9d0f961f3432183fb0c322c3c3038483151e39dc4ce83ef1c32242402483eb150e0872547c7cb0f9a19141dc83b5037e4734104918b12111fa610a88b71cce1f2c3e686430c322c3c30384830f921854341867d0ca23b2c3f482291c06115c4ce84391cee462c129890919811fa63e687e8916f1f2c3e6864503ae190c8ac87c90c32185456d82031cee378421c8253038a217442c91650f0a1a0c22b8e03008a00348ec4785844608fc6c88e02842b456430c8b0f0c0e120c3e687c907720ebc75f8da31c06011410a867d0446090c3c28d1f1cee209e1298a988f0b3a7475b86190c2a378421d840b0f0908566d18e03161e3afc30c860709062a3c338882704a632ac73b8215045222dc73381d5053e06f2413c6511d9645644134a8f9b2a18846d18e03008a2c3c75f8eb71d3a456430c860709061f343e587c90c2a1a0c11183df07f610ec6d381d11cee094c547821d19da21b48ba915d07da072428387190e5a3b126d3c3af07721f343e486830486075c0f68d3f1ced368e5878d951d7e186430384830f9a1f2430a84570cf60f7c328843b1d96462c70c890904b233026d0cabf12d5367e2bb832b0ef1366e4078d99924204a2589cb130739337e1d783a7067533063e48cdd19be0ebc1d3875f067633026cbd165044133b63ec87cd0f9633b43438cf29b2b186458786070906185421b8ca10f0a364e75b8e9d08023a2a668c60f08b619ea656cea71d3210047714ca1961e3afa3f4ccab0fd23282655c7d90f9a32ac3448cac8f0b1f343c287d919a21a1c66a4d91808a08726c7c22910ca214c57c4b0f8f9a2c3a6c6c31d0ead362e0cc88ef11da265449080cf072a04a26c4c16506ba03d26c2c5b30b2d35fe371920a9afb0d841244d7983ee074a6bbc2910d9935d61388273051a074a6b8c385031935be2b5856307e5359627b8d6388362a7a6b0c6ab18de19926afc7390c6935761fd86469ab70ab4155832b05b2458a6acc28f01cd355e311800a9aa314540c94d4187f60fda69fc25323d934f63ca8d3995562b8a699c519097d34c616c81d29a5f07bc0e94d2d88be0fbc2444d2b85c6071a694c50709aa133a690c5e70319347e0f681d09a3b0d6c14583bc9a3707b40dc4d198e7218e268bc4dd0ded345639c86f29a23338414d83df1a1f12bc60d4d0d883e0842685c2970d9934261638d07840606ea682c7211a07075c680c7370c9133fe49c885a99fb1aa431b4cf985b2071a67bc223037133d60958038984714646114cf18a2a0fb2675c4a907e933960f781d0903320643dd4ce385920aaa670c6d105360a5c0dc4cdb845e018266bc76d0e1d334e25f8ccf87f6141c1fb4ccd8a0e064a610cc21039d332e27984ce999310c454f4cbf8a6a0d1c1fb84a707ee318c212858e996f1b8426884cf0a42163a658c47517e932be2cf83d899530d7c3d54ca7863a1d52651c47508420fd2563cac707a9327e5ee8850993b057c078484d909a459410f4c9b883e0fda64ac1d723d9324e32991a4991f141c1f64c8b89e22a7a644c6e1084210942c78c6309a214b4276861c990f13bc2684c8389d62cba640c4f3153d31ee193875498f310fc359458f8b1a163c30e4c778d52198a63ac653174931ce20e83de98e30b8c8d14c6f92262342634d0c904a23fea633c4f10d653196370862698c71b842694c61a3820f5262ec65311a5316e455819298b307dc17781d298af12a43664c5585621c42629c8ab07d931463298af0989b1aac31b4c4384c2))) (q (ReplayFast.packedGroup 6 0x5e42bb87751d3a194c76284050c561cfc0bc91590aba18a44688913044a1bee1fd83df1b25089605f85cd00fe1efc21f8ebb1b8a3afc33082250cca1ecc2d1834f112905e603f8ebb00ee0fec31486190c0e05e421f83df1d961e1c6c98e8b078211044808e0323660fdc1fa85070df63abc37086270ca62bd23c3c3c91b2505e603b8ecb07f601fc30c860f0f0e116454f84d50f123b0457d8923120205e4757478989aa1f2c39c8ec50db61cb428384f317fe3aba3c3c0771d9618ac1fd86290f9a1f2c3e48a1f1af624041ef91b31b263a2c1fb85070df63abc37087eb098a1c2438ecb111d891bee3e587c9097a1f6426a91cb1d8101de37d8077017e1d743ad860f0c0e0ebc1d385970676297215ac7cd0f92183c3ad86070b220ad46d746fb8f921f3403b875b075e0e9c37d833b1a9d1bee3e487cd00ee1d6c41d88411b5d1bc63d6871c8aa331bc33343cf91e6234210ac1b3048901de315862f00fe1f2c3e486190c1e3aec03b8e8b08b20f0410a8d870cba0f3c432890110a6241c65586f11cce1d1c760421580fe3aec3ad865900e21d7442086fa80ef01fc75d8dc50c56127c3ad83fb0f961efc30c860f0c0e267432d87870f121e0c32c821515f63b0465a80711246240454f845f1d5e16448d984d500a201dc6da8bc30b0a15fc0ad84bf24061544449499d80fe3aec31583fb0f961f2452a890111a2241c4898a9f09aa1bc476083df087e199c3a3807f1d7608ac733421580fe3aec3ae878315f63b044918eaf120246cc6138a9e80ff01fc76586510f92183c30386e30eea394c2c9407f842a01fc75b87cb078a0efc1e09159133a3abc74587eb18da3b143138a570f5a193c75f4215a2de459410a8a798666391a10ac215049e28468bc8e46933b0f144c9c6e51d5d0f6600b83d88beb07740e2417d87f61f2c3e488430c5e18ac64b407f80fe0fec4c9407f842a0ee42fa807f120a0e9c1d787cd0f9205f433e867b08ae090c56d826f142211941278e77239a3a720bec07f0bea1f343e5864308621914482821507720e9c310864f0ca209bc0e5872f1d8a3b2c75f87ad02f901fe03f8eb690f3013492c45f580fe3adc10a824f0f9a1f2c3e486190c2a0ee41d386450c86075c43c899d087209bc101864f142217d433e8465087e088c53c8ac71cb2473472f4a79933a3a0c8e68e7290f3323421f8e8b14f22b6c1e088791ccd2b1e00b8ac6991b1f2c3e6864514f22b6c0eb87c90d06088c74583c11cce2b962878caa89c7005c5854179a366130203fc179075e0e9c03f833b02f60ade0e18e7680ff05e410a83b9074e32340bc807f02f629e203fca1102f2334403f8cdf09c618a410a86190c0e0ee41da848504d2082c15b8ae5078e47da66fc215049e1f2c1dc83a702f61b7c1378e8114f21cb43978a111d4e141c16c8465108933460bc821507720e9c66844e389c60c2a668c64f191b05ec1374aa3838a289e8eb891094231f342334179942205e45138eca95230b6415882aa944f3a2c1e0865115ca0adc73380170fe61f343e48a2707a928460bc8ecb078e1e1632891ba82f32a8c0bc878506563b141e38a9122ca45bc6368a109523085412787cd0f92088410d804504462a447014a118f960f1452b8eaf0f5a1b9475f8a0f8c9e189a3c2c215049e1f343e587c90f0a3b1439c8a110f5a3afc32785f50cfa115c1118e031b2245948b78a0f0ebe29523c2c78515f70f1475789231d811e163ad8215049e183c303886510a61f94760892315f6164411187850616087473381d7000206b2636c3c51d5e3b144918b118e723b0257dc7cd0f921a0c1ed8b1094233b14307875b0c0e33442c887cb14ae23f449a871f0dca46220bccaa30eb618a410a86190c2a10dc53c884119be0c2c0e58179142231b457d8d0c98db1f2c3e4883b0eba354c57dc7171d8928463ad8cdf108233445088a4b15f528463ad884119be334441d8a1115f72bec39c8ec4861731b41854a79842a1f341dc83a704de09b4327847f0d3d0c2e185883b14f131b63e687cb0f92323441d875d1a9e354c3168c6c991b1f2452e8d0d0c5a32343af8c6a9a1b1f2c3e48db30ebe3522668c7cb1b6a20ec6aa42b78f9a1f2415b4ae58f9a1f2430c8cd095472b943ad87cb0c1e181c76287391ae6165c5514ae595ca3b02679c7c91a6a35a43af8d66956b2ad474e4ceda31e0f5a57dc215049e2344432918f0fca3a2c7608ced04461e1410e8e67000229fc1588afa99db1f343e48683162210fc26a83d299d3368435a4cc18e721c72650c1690135313e45583ea9893075c1118caa90eb21d4110487192a221c242fc40110bd2c3e28386b0911b096c0e247d989ba12f2151c6e9160108563ec82a3042a0f2431386511d95204612981c48fb32c3c75f87d90eb61f343e483af074e0cec271881110761d746a78689198920463e48a5d0d12312466147d98eb60e9c1d7833b0fb11fb655588928fb3313c10a81d1111a0a8c1e48b0f0c32181c1568ca109c61fb43ec8af5102132863e687c90c32183c22d923b0d05324655e888310c1313e3ad860f0c0e39dc12985970fd931263448cc0958b165c2694a9188ae1a0a446c215120a3adc56287cb05461cbc7628ca1042a2b140ea83c90546189c328890507720ed44468a91189e1eb47788e810e8e39c410581dd1922) (q (ReplayFast.packedGroup 6 0x3aec01887cd0f96191456d89050396399c745822b09c5055e39c86ab149900c601883b9074e09bc0b7803102ae11fc0da8507049e39dc1c98ec502f20d1c71582e30392216c8ae91d7127223f415b872102fa3ada0bcc16f006205e4765824f1cee1f343e5860f0c0e3abc2c883c523da075c3228eb715160c2a1c9c16f0062055c23f91c90c42093c73b87cb0fd61cbc75782d911f50ade0b7890503863a2a0b7c031049e39dc3e687cb0c1e181c1dc83a71d3a01c41378eb70c8a190c8e681d707f611940e291c910ba188432988ab07da1a742838ac5156900c673b87cd0f9600c40b791591d3a01c475b82530c863afc1fd821b0d49070e1e0886482df055c0188e7722da1f343e840319cee1f343e5803100e23adc32281d7038a21648b28e4703861fc48bc403182de3afc03f8ebb056e00c473b83c907263adc35580bf038606621c9ce770f9a1f2c1c942b79cee05bc75f87cd0f9618643038483056e3adc1c9c645120a075c74583c123d90ade232807f1d761f343558a9d13e6121a0b7c1571cee1f34352847f08ca3a7403891cd1d6d055e15b8ecb1cee386412883b9074e09b403f8ebb0f9a186430383af02ae1a8475f848900621e0c76087470db2399c12286270456278a0abc2b71d96386473b825100fe0ee41d3826d0f9a19540ab86a502de3abc1c981c910b2459453c91e087271fac76282d905c61a4429a8e2a82df3b2c3e687cb0c1e181c1e284b90b2224741c982d902de3b1434883f10c863adc46e91ec923b1f343e480bf19de1d7467349179a9604dc5de4909808e328244fca790441226617b8e2a908714d4269484187822b9241dc0170fe7143c0d747d98dd6198a3eac01707a91efe24386948f7b13741eb47b5950e1bc23c4ceb71d823a2c3e687cb0f92186430a860f1b6e210c39c84371d8a1fac757850509ba36721e9c3c10f9a1f2c3c48d8118fa1ba431887f307a51e263e687cb0f92360c63f862d1b0d1e1e0248096806300c43e687c9153233723b4c167049e02e23a2c3c5113d1cfe8d791a88e571eb448b471d8a32227a38dcc3f01351bee6068bfb02022ab2379c75d182d15761228078843711943de40ad8dca332a038c07722b201fc75d8e9d015a11942ae8ec50f961f241dc83af11fa24048ba88f9120e1cfc75f91c90ca63b2c0388ec10f061ce437986390562075c0dd82451cce08ac659407180ee3a742ae8ec500fe3aec8ac88fd22ea457447c80ad08ca1bec39f8ebf0f9a1a9439591c90ca63b2c127861f133245bc8b287cb0f92183c303870909aa1c6c01886590cb60f4c038821b1d160f6c195883b12461644679471b849e3b1474e871d0e8a38641348e7703921c6c1f6474580fe3aec74e87cb0f921864307804907da088410e8ab50ebe197449184591b0d1cfe03f8ebb00ee1aac395c0bf0c661c7638a83ec8df701fc75d87cd0c421a7c47e8ebf11f21aac31980bf0e721eb476086d51d95157674e80770aba1b7c34ec7cb191e1cb22aed15904ad089654b8ec0815b01dc05641c18e2a1da20cccebf00fe3aec76586550f5a1e0c3138ec50da63b02056ce9d22b21ef203bc7cd0c32181c1fd807722b21cfc05686530d421a7c12784850e8a029c74e8e770816378464a803a815b01dc1dc83a7015a186430384831d7e254c139807f0c52183c6c986fb07de117a03bc07703323b2a0b7c7cb02dd06661fd82250f9a194c35083f70a0e472423f824f03823abc70c83c500920662112c3fb015a3afc0e08eaf078a2c343c386ab22de23f452c88f9153a18d4127825303ae074473b41c18dc231d43c380ad07f6089475f87cd0f961aac5868a4d22de23f452c88f9126a0fdc54e86350a0e093c0eb872103a2070473b42258fd63b120ccc7c910ca24043f291b30442367c26141798f9a194c0bc869e815b02b403b82b71d9505f61e283c11d5e3a2c3f58c6c82f31f341dc83a708fe194c13686a0815b089431580bf02f217342ae863100ee0fec314807f0f9a1efc30c860707720ed41d783f5015a1a74109824502fa074462285a3069e22643c48a7300a206642508281112617fc47a8aab0fde25b43ca80cd0e72020c3da868509111a7611283fb07ea0f2403b86190c0e1cac3ea84890d3a189c7658ae90db61c723eac0771d9608941fd83f508fe1cac127846502f215dc31587c90ef20cac75f8693123a1f94508472b844a0fec1fa86190c0e1f5439584888fab01dc3e687d88e5708940ea83c902f215dc03b87c91d961de403f83b9075e0a7c00581bd009a0922056c0ad07f608941e483f500ee1f3430c86070e5600e43ea80d309121f6635086531d951f561dc861901c6028400547b38e261ee2395c0ad07f608941e483f500ee18643038039014e122434e862702f61eca056c3fb044a0f241fa80770e5607540bd800b015a189c3d9c6e30db229a23c4c7d5045608bc6fe472b87f608941fb81790aee044439587890f961f24385817b0e3902b630c86070d3a02b4244478982221cac30a860701da13440bd85448f0f01fc75d42258c32181c39f87c902f215dc11286db0eea194c241862b0c5201fc3e6860f07720e9c75f86fb08be45f470c82731212096466c473f80ee3b2a112d1590c5602fc03b83fb0c5208946568ef5153e1ce438a84d512023bc48d98923097e3b4a112c6e30f92) (ReplayFast.packedGroup 6 0x135407c4d0d856203e2679c6e3066e1dda053c4ab014d33be18f831703a5339e208873907ae2f7c31c4cdf847e06f20bdc5b30bba05ea536c5850985298621383f4849729b407e8a60848f091c1d5824a99bb0c5c0dd4cd980120a6414680b48c9b0a2425183e28a970c542b081270c9a033a2a3c54b0c06151a668c3cb0792178c24286130a81332e1e383c90c16183421b4cc78aca1502662c3c121d5044e3728113055e485c1bf818d0a623312089c6e50706044c0c68cc58bc2134a65fc585098132de3108cb583aa074c15582af06fa0a3418f82c5077932ce2b5856307ed32b6300860d091108ee11e8237077908d611a823b0779328625f8c9fa36e0f5a64bc35f06d12f7e4cc890e87c30f241f88bdf07be16ec1f04c95961a33ac36746d18da233ac60d4c8f8522289c58683f482eb05d43884c8d8ace1d4217ec2fd03a9322628b84be98ff12a43644c7d83da33940dd8d1b18eb074c1c08317006131be18d81d298db0fd40da85650a89315621e83f6988b16dc3d44c2783de0c740e940a7851e029c0714c178ae215b41f04bff8ef21dfc36a87aa97cb1a7c3538be18522306a5efc1890bc60f842b1860e97870fd40da8ae98bba2ba25e0c5e51ae12e8e3f6879496b306f418f81b883ff0b340ff81ba967310441ea4b118ac61522586c4b30d9d0d6e0f6835a88c309a40ea435b83720d6c0dd445d88c2183422e4803805612ec4014b0b864a0452581c739142218e257dc40107ad2bd60fc81d095d315942044ae59b1a1c9c3134ae186322b42089c38302262b6e2f2818e95b30e0c2f382770912063c253811307ed2b46149835507792b160f78648956f06840cf81ed006d2ad60ce819f04312a660248006952f06740cf80f2951706840cd819f167229840438ab6950f06840cf803694f31b942674a7386be19cc1b486b294d319f433f835f14bb17043d34a2789521a6c14886ce942322ac48749f389e61acc54f84cf09a210bc2ee840893d712cc36449e38bca49723fec10b03262084456406180c200ac3fa87fc8e3345748ba83ed0e32071a4cec2c90551264e65387272441254e3948ca69297159c3ab493186b60d5415645fb8be217e42fd875f06da34f2473c32711cd056e2d88aab24061e5c199815a924702dc2f281130706062a48ec3630cf21ea2482c29d01cd23ee0ef8639144e071a475c66b0d321b3246ec6cd113f1ea432988d30f55226629f81b490832b4409243078bca0c1a40ac6fd06be189c32987a88fe3115c1ef47eb8d761a7a3e8c6bb0d451f362da85bb09a11f2e305816109de03dc07983210a191f2635d867e8137473c8f7809b0fae042a018c0311a391e3e0188c888f1300c465f474780622f0234ec031196d163e018858e881300c4204418980620622348c03117c1187601888ea8c3300c44f546158062494a307c0310c390ef601883bc87d314541f4407f845601fa303c9171875138e09c8ba2890f3314663875d19850f4e1f883de877346d449843b5802e20541eb43af88ca0faa1d3c1ed03a50e4e37284d2861707b415bc2f703a50ad62ed837915c10a8e1bc87ba844b13744a541c391fa23e462641999756309409b8d3682fb2d645f2813f17bd05ee262859282f3034c01c415992be160c0ac416f83be071205fc333044101fe0078b0a80ef1f9410f4071993e24ba018c03100ee01c475b878f0f9a1f2c03f8de115b6399c007864503ae3aec11581ad23424564468407780fe1864307860702de02fc7458077083e1dc469683f480ef37840cc8ec1017e3a2c491817d02f23adc03b803107720ed40bd86d90e8e3b14733821303c2074c11287e8833306640bec16f1d7e01fc75d81791d6e1aac3e687cb02fa29320ccc16f1d7e01fc75d81791d6e1aac03b803111a223c43198739056d02fe0b78ebf00fe3aec0bc8eb70d5601dc3e687cb0f92186430a83c1079a02fc7608199038610f46b582a31ad9070e05f8ec10386399c30c860f00fe0f3422c816f1d7e3aec0bc8eb70d5600c41e483b9074e347c0f683d308822b6470141998386399c1e08031000200444328de10fca347c68d824f23d502fe0e18e67006202fc0088b031bc102fe1e0816f1d7e01fc75d81791d6e1aac05f807707921f2c3e4861f13320f5c26a8709056a1b540cc41c3878205e475b807700fe3aec3e587c9002e070c760830b0c3e26643ea83d70cbe135462a8a7e8617070c760801700fe0f040b78ebf1d7605e475b86ab00ee2c0415ac7c90f96135438486d70daa0ad476541c3802e0f341e0816f1d7e01fc75d81791d6e1aac03b86e70c3e23444cc88f107ae313431986e903ae1e220bcc9051d160f040188adb1cce005c3e687cb0c860fec32281d700fe3aec3e481c30c3e214c4cc8cab035e1f541eb82b10cba197c26a87111b6e1bb4760416f806201fc75d816f03a2075c0bc8eb715b624147338e8b045621020bcc7cd02de1a843298ecb061601dc310803103aa07440eb88d111e218e40bc8225056f05ec76242259d5e00c43e587c90e723b0438484d512b2146444c41798fd63b1439c822482df00c412782691c3201240b78eb702f231d4765830b10ca1f9415b8220861701fc75d87cb0f920f040be8a551d161e0c57d42b794f23b2a0bcc03104d23864024824f0dc6264c76583c510ca1f9444f416f80fe)))) (q (q (ReplayFast.packedGroup 6 0x70418881a1033604dc537834303221f041b68b128277066c3c58137034229bc0e0817f032206741d68611138604ec1c58309062a0c345fe8c3917f2211c61b84a305ca175c38987291862174c3dc896d11ea121c3dbc7030f55175e0cd819d026e0b940d08a6f09460d0c30b83b303220aec3ab8ca7090e30ec3bc86290dce3bcc3ca895d12be2afc47a87b10c9904ee198878b026e270c0d0819b14de05fc0c8819d075a186c30883b702760a0413d828902fa2fc461b88eb0d9a3474342869b183e30ac1728bff0942175c3d487bb090e2a0209dc78b026e270c0d0819b14de0d0c0e0817f0c2e064444b882f12c224845de8c1f0f6e2fe409d8c3911ce1b9c38184870dd71e5461d413b8f1604dc0cd87b717f207040d08a6f0322270c1a1882f12420e745de8c1f1a3a30dc2c1889711b625844e0813b075a184437587ab0dce1c1c61685ab09c91ede0c8878b026e270c1a1882f124207043db812889cb04a40ae84e500363182375c78b068604dc0bf819b033a0eb41db8487187608cc3ca86eb0cb62fe410a817c9a3b186c1db863f18352ef601281289387066c3e387c5186e211c61c47b783361e2c09b89c3075a186c30883b70f6e1f1c3e18c3711ba30ea3dbc78b033604dc0e081a114de009460f82b1068606440ce861b0c220e742c1815d03321edc4f78c2c8f6f06740cf8d1c8f1706741d68611033e1e2c5de87ab0f6e2eee381870101f12c4e011828516251ede0ce81a114ce0edc30d878b177a07045dd83150ac21edc60d8bb905121f1430883ad0f561b9c0cd8b6d06d605fc0c882e50bb60cb444b896f12921eec3a686ab1d711ede0ce8bbb0f8a18441d687a90f561b9c0cd8b6d06d6068453389ab0322186c1db862918ba1d34366894917720a2444b8341067e2e045c682150c891e2e0cd819d16da0dac0e08781068a1edc5dd83150ac21de43c54dc182da04923c5c7c3033a0684533819b16da05fc0c8861b076e3b9c17285db0f1618a460d8bb905121aac40c478b833606745b685db0f86068453381911b822ee414484a3112e22544a4878b0e9937060cd819d16da176c3e181a114ce064430d83b70d9a1a143dd896912da25bc43e88970e9a09ec3c58b8911ea1a6c24b8bae8f6f0d143e18781033606745b6836b0342299c0e0817f0c2e0ecc0c8861b076e1de41728ee71b82306c3ab87591dc22ee438986e70d560a243db896712de2aac44b8795061a16a45c68dc38e0a2ec26e0c17f033a06845338c331be600940118ba70c822df2619c1a1033e30cc32080369b1700fc0118df29a8b06840cd8a6b0512304255cc19b033a304c09c8ba089c7066c0ce84e29537066c0ce819f153604e455647e7977604dc61c4487826e16c461d41c1833606740cf8ab9026e2a820bfc611075a1d6c3d481a10336067430d83b7033e0b943e08dbd1b76303c5418d4b173a2c9c2ed85b102fe07041408289050a09ec3f38d4718d6121c6858c1b0c7a18fc34d8d491a6a34ec2b080250942021c6c541c1833a2e7430883ad0eb61ea46a585b106a2066c60785db06f2067c59381a115061f040c8861b076e37041ce889712de252490387131b86351c60d86290382352431d8d350942157c44a41c1833a2e7430883ad0eb61ea46a585b10336303c2ed819f164e06845418a090f82064438a85611a8a23d43a684a1092e1e0c69a81c11a760fc47504dc38322225c495819f164e068454186170766128c32688950c5215843ab8d489b83066c60785db06f2067c59381a115061f0430b83b303220c441848315061a31ac6898d4919f6211c6a384a31b821d5c6d987130e52350c9038d450a9e2a026e0c6290c820f8c69a89290abe23d2423c61b076e18f460d417f8c220eb43ad87a9033606741728dbd1b762e746a58351181e176c1bc81a115061f0430d83b70d0a1b346a386890512128c243819f164e0684541819b181e06441db83a504de09cc041817f1a26072c63580230622033c4ca87e282ff03f4184884702fd36f60cd819d0ec61d7c3034dbb833606743ae84e389c63052154c2f90dbe0aac36f82f90ca60aa43978735064636f46dd87750672177431383cb0b2607543088261077936f617c86df0e5e1c0c0e982f90dbe1cbc39a85670eb2194c6dd83390552118418281f30c4e1a7c1de8e3f0792186c2424dbb85f236e636f82ae85530cdc679835f055136de18b83028abb0edc1d6819d034215726dac229035931566d78c54970b01245c24bc5878610045e24db386461c143ac44fd808e001a27bc4f709fa183a6d8c04b000d36be1fb84a7036936b610f91b9036136ae36d8da98ca21dfa38dc71b0441369e536858513711df632886d50f361df26d1c8f9109529ce11f8cdf08ae19fc53986809b4313745a14d9f8c421c24191870e95c30dec0de8ae1037536762738a9e9b2b14cc0da4d9386720bd41574d878b7a360e2e086b29b0345bc52c8a9c9af70f148d64d73883a191a6b6d1d111992be61188af89a4f093c34a4d238a321caa61ac2c9037530ce0d0819f00712d2e0cd819f1a4630cc07e8b4a969f066c0cf8d27186a03f45a74d6b8db2189a6b4c3fb03ae19226b3c04b1c8535563a7870a9aa701147004841824a2484417438987120e2c42080c09a9f0d443ca4d3d81fa3752696c6d9055533b667688a29a3b) (q (ReplayFast.packedGroup 6 0x20c430805108be09245b2805b02f9085609d81e7833a066c15a41e38276066c0ce82b5027603bc0a2813f042a079c0cd819d1346186c1db86cd0e662dcc2d187c30342298c0cf8a9502fe06442ff882d03c62d8c012834b16e2211c01f87791be50d2e0cd819f033a2a5418a812883c708540cd819d0342298c0cf8a9503c634745b88b57062a008c09442158336067c0ce8a950abe15845b181e316e1079e077819b0276051409f819d1346186c1db86cd0e662dcc1a287c30d0a0684531819f152a05fc0c885ef092e12845b38b630d36078c1728b5b16e20db413d8315103103be09d817f0342066c0c8819d075a186c30883b7153608544da8b6114d6236c0778ab9062a079c2f784a3092e304460486cd0d36237434282e517d2138c1bb827b06a220620f3c19b03420854535813b153606745b080ef15720c542b088db0b4a064417285cd0bfe079c00d813d1366255a126c01b12ad079e416812881df236c0cd8215027606740f3824d01de0ad62e682e4849b066c10a819d16c204ec54d86170766156c2aa855f1816303460282e503c6351412682b50eae1d646d987290e022fcc5fd84e306960c341b98914856b078c6a2819b1822079c0d08a6b076e0e943148641179e008c18880d1101e2204431892903ca0f8c0df86850d1209bc5f4424d83360684535819d16c2186c308805100b2146c60341e38c360edc0f141e783360684535861b076e128c2508c11180a078e31d8c1a81df04ec0cd819d042a2d842d281a114d62a6c0c8861b076e23d444985ff12be219c901925f105a03bc6088c1b108e18ec5e78c0506222ef2077c13b0336067410a8b61027a16940d08a6b153605fc30b83b3075a186c30886a905120ad437387ab0eb2138c31482330cb2196c603817d03ce302c0778bf3061a078c5de80510a363012077c19b033a2d841a8824d00a203ba126c3ad0c3618441db824d08c606cc1ed864683cf066c0d08a6b033a2d841d683b70dde0e645f98051049a068c0d98bcf00460c440f342b583360684535819d16c226cc1d686111a9e30543d587010e06302c5f9830d06922ef42724215827606741d68611033e08543d582b517762ae215ac611075a08543d586e7033a04ec09c82b5173e066c17287c10b9e2a6c30d83150ac21edc759862b172a1e340ce813b02720ad45cf85cf03360b943e081a114ca128c54d8561134a050c0bf819111ea25b443282a30fca1a2411047b78e6e06840ce8a65173e128c0c8861b0c2218a4321874d128e23d43c6c5a10b3e2e5c4f78b9a842b1edc0d0819d027604e453282b5173e128c144819b05ca1f0410a85cf153605fc0c884e30ef2168c7738eef0d563b8443e8ab9062a158444a88f50f1a251c3a6487d834206745328c331be600940118b950c822de23dbc1a1033a04ec09c8a65056a2e7c251828903360b943e082150b9e2a6c0bf8617076606441d686110d0a1eec4b5896d157e0f8c31488410f52138c2d188f50ac22ae43db875890830eb4308865317fd1ede3738967155625b40c8819d0b461e5447a834b0ab62e2c3828b9a856b066c0ce82e50f8208540d0813b027229944d385cf153605fc30d83b7033e1b3460d86850c521ccc3dd84e30ef225a44b6896f0b463b9c43e82b51572211c31d8d8b16f10ad60d0819d14ca064418a85610e9a23d43c68497112e2e6413d869b170d08560ce819b150104ee0cd819d0276303c540819d02762e740cd8c0f1416186c1db82151a8e1b34399891706a216c4342819f164e0ad46a48561062a236c0d08a8302fe064417285db0f7625b44b788f5112e125c13d8d3b0d36330a151c5db05451cce1d68611113d08560cf813b164e0ad46a48561062a236c0ce8b9d03422a0c0cd8c0f03220eb41db828909462c4c0b98349069a054467d8ca50dfe008c10a8c6a82e705cc2518289112a0e740a9888103fa21840b4812482e70a240b9405d8512158418a835100ba05ce0b9816d108101761a885b109460a242b08315112a05ac02e42b591b604ec0cf8b27033a2e740d08a830336303c0bf8617076606441d686110f6e1ccc188830d18d633ec4238d4705ca128c2ed89c30f561d5447389170e2634d42d8855f0569270e0cf8b27033a2e740cd8c0f03221b9c38287031a86245c2d5855b1745236e0cd819d0f171f04172473382762c4c3db878b033e2c9c0ce8b9d03422a0c0cd8c0f02fe185c1d98191075a18441db839d15c620bc44081fd13822aac4318d35138631ac01187331a86236c3d58759122e18a431d85b10466079c6a381a30946196c0688ca500a209324e1c13b16261edc3c581a1150605fc42389c30946351a589c19b181e0674540c37905c91ede0ce813b173a066c60783ad0c220d241a88cfb0f6e245a4e1c19f164e06745ce81a11506066c607861703220e7457181fd1556270469a88e711b6350c2d5855b1b8222524e0c1fd0abe2ef246dc6e70e02245c2d887948f1706845418285051231ac4238d46827705fc0d0819b032206740e0878b026e0d0c537813b0bda17e42f8855b0abe15846168c1f1872236c17286eb11d6225c142828917b2347461b48eb8c2e066c188830d17b22fe438288e68dd7185c1d9819b12de25843dc87130eaa1b9c38086ea91b7066c0ce836d05c904ee0cd878b026e067409d8bd905ca) (ReplayFast.packedGroup 6 0x4d40d08a830336303c7218191033a0d246a38a8102e50d260cd8c0f1c86067454083890dde1f1402e80c1026a068454180ef0cae06440ce844b112e0d244b08ca500ae382c04086730c0e16c43cc444b833e2c9c1c486ef0ac21f14060813503422a0c0cd8c0f1c8603bc32b8191033a0a04652844b0cee181c69b82e50b621e6424e85db0fd90e5e3e28657124e1d346a589490cea225c1408ca487130174060813503422a0c0cf8b271c8603bc32b86170766064458983891b9a1d6431483e71a8e0c1431d8c6b007e008c6f543899c862c4c02e80c1026a0684541819f164e066c60780ef0cae06440ce82e50f820e246a3828902e6225c2f8855b12c2350c3cc87011a950e260cd819d1c8603bc505877d0f1a0b9202ec0c1026a0684541819f164e066c6078e4301de195c0c8819d072e0c5418686ef19f60b942ed805d0e061c143038d430b62156c3cc874912be015c02c88f5194a066425186771a8d01760cf8b27062a1bbc184865b062231ac1ca8a0b01de185c1d983ad0c220c144c98d470f4e017430340c1833e2c9c50580ef0c2e0eb430886e70712352c3d380c106120c5432d89930ddd03060d08a830182329414081351c86064435b85f90be203ac2c18b1307391ade07783ad0c221b9c1c48d4b0f4e19440d08a83018232940cf8b271416390c30b819b033a1adc69a86fd0b5e16ac0cc8d4307b6319428246fd83422a0c0cf8b270182329435b8d3500ae0a0437381350336303c7218617032203ac50e883d0b06008c4908c6b024a239c0b586ef0f8a0e721c4c1a11506030465280570502067c593819b181e390c2d886fd0dde158418a88f702d60e2237ec6e703422a0c0608ca5050201746a387c3026a067c5938e430c2e0ecc0c8875916260c1431d8c6b1a6a0c444e0839c81831b9c09a81a11506067c593819b181e390c07786170766112c30387c30b620d241ca8285051231ac6a383050cee1bbc69b8561093a01640608187107a05b449081248693112c30385b103422a0c077865700ba351c33b8d37093a01641a481a1150603bc225860700ba351c33b8d37026a20fc0ae405d8b621f0c0d08a83033e2c9c0cd8c0f1c8603bc32b8617076606440ce805d09461bbc3ac8b130c522af4494892b157e22043db8c6b11ce34d4172855f0bb623ba225c13503422a0c07786750cf2351c69b80590b5e112c41f80c08897068454184a301de195c1a4c8bf089504d6721819b181e04d450580ef075a18441c78391069a05441a48351194a33ec6a586750cde351c37f86fd0dce46ec3d346ff83422a0c251819f164e03bc32b861701a21bfc440855b0ac224a46a186ef0d7218a46d946fd994a03bc3378cfb03422a0c0cf8b2714162824011801b18d647640d988510356189c37e8e6c90fb1e6424e87ec87cf0a2425183e690c706740d08a67173a390c077828105122e0433a873290c319cc6dd4847894624b455e4791893a016455888928ec3390c42080ef0efa1b9c32b819b033a067c1728bbb033606745b083790b9e06845328a9b0c2e0ecc0cf84e31b76168c3c8895512ba48a455f87b90f761c4c34287570c522af45cf863d0c761d845bc484181de1df43738e430cae185c1d981a1033606740cf813f028a298c54a82e50ec617341b6881916e60d143c9895512ba48a455f87b90f761c4c34287570c522af45b7863d0c761d845ab4819833e06745dd42b98336067472182e516da0dac0e086e703220cbc6de8703171a0c345718c1905711cce0cd819d177204dc61b40298336067472182e50c2e0ecc3ab81c101de06840cf86bb0c7a18ec01f87e70e66008c0148a848fcf066c0ce8b7d026e2f623c6c7070f191ede011831101a2054444b478d8c2e0ecc3ab81a11506067c59380ef0d7618f431d8c6b0ec300fc01187339be637bc3d68de88e0f186c1db86d30e9e283c36746ef9c861bbc6a446079c86066c0ce86068de70db43dc46ef833606743f3465b9c86066c0ce8d1317f604e45c745fb849e02da2f7c64f0d761a8228dc6dd0a66134a272ca0f04dd118e36f8a0e87330a2435a43698f5a1c8a196c2ad06d2134210ac61b0c220f1c22c41e3a3b636420bfc74f0c8904ee09d87610ebe30f209dc6f3181d03be7218617076606840cd8191033a0eb4308819f02fe04ec0778145027e2a5453181e316de1f1c14484a3042a0cb434282e510820db43d487bb16e6259c4b592290b460d145558abf11221e541f185610dce18a43ac8b7086973664476432d842a067409d80ef028a06840cd813f14c6078c5b784a305121f1c0cf8a9502fe0eb430d8611065a1eac5b985a3068a0b943bc836d1dce19645b2834b0ab6157c5b489ef16c50d2e0cd819f033a2a5430b8191112222549148309062a1ee45af8b710e26329a196c215033a04ec07781450342066c09f8a6303c62dbc25182890f8e067c54a817f03221b9c1968b730b460d143ca895f11ea156c2b08b6916e21c145ae82e5061a17ea196c215033a04ec07781450342066c09f8a6303c62dbc25182890f8e067c54a819106961c0c3838b7116d20c542b0859f11ea0b941b6832d07390d2e30883ad042a067409d80ef028a06840cd813f14c6078c5b782890f8e067c54a817f0322186c1db83a516ba0cfc18682e506da0e7444b888112de1eec3448b5b04e6))) (q (ReplayFast.packedGroup 6 0x51453189a1152a2dbc5b187c70512128c55e855f004a24a455f88811112034420b8015000e228407588ef0b4232ba075c02903ce390a063c19b033a2ae40a28b70818300a430b83b30ec21d5202ec0290c2e0ecc0ce805d17421d84182405d8052390c30b83b3033606740a28b7110820c12014ce4301de185c1d981a1033a00a44d58b9d14ce0174142828916fa1ccc06086ef060a18f43838756818303bc014805d1c8606745ce81a114ce0a2439980c110c6181c1408b810cee2eac2d6849d0cd60e541cd819b16da067c55089ab0cae06442b080c7024e03f40b68b9111ea257c1c38b8d0542189a063c02900ba218c303819d0342299c1408b8101de390c5ce82890e6619dc5d585ad0722195c4128aab026e1e5a061c16902e2235c09340c1833a0684533828516fa09ec5c482811702067c55083b30c360edc00c8025018e030c5d3863f04260844367823f04d237d202ec19b033a00a45b6819f15422e74721805d026a05a40a0838f067e2e3407586ef0ac20494077819d0052017409a808303362db40d08a67010a2e245ce8141067e2e3407586ef1c860d045c086750e660b940b9817101820dac32b8823105248a455f81990d7218b43f3414183360674721802900ba04d45b682e50f8205cc0b88169173a0dac0cf8aa10c2e0ecc0c8814102b61bbc0a9888b105e48a449087b9024e1c4c2ad87550e022ec20adc561062a223a0a0c19d0052066c5b681a114ce390c5ce8141033e056c5504199833a0edc1d287b90f761c5c3428b91039609d20b9c19d034200a4533819b16da04d4721816900ba2e740a0836b033e2a844d48191075a18443ad832f0f4e0b943e082b90dde158418a882f124205761268126826b0174060819d00522e74721819b16da05041b5819f1542068453389a903220eb430881350eb60cbc3d382e50f820ae437783150fc6265412680ce826b067c0ce8029154206845338135173a390c0cd8b6d0282056e4d4801b23b2067401489a90c3d04d602e80c1033a00a45ce819b16da0dac0d08a6701de185c1d98191019e220409a815b0dde1d540a982bb0efa2e346e7833f0739056e0ce81a10052299c06080cf110201745ce819b16da0dac0cf8aa101de185c30481910f8a0c542a5839d01f603f407f8341067e2e445da8b81171a151433782a11ca504d60ce81a10052299c06080cf101648a44408b9d03362db41b5819f1542390c38981350dde152c0b687b905c904d602e819d00522e740cd8b6d06d606440a9815b073a0cfc09a415b833a390c0cd878a82a7067c0ce802915420c3409ac0eb17190176060819d00522e74721819b16da05041b581a114ce181c02e85eb0b5a16a40cc8bb1026a0b943bc815302ba033c405815b24521eca0aec19f033a2a840d08a671352009400d8ba718c20f6c74b415b826a06740148b9d0c0e0d143e1819b16da0dac0cf8aa101de195c30b83b3032220344408aab073a1e4c18a86e70eaa1bba0a9c19b033a00a45b681a114ce0edc1d28083010a2e241398029033a066c5b681a114ce021c5d780851712390c172813501822e7407786570d0a1a6c1518ce90e6504d60ce8029173a0ccc721405d833a00a45ce86070336390c02e8134826f066c0ce8e430c0e00a402e8b9c826b06740148b9d068a1f0c060819b16da0dac0cf8aa11c8603bc32b8617076606443cb895512be25849148897062a0c343778b8d05ca176c3dc88f50e26156c6e18754818306740148b9d03362db41b5819f1542068453389ab1c8603bc32b8617032217f42f9849d0946066439986770cd219cc30382e101821e5c4b0889706220c2418a8b7d17221bbc31e8ae48183390c0cd819d00bb1d7c17240299c8601740608135066200a209ac1a10336390c02e813714de03bc0ce87c70f861ccc61d86730cea309404080591b7d03060d0819b1c86017409b8a6f05121ccc077819d050205f433b8c250cea121c30383430cae04ec119895f0b060572014c19b1c86017409b8343038206440ce83ad0c2200a42f685f10ab615842af8c2d0dde307c47582e5112e1bac3ad8dbd0e021e9a014c19b1c86017409b81c101de195c0ce80c106120c541868bfd0dde2fe417280eb0c0e121c3bc8dbd0466257c4aa9229026a174c61887290052175c39941358342066c721805d026e29bc0c888f509461ee43998713005103ae0778617075a184415d87031b561e9a060c1a10336390c02e813714de0d0c0e080ef0cae185c0c8819d0c361f8c44b8ae3073a2afc4b0920303fa270460f80c102a603ac44a84870b5e16ac0cc8129185a19cc00c83db0e6610f431483e681d7390c02e813703360d0c07786570bd6056c35a8733026a06840cd8e4300ba04dc53780ef033a19d4075817c82b7020c0cd8e4300ba04dc304861b0d0a11b42448c2a82a7064402e834315c6030444b89610fc626540d0819b1c8604dc53780ef0cae06740a980cd0bd6015c02c817d033219e409ac60702761e5a060c1a10336390c02e813714de0d0c0778657033a127425181990e6619cc33b860702fa015c0ad405d9c8603bc0d0819b0322067430d83b7033e282c6078b27150604d4060805d07121bbc3e2856106920b941bc81731a8e0e5c31486cf0897193c6b541538fc622544ca815301990d260cf8b2707121bbc2b087c500ba) (q (ReplayFast.packedGroup 6 0x66c0d08a6b03223044251834a80bb066c4d981a1049a29aa02ac0291c86066c0ce8b610342299454d80550036050c4d2895680ab066c0ce8e4301de0154172802916c2173c0d08a650dce016454d83150ac21f1432b819100ba02a45cf80c307220a045bf86770cea2e5c43e84e2818706740c88a9b034229940cd8b610b9e02a45cf8379023612740758861172d02a614484a30235017672180ef00aa1df4014857d0af601cc768405580b2390c0148a9b062a15843e280ef034206440ce805d0b9e04e453280c7173e0a24251805516fe02a408d85a30b42138c33c8b96815306740148e4300ba04e40d08a65134a050c1268a9a80ab06740148e4300ba04e40a18a9b01de0eb430880c30b4616842cf857b09c62e5c5cd87a70cda048c721802900ba04e40ce81a114ca031c5cf84a3051226940a1805915360c542b080a902d2049c414899501a201544ab4123833a2e5c4d389a503422994012801b172a318431383db0dc23a32054c1a1033a299425182890151030e0d0819d0052390c02e813914ca031c5cf84a3051226942e7814300b22a6c18a85610f8a06442ff87ef049a030c06740c7833a00a4721805d0272173c02c8a9b0ac21f14077865703360644092812316f2031c2ff88ef11ea1fbc41688bf12be04a45bf813b172e19cc09a813709c504a609281a1033a299454d83150ac2195c1d983b70cea138c1c38b8b036604a400c8025042618fc5ca413b8342067453286170c360a0402d80d1089a006401283cd172a18fc21e4135824a195c0ce86770ce60b843cb84e2818f00a4721805d027206740d08a6500b22a6c18a87c501de066c24e8b970cee2dfc14082e506f2031c075412381de390c0148139024a06840ce8a650b9e016454d83150ac21f140cd8191024612745cb867309c604d409bc75d05c904d609c819d034229940c88a9b0b9e0494091849d172e19cc271867705c2008c142865701d61e5c0b5895b1242049a092c19d0b4616842718673172d048e01182850237030c2ff87ef019d03ae0d0819d14ca195c0c885f3093a2e5c33b867305c2138c44b89610f2d017602c8e4300522a6c18a856101de06840cd819d14d62d842d2805d179e008c075849d0946301c60880c18cee05f41a68057143901760cd81a114d6390c077819d00ba3514140817d0cee301c24e80ea80bb00a40cd819d16c216940d08a6b00b2390c54d83150ac21f14077865703220b942e680c1180a017406380eb093a128c24b8c071822302433b8673144e05f42718be9069a1e5c1bb8d3881d7390c014819b033a0b9406385cd16c2169402c8a9b0ac21f14077865703220eb430888f512be08cc27187a70ca21b8c3bf40c7875a18443ad87a71b7501760cd81a114d60644314863f00b9030601284a1069501764238c1080b300a472180ef0cae185c1d981a1033606440ce819f00ba04e42d2813f14d62ab46098059018e239c3ac8305180a18a40608c110abe1f1c55e8929056a23d2063c0590052390c02e8139033604fc60985a501de195c0ce861b076e1b9c40c82e509c617346dd83510f32255491480c7071a35143dd863d0d0a1b3a063c6e700ba390c014813f0272066c609881909c60d442d280ef0cae1e644ae8abf12aa48a40ce82e51b76173402c81a114d6185c1d980c707161ee438987570c5218f406086b91821031e373805d1c8600a409f81390336304c40c84e306a2169407786570f3225844af819d05ca1f0402c8191112e031c1b9865a818f1f040cd89b5033e2ab40d08a6b0c2e0ecc0c883b7074a270444b8c0506ee19045f4875703961b4c27240598052390c02e8139033604fc609819f155a068453580ef033a2f3c01180590efa20641728dbb150e37ca02cce430052017409f819f033604e455681a114d6008c1428c13136a03bc32b8617076606743aa87590182031c068805700b205f460386790ce2189c27187270e4a1b6c09d86fb023638d2063c19b034229ac1d986170eb20304314819f155a008c1428311101e220449089290d72304431d81251809030625184a1182218ec602405d8052390c07786570c2e0ecc0d0819d018e1d84060875900ba03ac54d8a65024604d425184a1173e18ec5ca4135834206745328b7900460a1409a80ce824706840ce8a6516f2008c188819b16c20ecc30b87590c52195c0418169010e2e6409b8b9f157a24a40fe8122826f18240d0861b033e18ec35d803f0916375429f83f6826b06840ce8a6516f2008c14283110766185c3ac8629101e220449089290d722e7c31d8b95024b157c09440eb8766185c01487610eb218a406087131c8603bc0d0819b033a067c0a28a63152a03ac5ab8311050a008c0928b6f0c761aec01f8b631bd2157c250813510ce079409b8d9b019d04de0df819b033a0edc1d2808304b609d45ad4135833a06840cd8a630942067c54a855f0c12186c4408889019e105404183e508d6122c5b34125833606747218029028a068453180ef0cae2af448f922905ca1d8c379405d9c8600a406383b30c2e1d843ac862901de195c02e88e7024a06840cd8191033a2a6c53289a516c22e7c5ca81430b9e1f1c14484a3157a157c01289291102222447a80d1082e16842cf8015238504961d9861700521d843ac86291c8603bc32b81a1033606440ce819f028e) (ReplayFast.packedGroup 6 0x347c0f68d1b03a606ec145838119de0ef2475c47f14c1239e67281ef037631d40dc48dd99de00c246dc47f04d21a92191c70f0e120c8c4a548d78096476c8ad48c98a7e0fe2445c1dd111522fe23286928ce30f0422082310ce122961fd84d507ad227e8fa8664912b08ac10e489184b21d2a447cda31899222e3ef888c911311f423b860e910314e423e81b490ff08ac655487d8bca02ca433d1af17a1218e23d81b490c3012c2a5485f84561c1a42bc0451eed21560258847802e152a120c241070d1bee1fc847f04d2118458b88450df6248a422c3f908fe09a42308b17124600cc1fa483390660532420d1b5127520fe4dc84c0907b334c1eb482f8a320b92416cbcb08dd20a600b83c10d0d058e0b180f8904b149c1fb46ff87821bfa411c37f0315089628b8224903322444618472902b22c445e425d90fe0972407c04b0e4d203620085f28fdf0f0c45285f28fdb0f0c42f47eb802e00547c143af875e462a3f4c8ab0be51f9e00b87268fc708bc10f476182d21d823eac013008a08a48bf47d18bce062a3e3c46519991f1600987268f87077414247c183ba21542fa47bb89ba32223dcc5f3238a32223dbc441140d1ece28b84dd167e17ca1dac8f307691e66464895e8f2f0a5c60d47938786187a3c8c4dd15f51e3628e8bc48f17484c1f547038786005c30f83c30e051d8e10881b68ec31474085475f8d561d260ef8aa30c6d1cce47886388e4f0f0c4ab471b93a606ba38cc22b10a221cc383cb0519551bfe00b86fe8e0701248ec470188ca18f237fc04912ad1bf61278bd48df70a6433c46f781a600da1d3c2f9074d01e606980788de714545e246ef88ca1bae55986068d73000435bc51707862f1a35ac3c30d0f011c4ab467983a2075418c82128ceb00e401b83fb03ae2b1a338c61f22de23444cc890323421f54332862f195519be12b85f28cd70c040e9465f8c021834241465b851e0ef231ec24f231518ee0258f1a8c0f145c0c945fd8a2e35b4644421b8786086a2fcc3d7158617ce28b83ec8be30ba40ea45ed8c02182c2a145eb8bbe36122edc12b15ce2f0408a424194c207e40e881d3028e09022ebc1dd03b63c3a2e6c0170b5f0f0458045ad852e0a7403e45a98ad2159407980650071169619187588b3708ac025917e8b3306740d080788b07075c0d74561991200442018c9e8ab71e0c3b2454b8782255a294c1f903a51416211803889cb0dec25044e386b21e9a177c2ef1616074a250c37d03a912760fa81d2831f0e140c7416189de058407b449b88ea1af43524497833e0674078424187e209041f8864b09521a6c36644258a4210941fb42418522192a11cc24104720ef2245d1b31911121e17c82aa88db0c9c3ac444d84a62f52223c2530be9105e199915a882b0cac09e43e78a420fda1f1c51505c90f66212852907ed0ee628b82e4876b1cdc37a439b83ba0e6617181c719fe2a4a1cbc52509d2133a1cac7fb12210e4608f802c871f0f5c56183ec8717187c1bcc99907160de21c6c46514c104d620081348717141c172438990ae12fa1c3c42707ed0de66a083d686ef294c1eb4373802e0f044808865056a241c42986f70cbe06c21b6c28110c90dae28b8bc486971004580434983ba10041da4345887e0f621a0c40303b60ed219fc3b90de90cc66b78504865f1434402856907e50cb626e82e4862b10fc1fd82e0861b277c3f4430584a6356a173c01119cd0186006806085cb0f144ac42e18782318215dc0490e350ae640a8ca8856b005c54742a3808a336a066c28901990a160098db485030f0c003427f8632337213ec653246109d62488446849b0f0c552423389460e62107c5b11a9d08362818a9e83fb083c1d8820c83cf194c34f41e5885a36720e0c64f0fa1066632787ea83231b6c39a417d8db226720b9c6e5241505c62b68db282db0f0c662415d956e31f20adc57111cd054e1e38c16828f159c4a94143896e24120a0c5c1123904fe37282ae827b1b94156413b8b8a126a09bc7190c7104d626e8cf10a2a2cfa094c01108220f5a093c4ab01c5049635d8644824710043ea411b88d6096c42240cd89460334441839881df166c300859881d709840ea40d182562b9c1838114818f14741f640c38dbe0bec15540c18db21c32054c28b04d9017611f81b880b309f41f14055824e0b9c13f88228053066c0ce8e4305ca0164721802900aa04fc0cd819f033a051454a83150ac2068453187c501de195c0c887630b9a0db402e8b730b460d143cb895f12c223d444b849d09460a045b28b6f0cee05f202ec05506da00a42e6876300b2390c09f819b033e06740a28a95062a068453187c501de195c30b81910c3601742d0859f16ca2da4339867916de05f4144834107ce225c314862b12de2d8c3dd87b907b61a1c38a843716ce0fc45b5405d81de390c0148055027e0514054836d0b9a1d8c02c819b033e067454a83150ac2051c3e28191075a22442ff9229105a1ee4389871516d601740cd819f033a2a544d081a114c6185c304854501f60572054c19d0342066c531849d09462d943398b6e80bb1b946d4832c80ab00a40cd819d1c8603bc02a813905ca17340d08a6b0b4a016454d85610f8a195c0c887910052390c02a81390336067407782e50b9a0684535813d0b4a016454d83150ac21f14603805d0182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3184615c1a1033a30aa64fc2f90a89235e46b82530fa60cac8c94c7d878206840ce806f0102354c4ab4c61802e318263ac5170b91312e1d683a50676312a635c5190b9131960228229109a0a12630cab51bf5315e1298e50989700a430486110b29312636b8ba4986701bc1db83a50ca630cc13945998012166261ec1171c5130ee037859896372c6c07f8d24848b185c30892368037006c122825b1bd130e626a8a788fbf1f7c0e24117822e00a40cd819f022a30de14f8496848b06840cd8244822f182430881170b2530ce02685989863005c0d7494d8786253208bc19b033a067c08b4c2b80de02025f6c19d033e13cc0794b1f801e076c8c14b15971e21423b9c77311a52bce0eb83fb02652a9e12891ec94e30be40ea4a5f84b21efa010c5170a3a3b3a00ecb1b162a1c5458f401b8342067c00e8a7100362b2200ec1a1033e008400e8a5e94fb3a6c2358ebc80f7066c0cf8af317da01ec69e4a7b8202040c5534245997629ec0438be680df2ad4037407b8342067c5798a7d0046312a037c06f076e0eb412182450342067403d8009184b08543288ac70c4d045e08b84c501e5085630486110b2e0852610c3b3076e3082037c06f075a0edc122824308ae3a1a60fc3c31d352c2e23581928ceb1b6c585406f80de0edc1d68ab50485085601483ad074a0cea037c67500de08fc10a800a8ceb01bc21f83ad076e091433b8674958f18241d68611074a1b8c3728591067600a233ac2231cc619d473192591bbe0f3430b861b08723a6c2018ac703ae078460f46758342067c33a4c1f8c8e3aca597cc19165e358c3074c1989f213fc3074c178dbe0aaa2d2c2930421054e0a9815b083a16940dd4c158db2338a609d1b5191130462f18544981b054c3ab4b318ada2cc2060c50301812846205863914220fb2605cbcf03aa0e141de4c0985b22ff2603c2c901810a560fd8295007d3016200838e8fa31b941bf87d097ff06ec56881bc97fb0b1c5b140a7814e00fa5fdc571194d2fe61c98b6f0ac6178c2a44bf385f22f3a5f8c5dd16dd2fa63d287ab0b1a16f45b74bd9920e24325e7c1d3051a07525e5c1f104be07425e3c26103a20a6c3524bbd8f4a31145c887a8977713d40604bb986b20cea5dac42300752ec62b385a4890f1b7c2434baf8aca454a5d5c29901cd06ce0d9870e974f158c2de860e974319443298c56973f0e0c08c925c934b0cdc49b48e1a0e62694887458b8b42224c470858a973b0a3c3524b9b86c2090a32dc3810cb52e660fd81b896831b641648b40972f0a4c6be4295852a06e25cac12b01e12e462768b3e96ff0c6c5bf47e186361f825c7c3c523b12e3636c8cb497170bb415e82aa85fb099c17e489f913e08722dfc0f101ea16fc0b24b8986562e1e36c82ac97032d8c09e81bb037a0bac1798ad096ff15a43f04953808e254a5bed06b21de161487d4b79a0c242e42c290ac96e71b946434b71a1b243942c2906896df1b942684b6d858e030a5b5c2fb0e692da636f82f90e692d9e09f8db702791a5644286948fa30e0c15740b581621f4405a4b658a3242f25b1c6e505552d862e2816496bf0bdc0e74b5d8bce029492e4b5b8256045a5abc18b016d2d0657082ac967f1b5c2684b378ae21d421a5c01707820d2a593c6bb162719fc33d83630b7a1e9a585c6530ee92c162d985630bba183a572cae5153d2c06598870c95f70c5c18e870a95cb1acc57484d095c710846758642958708ac3e0493f8e9a162c470893e9573100c0ed81328b53158c2d445c9878a172255bc6dd090d160e2c18648956301241704aad98921232555c04112ad126e46d8b1709362a9614d86d095471b543288ba495430a4c1b1824895371e6c3ba4a95884e1922547c4b31a152a1e20187ee950b29841c3842703f2178c32485670a892a068c0892e94df0044794499594c2109c0fc899492d71b4c6aa46938d2625aa535c79b2495299e35d8642943b145450e4a658f3619f2531c515065925ae8ba915d07d625ac0e24a5389ba2d0250ec0171941257636a895c94170b5c6834a09880233b44064a078802077409949ef8e420fec68043d18782187c455851507da0f4417245d5837606f40eb82230baa07124e9c1bb037a07ac11a49c38a3244624e0c4af136526e61fd85f2936b19244d9c29b0d9926ae28a84be93530b5c0f781ba86db0f041b649a78da61d3c3844155809605524d2c5852235268e3cd867a9343012c841479d8f3a1de24cec1691b4d26560e880a70075264e14c80e4908b469c25f449b88fe0fe4134884507ea159424d843c92df1eb443a496d8d76191a4b5c1d71ab925a601e80390532082a349c6a90d25259e37d86bb11b525863ef91a892bf226c8ae91a892bb1e6c387409b82d2026a4adc0451eb92566023900692ab0f0459b495382d205324a4c2590441251e26e838a925b076c434483d89ba20f2495cd8d0e19249e129822b0096087205fc04b017d248e19991e09243475c0e34905808e05a448287da923b11946934833808e05a441987da922f11fc58b86fb11b618fc1fa438997aa14641c4444d91fa457422649159226198a482c81d021523de480893906d123d62c28f4c86b72adc1ad48f38da61d3c38648eda28611fc808469b94c2109c0fc88ed03a21a6c32348ed884e07e40e88647007612dc6bb435b86b6) (ReplayFast.packedGroup 6 0x1a72615ccb3153d308636c870f170e2e9e5d380f6983f094c6c842a1853e0a843bb4bad975a071206fc29901bd306616b91f10da6050438746c58ca6079c5f286c51a1d2f6639c8d1517b218e214ac3f5036a106c29d80fc829f0f7c54f84a50c11038e1ed812b029e0a54258806901c6182429d812b16b600e40c180d70c11302e14c80e2980704ac01e8037096a10da35ec6bd08ea1a7a600c1dd18612ffe1e786f497db2fb482a853522312fb62998537208d2f9e6c480f29787016c5904bad811200aa492d17522ba064c49281c8974f0d645b04b9f85360c6403d4b9d8ca61a82572c56507e22b925c6c04d031909ce1cf83ab04e527a620f83f492ef024404389e912ee2e0614780e296bb177c244488389d61aca326c35900f5033e3268883019d186e30d8c14969f0c9c03d4b4b8dae13d42674b0d853618fc5864b41853a2e723a6c42d153d0c3e187874c965f16ec3ccc4ad01f9128e2ba83290ea9033e25180ce8f2b1e54851822f1f011e5611582291f551906320815b0eae1b4c38745a38b461e543cc858696530d4c1be807a8c2f0bdc30b44a1837a06ec15384a1046d2c6e3558c4d0cca240c485461183a2074c0dd81b90702184258cc4f702292c16651842501fa2ba6296886289cf139c07e488f83c2223c5954ae5894e10ea570c3c304ae33c2568c4ab17552b2600880151df12b1e3a8843b0a7206d2560d0e903c2423a55dc4c50e1d2ad62f28540952f40d481d851520712a2e2f281150a8d29f623a80fc94f7115c35941e38452004c0f1407d894a01f2538cb9f031927ce114822b1ef5162e33d8297048515562e584910b15147e2aa88928513147c14e83f90d9d033e14480ce93a713cc30a48e7825603c403583610b7d06861a38535034217aa46ec0451f2122262f085e5072521d60e4886fa3d2042a41fc7ad0666094c43a478f866621d23c4c1f103ea01ea3a3c6db0ca61dfa38ac4a508520f7a34ec5e307be12940cf45eb899e17ac26946918dae13c430a465b90de087a30ec3cb195d14061ef8451033d12fe213803a8433483c15740e587520c7c2df40998ac61502032c0bb02ce11942f380a509562d740c68d7107420e8c1c1837f01ca038c573812b0a0e187402080650b5203c4079817b090a122407e82b109aa18242cc85010a6a0fc40ea8779007a075c10c820b0bde026483d907f20d60dcc8304099813242b4877912906e644b204cc4bf119a232c8e791a1013230c432d833321f502667f6908d04a2026232dcb7d198620fc634461da4b212ac24246158c2a133a00dc01b1701186e00d8b408c2f006c5c6461580362b92308c01b11b9183e00d865a8c13006c60c459980362e9a2cac01b165d163e00d8b048abb006c5ff44f78036302a265c01b13a5102600d88e687c3006c4444239803608e21dec01b09ed0ede00d8bc2846b006c11a423b803608ea1d9c01b15d10eb600d8ae0874b006c65b424b80360f82122c01b13e508de00d8ad08063006c018421580361e3a0d0c01b0f11067e00d8746833b006c34e419b8036163a0c4c01b0811045e00d81888207006c34841018036187207fc01b0c2903f600d860e80f7006c1de406f975a0b92014c2fb1b7100860dc83df0cee191a00ec237053606e200dc06f003618241d68611074a0cec12280288037008403d8e17042a3b0c00d801d183e390c02387d323de13f445686090c36121410a8617022e152474d8c3d0342066c0cf87610a3a031c1258a8b07f6009401c8dde80f7013461d402180de2fb46a9807b09aa007474d8215187a008400e8c1f00361f6c8d984bf1d5501ee10a8617022e182400e854900f603f474d8d67187a007460f8215003600843e99175165201ba07ec6e10995007655a8609022e185c10a819d0a8a067c03781a1029e0ecc1db8c4b0dc615741048b3507660e9408b830300de0edc13785951ae6166400e810102061a2407e401d8c2e0ecc3ab8c3d003a2d3c65e8d2518be1a243168ed6803b185c1d98757033600745f38c0318021a2438a8eec803b185c1d98757187a067c07f8b1b003a2b243168edc8b3330f40cd819f0b322c645a5459580de0f1c30d83b724421b3207ecc3d0336067c2ca80fc820730f45388e7c820330f40cd819f169e040c0808ac094e30b8c7764599987a066c0cf8b4b0206040455d4595987a066c0cf8a7a8abb18240ce86110aba164c014455d842a182408b8617033a15140cf806f0342053c1db8bc90766084c61b81d2842b01bc5f68595042a182430885930aba00a46b3832b1c920f1400d8887049e315c5388e3a8b2b3aac02583c50036255a2aec06f092f0f1c13e424597da16520cecbed00dd006e03d8029186e166455a806f034230ac10a8ac700360f1c0cf8b7717da2a5c165824500723084619862680f701bc304861117da164a00dc06f17da1824308819d034216641db8c2b156a164c01483a50aba020c13681170766186c0cf849701e60b2c14f82450072082463084891cea094400d807b07ea29f2630c06f169208522aece17156a16640378c2b08ae01342ae4c258a3a0e622cccab51cc6004c700445b804a0252037c61b0c22318422d845900de16646124caf8dc24882654c6e509ea3286165870e9933075c57bc25119322e1207ecbef01fa2bda63ec3c512ad31867438c7d002a)) (q (ReplayFast.packedGroup 6 0x2d3e1498b4e9bef229c4678df58be62ecc6444df3878a43ba6f8c1dd1bd1043608680b0835708ac0d5433f89ba0cfc358456d8ada29e26f7cbb10e5d37b616c88689bd720f44284de98782234443291a123ae30c40e38cf385620b645b14aa783ba2a9a2b7c4dd0a3215ba0b1c2c309de058a37ec6fd0d4d1e7e3cf8cf29bcf25dc5678b50943b137450e4c3988021e4c455899907da337c2838c389bcb095c5924b3d823e2cf26f1c2d915dd28460f08a1096d313145b44de184c602da6efc1d7180520ee0ee82b1107521063588841152506360958cf5007a0a6404e820b074206325b0c36516c10ca6194871097d314b41ddc4ed01f90a3e15f89a4813f00f401b809f051e0eea3a3c3370ef119d63a38675066e2fa2610c2cb184137062018a5297a347845c98bd09ac714543c991b514d92a260f88c4a929311ac544894898070e5c6014a8184522a02623c45107b9265e6e082aa8c9b0df4326402f864a00bc28648758792311a3fec3f51ac5082618c82088fbf12c4070434589aa0d1205ac3a301691f2632787c8811f1e240e8408d809209443ef408b8786022c43a810b0ffa207404787da81170f0c04588ad0326024404689968117475c140808b03911a761fa869d07ed377612c8949013621b26edc46b049926964d28b7705d201ea175cd4500f60af41758b769bb3081403d469586661a526ebc33312a50f9e20d83e69bab012c0228f74816b0a6405a4c3f912a30fc4844825883620926e9c9e324ba179c0da4c6f864a31ba6e8c2730cf1373e30480fd1b9b11541ee4c7f93d631fc1fa46cb85221b2a437c16910dd372e0ee90289b93003c78a4dc786fe02c26e2c2d90135270632489c10c8526d64da86429b871c2c387856d1b19335639c8cd5152529c629f889916b604ac2f38a709b8334e415741378816077c47c81369a4302ac6904dbf9ebe08a47f74d998bbe1be46cc85b51235082614681cb04112c063a7817f0c9212cc21c497783c2003c0d74309810625da0f1c04503c50156184805489f713ec58047b7802a1eda560c1a31581316e1e18c5a998b0c646624c2b883630aa3c7c04b0f1d20fe025883e964f193c593415986a205625b5c6df16d532f61d08cbc9843140c6104335863e0cd2052c5e701492b2600b8ac89b7b0b5c1d64cdf802e0f5a5d7c4a7175d030616580c0995f11fc1fa4b2f8b6a32ba37cc56b165d1a063f88457047e017466f8b0d24821a0233dc6270df219ea4c9c4b50066264a64bcc8f03a11a060dc86b307be325c34186810c9e2c326ddc2f702311ede1e087b68adf0f142b74db9809641e22f6c7350e5e17b46b185e50ace03f26dbc24f017d36d62f186a69b67178c34f4dab8a4e03f26d4c3ab04dd369e1148ada841f08ac7c24159841e16c40ac4a97952e369c86b851721cd369e28c851d219d2cc659887549b47012c63e4c638336318a6cec37d00610cd61498334852f0a5c3674d9b8b6a177407e495d8596257238ec3c50e3936662da85df0b25297e1e1846b14bd314e62987929a970bec29b8d90956f2adc17c8d4a9b231b9439a4d8b8bba152430585968a3f0f2417d86df0a3e189a15fc2bf058a01ea6c4c2cb09ea03d204dc04701351a564a482590d2a21b20e1c6ab07f627ac4ee81c2907b26648da883c9b0b234435591f29aff1acc1ef84a70c112c6620f8b189afb03b401c4d7780f608d40fd81b69ae3013406980b49adf2284429889b22ba071c6188c8585b23472010c2030862008256dc81122be307a44ac04911292ace1c28ada814b0f2405284848eaf0a6c10545d39566031a2bac5d10ba63212194c57506521d5a560cd6f15823cba6b7c1db03ba3d626b6cfb904563e0a6b3c6e505ee352c1554d638c0a184c2a14d5d88a6113c07e4d5b88ee10641f94d559afe0b1c1d68b769aa7077438d41718ada05c46c682aa95371b543288a9a9a9f2d8c6a5cd39027d2cfe2788b3e9a9310040634d3986a613945e78d389a8b0b0c4d24d4387622edc5df829b0c9134f626984d11a7714b427580fc879f0f3c5a14d3999de01ea69bc6b3153e2aee256845e8edf1b5c3b78aba8e1b1884386452b8a5614f407e4c5b8c3e11ac62d4c1187ee30441fa4d358dca274a693c6e113a53496095811480370b1c00d4c2395ce04ac65d8a8b198e2a7a53ec47b14f9211628c884518452c6664d869d07e90b5619d82a6859f04ac07a82d5059e2c6268ec2b11a59344e1658d2c99cf0b1c672c6df19ce0b1c90644cb99ca132c8ff82c70c2206f425081e905e20bdc11d8d7d1d91132e67291ff058e132c17884a0927b2a4c0858821904224f2683c15f1d9133ee0eb861099db1b94675c2c719d30ab4673c3ad0555339600b80111e45338e1748ec899bb47fc16382f70941336e1e5917a99a717742cb4ccd85c621d2662c30303d201ea65ec3a305e2084242bc04b10ad315e0fc8c5699771b7c243cb8b090e0be45f982af1652075265bc533196b134c267c4cf196706d46d785df0b6632cc07e451f8c421cd20cbc1970a3d32be2ef84a501f931a62b8875498c30f143e94c5f8bc6067a38ac38719921dc453085630b76178c38a80fc98af07441e3843110ee00ec258800b013e01a45c04c4b84be073a61ec45710ed09b61cf83ab04d930ee220822f0ccd25260248948986f2f243bd8c33883a) (q (ReplayFast.packedGroup 6 0x94c16485d480ff0f046f986d5078a2c645d284e51e8201fc856861103d607a4169855c80ff02441e29129000a01fc6fc8c9e81930f046f983d3078237cc5fa83bd0d6502460648d5d1c4a195c1e083bf078637cc296853321f202440a1815121ee0e7487d816b01fa167422790f106222e945078bbf21ea19a43d68a251436267c24c8445094622f452b88b10e76104a227c5071aba03241e08df30a6a40f429990f90286054487b8739090e38a21cec3c10c3a37ca0a8c3c1019237cc0a18d5d0a6643e429a903d0a0e344c16582d91c521cdc5dd414381920f046f9814302a21b5c27687a1194105460a1859d012203241e08d5d1be614cc87c8657077e0f0c0a890f10c3a43ec1888ba5141e2efc87a86690f5a289450d84990abe111440a8412862303241e086e51be505461e080c91be60c440a886e51c450c460a180c9078237cc186c6e102a716346434143812203241e08d5d1be614cc87c8535207a14b4712850701fa050c87b815321e20fd41f084871ff224f4143c16920d505ae06483c11aba37cc299809102a643c40a8864f0d79054606483c121f643dc6ae8df30a6643e471290f50f5a05420a9c6c7177d054631487390ea2295a0a1c3c1019205446f940918a0e38946ae80c9078237cc2968535207a14cc87c83f1090e02440a18151823e36220a1c3c11be61b5c71481090e6e050c07e84ed0f421c220a1c81f12760f04259846721ea0da455190fa8123357406483c11be614d481e853321f2121c1f883fb0a5a389432b850721ee050c7998a61084643c459b80fd0e7224f4549859d145a38a449d8933023e200447886390c66075c1888495050e054c01b83c11f2e02ec0a8808301222e044fa41518bb20f047428e89000a0f0c0018471118a22d483588bb02d611141ce815100bd054e1e0803720d6034c0b48ff882870f040648d5d1be614d481e853321f2121c2968e250a0e006401180fd0f96050a011c3c121ee0fec87c8421096a43c459b8739152638a44c4893300461cca0a1c3c101923e5c00c8d5d1be614d481e853321f2121c1f8852d1c4a0efc002850701fa10f430e90fb0286054c186844f017a15dc2648ff920d6283c05b90f5049e0ccc4b74487878237cc16c82e31a9e431a227c0c907822dcc6f9430d81920f0487d8d5d1be614cc87c819904eb26343d690f48287039c5d58143076230ba0a9c3c121f643e40b3810b0332207c87a893b06d103266ae8e25078a0f0c0a9845308ae113c6cd80fd0b8e14e42f185e51c4214b47da830d225a0fd420e841f15ae449c59b8f410e7228b45238a57138e09d451c8e3b0b3e27d42c38d5911ca262446380c9010e11c2186c20d078a35747128153089e114c07e852d0a76412c29c83c31c42115c20e841f15ae3d040fe8acd1aba38940a9844f08a603f429683c5083a449c29c83c31c42366c2f18a9b226214ec825841f1e8207f413a873d08ae2b5c3738ead1d52171c1e086730cda36cc89587ad1466292c51e8a510b3e125441c84de84eb0f145238a570eba1eb452a912b0ce6119a0fec3c5224e0fec39b8add1b1a0c9c0e990d905c623ea0a9c6b31aba38941ef84191a76140c5638d5d07be10642c7841d1c721dc471283bf078a141c7a09127225a2f0c0fe8153028e32343ac815b215a1c941d083b103a6078450790d904de44ac12989ce83fb0f1420e91270ee23d0402883fb07820f0c5238a2d144216842e5849104ea22e446188df08de161c342875b0d0242b40f08639061a24340fe8b0d12722c4c3788621090e44ba5e1cd5d07be10741e2912708321ce489785390c112b1e6ae83df0832163c20e8e390ee22b1c0a986091aba195c1e083c50786171c29c8e210a5a3ed47a09127225a1ce45238a57145a28842d084911c7611144fa88b91ab2230c4c480bd08e12b1e6ae83df083210741fd8e390ee238941e283c30c1214e4710852d158e3ed48568f41224e44b40f087390c72288418689111756214c5e189889c770f1412781770d1a44aa71cc5e31afd38de1e28fb51e8202f48034d5d9aba38d61e183c5221d38ce15e8bb69c63093c57a4e2d87860f0427990ea9abb0f041e190eb1c4a38b42798d5d0d6538be227842b07bd38b61e083c321d638ae2ee84f316dd38a608488210e41389e1fd87f09c4b15942b18a9f078a0f040b6852121dd388e1df8a0e9c4344bc29691189c3f0b945d98ae089a70fec640419b8dc203f40cd853109a5313e3c9846b189d387636e89d292d3107c60e80ed12d1386e1558625054e04ac0058d2501a2386604e80389c2f475c70ac7e517a1384e20f820c865f0f148f240f381ee0cbc0794217a3da234410b88489c2329b446791651b6e1a9a552c63f15493816157835305552b560b78ad51c09383e8dc8b2099ff0b8c67f8bd49c1b0b8c6958cff99fe1c8a705ce0b002600347904e0b9efe003c77d4e098092012c7ef4e078092012c7ee4e0583be18da197c321065d380e0ed8c309c030fd40da853b0f312a060078a809bff08bc1158f7e9bfb033c3324c1f84a6458460f41e983d207ac03d47078452011442987e50e0d37ee37d841d195d37e617b83a4999f0f1c8bd8c20863b051c18e8c6907ed2e8e45b8ccf15dd1cb636c83a518860ba4178807b057e0ab41ac870e8b631cb41dac3b511a106560ca85b11745) (ReplayFast.packedGroup 6 0xef422d402581f2006401283630842116c21e447189d6373222dc5210a6a14b427987cb188e03f221ec02507823fe407c83630a6a40f487c84210a42278c8358169136e0064002850707ea121c23289b102161f8440d898f0a26116a210c0f9004a0d8c29685350a42006403f83c10a0e0ef487c903d087a121c30680238046165c03943bd8a5a148420c83b7990603f21b1c01901f201fc04883c10786446c8759113223244441258565087618342288c67191a0c4688b87a303ed092e12580f882af0f0c88891190122444c1e090eb00fe446c6468157222d092e1e183c1190243aa0fbc78303cb1ce452a402581f20f041e1802521d6320c64083c1078643ac0f284291c5603f2012c01901f2148429a852d004a10843e580fc804b03e4296824b0a6a009400c87cb160900961e0807f21f603e429a903d21f214b4290801903ae141c87a87ad1436383486383f503ee122428684ab133e00944c6424b883a14020cfc3c11be60f0c1e28c37221d03e61e283c11be60f0c88780f90ef60f046f983c3078a443c61980f9878237cc1258503078a449c07c80910786443c0cf8aa502d6092c1e08df3083e3d0420c83f10aca44bc1df8311052a03f48258db303fa0ae638682b915f90c461e08df30d6617045f28afd1b3e30320b5c3c5225e0244894807f02d644c2125c3c5078237cc07c912f224e0244894807f226244b464687830e7229546c387a2833f0f1407c912f224e0f046f98091225201fc898819f225a32340abc7830e7229543d185bd02ad067e1e0820d1be505ae89586ab0f5a294207cc3c11be60f0c1e2910f01f2384c1e280f9224e0f046f981d71e8208341e08df3078a0f0c887853900fe0fec20c83bd07a61acc0a9c6d30b821c243878737056218e4488885312ee306485640f9812201fc1e183c5221e14e4293846d02a644a4898912d0f06449c0b5912b18fe1aac5268a4f0f461e94306835f01f227ea0b5c09100fe0f0c1e2910f0a72149c2368153078237cc658816b073a34443ab416b87860f1488783c11be632c41e9852708da0244894807f226244b43c1816b149a29542e087a514420d8c32e89e482d70f0c1e2910f078237cc65883d3012201fc29c852708da054c8949131225a1e0c8938ead1d521d0407c816b07e2107c304859d1b060f041e28a4f147628c44fe86af066a279c270865d24be288c44983b70b9629220b5c3c3078a443c1e08df31962067a0abc5c107b903e61e183c5221e0f4c048912900fe44c43c182b10dda03e40ab862b149e16f451b4157943216f450940f987860f1488783d30a7e14e41e08df3083e201430480f90b8a28ea0a9c3c5225244c48968783224e0f046f983c3221e0ec41d4831f0f4a27f452a86ed14761b4452786ab225632c4304407f82a602440b5815704960f046f9807f19620c441cecc1b17c20a6c0e843118782054c6f9807f0ca605ac6d9831103ce01fa188c3f1029d01fe0a9816b078237cc03f841917d62fd203fc16b00fe14e41e281532256092c8938157078237cc048912916323d04304869d0b2a1acc1fd8fb5087e223c1178b1b19f642b2125c16b0782054c61b8df2833f092c1fa415782d62cd4188819f00ff0f040a98df302d601fc0488157073a10745db83b1064e1b343234157878a054c897912b012244a403f912d224e32343648156833f0f140a9912b02a60f141e08df302d611c40a983c502d6157429c831121b20f046f9809122521aac0cf83fb083e1d247a0458780062b0a2aec3c504a64362188c153078a43640b583110a7e0f040a98df308322fac3fe4471986e449a188c3c102a637cc0b58cb108e230dc1e28153225644bc048912900fe44b48938c8d0d561ce41884471878a054c0b583c11be632c4129912a82a705ac03f85070a4214d4296853302a60c3423880fc89cb13945268a170c5e277a272c4e513a218ac4ee44e58c6218b450a447188ea0f041fa8cb1084643e481e848708e1113e8bd8f9682a71b840a9844e810f132404389890dd2262a264c9c70dd22722227cd27089d12560b489bb12e602244d7444f82d6148429680fd0a6614d41e0903d078243e40b5807f0a0e121c227842308e3008c799444f82d601fc04883f509522efc646844e88cf106454f444f878243c487a90f721f2055c87944458aca158c54f43d38a7236aa1cec41d13690c464fa86cb149905ae0b58e3485a7457c408422d885603f20b5c3c30782054669390ea828b08ac6d6414384a633fa064cc671576322a03fc07f0192050c3b58072828732a403f40c9877e234a03fc07f078231446f9407f9c6a0f0403f8d651be501fe1e083c521de01fc373875b01920cac4c8843f0bc617742e3860501220f14894912b02861dec8934143800a0f1431486ab0d9229445158a450d1a088444f886b045a244c2d18660819301fc29d85e50bc6177429c875b01220f141e191291d523ab48958e2120960fd43bd841f13d6449c7a086ab03fa283451589c5148a29340a2873d0aaa287c1e2904b225644a461b83f5224e07f41fd83db111e301c856407f80fe03240a1815101fa366c3ce4151894a2fd20a1c6b3077a10641ef40c9878237ca03fc0c9087e0cac04883c1000a0f1400191291be644ac03f90d9028642b4129822b0cb6227c3e081d70d5235cc89341438656)))) (q (q (ReplayFast.packedGroup 6 0x2bf40fb912c81130e746708088821303e41f883db183a159403f8091078a11547a09127225e047c700904b03fa04243648d0f17ca0eac3d48afc821302441df816b05721a7a07cca9f0ac616ec07e8c5f01f20fd4084411f878a44bc048912900fe44c489387a3225a32340fb4109878a0f0c8878c8b0a5e055a07ccc5f0ef62a7c06fc3c5078638b48874089878a42b4894912721b23ed40ee8231048e273201ccd3b0d6500ce0198fc5045242ea019c22f041d00961498ade8047159c4da401b83ae01fc04883c101f20094019816d21f614d4299903d21f2006c1f88aa5090e008c46d90c7038e1a9442c824f22ca02fc8354023806605b41e080f90a6643e429a903d0036121c0488aa507e201fc87d81d70a0e43d43d68e0d1466281452890c70d16072c4fc401b803600cc1e080f902da14cc87c80250a5a148403f90fb012243cc657843d21ea11dc1f087ad0b3226cc2dd8a5114b61964512401b80660f0407c816d0a6643e403f90fb012243cc00d8025078a0f0c011859d0c1a00e465790f513661eb44cf8a1b147a29442af86ab0d5a104c457925f09c100e60eb80f9004a00cc01183c102da14cc87c8535207a01fc87d809121e6001400183f100723ccc83588791f2e08bc0aa833310da196c8ae8120807305b400c842116dd008e1e0816d0a6643e429a903d0a5a148403f850707c203f421e84231e66121c011403381f200cc2908565049500ce07c808909d62a7c019808901f2037c275803907e203cc0844117899226f2084c0f91106022206fc0f90112180401c8e1d0a91022604483ef0049022604480911a6d021e1f08bf501f900e607c84f3004a0fbc07c83c30a6a3e94048911300fe446c1db911720e61e0c117815510d6244c63c86668067006c01280f901220f0c0198039088a021c07d85350a6214dc5f691131f4a03f40448cc9077a0d8c117911108da445c0ab873902b62a844f24087804a006c01c80f9010e13ac69d80fd0a5e07d2043cc1d010e07d201cc42b01ae00e2019c025003603e40bc804d0622045c069856501be15242f1887c8037009401983ef0035037e2988202803700cc08f80f903ae02441e1800301be444c7d28109031e3cec0f883fb005a1fd44258af9003642720c7c0f9021214dc01980df011200d41db8cc902ad042601983250ad203e428684f3006a2a7a06fc3250ad214d428684f3183900ce1928569023e009407c807f0782141c0b690fb0a6a14cc81e850d21f200d465790f5090e0da44108108804b03e40eb80910782141c012803302da43cc7cb85210a6a14cc81e90f901be047c192850d090e042440b881d2342216c57c81219a56424c0f690c681bf009406f8c0b01f200cc0b6852d0a42037c07e83c10a6643e429a903d004a3e5c048845d1ff201fc87d818f07e2121c13a87af024200e479941218b3a0f047428e89078a02f44b8897b12f2048424c889309de497c270897e84eb00cc1e080f902da14cc87c8535207a00947cb8ff9012243cc0eb80030a0e383439190c7127624cc3fc91a115f2424c0f681ef03d63ccc878839d129602f44c389890c5600aa0c7c0df00660f0407c816d0a6643e40128f971ff201fc87d809121e6063c87a89b304ea1eb452880bd0d563ccc53090f0831f00cc06f843d012200cc07c816d0a5a14cc1e08535207a43e47fc8025154a121c352818f15da26c418489fe81bf00cc1e080f902da14cc87c8535207a00947cb809108ba3fe403f90fb21e63a14744848f08b63ccc06f80bd12e225ec090844304ea1a1423a897d08e21ebc4c64471878620b213ac3c121f201fc13a90fa88b705b4211843d0956141221ec3f502d900ce07c84f301f200cc29685350a42307454f841d15ca106407e86b301e7170c07944218b7203ca1dec6d706461704633413ba27644cc3c191368067021c07c81d700fe02441e19119011200cc664911106c60edc88b815707f600d40ad8bd9027634321dbc6d70c290d8e1e18091222601fc88d87810f06445c36b8322806702241e180251f4a3ff479d80df017a03e403f80910d2200ca0f2c0bd1315056e1e19117223210c459b81e4811313cc07c40879c3a03e2019c3c32226446c88b87831316360c3d1402581f201fc04883c107860094299852f0a6e148c88d90eb22263ff401991170f060c4471683b70c1a1e8c51d8c4708522b944c9815b1462262c0438089156627da188c3c301f214cc2978523078243ac27983c3078243ac641822d153d00ce2788c6719061e6454f402581f200941b18033022e07d4298852504071a4410183b683cb0794888420388a210ac43b815683eb0f0c88c8091222601fc88d80f903e215942188549222218042ee8073166e0c420f8cc8101f1045e290852d083e11c407e84f3188d00ce019802506c603e40eb8091078205b487c90f31ff2424c29a903d022e431c0fa81f903e2121c4a589e320d643c43688169138a271c4d886ab0c56072c87a89b7175e1a9208bc00305c608ac48c4033804a0d8c07c81d70782141c0f6803302da43e47fc90c70a6a40f41718d2b10de41aa019c02506c6080c0f680f90786141c64183bd0aca107c2158033022e3ff488c90cd01fa17942989073208e05a424a824f19990ef654f83df0ac613c426284c708a234f40ab436381f20f041e18f3b1e66) (q (ReplayFast.packedGroup 6 0x200c3c34057878a0f0c02b910e81f333841ef40e784260e846ba40e19e5a3d3c0ee8f2481bf0df46d4833a807303fc71a80ff0072093c0e880e0812f0f1489386ab2251021623e80848073006c0da803908fa025c042c0271afd00e6073824f03aa006c1fb81b51b5e025c04280390d0a0f1407c408580721a140418ad91326037c344898d010a272a06fc0df130e02144e2410384b2094c7fb40ff80be025a07ccb5d02a6401a06fc0df01cf025c01386b309e603862ae803881bf093c0e880390d0a025c0138b0d07bd025e01c824f0782025c00d81d104a6431a04bc3c1078a43bc1e180c921d500e612783c1078a0f0c01c90eb21de43d404b8ff904a2431c0e8801b01931b9465a409787820f0c87583c521de0efc0028caf08fe0fe46ca83470a0e024400d90f9207a43cc0e884870d4a12cc04b81670216206c8b287d116ce0cac10f822f089d025e05c80b7009a0a740738a610da102262b5856514f100e601c80df0111025631086a28073017c01c83c52256016e01380608073093c02f8039078a016c1f886a52255017e279808880b7009c1ef405780360fda01cc05f049e009c04a805707f232c41f3803880af015c01380c91ab61b2414b86cf05360a7400e877103a242cc56089cd13aa25d402d8fbb009a16b204ac05f012a025c064c057004e02444f583de812f06d46d78b5d02a502565748cb107ce03f42758089804e1aca02fc057078a44ac013805f012201860da847b1afd017e65883c500be401c1ce825121b1017e1e29127195e11fc1fc8bf5083e024400d8f410f2e44a46708109215a08ac4e6405798e6009e1e283c3004e443c02b811701122f2202bc089078a009c1e1910f022e326c08b8027078a449c02f8061012a115422b912903ae02241e28057004e401c1e1910f022e0fdc0da83fb01fe264c232847b0bce44ac62686ab1216261c4e28a59010a2a7204ac027078a045c22b912908aa3d0404483c3221e015c08489dd0d5644ac1fb81b508f603fa030c11700be115c1e280271e82449c0708057200e306c5f0839d053643640848251139d017e1e280271e82449c04483c3221e015c3ef8e3700c2075c02f86a91a82000c31b8395005501861e280270191017e02b87df0112009c71b8981022e03e41ed897f0a9e0fec4c383c51f6a3d0489390071d5a3aa41e1910f087e0f04002800303ae00ac03087f70ff20a0c3ff8513121e017c31c85ab069a06d42328103012a025c4c285cf06ea04e42c488e911c6225c46c874309bd03e601383c501120f0c1fb910e81c302241e283c3004e443c252815a81130f141e18027221e045c02b801b0112114425784b11ae60dc48938f411c6e032608489748113045c044841d01f1009e08b802701920f6c53c40c99902045a013c3c3023e045c048801b01c203e4306845109620324013803b1e7503861e1811f00fe446c048911320e6015c7fe8117095a15941d9808908623cec59f91170f06048422a85c11f4a03840f24121878601fc88d80912226445c3c180fd0f46179429889c902d2411a08fc11702c2047c256841d0111047e02b8117024205844f18533003601fc04880f90c1a12bc6b98c8b191a1e8c272900920f2413409d811e82c30efc08b81b502a613cc2da85df04a9048629a81b50a6a0fdc1ed8d990999045e090811707820f1487783c321d60e4c53c85df0df20fda090c3c103e2045e08b84a5031d045e1e083c521de0f0c8758535207a024422e85210a66015c7fc84591b3617042dd8161172238cc87b906b1ba6045a02bc3c1078605ac2528057024243ac0b6809100360fc429a845d08b22d543e5416d82d60f041e1812121d611f402b81890df205b448d418987820f0c09083f721d5048602b84f300ae048454f83b316dd04860b581c30902062409081ca8387070c02b816b094a120c2f185df02a5070e0c4816b094a107407c8bc8831305ac252808900ae062424081c30396182c48d41cb80ae05ac5978152838716ec273418982d6129404480570386072c23e841b0312054a0e5c16b094a022402b81c307b6120c2ef84cc8387320402bc3c500ae0f0c88783c11be605ac25280f907ed015e1e2816b0786443c23f912b078237cc252843f0836107c20e83e11e82449c22984550b8644a43648fb50d5626b402b81d70211015e35583fb03862c6c5688057130d05ae1e081cb1be60f141e1910f0ef607d444c81f7078a449c1e08df30786443c04484af196205aa0fbc1cb078a0f0c0da910e83eb0f141e08df30786443c3bd81f5095a02240da41f5878237cc1e283c3221e1dec1f987fd011105b62da816c83e30f0c0da90ea83970f041df83c31a6a43ac0e58a7907e645ec56b41cb9a6a1b943e6809108b2063e256843c804f0f0c03f911b0036444c88b87a30f06262c50c802713c105b62dd84cc82b712b41f94157a03e1e0c80d415389e61332090c42d029d045e0b48116823f05a44e440f3895a10da044c0f901120f0c1ed83b3078a2dbc887408981f20f6c2b28c1d07e20224296853501e603f2044c0f907b630741fd801b00fe02441e2808907a617047a09127226244a408489e102a61e0c896410983c2077c856861121b1022608480f907e20f6c00d807f01220f1422f9127226244a489785c1011205ac5f28621023e0c8c646411f878a) (ReplayFast.packedGroup 6 0x16dc3b58596804741dc36b8023033f274c8354023802e1c4c83b86d700ae41cc283819f1e3a072c81382e30046134426a81f1071d008e1e585dd1b16152462e861d0c2610d401141cb80ae41cc2839077002e072c26a838f07f61b5c6f481d903ae0b6432487050555072e83b853100ae41cc2838b6f0396314c0f8c3fb03b3000c4808de9127234120e5c0030aee41dc36b83cb00ae41cc7208e4505b20b6c16f82ab027e0ac419587732106165c629894f0b3a23444808de907fa0ffc3d785ff234225440ec8897237e0d3c3b2419f9572058616c8d1280af41dc06481cb02c241ac02b907920ee141c299819f20fe000c8408de31a9d072e834907702c241ac02b80ad000614cc8408535204e0b8c28390790396067e299852d0a4213c41de846701f9058602b9077079a067c0b081f107ee0d6c62a860b0c0615ac48d41f182c2067c02b9077000614cc840850720f2353c16c81cb1a9e0bc437283cb12c60b246e1813d06b21db419d4161a0ee058406441e5800625820e1ccb920f9058683b819f0a66420429a816080ff01fc1fa419f800641dc372906100ae41e40cf80c9196e141c6a7908105b2070c0e5caef20fd070e00186e5196e42046a782d90192141c83083cb10ca214c3f281b7210623dc83e86fb141e3f8c83d804910bd06de001862710ca1f944298aa320f6217c0208d56833f41dc02b90791be241a20c7c6e50a6a133c4214057a0ee015c0b1cd3520d5015e83b818f20d2015c204906080af353c17482f1019214b43728cb7084a0f2c0cf86e700ae310c5078ca300f6090407e8b7f02c5015e0018ca705b24204283907d11ee420c30e8ae3033a26d426a8056833f1b9465b9081019214b42838425079641fc6b583a505b2067c3968ca30775067e001907d11ee240484189390c3a0854390873715c626d20c7c18f20c2339c001818f20c241dc37281a1204e420443291d71a56065e0eb887a831f41dc0c790810a660e1c78e81db1bd1063e00186e50342409c171818f20fa219c6f48fe303b611fc5308f1c831f000c37281a1089a409a0c4cb63075a04f20b9c71300320b2436c8c151b8632f417b8cc506b20ab20b7c0030fe505ae834902705c61c4c0b5416d96c604f41bd830306320c6c01e416b8006109c565803d094619220b0c71307920b1c0b98b6306f60c0c1d48319063606dc07892570b7d056e09c925882a71b7465b413b89e641aa09cc003155502ae29f889914e202ac5ad412191ce06f208fc003104d045e001851515dd0426001890081ff10bc116409f87de2a243c4800b00f6073c190809e81f334e415540c5838e10041bb406d8b8601b40b240bd80f607cc18140bb874202ec1bd8c171a5a2cc205dc3a1241a154c5984097a01244d423591108123100c57040858006363c7d64081800647b203fc52107c101861148c1e80bf12a4350405b8006204a02bc3fb0b9900e60018866800b000c0024027884603f200dc8571fc6006c66d907680370cb4689907e800b13745ff40038782009c00282230006024400d90f3045606e48494005800a000e1e083c3004e43ac0648002800b001401c821d10da24d48ae91ef07820f0c01390eb0006141c03f801b0a6614d487d90f9207a121c5ea83690216431c87a81d104d20a1c7fc402d847e1f22013c05f0007009c1e083c50786443c6f9802d033e015c85683df083e1064001801b13262eac1fc912b0d02025a001c3c5078237cc1e1910f004e067c02b90ad07be107c7a083fb224e00b405d8039000a000c0dc8109044600ac10e91650fed015e01683c5078237cc1e1910f004e015c4f4841f19360f742f184ab0c11015e1e29127005a02ec1e08df30786443c01c802700063d040f08057044608a41158fb522521fc404883fb08320a2401592410fee44c48b280bf20ed015e01c80051c1e0872016c3c5005a0f0c887805701220f046f980850369015e01683c5078237cc1e1910f0072009c0029129033e449c02b83df07f6107c7a0805b21b205bc3af8859225645941fc821d003633da02dc027078237cc0cf80f9078a0f0c887861111b6025c8954057878a00b40cf912722520f046f983c3221e00e400290ad0456161c10e90d910d637ec8d0912b1642025c1b88f40805b0f141e08df30786443c013900700ae0dc47a0802d2252016c639912680b70f1401c810901fe42b40dc861104462bdc86c402d878a0f046f983c3221e015c1b88f41200e3ab401c80270006195c0488bc9224e04244e789d513b225d406280bd07be1acc22483fb083222e446088bb118624a402d8c8f036a32cc08b848913b621b42e385a10fea065c016405b8072273c1e186850466277451389d70aea11ba02bc3c5078237cc1e1910f004e006c02b805b00c22c3202dc05b010103fe44a91b91655016e1e283c3221e0f046f9801b00b502061e283c11be60f0c887801b19363d0402b83fb03ae401c8958081012e1a0471b896501fd025e1e283c3221e0f046f9801b1792449c02b83fb03ae00e48948097189a242c0da8a59117d02061e2912b004e0f0c88783c11be6006c5e4912719363d0402b83fb03ae401c856888f036a44a42328cad01fe38dc359811710d64684590822324821a0c04083650a061e9a08bc3c50072009c0028221043a088c9209131066641da07fc0390006))) (q (ReplayFast.packedGroup 6 0x7620e1c3a91d91067e001886880af015c8358f1d20d2067c83f81c319ce41820e1c1c305b207ce001892c8387006c26e86df182e0ac47018851109e46d448386f50e6e2c3c398419fa0d6186c8348f1d004641820cbc4d502f70b2c47940579e3a41a402b908082c7000c1c5801a80af41ac008801b00ae41fc09c907320d6000c09dc947003504e628a8dc080af072c00181db0036008c83f80dd20e6015c43440dd8806287202bc0570dc6420c00d8e411c8a000c26e81db0c3e23448f685cd236a46841fd840f081a24bc70183f704f20acc28384bd0af215fc5e640578006076c02b82b11bda0aaa02bc0030a1e380a011c00303b623f4468915d2342071c6428e02803741dc676802320c2006c02b907320ee29e41c984d516d241a46c882d901ba41e40ee84f303e641aa06ec02320ee006c6c882ed05ea04e483f813b14f20e4c5b4906909d2058c158920d065605ec8418c63086603720bdc003003641dc1c9857711fe05ea06ecd451bb203720bdc00320ee006c6c882d9079641ec23181c281bb41dc00d8a7909d2318c6a2807b01ba00ea0b1c00320ee006c0118a79027241fc26a86dd0b6104ee83b8023003629e41c98b6920c23c7483b801b14f2135402b907320d204ec0ed81630682226c158915d19f22d8a011c02320c2006c83b8a79027642040bd907f20ee006c53c84d50dca015c839819720f2100466f889b113a45d448380c71686409c1588b46832f000c840819f1e3a05ec83f9077003629e426a805720e614a40fc8d6705b20bc40cb902720fa147447b90830c3a41ec62d83731fc60ac45e589a4833f41dc00d8a790276003c02b907320ee006c53c84d508060e3c28e8d67204d008e830908120d2008c00d805720e641dc53c84d5033e41e40ee84f320d607d40f9c0170189067e83090770dca067c840906920ee008c00b81f503e6075c10382050e360ac45b1813d06f618645ca830283e7000c840802302f607dc8138197089a41f20cbc00320fe006c83b83930aee29e426a86e50796283c83d8373056213a45b1813d194e0cac0f988ff032d07de00d907716a629e41c985b30866022407e85e116b507d600d82d905c607c65739026832f318c841417ba0ee006c5a540239e3a076c01181c710ba266400d805720e641dc3728a7909aa067c0b1c40319bd008e00d907705b20b8c8138a7916c603b408c401b8036008c0bd800302c641e402b90730a0e065a0bdc35b1e39058e01184090035008e00d9077156e008c83c813920fe000c283817b15de420209cc16320c2005c83b811b879604e400540238046046c17c801a80474184001805720e6006c0bd850720ee0f2c6b39027004607e462b906b002e07c4005803d00822cf20f8c50707f602241c7854909aa2fc20d2d07d11ee420a011d0770dca3c74011819e832f095c5a8417b85b2046a0b1d06b0d2241da011c5070045046e83b81630a0e015c839811b028f2f1483c411b8036141c2948f1d0047000c02b8de520e5006e011801b20f241a42839077023641840b1805720e610040cb8132823741dc2839069003641e401186e500ae41cc0ee8a07026641ac20582451e39008e83b82d916c60b1c83b80232102006c16c8b631a262ec4372872e8047141c00d907905b241dc834805720e62d8c011906b20c2344c83f839b0e72409c50885311e3a0f2c00586e51c0a13cc3ee8aaf1a4a0cf43e88b8c80470ac45c188a32342300416390608037006c835805720e6141c83b84d318a5006e83480230035037e0018cb88047046c011850700ae41cc06f814700061e4c47e88ab22ba0fb46b481c68237302483b40df97fa41da00dc0030a0e41a4011801b210241dc29781f10dba418483f805720e60f2c08d907d141e41ec06f84d502f619d48418783034a0dca06fd07700364204283906900464184291852f03e2046c83e8b6f01be051c17a82ed20ee2dbc02b907315723c740fa860d0d8207cc2cb81e7173a11e457641f5800641dc5b7805720e603f42dc80f711fa0b0c49286c300f507ce21986c10c95046e83b805720e60f2c08d8fe322f601847bb41f1a0ee1b7483f82d901be134426a800316c60ac436e83b50e5d037e0019077027e0cac36e907f079615dc06f8a0f20f623fc13e908281bf418483b8b63056204fc001907d00ae41cc83481f11e3a41dc1e580df18b621947f1885322f627cc8df40df800641f402b907320ee18742cb80df18b6197c3ea8fe323163dda00dd061000641a4011907f00ae41cc283907707961b9400d8ab91e3a07cc83e8a0f20f607d426a83731926420c3c181a591fa23446f489251226069463b41f5a0ee2dbc2ee871300ae07d42cb8d8b0b722aba0facc9320ed07ce001805720e641dc1e5811b11ee3f8c841917b0c3a3ddc83d8441046224042a882b512721ba4390401ba0ee1b94011907f0e26005c02b90730a0e0b641718b63204e38cc292801b09a213541c783fb0c92075c6f4401b8006015c839907705b22d8c15881f11e3a04fc19582e3204e1b941e58577003641f4507907b11fe420c2c6819b001604ac69280d10866386200dc00320ee0b6409f832b00ae41cc41590830c3a41ec62d822b0036209a0f8cb25159e380a0ecc2d711e5008e01181cb8c364182011d0770046420429786d70796189c27a89a716de) (q (ReplayFast.packedGroup 6 0x145437380570c5214a416c89ab09861c8c39084d709b21ec4189893e812301a478e820321061b5402b83c9036d01a60eb80030036015c46888650c3e46843f288ab041641cc0e8824f112a217c42b88791fc500ae8409061013a00ac83f806901223c7206ec1f9084e25b2048c0030036137402b882f10ca1734813885307f630c415882f71c3501a600d907f210203748398003003641fc26e8017071500ae0019061013a41ec840801700d2420c0158f1d012241f4327813b20f22194468885311e232ac111816320e61fb4200843f0c6e1aa433f4163a0c2083c02b413b80ae07e409d40918006006c840801700ae187c0f38865115641e44298c310562081c8408057003612e4048816309aa03d40958131006a3042048c00303a2074c12782d90f7e1f5c47b402ba0c2420483d809d0036015c015907d012241cc107c9670dfe3f8a015c00320f6006c00b861f10ca2344455899910a623c46188cab0562088c1059073005610440948b390c6e18e426a843f0d521cdc386867e84171454592402b8006006c4328853186245bc52c8901127241ec03490830c3e1fe43d686e7002e082c16c88f70e3e141c284830f036a0fdc4a2846507f62afc3478abd0055082e001886510a63474618412592da2fec092409d8036420483d809d20fe13740eb882f0b9a409c1fd820b16a63c72105d07f03ae420402b801b03c2037483c907318b219241ec8754813b000c0eb805700d2420c04e8f1d040641f458b81d11fc6093c1308267009245cc19582bf170d080e00180570f5a24048b7893914b2079c1019078840f41cc28a880d069623dc81384d505b20b3a101c1d703a2074c12782d90bed079e0018057003614a416c88f70a0e14541c39072813b01a484181d7002e078483c809d20fa04ee4b683fb00ae2c5c7f181250d76193c00d8ae120e60f2433d843f15610276001801b00ae45bc52c809d0a0e145483981d1123a06d204ec00300ae34c447b406980362a8c4ae907309aa0f8a02bc06919ce04ec8398003013a409c00d805703ce135454f83fb0cdd079e04e90270772006a09dd2590082000c034813b00ae107c1fb850700364184172895709aa004c23383dd1eee11541e9409d800601a436f82fb1c0a04ec02b83c700160104014906120d22e2c09580d11a4a15641f78d21013a01ec19d8f77006e0a6c114882703cd07de00181db10ca067c42982d912ee0ac460b41e783ce41f20cbc53f0a3d0486001886481c71dc460e83c701c6002a034d08100360484813851900d2065c83482c71a1206ec30d907903ae0e6483f412180ae01a40cb83c7024101a6830908120d201a483c81dd03ee409c0fec2e3033d07de834906100d241e40ee8057032e420400d81f720e6072c83f81f107f62d4c67a816b0532386c15e820a839704ac0e541f7832e015c8308069034907c65818cf08397140c16580f4834b107c0934069832e006c840906900ae21dc2188cc90e2a135483985151356233446a915d126a01a481382e31a0a34aa034c057078e002c020828100263ddc0348cf4832f420409d8197058e06ec0de829304220e841d4831916f60a9a0cbc19720e6006c28a8e1f00ad065e61b805682df2ecc678413b8006015c78e9061001e0f1c555800a81170b640cf4065878e0b2c2a9850301ee0d5c359806d0015015e834805700ca339c8359061027641cc0b7907f002e069404590270186065c1588d5320f1065e00b816f20fe0694045902705f6065a045c01b09ba1eec28b808b0bfa233446a8fe308ca47bc8ae8281021607240208768834b006c0b7907f09ba005c16c81a520f23014504850703e1069616c8197803605bc83f80170dbe2e2c60b82b1032e409c3dd85170f66232c19f83fb23421cdc2c141979c0a04ac57385590a0e01ec529820507f62d4a06cc0d9040a00da0b7c6d3002e006c1658b8b1a26154c06182d905ea409c28b8a0720f21d3c0cb896b0bf20d641fd807b040a192209dd06b027605bc83f413b8006005c09d416fa0d6005c68982d900060b2c92c804123b221748d190790e9e0e1c479896b15c614e42cc416b99ea05ac5a94065a102015c83590690036069483f80651a1241e40b7813520e505be00d906b210241fc684907902de409c1e4812180160b1c090416f8a320b8c4204065834a41fc840906b20d2006c830801700ca41e40ee80a102de1004839416f803641ac830801720f241a40ee80a107f6015c92c80410ade409c093ccf516a6049c0b5c2990632082a093d25915ce349429d818c81431ef45ef8d1880cb41ac00b801b034a41fc26e908120d2015c03290730a2a28741fd80a105b2049c813856f0bfa0e24422808b00821194127816701723f8a093c2d916a6075c0cf40a1a0e6420400d851509720284813854705c615bc50191e281432d4c0958ae71c363494103820515160b0c55a809900f6182c1bf8be70b520862032d06b002e015c530842702d649645a9812b00ca33d40eb8207040a0bcc050816f00f6049c1588c9c80cb34940328cf4834b072c8359069034a41e40ee819f00060b6441d8d2c834b420402b8d13034a1354165855301ea04bc1bd81f582560c0a0d2c6d91a260b640d2907307c6006a0d2c003070e29842138ba50a0e240449c87210e6e192432182050d2e2e840d241d989aa) (ReplayFast.packedGroup 6 0x1b8c6c944c984a6078a263c87310ba094c1d2915a898b22ac8da816e897b0a3c4284455856211548d144af91aa22b40b7c16f135512b614784a590ba21cc5e844a3834e047a24cd0150f863d7a068c2fb01a200a224ac1a70879117600b845c890f094444a41f59a8a0b2c2a98d130b7e0ce418d81f488fb08ac21e447587f63462238c253010100fe663803e88df07f411482b104aa030c824446d8456119e42482b688bf077422ecb8f06ee116e42e82b1038e115616c8b7688a3012c133433d808e0cf2226c1fd05620c12224cf3d06eb094c1ba41e5808e0792046c1dd01190b4e1698926872b003c0ed8395111907f6009822903fa06c2222c22904a9110e0ee837e887b0eb45c2443b83ba102c6f38a91026510de0098229043e250c0d841718f3625740b89184883310647f2417582ea06c2217c175043d10ae65480730aa610ac1ac8c44885732a40398b4b0f42334a210c4f512b9106e195834c883345ec7bc441584520b3a209c229023d10461fa8c110bc6184c244440f90a62caa034cc3700d1103628a85c888130b641e1438b89aa0e2a1ffc2f7132d0ff62ca853b10c50fde16c8996876f1b8c1db8af087d3350c5d043e78026099a1f0d1b302110f6e12f8c4087b31c1c09040f98dc60bdc07c8b0685f30be409043d7849e0d5a1e9c2b1054d0f3e0fc8a94878b328c624842501922fa439643c395d60a5a1e0c2d906810efe0f08376877b087c438855a838b003c1334191a2ba45d432981c7038a0b6412781910f8e1a9a060c8f9052d02ee28180c10596154c05d8bb90e1d0eee2818a7b18410ede28182cb19ae154a1dacb270d650ece115807780ee04821d6c7e502410e9e2ac833a874b0cac8c8439da31e0ada1cac28f10b90e4611582ce842f094c1ab40038006085a1c7c00317450e2e00183ce86ff000c6c7437980062a9a038c00300e10236001808c86ef000c8c1437580062ea21b9c00315010dc60018aee86d3000c6c24363800622da1abc00322e50d3e001873e83c7000c0f1434d8006221a1a5c00311ad0d1e00188328683000c47b433f8006113219ec00311150ca600189048647000c343431d80062242189c0030b350c4600187d4861f000c6d84309800613f2180c0031b010be60018a9885eb000c3df42ed80061ed2172c0031ac10b7e001882a85b7000c5ee42cf80061f3a15fc0030fa50ae600187da856f000c46842b3800645ba14ec0030c3d0a5e00188fc851f000c8ec40078006001a144c0030e950a1e0018a7e85072ab45aa42818a562b9a13cc0c305f637bc5b5427592ba35bc26a8cde84cf000c4ab42578006077469f4255888e457c8d8424b8456094444a91b9125d091644286928483002c0c6c16b031908ce54f8a6712da13e463d418d9a4a2b9c2f2818c846308c437284f30fba29e46c585250a62165c30687cd0b720f74557843a84631b948cc84f30fba1f3453c852d0b2d08b639b86a90c8508661e38a0e842b0b64107c2b116ed081e0018b1e8407000c432885303b6003c0f98a91035d07f68dc91b083db119c0ce41e7878e48820d9c3cb0dca283a0bac2b1082901fe03f83f682e70fec5aa414783ba07f2035c3c90f0900ae08a8bc10231006e0158ce70035015e340864f14e5006e840805720e6006c0b1806a80af000c840806b0056015c30881d703de41e40a3907f040622da0a3d08100ae00ac308835b1e3a07bc0b9412985ae47c4281817480d741ac0018057028e00ac00d806b20fe137448088d10c3e46cc8c781b320e61eec813866b03da07bc78e812920f106ce00d84dd00ae06cc83c8129074e3c720d9c05700360574265883c80d7000c015814700d641cc0d9907900ae0d6c78e84030996006c1b58bc510ca409c28387fb03b319ac180811903ae0e420d9c05706b63c7420184cb003607bc0ec866b0bf2409a035c00300ae051c015835b09961b4c00d861f06f2135492c8c3505ae47c407b81b300d62d820a3c003003642040a3907f09ba24048d981e7135641ca0f3c003003642040a3907f11a2463c43287e51202241c26e802b00ae0f240f3907902522d0c78e82b11a3e2d14005824f0446010410e41e782ba34bc265831d0f7a0fec56241478036420401581e720e614540a389a900ad079e001802b00ae0d6c78e84cb03ce41e420888d1231e0f5c26a925905ae47c407b80f500d62d8419441e780ae26a401541b787f601ba015c057197600aa034c2f90dbe074c5f98b1904260c9c397402b8006006c840906100d241fc0f3907911a223c439c802b036e2c6478e81e10c72080e1fd869c83cf006c840802b186e06de83981638a2a387a034d08100d241cc00d85151c3e00aa034c0030056418458c8f1d186e41e4432885300d22cac83d4069800641840158b191e3a003c0f0886510a606bc15888d111e21a7428183fb0d6618e422b87370e222d8407b402ba0d601a4015413ba48e0a3a04ec7e90f25024600b815a80d332ec02b402ba0c2005c00d9081005601a483f809d20e602440eb8deb10fd0276531801a8123006c26e8057105e0adc813406980064204034850f10fd01a6001805703ae01a483e8b1703a23f8c127916b112901a600180691e3a006c00b8e411c8a080c480861f236624e4455809120e6145404e9079069610043f684d707d21554261409d8036))))) (q (q (q (ReplayFast.packedGroup 6 0x3bf47d7818d03ba066a0cbc04301fe049e00b801301570e948754043808602ac03780ff024e143c0cb83ef209e2cd48268f69045614048284127878e0fbc13e8fa51baa11bc88a40ab808601bc07f80ab07de049c82684431ed1049e09381a581fe0fbc03786e3037e080c0d28efe824f049c0ee806f01fe011411487c306e6095442588f903ea3d2c7a383b7195e11d47a441f5837e0692093c0ff07de01bc0df8fb7008a08a40d280711e8502ae1e3806f01fe06fc88c9111208e45ec1db81dd1f4a375488b82290f8601c44258f3b11f211d412040a180de3d0c0ed8db908b9010e03780ff037e010c878903d21d6077443c8f97050a08a4022884b04aa457447c90f50ca611fc65788c907f643e468c8ad521ee07d479940438086076c00d804b08b9010e03780ff0142006c021812710f23bfc7b480ab24b1010e36d8d451716133403d8043024e0f24209827d1e8d104e44080d524b202ac828818b08fe3782093c6db208e0bec27740438086133c23792590156111482640a1803601bc07f8127009610cc20980a11e7621e477f40a18dc601bc07f84eb0a3e21e48bd80d32222411c0ee812b0ab205e401b82eb07f6332c1498cd90142123423c911702e2116228fcb351f4913ae88a84d390f23eea219d11910f23efa209c217023e0424090832b0456241c42984330ca21b8c49b855305621ddc60087811a2e44da093c0430826049c8288b35208d049e028806f037e351426887c310a2213c4cc8907024e2cd488c8f3b025607d42df911705623682093d1151e8e049c0fa83fb0f7a4502268c51f2221133e2228f42897b004c25e8284833b2984213819c897f003c63e4373808a0dca219d11310f23ee2037c43300de03fc25f86e113a610cc00b801301fe01bc25f83cb089d12fe00984bf078e45ec7da44bf802e43ba219c4331a4e006c0378433078e4874020828f0dc6486c263912a895b0a3c27544a3a2f63c12219c4a307d3203c00d40d781ae10cc67a419d88ee1b8403f8533033a16345c885bd0eea0fa45df44a38036012c24390eb0dc601ac24bc39121e50b4e090885305a5121e42a801a886b0fbc7dc43b987de3efa037c01b009603fc1cd83b9086a0f1c90d800f002601bc2108f4680df0f1c1cb843122f63da428b806e886b0ee400d804b086a03fa22dcd450dc6116a21bc5150a2e410a21ac00f0026005c0418f331f2e0e5c8be843522f6034c81e8517084243d421b90f30456048437587e508ca18f410e44378c52195c35d84371b6621d21dcc013002e0ee407f445b971613346b8826300f510de4c18c9114811086251847087730ee487583ef1f490ee661b83a590f23e5a1cdcda300350e5e371812b0ab20bac10280d5006d0b4e3f2843684af2074084408184a202020c8c191052d03fe07f801a80730b8c01c420f97b6457c2434207a23a43f458c8f4e82a3003c0ed828f08b6081a07fc151002e03fc10786e113a63fe20a8c20f01fe05420d0c51d0735066e1fd836282a31b841e5804b051e217425f83a5141e4032039c0731696154c165876e81ff083c07f82d3001e005c37089d31e6503fe0a882d3002e083c18681130dc2066c07f8d3504a21b841e590f1207a17d40b484cf10b243d48b2848721e6108487b81a104fa43e20d0c51d05c624f20cdc6e113a6066c81e84cf192643d207fc3cb037e2d6c0d082410a6203fa0d0c3e5079606fc5ad800b1a4a300c283818d05b22bca0a8c2d302a2083c0d081ed89e607b20d0c1a1166a005c878825721e9068637081bf0342109c1c385210a6614b4186816d01fa0b2c7198ae282a30b4c00b8151041d0c4e4e990ea85a70b4c107419b861a1b841e5800b072e013c0cd843301b633d2169c0470dc212b2107c4d1200e1344189800f1e1a13441898013002e00041698ff90772402437181dd01be403410c900b0242067c42982d9041e06aa1dcccc909aa3d7406c83b91fad0b4e2688313002e06fc7fe8ff90e2a107c2699009024e402c0ee8fd705a640340cf83f5092e0b8c476447b993611ec2d48dce892b07741b14081892a0202291c04f001513be689827889a70f1c20f800b0fe2013a268c3130dc6000426841718dc605c222ac1dd10a2217422a81ae8627203c18944bf8722402a191c5810af6124c2ab8818848b11ac12d824486270c4c19184bf1ffd08561478214897f256403584ef202d12265308387097e178c06d8488842b217410a40d98dc604ac2ac80d905d50c4e2698523062640240ee846d20150c4e29184d3062513be11584ee86273ff4805804b045601c47868715070e3fe4283830f171e0c4c46a887305621ac410f8b89201d148e269806b1ff9147e59a9134842b077410a451383ae2cea070c1bf03b6038210ac1c7042a0dda287c6db03cd14364b68b4f14cd0d164ae83450ca21df43cd8a6b066e162a284c465063914167d384c9223d1406022825483fb01140fe44fd83b6003c001826689f30114272434987f633f2062c1dd018a2a441a444f1808a0f9a277c6e3059d077e0ef808089d721741d2c253074a0d32273c2cb0609139600a826689a71b8c02384d289c3141c0b38b5a81bf094c06f44d184a2134401c44df8dc6136614b812122ba3852269cb8f0949037e06f84d197260d5a21ac435026205e2267c251098e11ac4048908899b) (q (ReplayFast.packedGroup 6 0x283c1078017067200e41844339a1ba01241c8430988fa413a107c18f207a431c10790f2860b063c3728ab70192265c28382d9060a415487c801706710c160398c930dca265c06481a1027a0b64283818f060a005c18483398652006a186d13b06e2451a184d04d06e2414a182d0f106e243da039c18f00e5096e26c908c83cb054c80840db84063c32039c01b00e642cc7f680db01ff054c85b40dba05a03fc846825b02d2011c84982e317aa33340f2885d0a0e1094008883507263c8c2bb80db029a0a2619990b881ff05a484986e50192265c182850705b2132c085881b22ca096405f90b91a8a0c342094073803601cc1a28289082a3fe480880ff0a660e741c74289869e005c00d83e50512414482a8bed084640dc6c8838f05b2257a144c017008e0c244508339071e14cc8a190e3072a096c19e8f4b05120e3489c438f8dca0e3a19cc0170612228401b90df21c614cc2848338869f054c87c4345868a02447fc434580e620a487a903d069e431a039c3e5156e0324039901117da43e400b830480e70324372899705b2141c039900d1ff20d04809804b0242214c3f2861d10be402a039c0c90dca265c16c850700e60d1400b832920a209641a090570c3a413c1d68894868b40f41828425001e3ccc0fc848880e7032428386e5132e0b641a2801706524144826834106e2415c0399052868b032428386e5132e0b6455b90f106e20d1487b444587ae0c9221dcc690c8910ce199834c869f0b8c1a7442b8792148a212c7eb1f2e004c8494423a05a00dc81b40ff9fee03fc7f640e7979e039c0e94421a11a005c86344159ff2005c7f6425780e610aa0b6c16904ad036e0a98a7909d2318c21180db1afa05b2209c6e50192265c92385210a5a0ba4047878901fa183c5da43f3a12a004479343f18f561de21e2c259100d095e12b810a8773372459143b7837616940de43a583762e5c0de42cd859a06ea050c0a11f0d0e3e2f5833886bf195431343598dca1362150c2e905e209d403d835f05410b161d58dd0827b0f2422581530dca265c06485211b1a0ba4178838f058a04f41ac8dc2871f2ef403d8709178e13b453e438b80f6098404743518c2a0ac41c5434b94f20ce42748a7c868b13d45a585210dca344c165892a867329e445283f2864f09fc181432583aa074416c81d7071d0c8e4aa829c860b03246a7850705b20ca20cac351032909f68ff84a081c3068c07040bb876e02ea13cc6df04f102f618c80bc8467083411940b5851a02d2072c32501c906de30081b6808700040214275a48e269212acac91c1508563288a6483eb004459c40a5895602920f8c6df171500de0d1803683db0c9c32041a585ee308a0d0cd4f084a054c06486e5078a06840d241cb83961f340db8682839724c411c82430516023a0dbc5b70b322dba0d2c1a507e22efc34b8ba4834b0fd40d2863f174a1a640e841a595a61a920d0c755194e35e206ec0dd0d350646792800d1f09063603d82630d7e2e72093c47717e9048e8bd8f0080df114400d4037806e01bc00b80131a4e00dc1e5844f01fd01be093818d00de36e439340c58026105201bc6e3024e00dc03780ff0106449c7568ea9032206847da83ef21de005c062840108aa22ac4cc8b8307d6048c2a785d10922169c40c41a1806e01bc2219126832300dc037912703ba03fc6d38fb507de43bc00b818c82df3bf41f78f30824f049c07f816f031a0f2c00b8013015645ec0f68fa482df00dc07f910f031a004c43c8fb4824f01bc07f91110dc60f2400d8db909a245ec2268fb6813b145c0db809c808707740014037824e004c0008043006e03fc0b781a5078e0edc8bd81dd0dc63ef40d080df1f7e06447dd41a581fe0f1c8bd800f002600047d28eff083e32bc21084ea82df004c03780ff078e04be8bd8fb6824f010c03780ff031a1b8c093812f0267010490e412f878e318415c84ad072245d48d991352266118c0b79138824f1b8c1f78fb7008a12b42684043806e010c09381a5002e004c7cb86e30a2e10ec79981dd01f603fc0df801b039643dc16585531a260c1419c82d921ea04cc22d83fb060604bc0bc41cb802e004c7cb800101f6068421090f908b643d2093c0ff024e00dc0d2c043031b08540a8c04b003502861e48a0e808701bc87880430142005c03786e301fe006c6dc830f07221fbc22e88d5114244cc1fd81d70f762d5489b83450aee31d2021c06f002e1b8c00d8db90696134201bc0370086072c00d81a5078e03fc0a8917b1ed1054607f81a50096054410a83b703ba0f1c03781bf07de002c77f8fbd031a0fec21081f11f7609f41dc41cb878e01bc07f808307de3edc009804500363ad475886e3061e12b445688d5226a09f489c8515081a33c44d58323032500de02181970396077401b903d002e100422a89990f22414c13a846d209d00de0ee86e300de03fc0fa8017001e3e5c799917b01a604ac0bc8559006e0fec1758cd908ca2ebc1f58ae7115a0b6449041f58036012c22f41cb80de03fc878904d1f6e02840698db90a2611720d2c013008a117a0cbc04505a5010e0218197039603fc43c800f002601bc0d28f6d1dee077420f8471195e3dba0e5c197078e010c007801300de03fc12a83ef1f523bf40ee84711f5a072c13e81f484ab45ec7b341f5837e0fbc90e8fb11f52) (ReplayFast.packedGroup 6 0x2424404879283e707cc7f6846b063a006a0f9c3cb22f63e0c022836c834b2dbc588839281b307640c783cb003e0f940f980111e4610948bd801b1fda0694195833321720364583800482670bdc4a0813f0a0e04ca0f9c1d910c2006a0ecc01f2125063e85990ad031e007c84981510d6e40b20c7d0ad031e007c1f2909303b24234002825303e6030c01486df06560d4c00d832f084a036409583a683e7076484690b70a2a006c19690b50db2139a0ecc2f7197614a485b86f3215d06962358259057613844a4418f803e063c1f9845120c9063e00f818f212642b47918151205a0044543418f803e424c8568f23003605440088403129a0c3c15f85070a2a22843fa90b70f7a076485a908d0da612b20b3c4dd0b5d007e00f90b282670cac4a4401f9a6a007a04cc2f7197604ac0d28ae71516026201cc1670a0e250200fd0ad0072007a04fc46b031d00e609990ad07ca00e4816824b211a00141298cc909aa0e2485b86df0036304c2634039a15a0f9401c908d000a094c2188b5303ae204442e885922ca08841958029098a42da01cd0ad078e315c65d82f7215e42dc28a8039216a1e4c39c88ab05da02ec85c8fed1a8a2ddc923809e807342b465d90b70a2a0bdc1e386d91a5a3814157832b12923fb404f9247048242e200fcf2307ca07cc125908d000a006c01c8f8307de3fb42358245003e1b8c36f90b9238e42da00fc46b04a6385c25288ad10120fac00f8786848b091415f403984a6003401c834d0dc60a22125ccbb049507ce024804503e63fb213cc0451f05092e0b190b684832de4395422d808a1f8a10cc2b70f0624520d0c2c31d91064e02281a081931474064413788d61a5205dc46b1aa1016e12781d716bd001684e805b215e064c85680bb2126100457090b70dbe2f141b58507205a030c17d82b10e621cdc00282cb216902ee856908d026e42dc36f80bb0dbe42b414e91b5115604848578e611cca1a1485a8279205a145c37585f31912130c249840709b6172c47788c71c2e11ca09bc3c7211a42bc09b8ae11e460fec1068241216a40b417181168327423485783cb0dca064c849840102422f142838a7909aa16bc212917b1c2e3fb20c9c6e5053a22ac10c84f30fba29e42ee850707da064c1fd846507ba1b142da8596841f083c090405ba11a42cc129815100b61b8c06f405b8036016c85c4039801a00e2107c6df1c2d07d620180110b5d07ce1f78f82826f04dc14b41e5881625320c7c607078a229a053c18f014d072e1478718836f08a410f418f870e14a439483ce82a72de43a2409b81360a5a0a3c3e114d9050e22082e482230cb487040dd91ce002a053c027070e109c53080dd150a14a40fc8af502221224053413d852e093c04d4027831e054c69a8ced004d03fe1ce81f4804f009c07f83c90016010442390b681ff009c87c4039808a12b2013cced004e00e443c825500dd02861158154804f00e401380a111d603fc816833f216503fe1c380390a0e109c475887901fe13240f9905081ff07cc7b440c98f5a050a050c027019204f407f86e5007221e432b84f901423d8c19f8f8881ff00e443c812110a603fc7b487c3209903fe09091d700720b8c19f91a301fe44d209ec0c9004e00e443c813d20520cfc07f9094827b00e4090885323ae04f4264837f0f86079488080ff88fe193c07f413d9eca31c47cd40c9804e006401c8083028e04f406490b1045e110402280150dca1edc08f82b3053a13543ff91651206266453c82a3043e19941ea85070656033c157862b081103260228015019104f60a3802700721b940ce9029067e04f484a419d808a03120a3c027007221e40a3819d1ec60cfc09e8f88833b067400b8039079211b40ee812e833b37c47e641479eca3e6c0a38f7e804f00e443c86e5004e23ac1c38a61084e141c0ce8465036e072c84690df21ca0d04548831083973e4c7ca82b30f5a0bb452c822d0d1d06de01c88791329009e0db8027007221e42108f91211a2374064c2290495009e37280390192353c4b38bcb192a009c29682e905e218340e541b7836e083a125c121050e1f94217420f807221e47c890dd211a431c33890da836f1b9401c83c90192353c5e5849b004e0ba4178860d036e01ec1af858d0e8d07ce09091d705c634ac68183c283cb372c81f41a1845e047a09ec2e307f2141c23f80ff02120484327881d23ae042c5ea8167049e02dc3528b410da103fe09091d70df901fe12a8266804f32d429685210072009c03f40ad8666085a046c08d05ea440c1809108811b4414180910a807333b401c40738a0e02b201ccd3500e602347f680ff192604f4846818f007240b209ec6e5156e03244cb90b70a0e0b640d0813d215e0dc485a408d80e6063c37283c9011a10547fc8fd7041e092c7fb81e5141e402c0f990110a66146c53c83870b663c34115892f10a226641a541f385c6067c0f9829703ae3c3449a8427070e141c680872083cb063c1258ff71fae40240a381e484971b9455b80c9132e404428382d9034204f48048371201d083e59a8072811b01cc6498305041e0234125801706120f243728a0f0036011c00b86e504a210cc1c8913e86130f243728a0f0671092e1e486e5141e43e486390f30a660e1c1258f32811b0d3c00b815321c6023489c420f860a01cc0c786e50792))) (q (ReplayFast.packedGroup 6 0xf423082f104d22c5c08c80a2807b01bc88780cd0146194409d806f007a0a8465d832e807b01bc1a280cd014632ec37183ef007e016c0a8803d07f603540628fc881ab14744a680131f6900f69238a9f1a8a1e2401e803b01da035413a405b87de32ec036805b0a3a44ba036c013001e3c0202dc0fb07de0334328813b1a8a4874020828f129a21441fd81b107be0ac40368ce316ed00fe1f7806f068a0334051805b02a200fc1698f6a807f491c3718b07168e0cdc01f405b82e20f1c091805a82e30fbc65d905b1f9208a40e741238026003c091405b819a05c4328813b20960fbc923805b0ca21b8c17b8b4705d60ac462581b1066a0a6c427867d120e1e0468a912c80b7016c82c40a3838a01bc14380cd01f242b416f904b225209a458b85f1019a03e423082f104ca075c05181ac84cb005c00982651f3106b611582a9035a212c8ba912f224e352487742df969203320e2c1c5050f01bc88741c580de32ec1a281c505420cbc1f780cd243a010414382d31f890a86037904b01f203320e7c0cd160e05be195815100ed02ae167912881472c5c05180cc80df01bc16f81cf019a05c465d816f208e446428c815105a6445c7d2832d07de02aa0b7c15105a605ba0e7c06f05be03340a88287222505be92386e3160e2d1c02d8337002e003c01f816e838b0a8406641af9a8a0e2a08cc6530d421e7c5cf40bd8e4624e408440a388c203e465d92471a8a02f201fc2f719762a243c4807b039e0c8417781190306028c01f406f85be03340378cbb0ca204ec0d780f9053a22ac8da90550a2e17cc64483fb09aa2a7c18e41af82a232ec328813b02e2042449c829d0dc62e3c00b8ae107c60fec26a8a9f07ee0712037c2df019a01bc0d74287845604841d988530fca0cac10e8937049e0ac458e81aa835f0a8408489390736000400b8013035e10d487941af99760ecc195924505b20a1c0e2405b8242214c3718b07168e0cac0a882b106ae016c0d742a1a48e1b8c1ed899705d2351403d413b8dc60f6c150899680df32ec066924705be04ec12f806f061a0ce4167913c867332ec00b8013001e333c79c8d711f410c3612f86e3160e2d1c5af832b02a20ac40eb913d045621340d5406f819a185c186806f002e333c879430d8276097c92382cf02c607446b88424859f08ac3718151059d0b96115866685bf0b7c84e4171997604ec1ed817085bf033400f846105e203e458b8269205a007c3298d45173e1bbc351429395fe08720e2d0f721e2071487c4287878e0fbc0978fbd038a3efa12ac00f171d074600b800f1e65071628a8a92836306c41148fc312ee3c02093c15103890336066825510f2049c00d81d122610956066801b024e0954134846105ee2c5c0eb85f105e209940e8804b097a3f2a12ad131197607448bd862507fe151c887912b225e412c3d6851d14850746199836d1f69049e85680cd819a049c43c8917003607441a08585197621e4199825507b23efa12ac2df07b2134a0e8c287024f033465d812704d2118458b85f100360bdc17881d703a2099412a911b03ae0ccc6328fa484ab0954025838e84cb01346b880b500f60b0c68341d18a8e006c0778b79217242740a881d11ac645ec1c4903083a30f342128c752059049e65d80cd024e074400d82650b0a32ec199833c84cb358c2c280171976054463a838722f618941ff905483a3033465d81d1024d09561998d6318ca3efa0e8c0171342099a093c01f2152417c85290ab0b0a0b9481591bd05ee344c85340cd99760ce443c8917003603bc1c680cd16fa43ec87c90f51f2e0ccc1a540cd90f232ec0328127163230dc13282f705e20c3400d858500960ccc1eb891704aa020c0e8867917560eac149833b066635346618ca51506351c114822b0d120332186c2d9186e452482b851906190e3619c8287922e0a1c859435fa18a1c748194339997603bc19c801b06be118417b8547071a2df487582f7197610dc51f917b05ee012c2128c7520790e3658b81d708c20bdc65d921d07de01041c683951f4a004c11483330cb50e562c28d631f7e0e5482a438d871a0dfc7d94395802631d21c7cfc1050a004c58a438d8f8a3f021afc0ef06be2df487d90eb19760e348bd8386871b18941ff8547207a0e2628b8a3e86bf48741f7804106be161465d8333067a0e1e65d83331ac63efc1b6c3ad036d0d7e1f38fc0867303bc65d8b79069e118417b85472126006c65d8065243a0fbc020909d08c20bdc13485f11f060d7c62b87530672145c6d290b7216a1ce4857435fa16e3c8c006840c869f007c84e434b836e21c43b34345803e427a191c3231e450b86220804505c10d061ec8fc0867f007c852433da22a0b7c88c4339a066358c818432fa1de44bc3c69126863b44e45e290f884cb074c0ea8bcf042609941d48cef05a906de02281b686231614199804b12dd0c2628e89ef018d0c1621d86468603102c44742f58802100c7a142ed8b0a0b961998d22857f16144b7428985ee039c5844287997642e485b801b16f20ccc3d6878f1a46093c584902c84ab325c14d8c9484973e0c11790b0848b29bc84d424196f21c72110c00d1f05007e00f90b283e710040c741d98022100c0c7c29722ea0fb469485ae81b345ec12a401f831e0f2c00f81d901b240b40f9842522f63fb423582590036) (q (ReplayFast.packedGroup 6 0x4244265856f06520584853404f80e63fb403990ad00e642dc1e3808f00e6026490d812300362de4816804705ee0bf40758c59243a075403d804f049e0b0c0af82a701ee0cac26a84c11b2e233a04cc0ab011e048c5a4814900e6026409b414980e6023c09181c5205904de81590251ac640ca091c073026e006c0238123217104f682f8123215504de1e3921b011d02ae0558073215902ae03980ab216d04ce20d82a68157023c039921d009e02ac81680cd99620ff205dc0f9205902ae28c81530dc6265c16c8220811f01cc7f68073003e023c039909c811f01cc85680ab00e601a485b801b205a090437192471a8a265c04782d9027901a617b8068815701cc8568073003602ac06682f7161203e4689824f005631bc13984f71282141c8598047017642da066c073015642cc00d90b7019a0b644cb86e316f204cc26583b905da0912099c04718d640b2066c0cd0996424a066c197205902ee05d909b065a430a055c073069e2c6405540bb86660afa055c073003630dc0d680ab058a374c16c80bb026606d46d78cad16ba0334032902d026e2d9486041379bba0cac19990b903ce0fc2099c507019b05b481640bb8dc60a948168b7901de05a4607833306be42fa039c03902a201cc20a82668143404c050900a813f402c80690132012403c11586ab0431019e00980cc8073019c55b806700721b941e5809f00e6006c50780491ace02ec0998017208a05c482040bb9ace02ec099c0490dca0e4482740cd845205d40db409f80ce00e404f86e5079601cc00d8c93141e1b9409985070a3a0e4c2bb80cd002e43e2099c1691a9e0b640858113903e1e4a066c049068e0e44199915080e734d4033403980ce2adc03381130292027c00d8039029a04cc41481370d6a01cc0664039813e006c0338149029a012401c8159002e18740e5904e82b31ad4066850714f213cc81e40cd8026096458588a722ca225481e8f69019a413a09bd045026e410a0a6cd6720a105260338ab7013e1c0c04f806700360524283851d14f20534279910c829b05a4024846b04b230fc3c581e3227a3efc71390f88293027c00d814900ce34d487a414988d609645548b0a828f004c1c8413b8dca067204fc6ff00ce1b94013831280cf121c03340698bb62c22033c06721de019c7fc8cbb00d2019c04f90f9035e43ea091c333028d027e17c8067013e02ee05381d0813f019c04f80f92079027e03480670036027c87a406780d2056c0339007197601a40ad80670352315c009800107ca02ec05380990036048414e88370fca22ac89791312096449c756833302aa05a4063824d029a05241138407080a11a42be8186817706a403383e50132069c825406780ce32ec0b1901080cf32ec1f281a900ce1a1462b80a70132006c032829d052e048c45591b5126a29b47639149227605648a34067997606a41f280670132006c14e8123236a29b462d914480cf06a41f2827700260f1c09d80990016351492385470036488c3c4829d024622ac0338169017506a60078f41197606a20d7cd63003506a600781631e9500e612c846b160e0cac15d80391291069e897829d1156376c895415b87d201a204dc29d236a26ac8118cbf1fcd01a60ad8069013643aa0a3c5191339026e65d910f0136003c0a38f3b1ffa446c04c829d208e41cc47088351bad051e0538f3a8137026c0a3809911c20a7482391b51386130a0a3cffd028e026c13b83c70132002c6a292470a8e006c9118789208e05a44e1806797ae30a40d381a917c62fdc03382bd00622a345f7414780263e9204dc00f1e7501a665d806921de01a487c815b00d2026c0e880a721f60acc0a3801b22ca36dc58440a78dc6491c4cb82e9035d026e034815b0136029c0e8409b997606b4034815b082a43bc04d90f9028f04248d98b7d0986146481e409b8dc60a5c87a903d04b2006c6e2899680d3056c0078b191e1a01a458c815b186e003c000809b166a051c7aa8f4f1eae3c7c0328333088a3d4a0a3cc3700d2003c0a38f17038b2c2417b826103a6084c6378cef05de36ec18382a6828f003c7a58f4d0a32051c00d409b82b630dc034800f048606b40e280ab1e323d4416c82590136006a121c15b186e01a40d681c501560b640078f4b1e2e088628c8109103a042c0e7c1690035056e17c815b08a23f820e2c41f0822326a0e1c29d05b63c320d8ce0904cd06865cd8243075206820d6c28916120bdc24e827309ee34920cbc519065106568e3851508ca38420b8c3330765056628a8ae107c6045c6a88cc1080e101426d846916e904ee0b18fbe8247145c28a90548233001c25740ed845235b2073c4570769035635d864f0f9219f45348a5d06ca070a05dd05101764152066c4f314f5031653e82948157039c0ea406f84423c8a031c333003500fe16c8308807b033401e806b197601bc031803f019a43bc00b80aa80df42b4031c0cd007a018c01f8879084a01ba031c03f019a00f43ad90b7212642c473282b3056e042443c87ff1206463c8d98279084a092c7c187b7088230ec26e84d707aa018c332849f032a056428885810985028e2078120807f033401e803f07de2c6402d806f859e065c7dc405b8026003c77f403f807a01a4066803d0dc6265c1749247007e3514667807b04be42dc8578325216900fe61b803d819a) (ReplayFast.packedGroup 6 0x46cc00d8151197e09547a6403b80760fec10d8198806b0254005803500b210c461e87150076141202cc00b0776025402c8c371e7a0dcc7d340598fe2039c20e8449223d00d601a8cc909aa1c54012403b878e118c1194035801600d40a8805b04cd00d653d84d50fe21074012c8e11af5002e00581a3020e0092019c04900e100be0ed8003097d002e04a800b005e0f1c899844306f23ee48bd900a805f08ac09087e5005e0774091913a805f0adc001819f23420ecc16c81ab06560f4a005c06500da21dc66484ff0066073403484b1091e1644218814f048e00bc04a83c7011e035c005803b0082006c0eb803522520ecc1bf83331f9500d602c8034811f01b443b8cc909fe00cc0e680690962123c2c88431029e0254053824700b204843f2900b01da2e1202cc877087e0064314822b08fa048415b811f0fca244c10e866500b2033c48f8a7514ee230c2e5847280db00cc04a806d02421f9427e8f031eb608a4091406d8456048442987e5125e048c7a64033812a0f1c019917b10ee10fc15b891300da44a423e815705c901b608491b31992135443b843f00da03e489f406d856e244c23e82e5201e1e0c809403387de00ca01ac0f1222500ce01980d500e2402a019c2b7234208ac23e892f1e1900be0178095186e00d4019806d24b2010420f806f195e0adc08f91a122961f0c7e3406f856e10f48d0849880db03840368466806b00bc61b8095006a4964020841f02421f942158caf00de13246b691b080df0adc8d091350f863eea01ac02f24b2010414e805b171d00be43c8065186e0254017925900de00d420f8cb108f60fd2037c01b024211f43f280a0805f21e404a8c3700ca00bc03780d5038601c6040826680df025461b806f0456048423e885323ae175c49781c71e120b8c788406f812a1b7c23e80da805f21e490e8041005e033401ad13306f2027a017c22b00e23d0c1bc8f0c804301d404782c7037a08f40dd81d70446008467380dd0a8e015c1e3803500de38bc0ff823b0132002c07280410b7e0594098802f17a603f426a818501de412c8979131019244aa077c0ef1bee17f48b284650bf60872077d05115b63da204cc09915ee40547ec901d184a406a072c0ef0b7e04c407e8185090217a204ccaf70132145c80490110732403a04ccaf71fad01be163802100ae039201ac2c70376075c0de823d04460084675805700de04640ff823b0b7e00d41ef8677022604a2010c0dd0042026402b8075058e06f4764823d02c904a67d28adb2229049616c810b80ea38bc14040dd8216015c1e382c7037a046416380dc82330b1c072c1bf01c901be0378ffc811f140c8f8820d186a264416b81290282023a085c09900ae01d4163887b037a075c111823d04760bcc153832b06fa05942f78bd309aa054410f886d10e64574408912b236a451407cccbf003503c604e904e804b339c16381bb037e0f1c01280f901e245ec08541138c4209ac35040258226342416381bb03ae06f41118ce7020a0f1c005917b0082009415382d9227e046484381c722be055208cd113227a3d147dc800d0231044e163810b80de402a06ac049201503166588c2b0189025604a8113020e42e485890ad0036018c0a880d50c9e11fc1fc85071c21035619982172165025608581072162018c61b8095069e01d41e380e708c608cc2148431085a03540d080fd04c612040e0409580c630dc1a78075078e193c2318a0f0d7608cc2148431085a03f46d984810306025408e82090249041e045810681cb06ec07283b68247055400d408b858e06f4111887b03ae022c0b782a6820b06fc61b8104822706fc002410b999e018a083c06500c6006c5bc83ef009642e4199865704960ef485a40f183f60b1c0de83a5004a092407882a7073e04ac1934105963203e616381bb076e0c641d083a905a901be0de81bb04463262036c06d0321016e02d806e81d7009c0d240bb8ca2268a055c02717f1029e024895a809f020c0274039834600e204cc201059900f601e802a8007000400140938e2a25a2047c57103d9018e7f6806300564232031c4df00c501d62298b2c80c742e4024825100c60d5a027c02b211a137c0274073878e486c00f404f809e00ac36f825a80d318243a680fc809f013c85b90ad035e42e2029ce1d2151013e0158359211900ae01580531976013a029cd35005701cc01580531fde009c7f5801f00d2324c7fa406980e6014c65d802b1fde009c7f58e071fba3fcc6b38fd50a3a1b947f48333178a3fc40ec83571c623c2a029c073005642b40298073004e4272029c073003e00ac0298069205e0bf417b80eb03aa0124127835706560a9c67782c300f501a66b3902c80a701cc65d80531a9e0b6400d90b702261d82029c073215a00ae65d802b00e63fb2015c073216e01cc84980730056014c05d801b008e145425c8b79205a103417b84cb178a14a485740538d720be2015c4b900e6014c849802b099601a4816402b80e612e40478053205a006c02382fd05ee07545e7824f005604b403d82c30265014e039801b008e02640778b79009e03ec28c816918d6130c46688cf239e47bc418810b020e254c0a582d905ba0d0c09e8dd303aa093c484809308ca014c0828c6d00ea18046168d1306610266047804f00e6029c07c902d0036194c5998519008e)))) (q (q (ReplayFast.packedGroup 6 0x436c86390e3026a4332011c01f2155002e1e88266800b211c86340038e9e1b4c02e826f052202d40bf40018002000c0488003000a008c00581b08047002c0408ff8800b000443c800309e2002c7cb40038116018c000800310f2022c7c190b3032642c4035808b04f242e4056801a8007000c0458063000201b443c83cd0116018c65783fb079210947c1800508960b84858400582ce42d2001c001004e022c8564001800201c4002803700061b6401184d9033a3cec7fe8fa500d2135468982cb0aa600d61bd803480d3048442982b50b9a10fc1fd8282806b01bc07b400380e600d414e8999002e211c0018069222e443c0eb81db0f7a05cc79d403580e61b941e584d9006901ce6ea884680e30014045909c80df057c19d406980923ff2002c001000a05443f3404f83ae013a030c553059632a427a8ba680b3283c782404f802e2d5418a848c800b022c0df8063003e013c02c86d9000a1aec689855306f60184034895d0f36351410a80bb15f608e456b850c80d3022c00f81b3215a42dc3278071217101862a982cb03e225ac2f782630c990166027808b003e018c00081bf00c242b400290b5053a13748da8c89205a01640348397216e04e479140598116016485640699a8a07c4266818c80c3022c0d9801e809f022c0318001079a06fc02786d904ae42b400290b102420a743f288ab1a260b2c2a982d90656067c11681d71f0601cc27d8f231602082c85b404f8116018c00081bf053a46d402790ad000a42d43dd902d00c205441cb832280c3022c02cd0b509ba03e485c404f80020f3404582b312060a74400801f0d0a013c03181bf07961b940ec8005216218a48bd84251f06092c2208dfd05450006000800b0116018c8758ff900920204393400180c2002c03690eb006e43bc00090fb21f2016487a82530622006a02cc05921de000487c803721f645f403840598116109402c4001806e1b7c00080c300520d4c1d3806921ea04ac1ba8f3280d3030c36f802906a600dc03c806f00d101e6014832b06da3e5a000d0ef207a1b7c049808700f21b7c04980010656023c001829703ae45d44dc8b54810f1b7c03440018dbe0744000832b00f100060e88001010d024e0ce8f9680df0134037408f91661c041a6408786ae1c043754079855e0b64039406f81a601ba039c297033e45d48ae81d703922d5412783fb075d01b6005806c80e3065400d406f867609ac6e3406984063cca030c6e50796002c036917b007601840388a0f003600dc0378013033a01a2030cf9700c233cc0fe4071833a3e7a037c08b1f3a3e8c6ff833300ed01b6045909280d3022c7bf83911f3901761c0872e80af08d45cc826e8087013403c401d85920edc1d0827f008605f2007c057001e0072021c33b07520cec160804280b701ec11a8b9880b300ec393404387560d543b1403b808a3e5a01ad17b1ff900ce0979008805f13346bb402d856e1aac47889130cc618d43c087370e15008613581810161002e01680330042002c01b8151037e42bc3718b352166094c1ab81df06563c8c15682bd012500b6010802d005d00ce010802d186e00be00580372139007622b823f00ba2d64920801d0421003e0078680805b002c01b807300433554005400f88ae00b2005cd35001e002c0828020804b030431b400f805e002c04a800f004a00cc1e38121006a00ec3f28083088610647e584171f8d00ce01983bb00b6077422181210212475c8d98043088e01647e8819b1fa5010e09087e523ae110c0218075078e1b7c0fb806d00d2027406f91a3094604947b7406980d23eb420b801a80db2204412808680d33c1c58c8fb280b704843f28fb7099206dc8a78333211100ce019844306f23d72019c033204213247b04025801e00bc04a80250076110c7da403b82421f948a68fc304520554842403580de08a46df83791f850096005800f005e025401283c708c60a5c0849175236600d401d844300b20fec6788fbe80b32a7c26a80f91f8100ee01d83fb19e244e201dca9f09aa03e489d4035878e118c15b88f10c9e01d401a81dd08863e941fc8caf018a15942a283491b6500d609087e522220f1c231864f00ea05441fc8caf018a15942a28db5049e006c10e80bf04523f3a012c0332012110c7ae400f805e025401a83ef001e054409087e5004a406480f80ad1fc900961bc91e1229a0ccc842400f806a002c53d84d50fe20fec01783bb012a009401d86df07ca05443dc8121052e13648eb9175001e0fac0688097088e3f6a012c151004a0a7402c800f083e23848008fe1200a20fc801405982a202045c740258dbe083c10180251e1900d60058a7b09aa1fc41fd802f077602541e3846322f600d401dc03b00b2405480d8495203901661bc91268077026c5708379227100d6017800b012a0f1c3f88a7b0776115c3278b1322f61aa41e68035056e048447887e50076006420f820706f23ffa01dc3fb01c218dc00d914d1246405201aca7b09aa1fc402c8025883e0092007c01b04ce35ec00788f4805f016c0058095006a00ec017912b09923ed2017c109236600bc66484d5003632fc2788fc0805f00bc7a384c91dfd016e0058095006a00ec02d87f107f60adc09082970976475c8ba83eb07de1fc41fd8c3d1e82076c0078bad08e2406202dca7b09aa30f402cc109053a) (q (ReplayFast.packedGroup 6 0x436437280068013001400e4007800e001486c8ced2119001e003800b218d001e00289d321b100160028009218d0016002800700310016002800f2199001686d800b000a4232005c00d0015001e00b8007218d005e00b8c372199005e69a8016800f001c8708a0b0015001e003801d99da4362003c6e7001e001c8664017802e436200dcced0033121c846400f80324234163800f19d1006600490c70032211a00bc009218e121c846800b1a12436c002c00506d640da007c00f0dc64392007c75b09722dc436c800921c246f4863400d908e0034007400b82423cac008806a800f438426e800703ea3caa003c3e502a2152c00a8f910006001c0059036801b000c46e4009801234d486c40098036438c25c801d001a437458c8008801b0194870801b21c6008486d800d206e14641b882d9002e43949228151065635541d9908c801b0084002908d0036438c25c801d243a0104032812110a6436c00b822b165601dc8728f2b06561b8c20f816b055d002603290e10036438c010829d236a048442990db1e56003481b8005211a00240f082851f2100367958d3309aa29ec00640218036438c25c8c370039006e00d86df13a62c64010401b99ce006a010c01d21c64364866829d115646d40108df5206d0086673908d243a0bec014810b00820cac1d990dc803b43640b190cc803323740248018802f34d4870875b16e2005a00dcf2b024e423200cc8791fed001686d801b0032001430d90e101c600745b690e2803b433486c8713022e0b64573812b058e386c5458cc68037006c30d90e08037431c86d801b21b2009c3728d4b219a438c0ec84011e56377c1b1401b858e431c26e86e721b606ec67281d721c600dc08482e706c624e414b8f2b07f623e466a82d91c35006630d90e10dca352c00e40059e56001400640178036054419983bd044608ac8c3908c8017002c2a590e3002e2db4846400f80923fda003cff7219a0124003800f0ac23caa003c4dd21c2135400590e30032001c456880d02f6436a00cc0170c364232007c4e51f22003c245880d0572436c00b8d092119003e45488ad236634cc871848b219a49640f88041000e006c00b8cbf211a43941638d45005d00367c8800d11ba099a004d08d0dce436c0f0800921ba1fc422b83fb06c6438c090802510a61aa4590897704460ac49208683241a01d4271400981464232002d0db001e437400290e10032002486f4019878e006490d90e4803b06241a890e280330acc8b29187044605548344009801e43741598903052e23e43558d5521ca1e0c1b48b4d0cc500161e390db186a1b64164801d03ae06f490d8223005a437a001d17b000607fc001808b079602441e48623004200c402b8547152e00147fb8009070a006413b85e700a900661e4862314521a9c021400987960244001808b004240dc0028ff70792015c2a38a97039e26fa002c0d30062013c002837d008d00160698031009e020c1e4802107960244001808b00ae2a5c2a3800900a200648c580b113e2061403d8685000a184c241405799ce000a02ac05f090900c604980028043000c04980210006022c1e5809100320d9c0188057070a0e0c5738ff701f60f2c1e4862319a2043c55a86a70a9a159c0218a2f146a28044cd871700a9015e1798d24808f1894157403181a60604027811d006215a408a40218012011c06980570042000c11a805b012a06f202bc04701a6000c0048057016206040494057808e01bc06983cb0122018c02b804f1a49015e00183cb0122015a037c0d3000600248c580b3070a024a023c00301160f2c04883c91fee011c03e800300de024e11a82d100b501be312862305fe1cd403786a680fb000c1e5809104da016c1c2807c808f09dc1388043008e27b203ec2ff1a4901be1e4853d0a1601bc242407b87960f242a38a971306280c13d80cb06de09744054063879200241c280a5015e179c054807d0909001606983cb012218941e480090c46462c058865f0bce150c00288230b262a5c3bf8b71147d011e08190de8087433423590de80630f2c1e48009016604742f18540800b0f2c31283c90012034c6b880b1009e17b2001c00100360f2c04883c70006018c7fb80470009000e01883cb01220f1c1e4800900f60e8c1d8809300860a7c04c86f716aa025c2b9828b04c61234095843f01e640dc1818003218e43348708225002e423204cc3b10746034c00480b5051a08dc66c812b016212342f381790df203d2021c03100f60e8c1e3862500120aac04c8101016a3364102804315ce2ebc0bc409987620e8c37b80431b3a04ac6b8404381d2010a04bc0d3001204346b8407b8c4a025c155807b06360c6437b407b86f6186403d83550085025e069800906a6025c5948dc700f5025e190831f0ded00c60188092812b0d7402140938796024486c404f8012013a018c01b0c4a0ab415783cb01220f1c1e4908d218e4334018802921c614542a9811080630f2c04883c7218e005c1e490cd062e0b6400490370a2e0ca47fb80d30062013e1c08383016100c61e58091078e431c00b82b11ae200c40a8804f06ed02461ad803c811f184c3aa8ac4810f03046af408182ba00aa03ccbb70ada1d52039c0011fee01c6676802a80df12ac67a406d9aaa00aa035c30f003501a628e81e480bb359c01e4037a1c2) (ReplayFast.packedGroup 5 0x46843f28011000a429c01180671f5d004635582b711e218d448991a1004e021c029822b0fb206aa004c00700e2336c0038003001a009c372800921da448c8928fad0882011400a839101fe0cfc1ad8f3e8013000c01390eb00060024001800d004e444c01c91108013009c7d240038dca0024001806d000d002600380030022002400689d3156e01cc12c846b0119000e003800300262adc11840139a4e000e0038011001233b400f8013000600ec21286e5001a125a009cab70dca00341e580d9002605441c8910921fe3cd4034904080270f2c06c800d0dca0bdc5a3813f05620cac009800d009618ec837830120d9004e0a290ff077e3cd2008cd35001200348809107056e468400886e519da007c0158b2b1e6e000c7cf8013008a0e42008c001219500260008005001213e4676801f00320f2c01940098dca13e4004800100362adc7df84010ba607640f98f691dfe0c2c3f54009801230e400f40098012004408d40098012336c2008073189e0d6c7a3400d801a00d4030400d801a2adc003400d805e00c41ad802b001a0174134803f02ed00360188017005e0d6c020801f1a6a003415b812123421f940338f96805f005c0068d350dca00047c7819d19da00ba01fc6e50c3a00b601685ea8063003469a8017007633b403f40178dca274c00b402387de00aa00bc00d002e336c0394017a1f2010430e90fb0366297c87a400d8046010400b829722ea1b940ec84010c520f340188fbd1dfe3efc0638363001a3da2018c1b300821b94024400d83ae0032011c007002e18a402180410dca08fc68d84cb0061005e02781b3000e0104372861d03b200fc01180171e99008e30e8fc10242010437281d90c3a009c3838f4d06b6008a01fc04f036601043728047007e01260ce8048808f010437281d90366001c6b380171e8e3c5c02086e51e961eb428e83f7017900fe14b9175021224e402086e503b2013c0d980071ace0f2c02380591ede3f4c29481f9007d011e02086e503b2001c6b38f691dfe3efc28e8046809f000402086e5000a44e40ec8f43009e06741ad90ae809f187489d8041079600cc52f81b322690126676801e808f0f0429440358c3a154c1658d1309ea00d2020cced000e0104021ccdb005501060138fa5027633b484e4039845e050a01bc0271ba900c617a818e805f0004845402d804e362c0554029816e0096444818a80430bc413e401d89661b32005c00b03de0c14547808f1a15002e0058c27151e2b12005c1eb0015002604580088033020c01c401780060202007c5531a2636f401e83cb00c245ec015400d804e300a005cc270c89001e0008005800a))) (q (ReplayFast.packedGroup 3 0xac1ed82f11ace003401380790022002c1048015004a004c05585df09050056001800d085227041ef4011800e0ba41788003001200ac1ed8d670021004e05b80b9009a2eaa008c079000600340058209002226d432184a9096e00a2008c027011210e425384b50c0a2d5a005c305003a1922004c003001a07bc30d800b0371000e3728ceb00021b9400680270006002400890d1224242840118037028e3ea2008c001000a003401380030012008c3ca80370022075c09087e505250046000800d004e000c004801121a6428c011837f1f55004600080270006002400890d5067e008c042401180021a4401382b70242) (q (ReplayFast.packedGroup 2 0x3b241b0802103d1000e00080051a9e0bc40018d67156e00340128ced00562c5c1348009001602dc14c800700262bd460d86a480171b9401640099926000a003c60d0c0a165c07540038006353c0034003800e2adc0018007001a0ba4004802b07b600440fc800f00f2002a008c007001e000c00382e90012) (ReplayFast.packedGroup 0 0x1000a000c01e835b23fe337416381bb037a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40993 : (runProg 6 (evenMask 217) (s40993,get4 s40993 0) p40993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h85 h89 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s40993 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,Z7141,(R u1 Z4 1)⟩,⟨Z1030,Z4484,Z1030,Z1030⟩,⟨Z1821,Z5255,Z1821,Z1821⟩,⟨(R u112 Z2472 112),(R (R Z6070 u37 37) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3564,(R (R (R Z7466 u37 37) u77 77) u101 101),(R Z299 u66 66)⟩,⟨(R u32 Z1215 32),(R Z4848 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2023,(R Z5389 u127 127),Z2023,Z2023⟩,⟨(R Z2785 u114 114),Z6448,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z522,Z3771,Z7755,Z522⟩,⟨Z1406,(R Z4978 u127 127),Z1406,Z1406⟩,⟨(R u74 Z2181 74),(R Z5616 u127 127),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2984,Z6724,Z2984,Z2984⟩⟩,⟨⟨Z767,Z4027,Z767,Z767⟩,⟨(R u96 Z1603 96),Z5097,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2308,Z5811,Z2308,Z2308⟩,⟨Z3158,Z6950,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z155,Z3430,Z7159,Z155⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4611,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1850,Z5274,Z1850,Z1850⟩,⟨(R u113 Z2515 113),Z6156,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z330,Z3641,Z7533,Z330⟩,⟨(R u89 Z1284 89),Z4916,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2048 48),(R Z5430 u127 127),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2835 u115 115) u127 127),Z6582,(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩⟩,⟨⟨Z574,Z3827,Z7782,Z574⟩,⟨(R u96 Z1451 96),Z5002,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2217,(R Z5692 u127 127),Z2217,Z2217⟩,⟨(R (R Z3023 u51 51) u57 57),Z6796,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4123,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1644 96),Z5145,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2350 48),(R Z5851 u127 127),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3201,Z6999,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z194,Z3456,Z7357,Z194⟩,⟨Z1141,Z4680,Z1141,Z1141⟩,⟨Z1943,(R Z5311 u127 127),Z1943,Z1943⟩,⟨Z2674,(R (R (R Z6317 u37 37) u77 77) u101 101),Z2674,Z2674⟩⟩,⟨⟨Z357,Z3677,Z7562,Z357⟩,⟨(R u89 Z1338 89),(R Z4936 u127 127),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5534,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2872,(R (R Z6620 u37 37) u101 101),Z2872,Z2872⟩⟩,⟨⟨Z632,Z3860,(R (R Z7812 u37 37) u101 101),Z632⟩,⟨(R u32 Z1521 32),Z5034,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2236,(R Z5731 u127 127),Z2236,Z2236⟩,⟨Z3066,(R (R Z6856 u37 37) u101 101),Z3066,Z3066⟩⟩,⟨⟨Z941,Z4235,Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5189 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2388 112),Z5882,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7015 u37 37) u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z270,Z3509,(R (R (R Z7403 u37 37) u77 77) u101 101),Z270⟩,⟨Z1181,Z4745,Z1181,Z1181⟩,⟨(R Z1975 u101 101),Z5358,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6369 u37 37) u101 101),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z401,Z3735,(R (R Z7609 u37 37) u101 101),Z401⟩,⟨Z1379,Z4952,Z1379,Z1379⟩,⟨(R Z2158 u10 10),(R Z5571 u127 127),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u113 Z2936 113),Z6670,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z715 74),Z3879,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1559 96),Z5062,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2261 48),Z5776,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3115,Z6895,Z3115,Z3115⟩⟩,⟨⟨Z1005,Z4307,Z1005,Z1005⟩,⟨(R (R Z1762 u66 66) u114 114),Z5212,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2431 112),(R (R Z6000 u37 37) u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3326,(R Z7073 u77 77),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3388,(R (R Z7146 u37 37) u101 101),(R u65 Z30 65)⟩,⟨Z1036,Z4535,Z1036,Z1036⟩,⟨Z1827,Z5260,Z1827,Z1827⟩,⟨(R u112 Z2476 112),Z6084,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z310,Z3613,(R Z7475 u77 77),Z310⟩,⟨(R u32 Z1221 32),(R Z4875 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2027 u101 101),Z5403,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2796,(R (R Z6539 u37 37) u101 101),Z2796,Z2796⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3794,Z7761,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z4985,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2192,(R Z5642 u127 127),Z2192,Z2192⟩,⟨(R Z2993 u114 114),Z6732,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z772 u77 77),Z4039,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u32 Z1627 32),Z5110,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2317 u37 37),(R Z5815 u127 127),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3167,Z6955,Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z161,Z3436,Z7310,Z161⟩,⟨(R u21 Z1101 21),Z4628,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1856,Z5286,Z1856,Z1856⟩,⟨Z2628,(R (R Z6262 u37 37) u101 101),Z2628,Z2628⟩⟩,⟨⟨Z340,Z3647,Z7537,Z340⟩,⟨(R u89 (R Z1302 u81 81) 89),Z4924,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2064 112),(R Z5480 u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2840,(R (R Z6601 u37 37) u101 101),Z2840,Z2840⟩⟩,⟨⟨(R Z591 u10 10),Z3831,(R (R Z7798 u37 37) u101 101),(R Z591 u10 10)⟩,⟨(R u96 Z1458 96),Z5013,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2224,Z5700,Z2224,Z2224⟩,⟨Z3035,Z6805,Z3035,Z3035⟩⟩,⟨⟨Z897,Z4171,Z897,Z897⟩,⟨(R u96 Z1648 96),(R Z5156 u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2360 48),(R Z5861 u127 127),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3208,Z7003,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3488,Z7364,(R u21 (R u1 Z206 1) 21)⟩,⟨(R Z1145 u85 85),Z4703,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1947 u37 37),Z5328,(R Z1947 u37 37),(R Z1947 u37 37)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6322 u77 77),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z366,Z3686,Z7590,Z366⟩,⟨(R u89 Z1342 89),Z4940,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2121,Z5543,Z2121,Z2121⟩,⟨Z2887,(R (R Z6626 u37 37) u101 101),Z2887,Z2887⟩⟩,⟨⟨(R Z639 u9 9),Z3864,(R (R Z7817 u37 37) u101 101),(R Z639 u9 9)⟩,⟨(R u32 Z1531 32),Z5042,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2240,Z5744,Z2240,Z2240⟩,⟨Z3075,(R (R Z6860 u37 37) u101 101),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4247,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5194,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2402 48),Z5934,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7020,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z277,Z3515,(R (R (R Z7415 u37 37) u77 77) u101 101),Z277⟩,⟨Z1193,(R Z4767 u127 127),Z1193,Z1193⟩,⟨Z1995,Z5365,Z1995,Z1995⟩,⟨Z2763,Z6380,Z2763,Z2763⟩⟩,⟨⟨(R u74 Z497 74),Z3741,Z7619,(R u74 Z497 74)⟩,⟨(R u89 Z1388 89),Z4966,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u74 Z2166 74),Z5579,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2958,Z6688,Z2958,Z2958⟩⟩,⟨⟨Z735,Z3883,Z735,Z735⟩,⟨(R u32 Z1573 32),Z5066,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2275 112),(R Z5782 u127 127),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3138,(R (R Z6924 u37 37) u101 101),Z3138,Z3138⟩⟩,⟨⟨Z1016,Z4375,Z1016,Z1016⟩,⟨(R Z1787 u3 3),Z5224,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2453 u127 127),Z6014,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3333,Z7085,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3395,(R (R Z7150 u37 37) u101 101),(R u1 Z39 1)⟩,⟨Z1040,(R Z4551 u127 127),Z1040,Z1040⟩,⟨Z1834,Z5264,Z1834,Z1834⟩,⟨(R u112 Z2480 112),Z6116,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z320,Z3617,Z7522,Z320⟩,⟨(R u96 Z1236 96),(R Z4902 u127 127),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2032 48),Z5412,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6552,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z548,Z3800,(R (R Z7770 u37 37) u101 101),Z548⟩,⟨(R u32 Z1430 32),Z4994,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2201,Z5653,Z2201,Z2201⟩,⟨(R Z2998 u114 114),Z6746,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z777,Z4056,Z777,Z777⟩,⟨(R u32 Z1633 32),Z5133,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2342 u101 101),Z5832,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3179,(R (R Z6963 u37 37) u101 101),Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z185,Z3445,Z7318,Z185⟩,⟨Z1114,Z4643,Z1114,Z1114⟩,⟨Z1860,Z5298,Z1860,Z1860⟩,⟨Z2648,Z6284,Z2648,Z2648⟩⟩,⟨⟨(R Z347 u67 67),Z3654,(R (R Z7541 u37 37) u101 101),(R Z347 u67 67)⟩,⟨Z1307,Z4928,Z1307,Z1307⟩,⟨(R u112 Z2071 112),(R Z5505 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2853,(R (R Z6605 u37 37) u101 101),Z2853,Z2853⟩⟩,⟨⟨(R u74 Z606 74),Z3848,(R (R Z7802 u37 37) u101 101),(R u74 Z606 74)⟩,⟨(R u21 Z1480 21),(R Z5020 u127 127),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2228,(R Z5707 u127 127),Z2228,Z2228⟩,⟨(R Z3049 u115 115),Z6839,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4207,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z5173,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2364 48),(R Z5865 u127 127),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3228,Z7007,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z247,Z3495,(R (R Z7373 u37 37) u101 101),Z247⟩,⟨(R u21 Z1160 21),(R Z4719 u127 127),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1963,Z5340,Z1963,Z1963⟩,⟨(R u113 Z2712 113),(R Z6334 u77 77),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z379,Z3703,Z7599,Z379⟩,⟨(R u74 Z1350 74),Z4944,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2134 u73 73),Z5547,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2892,Z6650,Z2892,Z2892⟩⟩,⟨⟨Z679,Z3870,Z7848,Z679⟩,⟨(R u32 Z1535 32),(R Z5053 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2247 48),(R Z5749 u127 127),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3099,Z6865,Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4275,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1727,Z5198,Z1727,Z1727⟩,⟨(R u48 Z2406 48),Z5956,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3318,Z7031,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z287,Z3522,(R Z7451 u77 77),Z287⟩,⟨(R Z1197 u85 85),Z4787,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z1999 u37 37),Z5375,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2770,Z6400,Z2770,Z2770⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3760,(R (R Z7742 u37 37) u101 101),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u89 Z1397 89),Z4970,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2170,(R Z5583 u127 127),Z2170,Z2170⟩,⟨(R (R Z2967 u50 50) u57 57),Z6708,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z739,Z3975,Z739,Z739⟩,⟨(R u32 Z1578 32),Z5070,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2285 112),Z5786,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3150,(R Z6932 u77 77),Z3150,Z3150⟩⟩,⟨⟨Z1021,Z4400,Z1021,Z1021⟩,⟨Z1796,Z5230,Z1796,Z1796⟩,⟨(R u48 Z2461 48),Z6024,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3341,Z7089,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3424,Z7154,Z141⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4583,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1845,Z5268,Z1845,Z1845⟩,⟨(R u112 Z2484 112),(R (R Z6140 u37 37) u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z324,Z3632,Z7529,Z324⟩,⟨(R u96 Z1244 96),Z4907,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2041 48),(R Z5416 u127 127),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2817,Z6568,Z2817,Z2817⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3821,(R (R Z7774 u37 37) u101 101),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),Z4998,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2205,Z5669,Z2205,Z2205⟩,⟨Z3009,Z6772,Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4076,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1639 32),Z5140,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z5842 u127 127),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3184,Z6994,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3451,Z7325,(R (R Z189 u66 66) u67 67)⟩,⟨Z1137,Z4663,Z1137,Z1137⟩,⟨Z1866,Z5304,Z1866,Z1866⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6296 u77 77),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z352 u67 67),Z3671,(R (R Z7545 u37 37) u101 101),(R Z352 u67 67)⟩,⟨(R (R Z1330 u10 10) u25 25),Z4932,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2083,(R Z5520 u127 127),Z2083,Z2083⟩,⟨Z2866,(R (R Z6610 u37 37) u101 101),Z2866,Z2866⟩⟩,⟨⟨Z622,Z3855,(R (R Z7806 u37 37) u101 101),Z622⟩,⟨(R u89 Z1505 89),Z5030,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2232,(R Z5724 u127 127),Z2232,Z2232⟩,⟨Z3054,Z6846,Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4216,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1656 96),Z5183,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2378 112),(R Z5870 u127 127),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3234,(R (R Z7011 u37 37) u101 101),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z262,Z3501,Z7377,Z262⟩,⟨(R u21 Z1164 21),(R Z4728 u127 127),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z1971 u101 101),Z5353,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2748,Z6352,Z2748,Z2748⟩⟩,⟨⟨Z391,Z3710,(R (R Z7605 u37 37) u101 101),Z391⟩,⟨Z1360,Z4948,Z1360,Z1360⟩,⟨Z2141,Z5562,Z2141,Z2141⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6660,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R Z694 u10 10),Z3875,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1549 96),Z5058,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2254 48),Z5764,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3104,Z6870,Z3104,Z3104⟩⟩,⟨⟨Z990,Z4291,Z990,Z990⟩,⟨(R Z1737 u50 50),Z5203,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u48 Z2410 48),Z5980,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3322,Z7061,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3530,(R (R (R Z7462 u37 37) u77 77) u101 101),(R Z294 u66 66)⟩,⟨(R u32 Z1203 32),(R Z4812 u127 127),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2013,Z5380,Z2013,Z2013⟩,⟨Z2780,Z6428,Z2780,Z2780⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3764,(R (R Z7746 u37 37) u101 101),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u89 Z1401 89),Z4974,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u74 Z2177 74),(R Z5597 u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2973,Z6717,Z2973,Z2973⟩⟩,⟨⟨Z743,Z4011,Z743,Z743⟩,⟨(R u32 Z1582 32),Z5077,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2301,(R Z5801 u127 127),Z2301,Z2301⟩,⟨(R Z3154 u127 127),(R Z6939 u77 77),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨Z1025,(R Z4419 u127 127),Z1025,Z1025⟩,⟨(R (R Z1817 u67 67) u115 115),Z5242,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),Z6040,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3357,(R (R Z7129 u37 37) u101 101),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3382,Z7143,(R u1 Z7 1)⟩,⟨Z1031,Z4492,Z1031,Z1031⟩,⟨Z1822,(R Z5257 u127 127),Z1822,Z1822⟩,⟨(R u112 Z2473 112),(R (R Z6072 u37 37) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z300,Z3566,(R (R (R Z7467 u37 37) u77 77) u101 101),Z300⟩,⟨(R u32 Z1216 32),Z4854,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2024 u101 101),Z5394,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R Z2786 u114 114),Z6536,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z531,Z3773,Z7757,Z531⟩,⟨Z1411,Z4979,Z1411,Z1411⟩,⟨(R u74 Z2182 74),(R Z5624 u127 127),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2985,Z6726,Z2985,Z2985⟩⟩,⟨⟨Z768,Z4028,Z768,Z768⟩,⟨(R u96 Z1604 96),Z5100,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2311,Z5812,Z2311,Z2311⟩,⟨Z3163,(R (R Z6951 u37 37) u101 101),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z158,Z3432,Z7172,Z158⟩,⟨Z1095,Z4615,Z1095,Z1095⟩,⟨Z1851,Z5275,Z1851,Z1851⟩,⟨(R u113 Z2516 113),Z6160,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z334,Z3642,Z7534,Z334⟩,⟨(R u89 Z1287 89),Z4921,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u48 Z2050 48),(R Z5453 u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2836 u115 115),Z6584,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R Z586 u10 10),Z3828,Z7783,(R Z586 u10 10)⟩,⟨(R u96 Z1452 96),Z5004,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2218,Z5694,Z2218,Z2218⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6798 u37 37) u101 101),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z883,Z4124,Z883,Z883⟩,⟨(R u96 Z1645 96),Z5146,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2351 48),(R Z5852 u127 127),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3205,Z7000,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3460,Z7360,(R u1 Z199 1)⟩,⟨(R Z1142 u85 85),(R Z4692 u127 127),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1944,(R Z5312 u127 127),Z1944,Z1944⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R (R Z6318 u37 37) u77 77) u101 101),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z359,Z3680,Z7565,Z359⟩,⟨(R u89 (R u74 Z1339 74) 89),Z4937,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5537,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2873,(R (R Z6622 u37 37) u101 101),Z2873,Z2873⟩⟩,⟨⟨Z633,Z3861,(R (R Z7813 u37 37) u101 101),Z633⟩,⟨(R u32 Z1522 32),(R Z5035 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2237,Z5733,Z2237,Z2237⟩,⟨Z3067,(R (R Z6857 u37 37) u101 101),Z3067,Z3067⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4236,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5191 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2389 112),(R Z5895 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7016,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z272,Z3510,(R Z7404 u77 77),Z272⟩,⟨Z1184,Z4751,Z1184,Z1184⟩,⟨Z1976,Z5360,Z1976,Z1976⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6370 u37 37) u101 101),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z403,Z3737,(R (R Z7610 u37 37) u101 101),Z403⟩,⟨Z1380,Z4956,Z1380,Z1380⟩,⟨(R Z2159 u10 10),Z5574,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6672,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R u74 Z716 74),Z3880,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1560 96),Z5063,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2269 112),(R Z5778 u127 127),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3121,Z6918,Z3121,Z3121⟩⟩,⟨⟨Z1010,Z4316,Z1010,Z1010⟩,⟨(R (R Z1763 u66 66) u114 114),Z5216,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2432 112),Z6004,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3327,(R (R (R Z7074 u37 37) u77 77) u101 101),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3392,(R (R Z7147 u37 37) u101 101),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨Z1037,Z4536,Z1037,Z1037⟩,⟨Z1828,Z5261,Z1828,Z1828⟩,⟨(R u112 Z2477 112),Z6090,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z314,Z3614,Z7491,Z314⟩,⟨(R u96 Z1229 96),(R Z4882 u127 127),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2028,Z5405,Z2028,Z2028⟩,⟨Z2797,(R (R Z6540 u37 37) u101 101),Z2797,Z2797⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3795,Z7762,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z4991,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2193,(R Z5649 u127 127),Z2193,Z2193⟩,⟨(R Z2994 u114 114),Z6734,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z773 u77 77),Z4043,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1628 32),Z5116,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2319 u37 37),(R Z5816 u127 127),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3175,Z6956,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3437,Z7311,(R Z164 u3 3)⟩,⟨(R u21 Z1102 21),Z4635,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1857,Z5287,Z1857,Z1857⟩,⟨Z2645,(R (R Z6264 u37 37) u101 101),Z2645,Z2645⟩⟩,⟨⟨Z341,Z3649,Z7538,Z341⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z4925,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2065 112),Z5484,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2841,(R (R Z6602 u37 37) u101 101),Z2841,Z2841⟩⟩,⟨⟨(R u74 Z593 74),Z3832,(R (R Z7799 u37 37) u101 101),(R u74 Z593 74)⟩,⟨Z1466,Z5016,Z1466,Z1466⟩,⟨Z2225,(R Z5701 u127 127),Z2225,Z2225⟩,⟨Z3041,(R (R Z6810 u37 37) u101 101),Z3041,Z3041⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4172,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z5160,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2361 48),(R Z5862 u127 127),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3210,Z7004,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3489,(R (R Z7370 u37 37) u101 101),(R u21 (R u1 Z211 1) 21)⟩,⟨(R Z1146 u85 85),(R Z4707 u127 127),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z1948 u37 37),Z5332,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R Z2679 u115 115),(R Z6323 u77 77),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z374,Z3697,Z7593,Z374⟩,⟨(R u89 (R u74 Z1343 74) 89),Z4941,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2130,Z5544,Z2130,Z2130⟩,⟨Z2888,(R (R Z6628 u37 37) u101 101),Z2888,Z2888⟩⟩,⟨⟨(R Z640 u9 9),Z3866,Z7819,(R Z640 u9 9)⟩,⟨(R u32 Z1532 32),Z5043,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2241,Z5745,Z2241,Z2241⟩,⟨Z3077,(R (R Z6861 u37 37) u101 101),Z3077,Z3077⟩⟩,⟨⟨Z967,(R Z4251 u127 127),Z967,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5195,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2403 48),Z5942,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7021,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z281,Z3517,(R (R (R Z7445 u37 37) u77 77) u101 101),Z281⟩,⟨Z1194,Z4773,Z1194,Z1194⟩,⟨Z1996,Z5368,Z1996,Z1996⟩,⟨Z2764,Z6384,Z2764,Z2764⟩⟩,⟨⟨(R u74 Z498 74),Z3756,(R (R Z7733 u37 37) u101 101),(R u74 Z498 74)⟩,⟨(R u89 Z1389 89),Z4967,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2167,(R Z5580 u127 127),Z2167,Z2167⟩,⟨Z2959,Z6692,Z2959,Z2959⟩⟩,⟨⟨Z736,Z3884,Z736,Z736⟩,⟨(R u32 Z1575 32),Z5067,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2279 112),Z5783,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3139,Z6925,Z3139,Z3139⟩⟩,⟨⟨Z1017,Z4384,Z1017,Z1017⟩,⟨(R (R Z1788 u3 3) u51 51),Z5225,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2456 48),Z6018,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3335,Z7086,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3397,(R (R Z7151 u37 37) u101 101),(R u1 Z41 1)⟩,⟨Z1041,Z4563,Z1041,Z1041⟩,⟨Z1839,Z5265,Z1839,Z1839⟩,⟨(R u112 Z2481 112),Z6120,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z321 u3 3),Z3618,(R (R Z7523 u37 37) u101 101),(R Z321 u3 3)⟩,⟨(R u96 Z1238 96),(R Z4903 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2035 48),Z5413,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6560,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z557,Z3810,(R (R Z7771 u37 37) u101 101),Z557⟩,⟨(R u32 Z1431 32),Z4995,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2202,Z5658,Z2202,Z2202⟩,⟨Z2999,Z6765,Z2999,Z2999⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4060,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1635 32),(R Z5137 u127 127),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z5834 u127 127),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3180,Z6967,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z186,Z3446,Z7319,Z186⟩,⟨Z1121,(R Z4647 u127 127),Z1121,Z1121⟩,⟨Z1863,Z5299,Z1863,Z1863⟩,⟨(R (R Z2649 u50 50) u51 51),Z6288,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z348 u67 67),Z3656,(R (R Z7542 u37 37) u101 101),(R Z348 u67 67)⟩,⟨Z1325,Z4929,Z1325,Z1325⟩,⟨(R u112 Z2073 112),Z5506,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2862,(R (R Z6606 u37 37) u101 101),Z2862,Z2862⟩⟩,⟨⟨Z616,Z3850,(R (R Z7803 u37 37) u101 101),Z616⟩,⟨(R u21 Z1486 21),Z5021,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2229,Z5711,Z2229,Z2229⟩,⟨(R (R Z3050 u115 115) u127 127),(R (R Z6840 u37 37) u101 101),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨Z920,Z4211,Z920,Z920⟩,⟨(R u96 Z1653 96),(R Z5177 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2375 112),Z5866,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3229,Z7008,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z258,Z3496,(R (R Z7374 u37 37) u101 101),Z258⟩,⟨(R u21 Z1161 21),(R Z4720 u127 127),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1967,Z5342,Z1967,Z1967⟩,⟨(R u113 Z2718 113),(R Z6336 u77 77),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z380,Z3704,Z7600,Z380⟩,⟨Z1351,Z4945,Z1351,Z1351⟩,⟨(R Z2135 u73 73),Z5548,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 Z2921 113),Z6652,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z680,Z3872,Z680,Z680⟩,⟨(R u96 Z1546 96),(R Z5055 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2248 48),Z5750,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3100,Z6866,Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4276,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1733 u50 50),Z5199,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2407 48),Z5960,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3319,Z7032,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z288,Z3524,(R (R (R Z7453 u37 37) u77 77) u101 101),Z288⟩,⟨(R Z1198 u85 85),Z4795,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2001 u37 37),Z5376,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2774,Z6412,Z2774,Z2774⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3761,(R (R Z7743 u37 37) u101 101),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u89 Z1398 89),Z4971,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u74 Z2171 74),(R Z5585 u127 127),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6710,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z740,Z3983,Z740,Z740⟩,⟨(R u32 Z1579 32),Z5071,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2286 112),(R Z5787 u127 127),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3151,(R Z6936 u77 77),Z3151,Z3151⟩⟩,⟨⟨Z1022,Z4407,Z1022,Z1022⟩,⟨(R Z1812 u115 115),Z5236,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2462 48),Z6026,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3351,Z7093,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3425,Z7155,Z152⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z4587 u127 127),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1846,Z5270,Z1846,Z1846⟩,⟨(R u112 Z2485 112),Z6144,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3633,Z7530,(R Z326 u3 3)⟩,⟨(R u96 Z1245 96),Z4910,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2044 48),(R Z5417 u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2823,(R (R Z6570 u37 37) u101 101),Z2823,Z2823⟩⟩,⟨⟨(R Z563 u67 67),Z3823,(R (R Z7775 u37 37) u101 101),(R Z563 u67 67)⟩,⟨(R u96 Z1445 96),Z4999,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2208,(R Z5671 u127 127),Z2208,Z2208⟩,⟨Z3018,(R Z6783 u77 77),Z3018,Z3018⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4092,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1640 32),Z5141,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z5846 u127 127),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3189,Z6995,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3452,Z7330,(R (R Z190 u66 66) u67 67)⟩,⟨Z1138,Z4667,Z1138,Z1138⟩,⟨Z1869,Z5305,Z1869,Z1869⟩,⟨Z2671,(R Z6298 u77 77),Z2671,Z2671⟩⟩,⟨⟨Z353,Z3672,Z7547,Z353⟩,⟨(R Z1333 u10 10),Z4933,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2084,Z5524,Z2084,Z2084⟩,⟨Z2867,(R (R Z6612 u37 37) u101 101),Z2867,Z2867⟩⟩,⟨⟨Z626,Z3856,(R (R Z7807 u37 37) u101 101),Z626⟩,⟨(R (R Z1516 u77 77) u85 85),Z5031,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2233,Z5727,Z2233,Z2233⟩,⟨Z3055,(R (R Z6848 u37 37) u101 101),Z3055,Z3055⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4223,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1657 96),Z5184,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2385 112),(R Z5871 u127 127),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3235,(R (R Z7012 u37 37) u101 101),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z263,Z3503,Z7381,Z263⟩,⟨Z1167,(R Z4731 u127 127),Z1167,Z1167⟩,⟨(R Z1972 u101 101),Z5355,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2749,Z6362,Z2749,Z2749⟩⟩,⟨⟨Z392,Z3715,(R (R Z7606 u37 37) u101 101),Z392⟩,⟨Z1369,Z4949,Z1369,Z1369⟩,⟨Z2142,Z5563,Z2142,Z2142⟩,⟨(R u113 Z2930 113),Z6664,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z695,Z3876,Z695,Z695⟩,⟨(R u96 Z1556 96),Z5059,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2255 48),(R Z5767 u127 127),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3105,Z6877,Z3105,Z3105⟩⟩,⟨⟨Z992,Z4295,Z992,Z992⟩,⟨Z1749,Z5205,Z1749,Z1749⟩,⟨(R u48 Z2411 48),Z5992,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3323,Z7064,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3531,(R (R (R Z7463 u37 37) u77 77) u101 101),(R Z295 u66 66)⟩,⟨(R u32 Z1209 32),Z4814,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2020,(R Z5381 u127 127),Z2020,Z2020⟩,⟨(R Z2781 u114 114),Z6432,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z512,Z3765,(R (R Z7747 u37 37) u101 101),Z512⟩,⟨(R u89 Z1402 89),Z4975,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u74 Z2178 74),Z5603,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2976,Z6721,Z2976,Z2976⟩⟩,⟨⟨Z744,Z4015,Z744,Z744⟩,⟨(R u96 Z1599 96),Z5078,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2302,Z5807,Z2302,Z2302⟩,⟨(R Z3155 u127 127),(R Z6941 u77 77),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z1027,Z4455,Z1027,Z1027⟩,⟨Z1818,Z5247,Z1818,Z1818⟩,⟨(R u48 Z2467 48),Z6046,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3359,Z7130,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3384,Z7144,(R u1 Z14 1)⟩,⟨Z1034,(R Z4511 u127 127),Z1034,Z1034⟩,⟨Z1824,Z5258,Z1824,Z1824⟩,⟨(R u112 Z2474 112),Z6076,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z308,Z3572,(R Z7468 u77 77),Z308⟩,⟨(R u32 Z1218 32),Z4863,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2025 u101 101),(R Z5396 u127 127),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2787,(R (R Z6537 u37 37) u101 101),Z2787,Z2787⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3774,Z7758,(R (R Z533 u3 3) u9 9)⟩,⟨Z1413,Z4981,Z1413,Z1413⟩,⟨Z2183,(R Z5631 u127 127),Z2183,Z2183⟩,⟨Z2988,Z6727,Z2988,Z2988⟩⟩,⟨⟨Z770,Z4031,Z770,Z770⟩,⟨(R u96 Z1606 96),(R Z5101 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2314,(R Z5813 u127 127),Z2314,Z2314⟩,⟨Z3165,Z6952,Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z159,Z3433,(R Z7293 u77 77),Z159⟩,⟨(R u21 Z1099 21),(R Z4619 u127 127),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1852,Z5280,Z1852,Z1852⟩,⟨(R u113 Z2518 113),Z6164,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z335,Z3644,Z7535,Z335⟩,⟨(R u89 Z1293 89),Z4922,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u112 Z2058 112),Z5459,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2838 u115 115) u127 127),Z6592,(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩⟩,⟨⟨(R Z588 u10 10),Z3829,Z7787,(R Z588 u10 10)⟩,⟨(R u96 Z1456 96),Z5006,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2219,Z5695,Z2219,Z2219⟩,⟨Z3028,Z6799,Z3028,Z3028⟩⟩,⟨⟨Z894,Z4147,Z894,Z894⟩,⟨(R u96 Z1646 96),(R Z5147 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2352 48),Z5854,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3206,(R (R Z7001 u37 37) u101 101),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3462,Z7361,(R u21 (R u1 Z200 1) 21)⟩,⟨(R Z1143 u85 85),Z4695,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z1945 u37 37),Z5323,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R (R Z6319 u37 37) u77 77) u101 101),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z360,Z3682,Z7566,Z360⟩,⟨(R u89 Z1340 89),Z4938,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2110,Z5540,Z2110,Z2110⟩,⟨Z2876,(R (R Z6624 u37 37) u101 101),Z2876,Z2876⟩⟩,⟨⟨Z634,Z3862,(R (R Z7814 u37 37) u101 101),Z634⟩,⟨(R u32 Z1523 32),Z5036,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2238,Z5738,Z2238,Z2238⟩,⟨Z3068,(R (R Z6858 u37 37) u101 101),Z3068,Z3068⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4239,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5192 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2390 112),(R (R Z5922 u37 37) u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7017,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z275,Z3512,(R Z7407 u77 77),Z275⟩,⟨Z1191,Z4757,Z1191,Z1191⟩,⟨Z1977,(R Z5362 u127 127),Z1977,Z1977⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6371 u37 37) u101 101),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z404,Z3738,(R (R Z7611 u37 37) u101 101),Z404⟩,⟨(R Z1381 u25 25),Z4958,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2162 u10 10),(R Z5576 u127 127),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6680,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R Z721 u77 77),Z3881,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1561 96),Z5064,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2273 112),Z5780,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6922,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z1014,Z4359,Z1014,Z1014⟩,⟨Z1765,Z5217,Z1765,Z1765⟩,⟨(R u112 Z2434 112),Z6008,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3328,(R Z7075 u77 77),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3393,(R (R Z7148 u37 37) u101 101),(R u1 Z36 1)⟩,⟨Z1038,Z4539,Z1038,Z1038⟩,⟨Z1831,Z5262,Z1831,Z1831⟩,⟨(R u112 Z2478 112),Z6092,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z315,Z3615,(R (R Z7493 u37 37) u101 101),Z315⟩,⟨(R u96 Z1232 96),(R Z4888 u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2029 u101 101),Z5410,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2807,Z6542,Z2807,Z2807⟩⟩,⟨⟨Z544,Z3797,Z7764,Z544⟩,⟨(R u32 Z1425 32),Z4992,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2198,(R Z5651 u127 127),Z2198,Z2198⟩,⟨(R Z2996 u114 114),(R (R Z6740 u37 37) u101 101),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z774 u77 77),(R Z4047 u127 127),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1629 32),Z5122,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2327,Z5830,Z2327,Z2327⟩,⟨Z3176,Z6958,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3439,(R (R Z7312 u37 37) u101 101),(R Z165 u3 3)⟩,⟨(R u21 Z1104 21),Z4639,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1858,Z5293,Z1858,Z1858⟩,⟨Z2646,Z6272,Z2646,Z2646⟩⟩,⟨⟨Z342,Z3651,(R (R Z7539 u37 37) u101 101),Z342⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z4926,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2067 112),(R Z5487 u127 127),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2843,(R (R Z6603 u37 37) u101 101),Z2843,Z2843⟩⟩,⟨⟨(R u74 Z594 74),Z3842,(R (R Z7800 u37 37) u101 101),(R u74 Z594 74)⟩,⟨(R u21 Z1474 21),Z5018,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2226,(R Z5704 u127 127),Z2226,Z2226⟩,⟨(R (R Z3046 u115 115) u127 127),Z6811,(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4175,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1650 96),(R Z5164 u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2362 48),Z5863,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3222,Z7005,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3491,(R (R Z7371 u37 37) u101 101),(R u65 Z221 65)⟩,⟨Z1147,Z4711,Z1147,Z1147⟩,⟨Z1950,Z5337,Z1950,Z1950⟩,⟨(R Z2680 u114 114),(R Z6328 u77 77),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z377,Z3699,(R (R Z7597 u37 37) u101 101),Z377⟩,⟨(R u74 Z1347 74),Z4942,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2131 u73 73),Z5545,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2890,Z6632,Z2890,Z2890⟩⟩,⟨⟨(R Z644 u9 9),Z3868,Z7822,(R Z644 u9 9)⟩,⟨(R u32 Z1533 32),Z5044,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2242,(R Z5746 u127 127),Z2242,Z2242⟩,⟨Z3078,(R (R Z6862 u37 37) u101 101),Z3078,Z3078⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4255,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1712,Z5196,Z1712,Z1712⟩,⟨(R u48 Z2404 48),Z5943,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7022,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z282,Z3519,(R Z7447 u77 77),Z282⟩,⟨(R Z1195 u85 85),Z4778,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1997,Z5371,Z1997,Z1997⟩,⟨Z2768,Z6390,Z2768,Z2768⟩⟩,⟨⟨(R u74 Z501 74),Z3758,Z7737,(R u74 Z501 74)⟩,⟨(R u89 Z1390 89),Z4968,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2168,Z5581,Z2168,Z2168⟩,⟨Z2962,Z6694,Z2962,Z2962⟩⟩,⟨⟨Z737,Z3885,Z737,Z737⟩,⟨(R u32 Z1576 32),Z5068,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2280 112),Z5784,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3140,Z6926,Z3140,Z3140⟩⟩,⟨⟨Z1018,Z4392,Z1018,Z1018⟩,⟨(R (R Z1789 u3 3) u51 51),Z5227,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2457 48),Z6020,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3337,(R (R Z7087 u37 37) u101 101),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3399,Z7152,(R u1 Z42 1)⟩,⟨(R u21 Z1044 21),Z4575,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1843,Z5266,Z1843,Z1843⟩,⟨(R u112 Z2482 112),Z6132,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z322 u3 3),Z3619,Z7527,(R Z322 u3 3)⟩,⟨(R u96 Z1241 96),Z4904,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2038 48),(R Z5414 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6564,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3813,(R (R Z7772 u37 37) u101 101),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1432 32),Z4996,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2203,Z5661,Z2203,Z2203⟩,⟨Z3005,Z6769,Z3005,Z3005⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4068,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1636 32),Z5138,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2344 u77 77),(R Z5836 u127 127),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3181,Z6970,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z187,Z3447,Z7323,Z187⟩,⟨Z1133,(R Z4648 u127 127),Z1133,Z1133⟩,⟨Z1864,(R Z5302 u127 127),Z1864,Z1864⟩,⟨(R (R Z2650 u50 50) u51 51),Z6290,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R Z349 u67 67),Z3658,(R (R Z7543 u37 37) u101 101),(R Z349 u67 67)⟩,⟨(R (R Z1328 u10 10) u25 25),Z4930,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u112 Z2074 112),(R Z5507 u127 127),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2864,(R (R Z6607 u37 37) u101 101),Z2864,Z2864⟩⟩,⟨⟨Z620,Z3852,(R (R Z7804 u37 37) u101 101),Z620⟩,⟨(R Z1489 u25 25),(R Z5028 u127 127),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2230,Z5712,Z2230,Z2230⟩,⟨(R (R Z3051 u115 115) u127 127),Z6843,(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4212,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1654 96),Z5178,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2376 112),(R Z5867 u127 127),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3232,(R (R Z7009 u37 37) u101 101),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z259,Z3498,(R (R Z7375 u37 37) u101 101),Z259⟩,⟨(R u21 Z1162 21),Z4723,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1968,Z5344,Z1968,Z1968⟩,⟨(R (R Z2731 u85 85) u101 101),(R Z6340 u77 77),(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩⟩,⟨⟨Z385,Z3706,Z7601,Z385⟩,⟨(R u74 Z1352 74),Z4946,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2136,(R Z5550 u127 127),Z2136,Z2136⟩,⟨(R u113 Z2924 113),Z6656,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z692 u10 10),Z3873,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1547 96),(R Z5056 u127 127),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2249 48),(R Z5751 u127 127),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3101,Z6867,Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4279,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1735 u50 50),Z5201,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2408 48),Z5966,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3320,Z7054,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z289,Z3525,(R Z7459 u77 77),Z289⟩,⟨Z1199,Z4805,Z1199,Z1199⟩,⟨Z2009,Z5377,Z2009,Z2009⟩,⟨Z2775,(R (R Z6418 u37 37) u101 101),Z2775,Z2775⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3762,(R (R Z7744 u37 37) u101 101),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u89 Z1399 89),Z4972,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u74 Z2172 74),(R Z5586 u127 127),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6712,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z741,Z3987,Z741,Z741⟩,⟨(R u32 Z1580 32),(R Z5072 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2287 112),(R Z5788 u127 127),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3152 u127 127),(R Z6937 u77 77),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨Z1023,Z4411,Z1023,Z1023⟩,⟨(R (R Z1814 u67 67) u115 115),Z5237,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2463 48),Z6030,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3352,Z7094,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3427,Z7156,Z153⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z4588 u127 127),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1847,Z5271,Z1847,Z1847⟩,⟨(R u112 Z2487 112),Z6148,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z328,Z3637,(R (R Z7531 u37 37) u101 101),Z328⟩,⟨(R u96 Z1247 96),Z4911,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2045 48),Z5423,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2829,(R (R Z6572 u37 37) u101 101),Z2829,Z2829⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3825,Z7776,(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1446 96),Z5000,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2209,(R Z5679 u127 127),Z2209,Z2209⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z6785 u37 37) u77 77) u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4100,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1642 32),Z5143,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2348,Z5848,Z2348,Z2348⟩,⟨Z3190,Z6996,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3454,(R (R Z7354 u37 37) u101 101),(R (R Z191 u66 66) u67 67)⟩,⟨Z1139,(R Z4671 u127 127),Z1139,Z1139⟩,⟨Z1870,(R Z5306 u127 127),Z1870,Z1870⟩,⟨Z2672,(R Z6310 u77 77),Z2672,Z2672⟩⟩,⟨⟨Z354,Z3674,Z7548,Z354⟩,⟨(R u89 (R u74 Z1336 74) 89),Z4934,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R Z2105 u9 9),Z5526,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2869,(R (R Z6614 u37 37) u101 101),Z2869,Z2869⟩⟩,⟨⟨Z627,Z3857,(R (R Z7810 u37 37) u101 101),Z627⟩,⟨Z1519,Z5032,Z1519,Z1519⟩,⟨Z2234,Z5728,Z2234,Z2234⟩,⟨Z3060,Z6849,Z3060,Z3060⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4227,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1658 96),Z5185,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2386 112),(R Z5872 u127 127),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3236,(R (R Z7013 u37 37) u101 101),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z267,Z3505,(R Z7401 u77 77),Z267⟩,⟨Z1173,(R Z4732 u127 127),Z1173,Z1173⟩,⟨(R Z1973 u101 101),Z5356,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨Z2750,Z6364,Z2750,Z2750⟩⟩,⟨⟨Z398,Z3716,(R (R Z7607 u37 37) u101 101),Z398⟩,⟨Z1370,Z4950,Z1370,Z1370⟩,⟨Z2144,Z5564,Z2144,Z2144⟩,⟨(R u113 Z2933 113),Z6666,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z697 u10 10),Z3877,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1557 96),Z5060,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2259 48),Z5771,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3108,(R (R Z6893 u37 37) u101 101),Z3108,Z3108⟩⟩,⟨⟨Z993,Z4299,Z993,Z993⟩,⟨(R Z1759 u114 114),Z5206,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2428 112),Z5996,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3324,(R Z7068 u77 77),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3533,(R (R (R Z7464 u37 37) u77 77) u101 101),(R Z296 u66 66)⟩,⟨(R u32 Z1210 32),Z4818,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2021,Z5386,Z2021,Z2021⟩,⟨(R Z2782 u114 114),Z6434,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z518,Z3767,Z7748,Z518⟩,⟨Z1403,Z4976,Z1403,Z1403⟩,⟨Z2179,Z5610,Z2179,Z2179⟩,⟨Z2979,Z6722,Z2979,Z2979⟩⟩,⟨⟨Z747,Z4019,Z747,Z747⟩,⟨(R u96 Z1600 96),Z5083,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2305,Z5808,Z2305,Z2305⟩,⟨Z3156,Z6946,Z3156,Z3156⟩⟩,⟨⟨Z1028,Z4463,Z1028,Z1028⟩,⟨Z1819,Z5253,Z1819,Z1819⟩,⟨(R u48 Z2468 48),Z6048,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3373,(R (R Z7137 u37 37) u101 101),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3385,(R (R Z7145 u37 37) u101 101),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨Z1035,(R Z4512 u127 127),Z1035,Z1035⟩,⟨Z1826,Z5259,Z1826,Z1826⟩,⟨(R u112 Z2475 112),Z6080,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z309,Z3589,(R Z7469 u77 77),Z309⟩,⟨(R u32 Z1219 32),(R Z4867 u127 127),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2026 u101 101),Z5397,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2795,(R (R Z6538 u37 37) u101 101),Z2795,Z2795⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3793,Z7759,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z4983,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,(R Z5637 u127 127),Z2189,Z2189⟩,⟨Z2991,Z6730,Z2991,Z2991⟩⟩,⟨⟨(R Z771 u77 77),Z4035,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1624 u127 127),Z5104,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R Z2316 u37 37),Z5814,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3166,Z6954,Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z160,Z3434,(R (R (R Z7299 u37 37) u77 77) u101 101),Z160⟩,⟨(R u21 Z1100 21),(R Z4620 u127 127),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1854,(R Z5284 u127 127),Z1854,Z1854⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6168,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨Z336,Z3645,Z7536,Z336⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z4923,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2061 112),(R Z5472 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2839 u115 115) u127 127),Z6600,(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩⟩,⟨⟨Z590,Z3830,(R (R Z7797 u37 37) u101 101),Z590⟩,⟨(R u96 Z1457 96),Z5007,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2223,(R Z5697 u127 127),Z2223,Z2223⟩,⟨Z3029,Z6802,Z3029,Z3029⟩⟩,⟨⟨Z895,Z4148,Z895,Z895⟩,⟨(R u96 Z1647 96),Z5152,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2359 48),(R Z5859 u127 127),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3207,Z7002,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3465,(R (R Z7362 u37 37) u101 101),(R u1 Z205 1)⟩,⟨(R Z1144 u85 85),Z4699,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z1946 u37 37),Z5327,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R (R Z6320 u37 37) u77 77) u101 101),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z365,Z3684,(R (R Z7589 u37 37) u101 101),Z365⟩,⟨(R u89 (R u74 Z1341 74) 89),Z4939,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2112,(R Z5541 u127 127),Z2112,Z2112⟩,⟨Z2878,(R (R Z6625 u37 37) u101 101),Z2878,Z2878⟩⟩,⟨⟨Z638,Z3863,(R (R Z7816 u37 37) u101 101),Z638⟩,⟨(R u32 Z1530 32),(R Z5041 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2239,Z5743,Z2239,Z2239⟩,⟨Z3073,(R (R Z6859 u37 37) u101 101),Z3073,Z3073⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4243,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5193,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2401,Z5930,Z2401,Z2401⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7018,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z276,Z3514,(R Z7409 u77 77),Z276⟩,⟨Z1192,Z4763,Z1192,Z1192⟩,⟨Z1994,Z5363,Z1994,Z1994⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6372 u37 37) u101 101),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z405,Z3739,Z7616,Z405⟩,⟨Z1385,Z4960,Z1385,Z1385⟩,⟨Z2164,Z5577,Z2164,Z2164⟩,⟨Z2946,Z6686,Z2946,Z2946⟩⟩,⟨⟨Z724,Z3882,Z724,Z724⟩,⟨Z1572,Z5065,Z1572,Z1572⟩,⟨(R u112 Z2274 112),Z5781,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6923,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z1015,Z4363,Z1015,Z1015⟩,⟨(R Z1786 u51 51),Z5223,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2436 112),Z6012,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3331,(R Z7080 u77 77),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3394,(R (R Z7149 u37 37) u101 101),(R u1 Z38 1)⟩,⟨Z1039,Z4543,Z1039,Z1039⟩,⟨Z1833,Z5263,Z1833,Z1833⟩,⟨(R u112 Z2479 112),Z6108,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z316,Z3616,Z7497,Z316⟩,⟨(R u96 Z1235 96),(R Z4900 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2030,(R Z5411 u127 127),Z2030,Z2030⟩,⟨(R (R Z2808 u51 51) u53 53),Z6548,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z545,Z3799,(R (R Z7769 u37 37) u101 101),Z545⟩,⟨(R u32 Z1426 32),Z4993,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2200,(R Z5652 u127 127),Z2200,Z2200⟩,⟨(R Z2997 u114 114),Z6742,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z775,Z4055,Z775,Z775⟩,⟨(R u32 Z1632 32),Z5127,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2333,(R Z5831 u127 127),Z2333,Z2333⟩,⟨Z3177,Z6961,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z184,Z3443,Z7313,Z184⟩,⟨(R u21 Z1105 21),Z4640,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1859,(R Z5297 u127 127),Z1859,Z1859⟩,⟨Z2647,Z6276,Z2647,Z2647⟩⟩,⟨⟨Z346,Z3653,(R (R Z7540 u37 37) u101 101),Z346⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z4927,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u112 Z2070 112),Z5501,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2852,(R (R Z6604 u37 37) u101 101),Z2852,Z2852⟩⟩,⟨⟨(R u74 Z605 74),Z3847,(R (R Z7801 u37 37) u101 101),(R u74 Z605 74)⟩,⟨Z1476,Z5019,Z1476,Z1476⟩,⟨Z2227,(R Z5706 u127 127),Z2227,Z2227⟩,⟨(R (R Z3047 u115 115) u127 127),Z6814,(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4199,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5167,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2363 48),Z5864,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3223,Z7006,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z3493,(R (R Z7372 u37 37) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨Z1148,Z4715,Z1148,Z1148⟩,⟨Z1962,(R Z5339 u127 127),Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z6332 u77 77),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z378,Z3701,Z7598,Z378⟩,⟨(R u74 Z1349 74),Z4943,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2133 u73 73),Z5546,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2891,Z6646,Z2891,Z2891⟩⟩,⟨⟨Z671,Z3869,Z7839,Z671⟩,⟨(R u32 Z1534 32),(R Z5046 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2243 48),Z5748,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3080,Z6863,Z3080,Z3080⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4259,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1723,Z5197,Z1723,Z1723⟩,⟨(R u48 Z2405 48),Z5951,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3317,Z7026,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z283,Z3521,(R Z7448 u77 77),Z283⟩,⟨(R Z1196 u85 85),Z4779,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z1998 u37 37),(R Z5372 u127 127),(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2769,Z6392,Z2769,Z2769⟩⟩,⟨⟨(R u74 Z504 74),Z3759,(R (R Z7741 u37 37) u101 101),(R u74 Z504 74)⟩,⟨Z1394,Z4969,Z1394,Z1394⟩,⟨(R u74 Z2169 74),Z5582,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2965,Z6698,Z2965,Z2965⟩⟩,⟨⟨Z738,Z3886,Z738,Z738⟩,⟨(R u32 Z1577 32),Z5069,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2281 112),(R Z5785 u127 127),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3141,Z6928,Z3141,Z3141⟩⟩,⟨⟨Z1019,Z4399,Z1019,Z1019⟩,⟨(R (R Z1791 u3 3) u51 51),Z5229,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2458 48),Z6022,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3339,Z7088,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3422,Z7153,(R u1 Z45 1)⟩,⟨(R u21 Z1045 21),Z4579,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1844,(R Z5267 u127 127),Z1844,Z1844⟩,⟨(R u112 Z2483 112),(R (R Z6138 u37 37) u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z323 u3 3),Z3620,Z7528,(R Z323 u3 3)⟩,⟨(R u96 Z1242 96),Z4905,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2039 48),Z5415,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2816,Z6566,Z2816,Z2816⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3820,(R (R Z7773 u37 37) u101 101),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1440 96),Z4997,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2204,Z5665,Z2204,Z2204⟩,⟨Z3006,(R (R Z6771 u37 37) u101 101),Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4072,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1638 32),Z5139,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z5837 u127 127),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3182,(R (R Z6993 u37 37) u101 101),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3449,(R (R Z7324 u37 37) u101 101),(R (R Z188 u66 66) u67 67)⟩,⟨Z1134,Z4659,Z1134,Z1134⟩,⟨Z1865,Z5303,Z1865,Z1865⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6294 u77 77),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z351 u67 67),Z3660,(R (R Z7544 u37 37) u101 101),(R Z351 u67 67)⟩,⟨(R Z1329 u25 25),Z4931,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2076 112),(R Z5508 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2865,(R (R Z6608 u37 37) u101 101),Z2865,Z2865⟩⟩,⟨⟨Z621,Z3854,(R (R Z7805 u37 37) u101 101),Z621⟩,⟨(R u89 Z1499 89),Z5029,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2231,Z5720,Z2231,Z2231⟩,⟨Z3052,Z6844,Z3052,Z3052⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4215,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1655 96),(R Z5182 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2377 112),Z5869,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3233,(R (R Z7010 u37 37) u101 101),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z261,Z3500,(R (R Z7376 u37 37) u101 101),Z261⟩,⟨(R u21 Z1163 21),(R Z4727 u127 127),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1969,Z5346,Z1969,Z1969⟩,⟨Z2734,(R Z6344 u77 77),Z2734,Z2734⟩⟩,⟨⟨Z386,Z3708,Z7603,Z386⟩,⟨(R u74 Z1353 74),Z4947,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2138,(R Z5558 u127 127),Z2138,Z2138⟩,⟨(R u113 Z2927 113),Z6658,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z693 u10 10),Z3874,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1548 96),Z5057,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2253 48),(R Z5760 u127 127),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3103,Z6868,Z3103,Z3103⟩⟩,⟨⟨Z989,Z4283,Z989,Z989⟩,⟨(R Z1736 u50 50),Z5202,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u48 Z2409 48),Z5968,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3321,(R (R Z7060 u37 37) u101 101),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z293,Z3528,(R (R (R Z7461 u37 37) u77 77) u101 101),Z293⟩,⟨(R Z1200 u85 85),Z4808,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2010,Z5379,Z2010,Z2010⟩,⟨Z2776,(R (R Z6420 u37 37) u101 101),Z2776,Z2776⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3763,(R (R Z7745 u37 37) u101 101),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u89 Z1400 89),Z4973,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2176,Z5588,Z2176,Z2176⟩,⟨(R (R Z2971 u50 50) u57 57),Z6715,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z742,Z4003,Z742,Z742⟩,⟨(R u32 Z1581 32),Z5074,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2295,(R Z5795 u127 127),Z2295,Z2295⟩,⟨(R Z3153 u127 127),(R (R (R Z6938 u37 37) u77 77) u101 101),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z1024,Z4415,Z1024,Z1024⟩,⟨(R (R Z1815 u67 67) u115 115),Z5241,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2465 48),Z6032,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3353,(R (R Z7099 u37 37) u101 101),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3428,Z7157,Z154⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4607,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1848,Z5272,Z1848,Z1848⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6152,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩⟩,⟨⟨Z329,Z3639,Z7532,Z329⟩,⟨(R u89 Z1281 89),Z4913,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2047 48),Z5427,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2834 u115 115) u127 127),Z6580,(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩⟩,⟨⟨Z565,Z3826,Z7778,Z565⟩,⟨(R u96 Z1450 96),(R Z5001 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2214,(R Z5686 u127 127),Z2214,Z2214⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6786 u77 77),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z4119 u127 127),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1643 96),Z5144,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2349 48),(R Z5849 u127 127),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3193,Z6997,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3455,Z7356,(R Z192 u67 67)⟩,⟨Z1140,Z4676,Z1140,Z1140⟩,⟨Z1924,(R Z5309 u127 127),Z1924,Z1924⟩,⟨Z2673,(R Z6312 u77 77),Z2673,Z2673⟩⟩,⟨⟨Z356,Z3675,Z7551,Z356⟩,⟨(R u89 Z1337 89),Z4935,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5529,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2870,(R (R Z6616 u37 37) u101 101),Z2870,Z2870⟩⟩,⟨⟨Z628,Z3859,(R (R Z7811 u37 37) u101 101),Z628⟩,⟨(R u32 Z1520 32),Z5033,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2235,Z5730,Z2235,Z2235⟩,⟨Z3061,Z6852,Z3061,Z3061⟩⟩,⟨⟨Z936,Z4232,Z936,Z936⟩,⟨Z1659,(R Z5186 u127 127),Z1659,Z1659⟩,⟨(R u112 Z2387 112),Z5879,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3264,(R (R Z7014 u37 37) u101 101),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z269,Z3506,(R Z7402 u77 77),Z269⟩,⟨Z1180,Z4739,Z1180,Z1180⟩,⟨(R Z1974 u101 101),Z5357,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2754,Z6368,Z2754,Z2754⟩⟩,⟨⟨Z400,Z3733,(R (R Z7608 u37 37) u101 101),Z400⟩,⟨Z1378,(R Z4951 u127 127),Z1378,Z1378⟩,⟨Z2157,(R Z5565 u127 127),Z2157,Z2157⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6668,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R u74 Z714 74),Z3878,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1558 96),Z5061,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2260 48),(R Z5773 u127 127),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3109,Z6894,Z3109,Z3109⟩⟩,⟨⟨Z999,Z4303,Z999,Z999⟩,⟨(R (R Z1761 u66 66) u114 114),Z5211,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2429 112),(R (R Z5998 u37 37) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3325,(R Z7072 u77 77),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3536,(R (R (R Z7465 u37 37) u77 77) u101 101),(R Z298 u66 66)⟩,⟨(R u32 Z1212 32),(R Z4837 u127 127),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2022,Z5388,Z2022,Z2022⟩,⟨(R Z2783 u114 114),Z6440,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z519,Z3769,Z7754,Z519⟩,⟨Z1405,Z4977,Z1405,Z1405⟩,⟨(R u74 Z2180 74),Z5611,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2982,(R (R Z6723 u37 37) u101 101),Z2982,Z2982⟩⟩,⟨⟨Z749,Z4023,Z749,Z749⟩,⟨(R u96 Z1601 96),Z5091,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2307,(R Z5810 u127 127),Z2307,Z2307⟩,⟨(R Z3157 u127 127),Z6949,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨Z1029,Z4483,Z1029,Z1029⟩,⟨Z1820,Z5254,Z1820,Z1820⟩,⟨(R u48 Z2471 48),Z6064,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3375,Z7138,Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40993 ok40993)
