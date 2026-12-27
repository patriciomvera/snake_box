import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s41952 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3539291) (lf 1098956382188912654) (lf 1138821)) (node (lf 3288702993) (lf 1144052856904466556) (lf 3288702993) (lf 3288702993)) (node (lf 5436448843) (lf 9150539918246993887276) (lf 5436448843) (lf 5436448843)) (node (lf 1117024664621449384) (lf 127550328438817) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10671480971) (lf 774708756306296856) (lf 9003056024455457079316) (lf 10671480971)) (node (lf 12416639155) (lf 8855337958876459368472) (lf 12416639155) (lf 12416639155)) (node (lf 120410953392339) (lf 8043699252721969889338) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028083) (lf 1157552660871446598) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 50031738740763) (lf 819747502097350696) (lf 1098976173398310948) (lf 50031738740763)) (node (lf 12685107381) (lf 6346436652957855711262) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 137449759055994) (lf 5973385289) (lf 5973385289)) (node (lf 69277555056730) (lf 84664945688584) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 3691323431) (lf 900819991971561526) (lf 1071984262045827110) (lf 3691323431)) (node (lf 46184589230149) (lf 7379508369780556333096) (lf 46184589230149) (lf 46184589230149)) (node (lf 8523604055) (lf 1157540562485264398) (lf 8523604055) (lf 8523604055)) (node (lf 2105593) (lf 666609713215078412) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1677860873) (lf 3408249) (lf 8560181040999756775438) (lf 1677860873)) (node (lf 1466419) (lf 9150296708473952649232) (lf 1466419) (lf 1466419)) (node (lf 114362968260748) (lf 9150404811357684154414) (lf 114362968260748) (lf 114362968260748)) (node (lf 1957999) (lf 108860308766758) (lf 1957999) (lf 1957999))) (node (node (lf 792721505079378060) (lf 1080953530968047640) (lf 909811792090546202) (lf 792721505079378060)) (node (lf 12416639157) (lf 8043492070646436053020) (lf 12416639157) (lf 12416639157)) (node (lf 64327672045637) (lf 9150503904843137646664) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150688575524852891828) (lf 1157555960211685458) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 51129237069845) (lf 1144021519011135528) (lf 945866977925742628) (lf 51129237069845)) (node (lf 4228309039) (lf 9297942726354516951070) (lf 4228309039) (lf 4228309039)) (node (lf 9150562459341049888920) (lf 141300398063624) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9372081034555501002938) (lf 115454224138248) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 15570763945) (lf 981886984287633466) (lf 9076689894855773044786) (lf 15570763945)) (node (lf 8412670172895966150788) (lf 9371846801737359360040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778321) (lf 909815645347594260) (lf 778321) (lf 778321)) (node (lf 3424537) (lf 1098955282677268492) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42333143965709) (lf 3441023) (lf 693635708891643924) (lf 42333143965709)) (node (lf 33538661834773) (lf 9371765723749927010320) (lf 33538661834773) (lf 33538661834773)) (node (lf 14966907023) (lf 9371765743541136310324) (lf 14966907023) (lf 14966907023)) (node (lf 7584161873) (lf 135250735710246) (lf 7584161873) (lf 7584161873))) (node (node (lf 117110136316053) (lf 954852741669879836) (lf 7453367395972985421850) (lf 117110136316053)) (node (lf 4228341811) (lf 9371720694350722990108) (lf 4228341811) (lf 4228341811)) (node (lf 972894631594852500) (lf 9298140910026889052236) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140204310192311) (lf 1157562559697469558) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 52228882915343) (lf 1144008874291871788) (lf 909824986230177830) (lf 52228882915343)) (node (lf 516157) (lf 7896044219945569435678) (lf 516157) (lf 516157)) (node (lf 104575551798932480008470554) (lf 666609719321985036) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 140754468946108) (lf 882803388063301640) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 368653) (lf 1144024267454660680) (lf 9076743947946906239044) (lf 368653)) (node (lf 57729796874249) (lf 9372062974519473537064) (lf 57729796874249) (lf 57729796874249)) (node (lf 1153043564894748832) (lf 1157522971104264218) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3424553) (lf 9076870017950147264524) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112710479093893) (lf 900809545336029200) (lf 945837291111497748) (lf 112710479093893)) (node (lf 134702591025301) (lf 7379409281792660979736) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712333) (lf 9150485880549023481910) (lf 1712333) (lf 1712333)) (node (lf 16846348531) (lf 891820489163980868) (lf 16846348531) (lf 16846348531))) (node (node (lf 14362787992) (lf 900809546275553310) (lf 9076870025646728658970) (lf 14362787992)) (node (lf 1126004373065261234) (lf 7822320292945868685340) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16577667287) (lf 9150666044325327929434) (lf 16577667287) (lf 16577667287)) (node (lf 136905775456473) (lf 882783596853706760) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270367) (lf 837768497676632116) (lf 945864778902454310) (lf 270367)) (node (lf 1548465) (lf 9150666011339979096094) (lf 1548465) (lf 1548465)) (node (lf 1126021967331803290) (lf 1157560353560641548) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 140204578889951) (lf 1126008766681628680) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 4228243471) (lf 1144030864524427348) (lf 9076743951245441122378) (lf 4228243471)) (node (lf 1044953874766045382) (lf 7527109346167288709164) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908841) (lf 1157560354500165658) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 801718802353258510) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597579) (lf 3473761) (lf 7453286324582622838798) (lf 1597579)) (node (lf 7583703057) (lf 5829873768000938803216) (lf 7583703057) (lf 7583703057)) (node (lf 5167996941) (lf 9150548925446248644652) (lf 5167996941) (lf 5167996941)) (node (lf 16846282987) (lf 134151224066084) (lf 16846282987) (lf 16846282987))) (node (node (lf 1187857) (lf 810737553325326360) (lf 801725399423025178) (lf 1187857)) (node (lf 1107989974287311026) (lf 9298275989428408090648) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 981902380739748034) (lf 8855392020763685584954) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139104933028053) (lf 1126008769299300422) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120407194837147) (lf 900812295390167080) (lf 909834881834975268) (lf 120407194837147)) (node (lf 12685058221) (lf 6420241643651337650206) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 88520215609352) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140467) (lf 909811792090447880) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 26940786663461) (lf 981884785264377910) (lf 1099009158747635750) (lf 26940786663461)) (node (lf 117111747322053) (lf 9371765736944066543656) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 1107974028549603342) (lf 14967070935) (lf 14967070935)) (node (lf 3482023) (lf 693631310845132812) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 9076707889463073259534) (lf 22541666230281)) (node (lf 3892756531) (lf 6420223621556246741008) (lf 3892756531) (lf 3892756531)) (node (lf 16040730827) (lf 9371783754641110941742) (lf 16040730827) (lf 16040730827)) (node (lf 7517102126) (lf 115454224154657) (lf 7517102126) (lf 7517102126))) (node (node (lf 936845490254913676) (lf 734173611149213724) (lf 1098962979258679322) (lf 936845490254913676)) (node (lf 12416622761) (lf 9371657643955939688476) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726248130400518164) (lf 8855419050058031251528) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827109511255) (lf 1157555961688080488) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85837127663781805736280076) (lf 837764099630121004) (lf 1126010965704917028) (lf 85837127663781805736280076)) (node (lf 8523341871) (lf 7822230222052832739358) (lf 8523341871) (lf 8523341871)) (node (lf 67626206978123) (lf 141300800765960) (lf 67626206978123) (lf 67626206978123)) (node (lf 2072701) (lf 135247849357320) (lf 2072701) (lf 2072701))) (node (node (lf 3892690988) (lf 1135009371618508858) (lf 9224281861844227407922) (lf 3892690988)) (node (lf 14430052551) (lf 9298077839840896450600) (lf 14430052551) (lf 14430052551)) (node (lf 1056857) (lf 1157552657516003348) (lf 1056857) (lf 1056857)) (node (lf 3375389) (lf 909804095509151756) (lf 3375389) (lf 3375389)))) (node (node (node (lf 41784394776589) (lf 734170311808974864) (lf 81366410887188) (lf 41784394776589)) (node (lf 64324987412501) (lf 7822320286348798918672) (lf 64324987412501) (lf 64324987412501)) (node (lf 999913480043151502) (lf 8855392017465150701620) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507192074417) (lf 882803394304573490) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117110136283269) (lf 1080953531236483100) (lf 7453376403172240179226) (lf 117110136283269)) (node (lf 3959840795) (lf 7379508363183486566428) (lf 3959840795) (lf 3959840795)) (node (lf 1761367) (lf 9298276018015710412876) (lf 1761367) (lf 1761367)) (node (lf 1144050661371592886) (lf 76968364179464) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10551960982613844549658) (lf 837765199141748782) (lf 1098976173398310950) (lf 10551960982613844549658)) (node (lf 499769) (lf 9297996769550045495326) (lf 499769) (lf 499769)) (node (lf 138003676356819) (lf 141296639705100) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243728991) (lf 1044932977064558600) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 12617908397) (lf 963882481382768716) (lf 9224480030123436720196) (lf 12617908397)) (node (lf 99135754527527676485861384) (lf 8043564137036567134252) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876131) (lf 1157533966220705818) (lf 1876131) (lf 1876131)) (node (lf 3522863) (lf 9002677718788222386190) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7526974222789667537028) (lf 954852740864573456) (lf 1107966880112754708) (lf 7526974222789667537028)) (node (lf 9002857885867424759956) (lf 9297870665461944008728) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432137) (lf 9371864823832450269238) (lf 14027432137) (lf 14027432137)) (node (lf 16846315699) (lf 1157536168062566468) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573015638421438472) (lf 981874339568369694) (lf 111055640772644) (lf 10330573015638421438472)) (node (lf 1126004372998078618) (lf 8855355975473992138780) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135804116164807) (lf 9372063002007264231514) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238713) (lf 1098956382188716040) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1319071) (lf 918841538447507508) (lf 1107994367903711270) (lf 1319071)) (node (lf 1515681) (lf 9372080983420424912926) (lf 1515681) (lf 1515681)) (node (lf 8389369947) (lf 693632416597884942) (lf 8389369947) (lf 8389369947)) (node (lf 140204310388927) (lf 1071984262045827080) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 131403519221903) (lf 1144031964036055126) (lf 9224480033421971603530) (lf 131403519221903)) (node (lf 622667) (lf 9371783753541599313964) (lf 622667) (lf 622667)) (node (lf 66527500509225) (lf 10804838436) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424585) (lf 945833992576598030) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 13221666949) (lf 3375473) (lf 9002812826777043746830) (lf 13221666949)) (node (lf 16174686383) (lf 8043483056850111528976) (lf 16174686383) (lf 16174686383)) (node (lf 5167947789) (lf 9298140892434703007788) (lf 5167947789) (lf 5167947789)) (node (lf 8389533773) (lf 141304022384676) (lf 8389533773) (lf 8389533773))) (node (node (lf 26939175854089) (lf 878304192119652376) (lf 945840589646364698) (lf 26939175854089)) (node (lf 3825655833) (lf 6420178592157042720796) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 9298140900131284402234) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 1044946175029739594) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073901723) (lf 954855490918711336) (lf 1107993268392067108) (lf 120409073901723)) (node (lf 16980091053) (lf 8043555122140730982430) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 10804822024) (lf 16711885015) (lf 16711885015)) (node (lf 139105067163835) (lf 1098962979258581000) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 26940786647049) (lf 1135007172595253302) (lf 1126034055449444390) (lf 26940786647049)) (node (lf 125907571875973) (lf 9150422822457658785832) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827031) (lf 88520618442772) (lf 1827031) (lf 1827031)) (node (lf 3375377) (lf 76968364376076) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597722763) (lf 3416479) (lf 9002956941965119864846) (lf 9597722763)) (node (lf 837769598330101922) (lf 7379472327789397770256) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 16040730767) (lf 9150539919346505515054) (lf 16040730767) (lf 16040730767)) (node (lf 16175194287) (lf 127554154201126) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801155093) (lf 774708756574732316) (lf 7305712378589747757082) (lf 46732801155093)) (node (lf 16711622825) (lf 8043537106642709839900) (lf 16711622825) (lf 16711622825)) (node (lf 134704470319301) (lf 9298276015816687157320) (lf 134704470319301) (lf 134704470319301)) (node (lf 69277286588502) (lf 1157562558757945448) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 103914386186381) (lf 918841537910636588) (lf 1126015363751493668) (lf 103914386186381)) (node (lf 12819325087) (lf 9297969747952281223198) (lf 12819325087) (lf 12819325087)) (node (lf 52232909905947) (lf 127554154201096) (lf 52232909905947) (lf 52232909905947)) (node (lf 8389615677) (lf 108856349081608) (lf 8389615677) (lf 8389615677))) (node (node (lf 1417261) (lf 954873083104755784) (lf 9224317890641246437426) (lf 1417261)) (node (lf 57729259987013) (lf 8855419032465845207080) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827025) (lf 1157559254585868308) (lf 1827025) (lf 1827025)) (node (lf 3490077) (lf 1098955282677284876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 95118293049483) (lf 878288798419763216) (lf 909808493555646484) (lf 95118293049483)) (node (lf 64324987297813) (lf 9372080975723843518480) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978770662473870) (lf 9150666023434607001652) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1153054011731804336) (lf 909824992068845618) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 954862087250813060) (lf 756694358199435294) (lf 9076689881661633511450) (lf 954862087250813060)) (node (lf 94905178124558541550665754) (lf 7379535384781250838556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 65427317907527) (lf 9372026969911710318676) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528440295513) (lf 945832893064773640) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12819095707) (lf 954858789453594670) (lf 909834881834975270) (lf 12819095707)) (node (lf 1056825) (lf 8855355976573503766558) (lf 1056825) (lf 1056825)) (node (lf 138003676356763) (lf 1157532865769537548) (lf 138003676356763) (lf 138003676356763)) (node (lf 69826975227999) (lf 945863679390810120) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 103365905588364) (lf 1117004868713644108) (lf 9076743949046417866822) (lf 103365905588364)) (node (lf 128107132035271) (lf 8855247897879028072492) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990851) (lf 1157540563290570778) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 7305604285601620901902) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7527046286980976582788) (lf 1080953530431176720) (lf 7305793440084505690132) (lf 7527046286980976582788)) (node (lf 1499191) (lf 7379508360984463310872) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 9298276005921082507318) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867093) (lf 1157555959272161348) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416393365) (lf 1116982328389730334) (lf 134148203528228) (lf 12416393365)) (node (lf 4094124061) (lf 8043744272225569259548) (lf 4094124061) (lf 4094124061)) (node (lf 16577716439) (lf 9372081028500401651824) (lf 16577716439) (lf 16577716439)) (node (lf 9445854497302812229816) (lf 801722100888010760) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1466531) (lf 981883685752750132) (lf 1071967769371164710) (lf 1466531)) (node (lf 2105505) (lf 7822194198753371848744) (lf 2105505) (lf 2105505)) (node (lf 6241820701) (lf 141296773939214) (lf 6241820701) (lf 6241820701)) (node (lf 9445881518900173848766) (lf 1099009158747635720) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1071961176731410574) (lf 1144034163059310682) (lf 9003083092232709718120) (lf 1071961176731410574)) (node (lf 15772262603) (lf 9150485875051465343020) (lf 15772262603) (lf 15772262603)) (node (lf 65977744687144) (lf 97865192325156) (lf 65977744687144) (lf 65977744687144)) (node (lf 3424597) (lf 1125977980355772430) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 581641) (lf 3482023) (lf 8560172033800502018062) (lf 581641)) (node (lf 11879653521) (lf 6862900443329807499280) (lf 11879653521) (lf 11879653521)) (node (lf 112713566560397) (lf 9372026947921477763116) (lf 112713566560397) (lf 112713566560397)) (node (lf 8322416716) (lf 107762944606246) (lf 8322416716) (lf 8322416716))) (node (node (lf 82209907429036952849072136) (lf 954852741401444376) (lf 1125984577425539098) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 7379409283991684235292) (lf 8120639541) (lf 8120639541)) (node (lf 64327672045651) (lf 9298276008120105762874) (lf 64327672045651) (lf 64327672045651)) (node (lf 134705544077493) (lf 1157560357721391178) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 981886983818403978) (lf 1080956280485314600) (lf 1071965570347876388) (lf 981886983818403978)) (node (lf 4228341815) (lf 9371720695450234617886) (lf 4228341815) (lf 4228341815)) (node (lf 14564368537) (lf 8657354760) (lf 14564368537) (lf 14564368537)) (node (lf 140204578660539) (lf 97859890610184) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 89464347826477860678582280) (lf 900827140340645946) (lf 9076680887656518287410) (lf 89464347826477860678582280)) (node (lf 8412670172896167502018) (lf 7896107275837910876200) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826975) (lf 801729254290505748) (lf 1826975) (lf 1826975)) (node (lf 3490065) (lf 909804095509135372) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13624270987) (lf 3539325) (lf 9076842997451894620174) (lf 13624270987)) (node (lf 1089973376620322978) (lf 9297933711458680799248) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16040845515) (lf 9372026949020989390894) (lf 16040845515) (lf 16040845515)) (node (lf 1974385) (lf 141303216980006) (lf 1974385) (lf 1974385))) (node (node (lf 99516339658901) (lf 837759151358033948) (lf 8781451904489196240922) (lf 99516339658901)) (node (lf 4094124083) (lf 7527046286976412385308) (lf 4094124083) (lf 4094124083)) (node (lf 119311307415701) (lf 9150539935839179931724) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204444672215) (lf 1157562559160598638) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 846764701413228684) (lf 981879287706239020) (lf 1108016358136594468) (lf 846764701413228684)) (node (lf 17114325175) (lf 9371765731446508404766) (lf 17114325175) (lf 17114325175)) (node (lf 50033349713947) (lf 135250735710216) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245757) (lf 130849265991688) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 4094009381) (lf 981894680869027912) (lf 8560181070686570725444) (lf 4094009381)) (node (lf 57729259986953) (lf 9150666016837537234984) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105561) (lf 141297579229210) (lf 2105561) (lf 2105561)) (node (lf 3440927) (lf 9224173754562449391628) (lf 3440927) (lf 3440927)))) (node (node (node (lf 95118293082253) (lf 783715955024183312) (lf 801722100888158228) (lf 95118293082253)) (node (lf 93091568025198314593222676) (lf 6862891440528599253016) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448785) (lf 9372062981116543303732) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 1157559256599134258) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429905049) (lf 878300893987373086) (lf 8781695098869074690074) (lf 14429905049)) (node (lf 105015911276699) (lf 8855274910680699322396) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441748167) (lf 9298239994716249522262) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 1107962482066030600) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12819095695) (lf 1116988376039227438) (lf 1098986069003108390) (lf 12819095695)) (node (lf 1564849) (lf 8855419026968287068190) (lf 1564849) (lf 1564849)) (node (lf 138003407790235) (lf 1157540562351046668) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186634616894) (lf 909835981346619400) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7449485359) (lf 981901277938794580) (lf 9076843028238220197958) (lf 7449485359)) (node (lf 8560262142083443769540) (lf 7527091331768779194412) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443580645) (lf 1157555956453589018) (lf 16443580645) (lf 16443580645)) (node (lf 3522875) (lf 8781343811501069385742) (lf 3522875) (lf 3522875)))) (node (node (node (lf 25840603766799) (lf 734172511369134104) (lf 9002902902068126203924) (lf 25840603766799)) (node (lf 65425170161715) (lf 8855274908481676066840) (lf 65425170161715) (lf 65425170161715)) (node (lf 49483795300435) (lf 8043681238323460374586) (lf 49483795300435) (lf 49483795300435)) (node (lf 68177774944340) (lf 1157536168196784198) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 1269787) (lf 774711505823563816) (lf 909824986230177828) (lf 1269787)) (node (lf 8389107765) (lf 9298140883638609985564) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 141300398063649) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979483) (lf 1071938082556772360) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 3489988645) (lf 1135006073083625524) (lf 1044950569250865190) (lf 3489988645)) (node (lf 1663171) (lf 9297933724652820332584) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 891801246435426318) (lf 1826911) (lf 1826911)) (node (lf 1056889) (lf 7453124193896525578252) (lf 1056889) (lf 1056889))) (node (node (lf 3288719401) (lf 1144046259834699888) (lf 3288719401) (lf 3288719401)) (node (lf 15772377291) (lf 8855355984270085161004) (lf 15772377291) (lf 15772377291)) (node (lf 136905372803241) (lf 108862456250404) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359067) (lf 909805195020779534) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 1335429) (lf 3375457) (lf 1107963581577871374) (lf 1335429)) (node (lf 7583703085) (lf 6346364587667236257808) (lf 7583703085) (lf 7583703085)) (node (lf 5167996997) (lf 9298113870836938735660) (lf 5167996997) (lf 5167996997)) (node (lf 1080992018976014504) (lf 127554154201124) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11745222795) (lf 878296495538143256) (lf 9076897043945958047764) (lf 11745222795)) (node (lf 16577405111) (lf 9298059816646293913624) (lf 16577405111) (lf 16577405111)) (node (lf 133605361361107) (lf 8855355991966666555450) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664576213) (lf 1157555959406379078) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 49480036745243) (lf 878301994170105896) (lf 1107983372787269668) (lf 49480036745243)) (node (lf 12685107373) (lf 6862945487022662680606) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 88520081375240) (lf 8120901717) (lf 8120901717)) (node (lf 69277555056698) (lf 801725399422943240) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 3691372583) (lf 918834390481076278) (lf 1099005860212703270) (lf 3691372583)) (node (lf 5100863557) (lf 7379517376979811090472) (lf 5100863557) (lf 5100863557)) (node (lf 6376054815) (lf 1157552657113350158) (lf 6376054815) (lf 6376054815)) (node (lf 2105585) (lf 6567707499954620760076) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4899086345) (lf 3424633) (lf 9224263827654508593166) (lf 4899086345)) (node (lf 32439284441139) (lf 9297870661063897497616) (lf 32439284441139) (lf 32439284441139)) (node (lf 112713499443340) (lf 9371765740242601426990) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826572574767) (lf 141300532297766) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 936836693155233932) (lf 1116982327987077144) (lf 945840589646381082) (lf 936836693155233932)) (node (lf 12416639145) (lf 8855148809891132719132) (lf 12416639145) (lf 12416639145)) (node (lf 64327135043605) (lf 9298077857433082495048) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 1157559258746617938) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 85835946946058649289785356) (lf 783720904101576748) (lf 1044946171204288548) (lf 85835946946058649289785356)) (node (lf 4228309023) (lf 9371729702649489375262) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 108862456250376) (lf 1794139) (lf 1794139)) (node (lf 9372081034554964132026) (lf 127550328438792) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 127555698294953) (lf 981891933633462330) (lf 9224263847445717893170) (lf 127555698294953)) (node (lf 1630279) (lf 7822338313941447966760) (lf 1630279) (lf 1630279)) (node (lf 778273) (lf 1157536164841340948) (lf 778273) (lf 778273)) (node (lf 3473689) (lf 801717702841647116) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42334217707533) (lf 3473791) (lf 693635709025861652) (lf 42334217707533)) (node (lf 64325524299827) (lf 7379535378184181071888) (lf 64325524299827) (lf 64325524299827)) (node (lf 16040648847) (lf 8043618184630142189620) (lf 16040648847) (lf 16040648847)) (node (lf 7584161841) (lf 141303753916454) (lf 7584161841) (lf 7584161841))) (node (node (lf 99516339626117) (lf 954870333855924252) (lf 7748515301152875118618) (lf 99516339626117)) (node (lf 4228341787) (lf 6862972507520915324956) (lf 4228341787) (lf 4228341787)) (node (lf 1098997070630109332) (lf 9150666036628746534988) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1144050661371822294) (lf 666609712007053320) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 52231030431771) (lf 1144021519279570988) (lf 945853783786012710) (lf 52231030431771)) (node (lf 516153) (lf 8043618172535514284062) (lf 516153) (lf 516153)) (node (lf 104576584825608357357961242) (lf 1157506477490077708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468896956) (lf 891810587452260360) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 33538124849165) (lf 1144024269602144328) (lf 9224317900536851087428) (lf 33538124849165)) (node (lf 99135754527527676485877828) (lf 9372080988917983051816) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925349) (lf 882794047985975322) (lf 1925349) (lf 1925349)) (node (lf 3522857) (lf 666610812726706190) (lf 3522857) (lf 3522857)))) (node (node (node (lf 112711552835717) (lf 900827137522073616) (lf 1044916484390043668) (lf 112711552835717)) (node (lf 134702859460757) (lf 8043492068447412797464) (lf 134702859460757) (lf 134702859460757)) (node (lf 1712329) (lf 9371846809433940754486) (lf 1712329) (lf 1712329)) (node (lf 16577880275) (lf 891820487016497220) (lf 16577880275) (lf 16577880275))) (node (node (lf 117659959279768) (lf 918823944785068062) (lf 97859890626596) (lf 117659959279768)) (node (lf 9224227824150620029082) (lf 8043681221830785957916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122609976631495) (lf 9298239996915272777818) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775456441) (lf 891790796242665480) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270365) (lf 900818892459933748) (lf 1044943972181000230) (lf 270365)) (node (lf 1548449) (lf 9298239963929923944478) (lf 1548449) (lf 1548449)) (node (lf 1126020317460381850) (lf 1157562552583929868) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 140204578824415) (lf 1044946171204288520) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 7449600047) (lf 1080981569252753494) (lf 9076843030437243453514) (lf 7449600047)) (node (lf 1044953874766045380) (lf 8043618180232095678508) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 66528037642313) (lf 1125988427864424474) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506497) (lf 882783596853886990) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 106663500660868) (lf 3490145) (lf 7748434229762512535566) (lf 106663500660868)) (node (lf 11879702701) (lf 6346382602065745772560) (lf 11879702701) (lf 11879702701)) (node (lf 44535388872717) (lf 9298122878036193493036) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 141303619682340) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 819744752580083736) (lf 882790193923653658) (lf 9346855575561)) (node (lf 1515577) (lf 9372080980121890029592) (lf 1515577) (lf 1515577)) (node (lf 1089988771796639938) (lf 8043744288718243676218) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 139104933028021) (lf 1157562556476244038) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 102814874558603) (lf 900827139132686376) (lf 945863679390810148) (lf 102814874558603)) (node (lf 12685058205) (lf 6862963501421172195358) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 88520618311688) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140459) (lf 945840589646282760) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 22542605918217) (lf 981891933365026870) (lf 1108016358136594470) (lf 22542605918217)) (node (lf 125907840344261) (lf 7379535391378320605224) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827035) (lf 1157560353694859278) (lf 1827035) (lf 1827035)) (node (lf 3514795) (lf 693631310979350540) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 9224281842053018107918) (lf 40133852274697)) (node (lf 102816619602099) (lf 6420241635954756255760) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027415695) (lf 8855337970971087274030) (lf 14027415695) (lf 14027415695)) (node (lf 140203907735787) (lf 115459526115366) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220629) (lf 878288799225069596) (lf 1107970178647638042) (lf 1220629)) (node (lf 12416622745) (lf 6346436651858344083484) (lf 12416622745) (lf 12416622745)) (node (lf 119311307530437) (lf 9150566955237920948296) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511223) (lf 1157559260223012968) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736230924) (lf 900814494413422636) (lf 1044950569250865188) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 8043591150937750011934) (lf 8523341855) (lf 8523341855)) (node (lf 51133398212635) (lf 115459526115336) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615733) (lf 137447141048328) (lf 8389615733) (lf 8389615733))) (node (node (lf 376876) (lf 1144016570873266234) (lf 8560235103986494619698) (lf 376876)) (node (lf 117661167575234) (lf 8043735271623384268840) (lf 117661167575234) (lf 117661167575234)) (node (lf 729121) (lf 1071945231933227028) (lf 729121) (lf 729121)) (node (lf 3391773) (lf 945832893064986636) (lf 3391773) (lf 3391773)))) (node (node (node (lf 41784394874893) (lf 878285499884830736) (lf 801722100888141844) (lf 41784394874893)) (node (lf 31339638464533) (lf 8043681215233716191248) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071971074081079438) (lf 9298113875234985246772) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507191877809) (lf 1157532868319674418) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810733705035423876) (lf 1116982328255512604) (lf 7748524308352129875994) (lf 810733705035423876)) (node (lf 8254873651) (lf 8043591149838238384156) (lf 8254873651) (lf 8254873651)) (node (lf 65426915254355) (lf 9372081008709192351820) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144050111280234678) (lf 801717702841434120) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 86441664369572614550798350) (lf 900815593925050414) (lf 1107983372787269670) (lf 86441664369572614550798350)) (node (lf 499761) (lf 9371783745845017919518) (lf 499761) (lf 499761)) (node (lf 122610245066907) (lf 88520081588236) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827243728959) (lf 1098976173398310920) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 11812577420) (lf 981896879892283468) (lf 7748542346939895201862) (lf 11812577420)) (node (lf 114912455614661) (lf 8855220876281263800364) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990891) (lf 909815645750247450) (lf 1990891) (lf 1990891)) (node (lf 3375413) (lf 693632410356760590) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7527046280383705464964) (lf 954870333050617872) (lf 1125981278890672148) (lf 7527046280383705464964)) (node (lf 1098979476296319124) (lf 7822176175558769311768) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16174948557) (lf 9371900852629469298742) (lf 16174948557) (lf 16174948557)) (node (lf 16309182643) (lf 1157540566109143108) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330573028833030774804) (lf 981891931754414110) (lf 115454224154660) (lf 10330573028833030774804)) (node (lf 1548349) (lf 9298077833243826683932) (lf 1548349) (lf 1548349)) (node (lf 14430134471) (lf 9372081016405773746266) (lf 14430134471) (lf 14430134471)) (node (lf 136905641107641) (lf 693635708220506120) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319069) (lf 954862087988478004) (lf 1126008766681628710) (lf 1319069)) (node (lf 2105529) (lf 6862963506918730334248) (lf 2105529) (lf 2105529)) (node (lf 6241869853) (lf 88520215789582) (lf 6241869853) (lf 6241869853)) (node (lf 9445881521099734106334) (lf 1099005860212703240) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 104465417232526) (lf 1080983768276009050) (lf 8781695129655400267858) (lf 104465417232526)) (node (lf 6040420427) (lf 7527172396562072010796) (lf 6040420427) (lf 6040420427)) (node (lf 65978214719560) (lf 8657354788) (lf 65978214719560) (lf 65978214719560)) (node (lf 3457353) (lf 1044913185855143950) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 107762072780933) (lf 3408241) (lf 7305793436785970806798) (lf 107762072780933)) (node (lf 11879686313) (lf 9371648630159615164432) (lf 11879686313) (lf 11879686313)) (node (lf 6241755149) (lf 9371927868729675431980) (lf 6241755149) (lf 6241755149)) (node (lf 8389533741) (lf 97859890626593) (lf 8389533741) (lf 8389533741))) (node (node (lf 44531361898505) (lf 900809545872900120) (lf 1044919782924910618) (lf 44531361898505)) (node (lf 8120639543) (lf 6641539521041959993372) (lf 8120639543) (lf 8120639543)) (node (lf 48933972369477) (lf 9371927876426256826426) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664461525) (lf 1157552661139882058) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 837756402579759242) (lf 954870334661230632) (lf 909835981346619428) (lf 837756402579759242)) (node (lf 16980091037) (lf 8855211861385427648542) (lf 16980091037) (lf 16980091037)) (node (lf 14564384921) (lf 17247272968) (lf 14564384921) (lf 14564384921)) (node (lf 139105067032763) (lf 1107970178647539720) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 57727649128485) (lf 1144014371850010678) (lf 7305793456577180106802) (lf 57727649128485)) (node (lf 125908377247941) (lf 9297996775047603634216) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587351) (lf 81366410862612) (lf 17114587351) (lf 17114587351)) (node (lf 3408145) (lf 801717702841630732) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10403029131) (lf 3441021) (lf 9224317870850037137422) (lf 10403029131)) (node (lf 8929061901273753084066) (lf 7527046280379342618640) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14966939847) (lf 9371900848231422787630) (lf 14966939847) (lf 14966939847)) (node (lf 17114718443) (lf 141302814277670) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801187861) (lf 783715955829489692) (lf 7453286331179692605466) (lf 46732801187861)) (node (lf 16711622809) (lf 6420241642551826022428) (lf 16711622809) (lf 16711622809)) (node (lf 117112149942421) (lf 9372062992111659581512) (lf 117112149942421) (lf 117112149942421)) (node (lf 69277286588470) (lf 1157559260625666158) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 6936696433977169445004) (lf 954857689941966892) (lf 1071984262045827108) (lf 6936696433977169445004)) (node (lf 17114325179) (lf 6863008537417445982238) (lf 17114325179) (lf 17114325179)) (node (lf 52232909840411) (lf 141302814277640) (lf 52232909840411) (lf 52232909840411)) (node (lf 8389566557) (lf 111055640772616) (lf 8389566557) (lf 8389566557))) (node (node (lf 3288703013) (lf 954873085252239432) (lf 9003056040948131495986) (lf 3288703013)) (node (lf 40136939708425) (lf 9150566937645734903848) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105567) (lf 1157560354097512468) (lf 2105567) (lf 2105567)) (node (lf 3522845) (lf 1107962482066243596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 112710479093899) (lf 756694357259911184) (lf 945837291111481364) (lf 112710479093899)) (node (lf 93089501971846011145191444) (lf 5829873772398985314328) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 9298239976024551850036) (lf 1712209) (lf 1712209)) (node (lf 1153054011731607728) (lf 1157540564901183538) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 954862087519248516) (lf 774708756708950046) (lf 9224263834251578359834) (lf 954862087519248516)) (node (lf 103916399648923) (lf 7527109337371195686940) (lf 103916399648923) (lf 103916399648923)) (node (lf 12617996333166656897094) (lf 9372081013107238862932) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 66528440295481) (lf 1044912086343319560) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14966579355) (lf 963865988708352046) (lf 945863679390810150) (lf 14966579355)) (node (lf 96718788214909369626001440) (lf 9298077834343338311710) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003407855819) (lf 891801246301208588) (lf 138003407855819) (lf 138003407855819)) (node (lf 69826975227967) (lf 1044942872669356040) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1433647) (lf 1135019267223158860) (lf 9224317901636362715206) (lf 1433647)) (node (lf 128107668906183) (lf 9150395803058917769260) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990819) (lf 1044923634571608090) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 7453178238191565750286) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1171471) (lf 1116982327450206224) (lf 8560172037099036901396) (lf 1171471)) (node (lf 31339772796967) (lf 9371765728147973521432) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948497) (lf 9372062982216054931510) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867061) (lf 1157559257807093828) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14563877013) (lf 1134996726899245086) (lf 135247849373732) (lf 14563877013)) (node (lf 8389107771) (lf 8855401011470265925660) (lf 8389107771) (lf 8389107771)) (node (lf 16577650887) (lf 9372081032898448162936) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302006923448) (lf 882786895388639240) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 29140078370853) (lf 981891933230809140) (lf 1098989367538040870) (lf 29140078370853)) (node (lf 9445588753034933305504) (lf 8043555127638289121320) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369933) (lf 801729253887852558) (lf 8389369933) (lf 8389369933)) (node (lf 2105473) (lf 639588115316588556) (lf 2105473) (lf 2105473))) (node (node (lf 130854635823246) (lf 1117024659922944112) (lf 9224480053213180903534) (lf 130854635823246)) (node (lf 13758980235) (lf 9298059827641410191404) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803301) (lf 141299189956644) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359063) (lf 801718802353274894) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 319503) (lf 3506545) (lf 8781532962685419290638) (lf 319503)) (node (lf 16174686377) (lf 7379409277394614468624) (lf 16174686377) (lf 16174686377)) (node (lf 114912724033677) (lf 9298276000423524368428) (lf 114912724033677) (lf 114912724033677)) (node (lf 8322416684) (lf 141300398063654) (lf 8322416684) (lf 8322416684))) (node (node (lf 82209907429036952849055752) (lf 954870333587488792) (lf 801725399423041562) (lf 82209907429036952849055752)) (node (lf 3825541145) (lf 7526983236581629083676) (lf 3825541145) (lf 3825541145)) (node (lf 64327135158341) (lf 9372062984415078187066) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513108) (lf 1157562556744679498) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 981886983952621706) (lf 1116985077504344104) (lf 1098987168514752548) (lf 981886983952621706)) (node (lf 4228341807) (lf 6862972508620426952734) (lf 4228341807) (lf 4228341807)) (node (lf 16711885001) (lf 17247289352) (lf 16711885001) (lf 16711885001)) (node (lf 138004481663163) (lf 107756703219720) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 12349472937) (lf 918836589504331834) (lf 7453376416366379712562) (lf 12349472937)) (node (lf 7822338331541218279556) (lf 8043681228427855724584) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587295) (lf 882794047583322132) (lf 17114587295) (lf 17114587295)) (node (lf 3522833) (lf 945832893064970252) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13624369291) (lf 3359103) (lf 9076870019049658892302) (lf 13624369291)) (node (lf 1482805) (lf 9371720687753653223440) (lf 1482805) (lf 1482805)) (node (lf 14966939791) (lf 9298276001523035996206) (lf 14966939791) (lf 14966939791)) (node (lf 7584211049) (lf 134148203528225) (lf 7584211049) (lf 7584211049))) (node (node (lf 117108525703317) (lf 878304192388087836) (lf 9002812833374113513498) (lf 117108525703317)) (node (lf 4094124059) (lf 8043555121041219354652) (lf 4094124059) (lf 4094124059)) (node (lf 134704738771093) (lf 9298113888429124780108) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204444672183) (lf 1157560360539963508) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 846764701413179532) (lf 1080958479508570156) (lf 1126034055449444388) (lf 846764701413179532)) (node (lf 12819226783) (lf 7379535385880762466334) (lf 12819226783) (lf 12819226783)) (node (lf 67626072694811) (lf 141303753916424) (lf 67626072694811) (lf 67626072694811)) (node (lf 140754468946164) (lf 134148203528200) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 3020201997) (lf 1080973872671359048) (lf 8781541999571487998020) (lf 3020201997)) (node (lf 44535120437257) (lf 9298239969427482083368) (lf 44535120437257) (lf 44535120437257)) (node (lf 1777825) (lf 84664945745946) (lf 1777825) (lf 1777825)) (node (lf 3473695) (lf 8560181039900245147660) (lf 3473695) (lf 3473695)))) (node (node (node (lf 112710479126669) (lf 810737552788455440) (lf 882786895388786708) (lf 112710479126669)) (node (lf 101716973740181) (lf 7379400274593406222360) (lf 101716973740181) (lf 101716973740181)) (node (lf 7583965257) (lf 9372080995515052818484) (lf 7583965257) (lf 7583965257)) (node (lf 16846332147) (lf 1157560356110778418) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429905055) (lf 819744752982736926) (lf 9003056027753991962650) (lf 14429905055)) (node (lf 138001528610971) (lf 9150422815860589019164) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384979) (lf 9372026971011221946454) (lf 14564384979) (lf 14564384979)) (node (lf 136905775554793) (lf 666610811518697480) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14966579343) (lf 1135002774548742190) (lf 1107993268392067110) (lf 14966579343)) (node (lf 1564833) (lf 9150566932148176764958) (lf 1564833) (lf 1564833)) (node (lf 1126021967331868874) (lf 1157552656979132428) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 115457138711704186097745982) (lf 1044943972181000200) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 4228243495) (lf 1080980469741125716) (lf 9076870049835984470086) (lf 4228243495)) (node (lf 972891882211819716) (lf 9297978762848117375020) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15638241477) (lf 1098966830100152346) (lf 15638241477) (lf 15638241477)) (node (lf 3375425) (lf 9076491716680959082510) (lf 3375425) (lf 3375425)))) (node (node (node (lf 3154370575) (lf 734173610880778264) (lf 7748542319452104507412) (lf 3154370575)) (node (lf 65424633258023) (lf 7527172385566955733016) (lf 65424633258023) (lf 65424633258023)) (node (lf 5772050515) (lf 8855337977568157040698) (lf 5772050515) (lf 5772050515)) (node (lf 68177774944308) (lf 945864784204152902) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 32437673631771) (lf 783718705078321192) (lf 945853783786012708) (lf 32437673631771)) (node (lf 4094009373) (lf 9371927859933582409756) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 141300800765985) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979451) (lf 1098959680723648520) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 3490021413) (lf 1144013272338382900) (lf 1071972167417741350) (lf 3490021413)) (node (lf 1728707) (lf 7379481348182792060968) (lf 1728707) (lf 1728707)) (node (lf 6376087639) (lf 1157533965415399438) (lf 6376087639) (lf 6376087639)) (node (lf 1056881) (lf 8559928838321111941132) (lf 1056881) (lf 1056881))) (node (node (lf 3288719377) (lf 1135043456478969976) (lf 3288719377) (lf 3288719377)) (node (lf 14698504331) (lf 9150503889449974857772) (lf 14698504331) (lf 14698504331)) (node (lf 132506789159081) (lf 111061479538724) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391835) (lf 945833992576614414) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 1597573) (lf 3408225) (lf 1125977980355788814) (lf 1597573)) (node (lf 3288670225) (lf 6420151563962208682000) (lf 3288670225) (lf 3288670225)) (node (lf 42336231399437) (lf 9371900847131911159852) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020815994978472) (lf 141302814277668) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 11745353871) (lf 783715955561054232) (lf 9224470996535902896148) (lf 11745353871)) (node (lf 16577388723) (lf 9371846792941266337816) (lf 16577388723) (lf 16577388723)) (node (lf 133605361377491) (lf 9298077849736501100602) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576181) (lf 1157559257941311558) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 49481915809819) (lf 837761900606865448) (lf 1125997771565187108) (lf 49481915809819)) (node (lf 12685107357) (lf 7379454321087469649950) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 76974471086088) (lf 5973385241) (lf 5973385241)) (node (lf 68177976049722) (lf 882790193923571720) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 29689901285415) (lf 954863187500105782) (lf 1108013059601661990) (lf 29689901285415)) (node (lf 5637734469) (lf 8855256902879259574312) (lf 5637734469) (lf 5637734469)) (node (lf 8523603999) (lf 1157555955648282638) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 7305577262904345001996) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4899151881) (lf 3449251) (lf 7748542316153569624078) (lf 4899151881)) (node (lf 3624304691) (lf 9371657637358869921808) (lf 3624304691) (lf 3624304691)) (node (lf 114362968211596) (lf 8043618181331607306286) (lf 114362968211596) (lf 114362968211596)) (node (lf 8456634479) (lf 111061479538726) (lf 8456634479) (lf 8456634479))) (node (node (lf 7674638256168252850316) (lf 1134996726496591896) (lf 1044919782924927002) (lf 7674638256168252850316)) (node (lf 12416639129) (lf 9150296715071022415900) (lf 12416639129) (lf 12416639129)) (node (lf 102762089264516544363790356) (lf 8855401035659521736776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040562678857908) (lf 1157560358258262098) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 85837127537679366701088780) (lf 810742501865848876) (lf 1071967769371164708) (lf 85837127537679366701088780)) (node (lf 8523341879) (lf 6862999530218191224862) (lf 8523341879) (lf 8523341879)) (node (lf 51133398278219) (lf 141300532297736) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 130849265975304) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 127555698294953) (lf 1080966176089964602) (lf 7748542335944778924082) (lf 127555698294953)) (node (lf 5839069255) (lf 8043699242826365239336) (lf 5839069255) (lf 5839069255)) (node (lf 761945) (lf 945844442366623764) (lf 761945) (lf 761945)) (node (lf 3490073) (lf 882782497342275596) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42334217805837) (lf 3506559) (lf 6567734525950431543316) (lf 42334217805837)) (node (lf 29140480991253) (lf 8043618164838932889616) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040845455) (lf 8855274923874838855732) (lf 16040845455) (lf 16040845455)) (node (lf 111225898279995991730552880) (lf 137449758998566) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117108525670533) (lf 981874339434151964) (lf 9076680874462378754074) (lf 117108525670533)) (node (lf 8254906427) (lf 8043564128240474112028) (lf 8254906427) (lf 8254906427)) (node (lf 1098995421161226388) (lf 9298239989218691383372) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1144050661371822262) (lf 693631310173929480) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10551816850933027127310) (lf 810743601377476654) (lf 1044932977064558630) (lf 10551816850933027127310)) (node (lf 516145) (lf 8855274911780210950174) (lf 516145) (lf 516145)) (node (lf 104576584825608357357895706) (lf 725164211797442572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089087) (lf 909824986230177800) (lf 2089087) (lf 2089087))) (node (node (lf 3020201997) (lf 954875282128011340) (lf 8781695121958818873412) (lf 3020201997)) (node (lf 99135164195684672269221896) (lf 6862972516317008347180) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990885) (lf 1157532866709061658) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 6567707501054132387854) (lf 3359023) (lf 3359023)))) (node (node (node (lf 112711552966797) (lf 918823943845543952) (lf 1071938082556919828) (lf 112711552966797)) (node (lf 846777897163571348) (lf 8855148807692109463576) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1974481) (lf 8855355989767643299894) (lf 1974481) (lf 1974481)) (node (lf 16577880243) (lf 1157533969039278148) (lf 16577880243) (lf 16577880243))) (node (node (lf 14362787998) (lf 954852741804097566) (lf 107756703236132) (lf 14362787998)) (node (lf 1126004373065261210) (lf 7822338307344378200092) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804653068499) (lf 9372026973210245202010) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775325369) (lf 909805195020582920) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 270361) (lf 900827139937992756) (lf 1071965570347876390) (lf 270361)) (node (lf 2105533) (lf 9372026940224896368670) (lf 2105533) (lf 2105533)) (node (lf 6241869909) (lf 725160913396727822) (lf 6241869909) (lf 6241869909)) (node (lf 140204578824383) (lf 1126010965704917000) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 7449468943) (lf 1117010366271782998) (lf 9076870052035007725642) (lf 7449468943)) (node (lf 1663051) (lf 8855274919476792344620) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 1157562553523453978) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522881) (lf 891790796242845710) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 10000375941) (lf 3514795) (lf 8560090969007209201678) (lf 10000375941)) (node (lf 11879702697) (lf 6862891436130552741904) (lf 11879702697) (lf 11879702697)) (node (lf 6241755205) (lf 8855419034664868462636) (lf 6241755205) (lf 6241755205)) (node (lf 16846250187) (lf 141303753916452) (lf 16846250187) (lf 16846250187))) (node (node (lf 26939175854093) (lf 878301993096364056) (lf 891797393312612378) (lf 26939175854093)) (node (lf 3825655861) (lf 6198817663272125448220) (lf 3825655861) (lf 3825655861)) (node (lf 1089990970819895490) (lf 8855419042361449857082) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 136905641205973) (lf 945866983227408458) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 120407060603019) (lf 918826693899681832) (lf 1044942872669356068) (lf 120407060603019)) (node (lf 16980091061) (lf 7379472335485979164702) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 141297176444936) (lf 14564384981) (lf 14564384981)) (node (lf 140204713140443) (lf 1044919782924828680) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 57727112241189) (lf 1080963977066709046) (lf 1126030756914511910) (lf 57727112241189)) (node (lf 125908377215173) (lf 8043618178033072422952) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587355) (lf 1157562552718147598) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 6567734521552385032204) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 8560235084195285319694) (lf 40134926016521)) (node (lf 133602945179827) (lf 6641602564839673528336) (lf 133602945179827) (lf 133602945179827)) (node (lf 16040730823) (lf 9150485876150976970798) (lf 16040730823) (lf 16040730823)) (node (lf 17114734831) (lf 141301337702438) (lf 17114734831) (lf 17114734831))) (node (node (lf 29139004497941) (lf 756694358065217564) (lf 1125984577425555482) (lf 29139004497941)) (node (lf 16711622837) (lf 6862945485923151052828) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771155) (lf 9298239987019668127816) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528440148023) (lf 1157560359734657128) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 86322065875085) (lf 900827139401121836) (lf 1071972167417741348) (lf 86322065875085)) (node (lf 12819325111) (lf 8855247890182446678046) (lf 12819325111) (lf 12819325111)) (node (lf 67626206978075) (lf 141301337702408) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732084797) (lf 97859890626568) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 475180) (lf 918844286085726280) (lf 8781596032871411892274) (lf 475180)) (node (lf 1646665) (lf 8855401018067335692328) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 1157555956050935828) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440925) (lf 1044912086343532556) (lf 3440925) (lf 3440925)))) (node (node (node (lf 95117487743115) (lf 734172510832263184) (lf 882786895388770324) (lf 95117487743115)) (node (lf 64325255864357) (lf 9371846788543219826704) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978771065159822) (lf 9150548929844295155764) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132506789224625) (lf 891810593559330866) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 954848893111279748) (lf 1134996726765027356) (lf 8560181047596826542106) (lf 954848893111279748)) (node (lf 67623924949019) (lf 6863008536317934354460) (lf 67623924949019) (lf 67623924949019)) (node (lf 65427317907539) (lf 9150666041026793046100) (lf 65427317907539) (lf 65427317907539)) (node (lf 2039929) (lf 891789696731021320) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613844549646) (lf 900827139535339566) (lf 1125997771565187110) (lf 10551960982613844549646)) (node (lf 499745) (lf 8043681222930297585694) (lf 499745) (lf 499745)) (node (lf 138003676356811) (lf 801729253753634828) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827243663455) (lf 1125997771565187080) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 103365905588364) (lf 981896882039767116) (lf 9224281872839343685702) (lf 103365905588364)) (node (lf 119310502125765) (lf 9150368781461153497132) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925315) (lf 1157536165243994138) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 693632410490978318) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7527046286980976582794) (lf 963859940119330832) (lf 7748434233061047418900) (lf 7527046286980976582794)) (node (lf 1098981675319574676) (lf 7527046284777389129752) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14027432081) (lf 9150666024534118629430) (lf 14027432081) (lf 14027432081)) (node (lf 9224480056519836713138) (lf 1044942876494856260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028833030774792) (lf 1080953531370700830) (lf 127550328455204) (lf 10330573028833030774792)) (node (lf 4094124085) (lf 8043735265026314502172) (lf 4094124085) (lf 4094124085)) (node (lf 16577650899) (lf 9298276037806919712880) (lf 16577650899) (lf 16577650899)) (node (lf 9445854497302812360920) (lf 81366276538376) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319065) (lf 954870335466537012) (lf 945866977925742630) (lf 1319065)) (node (lf 1450145) (lf 7379472340983537303592) (lf 1450145) (lf 1450145)) (node (lf 6241820749) (lf 141296773922830) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099733975230) (lf 1108013059601661960) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 130854635831471) (lf 1117012565295038554) (lf 9003056058540317540434) (lf 130854635831471)) (node (lf 737355) (lf 7896107278036934131756) (lf 737355) (lf 737355)) (node (lf 65978214719528) (lf 17247289380) (lf 65978214719528) (lf 65978214719528)) (node (lf 3539273) (lf 1071934784022020110) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 122889) (lf 3441009) (lf 7453367389375915655182) (lf 122889)) (node (lf 11879686289) (lf 6198817656675055681552) (lf 11879686289) (lf 11879686289)) (node (lf 114912724082885) (lf 9150666019036560490540) (lf 114912724082885) (lf 114912724082885)) (node (lf 7583932461) (lf 141299189956646) (lf 7583932461) (lf 7583932461))) (node (node (lf 82209907356971112272592904) (lf 900827138058944536) (lf 1071941381091786778) (lf 82209907356971112272592904)) (node (lf 3825639465) (lf 6715326497336932417564) (lf 3825639465) (lf 3825639465)) (node (lf 48933972369429) (lf 9298239979323086733370) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664461493) (lf 1157555959674814538) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 981871590655615114) (lf 963862690173468712) (lf 945864778902454308) (lf 981871590655615114)) (node (lf 9298010295745849426076) (lf 9150359766565317345310) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564368585) (lf 2550407176) (lf 14564368585) (lf 14564368585)) (node (lf 140204578791643) (lf 1125984577425457160) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 57727112224777) (lf 1144021519950659638) (lf 8560172053591711318066) (lf 57727112224777)) (node (lf 117111747289221) (lf 9371783751342576058408) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038111) (lf 88520618459156) (lf 14967038111) (lf 14967038111)) (node (lf 3440913) (lf 882782497342259212) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13624254603) (lf 3473789) (lf 8781695092272004923406) (lf 13624254603)) (node (lf 1089971177462849698) (lf 7822194185559232315408) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 16040681671) (lf 9150666020136072118318) (lf 16040681671) (lf 16040681671)) (node (lf 17114718383) (lf 130849265991713) (lf 17114718383) (lf 17114718383))) (node (node (lf 46182978224149) (lf 810737553593761820) (lf 7748434236359582302234) (lf 46182978224149)) (node (lf 9150418326558640242840) (lf 6862963500321660567580) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 134704470319253) (lf 9372081006510169096264) (lf 134704470319253) (lf 134704470319253)) (node (lf 65978684325942) (lf 1157560360137310318) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 720662262378037388) (lf 954870334929666092) (lf 1099005860212703268) (lf 720662262378037388)) (node (lf 12819292335) (lf 8043600158137004769310) (lf 12819292335) (lf 12819292335)) (node (lf 67626341195803) (lf 141303216979976) (lf 67626341195803) (lf 67626341195803)) (node (lf 8389566525) (lf 115454224154632) (lf 8389566525) (lf 8389566525))) (node (node (lf 3288702989) (lf 963880282359513160) (lf 9076843017243103920178) (lf 3288702989)) (node (lf 57730333745223) (lf 9298140890235679752232) (lf 57730333745223) (lf 57730333745223)) (node (lf 1826977) (lf 1157562553120800788) (lf 1826977) (lf 1826977)) (node (lf 3359007) (lf 1125976880844161036) (lf 3359007) (lf 3359007)))) (node (node (node (lf 112711552835723) (lf 878294295977984016) (lf 1044916484390027284) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 6198808653873847435288) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 9372026952319524274228) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464106941382832) (lf 1157552659529269298) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282224793) (lf 783715955963707422) (lf 8781596019677272358938) (lf 12282224793)) (node (lf 138001394393267) (lf 7822257242551085383708) (lf 138001394393267) (lf 138001394393267)) (node (lf 12618104422856315822162) (lf 8855419057754612645974) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 113643749955258445950812216) (lf 1071933684510195720) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 105014032031887) (lf 981880387217866798) (lf 1044942872669356070) (lf 105014032031887)) (node (lf 1564861) (lf 8043735266125826129950) (lf 1564861) (lf 1564861)) (node (lf 120410684874907) (lf 909815644810723340) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138711704186634747998) (lf 1071964470836232200) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 3288719399) (lf 1144026466477916236) (lf 8781695123058330501190) (lf 3288719399)) (node (lf 128107132035269) (lf 9297969755648862617644) (lf 128107132035269) (lf 128107132035269)) (node (lf 1597603) (lf 1157552657918656538) (lf 1597603) (lf 1597603)) (node (lf 3359035) (lf 7748326143371455447054) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2080514063) (lf 1134996725959720976) (lf 8781532965983954173972) (lf 2080514063)) (node (lf 65424767508531) (lf 7379535382582227583000) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728595) (lf 9372080996614564446262) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 1157560357318737988) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14564139161) (lf 1135014319085289502) (lf 137447141064740) (lf 14564139161)) (node (lf 4094074925) (lf 8855419025868775440412) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571270) (lf 88520619204628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854496202495295672) (lf 945837291111350280) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 28590255439909) (lf 1080962877555081268) (lf 1107996566926999590) (lf 28590255439909)) (node (lf 1614019) (lf 8855211866882985787432) (lf 1614019) (lf 1614019)) (node (lf 6241755165) (lf 1157522970298957838) (lf 6241755165) (lf 6241755165)) (node (lf 1056895) (lf 639588115450806284) (lf 1056895) (lf 1056895))) (node (node (lf 1450033) (lf 1135039058432458864) (lf 9224480056511715786868) (lf 1450033)) (node (lf 129207314784459) (lf 7896125292435443646508) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835899593) (lf 107762944606244) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408215) (lf 882783596853903374) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 581647) (lf 3539313) (lf 9002893891570336563214) (lf 581647)) (node (lf 16174686353) (lf 8043492064049366286352) (lf 16174686353) (lf 16174686353)) (node (lf 114362968260804) (lf 9372062976718496792620) (lf 114362968260804) (lf 114362968260804)) (node (lf 7516815404) (lf 108856349081633) (lf 7516815404) (lf 7516815404))) (node (node (lf 97316511015053) (lf 963859940656201752) (lf 882790193923670042) (lf 97316511015053)) (node (lf 8120639529) (lf 7822131141761518780444) (lf 8120639529) (lf 8120639529)) (node (lf 46734814781461) (lf 9372080998813587701818) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513076) (lf 1157552661676752978) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1286173) (lf 1134999476013858856) (lf 1107994367903711268) (lf 1286173)) (node (lf 4228341791) (lf 8043564129339985739806) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 97867339808776) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034555501134042) (lf 108856349065224) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 127555698294953) (lf 954865386523361338) (lf 7748524321546269409330) (lf 127555698294953)) (node (lf 8412634141899923931268) (lf 8855337967672552390696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 778333) (lf 1157532866306408468) (lf 778333) (lf 778333)) (node (lf 3375385) (lf 1044912086343516172) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1155085) (lf 3383707) (lf 9224443971639603740686) (lf 1155085)) (node (lf 31339638579237) (lf 7379481334988652527632) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040681615) (lf 9372062977818008420398) (lf 16040681615) (lf 16040681615)) (node (lf 7584211025) (lf 134151224066086) (lf 7584211025) (lf 7584211025))) (node (node (lf 99516071190661) (lf 900809546141335580) (lf 9076599809669085937690) (lf 99516071190661)) (node (lf 8254890043) (lf 8855211860285916020764) (lf 8254890043) (lf 8254890043)) (node (lf 134704470204565) (lf 8855401037858544992332) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775308983) (lf 1157562559563251828) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1302559) (lf 1116987276527599660) (lf 882803388063301670) (lf 1302559)) (node (lf 17114325167) (lf 7527109338470707314718) (lf 17114325167) (lf 17114325167)) (node (lf 67626072629275) (lf 137449758998536) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153060609606975676) (lf 135247849373704) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 368677) (lf 1117002669690388552) (lf 7748542345840383574084) (lf 368677)) (node (lf 48933166948361) (lf 9372026945722454507560) (lf 48933166948361) (lf 48933166948361)) (node (lf 2105553) (lf 88521021112346) (lf 2105553) (lf 2105553)) (node (lf 3490079) (lf 9002902897670079692812) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112711552868493) (lf 819744752043212816) (lf 891794094777745428) (lf 112711552868493)) (node (lf 103915996995733) (lf 8043483061248158040088) (lf 103915996995733) (lf 103915996995733)) (node (lf 5436416017) (lf 8043618185729653817398) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 1157562555134066738) (lf 16443662547) (lf 16443662547))) (node (node (lf 12215107736) (lf 837759151492251678) (lf 9224416956638909235226) (lf 12215107736)) (node (lf 138001260109979) (lf 9297996768450533867548) (lf 138001260109979) (lf 138001260109979)) (node (lf 135804250415303) (lf 9298276023513268551766) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554777) (lf 78067741605896) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8191210140627843104910) (lf 1144009973803499566) (lf 1126007667169984550) (lf 8191210140627843104910)) (node (lf 2105535) (lf 9298140884738121613342) (lf 2105535) (lf 2105535)) (node (lf 999919527894007962) (lf 1157555955514064908) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 115457138711701987074490430) (lf 1071965570347876360) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 3154436111) (lf 1117009266760155220) (lf 9224480031222948347974) (lf 3154436111)) (node (lf 1044949476249747652) (lf 9371765739143089799212) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443547845) (lf 1157559254988521498) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 9224065669270903930894) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10671497359) (lf 756694357796782104) (lf 9002956945263654748180) (lf 10671497359)) (node (lf 11437260579666835947558) (lf 7822320290746845429784) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 6040485971) (lf 9150485882748046737466) (lf 6040485971) (lf 6040485971)) (node (lf 65978550091828) (lf 1157540566243360838) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 50029859676187) (lf 810740302842593320) (lf 1044932977064558628) (lf 50029859676187)) (node (lf 8389107757) (lf 9372026939125384740892) (lf 8389107757) (lf 8389107757)) (node (lf 8120901719) (lf 141303216980001) (lf 8120901719) (lf 8120901719)) (node (lf 68727731871803) (lf 1107966880112607240) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 30239724216359) (lf 1144021519816441908) (lf 1098993765584617510) (lf 30239724216359)) (node (lf 1613893) (lf 8855220874082240544808) (lf 1613893) (lf 1613893)) (node (lf 8523604059) (lf 909815644944941070) (lf 8523604059) (lf 8523604059)) (node (lf 2105599) (lf 8781289767206029213708) (lf 2105599) (lf 2105599))) (node (node (lf 7583703087) (lf 1144050655733727352) (lf 7583703087) (lf 7583703087)) (node (lf 8634058123378647646346) (lf 9298077842039919706156) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136904835670185) (lf 141300800765988) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440987) (lf 1044913185855160334) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 1335435) (lf 3440993) (lf 7231925395697705566222) (lf 1335435)) (node (lf 7583703081) (lf 7379382255796850196496) (lf 7583703081) (lf 7583703081)) (node (lf 6241755211) (lf 8855401020266358947884) (lf 6241755211) (lf 6241755211)) (node (lf 1117024664621220008) (lf 141303216980004) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 783713206245908618) (lf 878297595049787416) (lf 84664945770522) (lf 783713206245908618)) (node (lf 16577454263) (lf 9372026936926361485336) (lf 16577454263) (lf 16577454263)) (node (lf 8929206034056162730178) (lf 8043735281518988918842) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028069) (lf 1157560357452955718) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 102815008792731) (lf 878304193193394216) (lf 891820483057057828) (lf 102815008792731)) (node (lf 16980091067) (lf 8043537107742221467678) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 141296639508488) (lf 8120901705) (lf 8120901705)) (node (lf 69277487677498) (lf 891797393312530440) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 1384489) (lf 963870386754863158) (lf 1126027458379579430) (lf 1384489)) (node (lf 5637767237) (lf 9150404808059149271080) (lf 5637767237) (lf 5637767237)) (node (lf 567505785891504158) (lf 1157559254183215118) (lf 567505785891504158) (lf 567505785891504158)) (node (lf 3449251) (lf 9002677717688710758412) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899282953) (lf 3473785) (lf 8781559984283183562766) (lf 4899282953)) (node (lf 3892740147) (lf 6346436645261274316816) (lf 3892740147) (lf 3892740147)) (node (lf 14027415751) (lf 9297996778346138517550) (lf 14027415751) (lf 14027415751)) (node (lf 69276749652014) (lf 141300800765990) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 936845490254913678) (lf 1144003925751349272) (lf 1071941381091803162) (lf 936845490254913678)) (node (lf 16711622839) (lf 9297870667660967264284) (lf 16711622839) (lf 16711622839)) (node (lf 102762974726248130400632852) (lf 9150548940839411433544) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 1157562557281550418) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736280084) (lf 819749701120606252) (lf 1107996566926999588) (lf 85837127663781805736280084)) (node (lf 4228243487) (lf 7527082316872943042590) (lf 4228243487) (lf 4228243487)) (node (lf 67626206978131) (lf 111061479538696) (lf 67626206978131) (lf 67626206978131)) (node (lf 9372076526007534436538) (lf 134148203511816) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 3959808045) (lf 1116994973108994106) (lf 8560199075189475590194) (lf 3959808045)) (node (lf 5771952199) (lf 8855355982071061905448) (lf 5771952199) (lf 5771952199)) (node (lf 729169) (lf 1157540562887917588) (lf 729169) (lf 729169)) (node (lf 3522841) (lf 891789696731234316) (lf 3522841) (lf 3522841)))) (node (node (node (lf 24191134990349) (lf 3539327) (lf 7305604288900155785236) (lf 24191134990349)) (node (lf 64324987412517) (lf 9371783738148436525072) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071978771065159878) (lf 7822338320538517733428) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507192074449) (lf 141304022384678) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136348821) (lf 981891931620196380) (lf 9224254827052323602458) (lf 117110136348821)) (node (lf 67624193450011) (lf 6862999529118679597084) (lf 67624193450011) (lf 67624193450011)) (node (lf 1098997070629994644) (lf 9372026965513663807564) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1117028513516011702) (lf 76968229961736) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10551960966121102983182) (lf 819750800632234030) (lf 1071954575231434790) (lf 10551960966121102983182)) (node (lf 1056831) (lf 9150422816960100646942) (lf 1056831) (lf 1056831)) (node (lf 122610245066955) (lf 1157509776025010188) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827243729007) (lf 945853783786012680) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 103365905588364) (lf 954875284275494988) (lf 9076843027138708570180) (lf 103365905588364)) (node (lf 99135754527527676485877768) (lf 7379481350381815316524) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876163) (lf 891801247240732698) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 7748299121773691174926) (lf 3457327) (lf 3457327)))) (node (node (node (lf 6346382602072256233604) (lf 918841536031588368) (lf 1098959680723795988) (lf 6346382602072256233604)) (node (lf 1098981675520925874) (lf 9150296712871999160344) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1712273) (lf 9298077847537477845046) (lf 1712273) (lf 1712273)) (node (lf 16846315731) (lf 909834887673495620) (lf 16846315731) (lf 16846315731))) (node (node (lf 1253401) (lf 963859941058854942) (lf 108856349081636) (lf 1253401)) (node (lf 1126003273486450842) (lf 8043699236229295472668) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14967038163) (lf 9298276025712291807322) (lf 14967038163) (lf 14967038163)) (node (lf 136905641238745) (lf 1044913185854963720) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 270353) (lf 918833290969448500) (lf 1098987168514752550) (lf 270353)) (node (lf 1515697) (lf 9298275992726942973982) (lf 1515697) (lf 1515697)) (node (lf 6241869901) (lf 725164211931660302) (lf 6241869901) (lf 6241869901)) (node (lf 140204310388959) (lf 1044950569250865160) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 91277957943850287122137102) (lf 1135024764781297750) (lf 9076897073632771997770) (lf 91277957943850287122137102)) (node (lf 6040420427) (lf 9297996777246626889772) (lf 6040420427) (lf 6040420427)) (node (lf 62129453998121) (lf 2550431777) (lf 62129453998121) (lf 62129453998121)) (node (lf 3547567) (lf 909805195020763150) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 13221601413) (lf 3539297) (lf 8781451897892126474254) (lf 13221601413)) (node (lf 11879702673) (lf 7379400270195359711248) (lf 11879702673) (lf 11879702673)) (node (lf 51132458639373) (lf 9150566939844758159404) (lf 51132458639373) (lf 51132458639373)) (node (lf 137454927306954) (lf 137449758998564) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 44531361898509) (lf 837759151089598488) (lf 909811792090529818) (lf 44531361898509)) (node (lf 3825655849) (lf 6346391615862070296604) (lf 3825655849) (lf 3825655849)) (node (lf 1089990970954113218) (lf 9150566947541339553850) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641205941) (lf 1157540566511796298) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 120409073885339) (lf 918841537642201128) (lf 1098986069003108388) (lf 120409073885339)) (node (lf 12684992669) (lf 7527046288075924013086) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 88521021014024) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140411) (lf 1071941381091704840) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 57727112241161) (lf 1116992774085738550) (lf 1108019656671526950) (lf 57727112241161)) (node (lf 117111478853765) (lf 8855274917277769089064) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070879) (lf 725164212334313492) (lf 14967070879) (lf 14967070879)) (node (lf 3383707) (lf 9224065668171392303116) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926082057) (lf 3391869) (lf 8781596013080202592270) (lf 40134926082057)) (node (lf 133603213615283) (lf 6862963493724590800912) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027382927) (lf 9298077843139431333934) (lf 14027382927) (lf 14027382927)) (node (lf 140203907735727) (lf 127550328455201) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46731190542357) (lf 878294296783290396) (lf 7231925402294775332890) (lf 46731190542357)) (node (lf 12416524441) (lf 7379454319987958022172) (lf 12416524441) (lf 12416524441)) (node (lf 119311307530389) (lf 9372026963314640552008) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826975031351) (lf 1126027460996972648) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 103914386186389) (lf 918828892922937388) (lf 1098993765584617508) (lf 103914386186389)) (node (lf 12819325103) (lf 9150395795362336374814) (lf 12819325103) (lf 12819325103)) (node (lf 52232909905995) (lf 127550328414216) (lf 52232909905995) (lf 52232909905995)) (node (lf 8389615709) (lf 107756703236104) (lf 8389615709) (lf 8389615709))) (node (node (lf 475182) (lf 918844288233209928) (lf 9002956961756329164850) (lf 475182)) (node (lf 48933166964805) (lf 9150548923247225389096) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827033) (lf 1098966829697499156) (lf 1827033) (lf 1827033)) (node (lf 3473693) (lf 1071933684510408716) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112709673787531) (lf 734173610343907344) (lf 891794094777729044) (lf 112709673787531)) (node (lf 33538661720085) (lf 9372026932528314974224) (lf 33538661720085) (lf 33538661720085)) (node (lf 1071978771065127054) (lf 8855419039062914973748) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1153054011731804368) (lf 1157533967831318578) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 954862087519273109) (lf 1144003926019784732) (lf 9002902905366661087258) (lf 954862087519273109)) (node (lf 8254873627) (lf 9371765730346996776988) (lf 8254873627) (lf 8254873627)) (node (lf 65426781003847) (lf 9298239993616737894484) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 909804095508938760) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10671579279) (lf 918829992434565166) (lf 891820483057057830) (lf 10671579279)) (node (lf 466993) (lf 8043699237328807100446) (lf 466993) (lf 466993)) (node (lf 122610245001371) (lf 882794047046451212) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827243663423) (lf 891820483057057800) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 12617883788) (lf 1080976071694614604) (lf 8781596043866528170054) (lf 12617883788)) (node (lf 128106595147973) (lf 9297942734051098345516) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925283) (lf 945844442769276954) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 6567734522651896659982) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7527046286980775231620) (lf 981874338628845584) (lf 8560090972305744085012) (lf 7527046286980775231620)) (node (lf 1098981675520925844) (lf 9297933715856727310360) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16174948553) (lf 9372026953419035902006) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 1157552660737228868) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107194376) (lf 1080971123556745246) (lf 130849265991716) (lf 84628054252200188107194376)) (node (lf 4094124077) (lf 9298113862040845713436) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068487) (lf 9372063014101892137072) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812360888) (lf 81366410756104) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319057) (lf 963869287243235380) (lf 1044946171204288550) (lf 1319057)) (node (lf 2105521) (lf 7527046293573482151976) (lf 2105521) (lf 2105521)) (node (lf 8389369941) (lf 88520215805966) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099197104318) (lf 1126027458379579400) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 130853696299150) (lf 1135026963804553306) (lf 9003083080138081812562) (lf 130853696299150)) (node (lf 14698520779) (lf 8855337969871575646252) (lf 14698520779) (lf 14698520779)) (node (lf 61579698176040) (lf 97859890610209) (lf 61579698176040) (lf 61579698176040)) (node (lf 3391829) (lf 1107963581577854990) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 319497) (lf 3457393) (lf 7748515294555805351950) (lf 319497)) (node (lf 16174686381) (lf 6346391609265000529936) (lf 16174686381) (lf 16174686381)) (node (lf 114912724082829) (lf 9298239971626505338924) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389238829) (lf 107756703236129) (lf 8389238829) (lf 8389238829))) (node (node (lf 82209907429036952849072140) (lf 918823944382414872) (lf 1098962979258662938) (lf 82209907429036952849072140)) (node (lf 3825639449) (lf 6862900449926877265948) (lf 3825639449) (lf 3825639449)) (node (lf 51132995625029) (lf 9372026955618059157562) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664330421) (lf 1157559258209747018) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 981886983952629915) (lf 981877088682983464) (lf 1044943972181000228) (lf 981886983952629915)) (node (lf 1564735) (lf 9297933719155262193694) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 10804838408) (lf 16711885013) (lf 16711885013)) (node (lf 140204578791611) (lf 2550431752) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 57728185999369) (lf 900822190994817082) (lf 9002893911361545863218) (lf 57728185999369)) (node (lf 125908377182341) (lf 7527172394363048755240) (lf 125908377182341) (lf 125908377182341)) (node (lf 2089183) (lf 141297176592404) (lf 2089183) (lf 2089183)) (node (lf 3457297) (lf 891789696731217932) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10403045515) (lf 3506557) (lf 9003056021156922195982) (lf 10403045515)) (node (lf 1089973376486105250) (lf 8043555114444149587984) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 13624729743) (lf 9298239972726016966702) (lf 13624729743) (lf 13624729743)) (node (lf 1144046262788374702) (lf 130850541649958) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 46182978256917) (lf 819744752848519196) (lf 8560090975604278968346) (lf 46182978256917)) (node (lf 1531963) (lf 7379472334386467536924) (lf 1531963) (lf 1531963)) (node (lf 134704738771141) (lf 8043735291414593568844) (lf 134704738771141) (lf 134704738771141)) (node (lf 69277219209270) (lf 1126030759531855982) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 846764701413228692) (lf 963864889196724268) (lf 1108013059601661988) (lf 846764701413228692)) (node (lf 12819292319) (lf 9297978755151535980574) (lf 12819292319) (lf 12819292319)) (node (lf 67626072694859) (lf 141303619682312) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658288700) (lf 127550328455176) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 401453) (lf 963880284506996808) (lf 9076897060438632464434) (lf 401453)) (node (lf 48933166964745) (lf 9371927866530652176424) (lf 48933166964745) (lf 48933166964745)) (node (lf 1777873) (lf 88521021095962) (lf 1777873) (lf 1777873)) (node (lf 3408159) (lf 9002812825677532119052) (lf 3408159) (lf 3408159)))) (node (node (node (lf 86321394720901) (lf 774708755769425936) (lf 1098959680723779604) (lf 86321394720901)) (node (lf 93091568025198314593337364) (lf 6346382606463792283672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965261) (lf 9298276004821570879540) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011328954544) (lf 1157555958064201778) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14429708441) (lf 810737553727979550) (lf 9002956948562189631514) (lf 14429708441)) (node (lf 138001394393243) (lf 8043618171436002656284) (lf 138001394393243) (lf 138001394393243)) (node (lf 12618104422856315822150) (lf 9150666042126304673878) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 113643749955258445145505848) (lf 1098955282677071880) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 122606218076303) (lf 1080959579020197934) (lf 1071964470836232230) (lf 122606218076303)) (node (lf 1564857) (lf 8043744273325080887326) (lf 1564857) (lf 1564857)) (node (lf 138003407855771) (lf 945844441829752844) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711704186634747966) (lf 1126007667169984520) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3288719375) (lf 963886879429279828) (lf 9003056051943247773766) (lf 3288719375)) (node (lf 128107668906181) (lf 6863008545114027376684) (lf 128107668906181) (lf 128107668906181)) (node (lf 1089999767986520226) (lf 1071945232335880218) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3391803) (lf 8559982882616152113166) (lf 3391803) (lf 3391803)))) (node (node (node (lf 3154255887) (lf 1144003925214478352) (lf 9002893894868871446548) (lf 3154255887)) (node (lf 34638307680295) (lf 8043618169236979400728) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033618231379) (lf 7527172404258653405242) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 1157562556342026308) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972878685320454292) (lf 1144003926154002462) (lf 891810587452260388) (lf 972878685320454292)) (node (lf 4094074909) (lf 9150566931048665137180) (lf 4094074909) (lf 4094074909)) (node (lf 1777753) (lf 88521021857818) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 1044916484389896200) (lf 2056315) (lf 2056315))) (node (node (lf 2953117733) (lf 1116991674574110772) (lf 1126010965704917030) (lf 2953117733)) (node (lf 1630403) (lf 9150359772062875484200) (lf 1630403) (lf 1630403)) (node (lf 8389369885) (lf 882794047180668942) (lf 8389369885) (lf 8389369885)) (node (lf 1056893) (lf 6567680478356856487948) (lf 1056893) (lf 1056893))) (node (node (lf 3288719405) (lf 1144046257687216240) (lf 3288719405) (lf 3288719405)) (node (lf 120410282221707) (lf 8043699245025388494892) (lf 120410282221707) (lf 120410282221707)) (node (lf 136905372803273) (lf 141300398063652) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424599) (lf 891790796242862094) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 581671) (lf 3375481) (lf 9076680867865308987406) (lf 581671)) (node (lf 8855234388183685070992) (lf 8855148803294062952464) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 936861435992506508) (lf 9372080991117006307372) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8322121772) (lf 108862456250406) (lf 8322121772) (lf 8322121772))) (node (node (lf 114910844559503) (lf 981874339165716504) (lf 891797393312628762) (lf 114910844559503)) (node (lf 8120639513) (lf 7895918118056491204636) (lf 8120639513) (lf 8120639513)) (node (lf 64327135158293) (lf 8855355999663247949896) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618382004) (lf 1071972167417741345) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15944730714125) (lf 1144006675268616232) (lf 1126008766681628708) (lf 15944730714125)) (node (lf 8523341883) (lf 8855220868584682405918) (lf 8523341883) (lf 8523341883)) (node (lf 16711884953) (lf 107762944606216) (lf 16711884953) (lf 16711884953)) (node (lf 9372081034555501134010) (lf 111055640756232) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 15570698409) (lf 963872585778118714) (lf 8560181060790966075442) (lf 15570698409)) (node (lf 8412670170696942895236) (lf 9298059825442386935848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 778329) (lf 891801246838079508) (lf 778329) (lf 778329)) (node (lf 3408153) (lf 1071933684510392332) (lf 3408153) (lf 3408153)))) (node (node (node (lf 24740957921293) (lf 3408255) (lf 9224480000436622770190) (lf 24740957921293)) (node (lf 33538661834789) (lf 9371729694952907980816) (lf 33538661834789) (lf 33538661834789)) (node (lf 16040845511) (lf 9372080992216517935150) (lf 16040845511) (lf 16040845511)) (node (lf 7584210993) (lf 141303619682342) (lf 7584210993) (lf 7584210993))) (node (node (lf 117108257235077) (lf 918823944650850332) (lf 7305793443383040573466) (lf 117108257235077)) (node (lf 67624059232283) (lf 9297933718055750565916) (lf 67624059232283) (lf 67624059232283)) (node (lf 1098997070630109380) (lf 8855419052257054507084) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204310421719) (lf 1126035157578367094) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 34636696870927) (lf 1135001675037114412) (lf 891810587452260390) (lf 34636696870927)) (node (lf 17114325151) (lf 7822257243650597011486) (lf 17114325151) (lf 17114325151)) (node (lf 104576584825608357357961290) (lf 141304022384648) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606975676) (lf 137447141064712) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 499757) (lf 1135017068199903304) (lf 9224281871739832057924) (lf 499757)) (node (lf 57729259970569) (lf 9298275998224501112872) (lf 57729259970569) (lf 57729259970569)) (node (lf 1712289) (lf 141297579245594) (lf 1712289) (lf 1712289)) (node (lf 3522847) (lf 9076842996352382992396) (lf 3522847) (lf 3522847)))) (node (node (node (lf 95118293049477) (lf 837759150552727568) (lf 909808493555662868) (lf 95118293049477)) (node (lf 134702322573461) (lf 6862900447727854010392) (lf 134702322573461) (lf 134702322573461)) (node (lf 7583965201) (lf 8855337975369133785142) (lf 7583965201) (lf 7583965201)) (node (lf 16443662515) (lf 891820483057057825) (lf 16443662515) (lf 16443662515))) (node (node (lf 14362591384) (lf 878304192522305566) (lf 9003083049351756234778) (lf 14362591384)) (node (lf 855787295844221082) (lf 9371783744745506291740) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564384967) (lf 9372081014206750490710) (lf 14564384967) (lf 14564384967)) (node (lf 136905775554745) (lf 78067875823624) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1318945) (lf 819754099167117364) (lf 909835981346619430) (lf 1318945)) (node (lf 1548473) (lf 9371927861033094037534) (lf 1548473) (lf 1548473)) (node (lf 1126021967331868826) (lf 1157559254048997388) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 140204578889967) (lf 1107994367903711240) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 7449468967) (lf 1135023665269669972) (lf 8781596046065551425610) (lf 7449468967)) (node (lf 1044953874296258756) (lf 7379535393577343860780) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 134155989721284) (lf 1107974029354909722) (lf 134155989721284) (lf 134155989721284)) (node (lf 3440961) (lf 78067876003854) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11745239183) (lf 878294296514854936) (lf 8781695095570539806740) (lf 11745239183)) (node (lf 11437512784544570728486) (lf 8043681219631762702360) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 6040502355) (lf 9298059835337991585850) (lf 6040502355) (lf 6040502355)) (node (lf 68177573347380) (lf 1044943976006484038) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 50031738724379) (lf 878300894658461736) (lf 1071954575231434788) (lf 50031738724379)) (node (lf 8389107741) (lf 9372080982320913285148) (lf 8389107741) (lf 8389107741)) (node (lf 5973401625) (lf 141303753916449) (lf 5973401625) (lf 5973401625)) (node (lf 69827243499579) (lf 84664811470856) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 3154452519) (lf 837769597188259894) (lf 1126015363751493670) (lf 3154452519)) (node (lf 46734412161093) (lf 9150368779262130241576) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087583) (lf 945844441963970574) (lf 6376087583) (lf 6376087583)) (node (lf 2105597) (lf 666609713080860684) (lf 2105597) (lf 2105597))) (node (node (lf 3288703017) (lf 1144052854756982908) (lf 3288703017) (lf 3288703017)) (node (lf 1679437) (lf 9371864818334892130348) (lf 1679437) (lf 1679437)) (node (lf 1117024664621449416) (lf 141301337702436) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3490139) (lf 1071934784022036494) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p41952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31d4338878318de1844634861317ba1dcc1b783650db2208c3c3879525ba290410481d125cb00f402e8a4102ce4b92976c77d0f0631bc3bf8c75132626542de85b906e20dac07b80bf0c2618440058bdd18d2015421252eb8efa1e0c637877f18ea0e24974c61118d14b9e07c877d0f0231cc3c18c6f0efe31d43b985bd0b720dc41b280ab098e04dc3378acf0db2047c41186130c221e1c5ee8c690f2a109402e8a4104124b9622f809aa5c72b3c032813aa5bf0a7c96f52e1904220be418882ea5bf03dc53952dd8b7a0dc41b7805d01514b6e253926d10414b663c087830c01365e00f8d96a5af05d47024833904a20ca3d3c78d0f4d4b5672a82cb1d614b4e75e82cb1cb14b4694a82e4a59f1df43c18c6f0efe31d41b783650c2607345ee52bf8cce4afa966c1710cd20b7411c52cb806e046a964c2dd02254b1e0a78114a58b10141f552c38b7a16e400783e2a58310140dd808b14654afe3bf877d0e3a155c5bb52bd806e002a95dc25102f54ae63be85970b8104360868138a56f4adc17982ef157d4ade55a82fd15b94ad63bc84fd0af616b2959c3530dae4ac693987dea52f11a494b52afa4a204aa93ec5b30efa49f2956c35d0b660572085c10b00154aae2ed83a0a55300cc035526f8b5a49bc25452a58b5a4a943ac52a78b5a1d74952d26710054a4e0b59292a54720ec41e882ca54305ac182832d06e54a7e943855ca53b0d9c94dc35703d54a6610581cca52f0e241ed52958066002a949c58b0b814a461ba84630b164a042e083ef0a2a0e826a7cd4f1aa20dca32bc7830cad4a3e1f78448a51b1f741a9528b887e1702944c63b0c514a0623192810b814a1e244848b0cce1582942c3ef08414a0e1ba839ea4d349a41a95281879a112293fc377001549f6224844f0c1618da93dc03300cd49e633086c2a4ef1e3440752758eea1de45e052738f0e208a928c5ad0f5620c440244a58aca1292091d251024512962bd84a484a70c64129527182d6019409c44a589f211dc2d684a524df2014936c8310fdd202e3c5880b0b5949ae2d78448a4d31f6c933c83d107544c61f7855ca25344c429c912884a70bb4146822306a6499c12947cd90621f32933c7cd10621f72932cdf71bea0dca931c5db073d498628184a8a4bf12f4133525d8bfa1bd292dc2130612071a92cc389097d383e7078e1106e5495e09582590f5a1f3e41287cea4ab19842eb52538612099a928c7b106a61e2c3f14d979b2a365c1b9524f859244f2926c32d05bd48361ba920ca49719a42eb52498ebe1b2a3eac83d0fa9491e30485d68ebb1dd43ae52458eee15dc1a9812b0fba490e41887aaa4571dec3228353102e20643f052118eee1dec30d520d89661232617c83d0fe52f2e3bf8bcb185d2e461b78365001e07425c7c7830f022e445c585e3171d35ee3319210986f07740d74c318f061e0461b4b77803e30c45bb86090efe1df4334871d0a461e0c1b7835d0c6e07ac21e844307da39e2619c4eb01c930c61ae8b770c121dfc3be836518622ddc619843d086a35ea904c3b91a75335e32d869a98670d745bb86090efe1df42d9836518661572636c7830f02179c2f48c6c986f179c2f48cd69867199c9154c3185be1c8a5bbc77f0efa0d941ae920d16ee1c8c38e866905bd308e123817a9843184c5ee4b77a41a1dfc3be9209186e308c2d98b770aba0de4291920d0f021df42dc836f06d60d740f692470cb6198433484bf1cb60a247298e571cb2392c0ef849b184230cc3558c30986f308c2d98b770aba0de4291920d06de0d74921924503da491c3348c371cad491e3bf877d06ca0d7438f85d702e20b7a61bc7810efa0dac1ae86610cd2396c14481df184230dc23f5245a41a1dfc3be92098b8a482438f52438f060dbc1b583651d42394c0b886690bae176c6ff819d03923a740c681bd0c762dd2920c379001e10641d0523f86de0d9401a800f083248f60e4806ea477004400552398192002a91bc4c908fd48b632085ea98472ddc916865b0cc2308c00b8d2ca46b0f3c2ff4c239846377475d922f8592487a611d22f04420d741b58289184548ce0ef81aa98e3126c1c34c238a461e043bf822518e211f2610c7810efa077c6118c2124631aa423f522f84f63784164827b1d76486c706522d844248343bf877d06ca0d74915c2df0e3d48a675d849b1ce92dde906877f0efa199c2a98b770e3d489e00f8e78a44b003c0054c718cea19dc6385223816236c2910c40907d502de08f80b69af7006c00f8d7aa43f09ec114521b848e089a61ec3ff07d530de35686af18792f2e3c1877f186e2f2a5bbc2b723fe0d941ae82df02e20dec2eb8e950a4648443c0836f06d60d9475a83eb080639c42ee85db0392381c0ce8eb31d5206f4367818d16ed48363bf877d0b9618349048721241a148c1ae836f03da173c2e683eb0806102490d81df03ba39c46ae8d85243b003c902521b986e06aa90cc40307d5485e3c0877d09d21b0a90ac2c90451484e1c4841ca4231e043be920f89da1b0a61bc7830efe185430b8c36a41b3a540ef8bcf835606f46fe4bcb979e18445e55209856e4822905c11f009548268ff81ad240f06f470352058062002a901c4eb091d480630a861719c547fe0ef81aea3fb077c75451fb9d42077c71651f988b6081c2f38644a3ef16f42dc83a907b1) (q (ReplayFast.packedGroup 6 0x4ca401e87830efa27dc4fc85b306e20dbc1ae800b006200cc01a925f255a2bf45b28dbf105a1e4c06c8cdb0b061e2c07e80fb19ca325c2b08b770e3607ac6b88c390c6e1e3e0f28e388f171dfc3be878319e20bfc2bb81630ee60d941ae81290f521ec43c7878b0f6a20dc0a48737063a1bdc1728c96905b1dfc3be878319e20bfc2bb81630ee616cc191882d02521ea43d8878f0f161ed441b81490e6e15fc37b856119c920b6191877d0f021e0c67782930efe33c417f85770ee616cc1b2835d01fa03ec6728c970ac20b7c37b8b7704421cdc13e882d0fa320f43e84e3f8efa1e0c1b892ad16ca16cc6ee80fd19ca15845bb8e3e9b7f1df43c18371255a2d943bf8cf113f21e0467785b90b660dac1b2866f0ce219cc6688c55098609a4335932b01ca123c1158561192e2ddc07d8dbea65716f42d984eb08914ca62dc837106d6003407b525f8efe1df43c18cf100a6014492f8bdca4a3494409453278b7a0fcc20f5325853e1b540779323905247f640687a49c474c8471183b123fa38ca711ce2303be3a0a990ce7103be386a97ec03900154bc62f392f09ccb0bfc0954995932a399297cc7830efa4be42f192fca5f31e0c3be92f9195d31be2f28c6ea63f16b404b878910114c7698c8802a5db0dc41b292ed01991e5e3d08825100d1e263c48796a6371e344005319907a1ed2419c8330fe139967328e6f0772348298bc01107414aae00892aaa62b13ac24553138f021df432c86c32623132423d530f8f021df427986c2a5eb1e043bf85c90ba61a7296ec3a5070926564ca83bf25b94b7e2dc85bd07b64bd2967c7830efe1df496792df19e14c360e892cf25c94c2e3c0877f0cbe097c34e530989220e12983c53708fd4c160548a4ea6072f7497fc77f0efa4bfc30886152603290460f52ff8f061dfc3be8cf114824b3a97ec5e917794bee73a84031d314be62f28ba0a5ef1e043bf80bb01721a7a978c02d1a654ba63c0877f0efa33cc3568cdea5cf031c34d52e58efe1df43c18cf106de0d940e892df8c2a307a967c7830efa4b3a96ec3b31d014b5e3c187810c0e1df46778a87177a32bc2f4802f1a654b3e308925f8c2e306292bc7830f0216f42dc83db0bfd488e33992229a4b0dac1b2925f04c9331e3c6879a97bb29045ee4c73831638ca637c0291a6531a615b81ac98c715646ea4c418f021dfc2dc869d0d3e19742604c218b7a0dc41b7807100de00c40534bff82c6495a5eec77d0f06331c3bf8ccb0c262ffa59cc36506de1df43c18cc70efe332c30981cd17fd2b3e3d588310f3d205e3c4881694e701340054a4186de0d940e449959a4a34841d88d328fd7209c352c8190fd51a7e35285c50d3d1e4e3c1877f0efa31d46378c210efa1e0c637877f18ea1e4c97448238156131a3c9c77d0f0231cc4118a73053e05943c98c630a0e1e0c637899518d60174520820925ce4b923e1c78d0f8526563be882314e61e4c631802b25ba2902411cb390efa1e04639836f06ca4b5c96f8995018202ec6208acf0532208c0e849958efa1e0c637877f18ea2f743088c6925ae2ce44c989950b72131c5c8800b00aa4b3a96fcbdd16721df43c08c730efe31d41b583650ce63104060826ea5af1df43c18c6f0efe308463a4bdd8f061e043c992f117b9208e01e877d0f0631bc3c08c730f26318c2f185070efe31d44118611148201746344bdd8cde1df43c18c6f0f0231cc3c98c630bc6141c3bf8c750b7a184c3088bdd18d24b7c212803d00ba01945208acf10460a7414c92d6a5bf1df43c18c6f0efe31d43c08c730f26318c2f1861118d2184c5ee866f1672141c2dc837106d612f4967803d00ba01945208acf25be208a635c36f06ca074259cc77d0f0631bc3c08c730f26318c2f1877f18ea2654635867116724bdc5c88c20a5ef0e7c93185dd1d552ce62de877d0efe31d43c18c6f0c2231a4212841d006a264c4ca861316722f7297ac7830f024bc62ec85fe8f271df43c18c6f0efe31d43c992e8a5c71e043bf836b06ca1774352869b0742197c00882648f271df44c989950f061e042de85b925c61e4c1c4841d084a0f8c01a86010bb2131c5c4c00d00151e4e3be878318de1e0463992e31712179414e87930efe31d44c989950ee616f42dc837106d631ac33885030ade1b6441087850fde184c5ee92dd148200a453980f7015612a41be92f0a5e700d400552e38efa1e0c637877f18ea264c4ca85bd0c262f7497192f1883a109401a8b3980c6002a411c77f0efa31d417f85770f0631bc22f820902ce1e04639877306e21b6441088230f0a1e1c3d58795100e04a404b85ad01f2050403992ad16714b8e3be878318de1dfc63a861317ba4bc43c08c730ee616e41b8836b06ca0df41c48c6b0ce2140c2b792ef0bc21b6441087850fde12a405580f714e602bc97152ef86de0dac0d247938efa1e04639878318de0dbc1b587930bc217940d28b88a5db04e4975c03b00154b9e3ca87870f4203b23c9c77d0f0231cc3c18c6f0efe31d42de86130c222f7463492f125de4bac212803d00ba01945208acf02ce08242bb82ff25ca1e4c3c287ab025204ac973850b25da29ca978c77d0f0631bc3bf8c750c2231a43098bdd0f0231cc4c989950b720dc41b7836b06ca0a7c14c8a73188203dc05e81d100aa002a977c77d0f0231cc63585030efe) (ReplayFast.packedGroup 6 0x1dfc3be85bd0b720dbc1b581a507c22f0c9788cb48f0f4c0c048803d0efe1df4657803500a61e1c60f8cd1183a33c60de8e0499a34c0c3c187810b7a17642ff83cf083930763bf877d0f0233cc0268c0586de0dac2f28a3b834a2f0a3c3c04d0efa28ec98180ab0cde01343c0877d0b7a058c2bb82ff02561eb43098787083a30743f8837d097a49846024caf995e0ddc5c48090995f01343bf877d13fe184c4a0409186ee1e043bf809119a24c0c65785dd097a004434d85d300153346635809106ee33449114cdb82e2336a677c4eb01bd334665787810efe0dac1b28cd119b6002c1ca82650d3d336e1b5836504ca4bd2668c5dd0f021dfc0b8865f0d360e540054caf8b7a109264dc5dd25ad325e0b2829f0a1603ac99186d898ab20dc3d8c80d0f61306632c85d6977b0e542124b958b7a2e542eb4afb8bba175a4fcc9f915f62b7c0808aa893f327e45a580fd19252e562ee842496cb0ddc2eb4b398712109257ec3770cba480a560cac1059e0b2472e478d8f1a1efa560cde505963702048cc6b01220fcc9114a3b8c262b02048c5bd0121284e02687810efa326c2f28b9493f303fc07d8b5e905b18ec02647b5859e06b23d5c7ab1426011451d47ab8082010c560408d9c663ab413d8e54809b20b4026808d0f56357a046c7b5009a1df43c1808d15fa0d941b8813b13ee1dfc4fc878116722d94993869e96cb1df43c1808d15fa0d94026837102762ce497b87b513ee27e42de80c725da108259cc7810efe030c062869e8f571ed43be87830b7a0dbc1b8804d0152293c4168365011a2bf409d8d370116361c3d5801108491eae3be878306e201341b2808d15fa04e401b87aa905b0d9402683710efa1e0c0468afd02761dfc678878119de19c4339882c950f37342048d468fbb058c3ee47ef8a06058c14f80af0fbb03bc56781268f5727dc4fc800a8f0b0bfc2bb873725c21b52049c4810981023e1b2835d0c1a0b92046c7b5011a1e143d5804d0f061df42de84250fba023c0498cd1071232ba3eec77d0f0601341b2836f03a230642de8371007e4c123dac04d06de0d943c9d30d17b90d3e0e680918842488a047c77d0f0616f41b78371009a02a452787ef0f561dfc678857702c61e0467786710a06024473284a900820df404740918f061df42dc837106d602ac057809081271df43c185bd06de0dc402680a9149e1dfc67882ff0aee058c2dc836b0256341c055802b012303dc543408f884a2ce2046c77d0f06058c026878119de16f41b8836f0f3e20840468c55011e2a1c285829f01da03ac05580a9149e00a45de877306de0dac1b2826f034a19bc2f086d8811f01343be87830b7a0dc41b793050efa1e043c18cef2666336c27e88050f6e1dfc678857702c601343b9809106860a4c3c980d516ca160c2d6814d0126023c683409190421df43c1808d18aa1e04677933319b613f41a788050fba1edc3bf8cf105fe15dc0b1804d0ee60d941ae835301221ed436a86ad0f2603545b28583063a16b464b822b05be03e499881470126341a1a7c7830efa16e41b8836b069e08145de80f70efa1e043c18cef0ee61ed45ff86d8a6671df43c1808d18aa20843ee877f19e20bfc0b1804d0f0233bc3b985bd06e20dbc06b80d916ca1e4c149832306a602443da80c1015233445278503040a1b645de8bff8bc24bba048c5b906e20dac07b408d8fba1edc3cf877f0efa1e0c67882ff02c601343c08cef0ee616f41b8836f05324cbc5438bff0b3e13f466d80d701b22d943c9832306a6053403980a5149e02340485327897a4c9a046c7830efa0d14046814d01ae2d92048c77d0f061e046778bff09fa336c2cf879f265e2a1c14c87dd0f6e1dfc67882ff02c601343b980d701b22d943c9832306a605340488d0697ff1df43c1878119de1e7c9978a870b720dc41b58bff015603da998c8050f6e1dfc3be878319e215dc0b1804d0f0233bc3b985bd06e20dbc356879301aa2d942c185ad028e01cc04780a5149d2ffe3be87810f0633bc14c877f19e219cc3b988210db21e7c9978a870b720dc41b580f726622ffa993d32700154cc62f0877d0f021e0c677823b023a01342de837106de0dac0548a4f00822ce499881a525f14cc62de85b907c600441c480d297ff17843be87810f0633bc14c877f19e219cc17f8577009a0dbc1b58bff1a0e06940ca8bbca65f0a640b1850b015a03aa996c1650aee02b4732532b839201c296bc7810efe12c4967c65d0d354ab61a980ed0fbe1e8641287a099cb16f41b8836f00fe029a3c5ce0b1b62091472c404f8fbe0d4a026c7830efa27dc4fc878b00161e0c3be837106de0d74018803319ca07ac9568c3916ca01e4527804f009a488e9678bdc8f171df43c1878b150e1dfc678878119de16e41b7836b06ca0034007819b25ae4b0c30085d9098e09bc668922318a933963bf877d0f0633c42d9836506ba00c401980351ae22ddc17285611b1a325c37e8ce4a563176c2ff525fa5620d4a71fc16501de026c6dfc7a1104a1e52416ccd1018e31523c5c03d26521e0c3be89f70efe33c44fc878119de16f41b8800b0f1600c4019803524be02ac9568afd16ca058c2bb8e650f5a1e1c3f887b5105a38fc3c9930301b2107466d837d097a13f42548cd08f6b1dfc3be878319e21e0467786710ce633440608c548f17))) (q (ReplayFast.packedGroup 6 0x32ca615c5e50bce30b25becc3516fa17a46154c5f829e03925c3c623035d2e16138822897071e0c3c08b8318da317c2f28c6097071e0c3c08b85170e178c5c14e478df20fb25e0c7810efa4be45e04baf8bc62eba6e2cebb1d4a326c73a4da98d5e1c1a6d1cced177617a46564d6d8dfe1bf40284d51859e06ba69bc4031b8934b600f8e469a4307740d54d0d8df22f9a641cc83190b184c6424cf387fe0fa2675d2271c4d337e1d8838299a310246ae4ccb97c61bec6084cc18812358a65acdd9059e3ae2657ccc1197e184c5fb4c9d99462fac3098c9e98eb058c057829b01dd31ce0158201007e38fa341c6830d26175a637c58d0ee1316e2c984f487bf11cc10e80a687bb0f742db83de987f0c4c3a04c2188c24a3a60fc4690b8119163bd86448e7f1a5c39f4c058efe0ab434586f0827705ac09d4bc38cca123a5cac50f0b22118c2e04aff8b5a4c740a64a8b8ef2140c2d64a518a020dfc1e24a4f82c60bc407f81268f7f05242a1931b0f7d28fe27f80ea9403280451f81fd149d280610481fb18711fce0b380410aea04aa3d2c16305f600fc095479786c60d84236805b01510d3e32e837b096a123202bc29f0a1616b43cb80ea80a30d3c3be877f00ae01440188cae80af015c0068c1e8f27198438f434f86de0d943c985bd084a015e028805719a200c401c85bd06de0d941a7405780ae1dfc3be878119e60dc42de85b906de0dac1b2800f002204ec054826f01ee2bfc5288c5b151602b46d88d0d0cea00ac669838f19690e7e3c18781079e4ac2028cb9500a21dfc3be89ff14021e041b885bd0b660dbc1ae839f180a0f3c0538a51183e1e943f9815d01ae035463a86c925d234ec0458d6114e7003494a47f386e21df43bf85bd06de029c528835d16d201e40f58c3e8f4b0dac1b78051073e30143be877f151616f41b880a714a20f3c3d28a730052066c5e147a58efe1df43c08cf31516142c14f8051073e30141e78c1f015601342de836f06e2029c528845f0412059c2f083a30ee616cc1ae847509d603ac66f80df0f3a1e940ae883d101a1fcc40d84d30c8a15ec3108ceb0aaa113260fc0570efe1df41b885b906d60d9413780f71842131c62d8a8b1b6202c46694c058efe1df43c08cf3009a30143bf877d06de0dac7028d33034a31cc5e1439f8efa1dfc026878119e632d42f1839f1a661e043c180510bfe176c3bf877d14020eac2758a72873f1dfc3be8cb500a2015c3c08cf3140201343c183710b7a16e41b7836b014e29440b38209011600ac016839f15162f0c0d283ab0bfe13ac06b80d90b8617142ed8b6918ea12fc149832319a6307c6a88d5f0936356260fc04d0efe1df43c08cf30bc6116c4ff8a010b7a16cc1b2835d001a4a540058a41006a307c226855d0c421c7491582e505de327260ecd871b061b3c6c54a739a42015c69b877f0efa16e469684bf0936334a3f6c663242d0e7e3be877f06e20dac2dc80f71516015c3c08cf3009a00ac3f68d3714e63432028c0510efa1dfc2de836f06e2029c5288c1d0bb60e7a635c19b0c01014602885bd0efe1df421292e5199501463bf877d13fe2804028800d25e616f42d9844880bf106401a806880a31dfc3be805115fe16f41b78371014e29442d9805f247e11223f6c50b08be08240b385e30056026c1e4879b8f361f9c3f6405f8efa1dfc1b8836b0b7203dc54580570b7a0f6c2638cb519a600ac0578d0c80a31dfc3be89ff14020144005806100be31ac60f40518efa1dfc026805100a6307c30a8cca98d71df43bf8ccb0c2a0132539c0570efe1df42dc837d094629ca610c0570efe1df43c08cf30b720dac1b2826f098e316c33a8cd2972b35b43bf877d148206f460f4a73898e334a51dc81b0f3320343cc43f78412117c04b405780ae0fdc3c3c36f073f0dac0cd92d8812319643614057873e1dfc3be878119e627fc500804d06e216e41b58365012204dc09d803301ee2a2c3c38cb50bc634cc0158a5100ae002a3c3c77f0efa0dc41cf8365012204ec09b803313fe2804961800a81231df43bf839f0f0233cc02683710b7a16e41b7836b012203dc1f18a8b196a178c3c38d3281231df43bf839f012232d4026877f0efa1e0467985e306e216e41b7836b01ee34cc5458787805e28ea048c77d0efe2bfc1cf878119e627fc500804d06e216f42dc836b01ee0f845458091001e1e1c61092ef178631bc5398a508f0f326c1fb839f0f021dfc3be85b307121064669869b015e196c6d38db51b46156c29b8cea87ef1dfc3be93010efa1dfc1fb869918b617642ee877f0efa1e0467985bd0b720dbc1b581a507c62f0c97c81731c090fde3bf87810bb217743be8cf3009a16f42dc8a41183e0fdc1ec8cb50bc633c21fbc5c507ee1dfc3be8a0126290fde2ec85dd073e1dfc3be878119e601342de85b90982334c1fb85e307c632d21fbcda91cde127474e439f8efe1df44ff8a010b7a4c0c1cf85c30b8a17745ca841d001a4bca1cfcc6b0f0e1dfc3be8a010b7a16e41fb83e1196a265425e8011073d0fde63587870efa1dfc60f930313fe28043c085b90b664b7c64d84bd0022334c34d865b0cb213d466f83f719d611dc6a3c1bd1bfd0fde2ad83f7001531ae6a38c6a817b02f40054e5d8cb237062ec85d69a8f4c0c02a800d19a31dfc3be8caf93fe28040054c1d809a) (q (ReplayFast.packedGroup 6 0x201e40485ac900b201c2d64803900a16b23f1c8030b590d4e3f183528fc31f841a9453f8eee15f437c85690a7d48760b8800aa3f30dd490e414782c2051a0a4c1610291052e0b0814a828b05840a2409982ce02620a6c1610299469e30692e89843162c6104c6f8efa31ba39fc77f0e7d30fe3bf8c3e80bf003c02f4bc386f62f0a1fbc16707ed293e2b58a4ea2470dd498b50ff86ea4b8a71bc375255537be28a9296821b05ac0864d9386ea498a545c2a924a502a60b780a8814705bc05140a182de0282053c16f014d04de0b58136873b0dd41ce40a582de029209ac16b026904ce0b58132827305ac09c46558f061952329c7830ca519463c186508c9f1e0c327439b86ea0e6a1d0c3750741122e1bd848a89130dec244448786f6121a3f2c77b23f10e661ba839887570ddc1d5448d86f61232247c37b091d03de0b680f687fb0de41fe47438efe1d0a37ac7810de908e60b882388ee31df43b846f38f021bca378c7810de11bbe3c086ee8ddb1e04376423582e208d2119c171046508c60b88230846f05c411b415d82d205723b7c77d0edd1db63be876c8ed71df43b547418efe1d0239ec77f0e791cee3bf873a87bf05bc1ef47df861e49c23e0c19906a61f7c41287c08fb71ca4392423d837a08a415c82c10592089411e8247048a1f6c112823b04520b2416082b9056e429c8c4865b0fca11ec35b86b508fe12443a286cd0a461a842e187268fcb38dc71a84cd099e132c8b2837707da148c29292f51ffe075c1a98d930fca187c3f388390e6d1f6e15b81d3037a18248d584c9099a133c26587db07da148c29293350efa1d143b186b30ef22a2c0eb8def06ee0fa46c9c3ff0802100c6c98e3b86a616b493b87e49b27385c71d8d930bba12f498b4def8ef2148c8b38e1d0cb60d4c39287e50e521f9c30f880f08024ad2545c609200235bc7fb865b06ee0eac39287292502187c2018ff48fb70fb429192f50886427a13acdeb21da43ac6f390e321de18243ed81af03560adc15c82c1059206dc0e090871f2200cc41d847b08fe1594291852f151609d41a987e502321f9c096880f2092125491685ac95171adc35a87450d9e1c9c32d90f0907737b46f490fe8fb743bc6f38deb224609e413a8def036e06fc1a987db0fca20f43f3883b101e469c23d847f0aca14bc3ad86b1151648b620083e89bdf09d413c90ef1bce37ac0d682b705720b248438def1fbe075c1a987db0fca20f43f3883b101e20e48d3847b08fe1594297875b0d621b3c54587370802187a8d3cde71bd6132426684cf09961ab4873837707560eb41f6922d0a4a16b26f7cdef266d448e0e98ded1bd208a415b81a7235643fe26484cf1bde439c1bb83ab087e0fa4201928121c937be267844321cd076e0ed8def234e4c6c87c4def84f637bc9a08def04f644948909123243e0adc1648185003e063c00d93331fce43fc23f4def9bde07740e9827b224a44847f3921f056e069c87f91ab8d6e11fc3a28523266943fe26784432225076e99d81db23564c6c87d41db83b643fc98ec1bd035543fe87f9101835e0adc00f801b002e0fb429c933283b737bc0ed4df182fa05da6f7c1bd2639076e0ee81db03aa43f487f8fe1268611fc29c90891bde09c40a78c5f01ba144c2c8844309e937be87f86091be237bc35b86b50da61b3c9a3865b22014d1e3a285230a5e1c9c3ad82b7107606b441e81bf268b1f6c1a95343899e110c87b5341830a06ac0b98224a67f0d4c3f387e4a66f4cdc23f533d802e3c8299dd327243e0adc164801f0036005c1f6852326663fb497a9094a6730fb499bc52325e94cd630487230e52186c31c8636a667148c76e844326634bd48465327837a06ac98ec17f02ed4c6e0c68da9837a05da228c2291b5211fa225c53707d907ce22885b1089507be0f7835903e54c563bf8eb91c0e39c47598dad0e56128c1288c4a8f8b20f43e2530d803a35d297cc7810efa1b1413892f8a60b1c74980c52307d920b63a3882ca5f308a46b6847e8f271dfc3be8792a5bf1e043be92dea5ef1cac75552f5829e4b2a976c36f06d6066a974c77f0efa1564330871ca5cb091c0ba52e18f061e042de85b906de0dac0cd83db0c0d4b7e33292d9850a1b125c1cb83178132c62de85b907160f62655c7810efe32c437c8caa86e30dc42de836f014d2e7e2f28b9ea5af1b3c35a4b998e5619e25c1cb8317314a3e3bf877d0aa61c7205fc00b017e037a5c1c6af170549862ac8b76a47f1abc114478b8ce61e2a63ecbaf1d692df63c08b7c9863156438e4c2b8f0231f45c74bad9d1630c47604b9b8f022e6a5bfc36506ba2ddc1724b7d96fa30ac5bf85e316f52e6e5d88bb30bc62e6a3c7c1dd0f1d2e663c08bad17313a0e0de81ac99d300747404c31899e3a9a5d7ce83099e3a825d6c781175a30c45d74ca7848a05ea5cccbad194e17945cc4bb78f021df40268ce90bca2eda671c7830efe013467186fb1919489e291847e8a7f14fc3ac87ff101a211290bc72b0e092ef62de8bbca4071d1c3834dd5875a061c3034da39baa3a4c659c53d07d932a629d847e97631e0c3c08ca919c217a45d84b7d8f061e045be4c7d8bca31f25c2cb850d9132960dd81ac975b1e0c5d64c6d89821a6a630c1d3035d30b63c187810efe368a5d6cbad186232925e0c7810efa013497c8bc10bce) (ReplayFast.packedGroup 6 0x34846e385c09b770f3c1d54c97847a36ec9998c972687439c00c8f16992f06f464b9245035a0adc732d34f07da453c84e8523003a4d0a64bd371075a325c1d3934f229d325e0de860907ca49140d68c970cd2196c84b801902f63cb41238f3a992f0adc8808171192e00640bd8e6504463cb264bd09f192e44fa9b1c3ff09220e826ddd333047a36ec9a790e526c64dc62ed9366a6c70eb41e78e1321c936ee0de9245035a06ac90882b703a64ad43a286b70d620a4c138831b0dee05ec0bb82ed044607e41688dbb26c5364e0078d930a1a17029b5c5110de14d9e1f483ff27160e629b1c7d72519204e3f28737105e204a9a1d2f51fe94cce11e8609099e132c266933321ce06f49b0914f0fb71f6c334865b212f44fc61191668fb7176c0de81ad07ca44040b88003227e4d0c64b9283073a12441ff847d0a461f6a64bcc97212d4cce26483ab079e149684581bd07da0fa49b081ad035648440bd81770a4a100470b82ed063607e414a8e3aa2030dd42ed85d6a12f4d6c82e801107aa089411d824722ce12f471b80d3025a1082845d34f21c941061448fbb854a037a690c72702321df461bc16b0b8108f631081930c420f9423a86a70dee076c33486091a424e6c98d8fbb212e491461b823d220130de690862107ca11d435386f703b61824334939b26363eec84b924502e20ddc2eb85df2666422c7c493532082003412f800b046e00c461b53338cd24b3497482dd04e21a5435b87450e3d425e0b884cf212e3e5c883840307d614e49b8908ca12f19a40b8860906ee175c2ef83ed07d2148c29c840321164ba416e86950e493eee334931b0c124e6c7dd9245212d440600f9332a12f19a40b88afb2202425c7c486cf0d6a09c48fc8239186f3f2c15b8c36a2030dd40b892cd04e24b5c9b54fbb8cd24c6c304939b02e2133c7dd8f9723f23f940ee9100a6674c6c8464fbb899205c430483ab15f60eb41f683e90a7211dc13a8fbb212e4ddc9b34fbb86ea05c49a6936b26ee4d8a690c62107ca11d435386f703b618246908fbb273e05c42679333270d3eee690862107ca11d435386f703b618247dd939fa48a08f47ebc01f21993eee3348171099e445c0de81ab273607747dd91f9204134867eb8d20a73b49c49744d2188860fa4201910d1a4240627ebc62107ca11d435386f71fae076a9cdc1c108124e663ed934b8a460faa7ebc44307da0fa429c84092696424c7eb8d21837a34829a5c17125d24d2c11d9397837a05ea3edc1ad0c3e0adc3ed45a385e6168a9cac3bf1e0d4e4e367867ca72305b40b480dea6ff0b6c9bf538f829e021a9c6c40318e14e2e248847aa713205c3225387a37243349c2c403270714e41f542db85ae0b6a9bfc65b0c121c9c39287650e720dca999c4cf23724dfc999538188da029a16dc2db06e54dfe20484031f764d348dc537d8a3e03429bdc31302752086410882f0e6d4de60458048a6ef06f49b2537584be4ba22d1c6b70d6a1dd418f86d305a21f543eb9345107e168c3ad53738436195a9b8d34d26c2441a9b7c40326db12741c3536b95f648947d0536985924da457d90bea6d30b2497290cea6cf2bec7885365832a05da9b1cafb1dad4d862019333a6660e1a9afc18702ed49760bd82b724b948960199224a6bb0c443a1535b848a08929acc49f08f54d5e0e981aaa6ab12441cd5353893a11ea9a8c24704494d3e20183e8a69b00cc007837500154d2e9a58f9c95f70dd457d534b801e49da57dc65b15f54d2624d847aa68f190c0db861ca6874c5c84f53419016211211ec66904794cde39486390c314cce23b83eaa64b100c1c3483b8382102430f42758d9e19e430885ea8327064c1f284750dee43bc13a883b210e4c5e29c83ec907719a430482dd259a09c473283e510754ba633482dd046d4b8e1d383e9075a0ffc1ce5297806604b408c527786ee4a528d5c40907d1384e2018382847b0b7496682711cc9064e11e86f7037a46ac13881ab035a48441909277248a4a5c6dd817b06420a340c94dbb9c264b346dd419385da0b443ea9345032605da94bd145259a429293bc4cb099a49da8d5c1bd047a06ac0d681d3056e4a5c8d592ab228d4ad69809334a55f44fc955c66924c54a5e26684cb037a06ac0d6831b242249de0bd82b70dee08ec1769277250f19a411b52779c260fb41f485390a4a100416887d90b5949c611d817aa4c705ec92ec23b046d491629c847ea45b083c0534e658d6e11fc3a285230e4d08f611e81bd035a325e111817a847b06f41f286f7047a06aa63ac4bd0bba448a3dfc1610f7d31ce0b192ae8247058c0914a5188ba31ca3c2c7770f09015e0b28056947f1de4992483d86f64a1a418c16324891fbe2b887ee904b141463a48198ef2325a407c45514a120360b28a3e9013058c73247e78f02497236cc7790db11b5e3bc86d68253058c094412782c6049a092c163024904ae0b1812a8eb31dd43ac475b8eea1d6a3aac7750ea91d5e3ba8756812b059c04a46d58ef21b5204dc1670135025e0b3809681df059407740e982ca03a2075c16501d503b60b280ec8e6f1ddc39b47d98fce1f623e4c7e70f911ece3f387b28fff20343ff47bd901a1ef23e3c8190f8d1fde41287f68fe320943f847e9904a1fa23e9c8250fa51fee41887fa8faf20c43eb47f9907a1fe22d6c80f0b59)))) (q (q (ReplayFast.packedGroup 6 0xf3c7a84e9fa2a63eac71ac5db079e38a6007839c89a7134c6e081bd0ea64c6c7b44dc1a3024ddc79c4d21a3124aec83244d3894a05542694a01a2f24ddc79a44d388860ea427581bd0356074c0d682b70326121c1f492b507fe10243a286b11c5245e47d586cf001e45f42ee839c894b06f41d5846309a636ec25244d3875605541f6852309a6101c6e044d387da148c0de81ab03a606b415b93350e8a1ac42038443087e18241f68523056e118c0c983e5090e0f3450084d30d9e40b40ee917894030adc37b86a702e2001c2e981db2286348416490a282ab06f426481551b760eac23184a587a6280425281aa9403455c3a98f54894b10fc22184a51c32386c2e044a583ba1d4c7704487a2a6077480b415582aa0fa213ac4b1091505561f2819309920fb429183ab037a06b437b86a702aa09d40b8840703b6428c164914284eb0fb429183ad080206f490884c90326280495d8487080e47ac74f8274890f19bc29183ad09920ddc3048443094a199c24385d7071a177a252c1bd257610040d58193094a38a60ee931b205912968bc8e2904eb129413a4a0187da148c0de81ad056e06ac0c984d31402123c6e0c19322f64c6c8f54a018cce196c8f744d387da148c0e98377037a0f9430492b5087e110c3be8a010ea60774774865b15f61c9426990169403280471e928122b1280632d8afb0e4a454c269c683090d101e333848e82ab1bdc0c984c907da15ec0de81ad03560c6c20380f90a861fec41f875b0ffa1fdc40087c90a460eac2318409056e134c0aa46d19ef607747d6415583a606f41f286a70c9e1b4422680732596055403e8771140205dc0bf81e68da303e40c985970b321c8408b83130e86196c08d848f00661b447d544d3832613241f6857b0756118c0de81ab03a606b415b83a3256a10fc3be84c909a613dc27e86b304e203940b485c084c309843504c378c120e022d1c23b044914962328652849714e41f5853907fe092a265c60915f5125631d85ee878b30dc08a43818cb63702125c3a103b3124423e4197a1624d44867419387d2064c0cb81d9080608f600b8f1a83c70eb41c041d987d206f40c981ab03be1d4c0cb823d08063d520c9c1972116065c11e819307d206f40d584031c2e10247d28401080e06b415b81d903c648441e284cb248a4274125905b244e4a5a125c47b02f6125412582ed1c75132e1e284cb0a49064e0de81931c6a455c2f084031d0606ac18d817b02ee0e0c30e82ed052a07e422d922a832f08f40cb85a30e4737ac1f447218e46172c3904deb83be18a60d586278c2a18a22d1c6270b46007c88c45a39bd6189c23a92450b46176c1e783e907fe10241ce800f1f3d168e84a83e50dee1a9c89981db267605c4966934d04e23e7c0e08409107606b49a385a29bd7189c23a83e50dee1a9c2648dbb03b605c48d58f9f23f2006c7f64627837a06ac0ef86270ea6379e00f8f5c992f176c1ff8409073a1f6e0078ed48ea7062c0bb4627837a06ac0ef84750c4e491436885db079e0fa41ff8409073a003c0bb818b1da91b460de81ab03be0f9437b86a703b64c6c9ce90d88c4f06f40d682b70356077c23a83e50dee1a9c2648dbb2556076a0dfc1e50355065e11e87db032e439c26783a707d249141d68409210e06dc7c885c9269906de1ff8409073a003c7c84197847a1f6c87781b707460df40cb933921d9065e11e90ef078a37ac6f3863b037e065a1e2c52f07d906fe36885eb0a0211ea0dbc3a31bd6379c1be84c9099613346dd90ed032f0fa431d83c50c4e06dc0df8407032d189e0f187530c4d0f1631d81ad0356186c30e831b03b215cc1798197880238ec40386d30d4a17ac2f6819707891f6e0de87db0b86173c64b81ab273e4e2c0f283e908123e147fb91f91f4d4e7e0d584cf22ca07947fb91f9273346ac7d34f85a5c6003c6e3c0191d91325e3ed85c31f0a371c7c28c96a6cf3eb49bb8ec88fb71f6c9b38c970bb60fa41ff840908f612441d08399001e0eb41d38fa6a71745941f49387075a0e9a9b3c7db192e4ce62ed8dc7879e4d9a64bc1bd0356064c0f281ad056e49146e39339192d4e1e1ff8409073a4dc60078faea66306f49cc47db899e06f47c287db217f458c9bb8f309f0b13240de8dbb03260fb40d681ab0a4614e415b81e5192e4bd46e3d0a51b274ddc7804c979ffa4ddc76f423d847a325c6c99371217e371c92281af056e006c7c2801f220e3f94201934b26614dc685f8dc7099e06bc15b801b1f0a441c7f2840307d6148c29c9330a6d31ef41a950bf803e371c85f536182e2492a85fd0bf269e441a85fc1dd1f093ef600d8f8588864d3c7f14d93847a325c6c98f851b8e007c3048fbd21ee09ec87b8229056e0b2400d90bea66749cc42050bf9fca489c9984fbd82e219a48804d939b8e0f3c1cf8dbb0b2210b4221801b1ad6364c8d58f729f0b13246dd84cf1b8e37c600b8f1c9b8f06f40d681ab056e371c0e992b50e8a37c435b4dc7837a06ac0ee81ad056e132426793611b8e3e1480983ed0a4614e497a90be9f0b110c00b8ee09b8f18240de83e908120ffc2ed8dbb1b8e0e74001800f002205ec57d8fbd04a23e126e3cdbb037a06ac0e981ad07aa0adc0de860907ca0fb42918539266a1df43b184491b8e174c33492f51e0e42c40c593689b8f0f541eb9101000e) (q (ReplayFast.packedGroup 6 0x427495ac0171e094ac62cb8446a55f0eb41d552aba13e0064780528ba27e49a600c8f2ca4c7007c313524f8e6e20bc94652118c7617ac3548624a3df07940c940498092008c1c15179838206b2896c33105bd44ae00f91b8a17f155c203509788ca195a816c01f23253ef618082de9ef7195c1b087429e0f0dec94a4d598612082c1b94d579ab2355c1b94dcf9ba2373c1b94ee18cb61a5c3924edb802e3d0a76ac27b04493996367867a9c6311ac32b4e1b838206aa6f5c4f501bd379e24d90669a4310242018fa49027085c32947c580323cba368c2dd25e918a61d98f0c8c4f005c78342b9a4d21d6a0edc0151e6106de0e0804882ab11ec1d684c9075501c60aa8071032706ac31383e882eb37c4873407182aa01c40ba81df268501c60c981b707d6148c03841b7836e05540ba84031bd643920dbc3e902aa18a40aa819302ea077c0f28fdf07d237a46f684091f2247e42e481db036e12ac718419382ea064c15c90ea871b0eb424a42b982ea064c99e417582aa40b40ba82b90cce06f40d583e90806077c0d682b71a42399215cc1bd03560fa420181df0da2455470d8e191f0905d68168155057206f40d581ad056e06f41f4840907fe07940ef81750cce176c1c683ed0a46123420384b309621324971800300323b521c6cff71f4e003c8fc81711dc105d61f4840907fe07940ef81bd0f8a199c85f83ed0a46123420384b3096213240ba92e326ee0e3476d42b9a05a05540de81ab07d210241ff81df0cce06f415c85db079e379c409800f002212c40bd8fb104a23e0215cc1bd0f8a0ae49bb8f7b096612c477792bb1e753dee333848b0736136468d8d171c630f2c7bd42b99c6638c47de82b90962418c95d9182a05b05540de81ab07d2100c0ef819322a605540de81ab07d210240f281df035a064c15b8ffb1f5647e40b883ed2286148c16492f52145405e20184009fd312449924fbd8cce4c042464f8589d60eac23183ab080e0f4c64b407189d6101a036c071000201b27bdcc970b82138c2034f5d8e4e3d4638e83070e853b5e18687429d3f0a9c3784183830601a270bc3b11c25379e2ed83cf1d3d1526138822483b7199c001928307421234245850f03b505562a4801f02a9204e24683990a4630f20c1c30f039105562a4818302aa37c22a4c18302aa4d0a200c3eb0a461234248838683b7152460f4183a69e060c0aa81db08021f6a408c4eb07551f6e00b8f24880310047de47538afe1efa200c3e90cce18249cd92bf07fe1d4c00d84431ad63dcc00784008ea70ea41f68523080d076e0c9910b07d2064c1ff84091f36003c0ed84878bb60f3c1ce41db832610247cd800f07fe44b430483e50dee1a9c89581db02e22bec89786cf090e185430b85eb0cf20eb49aa448782e206ac0ee91f91fd1060e0aa90ef2116064c8758ded1bd2199c304818321da4e6c7c8800f090e0fa46f48ded07fe185420083ad0bd61b3c87885dd09620e82200c43f0801121e0c990eb1bda37a4333860927363e4400781ad03560fa415b81d307fe4ad43b18401079a0f2c2e04401873612ac21685c08573199c259848b091a0e6c26c83cb192d060e2ed83cf2202000c94184ab085a4a2a0aac6f7037a055420183eb0c3e18741c1838702f605dc2b282f90cee204a0bad18302f608ec1238237228905560c98155090e379c353817523560ae40c1801f2375060e0de81ad03560adc3a986670306155c9318f511e090ae60de87530cce176c15c87db08020ffc1f5861d0a4618e42468389095612c4369c6030bfe0ac437844018bb60e8425984b11df24aec7b842b98bb606f40d682b70ea6199c1bd8609257e4cc42eb83ff00060e741d083d507ae12cc2588ed70da6325c4084175832605542438de70cce17840de817522ae385c30481ad03564cc415b81d3063610047ae8407266a1c9426487450e521ac435b861b052609c40fe823924560ae489e4f5d837a06b415b86670aae4274690d263249d05d633381bd0bb605d4690848d0a460fac1ff840926e20e82770c5db074212c484b41758bb6199c1bd86090bae000c0de81ad03564cc415b831b07fe10040ba839c9bcf4c9c8b084d380323cd2243c155037a121c26987531bce06f40d581ad056e3b827a8c2c91e813b8698081829dab3b548fc8ed69db73b5476b800f23f217241ce4ed79d864aec76b4ed59dd24aec76d418383a64cd43a284070992060c35b44d389a63702690c4b30962348264bc5490b8120463338727080e164c2e044d382aa121c26991550da34ddc79744d3837a1824333939b0f8a4cc41ff81ab03a606b415b84d3073a0e6c2ee84ab26024cd439284070efa1d143b187290e86132430d836306260c4435885c102ee10c423385e500e21b423e2c00f02ee3eb40ca8ec88da70db41b1816b02de4caa269c6090cce4cc420081bd035a06ac18d82b702e91296287848a82eb0eb430481d32422199c1f2846307da148c99a87250e8a1d8c39484490c3601cc0fe81e70f8a2044322840709920e9c3588e1d0da617949a28175047e4aba243c1bd032628043a9931b1ecd05562528155037a064c2698487192e4c9c8ab4c978bb60f3c1f48c970ea64e1a243c4eb090d3a7e679839c890f06f40d681ab056e074c95a83e90e8a0ffc20486b10d9a3a7c3a98ed5088618b495884869dab) (ReplayFast.packedGroup 6 0x32b2651c7830efe327c3098ca296eb1e0c3be809116ea3304304863703a633e46754cc1812230d62de85b3088d2dd66708091875a02445ba8c3507d23a6a61ace9b07fe120c7148cc096eb0eb45ba87830efa182431b83ab0992074c7118cf916fa3a3a5bacb751d0e07641d6836f06ba07b461a83e9269e0ffc6688e2926412dd60ec83ad16e939e60de8c1496eb39e494481df16ea390a743ce951d0b4a240ef8e269c472ffc0ec83ad1c4639e40388e949cf318ec1d592890bda132435a817d00e2389a711cbff0fda388c31d8eb49c470ddc33387ed03b21e0c3c089f30bae182475a92891c1f077c7214dc58f1e361261ac7830f021dfc61d8c351a4b18441f44cfb83a633e63bf877d035e4e8c1f64b7d8efe1df40d793a308fd2dd6330930e83b302442f185e106de0dac0ce85e90f060d940e48b75173607641d6835d17fe07b40de8b7c97ff1e0c3be836f06ba110c30481eb0c6d2e6e1b7836b06ca0d740de8e0e95e706f40e08d4883b3076429185e10f021dfc3be8bff19c21c8433086c515e61a6c34e822b1a4a2652579cce10efa1dfc0ec852317fe198438e86090f021b1439082b70bc2178c2f48b9b075a16f42dc8cfb25be2bcc6e28cf9269a130c2108dcd80220e726e2ce23035d33ee3c0877d17fe3384330920e99c3024474583b91a7d2ffe2f1804d01220eb42f08bff273a3b0467c86cf0d52124475e8c9b08f63a9a66ac2291cb1313e9d08e8497ff2ffc62780711cf1313e5ff83b900e234a25ffd2091d0d2efe40f92670eb12ed653984c095e71dfc3be85b306ca2bca5cdc78306de0dac0ce891895e71574926872083b3178c5ff85e90bc60eb42f081d907fe185c5cd83ed27a9120e74d84031ced07661f580911d36178c1d685bd03b2107467c849109063a5c64d847d1d1d120e24887810efa19bc36786731d32198436286c30992120c23c8e8e89071e0c3bf877d06d60d9424084b30e42313c115826883b317a42f185e10f064bbc5d34091875a1e0c3c0877f0b7a16cc37b81d9009a4ec437c872b15e62efc048841d197e156c24183eb259e3a5a241c7830b7a10742d98cbf0ab601343c0877d0922120c5da86c3197a1aa41c38e74812333e467d8ce109220df464d8091099211e41f58e8e812301343c187810efa3354354809108fa371267dc6f70b66156c64d8ce099f316f49418399001e1082670c3eb1d2d2efe3c187810b7a16cc67089f319861584210934d08392bce9d881d90f061e0430b8af314823052579d3b103b2013437c86f70b660d941ae8af301f215841728ce2971f1d1c7594af38bc20eb40ec83ff2762185c2f48b9b0e5601343c0877f15e61d2497d8cf908062e3c5df8e9699f301347238e68971f4ec430b840302f637f2579c5e1075a07641ff93b10c2e17a45cd8d3719f2141c22a872f0ee6200c5c7924315e533e667c840319f534de69b8dcc97371e0c1ce8b9125de2dd2579c6f70b660eb40ec804d27621be439787310bd22e6c2ad872b0bc21e043bf8af308064e7c74b865d0d362ed41d54af38b66156c02687830f021dfc3be8e691ce6102432e869b02522ed43618af30d524bea5cdc5e117352e3e9d8872f0a0e1dcc22a87e326322e3a5cdd2ef17352e3e9d881d9009a1be43c18b8f020e043c5ac832b02912e3e2f493b103b2013437d83ad0bc24bbc5c753db845609929ecc16305f6011492853d782921e342d653b183b22ffe1d68bff18592efe11d86590d3907660ec8bbf0c26303e9d883ec83b34f542f183ad0bc22efc0ec92ef17812efe2f092ef177d076637b87810b661be4309872b1d2e326c747855b181e2e440ec9282a7ab39a41df8d28a7a70b2c0d753d18efe1df49824bbf875a1e043bf8c2d0bce178c5df53cf84a205e29d6c1bb25754eae9d68e73176f4eac735849f1b392ed62d984810ab52e4e0ca8d2894272e4c5098d6d176d2de63c1877f16f2179460b4b938f061e043bf8bb51ada1be464a8c990bca2e4a5dac77f19c6339c2f28bb50df62e32673c7810efe339c37d8c8ea79b10f400e8d80a34f0dbc1ae81ed087a07aa3c9c36506ba1e4c8d382dea7971b3c358528f8cce4a3a9e4c4eb091d4f1e1bc83650aaa0454246800b018a04ea9e2d3651a7d361e6c3801d1d094f0e33b817a9c5b063471653c1893611e29dfc40507d14ef648c891f0c4623ea9ddc82f10054ee640b87aea76f132498353b58d9e3aca9d9c39f25dd4ec66b681aca75f0fbc2ad53ada7563a8c24e8db0a757126c2518da6a75339641648ddca74f13cc1d54db59d4a1d1c7534db386d60d941328c409ae336d43a38db29a6b3ac43a38eac996b0b2c90f4c2b83ca077c6b84b7f8b7a16e41f04b779d521e0c71c8d3516ee2dfc5ce8cb518554e961f0839ca747148c15b8720a7431b3c743539f9d2639e41d88e68a73b3a2c73b83b11d613a060dd81769c670b2c1144d339d0200646994d359a6a3aa40c78e3896fb37b47028e0703be2df268dcd1b1a2637b40c78e049a3738cc699818d1a3538ce0c581951c654e6e31a8770a7170a9c3795387826a04e418580d0a6e316bc28c8513253d2d4e5a980fb15d54d5619d815ca68f0abc07b533b8bba12dc1e6800f25054ce631d861ca66b199c2ab848c8c4b1d143125331a2ce4cae00c8f3aa5c70cd4965c2a505113d3e00b8f4ea57f))) (q (ReplayFast.packedGroup 6 0x1e043be86c504e21e3c3bf8e71177a2f24248849d0d3e36b45e6c23b04be089472b4bc9976a10d41c88bc51c0e2f242f4817697932ed421a8391070a39c25e2c391086a481a5dece7126923aca3c7c391176a10d490385c3176a10d41c884c90b8a1df43c086c31d6a1dfc3c786a925fe2f741f7871d182606b46b68eb88f1f2ed421a836f06ba0e443c0843703e236143c78bcc976b29e41c885c50b861e0c3c0877d234e18dc5da86c325be1e4c2648e5725f23ae25dac3910b861e0c3be91a70c6e02f45da8a790b7216cc27a8c7d240e301c3088bf5177a176c2ec8e7118e23aca5dec78118121e0c6038ea91962178c5f64bb5872202f42e187830efa2ed45de91a70c6d2ef63bf836506ba2ef496f87931cae0b8475c82cb17cd2ef63bf85b90b6613d463e8c0a976b0e442e18b778f061df48d38637240d2dae3558b9c94f302f41c88ea1086a4f3473e4391817a0e446a38a788723170c53c8b7716d618ec30c83ff07222bcc01a83fd0a462e821c8cb6b0c760e440268747173a29e25bbc39116d618ec026874714f22ddc5cec1bd1c192dde31d804d0df22e825b5c39114f22dac2ec8b770e5606f47054b77872201443a38b6b0bb216e405e85db097e29e43c1877f16ee3aec73a849b199e18541c34b77872229e42e287810efa1b0c26492f925be06f46f94b6b99e229e61c88b7725fe2dac1c880bd16ee013431d80510e562e7497f8bdd0b8a1df43c08a790d8613242e485c70b7a176c2ec8e73084a4d4c01a8b891b612e7674e85d91d452dde05e8b9d16ee3a746ff8e2d02ed2dde05e8391173a1bdc2e185b90b660dbc1b5836506ba176c2ec84bf1cd63a8c6ff872b0c3e0ffc2088b771aae4aec0bd855f1b4e08ec5d6c00d025a034a5ceca79173a0e445d086f90c3d2e862e2877d0f0248dc3614b9d872217143be878114f21b0c26485c307fe489c5bbc6f70efe0dbc1b2835d07fa00ec01a82e5039a332c6b68d0c94f30e4437b80bd0b861dfc1b7836506ba29e41ff92ff0e8e36d45bb83fd007600d41728de1039a14ec6654b778dee29e497f8db50e8e1dfc2dc85b306de0d942af8b771d761cac5bf85db1cea12fc24d81c918052dfe756863b0c352dde2e485c70f021dfc2dc85dd1cea3834208817b1ac208ec5da869e94f31e0c3c08a790e8e01443958b6b0bb617647398e0b02ee37541c14b6b809a18ec3c0877f161217747378e0502f60e1c11d84910d3d2c2602680510c764bda53cd3391d5a187c2ec872b1d750e462e285c30efe1df41c8871d14f218842d9836f06ca0d7401d8039006a37940ae82e51b1a07c46b181cd03ca07045848bc502022f2253cc5c50efa1dfc2e183910e3a0ff41ff8b9b14f2176c5b54a798efa1dfc2e285c307221c7405e83fd07fe2e6c53c85d916d74ce47584a799cee3a9c6388ebc87230e4405e85c50b861dfc3be85b30abe1c7c93082b7035a06f46f6439196d6148c05e85c90b8e00ec53c8ea71d8211fc23e84c9175a002c1d58391075a39dc908849b1d62176475e4b6b8a4602f42e287810efa1b0c2648b6b08fe3a9a5b5c5c50b861e4c55ac7810efa4b6253cc5c50b861dfc3be8c30932b03e43be85b306ca0d7437b853b059e157c1728c93170e338a3dfc1e5035d1a661b78365001a0dc409b83fb839201b21f9c03b0aaa0ff21cbcb9b059e06f46dc40bd8b864a3c23a85c90b8e1e0c3bf85bd0b660d941ae869909d602f41708397001600ec01c803507e60fec560927d02ba4a6409c922315e62f845f38ab517c62c2c2b9857d0df203f419587be872f1a64275836506ba170c94784ed017a0b843c1877f0b7200041cb8a7909020ff45de8def00c601840068119098e2b042ec899518f631fc3098bde94f30e5c1b2835d0b864a3c17085c50f061dfc1b7836b091a15541f78ac116d6176413381c914f22f945f0861117cd29e61b2836f03921dfc5799329001a04dc0368371087a4c545bb8783009a322453c8c45016235c25bbc61519092dae8fb899515820d941ae82e10f061dfc63d8c7f0c2231da1cbc36506ba170c94782e10b8a1e0c2de836f0bb60e5c007839125de2e4424680a915e615545608bdf17ca28bc9788b6a8d3317242e385c5091e122c1fd800b072e16f42dc8b770bb21a645bdc3e307551a662e2848b0d3217642e485c7091e0fec3be87810d86002c2aa85c3251e1e0c1b7836b06ca0d745bf82e5039208dc560819d051203849948af317ae2f945ef8b6b0bce02325bbc5c90b8e171424783fb0aaa122c2dc85b306ba131c05f815d0bbe10dc970410d805638fa05ec5c90b8e17141b5836519d62ddc2ee810d04de030467080bc96ef33ac27585c30b8a1e0c3be8cd10bb21a642468555234e4bbc31b87830b7a16e41ec877d1a3626545bb8b9d1742188c5bd4ceb8b864a3c2e485c70b8a0d941ae8237046a0b9406d803b0aaa4f1c08a800b00c20ff2670c3fb0919334697085de821b17242e385c506d60d942ee826f002212cc005848d019a00d40864beb97d6334400785e10b7a16e467083ff274933861f48cea99a330d467583e919471e0c3be84091946358c3048cfb0c6d328e5798c0e97d733ac5ba85bd083a16e42f083d917d6328c660c77f0efa0fb429181ad056e35b4390848299471e0c3bf8cc097d70dbc1b28ca303922faa660c6150c2e) (q (ReplayFast.packedGroup 6 0x2f545ec852317ca35b437b836f06d6284c0d68af3001e2de45ee4a139726284c5f5c39107d12e7e2018e6a94270dbc1b581a514252de65de837706ca0d749684a1397aa2f642918be5017a2dd437b8bbd06ee1e0c3bf836506ba284c172803300164b0c5bc8cab0df22e7c6564be58dee0dbc1b5836506ba05c41708bdd833a284a5ecc3ed17252f5e0d686170e092f565c986f70efe0d941ae83e907da368c97f8403081214dc6b686f91cde356c74e800f1e0e05c417089a8979f191451d8098978b0bcc71d4bbd8f0e2ef25e0cd2d1d152ef605e8beb1a651e1e05e878697734bb43004bb5817a1e0c3c08601030e00646d48d12976330ac6e24ba1838235825cdc601030e36a25c9ce27002e34a22efc4f305110e2e64880fb15f102f605e85df07161df42e187830c6e074c5e746a598c218da2efccf307d2170c3be87830716171431b81d327a2177c5cd81aa8bbf0d941b781c90d4a1e0c05e87810efe32cc2ef85dd0bb2100c97f8d371cde37dc7238b93037a4b0c60b8c1b0bc62fca5c9c5c70b924a525bcc36f06d64b0c0d28bc08bbf177c2ed8cb306ca0dbc0e486a5017a17242e3877f06d6100c97f8d371bee39cc7238a73037a3674137825117a9177e65986a50bbe2de46dc81bd181d2e261c98cc296f30d941b781c9001e170c3c1877d071618dc67292a88f3703f4587478f8f061dfc65746a587d2328c1c5439186de0dac1b2835d0812100c6a7438b817a0e446fe81bd26be0e2a1c8d34f0722176c1f4836b06ca0dbc1ae9265037a02f466043c38f360f1a1c9c7810efe33243098bfa87234bbc1c5c0bd0f061e041c8839300a20e2c31d86230786181c0c98e9287870e2c1c8839300a2188c0c983ad07160e4431d8b79017a171474985db0bb239a474b8bc5070a126c74783a909150e2e1c98b79074602f42e287830f021dfc3be85bd0b6633b45dd844d053a01cc3c786a70d860ea43038cad185a141c74986d7104e1a941e1838b19890f0e22a840307851e3e2de80bd0b661dfc3c18393089a1e04676805116f21e3c2ee85d9083a331497d86a919b22e848fb8403185a39ba3c7c073017a1e0c3bf836f06ca0e2c6628b890f1e00f420481d11bfa071460b4b898efe1e043c18ced00a202f42ef92fb0c0e1aa41d48cd88f1f01cc3bf878317761e0467680510b92176c3c783a919b22f643548e0d032a34ea3c7c5db0b9230b45eb438b817a17242de8421083a0e2c01e85db185a2f621c9cb79072202f42e287830f0216f41c9841d17262e242ef86070f1e01345d88bb519860ea465e86a91d761cac5f28ec0976b02f497d874717ca120a5d8c7810efa2ec23c7c3ad0b8a1e043be878f17630ea4361478f8c2618442de80bd083a2f745dc878f1d7a39dc5da8e1097132e246928b9297132e245f28b92971301342ec8b930b7a02f41c9841d16f20e443c18781176234d45c48bb9817a1d1c37c92fb07cd2ec602685d90b7a02f420e87830b661fb42ad8bb11cde3ac420186f9197d2ec605e85b30fda156c2e2877d0f021b0c02685bd083a1e0c5d886f9171339dc2418b8897630ea45d84b9397262e862ec8391017a3a147494b93817a37f41c98e690f061e045de439396f202f43c187810bb617741c98ba11bfa3a4c74b872b1d362fb474c86cf17262ee25f6c77d0efe170c2e2871d0a4602f43c086c30fda132423f8e8e97430e4c02685dd16f20e445f68ba117ca3af25d0c7470df23aec3f68ba11d452fb62ed85dd17da1cac5f28e1117364f125f6ceab0e563ac45f2c77d0efe170c2e29304872717742ed80bd072217142e1877f0efa18ec3088e931d561cac1c98eb097bf35240ca8d0697b3360c5ebd1f91ab52f3693988049793185c0bd4bc5817a4c247344b93817a176c5c98e92977b3a5c2ef8607075a0e0c30b8bb582f619dc1c24b89974e330c2f4838296f302f461a4a7989360e12536c033025a01ba1c8ce07037a0e447038a6d1d723aa405e8e9518d24c045094a6d8efa17142e1877f0e3e0adc741478f8b8a170c3bf877d07274d2c38e43918bb639c43c187810c0e0eb405e8e131d2902f65208391176a10d41c98eb5017a1e3c2ed85dd276a3aa23c7ca790b862ed421a83910f1e2f143c18e71171229b45fc8c070822357401a83fd0752148c5e48bee94db2e245da8435072239c405e8a7907263ad43c78bc50efe2ef45bc8d5d08224d4c5ee86ab17b203641c3838314da126c2f1881896f30e445da84350f1e39c45bc8a7897930dfc23c4bbd981618445fa4b89976a10d41c88e7114f21e3c2de842516f34d4c01a8dad001a17242e3800a817b29e45da843507221e3c5e285c90b8e1e0c3c0877f0b7a306c60a861117f602f4738842526a600d45c48dac817b2ed421a8391017a2f143c08783182a1dfc60d861117f63aa41c58e0717e2179c0bb4393976a2f141c884350f061e043bf8b79183630543088bfb177a17741c98e071d664f0c6004bbd87222ed421a8a790f1e1e042e2877d0d8a09c473893531b5a11ec53c83910f021dfc248849b1d662f3434f40bd976a2f1421a8a79072202f43c085b90bb6176473884bf1d66126c6004b7994f22ed421a83910f1e2de475485db0bb22ef25bcca79176a10d41c8878f178a2f242ee8eb308f617841b7836b0ce206745bc4bc994f22ed421a83910b8a) (ReplayFast.packedGroup 6 0x1df46b686fb1825023e048808106f202f43c0877f03c60e7c0b885d70c16023c3958eb30d3a08ec1c78482811f1a640f18081017a0de41cf81710bae0dbc1b281c9071e0fc4040877f17ce023c3bf8783182e2ff422b80f90f02306c02880810c1633f41f287730b7207642be85670e361e2c007800d265239c46d68a6f0a161f8c3fc854108ea12742608c028f171dfc2de836f1aba10447388bf9157e02a40208a388e37020401d837924391a660f1839f056e020405e837902e2175c1c782370476020405e837902e2175c305848382f6381a1cfc1e3012202041bc80bd0efe1df41b7836506ba0b841cf84830bae072449489410df624fa241c1e30102182c04884830e563acc72b8781017a1dfc34e823b07f20242241c1e30102182c0488e5705960d941ae82e1073e1dfc1b781c917cd0fc61ff861e873f0e3c5bb808083c702440408379017a1e0c3bf836f06ca0d740f18d6d073e175c0b881c905c224a44d2861313510e7e04881e3073e1be404083f126050e7e04881e31ada1884040836f06ba0e7c0f683f1179606c40d443f5812201443a38b9d03510e7e04880510e8e078c6b687830efe0d941ae81df0c4632541708ab51c85078e0f180bd01020de40b885d706de0d940e481d883c702440f1872b00a21d1c1b2835d05c21e043be921705962b0472d86c30d8a13241cf863b0c46395405e87830f0218040c38091059609c40c28e14873f0244395808106f202f43c1877f19c627d42aa85d71ca60fd49e0861b08f2392c0e0849124822de20f1c091017a1e043bf877d03c61b0c241869d04760e7c72d83f98596089a1cfc77d01020de405e874726060fc41f789f10bad078e05e87810efe0fe4241869b0d3a124411d809103c60e7c1658698873f16e42d98e5b1c9620b464d839f1ca9078e04880bd0f061e0434c82cb1cb620b43a38e5525fe078c2ff439f873e13d234cc0912406089c72d448381223aec969920287f31e043be86c504e20fe49698cd487f31e043be86c506ca0d741708621017a1dfc2d9836f0d361a7424881ed1af6036c1fc84830abe2b04612448381020de42dc83650076044c063813b19b6489426043f99af6188498991fa871f0204305920683b302041f883f90f1d032621a808081232f0404887871d61024604084351d7210dc94481e51b19020604083ff17fd02065de808114260244241839f1d6234fc1b7836b1c22069438d93650f061dfc54340918102284c04880c903b20e3a048c081012207645098081075a0e3e1c18e7683b302045098bbd073e1e0c3bf836f06d638440d2871b174e2ea430981768193020450980bd0f061e041d681d90bfe3ac2040cb93177a02043c5838f0fda2db461580810f160d941b78b71039200345b69303017a0e445748c411b662ee406481370d3201f40364ae981021e2c5de838f16e200343338ae896e32e4c5f58b6d977a02043c5838f0cce004464d8ae989d6302a3c5c5bd0842003c20e438f81022e4c05e87810efe16e42d9838f001e0034260878b0aba2ba45b68cd70b7213049d58ea31bba14e465b4b6d8b7213043c0877f06d60d943378bb704de32ec5f98cb895d316cc3c5855d01020e3c0078b9306de0d9469b8b9f0a7207243c7478b81020e3c00785b9001a13045c980bd0f061dfc5dc92e918824eac3c584031b3a39cc725824918921844625478b8f021dfc65d8cb90f16311a1c8c7830f022e221c7c08117fe2ef45c980bd0f061dfc1b7836b06ca0d7420483911aae0e7c5c893b316f2356c5ef8b75071e2a1e30b861517750e3e5b6838f16e102065de8b9306de0d945fa8081000e174c60081c9261e2fec0378af3125e1024607408197ea2ef41bb8b93017a16cc1b7836b06ca0d740058ae9006200dc0e68bff08122a1c1c883a1010215746ab85390f1d02065de85b906d613ac259808101ee037a5ffc3e917252ba65ff8ae8981f2e4c0388d6097eb2ef42de841d073e1e0c3bf836f06d62ffc5748bf51482067468d8c0d923a246430988f896d7127c23e4ab98b0a0cac952479b86561d6a048ca13177a02f43c187810bfe32840488eb08e373ac469f81951c2103262de841d00062ef41bb80bd0f021dfc1b783652616197c62085d70d36032424887ed181e2ee40e48137182230b455c871b04561e3c3cd8b6b0f061dfc6064c2d972630ae03892fa98232e4c0388de0981f284c73b8483070d032605e87810efe16e434d869d01921302606cc670c263192605cbbd0b720eac245838f098d2f86264935896a7499c3ad4b4f95ce2d3c07d8c8096a3155c08a4ae98b7a16cc2264ab98f061dfc55c8c830f061dfc5a9861316a203ec5744ab997c22ae407d8b0e8f371e6c55c4c09951e2c4407f8b0a97ff2ffc5de4c0789021572600c77f0efa173c2e9871c97f71dfc3be836506ba05c42e785d30e3e043c16f4bf986ca0044007813a97ef173c2e9871d02221c7a5dcc0bd0f021dfc2dc836b06ca09bc132865b177231b255ec61115792fd62de842123f210725f9c673188d2fc62bb812a97df04a41fb8bed8f121eba5f2c63b1d412ee63bf877d0aae0b74390478f8f061dfc3c78bf718221844606478f83621e0c3bf92010f1d284e3c08783017a2ee45094bdd853e142c36b8bd98c8a2f5640b882696f302f424890ff2246357c24f8d429427))))) (q (q (q (ReplayFast.packedGroup 6 0x196c064808d1d6618ec0268e591d76148c2ac847f275248fa046c0c900a2018c32d80550102183494787830f021dfc2dc836f06d60d940e482670352023436781d91c0e18ec60a8c5119da2bcc30b86770722333420c84be83b307640d4808d0d9e0dac02a805100c6196c1b2826706de07243c081bd048e2f4a0ecc1a9011a1b3c1b2836f0392032402a87830f02395c6f9863b1cf1023602a80bd0f061e040468df3173639520c2d35f0c0102360408051017a1e0c3c0877f0efa02343008187011e061411482b705921c842ac8db8830b1e043c180bd0c02061c04781a904f637b2046c08100a2183402a8793011a06120d4c36b00aa0144031865b06ca099c1b781c9010218343c980c9017a1e0c3c08eb51cb62e7470692e5048e061c5e886010c763ab20c2c08100a201543bf877d1caa08a415b82c918c61c82064c081087a01540c280c91ae9061602a8081086a032400e8e4e81930204028877f0efa18343c1863703a601540488793035e0adc3908559086a0b245be8de1099e3722048c0510102183494780550f061dfc3be8e53012218dc0e981af056e0b2439085591ba1024604080510c1a4a3c06485b30b7201543c984f500c6196c7518ea501223a74367836b06ba2f942f685eb030e0eb41448b8281930204028860d251e024474e80c91d4210dc94481e51b0102463c08783017a18040c3808100a2183494780630cb63a8c02a8e531bfe023e0de92e480c7015404080510c1a1dfc3be836506ba1c7438f855905bd015604080510c1a0de405e936080a3023c1b2836f0102015402881c9087a02f41b8843524ae018c1cb8af300761064007806a811f023c2e587830efa01549ab863680a3018c04882cb0102015421e843500a24c347274051811e020402a84350cbe10f46c3808f0b96020402a84350cca197c04880631ada0adc3c1877d0c6e074c3c0877f0e5601440c281a9189e33b467381ab0c2a0fbc0d883928353023c0408055086a19ac048872b0b6616e433284f50cbe10f43c0877f003a30746c58d81099e33720c2c08100aa10f421a8ce91b05018e04785cb0f061df43528055811e02443be836f06ca0d740c2804d00a206a432f82e100aa395c309806280ab0614028804d012202041b783652606184c02a81c907de076202ac09100aa023c0d4865f030a0144026822d0e5e1cc4309930306ca0d74170877d06de2fa438381cd00ba019429d81e5007a291c5f78ade845b0614028804d0c2606aa0d4c091030a01442a0804d017a1e0c3c081a90c262c24300818702ee382a0d4c18500a21cac048418580aa023c0c286650cb202440d4872b1cb21be437d87810efa11fc2648b848353023c0c28665045a06a43c392d50c76186c0d39288845b06a41b2835d011e061433282e10f061dfc1b78c950c4607b461341a986ca0d7404781850cca0b8432c805501221e043bf8eb31cae1cac1658c990f021df411482710d92089c264867508f5061602a8091011e172c04081851d6a06a4116865f0e361cac91885230a76376401d83fd07fe481c30f422d830a3ad40d486ab045a02441148482835308b40c2808f0f021dfc1b2835d045e3acc32f82e103523262117c22d030a0154048808f0ba602041bc87810efe0d941ae872b19320b9401d86790016126c24f8e71002236b2116c091030a3ad43a4874b00aa023c15b8d6d0df60af416782cb1cae197c38d9231045a08c411d867a845b3ad402a8475011e02043c0877f06de0d741168c57045e33745d781ed086e2ec461d422f99fa1e043bf877306de0d7406d80d916ce2a240f68e3902920a5c61d81d526d106a60c28055011e024437c872b073e197c759418581221d1c70780910e8e2e740488747011e061475d865f09060b2c0d4418581221d1c3c1877f0e5606145208b9d182d0616048822f057a0adc047805508ea19bc33687470e9e1d3405e87830f02188c31e863f0d3218040c383f5046209c40c28e4287eb023c23a866f0cda0244395808119fe02f43bf877306de0d9411d822d0cfe19ec24885032452126471d9241052607345d08bda845f023c02a84750cde19b4048872b0f061dfc228822f07ea3252228c05501221d1c0408475132a378401d872b08a216f43c583f58c460fd23c5c7830f021dfc6768c530cea333a2dec0bd0f061e042ff866f08ea023c2e58091010216e425f838907fa148c90b445181221d1c5ce8b7e80ab023c048805508a2197433185bd0e372e3c75d45bd80aa023c2288663012219ac24182cb0e5616f234cc63b1a69120e2418e568b7b0d941ae808f08a219ac17080550cc602443bf836f03922f9c0de8b9d0e8e381a228c0550122023c04087830efe0dbc1b2835d1d42114432c86651d460b84729872b059632543118be5184e3a740f88437176a39f202ac051009a0244047877d06de0d941ae869900aa184c3958ea30cbe0b847298063859607245f4405586ca0d74047866b05c2197405e87830f0217fc028804d0ba60244040877d0b7a16e41b793030c261cac9698be9039a0154031841924fe0f6a34cc08f01221a647548e9d0cba2c2234cc04d011e02445f2865d00a2013431d85418e563aca241c7471cb511466da8ea087e30e2c5ae439f9d6a114472b438f81fa2b72031cb910b7a018c21241e3984e30a437c8c2483b3) (q (ReplayFast.packedGroup 6 0x2e7e0848138973b1db461b87709737019409d4b93855a1a4437a4b91842a02a225bc4b701192e0e23183aa97030c241324ac988c20ff2543c1cb125d2a1600092c6950712741c24a818b361db253fc5cb091d298611b82a1047129363068f5c8d33118433384070d321232525c49d08f9292625784db0911290e2c583fc94370f3c2ed8602941f05bc0b583630b7e0db420e83fa8bbf0da40b4835b02da03742ef80de940f091411347ad82d205b467747a98db61a722d3c72b0c3d0d26093812582924c643d4409382de05a40b5816d00022e0c5bf800d024a283c5038a1b069202bc52493910126045452580fd1722370a1a4c16f02d2049450d816d140e05ac5078b7f001a2e0c000835b1a164e442d38093149215c428280dd0f5a0d2452181491b1e16140898a611499290e0b78169143605ac507835b01f6290c5308a4d0b0a00540a64a7581d629c63d0804e86931edc3dc92430f4204ac1a480ea94c31b0454347ad86820d0c1b8812a8b4f05bc0b48a1b02d6283c08a8a4b01fa363a092cb7f001a2a14685802116fe00345c1816902d605b452d8a61024a03f453f85a70ae22dfc0068a851706366c092816d02d229840b58a5b01fa03ec53a87ad14fe29c4540871315922a0c41b87b110112a060b6816b14b605a4530812501f203ec53a836306b60b92538c36906c605b4337849b04de369453885530cee1cf454147ada4323682092c16d02d6296c5bf800d150a2e0c00081691b1e04542d385710249169e0b6816914fa024c06f412582d205ac0008b7f001a2a146c781151502155c1b4836302da0494337826f0e7a29c433b8a82824b2a140b6816b14b604943d787890f5a1fc43d49319150211d40b48a61094e167c2d38b8102960d1404b4b8182d205b403a8a60950300040b5816916fe00345428d8f022604540b68a5b1706366c2dd85b51b4a130453e8571093604943d8883715922a042ad4ac98dee1c4c5418aaf85fe1cda540ca8502da05ac52d8b8316fe00342dd84c114fa15c4092800102d2363c08982b714c22a0403c81ae950305a40b5800116fe00345428d8f022a1564089816d14c216d40b7835b1aca021c21e8a810ede2e4a542cb7f17062abc5644a8182da05a4530835b0f521ebc98c878902960fdc2c28a81150a18c4582c7190f052b260b6816914c205ac52d80011592044c53a80fb16092b26000800d02da05a4530816b14b62b2408a8a7f01fa2c1668780171b792b260b6816b14b60da40b4836301be03740498a7d01664f6c5384aaf97062abc0108d1e955f2e440008b7f001a2abc0148b0517062e045cd85bb02d205ac0b680df1a2e2e741158ac901622b8426084eb003e348a5cec16902da037c0b58a990b6a044c5688d0f02022b8c03a801f1a12348c27584370ab92e061b4816b06c62e0468e4b9b82d205b406e4aaf86d205ac1b68b91155d2e5632f8234970309941228ac8960b0da40b5836d1a2200a45578d1100520da41b680ad170205b40b480dd06d205ac1b1836d04ca08ac0cd811317162c1407d8db697270cac5424b91815e0e12049c5bb01252e3e38b876e9713005c6814b85803e354a557c19b155d2e060cd8b809707003c5bfcd03002e352a5bec3bf0762348a052c467014902d605a802507092de62c48c06839f00dc0a7813b0225072e0e58361039d2dde104845f0c892dd614f850b01da36fc04c4b7180f20c9c0a64b6d88b215b44024b09854608340ce4af3853e1b52574c01b03b52b7e3358ae904720cc40ae84e715bd2ba6335833701b6057456fc58f091d2b0628a850d07552ade19c85930d821dc239fc30d0e7d2ad619f859b02b92a2623380a8814b083c03f80a4950f163438c876c94df0cf43bf4a478e421c9c32d874294830ce43b6474b8b121d2a518c4050705284e395867e932b4eec39b482d8a6e11f23fcc3bf07051fb623786548fcf146c37a4793a33e0ecc8ca478f89e603823c5c46108991e1e36286cb0a221bd23c1c5970edd1e061d983828eff165c9cd477d855e03720d2c5fd03491dce2c58591091d1d3e1d883848e9b154c203474b8a1e07623a4c3cd01191cc625183848e5f36f408f8d948e3719ac24547078032007c79946c988ca1a9631882110ca91a6628686858b220232336c75f0d8518fe2a983fc8c7b0c3c09b45ed80fe18da2e0c6bd1d3d16f628886f28b5716942d485ab0df60c7c92745b989da198c24545b385621f9a2a0c0ad1019126618c828d2519120e14c86730da911462c983390d821db21fac3110e810f5e28f82b301ed0f161e28041008a28c21e2cab70086283a1cfc21d01510e5e287851d01c10e4e32b865307231d04304838187021d0a1b9c00d01950dc656780ea86df147c37a436b8d0a0c342eb83658c121d021aec3d70c090ba62e4860085cf01bc0348215014d01360268d5885b701347c2426d809a4dfa135c04d078908be0268c96845b013416d41d9809a307a0d4c04d1729061602692908193013494940bd809a4a82048c04d2501023602685c0810301341b9406385960b3c822405585ce0d54174405184da0d7c135404d8f021e0c05e805100c6196c0468e0b037a01340c28eaa809b0144031865b0192023475980810c1a01543bf877d06ca0d7499c83ff009a1c841fe803b05bd0136048805501020144306879300c6) (ReplayFast.packedGroup 6 0x287205bca6306d205bc0b4815f02d60d8c1b6816d1542284418e80b715f21d0c399868b0d122b2c0678aed05da0a5c058850519ea231c5588bd315ea082402787a101de00ac0d28ae2918f00a4102877f94e203ba399c36302d602dc57c87410e86196c0b48aa1063a231c4628a630b7e0db457b829f0a161ccc32b8af514ba1c2c3bf82ed15961a542eb477f82d605bc50882090a160a7c3bc866f02be4cfc9a2882b26321b6457985e315c61dfc0b58169154216ec2df858315e22b161d483e08eff0d6c353816b02de28440b48aa116e21dfc5624a5d82d605bc508836d0b7e02dc57c8a6315ee0a7c28587330cae2bd4104877906c61d0c337816915420c740f1815f13f2161415d933f108e20ac3ad863b0db11cce0b58af70ef20d8c3a087430cde05a4550831d02de284446388c502be16fc1b685e1186e1b64329882b15ea082499f82ef03922aea15fc5b506b61c2c72e8b9c816f05a40b58aa1063a05bc5088a630b7e1ca417982bf15ee0a7c2858a5d0e4202dc2f08733040207ec1048abb158a2bd431788128e671ca4390850b053e1ddc2da815f06b64cfc415881d0dae1a9c5ed8770816f1ca414f850b14ba1c843bb816b02de28442da815f0b7e0db41ad865715ea082422f933f06a620ac3cc91fd016e1b5c91586a70c421dc205bc7290e4205ac1b685bf0cae2bd42f18ae3107220ac0b78a1108be142c14f877702d22a840f1815f0c222d3c39987370b5a19c4339814107ee02dc07547338a1616ec2da816b0b7e0d6c399856f15e62bb435383890ee210745e1c43507b129763bb816b02de28440b48aa103c616d40af85bf06da0d6c52e876d13f216145e185e10cae2bd4104863b05712f0e0b4816b154216143bb816f1422057c5e18af50412117c99f8e3b10561ccc36c4bc382d205ac55085850eee05bc508815f0b7e0db432986210eb6211c99f81fb0c622b1252ec77702d605bc50881e302d2057c2df86a714ba178436b881f1056499c99f820103f6082455d8ac515ea204c31786210eae27e252ec6a703c61ddc0b5816f142216ec0b4815f0b7e0db432b8eaf15ea18ec10485e30bca1844309933f15c62ac45a78abb108e20ac3ab86d51742120c4fc866f15da2b2c5458389097e1cb633282390d822f0a15fc2f30eee1ca40b4816b15420c740b78a1114c6078c2dd836902be16fc1b682bf0e4227e439686570de61bd47578af50d4e19bc31d82090eae20fc423882f267e1cdc14b856f15961a44576472d83c605ac0b78a111a7a00ac0148ae30bfa2ac229ac0291a790afe39485bb0b6a0da41ad82bf0ee21db437886090cb61c9215fc16902da14d20f1c5b502d20d6c0b686f703c61db415f85358d761ae4071452d900a0fc63fb84d4857f078c1b186f70e8205a40b582bf07e2040407f86fd154d0fc637b85b506b61db4353876f02de05ac56d83f10a5a297407e8a0d08be18b456c452d94b2142c14f83630dee1d041c787770a6a14b40b7815f02d616fc1b68bbd1016178441486570daa1cb471d8bdf01fa28341048ad897bf05bc0b48a1904122d121f8c3630dee1d041c78a590b6a0d6c3b7876d0d4e2f7c1f84adb82d205ac5a380fd15b50e3e0b4816b071d2f7e0b7816b14ba03f41938a0d1586117c3178ad894bb05bc0b48a1908be18b45a24a5982d205ac0b68a5901fa297a1f8c343068e14d4296815f0a16202c4148bde857f1bdc2da835b03c61db435383630e8205bc0b4815f0b7e0db40b683f10cae297415f8b43148a324453b8c8f191a1ddc17f829f0a1608245f28cc70f4e4cfc09f82c787ee047c07542bf82de05a40af82bf058e298c07d8b5b16ba28745f38b5894bb05bc0af816b02da2b5c57c8af71422297457a82bf058e2f9e3bb829f0a16082499f8be590562f7e39586d487e31bdc2da835b03c61db4353876f02d205ac2f083f117be2bdc07d8b5a97bf298c353829f0a161b5c41388170c4205bc0b48bdb01f628745bb862d16b12f6e310816f02d628445bb862d15e92f4607d857716b9298e0b4816b02da298c07d8a5c977b1de414f850b179a1b5a1f8c62102de05b45228a77191e0a7c28586d7104e205c5bb862d1919078e1b186f70e8205bc0b4816b0b7e27e41f88bbd148a2f445ed8201041207ec6658c8d03c618c44094bdb82d62b5c1b186f70e8232442bb82ff02d22d0c2c2832b02da29dc0b78a450eea057c2df836d17b64cfc423882b0eba1a9c5ef8c8d0cae17845f28c8f0bee31e422e85091c752f961b186f70e8232440b68a770a161cac36c4bdf82be4cfc40e816d14ee05bc52285bb06d2117c5bb8e3b0bc2142c3798c8e97b705a45a18585065605b453b816f148a1dd42dd836902be0a6c148829f052e2e3462e8c8f18862f4c646845f17b61bcc5c986a70d7a321c3ae8c8b09f24d025edc5e10bfa191463c881b0a12202a5e9c5bf06da17e432b4bd186c61bdc3a0816902d627e41f88bbd0b7e0db43108653191a188c0f18bcb86da0d6c0f64bc18f121f821f8c16902d61bfc37d83f0977b05a40b586f9071f0e3c5a44bbb801e01a25dccdcb081235125dbc4cf26b12ed6560808c97632ec482b849d221d2ec624d849f20990b4e169823696f72e0c5bd4baf8556030428c80f697532ea4697818d1a292ea60c581951c5d2e9e18980bb02752e8628186710da9))) (q (ReplayFast.packedGroup 6 0x6944fc877502de283422f8a590a16078c0af880b108a2e1c0a1452b82be3a4436c852b17990e46366816f02d6283456c845f02be16fc2f085ff0db220a440583818ace1594569921315a902de1c0816f02d6015c07e8a0d058e2b6422f820902d206944fc8775016e15fc52c81e302be0e3c39085691d6e18ec757839115b60a7c2858e3b10161cd441486d8872305bc0b58a0d1a7a00ac0148ad10bfa2ab21c0c16f02d6015c07e8a0d058e2b6422f820902d206944fc8775016e15fc52c81e30b760da40af83630c421d6c4218845102e19142f0838b0e820e3c2b4880b0a162b6c1c086f487170d8c3048a46870319bc41f882f108a057c0b585690e6e202c17c8505158e1a4456a42c782d205ac0d289f90eea02dc0b7805701fa283445d88b90afe29640f185bf06da194c32b86210bc204843ad838f0e4221044239273058e2b6c5e9853515590b1e0b7816b141a057c14f850b0db21cd499f81fb0c622b0a0d2c16b00ae03f42df836d034a1d4456c41a582d6015c07e88bb117205a40b68381034a0b1c56d41a582de05ac07e8a0d1586117c3bd857f14b2057c28581a50fc64c645b841a582d60d8c2b48add034a1d021c0c05701fa16d40b5835b0c6a1dc43b786a707022b6c1c5856915ba069638581a48717015c52c850b053e05bc0b580fd141a117c104877b016e15fc0af836306da38ec40588290daa19bc3a181c9256d0e060b580fd117622e40b4816d058f0b0c50880e2834b05ac45d88b906c615a42b28add15aa04fe3418742816f05bc0b5805701fa283445d88b914b205a41a2832b027e0c9c19189f915862b3457b82c315b22b6c22f802116e9015e0b4816b016e2d0c02b8c8d034a0cac19389f915ee30920d2c16b016e2b5c0b48b43134626842df836d00ae3234329865702420e2c17f862102da29dc0d28c8f053e0e040b78a4503c6057c58e89f90b0a1d6c423933f03f618c461241438b0a1e6a0a0c8210db104861b1839080af05b405b8a77034a323c285829f070205ac56b816f148a05a45a1815f06c60db4104845f00ae0e2c3a087430282048417d81c917c505064d089a302da29dc0b78a4502d22d0c0b5832b027e0c9c19189f916ea309462e82bf00522c245c641218282117c1048e3b06a604848fe80ea828308240a040578412142c14f82ff00ae05060a1814106a61e648fe82c680af0bfc2bb845f0412142c14f8e3b0b5a04fc66383f7023e015a0d2c381016e26844d1816d14ee05ac56b816f148a05a45a181e30b760da40af8363143a069414d8291052e2e3462e8c4317a60b0c64689f908be16142d487430de216cc1c586a718f215dc2848ab88b5305b453b816b15ae05a45a1815f0cde1a443458c87071615c42828994870302dc4d089a302d22d0c0f1816b06c616fc1b6877b0eea1ddc6808c8d13f20e2c38583810cad069605b8a63143a06940b68a7702d62b5c0b78a4502d22d0c0f185bb06d2057c1b1836d06a64a343cc91fd0e6620bc63c8839171a00a44128c870b521d0c37a838b0bee323422f861301362f8c578c03d03a120e605b8a63143a06940f1883894c726844d18169168605ac195832313f20b0c62e4a1d82d602dc56b816916860d8c17b82ff18862be41c5483982da29dc0b58ad702de29140b48b430b76057c1a9928d23fa20bc3998c790b6616a46438505015e03aa399d1fd0f32142453845a98cde1a241c585770e6d06960b78a45040a08245c68bd3191902de0f1816f02d2057c0b58a63016e03ec17888eb143a23a40d2859f0b52169428284ff0a12142c5aa8b57169a2d6c3998a1113f220e4578933f040a08245838acb16b12bc62dd816905360a5c5838b2b0d2216ca41cc5bb06d205a442388390eb21a9c378866f0d122bc2508c5bb0b6a0da41ad86b90de62e74378473382d223a4475816b06320c7c59a82c313f106960b480b701f623a40b78a1d11d60bc453181e306d2057c0b58363034a2c1c014820505361ccc4fc8b1d16b21dec22f8a1106322cd41618b5b0bca2d3c71f809b015602b43ca8b2b24e61b64337826e969f05a40b5836306da00f401f81d11811284614d820500520d4c463879914212c762df836d0ea318b4329473394c60a6c0b7816901f62874102802905e2057c2df836d0eea0c7c463933f06a6047c42387990136168422f875b16b2188432941a582d202dc07d88e902de28744758a6303c6057c0b583630e6606941a18291053e0a5c59a8b5b16562f4c5ac845f058627e43a886a70d7a2d5c2c08759108a202c5e88af98d161d0a3a8c16902d603ec47588e9058627e40b78a1d08be0bc42dd836902be30143798e9f17a22d7439085e10cde3afc39b8835106e205c405875116ed0b0e2dd85b506d20d6c35d86f3173a3a7a0d2c2c303492bde2df836d0c5e194a0d2c0b701f605bc0b48a1d0b7e0db40d281fb04122c745ac86310ca52bc639b8b5c834b02dc07d8169034a2cac531816f143a057c39982f1009e1e841a9879914e22d345658b5906c62bc43a1869715ea2d520d2c15f016e03ec39982f1009e1e8453180ad034a03ba57ac0af004203ba578c0b701f605a40b5836306da2d74571c61303923022565c5bf06da17ec32b4a718056117452ec0ef1423047c04d473382d21dec3bc8b5917a62d6a0d2c0b702d203ec531816f0042) (q (ReplayFast.packedGroup 6 0x28240b68a5302be16fc07687a30f421e24402809b0ace159401e8a9b16722a72119c23302d6015c05b810102d203fc1b18743154e0694551836d15c50dae0b58169115605b452988a909fe142c54f8a11154908ce09f816b00ae02dc080816f02d203fc50481a51546117c104877b115605b452988a903c6057c3378233154e15a41798737106e202c28284ff0a162a7454f8aa50d22284454989f9052e16aa119c13f02d6015c05b810102de05a407f8a09034a2a8c22f82090ef622ac0b68a531152057c1b187410cb608cc34586970d2a2a9454e85d7053e142c2b2870b101627e418f82bb06a508ce1b18741027e05ac02b80b7020205bc0b480ff1412069455182090ef605b452981e302be16fc1b6835b15260bb414b823313f2291c18f860d06a64cfc3cc88470eb6188c54881f100e60fdc01e8421039a2a6c0218c08846705ac0b48a9306c61d0432d816f1412117c455816d14a622a42da815f06b61dc438586a70bae1a0c3438a9d019e2a942b280b1177a18ec6d5413f80ae02dc080816b02d203fc455816d14a622a42da836306b615ec2be85330a622a7c4fc813f0ee21dbc36086bf0a6a2a5430685d70e4a1d0c3498695153a2a4c06782330162088c6cc413f82d6015c05b80ff020205a445588a906c604fc17982ed154e2a4c3a182c78d2a0daa09fc0b700ae040407f816902d615f44fc863515220c6c319862102da294c45588a90af62a7c5088aa5053e05bc50481a51546117c10481e302be48ac2f18a99075204fc744801f1c89069602b816902d616fc1b68653034a15f431689f8834b015c05b810101fe0e040d2816902d622ac45485bf06da194c32b8121154e0bcc2b487770bc205bc504816d14a6078c2dd836902be202c2d68805106e1e9c3f487370cde0b1c54c802b07920df41c78aa50de234f43af8720871f19bc0b4816d02d6294c2dd829f0ce203bc4118a9c858f19bc1c0816902d622ac45485bf06da194c32b8121154e05bc504816d14a60da41b182c715962a94546829f0ce600a4549839101dd0e060b4816d02d6294c284850b15320b1c55241a5816e05a402b810101fe05ac45588a90b7e0db4329865702422a9c17987770c4205bc504816d14a6078c0af85a108ba2a6458e8631058e27e45488aa5063e07ec14f82b8816f015c0f1816f02d2057c0b583630b7e0db452c80b711be2a5c50c88dd0b52069456d829f0702168422f8b450ca62c7431883930c4227e458d838f065207ec17f82b88703015c52c81a515b6142c14f85a902d205ac05b8a970ad605bc50c81e302be16fc1b6838113f215f440585ad108a331c3d385fd0ca618843ad834514e217dc59d802915962c0a2fec05714b2069456d850b02be05a40b580b7152e15ac2d4838113f215f42d6829f02de17f450c43818b52015c52c81a515b6142c0b4816b016e2a5c2b5815f070216b414f816f14322c742fecbdf004217de3d38cc714b90e0602b81a515b605a40b580b7152e15ac46e88df14b20d8c1b6857b0a6614c45a08b1d168a0e042fb86330bfa04fc3a08ae3071d04fe3af813e8bfb05a41d484351676178c748413f8b7616d41b184f50cce1c9409f848c8bef142c0b488dd02d62a5c46f85b506c60d6c3b8876f0d4e1afc29a860d0e4a175c3a186950cde1a4c5928af3167e02b496d45358b6a16fc22384e91d190e0605b816900ae2c745ef857b168229640d28adb0a160a7c46e816f143205ac54b88df0b6a0d8c2df835b0bc20e043b8876f0d4e1afc36b88290e662cec1d492b10c1a14ae72e87430e490e062f080b702d22d1402b8a59034a2b6c285829f02d62a5c2b588dd02de286446f81e30c4204845bb838f10360bfc3d881410cde19cc3098b25070230220d2c5a902d202dc46e88df00ae05ac2958535034a15ec2be8b41142227e22d4c169016e237446f81e302d60d8c2df836d0ef61dd43bb8d01168a27e45a48657057e1d0a29ac169016e23740b58a9711be015c52c85bb06d2141427f8509167e2d0459d8a1113f20b1c5ef85350b521bcc37a8b930d7a1a245928b33071e0be40568297064a20c22d4c2c717be05a45a2852b02de28641b6835b0bc217f4581802901361e6440d86450c42188c0f68b1a8a6b05a40b78a1902d62a5c2df803d00822ce459e42c78b7e0db4163452b82d205bc50c85bf06da117c22e8b4516760b1e2fb8656834b015c0b4816b016e2a5c2b5816f143229640af85bf06da202c40185ad106e490c66387a7034a2d1432b8bd30bee2c0c59d8205053629c20d2c05702d205ac05b8a970ad605bc50c8a5903c60d8c2df8209034a19bc3a1838f0c22184c59e8c09058e2cfc1c08b25052e4cb4538803d16722cea1c0c16902d62a5c17f836906c60e0401e8bf1072302ac137438186c60db40e842c782d205ac54b836306da02bc5788808834b05a40b78a1902d62a5c1b18aaf16921d0c344868b167e2c9414b8af4816f015c52c816f02d2057c0b5836302da03f42bf8a0d034a27e43ba82c715b2117c05b87410e86291c337860d07022b6c344868b15aa2b1c06785650a0a02c44018da124da14e4253438186c602dc3a081a5148e18342e187430cde05bc0b5805701fa28341638ad908be05a44fc87750afe29642df829f0a160e4429585e315a20e040b5805701fa0b1c56c857f02d2) (ReplayFast.packedGroup 6 0x48614d88c6816f176436d85fe8107176436d860080bf14dc1f54057804205a40b58117016e020c09f819300ae07c41bc82bf0e160d8c3a1812102be16ec3af83690de60b0c6e9816f02d20d8c1b681c9142e2c542f18b0d00be35140208afb0706370a161c16906c60db4161412186c605a41b682c302410afe1b1874302d20db46eb863b1ba60afc161cdb7039206f446941f182d205ac08b8021027e064c02b815f03e22ee41b541f186c60db40e483630e86057c385816f02d205ac2df88d3058e01b20afc1bd1b6d015e05b805705e2064c09f808302d205ac08b80210b6a0d6c0af87710cc21c943068dcb03e23494161436b82d20d8c2df836d0842073458742c38b6a05bc0b483630b7e0db45ae8a23162e15ac0e6803d17de01cc22641f185e205bc0b4836d06b6184c0d381c116ba288c590856b17de01cc0f84233853e142c959415f816e015c17881930e8a04fc041816902d6045c0108cf70b760da40af816d0c421d7c3048ddf0e4a171433486670cb61bc46ed82331ba61b3c321864116b6299c2b586b327960c64148857b09fe38ea119cddb05e218e40b7816902da17842ff82c304662d6c5338b2f144215ac0568b772772049a161c36906c6099a119c16f02d205b41198b5d144629a45988b77015a206c3d88a4e846716ec0b486110ce619c459392591651015e0c9813f010618e40b4816b022e00842dd836904661d7c3048ddf05862d2439286130b8a19a432d8b0b0de2376c5a386730d9e015c59242c3858604fc119860903261d7c0b488dd02de286446f8083016e00840b581170b760da41b187430242374c3798b470bc62cec02f8d4500820dac59e405f8b7605bc0b585bf00be2f0a1b5c16911ba16fc01e8afb08490b0e09f823302d205ac08b802106c6372c161874307020dac59e43818c1205a446e840315f6370a1b5c60902d223742df82c795f61072161c02102d205ac08b8dcb027e08cc30481930ebe020c0b78a1908be02dc5a1856b02da297c67b85bb06d2057c1b185bf06da0d6c5a4872505fe1844333865b167a373c37884210a5e2d1c01e850b24a108ce0b488dd11be064c09f808302d6045c01085b506b6375c3b8863b1ba608cc306870b1b9634945a442338cc20d8c2954193827e020c010816902d6045c1c58dd703262d2c3118bcb1635064e0b4816b022e0084041813f07160d8c523860d016e05bc1b6835b05e208cc2b58193144a0b0c0f8807317de00f401f81cd16310b0e0b4836306da2c8c0d381c91631064e6e581931bad08ce6eb8dcb02d22d7c0c9c623032504fe0b4816b022e00846f1813f0106184c1b1836d04661bf40e48b10846705a409f80830c260d8c1b681c9161504fe0b4816b022e00846f183630e82020c05b8cf716ba2d242b586ff05e22da409f82c502d205bc511820902be0d4c3d88129007e010430f413f82da05a453488f311ea0a4414f8b3705862d9a041c02102d205ac08b83630b7e0db404187411bc604fc329823316ba2d2437f862d16d108ce1b685bf02d20d8c0418741004205ac08b8de3027e195c32985b506b61cac6ed82c71686237c46e86f904662d2a163c5b502d20d6c37e86fb11d623a45af82338eda18ac72e413f968a2d6437e8b62810705a40b581170042020c09f8635058d04fe0418169027e2c7458f413f810602dc010816902d6045c1b1816d06d6182409f862d14ca23b44778b6304661d0a09fc6090ebe05a40b5811719ee16ec1b487290e4a19a432d86f11bb618b417f857706d205bc0b4815f06c605b45328b45143e2d8418d81fb053e19cc1a98b2d0f6204fa1b5c083004205a40b58117058f18946eb4083804205a40b581170b6a05bc1b185bf06da0e2c52386530c1a2d142268083163e021c0d38031039a2c4a041cdcb02de05ac04183e907fe100c5dc8bbb1b8508ce1638683165a033c0568d8e827f09a40558126816f00840b4816b022e16fc1b688a9152e2a8445580b71546194c32b8121154e1bf46f1862d0e4102de0b4816b15422a5c08b80210b6a0d6c05b813f154e1bf43088de30e421dc433087250c1a078e1f48dca834b074c043413f82d205ac08b8021016e375c31d8dd3115622a41b187410e860afc5548a470c4618340c98dca816f05ac0b48021022e02dc55383630e8218243a1816b02d222ac0b68a5311520b1c3418a93153a033c0588d8e816f18e40b4816b15422a5c08b80210b760da439486fd0c26378c54787210ebe18243928ddf0b8a19a432d86f11bb62a9433986cf1526015e6e98a8b0c0100862dd836902de05a40af816b06c605b40f18057016e040407f8a5314120694551877b0412117c09f82330c4200844fc838b063e1d043ad8aa7107e210c933856905e620bc40b87e30e6e1914285866f0bc21bd455240218466188409f816b00ae02dc080816f02d203fc50481a51546117c3bd88ab1152057c1b1836b00422ddc40d880b0ad215945538a9d0e821d0c38586828043015c05b810101fe0dac119813f02d605bc0b48a09034a2a8c22f877b03c616ec1b4815f06c60db42f080210ebe1d04553856905e6200c41787370cde1bd455285e5033a2a32010c5e106d605ac0b781691412117c104877b02da294c2dd83690de62a9414f85e315320e040b5816f02d228240b6802114a50e060b5816f02d2)))) (q (q (ReplayFast.packedGroup 6 0x12325b4c2a1055603825b3c5c905520ab43024b63861a099a5b0d28316bf143404646d38b921b4a5aec61313a52d6e0ee81e522f52d664ab89230c26256a5abc25f17592d561658f14969f2b2421240c380c2030c09d42bf8ae20afa399c7750e652ba61bc8ae88f5317643d44b338bb22cca563c03b158d2d360b6816b019a36525a5c12d02252d261558266968f0ddc9024b4586060b7a5a1c0171eb12d061bc92fc8f5319643d44b3f899e4d4a59ec47b074e0dfc1f44b3b876246d259cc4cf26912b1e3068ac6966f14343634b358c0a086c3294b338cb21b6c34d4b318a764732380c7470e012cbe10c80a6965b164c3b54b2b85460a22594c33f0ee12c9e7f88b25802a3caa591c55d0041294e2dd84bf14a51a4e28586928f3b005479f42e386b60d8c171879c964314e48bb4b1f84921e6a58ec21514892c6e92f86d49633451c00d900e962f006c8044b158b261dba55ccab90d852c4e36d80b70c0a086c2924b118272033a587c2cb1e552c3600a8f38960b19645824b0b8eba2c260a68b078f1a211a582c6db0d412c0e00d8fd295f71b6c3614af98cd2491a57bc0171a552bd600d902495e7130435043d187a2194a574c60d24952b8e16590ac95bb0ab42de47998c1a1e62099c30f02652b6e124911a95b306f49194ad783ca354256ac5c509e61b1a569c33d0c6a1e0a3f5c49b0d310f1e3f583c695a3065454a4acd888210bc0464acb86b20722563c55907f92b0e2ae872494a705b41b1816b06d2099c06747998f32153452947998f320ff20aac49d02aa2a0a34fc1730d9a186c394869e892b0efc0ca8494957710440e2933895731b1c19c8782955f13741d54aad854e1bd2554c2c7264603b23f8c7f1094d19f6251867c954f1d7c3934aa5859245e2551c411070d2a8624e92dd08f52a7e00f90ec953b127424d90808fff1ffc41b4a9b842e195a54cc2451f0d2a5e3f281990f862072421c4a310852a56122817889a7007c2694a93854209922f8c6cd0be12a460de87b4951f091c9cb4a8d859206b2545c4e10b812a061d88f488cff126c33f4a7787623c8a538d0fd031e438a525c18d279d1d2624e8749149529b60de8ca694d30b3490d45efa6ca17bc1c14a6784a24e5a532c20f0101298e1d8817719be17be30a85ee94bf14342604a5d8b16158252cc12d0199294e213808c94a3085c10e806a8f3310cc3cc4a4f80ce4e040374a458612072251fc2670616033251cc50d098d28de1808266946b14741f14a3385923a0a517c10f144128b618382de944b0cb40404799882e02323a8c7510f31288e50b826a943f171450f4a21860a04da50fc4d91582122a50ec2c924351a165648684943316bc2634a178b6e131a508c75f0e392836263848a941305b40b580ca91df23bc7e482452021280e26c83d3075527e6181806c932b0cf43b748f58e86493438f467f848e19fa477c24704a23f1233ec179070a17a433e48eb8ebe1b12463c3190f8122ee2fa86c6915713641d5484384a219fa41cc3d309be0eaa418c6cd0cf9209628b86ec90470034068481b801a4872400c0191dbd1a6698888008bfb154c34c85fc9013400400b8ee890034abc1c2467f870e2f2433f47d985963a0a3d5c2cb24351e9e1d983848f3b157c010479b859a089a3cccfc7094640c23a8c49b093a3f223a4c3870a460ffc1fe42bf8a0a0afa0f8c16503e108ce0b282328243059c090473382c22ae2384c57527b109ae019826a87270c641c942c382ce0b0a35fc16716d9126617684988d670f2c3a446958a122942349c165147d14be230852e84eb197413a46838c1249522a0c2970a810d762ed835c858f142c163466d8aee2aba321c5dd002212f494141a18cd6123a0cfc1a106ce067a320c01d15d118fe2858af28c4b003453645fd8c1a18fa2fbc66124911706330866c8b670ccc58245ab861e2e6a2d4c5171725168619f8a808a6b146c2d9436f85660dba299c5110b810e7e239839e8a6319ac11b452f8b6e118c1ce839b0bba130a295c665050a08d21fdc65f0d410f2628385e30dad0ea610581ea87270bb414687e0872308341c7c33503d50e2e1b3836127b50e06076827f0fa21e721b5c58d0edd0b1e14f86d685870bbc100933e857f02bc134c0ef095249b43cf41f18a160a7c9564193806a0ff20afc1bb02f504fe3849100824b198c276848e80eb198c274848e80af1d1c35b402182d205ac08b802102be0d8c1b681c9027e00f403a802102d6015c0b78a2f146e282c18e857f0ad60bc40928128827f01d4010816902d6045c0b783630b7e0db46a281cd038204fc2108bb9146504fe0b4816b022e008403a836d06c607346a281c102de28bc51b813f0dee282c178856b00ae15fc18e816d14060da41f2860d0a8a20043ec87b305a2049c11080ab015a02bc5168a351dc209a209fc16f06c61d046f186fd147101d6010816902d6045c02b8193027e372c0f8803900e907c61ff816f02d60d8c1b6835b07fa183430587411bc61e0c1fd816f02d60d8c1b68d45039a01040e087ab15761be455f413f87fe05bc0b583e508062ee46e1806d001e06c40348031027e359a0c9c16902d6045c010815f004205a40b581170326078a0d2cbed013501d603a8d66832705a40b581170042064c6b381ab007205bc0b481a48327015c09fc0790355) (q (ReplayFast.packedGroup 6 0x5c2218c7e804305a40b681d1072a037463b806d004205bc0438001000e002401b8363045628241b683690336078c6f480171a21078e0b581bb03c60f1468b8d0f1a16047c0bf8ab2878b05bc0b5816d03161cbc505802914ad078e0b7816902d62dcc5808aab144e010407e81e2872b0e5468480171add0e561b6836903360d6c0f5839500da008415b816f02da32946f48d11003e07740458df9145228140178a2b079e28f21cac1d118ee05bc1b6835b03d60e5420f93bf1c4a349c1e28dfa883f05bc70c8d1f1bea0f160ee8548872b0db41b4819b0b7e00f420f8c771a1235ac6b78d7d1aee06ec0c5840516dd0d8e0e8806d004216d41b185bf06b60b7c2ef83c483a30e540e84a53837a187a515c18b031e380a1cac16f02d20db41ad839480db05bc0b4836d06b601b41ca81d085c7322c6bc41d183a20b8a2a4c08b037628aa171cc7b1add074600d8c7c80db01b42da816902d607442ae855b25924b3401b8285190e323400d80711b1107460e887ad1922007c0e8c7ad192a387a036c1d105c6004c0368e491ca231dc2918549001e48846a64549802605bc0b5927b1a9a10249a542e38aaa1564171406d802607440368d4d0a464b14728406d8a4605bc0b4816b06c60d6c019811305c2156463b8e51187a01b20e8c1d1002615220e8c01303a22c8c21b8d73002a34722d1c1bb0f69152672680191a390e5601c8c79010d004e009822103a30da40b4835b02da4e4406e84ed0511033e1ca848c8027033c64b81d10026033c1108be10a92168c0088a528b470da41b1836d06b6365a2a4c0cf03a22f8400f8c9b169907460678013003e38f2049c3e12505004e06783a3195a033c1d1809302d205b406e80df0d7a074433785bb0b6a0da42df836d0b8e17242ee85d907b2195c0ce8b7d0026221c1e2d2bd0891074604980cf192e05a40b680df099216fc2d18001006600ec21081d119360e820e8c01f1c322cf47124093819e0e8c2a48cac802705bc0b6816b06c616fc1b68093007a004c21281d101560f146508a7b193e2e5c2f288188a9305b40b4822101be13241b1835b05be0084291847f157d033e0b4816d01ba033c6558d9f0a923264110836902d20d8c0b68cad0cb2037c35e8265190a124424e86a10bba3982656c5bb0b6a05a40b68dea995708842ef45a382d205ac9138114819f32640b4816d01ba09c464d816b02da168c0674ca3822a0b7a2a4cc99044205ac0b6854914a600440668c9b892232160b4816d2622037a2a4c5491b5e05a40b680dd04e24d446c84549990a05a40b6854901b92f860b4816d17c2037a642c249048a3822171c2e302d205ac1b1835b190a0b8401d811285c716d41714c999a56005c7154abf82d205b406f84f31c56007c73d4abd957a2afa315c6c50c5617fa649c16902da324a647c4090382169a641c5b502d205ac641855b006e04525becc8f16fa398264bc01f1c55325600c8d1699270a1406e4c91802e348a647cb7d1cda0ee468f4c8d80e23902645c01b1c3d2e165c28d4a990f321c7124c8986ee2be2643c01b1af9320e2da836306b6320a642c5b506c60d6c170855b00412c8e2da836306b62c8a641c2e50ac20082640c19b0c052c8e16f8b2298ff006470f4a118cc2284263ec0171a1131ee00a801b1a2d31e621e81ec96fb2df469883b31cfd31de1b1836d0391319e2dd85b502d20d8c2df835b004209ac16f4c6581e612ec06644b989720232631c33305c931862ed860498bb145c9be4c578a2e122a629c77118de164c0d04c518a2614642454c4f843202a2562c4631589312e16782cb2111312601980350ac1311e19a832f06ae0d5413782650cbe08e2622c33701c1310e363876c98831c3c2d04c3b851a088c12b4c378b021bec3ac92a30e6d0f0e283802d0bd20f0c04c42d585aa4a1a598cc3721922cc48e54c37986e474c29e90ca986f14e429b90d2910f0de4975480390061fec2a24883986a1f0e4418887001506660cc87c31055221e44081a71109220e44181a7110d30d644788910015299619a8a648fff1ffc39b48df91ba237c0054c3180b604e2616c37f184930ae193814a944b0a845124c298cbe08da613cfd5204a14f48194c25984a309c29c853b237d309e8e1853d2379309686390c30a6e430260fcc1f2132424429b908e983f44a429e853b22412ed65da844e983b28e460a4c1ba2a210447d44c17a31a429c29e917096432c848bf90a30a7a45b2590cb210a7614dc8504b21964242b260ac66b0919304e1f78560982313b414280e4981f303c8a99159093e416a607cc0f1bce4182607c4a3093a45f2140c28118170aac06e4c0982260cdc11c4c0785da3002602c4730ca9300e332823898030a549a24bff817204da3e4c7c9108d2ff632e848c97f70cd4108808097f3170434185f7054e176c37a4bf58a1a1a12508c60914212fce308897897e3039c0704bed8a1a162404647c1851e1f025f5c69b061a09925b6cb6d25052fa64e98a8717cf184c4e74be5854e03825f1c2a101c12f7e0b885110dba2f325edc60517a717fc5e8c21b03352f36375851f01c2037c5e5c33705112f262cc80e49787067c48b4bbd95924ae25ddc69d0d361b1c18582a1018e09925dcc2e1065a03925cec05517370b841988114972704b408a4b878b261c9a5b6c3a10e96) (ReplayFast.packedGroup 6 0x343678b82451ddd33ce0b88cf29a173d041d88f429a13091413d8efc95d305c45744d07831a3cbc1d88f309a07340467d8a77048a3bdc67cc18d1ddd29de78e8a771e351ffe374817105620ab415389811212258c68087ff132e088c679ccf91e311ffe15689630562242437486eb02e20d7c1b3835705be0b843ff86891362072467947ff8dee03e44b1866f0ba6172435189bf09820be423a8557137215a43ff85429a0300a4017886099ff164c38e4cfb82e233ec3c98cf899fb141428489b099f305c467c4a818f263d045408f428f271e4c1dc83bf232533ee0b88f1921ee0ee487e4b0f82e22c3c494897f132e05cc0178f191e5209ec78b4b0f82e22c3c67b802f044624ac0b98a70961f05c45878173124e088c67ccf2d031a3d22587c171161e3c6267bc901005e2602671cce3011933d62ca84f499e724ac0588173194133c605880ad118133be01e81c702762204022887899db01fc94e4ceb90fa05f44424ce9924601644594ce7811a33960708ce38b2a0372666c17105463332595c17116552c1e0a48b070eb133862c1858513d1337633a82990da9336e0b880b904c9336607280df065a4b2a66bc00702e201541978a7a894b174c25244af8ba612bc2454cd58756137c25b4cd1969a311c0f64ccf854a333619c8288999708340f54cc989be331a252c5150949331e1d58591198b10b40464cc382e2037c97180e49983174c271858b091d32fe2ea8003000e01a405d812d253d32f60cf88fc997302cc05888789963000c003841708ce01a263fcc7f124932be4fd89df0cea25e25f5c5d30b9205c402882ab17d532b60018007134203f446f4cab8b9211a423585fe97a7067c2e4851d055e2f4a650d049209a3bb482a83bf031e242264fc3dd1932327c78d8f1d0762326a64fcc99031e43941df8c9b937a17944dd4c999232246c2f18908992f228c449887d0bd23c8c0168848992b000c2e985c902e229140e480cb06be0c440cd8875137e1a744bc891d005a28a2622cc4502b9324e59e88b0991705c46454c9183823e22646c1c11efd322e6258c8a97632ec4885912f0946414a645c171220a0b2484c4c5598aa049a643c62d0f0532160de8924950f07142048a86990714f463e4c7f926602cc4584c7d859e268263dc303038d31e6109819a98ef31dc1228251236531de840824720dd319e2f0819e987b0c44601c21703912fee00180070606072c034821503912e76003817117392fd603481ca97db082c0f64be198aa19b25decbbd1f720b247c74bbd859e0b2c7c64bb5837a2e867ca84031f312e5e0de8f88972303ec5c4c3530f62049a5c2c9a90c2e266a5bfc14f02252df600f8b3096df26a44d3867113392db6460837f117d27ae30a89ea96c300fc020892e8fe315ec23b84f90fe220125afc217038d2c76001800700d22c740374b4d82e20d841b38264967b233430b88be96470cc47de4b0189be2b041d5851b0a3a067c47c8af7072e0eac28e88810a3624f414f8ac1126613dc2d785b702e20a8406f833705121a9c5808857005203b48fe8829174218fc49f866f16c52c06001817100fa057405380a306c229641324af7833e23e4440893d1266174c00185c902e2249435080d10cea02c45149057032a4202574cf371eda09ec7a44acd853a179436b4abf84120262559c07d014d2aae00884b3002505b606f80e50a3205b2553c14f01bd29f660884ed04d604440d04a7b822a0c141704a65a79213ac41c8a578b162e0c0464a3d8b1e16540d04a2b862604da514ca271e323c9c1248eec944f289c7a582511de1289e12382451df528967b58f23048e3d2250fc6610c122a9a507c46114170f541ce4a098b220e74230872e940b297424749af8b3201f4233815d06b2029a3e1c7c3186a20644d347c3935e1f0c0d38819127926be442881912b11eb62fe83fd00b60332009c01309151e664d689af0bad0d6e2e293c909d60d6a009c01316d91d2e0098a648e5f004c5b044b9802612e2359c01316bd1a160098bfa8bfb004c5fa45df80262ef22dfc0130d0916ee0098bec8b6b004c512454980262ed225bc0131599107e0098798878b004c2fe4395802612da1b6c0130e950da600986b2809b004c02642db80260b6a136c01304d908be009822e845b004c11641d9802607620d4c01303510616009818486c7004c95c409180260242046c01301190206009808086b7004c2c58b83143e0232171c68d0a2e0dbc37a828301c109ae1428c0283c701745c841d1829e317c0b7c0df02db0a9407b416b83762a320b4c17115d101b60ee8922804302b453e4013802601b4010816918ce35320b4c1d102d605bc0188c8702de05ac01885bf0b6a01b42dd816904d605b406f84c903c636f46b7801d1c3e1eb49228e2a83c705bc0b580310b7e16d403685bb02d209ac0b680df0992078c3d6801f05c5078e00d8d67248a35fa0b7c02116fd05ae64981710b7616d40b4816d02d605bc06f800b06f613d20b7c16b03a200845c2800f141d05ae0e8816902d601b408a8171004205b41bb87ad0016037c264835b03c6352c715800f001a05ba1adcd551d1a003c0068e6726a636820f1cb89001e003457b816fa48a370c9a98d8e804307441ca8013004234746938d17192634e400f8d230f5a01c4641402186da0d6c01081ed072a))) (q (ReplayFast.packedGroup 6 0x172c3658597066618cc5c74d9b848a46bc24e91968faf0bb411184990fae0b426cccc0f03162ec26cbc1ff05ea0d4a6cac29101d531ce2b8803f05f631ca567c0fd024d20ce39b8833094d107e01a841e8b6b0c042da4541815a0bdc2a08acf024d364638692789b1f162c6c6c46101190f4630283d10c01362e2c8872e9b1300d41e24b378a2e2cda6c3c2491da936161aa836103d51bae20881c10c3d098632d86eb097609826b7cdbb079e16446b74d83823604546c0c305027535fe7c081c5209135f632f85dd0d4605c41ba80111852034c183810b02711e0620887809af701fc9164d79841a4a6c0cd4d77837606aa6bac2a105120d541334d738fee21026b8c0ef05061b1a6b7c011073a4a0c23084b89adb166406f43e38756037c07983e28c5335b41d886289adb4e548664a3f947e03426b5c36106ce099a6b3c411070535961658bd69abf17142aa8d5f091d358e25a93349ac34e1c0664d5f8b8a170c2aa803b1abb17f42464d5b8a260332588c823162135660d4848a95bf29f456f8c108b4f10242d34d2f8b0234ba693c5811a4d355e10d82a301010dc6057857106e106963d2803f034935563af86090c6d354e07d812699ef0d5c67b427f851e05f413f4acd8cea34da562c50f158906662f2819915991f263ae87c903cd353e157819a9a9b15f419286ab0eb24ccc36b41298aee0bfc0944d4b8b1611326a4c33d0ed9286e2ed923514360ac46a3d36b1b753516287808c9a870dec1bc858d0ab534fe22e850900560a5c0568e3e957f01040568ec294772ddc51d8abe86a31e543c487a1100e0d440764d3d8562020269dc65d096a122a22bc7750c46115c95345fb843617ec3f64d398a020dfc93743c78bc60f1c1e44d3785321b6269ac6890de934ce10485e3245517ce2f9865686e30dc40934d31863a052a697c6a90eb134b634486f0992306f46484d2b86be33ba65bc07915db07ec04c4ae7996e2bb4572856515cd2bb62b3856d15d932de2b885750ad632da66ec50319b9203e23b857b0a591fa607b808d054a1644072470981f6160c38446bf8d7e1fa44074a85950a4af20f1c46d03c527e618289f89a53147c15986f09a4f1abc3ac4d258d724daa55fc45f157d348e0de81c11f2d347623092849a17117414b810c9a13198c272848e99ef02ec07b40c988c20322677c3610335313e5ad8ffa8fcb070441d877f8dfa06b2374c467189d152656484eb086a10dc2198549091103be15382b319ca0ac415382b30dd2222c3728cf701dd1b9628d8463011903be15682a70dd2257c159888b0dca03bc00185c902e20ac4145835f06ce28a462e808d08a6119c23286030efd1ba637280ef0006172415882ad054e0acc374808d08a6119c231846508c21f94301839d19ce33bc42d89751a12179c4b14d09840a3cdc5878d0382fa2512677c00302e228a406884bf09da0382675c1711112228444985e71449339e6808d1d1091338e10381ff1275220e001800711052f3e675888a973f0bb417c89a88c5f18bc0f64b0f86ce0d5c94e81ed00e618845e74af18b92191c3014897a302065487747ff9e5a3cec1238f168dcb1ba437282b101de172415382b319ce1f962db846308ca180c37646e58fca0ab415888fd056621f40778171054e0a2c1af83670dca339c233846308ca11842298853121224640908a290a1208240e380ab007a38fa3f2c2b1056621f436f82b3054e038437482b3054e338a374c2b3054e144407046df88ce118c429825980562422077c2b30dd60a9c672808d01de0ac41af836708ca11840e48121921a246430a88f881df03bc3a286df0dd21bac2e98003000e173c15882ad054e0acc145835f06ce0d5c12c8ce708a616c4233846308ca11840908d0101c203743bf8d0901a2032c34484b509ea072425b806b02ba2e7c083871d161d1dfe6808cf310ba26044c682050a12179c7918173048a249c5788e3e8b3f0914791425992be2224673846708c61194680896304b225d2077c6df0dd21bac15882ad054e0acc14583570efe339c233846308ca04840778d0112c625d412c895e81df0d5c14582b3054e0ab415886eb0dd21b7c3bf85b108ce118c23281211a0203bc6638771138227dc4c982598bce2ba2077c6e906ae0a2c15982a7055a0ac437586df0efe119c23181211a0233cc2e4800308c20e7412c823f01de27044c98d0715d109667948f1714ee09ec4c0412188c2119c1598cef112d03be36f83570b621dc43108a6f0b92118c0018461073a119423386e90cde0a9c1458d01024203bc0558d091a062602090c5c908c6000c230839d08ce1b7c375859f09fe142467e89b50ffe12d462d40ef9a0203bc3cf87a30f9a205c12c812113021f944c641219a022ba4683818d10c2252c68c832102411dfe00185c902e2240443e88fd123e05941b1859714de1dc42338463085a119423088fb10a6242448c839d064207ec284802b14ee1dec5748d0b048a08fc3bf4d1f89021a8a538ca71031606548a24d1d805a224a684cd0919e5346e824818f20a933be15982b110fa0ab44448003000e0d7c1b383ff1a361a24068889919de0724440806b02e604ec65c8f7e9a370d7c1b388a50c2e07244404d178c2e2472689c1c900d5344630a88709a1f063478f4d0d923a243430889189a13343413d8d091e51) (q (ReplayFast.packedGroup 6 0x171e2e885c70b9a22443aa892d0f32242c4a68863138626dc17a829502ce116427c8dde8eab1404428875508aa117443348918ada15944e6485186ea0ddc4908de712851d563ba87550e662114428888d82ce202a159c96512da25a44be88d90a0211542b6873285632244046889105661bcc446866f06ca0de41ba841d06f6271c49a937311861744345823706ee266415882710d762a04489897314ed244e2bc83750ba2173448982291c660b247ab8ba11e09244e1ba8377032a0ee448988ff121e397c73182451a712e862a8872685630d941bc8375083a0dec44889c7126a0ddc1588a81a2564552159c2b3054e3392446c36506f20dd420e837b1122271c49a937306ee0f642e8868b046e00141b786f501a20a9c44682b112da23fc6cc8f52938f1a2425f4935a6e6230c1b2837706ea1a2c54d89a31bca24c64d1893102e625b41bf8968926324d41bf89309347244c1bf890e92e70dd41bb83b9077e441a158c891138e0234461868b06ca002454089730562262e2cc811a85630d9444889c7011a1a2c4618a810ba2350c2c482b1134525ce1bd83791316158c4b94a818ba217343b18a478b161c9a4d1c6cb13451d8e3b0876313471bcc1b3865493170dec1ba837706f2262a158c9a3056233924d1c37b06ea17441bb800906f21b2c2ca8589143e046c4b9898b984a0ec4598497392e6268c111898a938f0d9434588c30ba208dc4ccc37506ee2a02461c36506ee0dd444883d91332195c10b8211125a069c4a648919122226c34583650ba208dc461490786ea0ddc49a8de71225230e2888bcc9123226c28f851117ca1bba446c37506ee28a44838793118622341118890920f0dec1ba89b31bae242a461c37506ee1e4c01789070446240a44dc6dd1ef521ae46189b31136271c4b6891310d600bc55f486f9b3228a2345c68b1dad1d4e3ba92a686cb0d940b8809307c30c34156409386ca03bc2e9800307c231743798d35011a03440698bcf0126165406a86ca812703bc0018c5d0de6023469a80d3179e15e437a866f0156193c21f809307b21d4c4b5897b12c6235c3ba81611a72259c21c841c8127023421f80030b92024a3a9c08d01de1bcc21f8bcf1a6a15e41ec86c90b22162c21c841d0c420c4c35380ef1be630f400180070b9e05c432b8741148e0d6410e8a510dee0b7c07c87531bea37dc6f5893913962e844374df79362379c4994df5907e1edc3aa88f712ba2dc443b4deb8aca1fec2a18477126e27244368ba182e6010c5d04753923e244448a8ba3122e234447d832908ee1d4a6f4c1611a712f3e3b08c3e87c30d940778df3187a000c2e483e1179e37a428885170a3e146c444888110fa0eac9418de7112537a607786f3011a1ae435d859b01c92f3e07780e7179e1bcc04686bb19c9379e0b98de4979f144407781711bce039c2888a9d8d7603821f0c36501de37cc2e980030b9205c46f483e1179e37ac28b851b0dba122c1d592831bea37dc514896b12c62ec46838f53153a3d9a6fbc0030b924a0c0178d99136137d600185c92506174c2458c3d11f224440de8bb09bd72f3c0738dea9bdf340467c4bcf81ce37a435e8df48f0f02b4057896a87c30d946f483e10a3e0dbc04684f11bdd0f861b28de901de37cc61e81711112220443e81730cae084410e83e10d7a37bc37a8a290a36339a1f0c87d01de174c3c386cb179e1b7478b808d19ce13bc1f04df581de174c67287870dba02326f9c21b033937be6f480ef0dba03dc6f54ded91a62dc442b4deb9ada02326f4c0ef02e216f43798de7979a1bba6f2ca5b14ee0efc1d99116978f07fc0fc8bc69bc73c74570c01f1e2d296e78d910d031e4392010c1731dda008457080b114b50086059802099f33bdc67c8eec9bc33b1c769818d1d9134e622a856d1a710ae63ba82b894d714042848a6a904b1a2441242b18a3e0acc37941a38562068a6efc7750652160471d424f88aa14042b68d39049e38ea6eed0f11e7606548c14ddb9756225c79c4bab831606347b4467b848e19ea343d1f120fe127c8f545f39eaa3be42518f7086cb17cc1b0874317560d9434386830c9d17ce5d583650be61a0c32a4dd986fe41cc1d58ef3077241c26ebcbb118ee06346074dd588ee374e829907d048e41b26b9c3250eba35cc26a4a999f422a647db4bab8cae0d843a04681837a3e621b2cdd3174a1bbc34085d70cae193c1b08364974b0d9c32b4b538eea0c7c5a98c0697472e8c2b3856d17552e8e5d285651745374e34385f306ce1bba6e8c7130e810ab6156868b04cd2f86195875881870c2c061407797c204a2011c02303f601dc04c4dcf8a9a1b921b6c36d0b12003c20d872e9b9706a41ce473187621cc25e8c6db0b8602dc5e886049b47198c6d14bfd89622ff26e4c5db15550dce09683729b8b00e41e24dc389c602320d2c201034936f601a8d1f88ce18f6034863d00d5141632e87131a3d0e2e1c585b484d31414134468f8b8a1b1c34782349b73176c1d58a0f0bb6362a067c5dd096219741cc80cf250536de9418db58b8a122a6c0ca851b024bd2662c43f198936ce1d58b83072e02326bdc4671af536c612f8b949b5f16242b046ed98ba1bb26d6cc5f01ba138407b4dab8cce0dec9234da78b6e49aa6d2c20b0391368e2748da1891e367e2458d9d9706162c560808c971f) (ReplayFast.packedGroup 6 0x3bc2e9871f0e3a1b2c196898901be147c35380030dee02f42da81ed105e14942c5808d0dca114c5c1839d142a1b6c25f821d139a290c156879894872d6451b8623127528de30a861713e9285600185c9073a06744e189b30c46273631489d4936726cc4a749c3923226ec49d8de712e920be2e986cb0b9e1c7c196840d0c4207b493c871d01be147c2a9822f08ce2e0c0038621138510362e7927901de174c38f871d0d960cb406f851f02e210342a98557045e0b7c5c18361105e1bd44d181ed08ce001c4e1c08703e5268e32389a29367248c30b895a905f49e406f8d3b07ad14d67be8411203511660b88a36881b17242e7927901de174c38e80df0a3e000c206839d0742116437a84c307aa162c25c4459800617241d0927901be12f41eb440d8dee49e42e785d30e3e1b2c196871d1312116420680df0a3e14d457d8b7b07ba24ac324c617137d14d693c85cf0ba61c7c365832d0e3a037c28f8003097e14d41808305136514d6077800302e2099c4e1440d81de174c2e485cf02e21e64471892f13a6338417e882f0cde14d451b840c88b311641d680030b920e742e7927901de174c38f871d0d960cb406f851f02e21bd432484bf0aae08bc16f8361033626de23286028c9349e42e986cb01de173c38f832d01be147c37a86490b920eb438e89b70c06066c001817106c235ac4e1c2df07ae043c06949b782e214941b0864d05be15440464649800617241d6839d24f203bc2e785d30e3e1c74365832d01be147c22c86f50c9216d44d18647045e02f428f84bf000626ce06983d6934735540f5858b133310c404646498b921924301820d1aa911662e785d30e3e1c74365832d1312037c3538458931305c45a2810f17f5116633785cf0ba61c7438f86f713123384417845909f6279c30b8936905f05c44ea89d30656050c41f8845105e1ef43368149117e03e4399c30505bd1166399856d0ae611644ef80bb145d262646988f30c2e238a485c8d30c2e23ca399c4550e6618a64a0861713fd11662b985751199103647189d5121a259c497816119c20cac14a81ff05710ace2088bb51bc20ac60168856855b2714471890b13a90a9e35382b30ebe11642e086dd01de03941d580030b920e840b886f70e720ab44cc82b11aaa08343148713054e25b420689c511c621944ea89cb0a0211742b28732854f2434488892d1746245448f8455054d18a62e082b11aaa08340fa875f0d4e000c2e483a10dee2624314896d08aa24444968915123e15b4153c501054d26660408335212e35524c4c75f0b821a9c37b81f505623554206820d0c510ac632582b08c53238c4e489d5133624344b381610b062d4a159c6a701ca0eac00185c90742196c24581710cde262415987610d761a8434d82a11b221ce4387826501be02ac0798cdb011a2b9c2298629136221844da89bd1372059c3bc87f08c53001c08d862916da125e65680ff01f623a2159c3ab08b22664159840d13890ace1bf8501092e238c4e4886513aa05841594999a3d60ec48e7440d88aa0dfc4eb886913c213ec0b3840d054d26268dd8753803e455a22cc9ad1362218447089b5138215b40b384590b0613e43a9497d90e2178c43949738ef61de44f941a5800617241d0896d16da15d422a837f12660694434496d9bca25b40ca818b22a925b649a8f5292d32424486891111a2214c48a891b115a23e422a85830ef231ca4b2c0070b9e113c52181f2929b1d6c0a1858111cd250e19e832f0e3d24d66838a7692630c841928c38925b05840b38a1492430cb414449139da6047c78643d999f20f6468d490f80f240d2485c5010e65241e4c48985120715943f847578b0a2c243ab48ff803e432a0d2c02d034923666f28d071e6d230e2c480e4915f162c898489b8d5e35ca44ac3ed20f520ce2b78832912300bc52d8f53031a3cba163c2c70a1621fe99180ea816f2ccc99b80b690d70044259866b0025152e2a5808c8b670a1413584ed0b6619ac365486786ee05c4142866504d62e3c2eb472d8aae4cd497482dd259a1a5c7708721067218243968c5290c707047b9485584422a6412482471efd04fe385813e90a31b941d5484b88124ce23b1c1e527a51d56331848e8ddf448c6e6846309711a2e2f38a968b9b083419a81ec8b8f04b493d4579879e36e21ecc18b032a418a1b2c19518ed0afe2d793ae85671174153c5810ea5087610e82a70ade15c457542a7843a2b942bb8cba843b15b42b9857515dd068e0158abe80432df45904005800a086c0d140058d160d9400282b118ba147c288837906ea107454d80090042087405380a900de2a9c51540218562147c28d8365000a1a2c62e85170a220de41ba841d1536002403583d926f621ac01082b311360a9a159c37b06ea174411a85c7133215e433788ff121e2ec41228dd8854f0a9c377866f0af223fc42a887f115e0a5c15f42b185620c1c15987408b8f15e447f8855120621fc457828d057f00ac15f457986ea0ddc6f285791a0e3d4a2bcc02d005e212a1ecc005001201ac1ba837701a24dec4358021134624c41bf8a77005a219a010c00501a22594496890b10c600840148894856702342bc836506ea0dec4e3937306ee0f641588379083a1a2c54d86f70ec61c4c35286570c9e16640fa8367043a18842c886f30d4e0acc2e389071365)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b23dbc9410d5224f23abc5cf0ba61c7c26781710a3e34b42458713803e450a342c6a90d5a264a2a1c9fd0d5e263a254c0050ba6173c07280df054a0c7c393875702e2103676d913e8817174c00185c902e2037c079840a80f7174c00185c902e201ec06f80f318a2102e28c851d0a3e2fac4eb928317a625bc350886f122901ee206840b13d202f467086f712a601ec19581711fe6077c584814280f702f403d8952881700142e980070b9e10340438467011a162c205440d800a330a1f8c2a908b1051e0728005028e174c2e780df054a0c7c393817101be1d5c8d0801f2295051e002812b09521034002854322ea0fc42e785d30e4e1a1429180bd19c248540a34543800a0fc42e785d30e4e10343428523017a338437b8543028e1c4a3abc3ab0a3a295a0a3c47f08fa006c00f84f91216051a389c6f7000a02f42e985cf0a861c7c394800721e642ac089883b1f6604b49ad90688d0b174c245930123c110362e785d30e4e156405e80050dee150c855868503ba1034661895c8d0b173c2e987270ab2001485580bd19c21bdc7ed86851a621ef44228be11986257421e81df21c11a1620689aa8a87338416489ab06562f84661884512921ef403d814c87e303942e785d30a861c9c291871f092202f400281710dee330c06f82a50a320a24696831706aa0d641f88685059226ac4a481df03ba1d5a342d0f3059207240de892887e33384206814913d227f43dc84fd07e1150e002812a895309c407240bd817a239447b88e70b0200142e985cf0dee330c07280df11aa0a9428c8329063e1c7c3938d2d0a4623c435484fd1a5e21041f8c7f708fa135205ec0050ba6173c1f880bd081704ac39343f1800a174c2e7812b0e3d0c7e0b88920825705c466c40bd91ce13e447b87750b02000c00386f70e26237c18f80bd11e21aa4697883f10822114921926d24e6337446b80df061a12440b88beb055602ac05c8267115219bc0b182f10ae2202c09584a908a600f4205837d084a238a05ec0e5000e000c38988df02e203bc002828919860d541ac88d50392069c46940058ba6000c00386f70d4e1b2c93c80bd000a239c47b85810eea1a1447284f907e21c4c46f831f0eb22114583858b1b1e0234471845308ce15b4446884e87e313e447b85810ba6173c0b886f70e4e23a4183832d05be159423b80f90a860fc43fe4685800a23dc4738581017a49e42e986cb0d4e001c2e781710d12145c34287270eaa0c1c19682df0986045405d80de8d0b145c344877502e20f8446b80030b92001c37b87130b16363c46f86e5011a238c1ce831f05da11942338a170eb223b442780ab107e211c104816724864cfc3f98297115202ec43d4005817a49e407785d30d961a9c2ea86f7000a037c28f86850f6e20bc2c586e5011a11941538a4713c24a7c07c840c948f037c28f80ef0b9234d4301820d033520be35385d30d9649e407780bd000a0cd406f851f0d0a1edc00385cf02e21bdc3938755060e0b7c07c8115081a2b92342c3350ba6173c0b886f708a602342c58727060e0b7c3a5868501f210344fb845f10ed1ede2e986cb24f203bc002833502c202f435385cf02e21bdc3db8727060e0b7c34280f9081a27a44f889f709f215943bd880e8f6f174c248848b24f2001406f851f19c2058405e86a70dee1c4c2c58d8f011a1194153855d01f2103441789e9135627dc2b684f9063a1dec9eb42a7885210ac0f74005a4f202f42e985c90b9e001439c83070e4e037c2c5851f06de1b9404684651a56180a002cce1017a49e407785d30d961a9c00381710dee285400282a70e260cb416f808101f2045406f81f515d610344f8895d123e0c9c6ab8219029227dc04388770f6e1eec0f9807908be1fec3c483e5012e151401e8565174e2782153c00524f202f450a86a70ba6000c2e480070b9e1c9c2c586e507562c1c0468d8f08ca119c1ce808703e61d344e38a5b054d115e2b8856d117d0a9e6708161120a247c48a88fb1212244448c890d063a13ec2b68456800b49e405e8a1502e20f8407785d30d961a9c00385cf0dee2bac1538073010e119c5b68afb0dba00140468aef148d2db63a180bc960f147c06f4aef99c205840b8832d05be020407c8215081a051c4bd895d13ee25043de8295064e1dec6cb4a15942a3552575cce1017a49e42e986cb0d4e001c2e781710dee0e8c1d5851b0dca33042c58727065a0b7c07c811501be10344f4895d064e05243dc87f709ae13e4572c9e10d12259605d84c2854f49e405e8a15030e33840b0817107c203bc35385c9000e173c37b81f315ca0ff44b287131b9e16dc23386030dea34d4575877506562f84153884524ce1ef455f8b710c4621c2575c0030b920e744ea89c113c22b9e1bf896c95cb33840b0817124f202f41f085d30d961a9c00385cf0dee0fbc393832d05be03e408a840d12f625744fb8295064e1dec0a487bd1b2e2504032c065039528562328a1500092afe4a288fb157e081c0ff8957187a248a55fc949180e23ea54bc9411503069c4ae4a5b833e285636d87429217135c3fb87b8817b49e42e985cf0e3a037c28f8d8f017918a60b8810f0e6502f62e986cb0b9e1c7c196871d0d4e05c437b8989017a0d8416f80f9105e242c2068628905f238c4ea840d99c20cac58340bd881a18842e485cf24f2) (q (ReplayFast.packedGroup 6 0x1ee0038467010d0016467864d170616dc22980bd000a174c2e485cf02e21bdc07280df06720a94144875f0d76069424783430e4a0bc403d87770d3a0d3447489ed12e205842c184fd09060a6433988290f0a202c462856f12ca27621a6c5b708a615a41a6852d08c60d02296c1610ad215ec3bb85ad100a203c3d992730a5a120c4b584c3015602ec45a82ff159d14b62b489dd12ee130c17c80ab01762b3c465434d91e2235c27e82f9090619cc41043438b9e001c564833908a6000c2e4870f02361184232846308ce07cc4b985ff068201cc04385cd17da07b403583610e8604e4337834d0af614b41a188e311c2213c46988d1008614be0168de08a5b15ac2b388be868705844028aff24e60d0c18e86d5134d0d3647489a1139624e438488c4868313f427d89bc85e316dc2d884530ba617242e7872513de27ec03d877909fa1a7423088f302c217244e98567101e277c25f86ef0985069600280e502e20ce406f82a505121aec467864d0b62114c05e80070dee1c3438c82f10a5a15cc23081a5023a044c2ae82a71962119423381cb12e60d0447989a913a61c2449f4341823a08741a0858311c6185c469434182c616b43c68b591bda185c5f341a58ae6039406f82a508a6069447989df119a27ec4e981610b0615b40a38779100a25e49398cdc834b15cc0d2858311cd069629787770b92039406f82a5170616c4229834101f21574153846508c6119c2ff81a5069a169405587f711c627444a789cf1336259c0b08327053207f45e247f78fee1ddc4bb896b11ae258c3388de88fef18443bb88ed13e626ec4ed81610ce634e22d2c0031b7a04d21a6c8bf0c2223220d2c5d30b921a6c07280df054a05c45f581471ad6494c05588bf117a353c0d289688683174c2e4869b0006001c0b88341028e494c089806f192222c21a0c52f068205841a688f111ca235c2418671104115ce27e84f913b90d063bb852f0b5a2014405878d24e620dc1a088f10906235a1a0c14906820c745b787368a5f15bc2b989c48a5b16dc2d885d30b92001c0b8852d0aba044c05d8bbb098514b62db85b10ba617241a480c10d3a12fc20a86ee869316dc001852f09810bc600287190e1a03940b8833901be0a9414486bb119e193405e8475217e16e417883490a5a22a4466858311961354617881f09062ebc45a452d81be02ec0b643498006001c27e84fb119626f405d847108d218f409a42f188a614b417888f70b0603ec18e81490f721fdc26a85a5069202ac0b648f791e61184473c46511c61844476452d82c623744d389a90b061de427e85770a59233e00281710d4e039466780de8c9b19340724897876624223f6c671028119367dd80050672174c00185c902e20a2406f87610d760234079851d18a214641d5840b97d64a0c5e986a10c0a0f0c48d88fd122224245148bb10cea31dc6cd83bf20ed0f0e2e485d30d42000c94183c3176237944d843c387b217242e986a100064a0c0b883c312c60d9451443c38b92174c3508cfb12da09144b58977094612742f491ec817b00142e9817101ca037c19c82a505121d8405e808d18a2102a05ec00501ca05c419c80df054a0a243af88e7067205c414486a70d7627941e18953064e114c3bc81610c9a02040cd82eb122a0a7405e87e1267e1e24415882f0fda278c1e4846313691fb660287ed10da26d40168cb6905f1724302846f05d119364a9882f119e245447b88970c9a0ba244bc8d503ba079444b48d591aa063c0ca8fde91ef001c04f808691ab3fac0c58ffc919f0d846ab8213033e278c49b8cab0c2a2722417c9531706239c003882f043221b404380791dbe007c771482f92a6119448a89e50b92278c30085e51ed21fce0ef8f368787114c0f785cd03da083c108807308c624540fa886d13c626d414e83c30a0e00b400f81988c5f1fcc0b8862f1fe51fce0b881dd03ca451a317c1df201d051e2e985c902e20c2c13292e704cd02f60fc820712a618bc4f1407b800e05c41808cdb1945001605e814713d20cac03d8ce1000a174c2e786f71986039406f8953054a0c7c38f899f0592069c0a489370f7a30f442289e30c461d6a3dbc6a10e851d5e4ae86a912b10ae64d586a9134d051e03d8147017a338400285d30b9e05c437b8cc301ca037c152831f05121c7c18b835506b207243ab87b705720f843f9896085731edc0b0823b0fe6252449481f705ea20bc15c8295107f066c482482f92921884311852513491fce3ba81610592052498c87bd108a1d6c3f9819b157d1fce31081a70c46149449d47b7952e26aa3abc7b70eae1aa454089aa8eaf269c0d38958895312a4122824720f112a656d904e80f7051c05e8ce102c200140b886f700f612a42678cc301ca037c152831f05120d643ab87f31aea20bc41f488d92f61aa44bb483f82e2450c87d819b1e8e20fc0c5891e905f001405e814700f612a407281710fe635d406f82a50512174c18f816119c2330c1ac87570b921bdc85f848b092220bc55580bb033622348719089107e26ac07d88ce911b05c44468f2d0f4e44f2446c16102e220fc4d588cf123e03ec0c58f02907f1aa44d38959123625dc0ef81d516a520be2e987fd82da122a3f9c005028e01ec25480df01ca0a9418f817105120d541ac8757099e07243db85d302e206f487d848b1a76) (ReplayFast.packedGroup 6 0x27244da8ae713ad094e00185c90742241c129890313962b9c4dc4253933a0e4c4b5424f91f6214c48c89151202241448488fd121a244448b832102ce1dec2bd8253051a093a3c6c09f000e000c3c2c46100d51cde1d9818b22c51cce79b8709803e3d6a324c5d302521b1c0778005067e173c0b8864909322ad407087090e6e1ccc392473788ce16c42ea8003000e1184035813501761c66215929e8e13001424c8ab5067e16c42e985cf02e20c3c0408215168a04dc21587250fbe32fc0e544998ba6173c08484988ddf17241ff8003073a180c37789bb0c2226fa377c6ef0c2221c44ab898d005a05f446c46ef93ea21d44c8895b0bce00b40be8f368da70114432452f830e17243018315193a14bc432404596c2011442b464d97d20c5651b83148c931194001800708c2119c0348be90c2f000c00380690396185c51b893e8c2f072c51b8611127517e642b802b1101169610c819a8a5b174c6b8434b8ba617242e7892b0c921e62161c02d12da37946838de1277e3d8a108c1bd1bc9083e10881ec8253119409480ef041e0d7c1b382c3039224f2161c12901de083c4f986150695083e00285b1165210c429683ff05862054939800508ce083c09480ef170616dc00185c902e22ad485f84630bfe0e740cf84bf0b9a01442d283c309fa24522e6c00301e2038415080d08b4b17242ff817100a20f0c47e8c99159a2442296c12906be0d9c1a58461039224ba1a5c467041e04a41af84610695126608387248697273c3a18b5c85870b0c00285b11652119c107812906be0d9c310834b0932072449d892f16ee11a42f1892a89330d7c310849916ee184c2f1874313a611a44df449988c2273a1a5c12908ce083c1af834b06be0d9c24c861103921d0c49f449986be0d9c0e4893a86971d0c51b43159276184449f42c38252119c107835f06ce0b0c0e48856858721c41af86130e8621d2107c4650cde04a4077828b06be0d9c2d880051652188422981c9041e21b4438887310ae13f410182550bca214c15185a484ab2f6436c420f82520d7c1b3820f0392174c386848f000a310407789730cde0a2c2d88b290c4216dc2e482c30bc218042ff82a3055e0aa41ea852d15e602ac18a89e3133e24dc4c3825512dd0c5627e86d9104e20a440b91fd16ee26346ca88a0858704a42d8800516522da4310835f06ce072418a816701de25cc1458b83093214b427e834b058626344d2893b12ea1ab4176831904022c6a161c315051603bc29684fd12e6114c10485cd0d5a1b54413882b102e19142f185f9124a0b0c4b045f98412059c2fc892905da0c6499f45f984aa18544cd8469132d173648085a5855e0382296c973131e27cc4d3893d04aa25da1a5c171069626344d2893b12ea088c3568173220512661af83670392173c0038ac905460a9424c8919127625d44508173005214b224cc2a306be0d9c0e480ef051618842bb834b12ee24f40b98498869713f42f2834b0db115de230812089330a8c15285cf000e2b240778621093221f436f852d9e5201c478f44998932228c0148de2893313f42f28d3706972f545bb431582ce03bc4b9828b08a627944f1899f126e0824177831512de09544c382a3054a245444e85e502e600a4791425585de08240b3822309321f340de8254862b03bc4f2828b05420aa44c3891506320b462f2922a841f04a407785d30b922da434e41298b620014594812908622ad2094c4610b620014594820f067e119c0018007025209b4040830f17e909b6109846315e104a656380f90b620014594820f0ae6119c00186f7255204a4084810704da17242d88b290c8e15cc337833f08ce05c41448453000607d41b080e119b604ec50780ab01760b440b3834b062a13460218bb485a3217442d885f05da0b4218ac315126d0d2e4c189cf133613444b34315927624e449789330ef6159c3f841298b620014594820f0ae619bc19f857702510a6623185fe8253191c07c84670bc2188422986f70a5a04a464981b580ee19b45b08835271221c2094c0f90c8e178431085b70dee07d41a58081045a0a6418a86f10d22087439b8835106e205c3d885a502522d840da88568b4b23245bb884c8aef001c620870d023115ce32385b708c61b4a296c9f513a6185449f42d1863230ec11187cb0faa0b42268c77b069b0c643eb420f88ca05c4002833f05120d3455a90bf0b6e1bcc2d88b291706083c268898d13e61ab453785b70de627cc4ab84631376067c48c817d0bd24612268c4670b6e1bcc0b882890c4213444c7887314de256423084630ad226f4296891b04260672296c20902fa0a3c2964569927a18544e844d18b6e1bcc26885e508c6067c64c44d18b6e1bcc4b981710512188422980030b9215a442e816716ee205440b927308c2118c1ce89831302134414e819f1201134627e86d90dae19bc25f89850ada0dfc40384d1237115a627e82930d5a40e48c286d703ba209c40b8b770c8a21640fa81ea841f25cc4c389e5041e067c48a420f8526278c31084530bca081c322820f12a6118c233817d136a21b4296c02d0d15083e40e8005067e07ac1d4820f126e21b4296899f05870c64161452d8e1e184c4f3434d800a16c42188b28835f0b240d7434384ee2f02178c14f00090a6632385c918d50696336857718a902f607785f91be5))) (q (ReplayFast.packedGroup 6 0x20562e985cf0b1e166c39347ed8ae21fb2405ccb919e22262402c92512ea184c4bc479585460382210c0ef06ae174c2e48d1d084a108421e8771149a0e54350409f88ca027a38cc35f06ae174c2e781710e3e1c7408882de84ff05c45a4409f88ce027a0c4cddb0f2a43bc0c79132813f001404f818901de16dc2e98003000e173c13f85e10de61b2c19b84610e321c7c38e86291312118c03480450a5e067c090471988c2001404f85b7031203bc13f85e10dea174c37986cb066e0f245c18d350e721c640a78ac703e51c6604f85b1000a17542e985cf02ba1f7c38c87268fe71ecc51547d586c207b213fc46104fd1e361aa8aca84ff001404f8189079203bc2db85d30dee1e3436586f30de21f540e587d7008a09fc3f987f7837a3e7a3f9c1cb008a09fc229868108c61fcc4fb89e310e226ec4e7898d126223243ba858102ce13ec693857526811fce30a89d50c46253a13fc5d30d96250449b89270d5e3f0434087c2808b09fc022892e8fbf05c489647d78ba6173c3d981390e720c1438f47d580061724003806b00d20c3c0e4821308c6180a3c6c18901de027c2db85b1000a174c00185c9000e173c0b883370f1a118c63c86030dea072c034830f0f66493409b815d0e4e34ec215855c8f67174c2e78109020e1c9a3c6c005066e027c0c483c9170616c43c681f3158e05723c6c005031203bc19b80d508c617242e781710512027c2e9842b029e15a457d860303360d8447a45698006118c003806b033e15dc67385690f650f260778b830b6e174c00185c9000e173c31b843108520cec230846308ce07ac1d4806b041a180c37986cb01aa15dc67387b3079215a67918a871da50f2667385c900060e741e4893513750f262e985c90b9e179c3cc86151255062604f80050ba6000c2e485cf0d8606243428543079218dc218842906761184231846703d60ea41ce85ff041a1e3464c81990ad227ca3c6c003000e01ac89b8f6d1f7e478c81c92c1238d0f2604f800503121bdc2e986c30d0a150c233878d1706118423186810b9217fc001839d0a86174c36183c9230a456c8b483b10fa327044dd87cd8c46252a1e4c0030b920e742a185d30d860f243e69111223a0ec40ef894a879317242ff85430ba61b0c0b891b503be25744a9895912ae251c4a58581052609dc5df83c88f9b17242ff8003000e063464c82af033a084c03587c3003e348a3e1c9411276188c491478d9706476c00f918a8d0b05c419b92ca8a871a142a189e48313119c0c446a99bb6327c89941898ba6027c361800503120d0407046858d0a27a4355898686830cdc595418988c6027c094818904c706644f985e7137906662f285e91375062604f812919ce0ba42e986c31eda062444e88a70d52228a0c4cf231e6e06242e9809f0d863db45748453000a05c40cc89f313ca21cc4c7833705120d0458781dd0ead06667b6809f033221dc354886c83333cdc7b68ae908a600140b8819913c6261c19b8289161e2dd40ee895283332e0c7ad809f0b62114c0028685099e0cdc5ba8f6700e642fc0ae412985d2174c361891f1236214c48a887d19322424354802b1ed9027e00281290d4e1d7c232809f0d76098c55a80d50f1a0662163c29f058d1ece7b18d0f1e651e567928bab1e711e362e484630dbf17fc0cf4199833201cc22982e908ce02143c6891b10a6246436f820916e91e36039845308c634041a0887310e221844be820717ba01cc22984631a020d04430885912fa1fca1a0c29b040a02645ba879513ca1e841a080ec8333172444e88a3114213f42318467010a17fc4248885033e082443e8c9719ce0a746ed81df0331098e002814f04c600142e7800702122b24094875f170607ca324c4690c86108a14cc003000e1f0a131c129013e1aec23285c90532098a30bc0070c91098e13184610c2d1926386870f0231185e00185c908c60e72203c8b1124a02b4440426397060f74131404584fe01144584263868e119c23282630e9a101c386819f1706108c30b8865121a0b0c4d6426388ce04a404f86bb000a2e0c2db800302e2098c25f86490542014406a8a3e8c93000c0b880d301aa067c1e18853121223f443e802b1451098e094809f0d7600142db85d3000617241318af301aa032a131c46708ca04a404f86bb0ebe001419f85b70542067c32482630102087c340c08503dd098e2e985c90e72098c636464983960d1e2338003000e1184034409f825216dc2e980030b9205c436380ef0c921c341f0848f013e03841a3847108da0e7407b89c701a50d1e324870d0e1e027c07085d3091e05c409486c707c203bc23285b700061bdc3408311068d1a062e7800715921b4c23086808da724ec49388b11252215c49289390ef6082418c816301fe1f5a340c0070006019c08c8c9104fe1a043698539037a3e6a369c9eb13950d1e12780d301ed09fe13f803f0da509fe4268043117d094e0de8c8c813f173c00386490e1a2b24094875f170607cc09480050c921c3438784650ebe053c04f424f8d121d0a04fc5d30d8e03bc19f83130102027c03981f502e20f843538b8308a604e40708a2b007a02ac05d878d17da1f7c109874308c619bc36d824f0f661f2c0b380970f221e243e882530ef60d1c4ab827f13191f2e00185c9074221944308ae710d11ece00185c90742) (q (ReplayFast.packedGroup 6 0x145400285d30dee03d4049852d0d8e035435384f70b9205c45c08265071601445a68cd105d60c34337819b0c0a21d44b988210b9a24f44f9861313f517360b2863f053e20a441591fd01da30345ac802f178e265c18d933e8ad71fec4b5420f800a12a403285d30dee03d4094809f011a024c29686c701aa1a9c24887fb12ee2224107819f0bc20b1c0cd878706c204dc45a420f81ea0014094809f011a1bdc04984a90a5a1fec19f85d30d8e035444485210b921a8447e856b06ba0ba410785f28ad7019409485d3000617242e783dd07b20e843c388b5026e04d4515830508322b0a296c51f153912a637b800501ea04a404f808d0126174c00185c902e21b2c93c80d50a36145c37086dd25060e4651f8051033e0b5c4b1896b11fa22246078bb107b222440c6849d094647b216bc19f02e2014400185c9250628a43c984a905ae26c441b891085af05c45d88d9918ee0ee448440938ba617243428b2901c20e5c6d9851f18a214640798beb0b362f4c30283c31222246c480891511fa247c66e83252666349a032c005029e001416b809300ca2b1c3d9833f013e04a404680f502e2369c2268db305e31d7c14442d7813e04a404680f5000a0b5c1c8851b05e2135e2e088a885e30bc404f8129011a0e4428a85c90ba6146c0b880f50126000c16b80cd17021a8485f844f07a60f340cf881310dd0e4616b809f025202341d583910a2e04a407a809f000a05c40a8814f01c2113c2e0828887230eac16b809f0252023407a80050ba605c42908151029e03842278449051215643af86dd14990b5e049809f0252023407a817105ae03cc5c042d7813e04a4046851d0756146404990bf000a000c06985190b92174c28f86a1000614749418151029e0ea45e98605078624442e688fc812742fc04f8129011a00142e985c902e2135c0a7856b08921564049851f0a3a14640798bd317d6181435083c31222245445688fd122e02cc6ea4093800e135c0948005029e027c2b584490ab2046416b844f02a203e404684f701ea175400185c902e2038414486a70b82284450a851b0a2e1b8436e83e101260e443a59283138623043bd852d12de258c4b5897110b61174407452d800603340b8880b14520f643f988ad0ae214b22b5c005029e054426b90bf01f2027c094808d01ea174c00185c902e20eac56088391b660f3428e851b019a067c14487fb0b821a843f7856b08991fee2e985c902e2014413287390d35151643c8881007e212226bc09f0252023407a80050ba6172424c887709ae147c28c8cdb0f6d135e00287b3067e03d4083810901f2027c094808d09ee05c437b88c50a2a0bc445f80e1074620e458082890d4e1d7c340844d07ca15140d3899f133a135c4d0454592a625544a884d78af6159426b85450ff61fd2460c16711812316002810702120eac0a788be9183059442448bf825203d404f8005089e287c454c68501c121de189849890eb027c327480f8aca203a437c51503de1c642f9486990161e1c4444815873a1312342c1711795166e353851f0d0a150a094c0050ba6173c0b8858f0b36205438e8331060e054c16f40f590d204a404f800501ea21b60a9808c90d304a41af809f000a1f7c40a80f50119213e40f825999ce214c12c887c906f05c40178de506ca222240fc5c90c0a05c4514897711fa258c4b08cf30bd20b24786479382e21e4c53889088fe3159422f87f08fe72264488802910d115ae0b890bf0a2a202c6e980f90ab215ac48a891108ee245a2b5c5150f2a275c44c88c113b215ac2a047ef800603444bb888911fa24944b588b51b320bec3f747ed90160f6448d891110a622b433a803f1f0d1e560b8886e8be7145447e894512d6366460781df0be51d460ee875120311c6617481710b9a24444ee895113b6179463b90ed03ba3faa2e6c1711762303c63b88ef031a077447d452d90fa245447e85411159080e2e4860502e221f447e89091932214c0158a24825304a42968795040514b61af809f000a172438c87b30fe61d0c3ef8261102a0232101c09f01de17241b382030cae1814094835f000a174c2cd808d0a2a14b424c874317c61a82296c35f0b9a04da101c12906be0d5c04f80050ba6173c10187430e3212642cd87df026e05740468725095e14b42ae843d18dd080e3ca8be30b92174c07786a109220ba4094835f06ce072404f80050006001c0b88599011a0e5427b82611582145409d8ab3007a01ac4e183ff084221f447c88fd1932242442982030056342c53b82451e9110861748ce708420e1c7a9442185d2327c6838c9a82530d7c1b381c901de027c00285d300061724003879501c20a842cc808d08421c643a186a1072a2b0428a86051566195c033812919ce10940228ecd003e3b22210c0e105421e541b3809f000a1bdc21087ed0c5a14923f6c599011a207c28a835f0e8613dc00180cb06ce0724077828b106e24944bb88b511fa25e44b5897505f617943f6483781de0ba41af874306ce0724606880b07b1208645088810c26229240fc35f0e86000c0658367039203bc2e481710c0a195c6068ab3100a339c5144421813e00142cc808d01c20a843ca835f06ce072407783570ba6000c2e480070d3a1a8430b851502ba1814296807d0cae1dc4033843d0842011440e8ce70241207676780711db1) (ReplayFast.packedGroup 6 0x3e0203bc0f50716120c25383430ad60aa40cf85e104360d7c0e684b900ee228c43988cb095225dc1008d3e80ef03d41c580030dee03e424184a7068615ac14582a9033e178410d835f039a12e429080cb11821de4283851b0baa21242a2888904020d344478111113e3534453861700ee19cc45245d58056213442d80ad0aca15746bf456582e23e0c0dd904a8abb09ec16345219116217445b895f015a1a5228dc51b09ae141c3bc88c10976212443c845d05f5146e78b81bb1d91135e0b88f1903763b2a25dc27b155112e600180cb02e224f44958407124a22042fc8eed1de2091c40c43439182246c480890910fa214c4568779053e00ac22e82fb039623e217dc17105f6080401f809b1d920d0c76544a7871617240c38ce70c0a378425384a90bd222f4430803f039624aa254c873119600fc0e5893c894f0e2c2e481870c0a339c6f080f51e4606ec25381cb124d129e1c585c9030e181467381811e6d120e1c580f5072317242ff819f03960e44484887d11f2214c64c88ad005600fc7694391839617242ff8ce719c633cc6f0854504c63cdc0e0893d125624ec493845b04f62f740e0923280db072c7be87f700da3eba1c5c1a90009083e0b883e101de00145fb820f1a490d7634b80cc841f000c0b8869107c212640664199901621a445a41298d721dc203bc8a500ee21e207ac0db0009027e001800708da019c21140938d4201961e182d711f9001600185c902e2001404f80f5025202340cc80650a3e146c28b80e107564a0c19b82890dc21b741c840658126027c094808d01ea00142e0868500ca03cc0704065800a03d404985c10d0a027c094808d041e0e5c032420f800a03d404985c10d0a027c094808d0ba617240b8835d0e72099410786a086bb174c2e4820f0d3501960cc809300ca04a400285d30b9e0d741c5871f0e4a2ad421e855c87170d740b880510756001407a80930b821a140cc8065013e04a404685d50ba617242e78331168a0574070843d0a322f4c9b886050e3a0f0c3168c0c86bb0194002817106ba0cc4516435d82e201441d5800501ea024c2e086850332019404f8129011a000c2e4835d0a424a0c5e98605103e0f0c3c98901120a088c47e435d813e04a4046820f8a3203820ccc093013e04a404680f5000a174c2458c510a2e135a049c09f025202342e980930e9a122c560844681271bdc00280f50252027c046809300ca174c001817103320eac56083d30a3a146c62286c3086e01f42ae88c1041e1de41ae80ab147e129c3378875113a2264424889f0fe222821aec5d30dee001407a8129013e023404981990756146c36180650a3a31141e9819f0d020f3456086a70b921fec35085f307160d72107c5d30dee001407a8129013e023404981990756146c361851d1582228c25387fb071625da0ccc6f7000a03d4094809f011a024c353806509ee174c254833f156a14b436380d5041e02ac25c84a70a2a12ec24181990aca26f20ccc2c70bc2067c32781991931120e032800509521bdc07a8129013e0234049852d041e12e425384bb0a2a02ac55a86a709ee05c4309829f058e03ac2f091fd033e20a431f89bf1212120c0cc89631ad6195231fc5e102e2178c2f48919123a19542418d6b11f9184e0558073137a184c07587a30f121a0403e895910e611740158aec8c270a6c2b5891a8bf7000c0b882df060a0c040654565800605c404e8b63019502760558313018e020409c897703ea027401e8d0b10e5129e05580050ba61bdc07a8129013e0234049852d0d8e035435384f7000617240b88a3f0cde1a6c386859f13da27742b289e50af611dc253459f853e21fc31f44b9815600142e986f701ea04a404f808d012614b436380d50d4e13dc00185c902e2227425c8515147e2264337869b0e1a227c2bd84770aca129e26a84a724da1fd225cc0d5011a148425c84bb0ad6224c45185c902e2181443e85e919f625b46f2859f1112099c9298d6b061a1954410459f82e2289412383b323ad083e00284a900ca174c37b80f50252027c04680930a5a1b1c06a8ab50d4e17240b8820f0716228c1ae8521112615ac302887d07b217a41b28a71048a09246f2839522690d962cf8cf286bb228c03980030a2a226466e88270f120d742fd88a100fa21241fb803d18f24e1c2a2435d9146145444c8675047617242e986a102e221f43ca835d145237741b2818f22690e2e07a809f0252023403286f7000a024c3538ab50a5a174c36380d50716184c11d85c90d4205c4514874b016201f43f9474b852e13dc07591fd10521d2c66e86d7122217841ec474b847617242e986a113ba246c3ca835d07b1184e14b84f70336067c63c83610432178409b880b01d60b1c3cf924313ba232c439893d0ae21e921c5c5d3011a024c29686c701aa2ad427b8515071615ae2e4819b033e086c2ff438b8d4e174c00185c902e218142b589bd12120e2c1ec8ce7015a22f409b8a2b0f2e2eec40a456b8476174c2e481710ad600bc1ec8a29071602b434e8a2b119515ae48d838b005601f4429438b852e05c451480ed0cde47f4414863e841f001425485d30dee03d4094809f011a024c29686c701aa1a9c27b820f0ad614541c589771112258c14f85cd01da47f441486d70bc217a465e45cd805e00ac47e85a510b50e2e04f8129011a)))) (q (q (ReplayFast.packedGroup 6 0xd34316864e869b098c17d43499e46057c5198ed3025a3c3217dc19f10fa240448d8c99053e0bea10bc19f09ee16dc00284c90b920d9c14582610cae085c43e89011236326417dc4bb1e6d085e1ec82631ea64d4c7b341238b6e00fc04e830b071600140b88d6b1dae099c52282a916ce195c26f8c0d062a339c13184211ed63d4c24d8f66813b00fc1c580050ba617240918313013a1ecc10b93350f6e0cfc2ca851102521ae46638cf4842f00fc09183130e86001400385cf007e027408485fd0b2a048c359810706260e2c07a8689042e04ec0e58649056b1194129c5c90bfe067c2bb82630ad1085e07c83130006001c37b812d0f0a23042e48c3d0392082c4b985ff03ea084c10b8ce707b2098c1b28f371a06257a10bc90111fa0d34482409d807e048c18980050b2a174c00180070b9e28ac17d813910461acc04e833f0e4e2de420b878d00d50276091803f06261d0c0028595024600fc18981391456208c359838b02ba10bc28682fb01ea174c2e4866f096a1a2427a86a70d8a1d7c04e8b13033d027618981391456208c05585c9056a181410b8ce719e60274445888f0446222204eca2b01561a4c4de85090139085e43e82531235048e01f838b000a16542e985c90b9e1264091850d011a085c34e82fb06871c7c19f8ab5086204a217dc3310bf6288210bc0050b2a143404684990ba6000c2e485cf042e0bec38e8725067e17ea17dc50d0685085e002850d0ba6000c2e485cf026a2884263872506da0e72091c003000a174c2e485cf01a21a8c09b8a2106c20d7c38f819b1a4a213a01fc38b000603d400285950ba61724003803f007a01a4033812301960d241b886a305f6085c23581c91c6202341af851118f2181217dc1990006032c17d81f504260d721b8c0050ba617242e7850d011a106c2358a1714be1a7424080ef0e3a31e435c86030de50d260918007000600fc0338069007a0e2c07a80050b2a30f418881c903ea084c1a4835d8b92180c00180cb03320f6443e8901123224244298a6b0522116c0864123800e000c01f806700d20e2c0b881230e520f8464a935d06ba2d32091c0050b2a048c1078077069314346c642538a16167a03bc5d3000617240b88076824700142ca85d3000617242e7817101261c94230808d0b76144403bc0cd0d36014201fc38b000a16542e980030b92173c0b88077007e024c09180511ac2143404682530e4a0d0e2408b79097e10541ce4253807e3b5c091c077007e0e2c001812301ea17240b8825307c21a5c1c88605019a2d3484b4253800a165403b803f01260e2c09180f50ba617242e7871f0e4a0cfc55a825306861a6c23285ba868714444cc812884a7172430183910d722b72049c171164500fe01f80030196024c0cc825285f7172410285ff015a067c15a42058b9203bc288834281270814049838b01ea00142e4850d05f60e44077834399021bd217dc0050b2a143404682050126000c065838b01ea174c2e485cf072203bc344819b0c0616f435c871f0e3a14141a44205800a1654102850d05ef1194046424f8e861c7a102c1990006032c129803e839b1fb447e40938006032c03b838b000a16542e985c906b205740e6821b08ca3354046850d0a22136c3028092839b01dc1b087df000a16541ac815d0006032c01f838b01ea174c2e783910a22023421784311a4604a438f87430d12066400f8d7e815b17242b5860507b2080a01fc1cb007e01dc1c5800301ea00142ca85c9124e24ac42b88b10bf20a44284845d015a048c47c8205039a02ac6b08e3f0a1a0114046846b0722180c2d441cd91f224ac2e4817100a2073405789330d22181449e85e9122507360b88eeb1de228cc77640ad800605c40658407124a3bc411181ac807f01dc1c580f5000a165444582fb1126212422e8879118200fc056812310fa339c14781cc8247000c0b882a90ad6066c6b58b4d0d223582056c84910f200fc10081b11126117400188c1019622242418ce710fa02b40cd835706be03bc0ae87df114601cc4478779012e1e241c940ad86c208343ef888280ef0e2c00180f501f201dc077820f019602b4445884910f2222414682f7068606c4100803f0906339c43e80bd033608344508361110a1dec19081230332093c4104343815a0bee0e58880815b000c1c58077041e032c002851101ea02b417d8bf70686108c344819906e1108e07785c90dea108c61e8c790c05108e0b8892b124a17e451443718db6072c0cf8def11f10d0e002851101de03e407a8d2d19fa072c4938925116224cc14882f706e10bee00285950a22023422980ef01f20e2c2e985c9000e1bdc35c833f1a4a04a430b86f30cde188466386a30bc22bc43238cf518f2066c1e284b1116224fc0fa84230369083e002851101de16540b8820f00a20f84132869117ee0d5499a86b90252331c27a40ad8b2a1444046845301de2304056896312be22d442d85cd052200fc0e6cd0505f502b607780f9015a1654288808d0362118402240ad85ea0a5c00180cb06861484241802f0056214c426819b015a07d40e6448389ae3b1c1228ec286870bd414b8981117a21840568201039b35042b28f8104ee048a03bc38b000603d424184a7068615ac0cf821b06be0aa42f081cd019612e403b89bd1126260445e886112c600fc05685650aba) (q (ReplayFast.packedGroup 6 0x10bc2b480bb072614bc3e582c3135a010c495439391f2345c486438f8b22023426e844682471644233808d015214342898361024509fe1c580050b2206a4012803f06ae0d9c1af80ef03da04e45638a8904a717243028007010e1134232825304c6025413f874305f607944d9438b807e00142c8846101250dc61aa874312850db60d3892484ff0c2c13f436583be406a04bc0971fd90d761858bfe868700142e985cf0b122e1a17dc2fb03922512198c1e30127023402ec51301b9009600281a9012635ec04983310396024c02c805d007e001400185c900f61644046850d0a22144c0668025025218141a183d9163a06621a1c003019a17241ce88ad122221f4484890d015e0dfc8398ef306860ee422190708687416c0ef9074804b016400180cd00ba17241ce81b119d2253c4a58951110a0dfc05780251de50cc610a8467014d082e2e4819f18f203bc2ff414785460372049c03f000e051c0e98087000a024c28785130b9216dc28881290c0a096410583311536098a198c1dd1dcd082e00280930a26143c09482590b9214443028f3704c60014049850f0b92144409486050b6e2a6a0a3c0050126143c28985110b6e1724198820b0252181412c81471e6d082e2e483430c0a09641058f36868717241ae4331800a024c28785130b9216dc288803f06860cc41aec213033e194c2ff433184160cc41a6c78d17d9082e2e4860504da082c32a826384c632621a1c0050126143c28881290686051e0a3826d0c62098a1a1c0050126144c287812904b217242888605007e0cc41a184430e110d0e10580050126144c01f838f01b90cc62e4860504b2001c043831180363b9a136c94b12b217a447d414791f618c464c41298a1e14442e4819f18f217fc1af8c02812f077c7ef4093800a051c61e85c9012606a42ff860301de31e2049c03f0126084c0ce82a30ef9024e3c68093012e051c61e8bed007e001c043800503521644046818908c204a413688d503ca2164016894a84db000c2e4839d000e021c136826301de34d417c88ed10e2273c4dd89f713b6161449a87750a020e8c35f42f98bce1f344e0426d84da0272094c0050b2202342298189035200fc00380870b9e1c343b881290b7e1a9c10181f303ca0e8c4ab885912962564016829d0a0e0f1a049c097028e0c4461e81cb000a174c00180070b9e1e3410c83a90c6e35540d4870d01260d8c663846118b601a42468137104a02ec131820304b209b600d8f36843311144cc4097828e0c4461e81cb007a214c6d2891908be082401f88d10dee23ec03c80970f22499c98c82190e1e1c3448289170afe04046154219a77a050c48f41c99ffa077c81a41478396000c00381e3011a051c2358a510305051e0f1808d08c2072c0f1878d011a114c01e803f000a000c0038069061e07240fa83670426082c10c82e70252051c13642e78ba6173c38e86290e3d09b66868007010e174c2e482e90d3a09b417382f9066227444b385e505f50be64b988ed13e621c44ba89f502c20c9c14e809705f22f02198c5d30b921a745f982fb0bca18444fd42fb82e240347f58247206d09b613681e505cf255c4ad8611129d09b60d48094843300fc00381cb03c6000c034830f0392082c043821306ce1e34046800502e209b46aa81a9085a0a242de80dd01ee02ec68687cb04061bbc4718079129d083e26e808c8407098c04e41e3800a174c2e7858919fd064e2e481710bfe067c101825919e6098c6758a291ed63c8c79b829b12c625dc9a885090975048e51f813a81eb237442f8079129103a6468885311f6243448c88fd120a22b403c82ed01f615d40208bee818f001c04385c902e2180c37a8095277a098c04e81e5128a252c42c802d1449027646a8ee6812b1724301809504c6376c89940958b92180c003808711a2214c47d8c99121d024e01f80070e1e1c3408d403f807e26bc0028595007e024c233808d012a156404e4095812600fc00285950ba6000c2e48007012a03e423381a9011a362c28685110a26123405180c7019a137c05383df05ce078c10c8b4d0bfe1a8416b87ee818f00142ca803f0126119c051808d0b9e016c0c9809d89be369a04ac093000a16542e985cf02ba2ad41988726812701f401fc00501ae0e2c00285950ba6173c0b8803f013a031c04a8511041e0f8404680930685031e1858171018e04dc0288697093102561c58003013a085c0cf8259007e0c2c11d80f50ba6001c0b8809506ae0d6419f826704ca1b143eb878d00d638c4074890119322ba2074c35d19e50256001838b013a085c0cf8259007e0c2c11d80f5000a16542e980070b9e048c3d98093027204dc0ae871f0e4e00f4055807305f6023427b84db012a33cc1b28c3d115e01aa04ac25910fa242442980e908ba36fc04a42fb833e09641a6836d06ca242453582fa86db000c003846b187a01aa1b2c19f04b20d761318348824700142ca812309b64cd4046815d0b7210c43b841238716027410b819f04b200142ca8123011a0d741b2846504c61cca1b2c595198e13cc594435d800a1654046834d033e03d44848a6b08ca0bea1a6c19f02e233cc7a484651931048e00185c907164a0c04e8217033e096411d817102464e5c78c42178b922d9c5ed4123824613dc2db803f013a0c2c11d838b01ea05c410b82650692) (ReplayFast.packedGroup 6 0x80c3168c0d06460584102828f043e052467182d1127505260b081ff0fc24d141a9881726321ec40a485e50c89052646481491349087e0b08205119624f44ee89a713f607fc2b78b90840b1ddc3bc89fa829303ec0a481450b3a01cc0d38d5303d622ca101c161124e263c480897f116e26140ff8779053a0c742b88b908287027c07e803f181503a6387890481533b5c0f1409f800a06a404f40a5882206da050c677195d027e01f80050142027c1b080a50e860cc2052c09f06ce028402e8621004a00fc00285d30b92114c2d885b715e2192c66386f504c6119c06e820501ee13d455580a5015203a44af896310b600b457440e982e20bd451282b1125502a647e82f511f102964e180e9120223f448488d11236214c496828d064634ca04fc0a100ba00140528513198e093c1aa835f02860234578836f040a13d407b809f04ee119c05440e984c6087a054c26315e200142898cc7004a00fc2e98003000e173c37b821903d618dc230806b0406123408d80bb008a03a436980a902e63e72101c025007e0014240870d072626cc10187cb0dde01e44714277814a093c002851302860bda04fc5c90ba6017400280a50a26331c127814301420234578836f040a13d41af80f71556001c1e280250006173c183830501a6120438e862d0006001c04f806f08ce01142978d0c843f087c147829d131d087e4e18ce3056a48ac10f82f115d21e4c13b827923090bc6493817312bd0ad65d48e00849f00140528513049e020415a82e78b22023215ac05d0eca173c10e832f055b119431b424f8142029402e80050a26331c01f85d30006172400385cf02e20d5c07780f1040a164404684f5049e131c3a18481073a1c9420d8d8305bd093e01285d302e2123499a813705be087438685c90c0a000c003817108ca11842338263100a01140378c771f3908162e988ea814b0284052414383c60c1c1a140ad86260b9a050c05d0c4200fc00285d3000617242e781710dee14cc3028cc9015a0d541ab8765066a0cb431b83430e4e119410285bb01b2028409b933500c902b60028003015a036406880050a1a02b429980250006001c06c80cb028612fc1e284e70326023210fca9f222d064e23384610569050e002805d1992174c2e48aab02861b0417383130e85050e002859109e902b600285330006172406c80ad0a1a131c261839d09ce0234236846b032502b600280d900ba33242e485330c0a02b447e891b10fa2444058867520ce007c83c40ad800a0364664817107b20f0c0cc9335145604dc173835f05e1028600185c9250618140b8819907b2328447e890911a2247c93a8911115a289c63b83c114d605842c281430ae24d0202ec025000a174c00185c90b9e017429980fd156e02b41ab836705460a94050821f03c60b9c38e808d019616ec28781990c0a0f6432a8c0c843f02b41af8742839b06ec91940a1815a0d7c3a1803f015a0d9c1ab81ed00f6001402e8533054620bc15285b706be2adc07e80250ba6000c00385cf02e20b9c38f80cb149e0b7c0508b510986066457b83d9039902b6002805d156e03f426485d30006173c0b880ad06b20d8414480d909c213b410f82df0e860b9c38e80cb0a461564261819908fe225210fc05d000a2adc0568361043b174c2e7824e815b01742e985cf015a0204196824e840b02343598513147d048e2c2814c815b017407e80050a66000c0b88355051213c406c84e109da023409183130196130c0cc81a908ce1194056412380ba05c41aa8289000a138427680d901fa000c17380cb0986066402e81710512001427884e1011a036407e85330a4a06a423380ac81fb00142e985cf02e235ac1508d750b6a099c360830d0e3d017602e80050b22000c0128007071601ac233808d0a26029601f80dc80bb05c402e80a51ad60dc2052c005004a0e2c091805d014a000c0d485c9073a00fc2e980070b9e032c0698513097e12045a880fd0e4a1c9c3a1833d0fa903f60b8832f0faa0b7a054c8d7124a22d44b880fd172d02960528045000606a42e4839d0b2205c402880a914720664289808d040a0a9c4b38bb518fd08160b88855153209447c940a982e201440228f831efe2154642409583ca077c7ba405d82460e2c0028591004a00fc10e809500ba02342338465043d02562c881a90b9202542328651011a14443024095835217242c88603040a02a41318467008a02547ce8ad91f5902a604680a90a260e4210ec03f043a353c06e421d807e001c37480870716048c0128045000600140d485c9073a16442e985cf02e21bdc1ac836106ce086c2b585110de234943a1806d011a1a9c38f845305be2d441a584bf139a087452182ac82470e2c00281a9007e001c09186e9033e0bec043838f0ad6066c692835906c21d0c173438f800a16440d485c906be03bc09c85ff158e119422642fb841a066c1ab81ec84ff0774877425391a601e442b4123800a16440d485c904fe048c28886f5136e0232091c1710006001413f8123071606a4012803f0b92001c302838f06e2021c129830b062626cc2928263012a079417d4253871600142c881a9004a00fc09c8ac704a50dc62e985cf06e207b21c7c005035217243028171000609fc091838b073a1644012803f06b20d8409c813b158e094c0f786c904c61d0c1738a6f071e))) (q (ReplayFast.packedGroup 6 0x1b12036c1cb0426060a033c471165d01761ba923a807f088c13e402586760cd406e40058b92174c002805d00da143428885130a1e1a84012803f19a22d3462387fb0c6207ac1548ced16ce098c22182590e6500fe012805d0ba6001403685110b921434350850f000616dc2898261028235ec2b58259047605c410b856b0d4a098c1a48f48804b01742e9800500da14442e4850d0d361ce435080250b5e143c00185b70e5e144c27b80070b9e05c401f892312b222144a5829f012a253c20e842507de00f4033826501561eb442c845d04020432033c94b110a0aa45b388fb04da00bc0334095800a01b4287803f1296144c442850d12a214442e485d300ba1a842d780030b6e1cbc1bf80950ff60aa45b3889111f50256002806d0a1a00fc4a8856d0a1e252c1bf8513110a14444ac829f00ba19bc2e480ab04c209a4017856b11f500fe02e85d3000a01b428885c90a1a1a84287803f055215aa01fc00500da137c01f4067837a3c8a01fc00500da14442e4850f0c0a144c2db803f00ce025432b80dd06ce0d64002806d0a2205c45458288812b001403685110b92174c02e850d0d42144c01f85cf02e218dc6aa876501ba0a841444067800a01b428885c90a1e181401f851300ce01742e9850d0d36009427b85b70cde193c4b98263012a234447c8909123621f448c832703ee0a7c36c845b1056095499f93bd05de03a204ac06d0b6e16bc00285110a1e172430280250c9e000c289872f007e1aa404a87c3156e037204ac1f9000a01b4288850f04c6000c2d785c90c0a16dc3978211000a01b42888973007e144c033805d0ba61724286869b0a1e13dc33788e1137626f444983270c460a7c36c89c110561c3c99f82ef132d01e64b687371bc901b603c807300da0254012800503521644046846508c202a400185c908c20e74232860308ce001c035842d0852027447c892b125e0acc4b6409d8006001c035801d1a4501e60368095004a001400185c9000e06a42c8808d08ce1194230806b0c060e7404e842d086201e204ec5c908ca180c05681ef11f6255c4a585e7013902b600185c908c20e74232860308ce001c035842b096e02b447c892b0586215a056c0030b920e74301800700d6048405684d11a2102b600185c9073a174c2e7879905862192054c1ef0182248a04fc0ef0b7901e605681bd11f224ac04e88d5126901b604f81d3012a009401f80050992000c2e480070b9e06a42c8808d00f6119c232846100d6180c1ce80a9039201b413183c50b7e01e421384f50a461ae407e82f9277902a6001800503521724230839d08ca119c012800700d600fc03d842d085235540568025037a02a447c8ee503163fe2056cfe310c63f9476e83b3125502a601281bd150e23e47ba818b1039027e002809f0b2202342168640813f00142c880ad004a00fc04681bd08ce094a04ac0050b22025204bce83012d025605481d3013e00fc00284c9000e173c046807b012a0f142df852301f603f40ef847f1ff503f623f902e81f7001c1e28005099211fc5ad40ad83ca09fa04ac03f0152074c046807b004a027c00280030b92001c0d4846708c201ac1ce806d04a607940e087f680db074c04b806d012a0714497840908224052036d027150e01b203cc1d300f6000c2e480070352119c232839d00d623b449d8871139e01e402180950a6902a60128005000e173c05480ad0b7e153404680fb08ca255a07dc0070b9e16fc4918d8f0c2a253a056c0050b2200940548923013e00fc04680ad08da11cc060c94f0c2a255a056c07b0f16216449180030b92001c035894f09a20e741ea819e81530bec04fc0050b9e027c2c8808d086211946bc8636813f00fc0028593011a1d7c66687650c4218b42338461085a316c06e8d4f00060094003806b00ba0d8404f813b1ac604e204fc36103ea00fc66680dd00060094003806b000a164c046845300ba19bc0b886f7008a2d4416f9347069e1c340cf85e1013e234c4588929127e03ec0da409f972e2e1404f831511c5027e07d8b3c8127249444080b11265019e0b0816510f501760338093015a027c02e80c10152050c3a181e2815b0d5405640c18e860014289850d0126019c04f85d30b9e1c7438f810f145e0fc45884093800a01743af809f199a164c01f809281430284657867112ed019e04f805d007e019c060875f199a0372060c03f013e019c0a3805d000a00fc04f80fd00ce03040a1851101ba2a2c18f41438b9e023421881430559019e033809f000a144c9a34143865e332a060c5910009019e04f80fd07e2001400181410196019c04f805d000a164c3af80c10119019e0038003004a027c15785a500ce00140a081430b92052424085bb097e118c68e839c8293174c2e78f508287000c06680d3055611620a0c50d1ab503f600280fd0152144c2e785d30e3e00fc04f814101ba2cac1aa8742828300142888a8b00b902a62e785d30e4e0d0c04f805d007e023410e835506c20d7c05489a3033903f601f8343013e017400287650ebe2cac049c093018315cc0cf40a996561df42b9819c813f0174012803f000a174c2e781710dee027c0288d6b01fa02ac054814304ce11641aa82eb06160c3438f8d2501ba144c060808d0292239446888f111b623cc281856f0ce20a3c31681410bca23b20a4c4530c42) (q (ReplayFast.packedGroup 6 0x162c153855f011a122c1c784a5158246644cb82fb16764682212c6c319850c76238842f07ea109400285d30b16157c245831d12ba1bec4ad846b09071a2439d446b88e2254c21784250ba605c43618757059e42f218ec42502e200141fa80c10b92000c127858b0ba6157c24582df073a0c746ce838b054e02342578517095a0bec028806308d60ec44b1447187ea093c21280050ba6000c2e481710b12157c2408013063a03040d48471054e11ca17dc5c90bfe181431882fa88e7136c046442f87ea109400285d3000617240b8858d0abe10bc2408013063a00142c6855f0902030456981a908e3253c4a8837f129510be1fa80050b1a157c21285d302e2122c6ce838b059e126216fc46305bd0fd6212800502e2015423889a1059e00140b8805508e22684239824f0b9e001c212909b037a24e41fa89ef0df627c42ef859715a610bc4aa843d03ba3f3a238c00502e2015421284710906074c56989ab0df226a41fa89291aa206f4844448388e2093c1f38425000a05c402a8949090614ec8a181df03ba46b421e900a890711c4002817100aa2524127909b03ba077c7e7843d217111c612785cf000e1094002817108e61bfc37e82cf213606f423885df0b2e2b4c217843d1f9e07744ad83f5124511c600289ff07ea2502217c42f000a174c3b5878315720ce419f84698a3e0372217c24f000e173c5648425000a05c402a847108d210dc21a820f085d11c612783e7084a00140b88055093231f40b8853b0e2511a612783e7084a00140b8805521620e2c8ce853b13410f9e2e980070b9e3574247424f884a00140b880550ba6120c12784a707ce28142348c83216111a62e9848d0a1a001403a84b7198a10be596862f03de25744aa86ff12910f9e253824f09061094002817100aa11c44d0838b07ce10bc21684a887cf05c4212824f08e2129c23481a91372001402a89a10972000c2e4872f011a0c7428689d906fe0f9a234c48302e2001402a84a713420e2c25c824f096a11a418a846b031a2f0a25cc4a7049e120c212800502e201542e98591091e11c44d0838b088210fc254c62f03de2552253c00514b9093e241800502e2466c1278cc10ac212a2241c171094e174c00284b9140a16442b08482897300142b1824f0907007c25a424f800a158c0b880552166120c12789a0896b1094002817100aa320c84d44a982e2174c9e4919a894f007c8a04499803e426a241c42502e20b3c859446b884a05c416790b683b3000c2e492830742143c0ec406388e610940b882cf08d6018a239c005191511c629b853d216911be00f838a88d7094485d4469884a00140b880552112320c87c44598ba6314426d843b988a037a212c171000a453400b8f4c884728f42b044218d862ab4365441589d605ba203c0f7054a30ca1f9c0350c790fc653f83f2873700d41cd84b307e2347c1c743f1895606842df81a90b860e721cdc5551abe372c0d042f187360e8423182f084ff10ac13f43ef89d600442598db507410f6e0f281df1ff10f3631081df189d0f2e273815b02d90f1e30583fd08520cba1e2c0051b550f065ad902e82df05bc072438988d20e241e6854b09110ee600884b31b6d0e4e1c084b30b164a7a1c8c08d0a22145c41e438f89560cba1c5c38b05920b3c8d1438ba1620b2c8694381896612221b8c48f0912197450c436b89b2109c6e14365801e0aaa1a9c5b709860d461e584610731083e277820e86970f3c2ed821c86930f3c067433d88a2168406e433b907212da059c491015608ec05980b10d421a8c1eb937b14a908de11b80711f6908de7c88fb10d9e0cf42e2872b1cca19ec11d8fa3046e0cec15b8fab0a6e1c1219ecfb1067a3e8c19d8fab0a6e11f429b8b6b1f02004424883a106870ffc02f433d9f623e441028ec8867719ac7c880711f6a0cec248871b09924b5c138823504760804764433b8d9e2e62198c4ed26961d5218acb83062a0eaa197c54701190c8e0e087b4863b0b3c16590ae8633005478b431587a6023217fd27101590be612f8c2885ef20c436140ed853e03b2109c2131a790bd62fa87e685e744f400b8f4085e3171417882df1ab10bc62e2877285bf145404642d9850a0b4a16acdc71f4d0b4e3c7836f15a908e633482390e4a1c843048ab685a31d0c18682d48287097c0a140c380020b749748ac70ab2030c08c42c38992317a15fc25d05a50ad601d83c48567001434142b180662d2a155c37925e50a7600c8ae084ff10ec046427d803e423213cc3cd115509de87a80171e5509a600d914c84c32c5c8a0425384a640c212ac3cd155d094e00d917c849f093c8d8853d2349093e29c853b2351088e26f808c843f0704425421d966a17fa10bc21706ca3fd210bc1dd03ca455a05bc403264a0e0c24883ad016d084636d80fb0d8e0ce41b54205848e0802101c5991889020e36d85d90106181423783da840306540bc41ff86521f220fac16506a107ae27c880e83c7170c31541c985220e020dac37517f106961798c36807f0c6401f419388c6064a0c1c5811135052614a8d9681431244050414785fe06920a1c4bd1af9050616c8c0882470cac091410d857e363a011c45d004503f600685c681f7196457d40e98bb635ba060c58b182502b62ec8b0481530c1c6e8409d8db619642ec869b061a2c1204ac6c70b26) (ReplayFast.packedGroup 6 0x2684482857d020213b43628c1f03be07543ae8847267e0bac0dc821312510406002810103be47cc29e90e08203077c8f240f5802600140b8805509ee137c27084db0a1a1444287855f03b2269c4cb89a10d5603d409a8101218a472429d91c0826b43448ee853b23a1040614883b3076212ea07ac1c922b60ecc8b440af800a05c402a89ab004a10ac2b089a1182e188c23289a4813f0dfc4ce409788b6178c5ee4025812e04d40578591004a109c1114025812e060c0d480af0b920094233846507ea096430184ed013e052a012c591012e040406e815d06b20d5c0d480250346173c046844f0a2203d431b41838b22025c08080dd02ba0d641ab819a820306a40578097020216dc2338465084e0fd427681830546066c1ac8b2a8307172430182592716052e1318732820316440d48025012e068c002817100aa174c00185c90b9e023426f84e10a1a1444227863702020d9c15082a301a21a84053884e820316440468511035205c4144835901eb17240cd86050cad0096057809702e207bc94e82a7004a10e40ae808d01be03742708288815f025c05780f50b624d5406f929d02e2009406e83a905121af40c940f58202025c6b68005015e2b4c04b80f5188a330a057c097015e040409ac20301bd04062c88223089103d62e98449041e214436140af812e068c23284a70ba6173c31b81f32792018c05784630b92000c230839d08ce129c002817100aa03d41e3894903be060a07ac013000a05c402a82c90202266a057c09708ce118c23285b70b6200142e485cf156a057431b835706b20cdc0f9819b0f1e180c12c86f30326098c0d88f6f0f6a3c3204bc5cf015e166455a935501aa035c6d9809708b20ab40f94097815e2ad42e9859901ae03543658db326aa025c0a580f5011a166c86880191e2503d6214801b214e04dc3df40af81ea02bc00285d303de2b4c1538439011a144c28f842481eb02bc04b814b01ea006c09b40f5800a05c402a894901ea07740f28467214e093c21c83e71342023485185130a3204d20a5c097002600140b880551fba3f34165894903be3f6421c8429049e02341f389a10a2614647ea8135933e11dc4ce40af812e00140b880550ba6000c00384a7015e069c46f89a1129205842bf832704a63f4c7ee814b1f9a35a429b85292632077c6138fd907e6281409a845903523f44229846708ca265c3f1885f134a0edc1da8a3a84a702bc002817100aa069c4a480f503ba119c03183f308b1069e0028097063902be04b800502e207bc05781350716007c09bc013000a2b8a09ac43f085a1162057c1ef0c6200146c2817100aa2694057800502e2015404b899b08c211641f9806307d22c0a057c0050c221d044d44097802600140b880550ba6000c2e482c9026a025c25384591342119c2318461132e0e744cd80af092e22e40d380f51b0a04dc05d848d185a26720d3c00502e2015400982c9012e129c4d0813508b2119c23289a508c617240018461073a266c057800711be15fc24b88b90ace217c104877b02ce114c2e9861512520c3c09b8139017600f4246899d263e30942498c26820307bc4a480f5042e100c0d340af826a025c22c84650b9e2ad49aa80d50c6e035c6d981f2812f04d400982c9000a05c402a85d300061724080847518a20f9c04680c108ca118c1538429073a266c4d289971292085c1bf899d0902267c27d8097156a02bc31189aa812f004c164800502e2015409a85d3020231440468429054e252423380f5012d040609a8013059200140b880550ba617242af83f51342023427b85130a32147428f899f133a0eac4d38477089e1884057849711720d7408086a10cea094a057c013059200140b88055156a035405789aa826b004c164800502e2015400385cf0b5e16442c5859907e6267c4d08497117211cc21c83fd03de25241e08477133a02ec260841902690f061e683c088e700140b8805500260b242c589a107e6018c2398c830a762bd2239c3f300c600140b8805500260b242c589a1003640ac29c8c2688b3023422485130a3a0eaa127c58b049d0fd600280070b9e16c42af8ac88203258446b810112e10fce2e98772878f001418ec01305963f7416fc01b2159093e00285d30abe314404641a787b6409a0c1c00502e201540ee81828347001455a80df08a203720c1cfd9204e320c81e40af830625fa031c0050ac6004c0b88055164226841648ae2808302bc45c40138026010431783f5049e0014003858b0182157c22c83c680830fd412780050ba6162c2af827f18a20c741fa80050b16157c127827f095e05c42e9848b095a014416f80c100aa000c00381a700fa0fcc09a80411336265c61a885f12c2068c45c4041863a0fd4002858b0abe093c13f84af0182000c1f9813502e2174c24584ad00a2018c5de8967116a010442d41a7863a037a049c09303a6069c4418471933a02c44b0431d849e0fd400285890abe004c18e8472885f17242ff8171033e098c12c8f48863b10ac214862e802700140b88055063a0fd421785890abe12044ce85d30b92000c0098949049e03040d482a71336265c046837f09b240b489e442f800a05c402a831d12920fd412785d3085e162c153855f08d7315c046442f800a05c402a831d12922b4c002817100aa0c744cf894907ea093c2e986c30572))))) (q (q (q (ReplayFast.packedGroup 6 0xb245aa4029861a0c2c03b40258042004c16481368043009400285d3008200a401080430ece1da4218808d09c214b462140438042174c01486c50d96144402082190049008601486a7008218840128073000a05c402a8003000e010c1a28021134e018c22880db1356237c2c28b0a804300a4002817100aa1aec01089aa80c7010c0148041000a05c402a85d30d9a1b0c569862d129207f44d240598a3a0232021c029000a05c402a8003000e010c4d584510d76267c4d3805901aa30d401480410ece0094218808d02ca1de401486a700821884012800502e2015421e862d00fa129c4d2885f1342117c04b81eb132e14544ce4059800a05c402a8029008626ac35d8451004a010422187670ba6001c02c80df00c610c4043808d0c5a169462885190a3a03cc09a890505d20f0a031c63500810166003800502e2015400188df0052010c4d586bb134e1de4228899f00820094039801305160a941508c3512c201641938635129101662c18161029a1ee498c87a1268a0904406404380521a9c0208621004a01cc002817100aa174c00180070e8a008436180db11be1614021402180820094002817100aa00a4353862100e6000c00386bd133e1604010815b11be010e1958b0a8043009400285d30042123c24585610a2e09fa010c0250082110c002817100aa157c4d0843d004100a60208025002600140b880550ba600a42d089ab008625242cc84310652023421e807d09ee129c42f89a102ce07ec02c897f01b61a144cf8a05051603bc1508c1f134e0ae4075896080b300140b88055005216844d580410b9e010c012843d094e26842be894900fa217c0fd81670b3210c404684f7065218dc3ba86210026016413d827302fa1d744828841108e02f410d9273267e269c36b86d50bc2090c0ce82a912c10166002817100aa00a42d089ab0082010c012843d094e26842be894900fa217c0fd84310b32188403981ff00c61aac1c889a6808700a40428024805300140b88055005226ac0218d490b26330a021c00502e2015401489ab000e000c46f8041004a252421e84450c5a129c520876d134a26841ab835903fa15fc002817100aa25fc4a48327008218840128073029a1eec3e381e702fa20fa014c007000a05c402a800311be0104310802500e6173c3a285850656010c09187bb0f7a1f1c422875b0052252403d8637087a1114253808d13421be44d48c3d125207dc0f38059133e037c28f82b880b301040128445011a00140b88055087a129c4d0844309b62df2014c007000a05c402a800311be00940398043015e25fc09187b90f421ef4195877502c2010419a8cc303d20a2459580d906be03bc1508905186a269c4b0850b01da05249978029125222e442f8059038d02be002817100aa010401286af0d56267c4d385110431010e003800502e2015400188df065616140208621004a01cc58540418082009400285d3015e010c55c86cb15a6165c3c1833f00f611a40464043815e01045e4800502e20154020899f015e25fc0a589ab0d5e16043ba80f501ce009403986e5132e13ec0ac827f011a129c080845308ce119423089a11292217c4d2899b0086059c1048567263d0566020851f01c1052e2cb876a81eb001418b83250f0626aa073c00502e2015405789a701ce223c020899f12fe1ab414984fd004a004c072808500fa252442f816701ea04040fd80eb04fe04d44b04101808200140b880550ba6129c50280630202268209ac51901e62faa07ad0f303be44e2075c779048e08fc58d40e780822fc2057c00502e20154020899f004a004c0018007015e021403e83371292217c3c180d503f626ac61a87750652039c1448b2b01de0a8448289a70572258401481f1047e3ca2073c00502e20154020899f0006001c05780d5186a13fc012808512920cdc3c189ab0652160403e885f03f6166403985d30d4e2ae4372899708ba00ac04c879103ea499c617875909aa11d4293855f134102be002817100aa010401285d3015e039c55c80df0a3e09fc25b84a7140a018c5be89a081cf05c482040af800a05c402a8041133e001c00188df0b06009403985d30b920c5c1aa835706b20ce419a814d1356252403d808726321ef442280af01be093c2d2848f1342241407385190a3a147c07983ab0c0a2fac1e140e7804a001413f84b700c62cc408081df099e253486a853d23bd02be4d58775133e160c0b080050ba605c43538ab90eba188c4d28651017a03ec48282670e7a07e44b08b9f180101062c880af011a00140b88055008225244ca89ab004a01cc001800708ce1194230868110be269446f804307ee1e4498c81228087266c021834d125102be002817100aa01044a489951356000c0038513186a02bc4bf832501e902be002817100aa01044a48335026901060128073000a05c402a8003000e173c0e980af08a2036c4d5807b010e237c07381a90b2213dc289850d0a2230d44ce89a7053e04d41aa8cd509b6048c223855f0f720ff43d08c31008203aa09ac5110a1a144c0d48025000a05c402a80030b92335427084db05122cac15089050c0a03441e140af83a60094002817100aa02bc447851301ae039e03d82e6815f00140b8805512fe0c8401280130ba6039c0b2829101ba33940ac8b1513561dd407a808d085602bc2b0827b02fa) (q (ReplayFast.packedGroup 6 0x2964012806500522a4a012c2a30ad500860338043000a174c00185c902e201bc289850d007a067c012856b0bc22d9c1af80210d42034439e8129008228a4058802b01260a62020c96106da251201ec06700de138400284db00ae16bc02080430006144c26f850d0b92282427b860504b21b240328029007a1ccc136807702fe3c5a03bccf3000a24d40c689bd13823cfc79e86ab1c6500f612c85c90c0a242448d887d10a623ec48f927514ee03b422e81fb06521e8c0f88789013600f40e18b5f11f101962e486050ba6000c35080d100c901be02b80670b5e16dc02180130ba617241d5805b154e037c070844f0c5a1b0c1a086850c0a2e9202dc0670086174c00185c902e2314428c80f30815015e03380430ba6000c2e481710bfe01ec131805b0756015c628851901e604d494186a10786244447e8c771761015e02d80570086004c553807680b7010c03d805704c617242ff8067000a144c270842f04b23dbc5748e3280af019c002805700b6144c270833c80b7015c03385af000a016c52085a101c9016e02183ab000a015c569807b00ce16dc00985d3000e05c43638ab9050e01e46d3807f014e037c0518361042a0b840378c2100b60462037c0130006001c2e783fd021201ba03fc5c90bfe174c0018c510a3203cc09a92830d420f0c38c88fc80f316bc00980050ba6001c0b8807d154e10f4628855b14f6046a02bc0670ba6015c27086c280af010c03d82630b9217fc0338013000a000c2e7809f00fa17b403f8cd501422a9c06e84c9141209c405793bd0fa201e47b780571ed902be0c48f69238a225c8ea40a184c617242ff85d318a21464079813507861a8448893bd0d0d027e03385af0b6e010c2e7809f0a260eac6bd8637089d027e033809f0b5e16dc2e78171014e35ec1ac86370512113c26f80e0813f16dc1b380a680f7172402186de80cf010c00980050ba6000c2e4806702a2053c0a9808d08ca1184233839d00ee035c06a83ab18861b1c2a1809f055e1724021801300ce054c0468465029e119c03b800308c20e7406b83ab0ba603543638151000a310c2a1807b013f17242ff8263226e46148e391d91eda062c44b40778b9217fc0cf826304b20c4479b40678086004c001800700ce0d9c1af802100c6044c08d808d019211942338077013e03c4689813a80cf010c009800700ce018c089811b011a0324232846700f6027c07b812f0141027e00182630b9217fc1ce8013000e046c291800501be10bc12c84c91ede3d4c23f82cb1ece265c4cd8481013d02860338063011a001c00981130b92119408d80c9000a174c07b8cdb056202ec350873d010b072c326407b808615aa033c043000a17240b880670b220234232846108ce17fc03d80dd010a067404bc35906c20b82042c5c90bfe004c00285d30b9e05c413180f7010a0c1405c810f01760b8466b86a1066618dc0634085800a000c003817100d202141818c7b06b20b82042c003000e01a40228ed31f5a3e740c5812080f717242ff800502e2036419682e1033e0c1418189f904c609640228ed280cf00142e98003000e05c4072832d063e0b84361830506060c1c1b18c8708c2119c034864c8087004c2e981a908c6010c1b1808d0d86054c0958062808706a400980f9000a174c001800709ee147428a84a5072e2a9c06f8151012e02141518b2b00ce1a9c36188c1190e02bc03d89e51146277405e810d0222042403484570086232c92d854112ed01ee00981a90a3a2a9c04280db1b4e13dc28a80df072e0a8c033815116561a9c00285d30d86321c0578097014201ec08885150a3a067c0cd8c79008617845a6889903320b1a050c9730a2a147400980070b9e041c08483fd0b56010c4ed899d12a2226449981fd06360bbc63382328087145428e80050ba617240cf819b0bc20d845a686a10e7a0284021829881b716bc18a819e815f25cc4608013000605c405580cd147e042433780bd0b3e2274450889f113202bc42440bd92e627944ee89f313da21cc057c45f03d5021600981a90a3a037c0a883970a2a00142e980030b9205c404282a1051200a41328267019a30fc5dd408583520e5c009851d154e037c0a880970a2a00142e980030b9205c406880850042041c170831f03320c0c18386c3190e18041ec8c0c812f00142e9817115a64a743618288810b172428a85d30d42004c0d4851d01be05441cb8271154e00140428c870d861a141af873d012e02bc058c0a1195e19cc4ee40af8ba61b0c2e486a10006034405e80af01621d5c4a940bd8ba61b0c2e486a1000603444cf82b9111e11c484140b182e202c48a481dd202102c600282cb22764d6c84240af800a05c48db82cb23e9025e4b7896112d62514446897b12f2028418d856f034902162e485150ba61a84001851d01a2004c0d48aa7094a13dc4b98601010a025c38c894512d62ec4607818d0ea1025e28a80030a3a034400981a9154e17240038185074204641ec85ab008502164828911123221f447d88fd03fa059414b831b05da02c453a407b802600140038119173a0084677407781de172423286de80e7174c1f9846a80c7004c003858b1315010e049888312a202c44a2402b929622140158858808318b43b54025833e083417d80ef03350086002817106ae0d7c1704013804a005c0108013000a) (ReplayFast.packedGroup 6 0x1b6248806d091d033600b80cd1e290106020908c8277198c5324085810a4ad209cc4f3050a1a3c433413789e64e9c16985c105060bd209ac00d0225000e00183648263000c155405d80060172097c0031b0104ae00184ca8253000c542412380063222090c0030369046600188868227000c5a3411180062d02087c0031831042e0018af88213000c783410780064402080c003269903ee00192bc817f000c05f40f9800649da07ac0031cb903ce001929481df000c91c40eb800629ca06cc00324fd035e001810a8183000c8fc400b8006002a059c0030bad019e276806681373fa417f40938126026c051d0a51b26421a04dc0931e02024c022809b2146028c22590ac814701c4855409b8126026c06e83cf1021026e00c909e8127036404d80dd0142028c0598093008a03042ee8045002e3c3478a8f03031a14dc23e8a9509223bac1a191228183035c1e78643002e3c0c77582451da902ce05080c1008a037404d80a308ea158c059801701da02cc0088f150a6e067c7888f0d0d9e06340bc8bb304761bb2059c0b301ad031e02f9363105902ce32f85dd033e00bc00b8f0d1e2a3bac0c68179105a08ec24880b3172a0fec99d938a81830374051809b008a035c1e7801701a23c52051c0a101ba031c06080a301d6005c077801f032d03be13d8f0281d703ac073c37509d60e4a060c0a101ba026c06080c700fe015c0738fd7031a007c82393cf219d03b67868f1114963baa073c66b0966483438d84e70ac1031e03f809b01ce0372060c0c70182498a051d0d7014642d2067c0cf1b5e09d2060c0c101d203ae00b8f031e22361c77540c7a4c6031c0608a1b00fe18e42ed886b002e3c44775872b275a186476283ff1c69030603f83cf0bb612c41a480c10731039e13a8daf17f9026e04d80d88127024c00b80a31e05018e031827481bb021495f40db837a1dfc30f40d9802e3c4a06bc0b90192189a068d3b7075503367878f030197077c9e940c9899e4c1a063c0171e2902f632e90168173007c869405b89d6016a058c0171e1902be2028400815b100c054c38707d612442918c148147091c76a40a1802e3bfa04fc66700a5026e0388044812b4e348544093802e3c42042d34f008901fe00b8f0a80fb005c781407b856e09aa03cc00306ea196436d8e5d17a231841ab82a30552025436281e30f5204fc3b74073879e4e9a032c0032202019436d807280ef13cc16c8866805f000c00883750bba097c17c84bd01a60c14891802f001501ce371826e80df124405640438006010a036c2f70b1a1c542b0406b8e2a03ea033c1a10b660a1460885f708450196362871718c5018e27184d90bba12c41a8808c808b0114850405b8cba367c57e40578cd6014e2758da0808b005c78440438bb22d92020c0191dfd00f63af85c10a2e1082017c053027100ae275848880533eb47d482371f65009600e8ede8043163436540138b123512003c1bb000b0b2c0d64003800a001c02b802b0006023401e873a8007004c01480250006001c010817100560f8406580ef000a1184233802f008a1cec3a0868906c206640cd82591d8500f65ef8020805700ac009c00700ae00a4012802101de004c2e781cb0f1a00bc046851107562a9c06f80e1089e0ea434286bb0dc22a6c31b402f800e0d1a015c02b000e015c0148025004203bc00980f9000605c404684f70a22145c1d580df01c201cc06686850dc21b740cf82d700a2258c444892512f222d44b588fd03320a6c01782fd0ade1f72015c01300061194230846725521932003c007005616440108511011a118423280430025001e015859100421444046846108ca004c0028007025a30fc04240078052000c015859100421444046846708c211942e48a0901de00142e9800702e204ec132806b0416180c37986f509da130401e402b8052009401080ef002600142e980030b92001c2e781710756037c0708153020e042434286bb091e1a9c01583e51592023437085170dba4a0c0208a3f05ae099c39e819f12de258c4b0897912e225ac47e897b19f60b0423b853e808300a40108013004a037c0a98109000e173c0158ac9011a145c07780e10d0a1b7437085d3091e041c55383ab025e0c3c1858d8505ae0102015c02101de00a4012801301be038434286bb02a62a9c1d5844903e611941e44029804206a401586e4804b001c01280d7002600a408a81130006008428f8591011a1184233806908ca2fec054864c808704c418783130c9900a6010851f01de004c0218005187e0084012851f0b2202342308028808704b407b402b80c600ac1828056804b008428f817107ae010c01283e10172015c046846508c22c7404240578026001c02b404380420f5c28f8013000e02ec021808d00af054c2c58114808700840028003000e1194230846700d2072c241864c804b00841eb8013000a174c00185c901a604bc012803d8e821a8a015c013000a05c40a98bb900c5009601083d70026000c069812f175a174c245851f000a001c0b88d290e7a0094072828705c2018c08d808d021a00a62328084804b00841b783d70026000c069812f000a1cf45d685c90a3e001c0a9808d08ca1184233860300da1932010c04300ce008428983ab00b50086010805700ce010c009800302e20f7c1cf807d19aa2a9c06e850d09b6))) (q (ReplayFast.packedGroup 6 0x1104560851d154e20f2048c53d2441016e92e81ac80a3024412280928057368c8f4401b803600ac02d801a80570dac1d5843306d1006e02b8051005610d4061802b086a014400d8053802a3cca015c0b100a6000427583770055014e00084eb00a62e0c40885cb086615242aa8181065d00ae0298b8301be11340158599017e0dc206fc4851706352a058c0b1163202c406f80e71fc23fcc09881cd1eed03de00d90e281cf02c406f809f003609a408c8ad7213502c606f809f0746039c07b80b1003643ba07bc0f71fbe04646d18fcb245e3fba07bcb250036046456b908681cf037c04f80e701ee3ffc81e8da3196a40ea07bc01b01ee046485340f7826205ac7d740e781be027c07380f7023204c40658fcd0b463dd207bd0050232368c7ee922f207d039e3b180df013e046416f82c90f7d037e02880df00a2098407b805101ce3fe481381cd1ef1039e028809f01cd037e06f8fe681ef0144130809f00a203dc7fc902b01f2368c0209029059a487a07bc05101cf039c028801b22e20f6c9e940e7803645da061c0c31ff1037e00d90e8812709248784091a092091c833405b89d62e0c408809304f202442cc80e70fd2037a028c05700b6368c028813b07ca13ac5c18d4b089a00ac2d785991866037c1528289065a33dc08b8185082901466d1805107ca068c408843f075a024c0d281a701ee06720d3ce131fc503de13d934f26a24072049c81109d609e4048843b01ce101c04980f6827704ec1f281a709d60d6c41c8b83089a166461980df1d3e0a9414483591a9e0f420d3ca0319890696709901e8347006c028419da69e401a028c05700a1061627580e70339060628e843a81c309c4719403d8cc600f42454051813e368c0289003002a3cf2028d34f030213ac0288ff31fea3f7c13a8edf040a4002028c181269e068c00a805b1e2e3cb40c28f3b00a21b3c275824726a209c461980e10b420dbc62c86af189906161ad84eb1e5e00441dc81850701068e2f082db030106765c183e2807b198401e419b801e0e6a0ccc2510cf9065e103868a807f0a3401f406794fa019a0c9c55507e1062e0b18b888303015c0c0409189d609e41c483ef082a1664048418187ca06040c58040831f0c647ef418b996606263ce9004830306040c490ed230e0b2c9a79155020232947d6418989d636ec0c487d9211506269a7915c83074864872418189d645146dd934f2279036e20180db243105c601b84f3274e2a9c5c1851d146a01740e8415d82e202a40ae83ec82ff4c5c0b8417d803e028a0b8d3272679059e00b8f1e82cb155c99a812f818a04ba0a8c03700ba05420b0d3830081057629185390da20102094d3170081031607d80c50251056e00f8b4282b3030409741518182054209bc1371de9055e11d92e882a700dc2a881570229054616e92e9006e053c0e7830b2591053651980408297196c0214139802e3d1209bc245152a0604112408583760212087c00d01f103b6006810881bb0e1c1c2847b08fa15ec2b384fb08aa200a067d0bf0aae1cb416e82d10471033630481068187005c77240b9803e37c205bc3790ab22b1c030c0fb00c204a2059c03b06f2030c00540b19fca10d47f640a9803e028421b80a3a64e37c2050d327013b005c04ac01b1db9024e1ab815c811f0034098408582ee05fc70d407f835a05ec15b807d84764a1a03ac1951d0100c6018807e80db06f40d682b724e214c2032c405015101060228093008201f406e806d0146019485690a90a6e2dac821853700be11f41ff84911c6d0196856809d210e1f64032909a80db0374020807d210e024c851806d01da024c03a80dc80db198c06781071b9242a4036904280ff0034005407d8082421c6c98041214a024c843804500fa426c03f909d14da410c1f4801107fe121c955407f808a01fc04a80b7008901fe3309017214501f60208093210e01ee0de807b0359018e1ba85dd021d01060318041008a005c2258f14808301fc059807d010a01040c6801f2162023c8674085829602c203ec085012602cc0a5837500fa04dc159407d8126052c03f80b3017202840c6807d019a3c3c10290de819b0e349d340b9a126436c85b8247044a09c427985f7027102ce031807f008a02140a580b3029a11d42b180cd02a2063402a819f017214dc2378b8c82a311d402290892132307c6b283ea819b424c86e87d9216d02ce042809300fe018c0a5819f0bba0dd432c80b308ea01140a8856302a605640c680cd09e64e9c31983ad0be21b0a0acc0550ac63bfc84c8c1f031e312c5c6415380aa424c78690dd216e062c29b82cb1719054609581390142063427993a717060eb42f883750cb2177405992790ec21c2c1ca869a829b04ac9938723212904e68498ad921b101fe049814b00ee498a031c06300fe23fa076c6630b7213b42558139091d01fe042809300fe018c0a5827d0b7212cc00b80ec80ff024c0428075896216e2031c07f02960214049814d00c613a43318075091612ac09cc1390ac10536049808509d209e45c1822f00e904e62c6842080ef04e403b414b810a024c0399262813b12f404e8741166501e61e7807880db094433185b909da01b2067c6630962033c1ea827500261232032c6650a5609ac142830100c90526332828509e64e9c45d8866827f198c2768211091d) (q (ReplayFast.packedGroup 6 0xc07c814c810b06f41bb80b701d602140ee801502d907766538eee816f06f405b81dd086e05320eec1bd002a3fd40b6934f011e3fe20b6cca71f8502de7978ca7269e3bbc0478f328107020c05b80f38c8203047fb40b78106003c1ba80f3003228cc7804083810606f43208ff7016e45840a38a8d213d02de0de86411fee3cc48a78a33213e053c05b915f08061fe49b6916320ba026c158816d22cd02de05b87d922d5020e041801914da28cc77780ed1e01020e00c8f391e6a3cbc0de8a6d146636a433f8eef1e02061c79d817b001a04b463281dd01063cda0efca3314da410a063c0c7200907660ec8f32804f006c013916c83bb08ec31d83b10e9e298c2f584910d3d076e383915e83b300547fc40e59f524544799801b22da306c33f8165038a3a046b3917301ca45ba0eac1db1fed009600c8024839b006477741cb80323cf20e4c641038f20047fb41c3a2d606c600c8f3e82fb3cec00a900082cf003c0b340b5a64e02d20b3c419090d02d60be80b5012a05f40d88167026a06d20b3c1670386005c9df8ec6838706d4089823c836b00ac3ed41b182fa06a62218094834f19740a787fd09b60862031c251142500f699386630226052430480cd00c613b401e40df8b7213b409283cb01bd069601a80d882d710240b541a1983a0682042c4f3274e02140b8417f8cc613b4365416f825a00cc5cd929682d71f941f5414b8c1a052a089d32700b24c9c054809506ea00440be80fb0082044c0bf80a9264e02540b79233088644920a1c16b204500be25e814316ae00ba0d1c1170129067607d8040813b16dc04e419b80360d4a0c9c5b71b1d03be0778066831f003452c41198abe04642ad41859a4648ca0c0c37501d505b615b921a82d700547b04165832a0efc2f7415d848e057a0accbad0a320dca01dc60d0ab22b1c01d8b4e82930a74015911882630dec85f93350aae053c09b84e709b603140ac8a22825f1d1c165872b0e05041614e911281cb18740c383ad0bb218e4301407f837a01fa070cca9059e14ec08284c9027a0384072405b8376016a05cc1bd00b502762ec813080570a74015801b21ce00ac02cc01b017100ae097809d00b2032c097816702ba00aa097c12f01ee01dc015412f80b2032c874807121e5032e07b80b5886e02d202cc0cb00b23c82065c0cb031e032c04e4077829201da065c27708960592015c02b003603da015c02b012902d6054818e805705ac01580f7086e01040c09317025d00ae0b580f7005610dc0c080b51dda055478d40b5886e060421b8193002e43940659324805703dc21b802b1e3e0cec7918101043e3b1a015c0f700560cec21b80b50202061410f816c832741440aa9108830b01c40b8913680570a740158175803605d20c0c027224105be0e08f98812b025400a80171fbd05b600b8f90812b025478b40cba0921274872402b819600ac0b582770896009a065c02b053a447c22591148057032c0158b2705961d8c8ff8fde8197032c097416b9e32005c87140cb886e0a7487b911f0196439a0b2c12f053a10dc0ba41619a4606b20a3c37b09da16e40a7803102d904ee20d8a0a827316bc2c8859902dd04be78f80b5802e43a2030c061025e02d209bc37b02c902d601c8555016901861bd855500c104be01c837b0aaa04bc5248489091a172c2df406180c2064c26d827e800b0704002411780220dd408b41318dce0872094c72b0c35045e01c800a821f0de407540ef86f22b7c2dc852b007203ba07bc0b92685039e2958285029e0a0412f8dac8187155460a81a10a1a09fa058c419001e066c17840938cd613b42d9848e80bf4c9c0498f3d00be005419d900280bf02c40499185032a017c01383e506ee081454a918f002a41a42ee84bd2006004489183ff01f60582058cf3d0127017c05880710126009c225802701d215e4007800107ca4c5c00a83ed0082401429180b5829e360a058c0710126009c05a8015048a0f940618a95044a01040ca827101623ff41619306816b01c402f80b5004e112c1f28377200a41ac00880fb025102d600a8092813f06541c6409380e2009c2258f3e80bf4c9c02f408587a6074202fc09307ca009c1bb8085262e010434c849d00be0fa4202844b1f69017e075906b059614dc5eb805e810b0f94049809f004e0ddc98b8041010a02d469083e8816b03ac0389068813f01c479e40939e5e0ddc049915d059600547fa809f006232947d2409f940e416a049c07122b50216122849d016900060008578804f006c013933d0036009c8754059802e43aa013c02700b2027c04280170125021600d8fab03763cd400a8ffb006e01746539060804f0164042809f002e006c8a98fab1d02009c518409f80b2021400d809f14da005c830409f821e0162042c01b06ee3cd40428ed101d604da02cc01b00b243ac00d933c8127006c9938f3480b30f940a64057828e012a022c1bb037d00ae07b8fe08037015c00d843700b2024c015804480b313ac00d8aa707562e0c22080588057024c08b81391b46024c073809f0262449c8f38a69005504c690f8017059a3d9208bc0932282039c049809f22ee43a4534917281cf027c275801b0cba2bf469d848b0b16037e2b0814f02d9030e3cd80b1a1ea461c1008f3e8127006c19d83e50126006c13c84b6812713ac00d83ab16f6) (ReplayFast.packedGroup 6 0x1a41fc411d8036103208dc0b521c9046623a806d01d504560e28411154605ec33b861e804334242728020821f3ebc004906481b3036476441038206418a086d05b00123e92084cf2d0ff24512081cfad0012429206cc0091ddd025e85180899f5600248304015812e000687a81c301b245fc0448f3f002a000403c40d9a2ba040c04480d88207040c7da408983620222081c109038503669df8042811345ac21b8088800303640608fb5037600440008fb5037606b46bb82b703a6073c1b0810280033cfc008906b01823ed423a8043215a2c842b18001023e461c0cf8195156204cc5b940d98086036498b90ac8213006c8bf8699003645fc24e906b026a0222081c03703d102260508188810f04ac090403d803600f2023c00f0275000629c811f0376011c0818d770032022409e81d322d6000404340d9806e036207ec6cd0d6903c6298873f182900ce0198009023616840d08c0f098a334a068c0d10085035e06b804501e203e632f80b881e328cc89e40d7837a287489e87b500fe4572068c3a301a20fa2042c0ed263a0f9402f80851466010402f93671d02376c0f280d681db3cb49bb914481d743ac00d90e681cb03945db8f3c81cb0dd407d80111ddd03568a280cd228d029e00d928a8027004c13a84db1b1e2ff2009c275096217741cc8bfd014e0f5400940a784ea12c42ee8ac50731025e00d81c28103079c0f94069a0ba091489f404d808a486c9a1400981ca013431280fd01d600cc0968081022a035400480690562025c053808d0a9e030420e40e580d2013431280ed021a0392075c0ed001a01a42d78159023203960348009252e0c040b740698302013431280690ab2035420e4081809a03540ac886c80d300cc09680f8809b1e34075803300d20c240a781eb010201340f7406982b20dcc004812d00662dfc0a780f106060b8408a822d02a601a40c9808c81ab03f423686248013002408780b500850026091800901aa0dcc0968033057e050411a82a501010026006810902460f9406a806925d200cc02e881b01ca00242ad85b108390356096803301aa03e608a814f01d702d4006807901f2190206ac3e501d603b406a858f056208ac46140d58ab6035496640eb81da063c1f2818104be097412d812d0066048c25f81410b6e020420e806881ab08ac06a82b080d304b4019800d00d2085431240e5846a03541b940d1880634848a7844b037a31a4980805f010a287c0688f3e81af05c403c40d38d6a1adc33a86ff08f1022e04581d703c2062c02340459e764cac8b3804523120346221809e808b4cac8b3804500863cec00a80c7886e01e2022c04500a64c5c8be4045a15243c406380452656459c06b8fb10376034c06840d7803645f41bb915901d6303c34c40d3806e034c0e9938f011243c40dd81ad056e011c08e8b7e81a735dc878404581a601e48788101008a3ec2069d1912656459c00d917d086e112c02140c782fa42a43108037018e45640a880c100ba45240288227056e073c1aa836103da07a2063d32b22ce10dc02dd34f0085014e00d93308087031c874804300a64542021c1db00b6010c34c405b83b6055c874914106fa1c1c8af80e50e0e059c8af40438272126c8b9849d20be124487482f904be36c432f8043001a3ea432f805a808717643518307065a034c383915f06ee010c06b871105c904e609c90e882cf04d40ec415782aa417a09cd16f02ca3cca068c1bf00f1014e02980791e6603448b780190676457a068c0d11f5201d479940d181a2003c2bc81da8247174407540d1a1d245bc9bb8f32818f45b400d81da813f005403c400980122e4a027c31b03f2013a03cc0791fea031c9a78ff880f301e47fe80d1038e027c7f981fb1f863b7c568809480f3071c04a80d1018e3fe404f807900be3fca068c1fb10123f0c0fb8ffb093e03447fe80c71ff207fc091900327262dac416823b0a7240149748fcc824703440e3807703fd03460638ff903f604e40e340c781a207dc7fd80c700223f0c04a8123200a1f647f980630172197c40440c7818e071a031c49f00c5048e09180491fea3b7c04a8ff314da07547e1412382463dd400180d082470254334805a81a301247fa409f8bba027c06881691ff201c403c900281a3027c04a865f079e03447fc8167024503460fb8ffb01a24012091c05b1ee9027e7fe809f001e02547ba80751dbd027e04f8ff9018f3b7c0d28094813f07dc7fd85dd013e048c063409f812a3ff42ee809f200a3b7c2ee81f71ff6092c10081571f99027e7ff8ffd03ee3fec41684912506027c76f41a5834a3dd40e2857926ca3ff20eac1f503a907ee0e381f581d23ff476f8095032a07d47408f7483eb0dd40fb8ffb000603ac7fc93171f9904e633785db033607dc7fd837507ca07d47f9813908961134085900483eb19bc0fd8ff503ea01cc0fe41ff9fe607d676f81f51ff907f602f809483f720240fb87eb1ff501260fd8edf011e3dd420881c1009107ee7e181f71ff620040aa8ff683ef006c0e341f5840a02520f9c01b0142071a0f8c01703a907be10a938e818b0dec2ab9335026203140d341eb8542302a0f4ca89271d075600c81d4805700ac87741e7803619020f1ca1b0696194c1b38d4683bb00440e6416d81f63c020a6c0191e6d02de1d884cf074d02160418085001e)))) (q (q (ReplayFast.packedGroup 6 0xde400581dd176e009607c804480470034011801f016a3cc405b8f34803f3d7c00f8f3c804702d479b40218076427a00dc00d22c2010c0049385213d005e0ce8094801b0034040401385960b3c84d400d801a4c9c02c800d80364d0c0068031037a0f94011804100261ed400a4013802619ac1f280170042003403880cd00ce3ecc79e80752309004e00b8021002601141f280230082287400686211f463a0404880150cce03540ca8f2c8047008400b800d004600940628014804b004c02287ab191e3e8a011c013008a006c06780150e5620ec16a4021802e0094010802300da046a011c017006600940108023023100ce00b8025004200347d280ad006310f40214025802e006c0128fa700aa3e42012d179002e0b24165810500363e2c84e8023213d008689e8fa30046047200bc033016a00dc9348037016a005c0e580b5006200841fc80148043009405a802080630dec0608031006e009405a8043001a01440d38041007a01c400a403d8a7a04cc0c14037804a02d40218033002e006c1bd8475227e45a4075807100d100ce05a80650231005e00b8025887a003200bc0c1001a0dec01880df09da16e41e285f70b821a3400b82e2804301c4021400d804a0034096802124d201940064021803e003200bc6630a661b84506400d8036012c010800d15b204d2006c0330042006c0068475008645a408c8f3101d601c400b40338042006c0068d89016a00548b48747006e014c395812f0e021c0c08e8523056e0b3c05880f10066427a01bc4750cba00dc050811c806f006c3ec90e68043008405a801b1f4e07041f281bf00f2048403087b5213d0086010801b2732010a010c01b0309003600d800d004200dc69192330391008600d803d01260e2c08e804923fe0132006c03d0b7204943318025001a176c0238107071e183a006c093023a00f433184ed0b7201ac024801b141a00241c5822904e205fc0108125001200f42dc85610cc613b4035808d082e3124006876f067e0d541ac828701c602ec91e406b8b5e145c59b86c3050e1dba01ec093023a006c01e8135264e020a01ec01b024a154c04c85230cc601ac01e9327015e3d3a035c01b24423e9a024c12509da00941bd813f00d603d2012c0490cd6009405c8174809300940248013023a0294547932700890296024837d004a006c08f81488093012401280b502320472050c0b901d501260248025003602d48b19165229e439c00d837b14da125455d80bf1f4d02660ad80428093009402480a1013207cc050801b03ca06bc84f91ef056a010a04cc02500364592024c02500360124025c0b522c90126012804900361d8c80990211dc6059404a40498036050a012c01f004a02f414e81bd0132007c02580430092009414e866f014a00543338071014e010407682d1018602ac1f483ed1d060adc2988a6104de0d8418583090ca203fc55e40c3803e0a74061906301de4612061d37701263cf2053c66f026102962d38cb302524aec31d810280970264024801f004a0a741f28121037a1ed4025863b0251012e8a280c32149012614e80990092007c02280130cba012c05c913c809706f40df804a8133026400980a5003e0112052c29d013206f405281131b81029695d80b520c90266024875280cb19ac04c4049816a05340118065009219ac33380a526360a72052cfa31f5e00543b1804a80cb019432e80498092026605c829c8093026400e8049016a029a024c01f017a012204cce170e0d019604c829d00ca011204cc29d003a0dec03280790e62059405f4065831a298a025c0bd00f1008e0e084110132019455183830c3e12842518735036e012c09387af0f12008a04cc4110382012c55180650dd6104404c83830cda20d43c480a50047008c70d4099838210440db861d22f21bec37e82c508220e0c1d7878108be08243bb857102c6007404c87910f124c644038145074a161a032c411070e0194091832308ea10440e081ad0c3e0e0c15d83af241620ca091c019082207045518cdf0c3e0e0c33881b71c36187400e83a51476188c3584065803e0c8c0918065080a0cc4552914a80cb02d40958065008504ae19180b5025502be00d80af1f2d04d600d837b012a00c40a44017823a006c1bd801703e201a600a803100d104ce1bd801907f20074122800700f23b2405fc0311ddd02f614e801f00ab04b4110801b003202f41f280611b8a048402a82cb2436011400983f9035a0f74797819f1e6e05cc1d88b8a817b02fc00f87c5003e04cc02280bd008504ce096801f017e00641bd824702be04cc01887c51e6e06647774133803e371a05fc01f025a02fc00980c1008a057401440bf803e13b405f87c50b7212cc25581d1002601140928523026a410c1f68249026504d6009804507da00640908b1f1ddd02fe09685b909221d3c0a6403789da16e41bd8147006e01840a78137017e037a096c01f053a006409680250bc204d468a8d1906f604e41228eef00620d3c7648523258a001c090413982f605e41128227037206cc14788c6826b345468c8221008a1ffc611921b26a205e40dc81b305821f02096c221053a04b400f80191e5e004c06087ff02be3b22099c3f9024104b600f8024820b04dc00a40af815e0412095c3e502470094090c0431b8a005208fc01b08ea03ac089910680d3) (q (ReplayFast.packedGroup 5 0x42404d914a8067052c010401b801a00b40199143001a006a019c00d005a02e432f8669008a005453380891522428a016c1c1006610440bd83830c3a05dc14a8197005a06da019c411006a00cc1f48042806b001c08a8024806706f4017c1bf018d008604780a9006a0084306803301da29b4017905a806702a401a80210c1a02cc00787490063418c9bb8eee805f36a43a483d8804300340548a00801f035c84e400b8006007400c800100f1001e001800f2516007c3e280191542002c00a800701b20384955400b8006002c945801d00f2010c5198e8325560adc2ac92f4803f000c934800b008629b4001801d003201e401c805d1ddd006e5368a33012d002e001800b001f0034269400b87ca000c8d58019262e0104764810101b22a8479740038006002c051800f229e4efc00680a31e62010c00d82b721ce003c8a78003001606ec7108e1d22c205ec740823b05da0a540c88d77009e0c6c3e787d3267e00fc00f916900421034011928704ae005453c8c7101a60eec1de840f099a16b2010c01b001e028c87380030016001c16480210029007e00680a31e62458487380030016003c8a781bb02f6006c7408e1d1c4235dc14a82ed009e1f4c01f819522c608ec15b826b227e4d4400382c901ba01bc022401b80060582007c0a30036439c00780150fb203e4206401b8146011405190e70006002c0078015275a41740088375037606b4167909f02be03ec03c824d1aee0af47108f310116104c9bc400f8146003c02280a321ce000c00581bb035a0adc0ae815f00fa1032007c6f70146439c001800b037619bc007905d18ea00bc1ff913f1466015c529400f801e028c53690e6801f028c206807f21cd000e0018df1264e000e006800307ca4584079914f26de006c82e4003816a010c0078003229d003e05a8043006a003c00a801f011e417200fc00d0c1a1d248b0400f801a02d4007914f22c2439c7988043006a05940f891631522427c004905d108612743a48a83008a11ec30583ad099202740e8400f816a000c021400b9f4e4c9c7cb4001816a3cc405a8001003e3cf400580b71e5d002e00580b5003e010c79e84cf1e2e49140208f2d01ca0092000c00d003e02d40058f3d00863cdc7988f2d001e3cbc0648b390002011459f931700824dd4777400f80863c5c79685db001e0dd4125816c803f003405a8f348017007c018800b016a3cc40198b3f1e5a133c9a480450bb211ec2488eef1b62097c13880fd07f500ce0068f34806302d47978f2d1e2e0444007c011001e3bbc76481bb00474aec012400b8046002c05a8f3c801703dc01c80b51e623cb4797800d1e6a) (ReplayFast.packedGroup 4 0xa403d80228053000c2ed80e9262e36ec0cd804103c60d2c33281070a664b3430740258016000c03b802301f20114005800306ea06f42ed810b1436005431c81288047008c07c8045037a4aec0184023803a008402180f9262e010400491ab005100760068a01001a03e4022800b000606f4074801c8043007c03c800b000610d40de8021037e3ce2010c09f003f002c21b8002803b4aec830400b8746007c05c822107461994005401b84e2034a00cc019000500060008021037a006c00e80150f6a008c821401d80fe008200dc021003601fc00a401b837a36a40558021003600b401287b5030e126c395812914f219e431c85e7075a1b3430381028003008400d81bd005a00040048da902f6061c11d92e9002a0074022849b0e5604a453c86790c72179c1d686cd0c0e3eb200ec0f90041000601081bd02f608ec974801501b6010c016802f000607340018021037a05ec11d92e9002a088400d8063093a01143d3801d00f2039c000402f804600ba010c1bd005a001c0108a6d00664d3c021802f886a00bc0874033804228cc0168f8b03be023c0204021837a008400a8033002606b2019c007005a3e8c00d800902aa4162010c007005a3e8c00d837d006601149c68043083e20e40104033800e00b47d181bd06fa00cc021840300e2))) (q (ReplayFast.packedGroup 3 0x34002800b0002003c8a981bd000e000c0048043016600540d680b9056e199432f939722b6011411d84cf003608c2003c00700860026002800b0002003c05c865f0cd24e5c022801504a2323c0864007801600040de8435035610dc10b4005801a002c000800f22a6001c1798a6d20b604340048005002a00ec068400b8042010c00e800b0006007c009807309e6095404280870896005200fc00d003a002c00181bd2286009c536843520c245ec08b83cd0355004e00580030026010c21a81bd003e01e40df8b0c802700740058003037a017c8a58071002a06b40b5801302023e8a00ec00b01f20084021801d004a) (q (ReplayFast.packedGroup 1 0x25414e80030886001400381130369001e78b8019000e06a40154007801a00140038043002243ac1ba9317002d001e0d18005816a4394065805a8003) (ReplayFast.packedGroup 0 0xb50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41952 : (runProg 6 (evenMask 217) (s41952,get4 s41952 0) p41952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h73 h75 h82 h83 h85 h103 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u39 := (R u103 Z1977 103)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s41952 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R Z7104 u83 83),(R u65 Z20 65)⟩,⟨(R u32 Z1215 32),Z4732,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u54 Z1927 54),Z5491,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2676 u115 115),(R Z6377 u82 82),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R u103 Z341 103),Z4062,Z7280,(R u103 Z341 103)⟩,⟨(R u75 Z1389 75),Z5017,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2110,Z5720,Z2110,Z2110⟩,⟨Z2973,Z6580,Z2973,Z2973⟩⟩,⟨⟨Z634,Z4266,(R Z7519 u82 82),Z634⟩,⟨(R u96 Z1546 96),Z5193,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),Z5951,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R Z6780 u68 68) u83 83),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u3 Z944 3),Z4474,(R Z7619 u83 83),(R u3 Z944 3)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5342,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2407 48),Z6144,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6904 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3859,Z7139,(R u3 Z146 3)⟩,⟨Z1254,Z4781,Z1254,Z1254⟩,⟨(R (R Z1974 u110 110) u118 118),Z5529,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2787,(R Z6415 u83 83),Z2787,Z2787⟩⟩,⟨⟨(R Z400 u68 68),Z4106,(R Z7415 u83 83),(R Z400 u68 68)⟩,⟨(R u96 Z1440 96),Z5068,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2153,Z5758,Z2153,Z2153⟩,⟨Z2996,Z6640,Z2996,Z2996⟩⟩,⟨⟨Z678,Z4312,(R Z7539 u82 82),Z678⟩,⟨(R u32 Z1577 32),Z5233,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2292,(R Z5992 u68 68),Z2292,Z2292⟩,⟨Z3154,(R (R Z6799 u68 68) u82 82),Z3154,Z3154⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),Z4534,Z7703,(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨Z1763,Z5381,Z1763,Z1763⟩,⟨(R u48 Z2458 48),Z6202,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3434,(R Z6956 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z262,Z3883,(R Z7188 u82 82),Z262⟩,⟨Z1313,Z4848,Z1313,Z1313⟩,⟨(R u103 Z2021 103),Z5597,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u54 Z2852 54),(R Z6442 u83 83),(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨Z501,Z4162,Z7445,Z501⟩,⟨(R u21 Z1477 21),Z5101,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R Z2184 u110 110),Z5809,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3044,Z6712,Z3044,Z3044⟩⟩,⟨⟨Z739,Z4366,(R Z7580 u83 83),Z739⟩,⟨(R u32 Z1627 32),Z5262,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2317,Z6035,Z2317,Z2317⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z6829 u68 68),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z4586,Z7752,(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1837,Z5416,Z1837,Z1837⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6308,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3510,Z7032,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z291,Z4010,(R Z7220 u83 83),Z291⟩,⟨Z1349,Z4927,Z1349,Z1349⟩,⟨(R u112 (R u103 Z2058 103) 112),Z5669,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u113 Z2930 113),Z6534,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4214,Z7484,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R Z1514 u85 85),Z5150,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u75 Z2225 75),Z5863,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3086,(R Z6738 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4426,(R Z7598 u83 83),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1649 96),Z5307,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2345 u110 110),Z6096,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3249,(R Z6855 u68 68),Z3249,Z3249⟩⟩,⟨⟨(R u21 Z1162 21),Z4670,Z7801,(R u21 Z1162 21)⟩,⟨(R Z1869 u68 68),Z5455,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2628,Z6344,Z2628,Z2628⟩,⟨Z3617,(R Z7084 u82 82),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3761,Z7120,(R u65 Z30 65)⟩,⟨(R u32 Z1221 32),Z4751,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u54 Z1934 54),Z5496,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u113 Z2718 113),(R Z6390 u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z353,Z4070,(R Z7400 u82 82),Z353⟩,⟨(R Z1408 u83 83),Z5054,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R Z2131 u73 73),Z5734,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2984,Z6598,Z2984,Z2984⟩⟩,⟨⟨Z648,Z4274,(R Z7523 u82 82),Z648⟩,⟨(R u96 Z1556 96),Z5208,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),(R Z5958 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3132,(R Z6785 u68 68),Z3132,Z3132⟩⟩,⟨⟨Z990,Z4494,(R Z7627 u83 83),Z990⟩,⟨Z1749,Z5362,Z1749,Z1749⟩,⟨(R u112 Z2428 112),Z6162,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3335,(R Z6932 u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z158,Z3863,Z7150,Z158⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z4785,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u103 Z2006 103),Z5541,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R (R (R Z2810 u39 39) u51 51) u53 53) u183 183),(R Z6421 u83 83),(R (R (R (R Z2810 u39 39) u51 51) u53 53) u183 183),(R (R (R (R Z2810 u39 39) u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z405 u68 68),Z4122,(R Z7420 u83 83),(R Z405 u68 68)⟩,⟨(R u96 Z1450 96),Z5072,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2162,Z5779,Z2162,Z2162⟩,⟨Z3005,Z6660,Z3005,Z3005⟩⟩,⟨⟨Z695,Z4326,(R Z7545 u82 82),Z695⟩,⟨(R u32 Z1581 32),Z5240,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2303,(R Z6000 u68 68),Z2303,Z2303⟩,⟨Z3158,(R (R Z6804 u68 68) u82 82),Z3158,Z3158⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z4546,Z7711,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u103 Z1796 103),Z5388,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u48 Z2466 48),Z6212,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3451,(R Z6963 u83 83),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z3974,(R (R Z7202 u82 82) u83 83),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1317,Z4861,Z1317,Z1317⟩,⟨(R u103 Z2025 103),Z5634,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2873,Z6494,Z2873,Z2873⟩⟩,⟨⟨Z505,Z4174,Z7453,Z505⟩,⟨(R u21 Z1483 21),Z5117,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2189,Z5814,Z2189,Z2189⟩,⟨(R Z3050 u115 115),(R (R Z6718 u68 68) u83 83),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z747 u11 11),Z4378,(R Z7585 u83 83),(R Z747 u11 11)⟩,⟨(R u32 Z1632 32),Z5266,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2333,(R Z6048 u82 82),Z2333,Z2333⟩,⟨Z3223,(R Z6833 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4598,Z7768,(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1844,Z5426,Z1844,Z1844⟩,⟨(R u113 Z2510 113),Z6316,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3543,Z7050,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z295,Z4022,(R Z7225 u83 83),Z295⟩,⟨Z1356,Z4935,Z1356,Z1356⟩,⟨(R u112 Z2067 112),Z5679,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2937 113),Z6540,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z587 u11 11),Z4234,(R (R Z7493 u82 82) u83 83),(R Z587 u11 11)⟩,⟨(R Z1518 u85 85),Z5161,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2229,Z5867,Z2229,Z2229⟩,⟨Z3093,(R Z6745 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4436,(R Z7603 u83 83),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1653 96),Z5312,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2351 48),Z6111,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3255,(R Z6870 u68 68),Z3255,Z3255⟩⟩,⟨⟨Z1184,Z4690,Z7817,Z1184⟩,⟨(R (R (R (R (R Z1894 u5 5) u33 33) u39 39) u53 53) u165 165),Z5463,(R (R (R (R (R Z1894 u5 5) u33 33) u39 39) u53 53) u165 165),(R (R (R (R (R Z1894 u5 5) u33 33) u39 39) u53 53) u165 165)⟩,⟨Z2648,(R (R Z6350 u82 82) u83 83),Z2648,Z2648⟩,⟨Z3654,(R Z7088 u82 82),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3826,Z7125,(R u65 Z70 65)⟩,⟨(R u96 Z1236 96),Z4763,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u54 Z1943 54),Z5501,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 Z2748 54),(R Z6400 u82 82),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z359,Z4080,(R Z7404 u82 82),Z359⟩,⟨(R u32 Z1419 32),Z5059,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,Z5745,Z2136,Z2136⟩,⟨Z2988,Z6606,Z2988,Z2988⟩⟩,⟨⟨Z660,Z4286,(R Z7529 u82 82),Z660⟩,⟨(R u96 Z1560 96),Z5217,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),(R (R Z5974 u68 68) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3140,(R Z6790 u68 68),Z3140,Z3140⟩⟩,⟨⟨Z1001,Z4506,(R Z7631 u83 83),Z1001⟩,⟨Z1754,Z5370,Z1754,Z1754⟩,⟨(R u112 (R u103 Z2432 103) 112),(R Z6178 u82 82),(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨Z3392,(R (R Z6946 u82 82) u83 83),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3875,Z7155,(R u65 Z221 65)⟩,⟨(R Z1301 u73 73),Z4803,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R u103 Z2013 103),Z5569,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2823 103),(R Z6426 u83 83),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z475,Z4130,Z7435,Z475⟩,⟨(R u96 Z1457 96),Z5083,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2170,Z5786,Z2170,Z2170⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z6672,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z705,Z4336,(R Z7551 u82 82),Z705⟩,⟨(R u96 Z1601 96),Z5245,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2308,(R Z6006 u68 68),Z2308,Z2308⟩,⟨(R u54 Z3167 54),(R (R Z6809 u68 68) u83 83),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z1095,Z4562,Z7717,Z1095⟩,⟨Z1821,Z5408,Z1821,Z1821⟩,⟨(R u112 Z2474 112),Z6224,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3456,(R Z6968 u83 83),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z281,Z3984,(R Z7207 u82 82),Z281⟩,⟨Z1327,Z4903,Z1327,Z1327⟩,⟨(R u103 Z2029 103),Z5647,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2888 u118 118),Z6502,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R Z509 u73 73),Z4190,Z7459,(R Z509 u73 73)⟩,⟨Z1489,Z5138,Z1489,Z1489⟩,⟨Z2206,Z5849,Z2206,Z2206⟩,⟨Z3060,(R Z6724 u68 68),Z3060,Z3060⟩⟩,⟨⟨(R u75 Z762 75),Z4394,(R Z7589 u83 83),(R u75 Z762 75)⟩,⟨(R u32 Z1638 32),Z5281,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2337,Z6064,Z2337,Z2337⟩,⟨Z3228,(R Z6841 u68 68),Z3228,Z3228⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4610,Z7780,(R (R Z1147 u82 82) u118 118)⟩,⟨Z1850,Z5439,Z1850,Z1850⟩,⟨(R u113 Z2518 113),Z6324,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3572,Z7073,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z299,Z4034,Z7248,Z299⟩,⟨Z1360,Z4981,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z5705,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2958,Z6556,Z2958,Z2958⟩⟩,⟨⟨(R u75 Z594 75),Z4242,(R (R Z7498 u82 82) u83 83),(R u75 Z594 75)⟩,⟨(R u32 Z1522 32),Z5178,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2234 75),Z5871,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3101,(R Z6753 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4450,(R Z7608 u83 83),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1657 96),Z5320,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2361 48),(R Z6120 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3262,(R Z6878 u68 68),Z3262,Z3262⟩⟩,⟨⟨(R Z1198 u85 85),Z4706,Z7837,(R Z1198 u85 85)⟩,⟨(R u103 Z1900 103),Z5470,(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6359 u82 82),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3710,(R Z7094 u82 82),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3830,Z7131,(R u3 (R u1 Z92 1) 3)⟩,⟨(R u96 Z1244 96),Z4773,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1957,Z5505,Z1957,Z1957⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z6410 u83 83),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z378,Z4094,(R Z7410 u82 82),Z378⟩,⟨(R u32 Z1426 32),Z5063,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2142,Z5750,Z2142,Z2142⟩,⟨Z2992,Z6624,Z2992,Z2992⟩⟩,⟨⟨(R Z669 u73 73),Z4298,(R Z7535 u82 82),(R Z669 u73 73)⟩,⟨(R u32 Z1573 32),Z5221,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2281 112),(R (R Z5979 u68 68) u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3147,(R (R Z6795 u68 68) u82 82),Z3147,Z3147⟩⟩,⟨⟨Z1014,Z4516,Z7695,Z1014⟩,⟨Z1759,Z5376,Z1759,Z1759⟩,⟨(R u112 (R u103 Z2436 103) 112),Z6190,(R u112 (R u103 Z2436 103) 112),(R u112 (R u103 Z2436 103) 112)⟩,⟨Z3397,(R Z6951 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3879,Z7161,(R u65 Z233 65)⟩,⟨(R Z1306 u73 73),Z4811,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨(R u103 Z2017 103),Z5583,(R u103 Z2017 103),(R u103 Z2017 103)⟩,⟨Z2840,(R Z6436 u83 83),Z2840,Z2840⟩⟩,⟨⟨Z497,Z4146,Z7440,Z497⟩,⟨(R u21 Z1471 21),Z5093,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2177,Z5799,Z2177,Z2177⟩,⟨Z3031,Z6700,Z3031,Z3031⟩⟩,⟨⟨(R Z721 u110 110),Z4350,(R Z7562 u82 82),(R Z721 u110 110)⟩,⟨(R u96 Z1605 96),Z5257,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2313,(R Z6022 u68 68),Z2313,Z2313⟩,⟨Z3191,(R (R Z6814 u68 68) u83 83),Z3191,Z3191⟩⟩,⟨⟨(R u21 Z1100 21),Z4570,Z7735,(R u21 Z1100 21)⟩,⟨Z1828,Z5412,Z1828,Z1828⟩,⟨(R u112 Z2482 112),(R Z6296 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3463,Z6991,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z287,Z3994,(R Z7216 u83 83),Z287⟩,⟨Z1333,Z4910,Z1333,Z1333⟩,⟨(R u48 Z2045 48),Z5651,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2921 113),Z6524,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 Z548 75),Z4204,Z7475,(R u75 Z548 75)⟩,⟨Z1504,Z5144,Z1504,Z1504⟩,⟨Z2217,Z5858,Z2217,Z2217⟩,⟨Z3078,(R Z6729 u68 68),Z3078,Z3078⟩⟩,⟨⟨(R u75 Z767 75),Z4410,(R Z7594 u83 83),(R u75 Z767 75)⟩,⟨(R u96 Z1645 96),Z5303,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2341,Z6076,Z2341,Z2341⟩,⟨Z3234,(R Z6848 u68 68),Z3234,Z3234⟩⟩,⟨⟨(R u21 Z1152 21),Z4654,Z7785,(R u21 Z1152 21)⟩,⟨Z1865,Z5445,Z1865,Z1865⟩,⟨(R u113 Z2550 113),Z6336,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3596,Z7078,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z308,Z4050,Z7262,Z308⟩,⟨Z1373,Z5008,Z1373,Z1373⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z5712,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z6572,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z618,Z4254,(R Z7514 u82 82),Z618⟩,⟨(R u32 Z1532 32),Z5185,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),Z5914,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3108,(R Z6760 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z4462,(R Z7612 u83 83),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5325,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2401,Z6134,Z2401,Z2401⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6893,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u32 Z1206 32),Z4720,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u103 Z1911 103),Z5477,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨Z2672,(R Z6366 u82 82),Z2672,Z2672⟩,⟨Z3733,(R Z7099 u83 83),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R Z7105 u83 83),(R u65 Z22 65)⟩,⟨(R u32 Z1216 32),Z4736,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u54 Z1930 54),Z5492,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R Z2677 u115 115),(R Z6378 u82 82),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R u103 Z342 103),Z4064,Z7290,(R u103 Z342 103)⟩,⟨(R u75 Z1396 75),Z5019,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2115,Z5721,Z2115,Z2115⟩,⟨Z2978,Z6588,Z2978,Z2978⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z4268,(R Z7520 u82 82),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1547 96),Z5197,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),(R Z5954 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z6782 u68 68),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u3 Z953 3),Z4478,(R Z7620 u83 83),(R u3 Z953 3)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5353,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2408 48),Z6148,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6906,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3860,Z7144,(R u3 Z148 3)⟩,⟨Z1255,Z4782,Z1255,Z1255⟩,⟨(R (R Z1975 u110 110) u118 118),Z5531,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2796,(R Z6416 u83 83),Z2796,Z2796⟩⟩,⟨⟨(R Z401 u68 68),Z4110,(R Z7416 u83 83),(R Z401 u68 68)⟩,⟨(R u96 Z1444 96),Z5069,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2156,Z5759,Z2156,Z2156⟩,⟨Z2997,Z6644,Z2997,Z2997⟩⟩,⟨⟨Z692,Z4314,(R Z7540 u82 82),Z692⟩,⟨(R u32 Z1578 32),Z5234,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,(R Z5994 u68 68),Z2295,Z2295⟩,⟨Z3155,(R (R Z6800 u68 68) u82 82),Z3155,Z3155⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z4536,Z7704,(R (R Z1040 u68 68) u83 83)⟩,⟨Z1765,Z5383,Z1765,Z1765⟩,⟨(R u48 Z2460 48),Z6204,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3436,(R Z6960 u83 83),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z263,Z3884,(R Z7189 u83 83),Z263⟩,⟨Z1314,Z4849,Z1314,Z1314⟩,⟨(R u103 Z2022 103),Z5603,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u54 Z2853 54),(R Z6444 u83 83),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z502,Z4164,Z7446,Z502⟩,⟨(R u21 Z1480 21),Z5104,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R Z2185 u110 110),Z5811,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3046 u115 115),(R Z6714 u68 68),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z740,Z4368,(R Z7581 u83 83),Z740⟩,⟨(R u32 Z1628 32),Z5263,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2318,Z6036,Z2318,Z2318⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z6830 u68 68),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z1112,Z4588,Z7753,Z1112⟩,⟨Z1839,Z5417,Z1839,Z1839⟩,⟨(R u113 Z2507 113),Z6310,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3515,(R Z7040 u83 83),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z292,Z4012,(R Z7221 u83 83),Z292⟩,⟨Z1352,Z4932,Z1352,Z1352⟩,⟨(R u112 (R u103 Z2061 103) 112),Z5671,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u113 Z2933 113),Z6535,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4218,(R (R Z7490 u82 82) u83 83),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1515,Z5152,Z1515,Z1515⟩,⟨Z2226,Z5864,Z2226,Z2226⟩,⟨Z3087,(R Z6739 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4430,(R Z7599 u83 83),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1650 96),Z5308,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2346 u110 110),Z6100,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3251,(R Z6857 u68 68),Z3251,Z3251⟩⟩,⟨⟨(R u21 Z1163 21),Z4678,Z7806,(R u21 Z1163 21)⟩,⟨(R Z1870 u68 68),Z5459,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2645,Z6346,Z2645,Z2645⟩,⟨Z3618,(R Z7085 u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3762,Z7121,(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u96 Z1229 96),Z4753,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1937,Z5497,Z1937,Z1937⟩,⟨(R u113 Z2719 113),(R Z6392 u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z4074,(R Z7401 u82 82),Z354⟩,⟨Z1413,Z5056,Z1413,Z1413⟩,⟨(R Z2133 u73 73),Z5738,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2985,Z6600,Z2985,Z2985⟩⟩,⟨⟨Z652,Z4276,(R Z7524 u82 82),Z652⟩,⟨(R u96 Z1557 96),Z5211,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),(R Z5962 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3133,(R Z6786 u68 68),Z3133,Z3133⟩⟩,⟨⟨Z992,Z4496,(R Z7628 u83 83),Z992⟩,⟨Z1750,Z5363,Z1750,Z1750⟩,⟨(R u112 (R u103 Z2429 103) 112),Z6164,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨Z3337,(R Z6933 u83 83),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z159,Z3864,Z7151,Z159⟩,⟨Z1281,Z4799,Z1281,Z1281⟩,⟨(R u103 Z2007 103),Z5547,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2815,(R Z6422 u83 83),Z2815,Z2815⟩⟩,⟨⟨Z459,Z4124,(R Z7421 u83 83),Z459⟩,⟨(R u96 Z1451 96),Z5073,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2164,Z5780,Z2164,Z2164⟩,⟨Z3006,Z6664,Z3006,Z3006⟩⟩,⟨⟨Z697,Z4330,(R Z7546 u82 82),Z697⟩,⟨(R u32 Z1582 32),Z5242,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2304,(R Z6002 u68 68),Z2304,Z2304⟩,⟨(R u54 Z3163 54),(R (R Z6805 u68 68) u82 82),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z4550,Z7712,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5398,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2467 48),Z6218,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3452,(R Z6964 u83 83),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3976,(R Z7204 u82 82),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1321,Z4863,Z1321,Z1321⟩,⟨(R u103 Z2026 103),Z5636,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2876,Z6496,Z2876,Z2876⟩⟩,⟨⟨(R Z506 u73 73),Z4178,Z7454,(R Z506 u73 73)⟩,⟨(R u21 Z1484 21),Z5122,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2192,Z5816,Z2192,Z2192⟩,⟨(R Z3051 u115 115),(R Z6720 u68 68),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z748,Z4382,(R Z7586 u83 83),Z748⟩,⟨(R u32 Z1633 32),Z5267,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2334,(R Z6050 u83 83),Z2334,Z2334⟩,⟨Z3224,(R Z6836 u68 68),Z3224,Z3224⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4602,Z7769,(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1845,Z5427,Z1845,Z1845⟩,⟨(R u113 Z2515 113),Z6318,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3563,(R Z7068 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z296,Z4024,(R Z7226 u83 83),Z296⟩,⟨(R Z1357 u82 82),Z4945,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u112 Z2070 112),Z5692,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2939 113),Z6544,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z588 u11 11),Z4236,(R (R Z7494 u82 82) u83 83),(R Z588 u11 11)⟩,⟨Z1519,Z5163,Z1519,Z1519⟩,⟨(R u75 Z2230 75),Z5868,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3094,(R Z6749 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4442,(R Z7604 u83 83),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1654 96),Z5316,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2352 48),(R Z6114 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3258,(R Z6871 u68 68),Z3258,Z3258⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4694,Z7819,(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5464,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z6351 u82 82) u83 83),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3656,(R Z7089 u82 82),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3827,Z7128,(R (R Z87 u68 68) u82 82)⟩,⟨(R u96 Z1238 96),Z4767,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u54 Z1944 54),Z5502,(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u54 Z2749 54),(R Z6405 u83 83),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z360,Z4082,(R Z7405 u82 82),Z360⟩,⟨(R u32 Z1420 32),Z5060,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2138,Z5746,Z2138,Z2138⟩,⟨Z2989,Z6608,Z2989,Z2989⟩⟩,⟨⟨(R Z665 u73 73),Z4288,(R Z7531 u82 82),(R Z665 u73 73)⟩,⟨(R u96 Z1561 96),Z5218,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2275 112),(R (R Z5976 u68 68) u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3141,(R Z6791 u68 68),Z3141,Z3141⟩⟩,⟨⟨Z1002,Z4510,Z7688,Z1002⟩,⟨Z1755,Z5371,Z1755,Z1755⟩,⟨(R u112 Z2433 112),(R Z6181 u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3393,(R Z6948 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3876,Z7157,(R u65 Z225 65)⟩,⟨Z1302,Z4804,Z1302,Z1302⟩,⟨(R u103 Z2014 103),Z5571,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u103 Z2827 103),(R Z6428 u83 83),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z478,Z4134,Z7436,Z478⟩,⟨(R u96 Z1458 96),Z5088,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2171,Z5787,Z2171,Z2171⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z6692,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z718,Z4342,(R Z7553 u82 82),Z718⟩,⟨(R u96 Z1602 96),Z5247,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2310,(R Z6008 u68 68),Z2310,Z2310⟩,⟨(R u54 Z3175 54),(R (R Z6810 u68 68) u83 83),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u21 Z1096 21),Z4564,Z7720,(R u21 Z1096 21)⟩,⟨Z1822,Z5409,Z1822,Z1822⟩,⟨(R u112 Z2475 112),Z6228,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3458,(R Z6969 u83 83),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z282,Z3986,(R Z7208 u82 82),Z282⟩,⟨Z1328,Z4904,Z1328,Z1328⟩,⟨Z2030,Z5648,Z2030,Z2030⟩,⟨(R Z2890 u118 118),Z6508,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z510 u73 73),Z4194,Z7460,(R Z510 u73 73)⟩,⟨Z1498,Z5139,Z1498,Z1498⟩,⟨(R Z2211 u11 11),Z5852,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3061,(R Z6725 u68 68),Z3061,Z3061⟩⟩,⟨⟨(R u75 Z763 75),Z4398,(R Z7590 u83 83),(R u75 Z763 75)⟩,⟨(R u32 Z1642 32),Z5283,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2338,Z6066,Z2338,Z2338⟩,⟨Z3229,(R Z6842 u68 68),Z3229,Z3229⟩⟩,⟨⟨Z1148,Z4614,Z7781,Z1148⟩,⟨Z1852,Z5440,Z1852,Z1852⟩,⟨(R u113 Z2519 113),Z6326,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,Z7074,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z300,Z4038,Z7251,Z300⟩,⟨Z1362,Z5001,Z1362,Z1362⟩,⟨(R u112 Z2076 112),Z5706,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2959,Z6560,Z2959,Z2959⟩⟩,⟨⟨(R u75 Z595 75),Z4246,(R (R Z7499 u82 82) u83 83),(R u75 Z595 75)⟩,⟨(R u32 Z1523 32),Z5179,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u75 Z2235 75),Z5872,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3103,(R Z6754 u68 68),Z3103,Z3103⟩⟩,⟨⟨Z894,Z4452,(R Z7609 u83 83),Z894⟩,⟨(R u96 Z1658 96),Z5322,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2362 48),Z6126,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3264,(R Z6887 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4710,Z7851,(R (R Z1200 u83 83) u85 85)⟩,⟨(R u103 Z1901 103),Z5471,(R u103 Z1901 103),(R u103 Z1901 103)⟩,⟨Z2665,(R Z6360 u82 82),Z2665,Z2665⟩,⟨Z3716,(R Z7096 u83 83),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3831,Z7133,(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1245 96),Z4774,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1963,Z5506,Z1963,Z1963⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z6412 u83 83),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z379,Z4096,(R Z7412 u83 83),Z379⟩,⟨(R u32 Z1430 32),Z5064,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2144,Z5751,Z2144,Z2144⟩,⟨Z2993,Z6628,Z2993,Z2993⟩⟩,⟨⟨(R Z670 u73 73),Z4302,(R Z7536 u82 82),(R Z670 u73 73)⟩,⟨(R u32 Z1574 32),Z5224,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2285 112),(R (R Z5980 u68 68) u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3151,(R (R Z6796 u68 68) u82 82),Z3151,Z3151⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),Z4518,Z7697,(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨Z1760,Z5377,Z1760,Z1760⟩,⟨(R u112 Z2437 112),Z6194,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3399,(R Z6952 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3880,Z7168,(R u65 Z238 65)⟩,⟨Z1307,Z4812,Z1307,Z1307⟩,⟨(R u103 Z2018 103),Z5584,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u54 Z2841 54),(R Z6437 u83 83),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z498,Z4148,Z7441,Z498⟩,⟨(R u21 Z1474 21),Z5097,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2178,Z5800,Z2178,Z2178⟩,⟨Z3032,Z6704,Z3032,Z3032⟩⟩,⟨⟨(R Z723 u110 110),Z4354,(R Z7565 u82 82),(R Z723 u110 110)⟩,⟨(R u96 Z1606 96),Z5258,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2314,(R Z6024 u68 68),Z2314,Z2314⟩,⟨(R (R Z3205 u110 110) u118 118),(R (R Z6815 u68 68) u83 83),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R u21 Z1101 21),Z4574,Z7737,(R u21 Z1101 21)⟩,⟨Z1831,Z5413,Z1831,Z1831⟩,⟨(R u112 Z2483 112),(R Z6297 u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3464,Z7003,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z288,Z3998,(R Z7217 u83 83),Z288⟩,⟨Z1336,Z4911,Z1336,Z1336⟩,⟨(R u48 Z2047 48),Z5652,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2924 113),Z6528,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 Z557 75),Z4206,Z7476,(R u75 Z557 75)⟩,⟨Z1508,Z5145,Z1508,Z1508⟩,⟨(R u75 Z2219 75),Z5859,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3080,(R Z6731 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u75 Z768 75),Z4414,(R Z7595 u83 83),(R u75 Z768 75)⟩,⟨(R u96 Z1646 96),Z5304,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2342 u110 110),Z6080,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3235,(R Z6850 u68 68),Z3235,Z3235⟩⟩,⟨⟨(R u21 Z1159 21),Z4658,Z7792,(R u21 Z1159 21)⟩,⟨(R Z1866 u68 68),Z5452,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2551 113),Z6338,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3614,Z7080,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4054,Z7265,(R u3 Z317 3)⟩,⟨Z1375,Z5012,Z1375,Z1375⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z5713,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z6574,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z621,Z4258,(R Z7515 u82 82),Z621⟩,⟨(R u32 Z1533 32),Z5186,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2247 48),Z5922,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3109,(R Z6761 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z4466,(R Z7614 u83 83),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5330,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2402 48),Z6136,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6895,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u32 Z1209 32),Z4722,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u103 Z1912 103),Z5478,(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨Z2673,(R Z6370 u82 82),Z2673,Z2673⟩,⟨Z3735,(R Z7100 u83 83),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R Z7106 u83 83),(R u65 Z23 65)⟩,⟨(R u32 Z1218 32),Z4737,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1931,Z5493,Z1931,Z1931⟩,⟨(R Z2678 u115 115),(R Z6380 u82 82),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R u103 Z346 103),Z4066,Z7291,(R u103 Z346 103)⟩,⟨(R u75 Z1402 75),Z5020,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2121,Z5723,Z2121,Z2121⟩,⟨Z2979,Z6592,Z2979,Z2979⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4270,(R Z7521 u82 82),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1548 96),Z5198,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),(R Z5955 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z6783 u68 68),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z4486,(R Z7621 u83 83),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5359,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2411 48),Z6156,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3331,Z6908,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3861,Z7145,(R u3 Z150 3)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z4783,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5537,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R (R Z2808 u39 39) u51 51) u53 53) u183 183),(R Z6418 u83 83),(R (R (R (R Z2808 u39 39) u51 51) u53 53) u183 183),(R (R (R (R Z2808 u39 39) u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z403,Z4114,(R Z7417 u83 83),Z403⟩,⟨(R u96 Z1445 96),Z5070,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2158,Z5775,Z2158,Z2158⟩,⟨Z2998,Z6648,Z2998,Z2998⟩⟩,⟨⟨Z693,Z4318,(R Z7542 u82 82),Z693⟩,⟨(R u32 Z1579 32),Z5236,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2300,(R Z5996 u68 68),Z2300,Z2300⟩,⟨Z3156,(R (R Z6802 u68 68) u82 82),Z3156,Z3156⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z4538,Z7705,(R (R Z1041 u68 68) u82 82)⟩,⟨(R u3 Z1774 3),Z5385,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2461 48),Z6206,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3437,(R Z6961 u83 83),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z267,Z3885,Z7191,Z267⟩,⟨Z1315,Z4854,Z1315,Z1315⟩,⟨(R u103 Z2023 103),Z5604,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2865,(R Z6446 u83 83),Z2865,Z2865⟩⟩,⟨⟨Z503,Z4170,Z7451,Z503⟩,⟨(R u21 Z1481 21),Z5110,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R Z2187 u110 110),Z5812,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3047 u115 115),(R Z6716 u68 68),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z745 u11 11),Z4370,(R Z7582 u83 83),(R Z745 u11 11)⟩,⟨(R u32 Z1629 32),Z5264,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2319,Z6042,Z2319,Z2319⟩,⟨Z3211,(R Z6831 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u54 Z1114 54),Z4594,Z7755,(R u54 Z1114 54)⟩,⟨Z1840,Z5420,Z1840,Z1840⟩,⟨(R u113 Z2508 113),Z6312,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,Z7042,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z293,Z4014,(R Z7223 u83 83),Z293⟩,⟨(R Z1354 u82 82),Z4933,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z5676,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u113 Z2934 113),Z6536,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4226,(R (R Z7491 u82 82) u83 83),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R Z1516 u85 85),Z5158,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2227,Z5865,Z2227,Z2227⟩,⟨Z3088,(R Z6740 u68 68),Z3088,Z3088⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4432,(R Z7601 u83 83),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1651 96),Z5309,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2349 48),Z6102,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3252,(R Z6862 u68 68),Z3252,Z3252⟩⟩,⟨⟨(R u21 Z1164 21),Z4682,Z7813,(R u21 Z1164 21)⟩,⟨Z1871,Z5460,Z1871,Z1871⟩,⟨Z2646,Z6348,Z2646,Z2646⟩,⟨Z3619,(R Z7086 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3763,Z7122,(R u65 Z66 65)⟩,⟨(R u96 Z1232 96),Z4757,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u54 Z1941 54),Z5499,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u113 Z2724 113),(R Z6396 u82 82),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z356,Z4076,(R Z7402 u82 82),Z356⟩,⟨(R u32 Z1414 32),Z5057,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2134 u73 73),Z5743,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2986,Z6602,Z2986,Z2986⟩⟩,⟨⟨Z653,Z4278,(R Z7525 u82 82),Z653⟩,⟨(R u96 Z1558 96),Z5212,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),(R Z5964 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3134,(R Z6787 u68 68),Z3134,Z3134⟩⟩,⟨⟨Z993,Z4498,(R Z7629 u83 83),Z993⟩,⟨Z1752,Z5368,Z1752,Z1752⟩,⟨(R u112 Z2430 112),Z6168,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3339,Z6935,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z160,Z3873,Z7152,Z160⟩,⟨Z1284,Z4800,Z1284,Z1284⟩,⟨(R u103 Z2009 103),Z5548,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2821 103),(R Z6424 u83 83),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z471,Z4126,(R Z7422 u83 83),Z471⟩,⟨(R u96 Z1452 96),Z5077,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2165,Z5784,Z2165,Z2165⟩,⟨Z3009,Z6668,Z3009,Z3009⟩⟩,⟨⟨Z702,Z4332,(R Z7548 u82 82),Z702⟩,⟨(R u96 Z1599 96),Z5243,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2305,(R Z6004 u68 68),Z2305,Z2305⟩,⟨Z3165,(R (R Z6807 u68 68) u83 83),Z3165,Z3165⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z4554,Z7714,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1818,Z5404,Z1818,Z1818⟩,⟨(R u48 Z2471 48),Z6220,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3454,(R Z6965 u83 83),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z276,Z3978,(R Z7205 u82 82),Z276⟩,⟨Z1322,Z4867,Z1322,Z1322⟩,⟨(R u103 Z2027 103),Z5640,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2885,Z6498,Z2885,Z2885⟩⟩,⟨⟨(R Z507 u73 73),Z4182,Z7455,(R Z507 u73 73)⟩,⟨Z1485,Z5127,Z1485,Z1485⟩,⟨Z2201,Z5847,Z2201,Z2201⟩,⟨Z3052,(R Z6722 u68 68),Z3052,Z3052⟩⟩,⟨⟨(R Z749 u11 11),Z4384,(R Z7587 u83 83),(R Z749 u11 11)⟩,⟨(R u32 Z1634 32),Z5272,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2335,Z6058,Z2335,Z2335⟩,⟨Z3225,(R Z6838 u68 68),Z3225,Z3225⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4604,Z7775,(R (R Z1145 u85 85) u118 118)⟩,⟨Z1846,Z5428,Z1846,Z1846⟩,⟨(R u113 Z2516 113),Z6320,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,(R Z7069 u83 83),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z297,Z4026,Z7241,Z297⟩,⟨(R Z1358 u82 82),Z4957,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u112 Z2071 112),Z5702,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2942,Z6546,Z2942,Z2942⟩⟩,⟨⟨(R Z590 u11 11),Z4238,(R (R Z7495 u82 82) u83 83),(R Z590 u11 11)⟩,⟨(R u32 Z1520 32),Z5173,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u75 Z2231 75),Z5869,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3099,(R (R Z6750 u68 68) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4444,(R Z7605 u83 83),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1655 96),Z5317,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2359 48),(R Z6116 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3260,(R Z6872 u68 68),Z3260,Z3260⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4698,Z7820,(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R (R (R (R Z1897 u5 5) u33 33) u39 39) u53 53) u165 165),Z5467,(R (R (R (R (R Z1897 u5 5) u33 33) u39 39) u53 53) u165 165),(R (R (R (R (R Z1897 u5 5) u33 33) u39 39) u53 53) u165 165)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z6352 u82 82) u83 83),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3660,(R Z7091 u82 82),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3828,Z7129,(R u3 (R u1 Z89 1) 3)⟩,⟨(R u96 Z1241 96),Z4768,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1951,Z5503,Z1951,Z1951⟩,⟨(R u54 Z2750 54),(R Z6408 u83 83),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z375,Z4084,(R Z7407 u82 82),Z375⟩,⟨(R u32 Z1424 32),Z5061,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2140,Z5748,Z2140,Z2140⟩,⟨Z2990,Z6616,Z2990,Z2990⟩⟩,⟨⟨(R Z666 u73 73),Z4290,(R Z7532 u82 82),(R Z666 u73 73)⟩,⟨Z1570,Z5219,Z1570,Z1570⟩,⟨(R u112 Z2279 112),(R (R Z5977 u68 68) u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3145,(R Z6792 u68 68),Z3145,Z3145⟩⟩,⟨⟨Z1005,Z4512,Z7691,Z1005⟩,⟨Z1756,Z5372,Z1756,Z1756⟩,⟨(R u112 Z2434 112),(R Z6182 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3394,(R Z6949 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3877,Z7159,(R u65 Z227 65)⟩,⟨(R Z1304 u73 73),Z4806,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R u103 Z2015 103),Z5581,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2833 103),(R Z6433 u83 83),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4138,Z7437,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1463,Z5091,Z1463,Z1463⟩,⟨Z2172,Z5788,Z2172,Z2172⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z6696,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z719 u110 110),Z4344,(R Z7554 u82 82),(R Z719 u110 110)⟩,⟨(R u96 Z1603 96),Z5253,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2311,(R Z6016 u68 68),Z2311,Z2311⟩,⟨(R u54 Z3176 54),(R (R Z6811 u68 68) u83 83),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u21 Z1098 21),Z4566,Z7721,(R u21 Z1098 21)⟩,⟨Z1826,Z5410,Z1826,Z1826⟩,⟨(R u112 Z2476 112),Z6232,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3460,(R Z6970 u83 83),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z283,Z3988,(R Z7209 u82 82),Z283⟩,⟨Z1329,Z4905,Z1329,Z1329⟩,⟨(R u48 Z2041 48),Z5649,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2891,Z6512,Z2891,Z2891⟩⟩,⟨⟨(R u75 Z544 75),Z4198,Z7470,(R u75 Z544 75)⟩,⟨Z1499,Z5141,Z1499,Z1499⟩,⟨(R Z2212 u11 11),Z5853,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3075,(R Z6727 u68 68),Z3075,Z3075⟩⟩,⟨⟨Z764,Z4402,(R Z7591 u83 83),Z764⟩,⟨(R u96 Z1643 96),Z5293,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2339,Z6070,Z2339,Z2339⟩,⟨Z3232,(R Z6844 u68 68),Z3232,Z3232⟩⟩,⟨⟨(R u21 Z1149 21),Z4618,Z7783,(R u21 Z1149 21)⟩,⟨Z1856,Z5441,Z1856,Z1856⟩,⟨(R u113 Z2520 113),Z6328,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3589,Z7075,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4042,Z7253,(R u3 Z305 3)⟩,⟨Z1364,Z5002,Z1364,Z1364⟩,⟨Z2083,Z5707,Z2083,Z2083⟩,⟨Z2962,Z6564,Z2962,Z2962⟩⟩,⟨⟨(R u75 Z601 75),Z4248,(R (R Z7500 u82 82) u83 83),(R u75 Z601 75)⟩,⟨(R u32 Z1530 32),Z5183,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2236,Z5887,Z2236,Z2236⟩,⟨Z3104,(R Z6757 u68 68),Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z4454,(R Z7610 u83 83),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5323,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2363 48),Z6128,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6888 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1201,Z4714,Z7852,Z1201⟩,⟨Z1905,Z5475,Z1905,Z1905⟩,⟨Z2668,(R Z6362 u82 82),Z2668,Z2668⟩,⟨Z3718,(R Z7097 u83 83),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3832,Z7134,(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1247 96),Z4779,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5507,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z6413 u83 83),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z382,Z4098,(R Z7413 u83 83),Z382⟩,⟨(R u32 Z1431 32),Z5066,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2145,Z5752,Z2145,Z2145⟩,⟨Z2994,Z6632,Z2994,Z2994⟩⟩,⟨⟨Z671,Z4306,(R Z7537 u82 82),Z671⟩,⟨(R u32 Z1575 32),Z5230,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),(R Z5986 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3152,(R (R Z6797 u68 68) u82 82),Z3152,Z3152⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4526,Z7698,(R (R Z1037 u82 82) u83 83)⟩,⟨Z1761,Z5378,Z1761,Z1761⟩,⟨(R u48 Z2456 48),Z6196,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3432,(R Z6953 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z247,Z3881,Z7169,Z247⟩,⟨Z1309,Z4816,Z1309,Z1309⟩,⟨(R u103 Z2019 103),Z5585,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u54 Z2843 54),(R Z6438 u83 83),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z499,Z4150,Z7442,Z499⟩,⟨(R u21 Z1475 21),Z5098,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2182,Z5803,Z2182,Z2182⟩,⟨Z3035,Z6708,Z3035,Z3035⟩⟩,⟨⟨Z724,Z4358,(R Z7578 u83 83),Z724⟩,⟨(R u96 Z1607 96),Z5259,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2315,(R Z6026 u68 68),Z2315,Z2315⟩,⟨(R Z3206 u118 118),(R (R Z6816 u68 68) u83 83),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z4578,Z7741,(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1833,Z5414,Z1833,Z1833⟩,⟨(R u112 Z2484 112),(R Z6298 u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3465,Z7006,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z289,Z4002,(R Z7218 u83 83),Z289⟩,⟨Z1339,Z4916,Z1339,Z1339⟩,⟨(R u48 Z2048 48),Z5658,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2927 113),Z6532,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4210,Z7478,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1511,Z5146,Z1511,Z1511⟩,⟨Z2223,Z5860,Z2223,Z2223⟩,⟨Z3081,(R (R Z6734 u68 68) u82 82),Z3081,Z3081⟩⟩,⟨⟨Z774,Z4418,(R Z7596 u83 83),Z774⟩,⟨(R u96 Z1647 96),Z5305,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2343 u110 110),Z6088,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3236,(R Z6852 u68 68),Z3236,Z3236⟩⟩,⟨⟨(R u21 Z1160 21),Z4662,Z7796,(R u21 Z1160 21)⟩,⟨(R Z1867 u68 68),Z5453,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2556 113),Z6340,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3615,Z7081,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u103 Z335 103),Z4058,Z7275,(R u103 Z335 103)⟩,⟨(R Z1381 u11 11),Z5014,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z5714,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z6576,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z622,Z4262,(R Z7516 u82 82),Z622⟩,⟨(R u32 Z1534 32),Z5189,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2248 48),Z5938,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,(R Z6762 u68 68),Z3115,Z3115⟩⟩,⟨⟨Z941,Z4468,(R Z7615 u83 83),Z941⟩,⟨Z1712,Z5336,Z1712,Z1712⟩,⟨(R u48 Z2404 48),Z6138,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6897,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u32 Z1210 32),Z4726,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1922,Z5479,Z1922,Z1922⟩,⟨Z2674,(R Z6372 u82 82),Z2674,Z2674⟩,⟨Z3737,(R Z7101 u83 83),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3760,Z7118,(R u65 Z29 65)⟩,⟨(R u32 Z1219 32),Z4741,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u54 Z1932 54),Z5495,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R Z2679 u115 115),(R Z6388 u82 82),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R Z347 u67 67),Z4068,(R (R Z7398 u82 82) u83 83),(R Z347 u67 67)⟩,⟨(R u75 Z1405 75),Z5053,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2130,Z5733,Z2130,Z2130⟩,⟨Z2983,Z6596,Z2983,Z2983⟩⟩,⟨⟨Z647,Z4272,(R Z7522 u82 82),Z647⟩,⟨(R u96 Z1549 96),Z5203,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),(R Z5956 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z6784 u68 68),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z989,Z4490,(R Z7622 u83 83),Z989⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5360,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R Z2427 u39 39) u175 175),Z6160,(R (R Z2427 u39 39) u175 175),(R (R Z2427 u39 39) u175 175)⟩,⟨Z3333,Z6914,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3862,Z7148,(R u3 Z151 3)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z4784,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u103 Z2004 103),Z5540,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z6420 u83 83),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z404 u68 68),Z4118,(R Z7419 u83 83),(R Z404 u68 68)⟩,⟨(R u96 Z1446 96),Z5071,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2159,Z5776,Z2159,Z2159⟩,⟨Z2999,Z6652,Z2999,Z2999⟩⟩,⟨⟨Z694,Z4322,(R Z7544 u82 82),Z694⟩,⟨(R u32 Z1580 32),Z5238,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2301,(R Z5998 u68 68),Z2301,Z2301⟩,⟨Z3157,(R (R Z6803 u68 68) u82 82),Z3157,Z3157⟩⟩,⟨⟨(R u21 Z1044 21),Z4542,Z7706,(R u21 Z1044 21)⟩,⟨(R (R (R (R Z1786 u33 33) u39 39) u51 51) u163 163),Z5386,(R (R (R (R Z1786 u33 33) u39 39) u51 51) u163 163),(R (R (R (R Z1786 u33 33) u39 39) u51 51) u163 163)⟩,⟨(R u48 Z2465 48),Z6208,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3439,(R Z6962 u83 83),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z3886,Z7193,(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1316,Z4858,Z1316,Z1316⟩,⟨(R u103 Z2024 103),Z5618,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2872,(R Z6448 u83 83),Z2872,Z2872⟩⟩,⟨⟨Z504,Z4172,Z7452,Z504⟩,⟨Z1482,Z5116,Z1482,Z1482⟩,⟨(R Z2188 u110 110),Z5813,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3049 u115 115),(R (R Z6717 u68 68) u82 82),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z746 u11 11),Z4374,(R Z7584 u83 83),(R Z746 u11 11)⟩,⟨(R u32 Z1631 32),Z5265,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2332,Z6044,Z2332,Z2332⟩,⟨Z3222,(R Z6832 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4596,Z7757,(R (R Z1142 u82 82) u85 85)⟩,⟨Z1843,Z5421,Z1843,Z1843⟩,⟨(R u113 Z2509 113),Z6314,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,Z7046,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z294,Z4016,(R Z7224 u83 83),Z294⟩,⟨(R Z1355 u82 82),Z4934,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u112 (R u103 Z2065 103) 112),Z5678,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u113 Z2936 113),Z6538,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z565,Z4230,(R (R Z7492 u82 82) u83 83),Z565⟩,⟨(R Z1517 u85 85),Z5160,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u75 Z2228 75),Z5866,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3092,(R Z6742 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4434,(R Z7602 u83 83),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1652 96),Z5310,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2350 48),Z6110,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3254,(R Z6863 u68 68),Z3254,Z3254⟩⟩,⟨⟨Z1173,Z4686,Z7815,Z1173⟩,⟨(R (R (R (R Z1892 u33 33) u39 39) u53 53) u165 165),Z5462,(R (R (R (R Z1892 u33 33) u39 39) u53 53) u165 165),(R (R (R (R Z1892 u33 33) u39 39) u53 53) u165 165)⟩,⟨Z2647,(R (R Z6349 u82 82) u83 83),Z2647,Z2647⟩,⟨Z3620,(R Z7087 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3764,Z7124,(R u65 Z68 65)⟩,⟨(R u96 Z1235 96),Z4758,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1942,Z5500,Z1942,Z1942⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6398 u82 82),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z357,Z4078,(R Z7403 u82 82),Z357⟩,⟨(R u32 Z1418 32),Z5058,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2135 u73 73),Z5744,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2987,Z6604,Z2987,Z2987⟩⟩,⟨⟨Z654,Z4280,(R Z7528 u82 82),Z654⟩,⟨(R u96 Z1559 96),Z5213,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),(R Z5970 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3135,(R Z6789 u68 68),Z3135,Z3135⟩⟩,⟨⟨Z999,Z4502,(R Z7630 u83 83),Z999⟩,⟨Z1753,Z5369,Z1753,Z1753⟩,⟨(R u112 Z2431 112),Z6174,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3341,Z6945,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z161,Z3874,Z7154,Z161⟩,⟨Z1287,Z4802,Z1287,Z1287⟩,⟨(R u103 Z2010 103),Z5557,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2822,(R Z6425 u83 83),Z2822,Z2822⟩⟩,⟨⟨Z472,Z4128,Z7434,Z472⟩,⟨(R u96 Z1456 96),Z5078,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2166,Z5785,Z2166,Z2166⟩,⟨Z3018,Z6670,Z3018,Z3018⟩⟩,⟨⟨Z703,Z4334,(R Z7549 u82 82),Z703⟩,⟨(R u96 Z1600 96),Z5244,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2306,(R Z6005 u68 68),Z2306,Z2306⟩,⟨(R u54 Z3166 54),(R (R Z6808 u68 68) u83 83),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z4556,Z7715,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1820,Z5405,Z1820,Z1820⟩,⟨(R u112 Z2473 112),Z6222,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3455,(R Z6967 u83 83),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z277,Z3982,(R Z7206 u82 82),Z277⟩,⟨Z1324,Z4900,Z1324,Z1324⟩,⟨(R u103 Z2028 103),Z5643,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2887 u118 118),Z6500,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R Z508 u73 73),Z4186,Z7458,(R Z508 u73 73)⟩,⟨(R u21 Z1486 21),Z5137,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2203,Z5848,Z2203,Z2203⟩,⟨Z3054,(R Z6723 u68 68),Z3054,Z3054⟩⟩,⟨⟨(R u75 Z761 75),Z4386,(R Z7588 u83 83),(R u75 Z761 75)⟩,⟨(R u32 Z1636 32),Z5280,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2336,Z6062,Z2336,Z2336⟩,⟨Z3226,(R Z6839 u68 68),Z3226,Z3226⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4606,Z7778,(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1847,Z5429,Z1847,Z1847⟩,⟨(R u113 Z2517 113),Z6322,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,Z7071,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z298,Z4030,Z7242,Z298⟩,⟨(R Z1359 u82 82),Z4964,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u112 Z2073 112),Z5704,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2946,Z6548,Z2946,Z2946⟩⟩,⟨⟨Z591,Z4240,(R (R Z7497 u82 82) u83 83),Z591⟩,⟨(R u32 Z1521 32),Z5176,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2232,Z5870,Z2232,Z2232⟩,⟨Z3100,(R (R Z6751 u68 68) u83 83),Z3100,Z3100⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4446,(R Z7606 u83 83),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1656 96),Z5318,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2360 48),(R Z6118 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3261,(R Z6873 u68 68),Z3261,Z3261⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4702,Z7827,(R (R Z1197 u83 83) u85 85)⟩,⟨(R u103 Z1899 103),Z5469,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6357 u82 82),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3708,(R Z7093 u82 82),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3829,Z7130,(R u3 (R u1 Z91 1) 3)⟩,⟨(R u96 Z1242 96),Z4769,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1954,Z5504,Z1954,Z1954⟩,⟨(R u54 Z2754 54),(R Z6409 u83 83),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z377,Z4086,(R Z7408 u82 82),Z377⟩,⟨(R u32 Z1425 32),Z5062,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2141,Z5749,Z2141,Z2141⟩,⟨Z2991,Z6620,Z2991,Z2991⟩⟩,⟨⟨(R Z667 u73 73),Z4294,(R Z7533 u82 82),(R Z667 u73 73)⟩,⟨Z1572,Z5220,Z1572,Z1572⟩,⟨(R u112 Z2280 112),(R (R Z5978 u68 68) u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3146,(R (R (R Z6793 u68 68) u82 82) u83 83),Z3146,Z3146⟩⟩,⟨⟨Z1009,Z4514,Z7694,Z1009⟩,⟨Z1758,Z5373,Z1758,Z1758⟩,⟨(R u112 (R u103 Z2435 103) 112),(R Z6184 u83 83),(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨Z3395,(R Z6950 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3878,Z7160,(R u65 Z231 65)⟩,⟨(R Z1305 u73 73),Z4808,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R u103 Z2016 103),Z5582,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2835 u115 115),(R Z6435 u83 83),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4142,Z7438,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1466,Z5092,Z1466,Z1466⟩,⟨Z2176,Z5797,Z2176,Z2176⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z6698,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z720 u110 110),Z4346,(R Z7555 u82 82),(R Z720 u110 110)⟩,⟨(R u96 Z1604 96),Z5256,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2312,(R Z6020 u68 68),Z2312,Z2312⟩,⟨Z3181,(R (R Z6812 u68 68) u83 83),Z3181,Z3181⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z4568,Z7730,(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1827,Z5411,Z1827,Z1827⟩,⟨(R u112 Z2481 112),(R Z6294 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3462,Z6989,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z284,Z3990,(R Z7212 u82 82),Z284⟩,⟨Z1330,Z4906,Z1330,Z1330⟩,⟨(R u48 Z2044 48),Z5650,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2892 u118 118),Z6520,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u75 Z545 75),Z4202,Z7471,(R u75 Z545 75)⟩,⟨Z1502,Z5143,Z1502,Z1502⟩,⟨(R Z2214 u11 11),Z5857,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3077,(R Z6728 u68 68),Z3077,Z3077⟩⟩,⟨⟨Z765,Z4406,(R Z7593 u83 83),Z765⟩,⟨(R u96 Z1644 96),Z5298,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2340,Z6074,Z2340,Z2340⟩,⟨Z3233,(R Z6847 u68 68),Z3233,Z3233⟩⟩,⟨⟨(R u21 Z1151 21),Z4650,Z7784,(R u21 Z1151 21)⟩,⟨Z1858,Z5443,Z1858,Z1858⟩,⟨(R (R u113 Z2521 113) u115 115),Z6334,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3591,Z7076,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z4046,Z7254,(R u3 Z306 3)⟩,⟨Z1371,Z5007,Z1371,Z1371⟩,⟨Z2084,Z5708,Z2084,Z2084⟩,⟨Z2965,Z6568,Z2965,Z2965⟩⟩,⟨⟨(R Z617 u68 68),Z4250,(R Z7513 u82 82),(R Z617 u68 68)⟩,⟨(R u32 Z1531 32),Z5184,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2242,Z5895,Z2242,Z2242⟩,⟨Z3105,(R Z6758 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z4458,(R Z7611 u83 83),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5324,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2364 48),Z6130,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6890,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u32 Z1203 32),Z4718,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1906,Z5476,Z1906,Z1906⟩,⟨Z2671,(R Z6364 u82 82),Z2671,Z2671⟩,⟨Z3719,(R Z7098 u83 83),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3858,Z7135,(R u3 (R u1 Z104 1) 3)⟩,⟨Z1250,Z4780,Z1250,Z1250⟩,⟨(R Z1972 u110 110),Z5508,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z6414 u83 83),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z389,Z4102,(R Z7414 u83 83),Z389⟩,⟨(R u32 Z1432 32),Z5067,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2146,Z5757,Z2146,Z2146⟩,⟨Z2995,Z6637,Z2995,Z2995⟩⟩,⟨⟨Z676,Z4310,(R Z7538 u82 82),Z676⟩,⟨(R u32 Z1576 32),Z5231,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2287 112),(R Z5990 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3153,(R (R Z6798 u68 68) u82 82),Z3153,Z3153⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),Z4530,Z7699,(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨Z1762,Z5380,Z1762,Z1762⟩,⟨(R u48 Z2457 48),Z6198,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3433,(R Z6955 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z261,Z3882,Z7172,Z261⟩,⟨Z1312,Z4825,Z1312,Z1312⟩,⟨(R u103 Z2020 103),Z5586,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u54 Z2844 54),(R Z6440 u83 83),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨Z500,Z4154,Z7444,Z500⟩,⟨Z1476,Z5100,Z1476,Z1476⟩,⟨(R Z2183 u110 110),Z5807,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3037,Z6710,Z3037,Z3037⟩⟩,⟨⟨Z738,Z4362,(R Z7579 u83 83),Z738⟩,⟨(R u96 Z1608 96),Z5261,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2316,(R Z6028 u68 68),Z2316,Z2316⟩,⟨(R Z3207 u110 110),(R (R Z6817 u68 68) u83 83),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z4582,Z7747,(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1834,Z5415,Z1834,Z1834⟩,⟨(R u112 Z2485 112),(R Z6300 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3467,Z7025,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z290,Z4006,(R Z7219 u83 83),Z290⟩,⟨Z1343,Z4926,Z1343,Z1343⟩,⟨(R u48 Z2050 48),Z5668,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2928 113),Z6533,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4212,Z7483,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R Z1513 u85 85),Z5147,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u75 Z2224 75),Z5862,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3082,(R (R Z6735 u68 68) u83 83),Z3082,Z3082⟩⟩,⟨⟨Z777,Z4422,(R Z7597 u83 83),Z777⟩,⟨(R u96 Z1648 96),Z5306,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2344 u110 110),Z6092,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3248,(R Z6854 u68 68),Z3248,Z3248⟩⟩,⟨⟨(R u21 Z1161 21),Z4666,Z7799,(R u21 Z1161 21)⟩,⟨(R Z1868 u68 68),Z5454,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2574 u82 82) u118 118),Z6342,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3616,(R (R Z7082 u82 82) u83 83),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4060,Z7279,(R u103 Z336 103)⟩,⟨(R Z1385 u11 11),Z5016,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z5715,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z6578,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z628,Z4264,(R Z7518 u82 82),Z628⟩,⟨(R u32 Z1535 32),Z5192,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2249 48),Z5946,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3121,(R (R Z6779 u68 68) u82 82),Z3121,Z3121⟩⟩,⟨⟨(R u3 Z942 3),Z4470,(R Z7617 u83 83),(R u3 Z942 3)⟩,⟨Z1723,Z5337,Z1723,Z1723⟩,⟨(R u48 Z2405 48),Z6142,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6903 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u32 Z1212 32),Z4730,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1924,Z5480,Z1924,Z1924⟩,⟨(R Z2675 u115 115),(R Z6376 u82 82),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3739,(R Z7103 u83 83),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41952 ok41952)
