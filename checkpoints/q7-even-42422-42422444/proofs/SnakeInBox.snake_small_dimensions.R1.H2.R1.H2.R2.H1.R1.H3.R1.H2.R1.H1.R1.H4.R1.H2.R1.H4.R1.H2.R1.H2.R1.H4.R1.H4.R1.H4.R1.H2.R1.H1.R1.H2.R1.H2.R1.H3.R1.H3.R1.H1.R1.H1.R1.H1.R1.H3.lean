import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s28812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 97318390243469) (lf 9372080983420424912926) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458688581) (lf 129751499767816) (lf 51132458688581) (lf 51132458688581)) (lf 1974509)) (node (node (lf 918828892453707914) (lf 1116982328389730334) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416622757) (lf 9298140914424935563348) (lf 12416622757) (lf 12416622757)) (node (lf 185823505596499) (lf 107761669537806) (lf 185823505596499) (lf 185823505596499)) (lf 1702428837122097210)) (node (node (lf 118209782161559) (lf 1144034163059310682) (lf 118209782161559) (lf 118209782161559)) (node (lf 138001394393243) (lf 1062938032275816462) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072629275) (lf 9076599809669085937690) (lf 67626072629275) (lf 67626072629275)) (lf 3482023)) (node (node (lf 87421577519247) (lf 6715398554930970476572) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105535) (lf 1157554858552557618) (lf 2105535) (lf 2105535)) (node (lf 15369576617) (lf 129754318340146) (lf 15369576617) (lf 15369576617)) (lf 3408193))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 9372080991117006307372) (lf 12819226791) (lf 12819226791)) (node (lf 114912724033677) (lf 7748371178268217606156) (lf 114912724033677) (lf 114912724033677)) (lf 139104664461493)) (node (node (lf 113811198697611) (lf 1144008874291871788) (lf 113811198697611) (lf 113811198697611)) (node (lf 135802102669491) (lf 725156514947497992) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771141) (lf 9076707889463073259534) (lf 134704738771141) (lf 134704738771141)) (lf 68727732084845)) (node (node (lf 119309428007063) (lf 6862900443329807499280) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074909) (lf 1107967980363235350) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 115459727441956) (lf 8389369941) (lf 8389369941)) (lf 3211543)) (node (node (lf 1351843) (lf 9150422815860589019164) (lf 1351843) (lf 1351843)) (node (lf 1459212463857270853) (lf 1157559260491448428) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16846250187) (lf 134154512400466) (lf 16846250187) (lf 16846250187)) (lf 3195211))) (node (node (node (lf 109962438246537) (lf 774708755769425936) (lf 109962438246537) (lf 109962438246537)) (node (lf 11879702697) (lf 9371864823832450269238) (lf 11879702697) (lf 11879702697)) (node (lf 14027448463) (lf 135249326424076) (lf 14027448463) (lf 14027448463)) (lf 7986667575)) (node (node (lf 82209907429036952849072136) (lf 927841589735833654) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076626847213796245654) (lf 1157559253780561928) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 7748380190965030502422) (lf 135804116164759) (lf 135804116164759)) (lf 1153060609606910140)) (node (node (lf 120409073901723) (lf 8043483061248158040088) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341815) (lf 1157559255659610148) (lf 4228341815) (lf 4228341815)) (node (lf 778329) (lf 9076707901557701165092) (lf 778329) (lf 778329)) (lf 3473693)) (node (node (lf 1368103) (lf 8043537107742221467678) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 78074452492296) (lf 1646665) (lf 1646665)) (node (lf 139104396091565) (lf 7748542345840383574084) (lf 139104396091565) (lf 139104396091565)) (lf 3391829))) (node (node (node (lf 9887797112474236461060) (lf 1080953530968047640) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 100067639189666) (lf 9371927876426256826426) (lf 100067639189666) (lf 100067639189666)) (node (lf 7583965201) (lf 9002704740385986658318) (lf 7583965201) (lf 7583965201)) (lf 16712130805)) (node (node (lf 14228357272) (lf 1117002669690388552) (lf 14228357272) (lf 14228357272)) (node (lf 12416639129) (lf 1098966829160628236) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 7231871359099246788634) (lf 14564384969) (lf 14564384969)) (lf 1056881)) (node (node (lf 846764701413228684) (lf 7379409283991684235292) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 17114325175) (lf 13154656324) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 7748434242956652068902) (lf 1925283) (lf 1925283)) (lf 3506473)) (node (node (lf 11879653543) (lf 8043618172535514284062) (lf 11879653543) (lf 11879653543)) (node (lf 1486237360290627659) (lf 7748371176069194350600) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 17114734767) (lf 3514795)))) (node (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 9372026945722454507560) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 7231925392399170682888) (lf 59928820162629) (lf 59928820162629)) (lf 16175177937)) (node (node (lf 25840603766799) (lf 837761900606865448) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443154597) (lf 9372081014206750490710) (lf 16443154597) (lf 16443154597)) (node (lf 14631485651) (lf 134149948997646) (lf 14631485651) (lf 14631485651)) (lf 139105067163867)) (node (node (lf 117659959230615) (lf 1144050655733727352) (lf 117659959230615) (lf 117659959230615)) (node (lf 855787295844221082) (lf 1107974028549603342) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138003407855771) (lf 9224470999834437779482) (lf 138003407855771) (lf 138003407855771)) (lf 3178761)) (node (node (lf 855771900802187414) (lf 8043591149838238384156) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 2105533) (lf 1157559257807093828) (lf 2105533) (lf 2105533)) (node (lf 16711753897) (lf 111063828348996) (lf 16711753897) (lf 16711753897)) (lf 3522881))) (node (node (node (lf 40133852274697) (lf 3473789) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450033) (lf 9372026949020989390894) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 91268860657676) (lf 936861435992506508) (lf 936861435992506508)) (lf 1135043461982617780)) (node (node (lf 927837190414786698) (lf 918829992434565166) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 105015642841239) (lf 738678858701897736) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 9076897040647423164430) (lf 1761367) (lf 1761367)) (lf 68727329366109)) (node (node (lf 32437673631771) (lf 7600833256674315042832) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 17248239642) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 137449960325156) (lf 8389369885) (lf 8389369885)) (lf 3424537)) (node (node (lf 29140078370853) (lf 8043699236229295472668) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463857246212) (lf 1126034055449444385) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 62129722466349) (lf 135255768875116) (lf 62129722466349) (lf 62129722466349)) (lf 3342667))) (node (node (node (lf 10403029131) (lf 981874338628845584) (lf 10403029131) (lf 10403029131)) (node (lf 11879686289) (lf 9372026953419035902006) (lf 11879686289) (lf 11879686289)) (node (lf 13893197967) (lf 9076680866765797359628) (lf 13893197967) (lf 13893197967)) (lf 140204310192311)) (node (node (lf 114910844559503) (lf 1116992774085738550) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825655861) (lf 1157507577001721868) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 115458787917846) (lf 5973401685) (lf 5973401685)) (lf 115457138711704186634616894)) (node (node (lf 981886983818403978) (lf 7896026202248525037592) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228309039) (lf 17248337958) (lf 4228309039) (lf 4228309039)) (node (lf 729169) (lf 9224317882944665042980) (lf 729169) (lf 729169)) (lf 3440927)) (node (node (lf 10846928735012546469894) (lf 6862972508620426952734) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 13490495625) (lf 9002650693891923230728) (lf 13490495625) (lf 13490495625)) (node (lf 130307497500845) (lf 9076743951245441122378) (lf 130307497500845) (lf 130307497500845)) (lf 3408215))) (node (node (node (lf 95117487743115) (lf 774708756574732316) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638579237) (lf 9372026963314640552008) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448465) (lf 9002749776382260445198) (lf 14027448465) (lf 14027448465)) (lf 16712114393)) (node (node (lf 1237015) (lf 1117004868713644108) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 1157562552583929868) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 9002758790178584969242) (lf 16711885013) (lf 16711885013)) (lf 2105585)) (node (node (lf 52228882915351) (lf 7895918118056491204636) (lf 52228882915351) (lf 52228882915351)) (node (lf 516157) (lf 17248632906) (lf 516157) (lf 516157)) (node (lf 1876165) (lf 9002920926362240368678) (lf 1876165) (lf 1876165)) (lf 3359023)) (node (node (lf 11879653541) (lf 9371783745845017919518) (lf 11879653541) (lf 11879653541)) (node (lf 120410416455883) (lf 9224110701968642834440) (lf 120410416455883) (lf 120410416455883)) (lf 15772278959) (lf 3244397)))) (node (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877965025420) (lf 8043699245025388494892) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 100344237589254090412032012) (lf 9224470989938833129480) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 66528305913909)) (node (node (lf 43433863667727) (lf 1116985077504344104) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638307680295) (lf 9372063014101892137072) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135158341) (lf 7453286324582622838798) (lf 64327135158341) (lf 64327135158341)) (lf 138004481663163)) (node (node (lf 10330428900450345598984) (lf 7526956208386795044880) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1126003273486450842) (lf 10805755926) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 137453652033690) (lf 7748380198661611896868) (lf 137453652033690) (lf 137453652033690)) (lf 3244301)) (node (node (lf 270367) (lf 9371765730346996776988) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 1098989370558283850) (lf 1450145) (lf 1450145)) (node (lf 136354744303784) (lf 135253084520516) (lf 136354744303784) (lf 136354744303784)) (lf 3227973))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583703087) (lf 9371864822732938641460) (lf 7583703087) (lf 7583703087)) (node (lf 1695823) (lf 9076545758776975998988) (lf 1695823) (lf 1695823)) (lf 2023543)) (node (node (lf 9346855575561) (lf 837768497676632116) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418967) (lf 801729253485199368) (lf 135801968418967) (lf 135801968418967)) (node (lf 12618104422856315822102) (lf 9002704744784033169430) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 114852675792889672658288700)) (node (node (lf 1270064574955225115) (lf 8043618164838932889616) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16980091067) (lf 1062938033081122842) (lf 16980091067) (lf 16980091067)) (node (lf 6376087583) (lf 7453367401470543560740) (lf 6376087583) (lf 6376087583)) (lf 3195163)) (node (node (lf 1315079681447600132) (lf 8043744272225569259548) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 125358017413317) (lf 6051162634893771505672) (lf 125358017413317) (lf 125358017413317)) (node (lf 1639378441399271468) (lf 137455463252086) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3457359))) (node (node (node (lf 13624369291) (lf 783715955561054232) (lf 13624369291) (lf 13624369291)) (node (lf 16174686353) (lf 8043699252721969889338) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 9076897039547911536652) (lf 5436465225) (lf 5436465225)) (lf 1144050661371592886)) (node (node (lf 7674638256168252850316) (lf 927843788759089210) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639465) (lf 747686058225090572) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 137449020801046) (lf 5973385289) (lf 5973385289)) (lf 140204578889919)) (node (node (lf 51129237069837) (lf 9372026936926361485336) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341871) (lf 1157540564095877158) (lf 8523341871) (lf 8523341871)) (node (lf 1777873) (lf 97867675353126) (lf 1777873) (lf 1777873)) (lf 3227941)) (node (node (lf 100067236438178) (lf 6863008537417445982238) (lf 100067236438178) (lf 100067236438178)) (node (lf 14564270217) (lf 82472499068936) (lf 14564270217) (lf 14564270217)) (node (lf 8855504637150434525356) (lf 9224480037820018114642) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178841))) (node (node (node (lf 112711552835723) (lf 1144003926019784732) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716799950966136868) (lf 9298140910026889052236) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948553) (lf 7231871352502177021966) (lf 16174948553) (lf 16174948553)) (lf 2056315)) (node (node (lf 47832447000599) (lf 981901277938794580) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 747686058359308302) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 111061009776666) (lf 16711884953) (lf 16711884953)) (lf 3227907)) (node (node (lf 34636696838159) (lf 9297870667660967264284) (lf 34636696838159) (lf 34636696838159)) (node (lf 499761) (lf 17248911468) (lf 499761) (lf 499761)) (node (lf 16443547845) (lf 9002956955159259398182) (lf 16443547845) (lf 16443547845)) (lf 3277107)) (node (node (lf 12416524425) (lf 8043708244528061857822) (lf 12416524425) (lf 12416524425)) (node (lf 129206375243915) (lf 8707610875103090622472) (lf 129206375243915) (lf 129206375243915)) (lf 131957100495022) (lf 3375473)))) (node (node (node (node (lf 2617319431) (lf 3244411) (lf 2617319431) (lf 2617319431)) (node (lf 1360121175547961358) (lf 9371900847131911159852) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 114912724082829) (lf 8707538819708075819020) (lf 114912724082829) (lf 114912724082829)) (lf 139104933028053)) (node (node (lf 96217938927759) (lf 900814494413422636) (lf 96217938927759) (lf 96217938927759)) (node (lf 93694038668630720082395158) (lf 88520216551438) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368595) (lf 9002893891570336563214) (lf 14564368595) (lf 14564368595)) (lf 9372081034554964132026)) (node (node (lf 10330573028833030774792) (lf 7600761199080276983824) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124077) (lf 1062938032812687382) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 9224119724561060380708) (lf 6241869901) (lf 6241869901)) (lf 3440913)) (node (node (lf 1319071) (lf 7822257242551085383708) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 1157554860700041298) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 134153975529546) (lf 16846266603) (lf 16846266603)) (lf 3408201))) (node (node (node (lf 110512261177481) (lf 3539327) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288670225) (lf 8043618185729653817398) (lf 3288670225) (lf 3288670225)) (node (lf 1504253957957607438) (lf 111060070252556) (lf 1504253957957607438) (lf 1504253957957607438)) (lf 8121147479)) (node (node (lf 44531361898505) (lf 981883685752750132) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968320663) (lf 945844441561317384) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384919) (lf 7453223278585886048278) (lf 14564384919) (lf 14564384919)) (lf 139105067245757)) (node (node (lf 120407194837147) (lf 5829873772398985314328) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992669) (lf 17248321572) (lf 12684992669) (lf 12684992669)) (node (lf 8523604047) (lf 9076680879959936892964) (lf 8523604047) (lf 8523604047)) (lf 3326235)) (node (node (lf 810742502202319010) (lf 9371927859933582409756) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14362984648) (lf 7231754255613330292744) (lf 14362984648) (lf 14362984648)) (node (lf 130307900154029) (lf 7748542335944778924082) (lf 130307900154029) (lf 130307900154029)) (lf 3227987))) (node (node (node (lf 24740957921293) (lf 918823944382414872) (lf 24740957921293) (lf 24740957921293)) (node (lf 168229171789875) (lf 8043744288718243676218) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965261) (lf 7748308128972945932302) (lf 7583965261) (lf 7583965261)) (lf 66528440393785)) (node (node (lf 14295474329) (lf 1080966176089964602) (lf 14295474329) (lf 14295474329)) (node (lf 8120639529) (lf 882794047046451212) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 7453223280784909303834) (lf 5973286937) (lf 5973286937)) (lf 2105473)) (node (node (lf 10537361549) (lf 6346391615862070296604) (lf 10537361549) (lf 10537361549)) (node (lf 12819325087) (lf 1157560355305472038) (lf 12819325087) (lf 12819325087)) (node (lf 1712289) (lf 129753513033766) (lf 1712289) (lf 1712289)) (lf 3309863)) (node (node (lf 10920724719606218129416) (lf 7527109338470707314718) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399305) (lf 6125057697579801018376) (lf 14027399305) (lf 14027399305)) (lf 17114734827) (lf 3408225))) (node (node (node (lf 112711552966797) (lf 918823944785068062) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702859460787) (lf 9372062994310682837068) (lf 134702859460787) (lf 134702859460787)) (node (lf 50033618231379) (lf 9002758783581515202574) (lf 50033618231379) (lf 50033618231379)) (lf 69827243499579)) (node (node (lf 10256777044238889312262) (lf 1117010366271782998) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 67624193450011) (lf 801729253887852558) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195803) (lf 135250265948186) (lf 67626341195803) (lf 67626341195803)) (lf 3326211)) (node (node (lf 86441664234464075638292494) (lf 6862963500321660567580) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564861) (lf 16778535034) (lf 1564861) (lf 1564861)) (node (lf 24025940006) (lf 9224471006431507546150) (lf 24025940006) (lf 24025940006)) (lf 3424565)) (node (node (lf 59926403915789) (lf 9150566932148176764958) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053962173263995018) (lf 97865662087176) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 1657395039200706608) (lf 3482023))))) (node (node (node (node (node (lf 17314136068) (lf 3309941) (lf 17314136068) (lf 17314136068)) (node (lf 130304007577765) (lf 9371765736944066543656) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 134149546344456) (lf 59928551710789) (lf 59928551710789)) (lf 16175177937)) (node (node (lf 918828892453732493) (lf 774711505823563816) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443187381) (lf 9372026969911710318676) (lf 16443187381) (lf 16443187381)) (node (lf 120410953392339) (lf 111060204470286) (lf 120410953392339) (lf 120410953392339)) (lf 1702429936633724986)) (node (node (lf 118209782210711) (lf 1117024659922944112) (lf 118209782210711) (lf 118209782210711)) (node (lf 138001528610995) (lf 1157554856136638478) (lf 138001528610995) (lf 138001528610995)) (node (lf 104576584825608357357895706) (lf 9224173762259030786074) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3514795)) (node (node (lf 105014032031895) (lf 6862972507520915324956) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548473) (lf 1157560356110778418) (lf 1548473) (lf 1548473)) (node (lf 16712081609) (lf 134152364916786) (lf 16712081609) (lf 16712081609)) (lf 3440961))) (node (node (node (lf 13745036271623) (lf 3391869) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745419407) (lf 8043618181331607306286) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323533) (lf 8707601870102859120652) (lf 130306155323533) (lf 130306155323533)) (lf 139104664330421)) (node (node (lf 113811198828687) (lf 819750800632234030) (lf 113811198828687) (lf 113811198828687)) (node (lf 101717107859607) (lf 1157502079175065608) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443449557) (lf 9076743918260092289038) (lf 16443449557) (lf 16443449557)) (lf 68727732084829)) (node (node (lf 14563877001) (lf 7526983229984559317008) (lf 14563877001) (lf 14563877001)) (node (lf 8389107765) (lf 1157560354231730198) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 129753378816036) (lf 6241820701) (lf 6241820701)) (lf 3277079)) (node (node (lf 1368227) (lf 9297996768450533867548) (lf 1368227) (lf 1368227)) (node (lf 11953868503918762827780) (lf 1157560360003092588) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1941613) (lf 135254024044626) (lf 1941613) (lf 1941613)) (lf 3244363))) (node (node (node (lf 109962438312073) (lf 783715955024183312) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879702673) (lf 9371873831031705026614) (lf 11879702673) (lf 11879702673)) (node (lf 14027448463) (lf 137448349712396) (lf 14027448463) (lf 14027448463)) (lf 140204444672215)) (node (node (lf 82209907429036952849055752) (lf 954863187500105782) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651826838) (lf 1107974028146950152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650839) (lf 97866601611286) (lf 16577650839) (lf 16577650839)) (lf 1153060609204256956)) (node (node (lf 837756402579759242) (lf 6862900447727854010392) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228341807) (lf 1125990077601628196) (lf 4228341807) (lf 4228341807)) (node (lf 778321) (lf 9224281854147646013476) (lf 778321) (lf 778321)) (lf 3490077)) (node (node (lf 30239724216359) (lf 6862963501421172195358) (lf 30239724216359) (lf 30239724216359)) (node (lf 1477229061658451976) (lf 7231763262812585050120) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 132507057627309) (lf 9076743947946906239044) (lf 132507057627309) (lf 132507057627309)) (lf 3424597))) (node (node (node (lf 9887797121270329483268) (lf 1144003925751349272) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 102266662445218) (lf 9372026955618059157562) (lf 102266662445218) (lf 102266662445218)) (node (lf 14027448525) (lf 6125057700878335901710) (lf 14027448525) (lf 14027448525)) (lf 136905775554777)) (node (node (lf 116560313417880) (lf 1144024267454660680) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711622839) (lf 1157559254048997388) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 7453232287984164061210) (lf 16711885015) (lf 16711885015)) (lf 2105599)) (node (node (lf 1302559) (lf 7526983236581629083676) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 17248583748) (lf 12819226783) (lf 12819226783)) (node (lf 15705342114) (lf 7748515307749944885286) (lf 15705342114) (lf 15705342114)) (lf 3522857)) (node (node (lf 101716168335497) (lf 8855274911780210950174) (lf 101716168335497) (lf 101716168335497)) (node (lf 181424653697099) (lf 8707601867903835865096) (lf 181424653697099) (lf 181424653697099)) (lf 16174932143) (lf 3539297)))) (node (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580074636) (lf 9372080988917983051816) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388872717) (lf 9076680864566774104072) (lf 44535388872717) (lf 44535388872717)) (lf 2007157)) (node (node (lf 43432789811215) (lf 900812295390167080) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857885867424759972) (lf 9298239996915272777818) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 135249460641806) (lf 1744981) (lf 1744981)) (lf 139105067163835)) (node (node (lf 963870386419859607) (lf 1144052854756982908) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1126004373065261234) (lf 1125988427059118094) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 138003407790235) (lf 91270471270436) (lf 138003407790235) (lf 138003407790235)) (lf 3211529)) (node (node (lf 855771900802187406) (lf 6863008536317934354460) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1515697) (lf 1157560357318737988) (lf 1515697) (lf 1515697)) (node (lf 136355549839560) (lf 115461874925636) (lf 136355549839560) (lf 136355549839560)) (lf 3547567))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719405) (lf 9372080992216517935150) (lf 3288719405) (lf 3288719405)) (node (lf 1062963875027697804) (lf 7231871351402665394188) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1117027413064843444)) (node (node (lf 927837191354318991) (lf 954858789453594670) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135802505322675) (lf 1157516372826439688) (lf 135802505322675) (lf 135802505322675)) (node (lf 52232641470487) (lf 9224480000436622770190) (lf 52232641470487) (lf 52232641470487)) (lf 68727329366077)) (node (node (lf 50029859676187) (lf 9371720687753653223440) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 1157522971104264218) (lf 12685107381) (lf 12685107381)) (node (lf 6376087639) (lf 7231925407792333471780) (lf 6376087639) (lf 6376087639)) (lf 3473689)) (node (node (lf 10773132750418941878276) (lf 9371864809538799108124) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 117111747322053) (lf 1126034055919255668) (lf 117111747322053) (lf 117111747322053)) (node (lf 68726792233005) (lf 137454792163436) (lf 68726792233005) (lf 68726792233005)) (lf 3391821))) (node (node (node (lf 13624254603) (lf 1116982327450206224) (lf 13624254603) (lf 13624254603)) (node (lf 16174686381) (lf 9372062982216054931510) (lf 16174686381) (lf 16174686381)) (node (lf 1695887) (lf 8707773006888699510796) (lf 1695887) (lf 1695887)) (lf 139654621749462)) (node (node (lf 97316510998665) (lf 1144014371850010678) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655849) (lf 1157509776025010188) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 129752439291926) (lf 5973401673) (lf 5973401673)) (lf 14093889002893577273406)) (node (node (lf 981886983952621706) (lf 9371765728147973521432) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228309023) (lf 1157532867514368038) (lf 4228309023) (lf 4228309023)) (node (lf 1056857) (lf 9224434976534976888868) (lf 1056857) (lf 1056857)) (lf 3473695)) (node (node (lf 100617059377319) (lf 8043564129339985739806) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712329) (lf 9076437670186895654920) (lf 1712329) (lf 1712329)) (node (lf 139104127393965) (lf 9224317903835385970762) (lf 139104127393965) (lf 139104127393965)) (lf 3424599))) (node (node (node (lf 112709673787531) (lf 837759151358033948) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538661834789) (lf 9372081006510169096264) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432137) (lf 9076536752677232869390) (lf 14027432137) (lf 14027432137)) (lf 136905641107641)) (node (node (lf 17044108140551) (lf 1135019267223158860) (lf 17044108140551) (lf 17044108140551)) (node (lf 12416524441) (lf 1157507577135939598) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 9224119719063502241818) (lf 14564368537) (lf 14564368537)) (lf 3162371)) (node (node (lf 34636696870927) (lf 8043492070646436053020) (lf 34636696870927) (lf 34636696870927)) (node (lf 516153) (lf 14094180434) (lf 516153) (lf 516153)) (node (lf 1876133) (lf 9076707902657212792870) (lf 1876133) (lf 1876133)) (lf 3457327)) (node (node (lf 12416524453) (lf 8043681222930297585694) (lf 12416524453) (lf 12416524453)) (node (lf 113813212455051) (lf 91268592222216) (lf 113813212455051) (lf 113813212455051)) (lf 17114456239) (lf 3309933)))) (node (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763625100) (lf 9150503889449974857772) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947084) (lf 78074720927756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727329169461)) (node (node (lf 9961593097067841052678) (lf 1134999476013858856) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 30239992635415) (lf 9372081028500401651824) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262711230546) (lf 7748434229762512535566) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1144052860663447770)) (node (node (lf 10330573015638421454856) (lf 5829873768000938803216) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1126004372998078618) (lf 17248206870) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 137453651968154) (lf 8707610890496253411364) (lf 137453651968154) (lf 137453651968154)) (lf 3211535)) (node (node (lf 270365) (lf 7379535384781250838556) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 1157559258209747018) (lf 2105521) (lf 2105521)) (node (lf 136355549610152) (lf 137452107808836) (lf 136355549610152) (lf 136355549610152)) (lf 3260741))) (node (node (node (lf 79791760605869319544422404) (lf 3441023) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288703017) (lf 9298140896832749518900) (lf 3288703017) (lf 3288703017)) (node (lf 52232104534031) (lf 9224119711366920847372) (lf 52232104534031) (lf 52232104534031)) (lf 8523817079)) (node (node (lf 26939175854093) (lf 918833290969448500) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642742935) (lf 882794046778015752) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384979) (lf 9224065673668950442006) (lf 14564384979) (lf 14564384979)) (lf 114852675792889672121417788)) (node (node (lf 1270064576834273307) (lf 9371864802941729341456) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685058221) (lf 1157554856941944858) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 7748515306650433257508) (lf 6376054863) (lf 6376054863)) (lf 3244315)) (node (node (lf 99517413531813) (lf 8855419025868775440412) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358554284229) (lf 6124949611188743929864) (lf 125358554284229) (lf 125358554284229)) (node (lf 132507057873069) (lf 7453367409167124955186) (lf 132507057873069) (lf 132507057873069)) (lf 3539279))) (node (node (node (lf 909811796654784651) (lf 819744752580083736) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1466419) (lf 9298077849736501100602) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 6124994650483552600078) (lf 7583965263) (lf 7583965263)) (lf 139654554370230)) (node (node (lf 7674638256168252850312) (lf 954865386523361338) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639449) (lf 1157516373094875148) (lf 3825639449) (lf 3825639449)) (node (lf 8120901717) (lf 7748515298953851863062) (lf 8120901717) (lf 8120901717)) (lf 17114816703)) (node (node (lf 10478164998020239958042) (lf 9372062965723380514840) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341855) (lf 1062940782329954342) (lf 8523341855) (lf 8523341855)) (node (lf 2105561) (lf 107763280150566) (lf 2105561) (lf 2105561)) (lf 3309861)) (node (node (lf 1384489) (lf 8043600158137004769310) (lf 1384489) (lf 1384489)) (node (lf 1646729) (lf 7453160220494521352200) (lf 1646729) (lf 1646729)) (node (lf 9298240007368015970476) (lf 9224480052113669275756) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3359067))) (node (node (node (lf 95118293082253) (lf 819744752982736926) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416622771) (lf 9298239989218691383372) (lf 12416622771) (lf 12416622771)) (node (lf 14027399313) (lf 7453232281387094294542) (lf 14027399313) (lf 14027399313)) (lf 69827377979483)) (node (node (lf 30238650327047) (lf 1117009266760155220) (lf 30238650327047) (lf 30238650327047)) (node (lf 33539064487963) (lf 1157516373229092878) (lf 33539064487963) (lf 33539064487963)) (node (lf 1794139) (lf 115459056353306) (lf 1794139) (lf 1794139)) (lf 3260675)) (node (node (lf 52228882882575) (lf 9371657643955939688476) (lf 52228882882575) (lf 52228882882575)) (node (lf 466993) (lf 16375881844) (lf 466993) (lf 466993)) (node (lf 16443547813) (lf 9076743931454231822374) (lf 16443547813) (lf 16443547813)) (lf 3309875)) (node (node (lf 6789194545579406164104) (lf 8043735266125826129950) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410416439435) (lf 9002758780282980319240) (lf 120410416439435) (lf 120410416439435)) (lf 139654084542638) (lf 3408241)))) (node (node (node (node (lf 1543626759) (lf 3277179) (lf 1543626759) (lf 1543626759)) (node (lf 11142112670088899641358) (lf 9298140892434703007788) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 130305886871749) (lf 8707556834106585333772) (lf 130305886871749) (lf 130305886871749)) (lf 139104933028021)) (node (node (lf 113810124972175) (lf 918828892922937388) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104730989123407855638) (lf 141303082745889) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 9076680867865308987406) (lf 134704470319301) (lf 134704470319301)) (lf 1135045110511911098)) (node (node (lf 10268893321) (lf 8043483056850111528976) (lf 10268893321) (lf 10268893321)) (node (lf 4094124061) (lf 1157554856673509398) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 97867541135396) (lf 8389369947) (lf 8389369947)) (lf 3457297)) (node (node (lf 1319069) (lf 7896044218846057807900) (lf 1319069) (lf 1319069)) (node (lf 46734412161093) (lf 1157559258746617938) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726091) (lf 135253487173706) (lf 15906726091) (lf 15906726091)) (lf 3457353))) (node (node (node (lf 110512261243017) (lf 734170311808974864) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703081) (lf 9297996782744185028662) (lf 7583703081) (lf 7583703081)) (node (lf 14027448523) (lf 115458116829196) (lf 14027448523) (lf 14027448523)) (lf 66528440148023)) (node (node (lf 44531361882121) (lf 837769597188259894) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 1157540562082611208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 7748371183765775745046) (lf 135804250415255) (lf 135804250415255)) (lf 139104664527037)) (node (node (lf 102814874558603) (lf 6346382606463792283672) (lf 102814874558603) (lf 102814874558603)) (node (lf 16980091053) (lf 882795697723179044) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 9224254832549881741348) (lf 6375989279) (lf 6375989279)) (lf 3375389)) (node (node (lf 1026915284316102818) (lf 9372026939125384740892) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1687752) (lf 8707493781512778776584) (lf 1687752) (lf 1687752)) (node (lf 139104396091621) (lf 9224281861844227407922) (lf 139104396091621) (lf 139104396091621)) (lf 3277139))) (node (node (node (lf 42333143965709) (lf 954852741401444376) (lf 42333143965709) (lf 42333143965709)) (node (lf 168229171806259) (lf 8855419042361449857082) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448785) (lf 8707538820807587446798) (lf 5436448785) (lf 5436448785)) (lf 113643749955258445950812216)) (node (node (lf 14295670937) (lf 1116994973108994106) (lf 14295670937) (lf 14295670937)) (node (lf 8120639513) (lf 1157532865769537548) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 7748371185964799000602) (lf 8120901657) (lf 8120901657)) (lf 1056895)) (node (node (lf 12684861595) (lf 6420178592157042720796) (lf 12684861595) (lf 12684861595)) (node (lf 17114325179) (lf 1125991177113255974) (lf 17114325179) (lf 17114325179)) (node (lf 140751985574048) (lf 134151559610406) (lf 140751985574048) (lf 140751985574048)) (lf 3408169)) (node (node (lf 92919941079177) (lf 7600896314765679738910) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270217) (lf 90169080578056) (lf 14564270217) (lf 14564270217)) (lf 16175161551) (lf 3440993))) (node (node (node (lf 774704907479523466) (lf 954852741804097566) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12148170917) (lf 9372081008709192351820) (lf 12148170917) (lf 12148170917)) (node (lf 1522266157846528083) (lf 9076545759876487626766) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1702429936701104218)) (node (node (lf 10256777044239291965446) (lf 1135024764781297750) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 67623924949019) (lf 1157532865903755278) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072694859) (lf 137449289236506) (lf 67626072694859) (lf 67626072694859)) (lf 3350935)) (node (node (lf 86441664369572614550798358) (lf 8043555121041219354652) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564857) (lf 17249026170) (lf 1564857) (lf 1564857)) (node (lf 16175112393) (lf 107764085456946) (lf 16175112393) (lf 16175112393)) (lf 3359031)) (node (node (lf 59927477723149) (lf 9298140884738121613342) (lf 59927477723149) (lf 59927477723149)) (node (lf 1053962173398212746) (lf 107761266884616) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 13577380161132188794928) (lf 3506545))))) (node (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 8043618178033072422952) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 135249057988616) (lf 42336231399437) (lf 42336231399437)) (lf 1974481)) (node (node (lf 1171471) (lf 783718705078321192) (lf 1171471) (lf 1171471)) (node (lf 12685058213) (lf 9372081013107238862932) (lf 12685058213) (lf 12685058213)) (node (lf 14363033811) (lf 115458251046926) (lf 14363033811) (lf 14363033811)) (lf 140204713140459)) (node (node (lf 100066162573463) (lf 1135039058432458864) (lf 100066162573463) (lf 100066162573463)) (node (lf 138001528610971) (lf 1098966829294845966) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003407855819) (lf 9003074042152501477402) (lf 138003407855819) (lf 138003407855819)) (lf 3547567)) (node (node (lf 7010483411371519295630) (lf 7600842270470639566876) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548465) (lf 1157540566109143108) (lf 1548465) (lf 1548465)) (node (lf 16712081577) (lf 135251876560946) (lf 16712081577) (lf 16712081577)) (lf 3473729))) (node (node (node (lf 13745036271621) (lf 3416479) (lf 13745036271621) (lf 13745036271621)) (node (lf 12819226767) (lf 9297996778346138517550) (lf 12819226767) (lf 12819226767)) (node (lf 130305886822541) (lf 9002749775282748817420) (lf 130305886822541) (lf 130305886822541)) (lf 1135043461982748884)) (node (node (lf 783713206245908618) (lf 837765199141748782) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135802102669479) (lf 725157614459142152) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416773) (lf 9003074035555431710734) (lf 16443416773) (lf 16443416773)) (lf 68727732019293)) (node (node (lf 7969822190145161576584) (lf 8043492064049366286352) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094009373) (lf 1125988427595989014) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 134151425392676) (lf 8389369933) (lf 8389369933)) (lf 3375385)) (node (node (lf 1466531) (lf 9371783744745506291740) (lf 1466531) (lf 1466531)) (node (lf 1459208065542299652) (lf 1126029660020228204) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 68727060930637) (lf 137453047332946) (lf 68727060930637) (lf 68727060930637)) (lf 3260747))) (node (node (node (lf 900812294652559497) (lf 837759150552727568) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686383) (lf 9371900852629469298742) (lf 16174686383) (lf 16174686383)) (node (lf 1695947) (lf 7231925394598193938444) (lf 1695947) (lf 1695947)) (lf 140204444672183)) (node (node (lf 79724190736521) (lf 963870386754863158) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 1157560353292206088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108004270019068054) (lf 107762206408726) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2089087)) (node (node (lf 981871590655615114) (lf 8043492068447412797464) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228341791) (lf 1157562554194542628) (lf 4228341791) (lf 4228341791)) (node (lf 761945) (lf 8707809048879858073636) (lf 761945) (lf 761945)) (lf 3359007)) (node (node (lf 3691323431) (lf 7527046288075924013086) (lf 3691323431) (lf 3691323431)) (node (lf 12101460473106039078920) (lf 7453124191697502322696) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 139104127590605) (lf 9224317900536851087428) (lf 139104127590605) (lf 139104127590605)) (lf 3539285))) (node (node (node (lf 9887797121271134789636) (lf 734173611149213724) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 102266796662946) (lf 9372080998813587701818) (lf 102266796662946) (lf 102266796662946)) (node (lf 14027448521) (lf 90169483231246) (lf 14027448521) (lf 14027448521)) (lf 16712130777)) (node (node (lf 14228553880) (lf 981896879892283468) (lf 14228553880) (lf 14228553880)) (node (lf 12416622761) (lf 1107974028415385612) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 7748380193164053757978) (lf 14564384921) (lf 14564384921)) (lf 2105597)) (node (node (lf 17044242358287) (lf 7600770212876601507868) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325167) (lf 13557309514) (lf 17114325167) (lf 17114325167)) (node (lf 1941733) (lf 8707745999584586399782) (lf 1941733) (lf 1941733)) (lf 3391789)) (node (node (lf 12416524455) (lf 9150422816960100646942) (lf 12416524455) (lf 12416524455)) (node (lf 181425459003467) (lf 9002749773083725561864) (lf 181425459003467) (lf 181425459003467)) (lf 17114685647) (lf 3424615)))) (node (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877965025444) (lf 9371765739143089799212) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59929625468997) (lf 9002920909869565952008) (lf 59929625468997) (lf 59929625468997)) (lf 68727597867093)) (node (node (lf 43433863553039) (lf 918826693899681832) (lf 43433863553039) (lf 43433863553039)) (node (lf 1499191) (lf 9372026973210245202010) (lf 1499191) (lf 1499191)) (node (lf 48933972369477) (lf 137448483930126) (lf 48933972369477) (lf 48933972369477)) (lf 139105067032763)) (node (node (lf 117659959279767) (lf 5756068777307456864272) (lf 117659959279767) (lf 117659959279767)) (node (lf 9224227824150620029082) (lf 1157562552718147598) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 137453652033738) (lf 7231871364596804927524) (lf 137453652033738) (lf 137453652033738)) (lf 3326217)) (node (node (lf 855771900802154638) (lf 7896026204447548293148) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1515681) (lf 1126007669787672644) (lf 1515681) (lf 1515681)) (node (lf 136355549839528) (lf 129755526299716) (lf 136355549839528) (lf 136355549839528)) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719401) (lf 9371765743541136310324) (lf 3288719401) (lf 3288719401)) (node (lf 1062962225558880396) (lf 7748380185467472363532) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1135041811574325428)) (node (node (lf 927837191354310794) (lf 981880387217866798) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 100617327796375) (lf 10805641224) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426781003799) (lf 84672461881366) (lf 65426781003799) (lf 65426781003799)) (lf 68727329235005)) (node (node (lf 50031738724379) (lf 7896026197850478526480) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 945844442769276954) (lf 12685107373) (lf 12685107373)) (node (lf 6376087631) (lf 7453286336677250744356) (lf 6376087631) (lf 6376087631)) (lf 3490073)) (node (node (lf 1315075283132653572) (lf 8043708243428550230044) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 125908377247941) (lf 1157562559563251828) (lf 125908377247941) (lf 125908377247941)) (node (lf 1639378441600868396) (lf 135256305746036) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3490125))) (node (node (node (lf 10403045515) (lf 734173610880778264) (lf 10403045515) (lf 10403045515)) (node (lf 11879653521) (lf 9372080996614564446262) (lf 11879653521) (lf 11879653521)) (node (lf 1712209) (lf 8707809035685718540300) (lf 1712209) (lf 1712209)) (lf 139654621749430)) (node (node (lf 114908697043081) (lf 900822190994817082) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825655833) (lf 738678858970333196) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 134150485868566) (lf 8120901719) (lf 8120901719)) (lf 14093889002893308837950)) (node (node (lf 1286173) (lf 8043618169236979400728) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 909818394999078950) (lf 8523341879) (lf 8523341879)) (node (lf 1056849) (lf 9076897052742051069988) (lf 1056849) (lf 1056849)) (lf 3490079)) (node (node (lf 95668787273890) (lf 6862999530218191224862) (lf 95668787273890) (lf 95668787273890)) (node (lf 14027399305) (lf 6051207670890045292552) (lf 14027399305) (lf 14027399305)) (node (lf 9298240007368016167116) (lf 9076897073632771997770) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3473751))) (node (node (node (lf 95118293049483) (lf 918823944650850332) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325524299827) (lf 9371900864724097204300) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948557) (lf 91268994875406) (lf 16174948557) (lf 16174948557)) (lf 16711884985)) (node (node (lf 30238650343447) (lf 1144026466477916236) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622825) (lf 725164211931660302) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 97866870046746) (lf 16711885001) (lf 16711885001)) (lf 3187075)) (node (node (lf 52228882915343) (lf 8855148809891132719132) (lf 52228882915343) (lf 52228882915343)) (node (lf 516145) (lf 17248698450) (lf 516145) (lf 516145)) (node (lf 16443613413) (lf 9224281855247157641254) (lf 16443613413) (lf 16443613413)) (lf 3162419)) (node (node (lf 11342749833) (lf 8043699237328807100446) (lf 11342749833) (lf 11342749833)) (node (lf 129207314784459) (lf 7231871349203642138632) (lf 129207314784459) (lf 129207314784459)) (lf 139654084772046) (lf 3342701)))) (node (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488437388) (lf 9298077842039919706156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 8707502790911056789516) (lf 114912724082885) (lf 114912724082885)) (lf 1675405039931916340)) (node (node (lf 9961593105864873598982) (lf 783720904101576748) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 65424633258023) (lf 9372081032898448162936) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262711230532) (lf 8707664921597154050062) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1144052860663447738)) (node (node (lf 10330573028833030774806) (lf 6420169578360718196752) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1548349) (lf 1157522970835828758) (lf 1548349) (lf 1548349)) (node (lf 1126020317460381850) (lf 9002758795676143108132) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3375377)) (node (node (lf 270361) (lf 7527109337371195686940) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 1107996569813041226) (lf 2105505) (lf 2105505)) (node (lf 1117024664285675688) (lf 115462277578826) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3293509))) (node (node (node (lf 92919001391241) (lf 3473791) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288702993) (lf 9372026952319524274228) (lf 3288702993) (lf 3288702993)) (node (lf 12322848423588720623630) (lf 97865930522636) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 69827109511255)) (node (node (lf 44531361898509) (lf 954862087988478004) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322663) (lf 1157532865501102088) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748119) (lf 90170020102166) (lf 119311441748119) (lf 119311441748119)) (lf 114852675792886373586534460)) (node (node (lf 1270064576834289691) (lf 9372026932528314974224) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685058205) (lf 1157559254988521498) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 8707745998485074772004) (lf 8523604055) (lf 8523604055)) (lf 3277083)) (node (node (lf 125905692598437) (lf 9150566931048665137180) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358554316997) (lf 76974940848136) (lf 125358554316997) (lf 125358554316997)) (node (lf 139104127639757) (lf 7748515314347014651954) (lf 139104127639757) (lf 139104127639757)) (lf 3162451))) (node (node (node (lf 1155085) (lf 837759151089598488) (lf 1155085) (lf 1155085)) (node (lf 32439284441139) (lf 8043708259921224646714) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 82472901722126) (lf 5436465169) (lf 5436465169)) (lf 2039929)) (node (node (lf 7674638256168252833928) (lf 963872585778118714) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639541) (lf 10805673996) (lf 8120639541) (lf 8120639541)) (node (lf 5973385241) (lf 7748542320551616135190) (lf 5973385241) (lf 5973385241)) (lf 17114783935)) (node (node (lf 85837127663781805736280076) (lf 9372080980121890029592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 1157554857747251238) (lf 12819325111) (lf 12819325111)) (node (lf 1777825) (lf 111061815083046) (lf 1777825) (lf 1777825)) (lf 3326245)) (node (node (lf 22542605918217) (lf 9371765731446508404766) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399365) (lf 84671522357256) (lf 14027399365) (lf 14027399365)) (lf 9298226494919463764140) (lf 3318163))) (node (node (node (lf 112710479126669) (lf 837759151492251678) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025331) (lf 9372026965513663807564) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948497) (lf 7748380186566983991310) (lf 16174948497) (lf 16174948497)) (lf 69827377979451)) (node (node (lf 47832447049751) (lf 1135023665269669972) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624059232283) (lf 10805690382) (lf 67624059232283) (lf 67624059232283)) (node (lf 51133398212635) (lf 129752707727386) (lf 51133398212635) (lf 51133398212635)) (lf 3293443)) (node (node (lf 52231030431767) (lf 6862945485923151052828) (lf 52231030431767) (lf 52231030431767)) (node (lf 1056825) (lf 17248977012) (lf 1056825) (lf 1056825)) (node (lf 15369543845) (lf 9224317884044176670758) (lf 15369543845) (lf 15369543845)) (lf 3326259)) (node (node (lf 1417261) (lf 8043744273325080887326) (lf 1417261) (lf 1417261)) (node (lf 1053962173398221003) (lf 9076545756577952743432) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 139653681889454) (lf 3441009)))) (node (node (node (node (lf 2617368583) (lf 3309947) (lf 2617368583) (lf 2617368583)) (node (lf 11879702695) (lf 9372026947921477763116) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 90169349013516) (lf 112713566560397) (lf 112713566560397)) (lf 136905641074869)) (node (node (lf 113811198713999) (lf 1080958479508570156) (lf 113811198713999) (lf 113811198713999)) (node (lf 101717107957927) (lf 134151224172660) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916741) (lf 7748542316153569624078) (lf 14295916741) (lf 14295916741)) (lf 1144052309766652090)) (node (node (lf 14563877015) (lf 9371648630159615164432) (lf 14563877015) (lf 14563877015)) (node (lf 8389107771) (lf 1098966829831716886) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 107763145932836) (lf 6241869853) (lf 6241869853)) (lf 3490065)) (node (node (lf 1319065) (lf 8043618171436002656284) (lf 1319065) (lf 1319065)) (node (lf 42336097181701) (lf 1108000967859552338) (lf 42336097181701) (lf 42336097181701)) (node (lf 2056427) (lf 137452510462026) (lf 2056427) (lf 2056427)) (lf 3490121))) (node (node (node (lf 92369178460297) (lf 734172510832263184) (lf 92369178460297) (lf 92369178460297)) (node (lf 7583703057) (lf 9371846809433940754486) (lf 7583703057) (lf 7583703057)) (node (lf 14027448523) (lf 129751768203276) (lf 14027448523) (lf 14027448523)) (lf 8523800631)) (node (node (lf 44533509398537) (lf 900819991971561526) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653869361651925158) (lf 1157554855733985288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577650899) (lf 9224110709665224228886) (lf 16577650899) (lf 16577650899)) (lf 9445872513900345131196)) (node (node (lf 120407060603019) (lf 6862891440528599253016) (lf 120407060603019) (lf 120407060603019)) (node (lf 16980091037) (lf 909817295487451172) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 7748542328248197529636) (lf 8523603999) (lf 8523603999)) (lf 3391773)) (node (node (lf 1026919682362613922) (lf 9372080982320913285148) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1753288) (lf 5534662808028219293704) (lf 1753288) (lf 1753288)) (node (lf 132507057823917) (lf 9076743938051301589042) (lf 132507057823917) (lf 132507057823917)) (lf 3293523))) (node (node (node (lf 42334217707533) (lf 963859940656201752) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816619602099) (lf 9150566947541339553850) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965257) (lf 6125012664882062114830) (lf 7583965257) (lf 7583965257)) (lf 13872528070710259286072)) (node (node (lf 14295670941) (lf 1144016570873266234) (lf 14295670941) (lf 14295670941)) (node (lf 12416639157) (lf 1157540562351046668) (lf 12416639157) (lf 12416639157)) (node (lf 103972048106303450790821912) (lf 9224110711864247484442) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1056893)) (node (node (lf 103914386186381) (lf 6641539521041959993372) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819292335) (lf 11946696754) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 135251071254566) (lf 1925349) (lf 1925349)) (lf 3424553)) (node (node (lf 11342766245) (lf 7822257243650597011486) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 6567779555349635563528) (lf 1663051) (lf 1663051)) (lf 16175161519) (lf 3473761))) (node (node (node (lf 918820095555379338) (lf 963859941058854942) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134702322573477) (lf 9372026966613175435342) (lf 134702322573477) (lf 134702322573477)) (node (lf 185823237144659) (lf 9224119712466432475150) (lf 185823237144659) (lf 185823237144659)) (lf 1702429936701104186)) (node (node (lf 100615985504407) (lf 1117012565295038554) (lf 100615985504407) (lf 100615985504407)) (node (lf 103916399648923) (lf 945844441963970574) (lf 103916399648923) (lf 103916399648923)) (node (lf 50033349713947) (lf 7748434236359582302234) (lf 50033349713947) (lf 50033349713947)) (lf 3416479)) (node (node (lf 86441664369572614550798350) (lf 9297933718055750565916) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564849) (lf 1157532868319674418) (lf 1564849) (lf 1564849)) (node (lf 16711983305) (lf 111062620389426) (lf 16711983305) (lf 16711983305)) (lf 3350935)) (node (node (lf 11068532865974057410572) (lf 9371927861033094037534) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1679437) (lf 111059801817096) (lf 1679437) (lf 1679437)) (lf 1657395039200477232) (lf 3539313))))) (node (node (node (node (node (lf 1327242) (lf 3375481) (lf 1327242) (lf 1327242)) (node (lf 130304812884133) (lf 9371864816135868874792) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710733) (lf 137448081276936) (lf 59928551710733) (lf 59928551710733)) (lf 1974449)) (node (node (lf 17043571204103) (lf 819747502097350696) (lf 17043571204103) (lf 17043571204103)) (node (lf 16443220149) (lf 9372026971011221946454) (lf 16443220149) (lf 16443220149)) (node (lf 14631469267) (lf 129751902421006) (lf 14631469267) (lf 14631469267)) (lf 140204713140443)) (node (node (lf 117658348617879) (lf 1144046257687216240) (lf 117658348617879) (lf 117658348617879)) (node (lf 138001260109979) (lf 1157559254183215118) (lf 138001260109979) (lf 138001260109979)) (node (lf 120410684874907) (lf 9224434971037418749978) (lf 120410684874907) (lf 120410684874907)) (lf 3383707)) (node (node (lf 720663361889681550) (lf 8043564128240474112028) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1548449) (lf 1157554859760517188) (lf 1548449) (lf 1548449)) (node (lf 16174882985) (lf 137450899849266) (lf 16174882985) (lf 16174882985)) (lf 3506497))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 22541666230281) (lf 22541666230281)) (node (lf 855780697969049742) (lf 9371783754641110941742) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1062963875027697860) (lf 9224110704167666089996) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1135043461982748852)) (node (node (lf 927828394321764490) (lf 900815593925050414) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015642841255) (lf 1157507576733286408) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098997070630109380) (lf 9076861011850404134926) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 68727732019261)) (node (node (lf 1269787) (lf 6420241635954756255760) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 10805788698) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 135250937036836) (lf 6241755165) (lf 6241755165)) (lf 3408153)) (node (node (lf 1351717) (lf 8043681221830785957916) (lf 1351717) (lf 1351717)) (node (lf 1459212463588810756) (lf 1157562559026380908) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 68727060930605) (lf 134156257230956) (lf 68727060930605) (lf 68727060930605)) (lf 3293515))) (node (node (node (lf 9597722763) (lf 918823943845543952) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 9298140897932261146678) (lf 11879686313) (lf 11879686313)) (node (lf 13893197967) (lf 7748515293456293724172) (lf 13893197967) (lf 13893197967)) (lf 136905775308983)) (node (node (lf 114908697059469) (lf 981884785264377910) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515577) (lf 1125988426656464904) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 111060741341206) (lf 1777753) (lf 1777753)) (lf 14093889002893577470014)) (node (node (lf 981886983952629915) (lf 7527046284777389129752) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341883) (lf 11141390374) (lf 8523341883) (lf 8523341883)) (node (lf 761937) (lf 9076743930354720194596) (lf 761937) (lf 761937)) (lf 3408159)) (node (node (lf 3691307015) (lf 8043555122140730982430) (lf 3691307015) (lf 3691307015)) (node (lf 1646789) (lf 8707502788712033533960) (lf 1646789) (lf 1646789)) (node (lf 139104127590573) (lf 9224480030123436720196) (lf 139104127590573) (lf 139104127590573)) (lf 3359063))) (node (node (node (lf 86321394720907) (lf 756694358065217564) (lf 86321394720907) (lf 86321394720907)) (node (lf 1482805) (lf 9371864833728054919240) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 7748371179367729233934) (lf 16174948559) (lf 16174948559)) (lf 16712130745)) (node (node (lf 14228553884) (lf 1080976071694614604) (lf 14228553884) (lf 14228553884)) (node (lf 12416622745) (lf 1157560353560641548) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 8707610884998695272474) (lf 14564368585) (lf 14564368585)) (lf 2105593)) (node (node (lf 34636696870935) (lf 7822131141761518780444) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325151) (lf 13557047370) (lf 17114325151) (lf 17114325151)) (node (lf 2007269) (lf 7748542329347709157414) (lf 2007269) (lf 2007269)) (lf 3522861)) (node (node (lf 11342766217) (lf 9297996769550045495326) (lf 11342766217) (lf 11342766217)) (node (lf 181425459019851) (lf 9076536749378697986056) (lf 181425459019851) (lf 181425459019851)) (lf 17114685615) (lf 3178861)))) (node (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693858444) (lf 8043618180232095678508) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928551661581) (lf 9003074032256896827400) (lf 59928551661581) (lf 59928551661581)) (lf 68727597867061)) (node (node (lf 43432789794823) (lf 1080956280485314600) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339772796967) (lf 9298276025712291807322) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995625029) (lf 7231925395697705566222) (lf 51132995625029) (lf 51132995625029)) (lf 140204578660539)) (node (node (lf 1253401) (lf 6346364587667236257808) (lf 1253401) (lf 1253401)) (node (lf 1126004373065261210) (lf 1157515274254319638) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 120410617757850) (lf 7453232293481722200100) (lf 120410617757850) (lf 120410617757850)) (lf 3178765)) (node (node (lf 1318945) (lf 8043600157037493141532) (lf 1318945) (lf 1318945)) (node (lf 2105529) (lf 945866983227408458) (lf 2105529) (lf 2105529)) (node (lf 131956697792680) (lf 134153572876356) (lf 131956697792680) (lf 131956697792680)) (lf 3195205))) (node (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719377) (lf 8043618184630142189620) (lf 3288719377) (lf 3288719377)) (node (lf 1062963875027648652) (lf 9002758782482003574796) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 9298276040562678857908)) (node (node (lf 1187857) (lf 1116988376039227438) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 17248092168) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 8707556839604143472662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852675792889672658419772)) (node (node (lf 50031738740763) (lf 9371765723749927010320) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 1157540563290570778) (lf 12685107357) (lf 12685107357)) (node (lf 8523604059) (lf 7748434241857140441124) (lf 8523604059) (lf 8523604059)) (lf 3522841)) (node (node (lf 1315079681179164676) (lf 8043735265026314502172) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 116561924391109) (lf 5239505895649074839560) (lf 116561924391109) (lf 116561924391109)) (node (lf 1639371844329504812) (lf 137455329034356) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3359055))) (node (node (node (lf 13624270987) (lf 756694357796782104) (lf 13624270987) (lf 13624270987)) (node (lf 16174686377) (lf 8043681238323460374586) (lf 16174686377) (lf 16174686377)) (node (lf 5436465229) (lf 9003074034455920082956) (lf 5436465229) (lf 5436465229)) (lf 136356019486902)) (node (node (lf 7674566190327676371080) (lf 918836589504331834) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639543) (lf 1157515273583230988) (lf 8120639543) (lf 8120639543)) (node (lf 5973401625) (lf 135249997512726) (lf 5973401625) (lf 5973401625)) (lf 17114816759)) (node (node (lf 33537051025421) (lf 9371864807339775852568) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228243487) (lf 945847192018108454) (lf 4228243487) (lf 4228243487)) (node (lf 106390194915959185433296928) (lf 9224471005331995918372) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3178789)) (node (node (lf 100066833784994) (lf 8043591150937750011934) (lf 100066833784994) (lf 100066833784994)) (node (lf 1777865) (lf 6124994647185017716744) (lf 1777865) (lf 1777865)) (node (lf 9298240007368016167084) (lf 9224471026222716846154) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539287))) (node (node (node (lf 112710479093899) (lf 981874339434151964) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987412517) (lf 8855419052257054507084) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 6567788565847425204238) (lf 14027432081) (lf 14027432081)) (lf 9445854497302812229816)) (node (node (lf 47830836387863) (lf 981897979403911246) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622809) (lf 1157509776159227918) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 107762474844186) (lf 14564270233) (lf 14564270233)) (lf 3195139)) (node (node (lf 52231030431771) (lf 9150296715071022415900) (lf 52231030431771) (lf 52231030431771)) (node (lf 499769) (lf 15839010924) (lf 499769) (lf 499769)) (node (lf 15906676901) (lf 8707809049979369701414) (lf 15906676901) (lf 15906676901)) (lf 3227955)) (node (node (lf 11879653513) (lf 9371864810638310735902) (lf 11879653513) (lf 11879653513)) (node (lf 120410282221707) (lf 7453232278088559411208) (lf 120410282221707) (lf 120410282221707)) (lf 139654084772014) (lf 3285391)))) (node (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 9371864818334892130348) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 82472767504396) (lf 130306155323595) (lf 130306155323595)) (lf 1675407238955171892)) (node (node (lf 113809185431691) (lf 837764099630121004) (lf 113809185431691) (lf 113809185431691)) (node (lf 65424633258007) (lf 88520082333708) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307530437) (lf 7748515294555805351950) (lf 119311307530437) (lf 119311307530437)) (lf 1144052860663316666)) (node (node (lf 84628054252200188107210760) (lf 6862891436130552741904) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 1157532866440626198) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 9076545771971115532324) (lf 6241869909) (lf 6241869909)) (lf 3408145)) (node (node (lf 270353) (lf 7600896313666168111132) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 1157560357721391178) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1941739) (lf 129755928952906) (lf 1941739) (lf 1941739)) (lf 3342661))) (node (node (node (lf 110511187435657) (lf 3506559) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703085) (lf 9372080995515052818484) (lf 7583703085) (lf 7583703085)) (node (lf 12322848423588720623630) (lf 107761535320076) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 69827109511223)) (node (node (lf 26939175854089) (lf 963869287243235380) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802505322647) (lf 909815644542287880) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577667287) (lf 7231862349700968775702) (lf 16577667287) (lf 16577667287)) (lf 139105067245805)) (node (node (lf 102815008792731) (lf 9372080975723843518480) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091061) (lf 11007172644) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 9002893903664964468772) (lf 6376054815) (lf 6376054815)) (lf 3293467)) (node (node (lf 125906229502117) (lf 9298140883638609985564) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430101705) (lf 6567671468958578475016) (lf 14430101705) (lf 14430101705)) (node (lf 139104127639725) (lf 9224254840246463135794) (lf 139104127639725) (lf 139104127639725)) (lf 3195219))) (node (node (node (lf 15944059559941) (lf 900809545872900120) (lf 15944059559941) (lf 15944059559941)) (node (lf 168228903354419) (lf 8043735281518988918842) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448841) (lf 7231799294908138962958) (lf 5436448841) (lf 5436448841)) (lf 66528440393817)) (node (node (lf 12147990681) (lf 981886984287633466) (lf 12147990681) (lf 12147990681)) (node (lf 3825541145) (lf 17248124940) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 90170288537626) (lf 8120901705) (lf 8120901705)) (lf 1153061709118619838)) (node (node (lf 10478164998020239958028) (lf 6198817663272125448220) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325103) (lf 1157559255793827878) (lf 12819325103) (lf 12819325103)) (node (lf 2105553) (lf 115459861659686) (lf 2105553) (lf 2105553)) (lf 3211559)) (node (node (lf 89462576903014139050622984) (lf 7379535385880762466334) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13490495625) (lf 9224065665972369047560) (lf 13490495625) (lf 13490495625)) (lf 9298240007367613317292) (lf 3375457))) (node (node (node (lf 112711552868493) (lf 900809546275553310) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058227) (lf 9298276018015710412876) (lf 12685058227) (lf 12685058227)) (node (lf 1728595) (lf 8707610878401625505806) (lf 1728595) (lf 1728595)) (lf 68727731871803)) (node (node (lf 10256632915856673923078) (lf 1144030864524427348) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638576115739) (lf 17248141326) (lf 34638576115739) (lf 34638576115739)) (node (lf 67626206978075) (lf 134150754304026) (lf 67626206978075) (lf 67626206978075)) (lf 3318163)) (node (node (lf 52231030431759) (lf 8043537106642709839900) (lf 52231030431759) (lf 52231030431759)) (node (lf 96718788214909369626001440) (lf 17248993398) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 974887) (lf 9003074048749571244070) (lf 974887) (lf 974887)) (lf 3391797)) (node (node (lf 59927477723173) (lf 8855419026968287068190) (lf 59927477723173) (lf 59927477723173)) (node (lf 1053955576194228362) (lf 9224119709167897591816) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1974385) (lf 3457393)))) (node (node (node (node (lf 2617434119) (lf 3342715) (lf 2617434119) (lf 2617434119)) (node (lf 11879702671) (lf 9372062976718496792620) (lf 11879702671) (lf 11879702671)) (node (lf 130305886871693) (lf 7231862344203410636812) (lf 130305886871693) (lf 130305886871693)) (lf 139104664461525)) (node (node (lf 113810124955787) (lf 1135001675037114412) (lf 113810124955787) (lf 113810124955787)) (node (lf 101717107957911) (lf 137449759055994) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443416787) (lf 9002920913168100835342) (lf 16443416787) (lf 16443416787)) (lf 2072701)) (node (node (lf 119307280507017) (lf 6346391609265000529936) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074925) (lf 1157559254720086038) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 111061680865316) (lf 6241820749) (lf 6241820749)) (lf 3522833)) (node (node (lf 1319057) (lf 8855274910680699322396) (lf 1319057) (lf 1319057)) (node (lf 46734412128261) (lf 1157560358258262098) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925323) (lf 129756465823826) (lf 1925323) (lf 1925323)) (lf 3162443))) (node (node (node (lf 109961364504713) (lf 756694357259911184) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879702701) (lf 9298077847537477845046) (lf 11879702701) (lf 11879702701)) (node (lf 1712335) (lf 134149814779916) (lf 1712335) (lf 1712335)) (lf 69826975031351)) (node (node (lf 82209907429036952849072140) (lf 918834390481076278) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651925142) (lf 1098966828892192776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134423) (lf 91269531746326) (lf 14430134423) (lf 14430134423)) (lf 1153060609606975676)) (node (node (lf 120409073885339) (lf 7526974227183351070744) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 1157554857613033508) (lf 1564735) (lf 1564735)) (node (lf 778333) (lf 9002920925262728740900) (lf 778333) (lf 778333)) (lf 3440925)) (node (node (lf 1026919682631049378) (lf 6862945487022662680606) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1753294) (lf 6124958618387998687240) (lf 1753294) (lf 1753294)) (node (lf 139104396091597) (lf 9224317890641246437426) (lf 139104396091597) (lf 139104396091597)) (lf 3342675))) (node (node (node (lf 42334217805837) (lf 981874339165716504) (lf 42334217805837) (lf 42334217805837)) (node (lf 837769598330101922) (lf 9298140900131284402234) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 5436416017) (lf 84671925010446) (lf 5436416017) (lf 5436416017)) (lf 13872528070710125068344)) (node (node (lf 12080873624) (lf 981894680869027912) (lf 12080873624) (lf 12080873624)) (node (lf 12416639145) (lf 1157554856002420748) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 91269800181786) (lf 14564384981) (lf 14564384981)) (lf 1056889)) (node (node (lf 12684861581) (lf 6862900449926877265948) (lf 12684861581) (lf 12684861581)) (node (lf 12819292319) (lf 17248436274) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 137450094542886) (lf 1876131) (lf 1876131)) (lf 3457321)) (node (node (lf 97318121824393) (lf 7896044219945569435678) (lf 97318121824393) (lf 97318121824393)) (node (lf 50033081294923) (lf 7231862342004387381256) (lf 50033081294923) (lf 50033081294923)) (lf 17114734799) (lf 3490145))) (node (node (node (lf 918828891648401546) (lf 981874339568369694) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16443154611) (lf 9372081009808703979598) (lf 16443154611) (lf 16443154611)) (node (lf 185823505580115) (lf 97866064740366) (lf 185823505580115) (lf 185823505580115)) (lf 13946306041455445753914)) (node (node (lf 118208171548823) (lf 1135026963804553306) (lf 118208171548823) (lf 118208171548823)) (node (lf 138001394393267) (lf 1157540562485264398) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072694811) (lf 8707664928194223816730) (lf 67626072694811) (lf 67626072694811)) (lf 3449251)) (node (node (lf 86441664369572614550765582) (lf 9371720694350722990108) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564833) (lf 1157540564901183538) (lf 1564833) (lf 1564833)) (node (lf 16711983273) (lf 115460666966066) (lf 16711983273) (lf 16711983273)) (lf 3375425)) (node (node (lf 90673421238059478307602444) (lf 9372026940224896368670) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921925) (lf 115457848393736) (lf 44535388921925) (lf 44535388921925)) (lf 13577380161132188794928) (lf 3178869))))))
set_option maxRecDepth 524288 in
private def p28812 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x155c5018edf14812cce37486e71487159c2c54a038b4a0e6c5c349d58ae20ed203cc6e31406290403c80210aae0e541c989d501aa3b5c49749d59dca1b8c3748a490dca29345018a410b4a01e40108ebf0aae0e541c98049008e3a8c59980d316062754497816501162c6c52183b70219280e75f86e31196155c77086e30dce292c7298a0305b23afc3728a4d11961b642ab8a450c1a134c290865f10121bf43e0849507323b7a729ce531d7e3b8c5d085570b023bac1d58ee7085d3bae37386e50c493ba600683a49dcf3afc2ab83ab084e012c772c6e31196001a771cebf0dc61b9c52586e5149a232c2ab860d148a3b861d58ede9ca73afc37188cb0aae394c76fc427085e3b6e02580069db31b943718a4d065214a43748a4908c208f40cb86e714961b641ca865f1012202c37e86ff0e7a1c643ed8155017e153c093816d010a3a8c4ea4e538dc61b945268e530dce292c36c83990756291430684d30a42197c40486fd0f82125276bc6e30dd229243728a4d0b4a3afc1c9838915be01741088a0c9dab0584317c051000d05d607486e50dc6293436c8395070214a4194854f02aa0ddc0ba81270312275203ccebf0dc61ba452486e5149a155c76d85a70b4a28345208e530c5e3b5c217805500ee01e44978991032e08f429483291daa1c5c37e873d02ad394e37186e914921b9452685a51482169c5068ebf0dce292c465839307120b6416a8a03145a06cc72982148c5f1b8c3738a4b148a134c3728a4d0c1a1ba45248edb0b4a29042d38a0d1d7e1b641c983890cbe202c37f87191db23b24560892f0ace08f43178ed5042a06cc2c64ed98dc61b9c5258a4509a61b94526860d0db2197c40586ff0e321ba45248edb0b4a29042d38a0d1d7e155c76c8ed507ae10ba76ac05500ee24bc0cb8ed49dbb134c32f4edb9d7e0f4c55e4ed9847608f45018039125d3b5e75f86e30dd229243728a4d075629042d283d715793b5623080c29d7f159475f4ed3847a11842ff4ed186461ad2767c3290a52197c35a8ecd90123b2e41288229d93155c1ca839300ee0352763c60d09a6148432f84931cde2022761c0131d860ea2762c6e70dd21632761c7970df606c2760c7530f2b1f543ca4ebf8b2e1b8c46585628e5f1c143974ebd8a52055a75dc59d0d313ae60d2830704c937ae2b98dea9d6f1ba437285970b993ad624087bb80061eec3f786f29d670c1c0a14709902a1c22758c4bf077d3abe02680069d5b13ec23f4eab8dc6156a09ec13d02c13aa612381b303e525f6754831d063225f2754c979064e268a753ce770f053a9673a81569d470e040c5413b8276001a750c56b037517162e285629ce3153c73884949d3b153c74e86c89d3f153c7108e9d905e1f5a74dc77704e13a660e582269d2f066c2ad4dd587160dec6ea4e958ad606f2749c049000d3a461ea855a95b32b6456d83969d1f0eac2144e8d8b02158a745c3cf0ab53a263c083769d0f11ac2ad4e8587d210aa741c4e509de0ef21dcc4e509de0ee2736ce6d06ed3a060d081a303e539fe232855a9cfb06941314e7b809201ea4a9c6db0dbe254a73cc7050fc539de37f880a9ceb153c39e88250fb139ce41287649ce31f64737c8250f811f7e38187df0a9d1eb63f087ac9cdb1dfc417c831105d1c8640b8720830f06640c34d4983e607460d181d09a87352427e8d429cd711fc734c1350f721cce40287329ccf0bec6bd4e658ad20eca731c4d3092939862cc85d49cbf12941454e5d829a037a71bce370e41396e18182a704c93966123833303662b3c5668396968b091c19981b304152d0e5a18b45072d395e0ce8e390aa60e5a72ac15704e21cfc40687789ca701c40034e5183660ccc1454e4f85ca037a726c5991c9715942b1418583320612724c5990ac5391e5af8b5d072d2d265a38b49072d39160d080069c870d5418444eb81be13ac0734e4185d613ae2758e389c7f09ec06f4e3d8b3a38ee2b485629c7306740924e37902e1e8271ac47f1c670f94718c78d0f7138a60d08e289c3b0ca470e46cd8db614d43664e2f8b3a15ac2b14e2d897a1222715c1a51c4d38a62ba8e278b3a158a712c6cf0b3a17b2711c6db0a721b32710c6db0d99387e0d282649c3b1b74294837702ae1e0470dc8250e79386637085fd1c2f0ddc3fb87f90f0916b636e86e10b59385641287f29c271ee440cc805103138462188e0f89520efa706c5730ac5200e41887c68f5f20c43d747bd88fe1bde3de86170dee200a3f3c8150fcd1e8e2b58289037d1c8e3f787228143070437486e307260e042ce87a3034a17b42f782270142001a398cded07cd1bc637880028deb000c37b86f4812b059409a80950e621c4e40b87129c1712fc08647a38702167437286e307120c2434a478d900a1e8a3aac78d102a1db237dc6fb0ea938266f187b49bb7000c6ed81b09c0f0964702cdfd08fd380e3ea87bc9c031fbc3dd4dff8902096c6fec7bd0faa1dca6fdc293164537e614a825a9bef1db46fac8150e9d37ce13782588e1f20543874df18dce1b9424f86248ee31fbc3b84def87ca37b600187a3100a1bc26f5c6e70dca09f43134de99bca0e923d3c7d50f4d379e20183e49bcb1e7c6f1c8150f19378637386e3097a192a6efc1af1bbb000c6edc74f102a1baa6ecc5611baf011c0034757902e1d5a6eac1a3044d) (q (ReplayFast.packedGroup 6 0x1ba437286e30646275454941ab8726074c2b381710dce1b943718557072a189c3128a0704ce0a24245894b0eee03544d58b3f15be06ac02f805d123926ae1c98389042a0c8c4d5471f8dce1b9438f41ab802606ac76083a69537036c3124a4597022e8c1c78381148929e606a893494eb0a244a54a6d834215cc0de4a679716100c5cb4a438dce1b9406c80d70c5128c650685a51522285e31d8a86941b1b9c37286e3152a18ec5444a078dce1b944f7c62701ba18924eac5a9144126ae37286e30dd22a4c2ab839507260e2406a8215126e288402e85a915bd253e37486e512670e4c1c4820b0ba50c8e37486e3064524be37486e70b251fd65c18dfb16b10c8e2d285ab143906d625289d482e31b8c3728a7b036a280c3748a7502e2169c4a58a1682e306d450186e70dc629e43728a7b071e0e240b883230516290c5d043238fea074c191480b8ace16323faca03036a2cfc37186e714f21b9453d87f514da18345d0862913aa2ccc1338b870782004c356c6ad07491fd650181b5167e1b8c3738a790dca29ec24587f5170e004c38282670c1e2e842b386268feb280c0b881b50dce1b8c53c86e514f61d94518860f094a2e823b2c38f0712397a0b8ca03036e015437386e502e200845068ba10ace1c7e13f86268e0b0ea4356cec1035d0c8e2b38ec482e71ba437381e70b1905c60db81b514061b8c476839502e605c415680071296012402387771d46041406b826082e306dc37188ed1bae05c20b9ca03157a06d459f86e307260e3c19141718dd21b8c53a855707260e540698933047a1b6423085ff0fee1c043ee87850fea1bfc4058a0316062a6c3738a790dca29ec1c7838907022c6c72b818d129e27bc26d82db02e605c432f854f0d5a0dda191c1f316aa075450341ff8e0a1c7a0dbc393036a1b8c50186e514f61ba453a8389042a285c2d38b70836b1b8c47681b51d4207fc0da86e70dd206da0ffc6e3036a23b474a41b5925e01540d386e30dce1b9453d86e914ea1b641918a6708ba07fc50b81b50b1507fe11b85a7064e07fc2ff8e150ec90c8e4978055034e1b8c3728a7b0dd229d41918021007224cc0cb823d08c2030c38b86fd0eca26ac51881b3142e169c19381fe93571b8c191803b129e00e449986e714f21b9453d860f1d350c8e49786e30dce29e43728a7b0646183c3068a3114da06cc06e87778aae0e541c980830102011c0694323925e01540d386e70dc629e43728a7b0aae0e541c983231266034c0238777135602042948329036628c416a81931ca91dde4978a030dc623b43728a7b0dd229d40398a170b4e1e8c5d0432394061b8c3728a7b0dd229d419181b3142e169c1448ba086471ba43718a7508c208f40cb892f00aa069c3738a790dca29ec36c8a3106460b5474d894f04e21ddc3bc86fd0dfe1c5c3c0873f017e0ddc75f8ebd13553afe04286e70dca1b8c1ca815901b23a8c31489ef02d62cd274dc6e70dc629e426d82d50dca29ec19186e914ea118411e8197125e01540d386d9072a0e0413887770dfa1c5c3938781017e04541bb808501d205c40c689ee9ca7136c08c4a498aae0e541c9803901a924be50186e70dc629e43728a7b0dd229d45248a311ca63a6c0d9892f142e26ac2d38ba101ba18345364e9b8ad63b12729c6e314920a24518492f8dc629245188a030dca29ec3748a750aae0e541c981b303da285c06a892f1265292e2b586e90dce07742c64a498ad6280c37386e314f21b9453d82670c1e29243138ba0948b29145aa4a498712280c1c986e30dd229d43728a7b0b4e084450b4a45857a0a5403c4a438c1e28c20dbc1b70b1929062b78eb6947b0e9476081ac945b15b475b4a0d8dce1b8c53c86e514f6183c3068a3114da037406d89ab129e064c294832902ae136c16d8119104b1cf441287269407159475b49918e021fda2ebc069000d174e2eb855d0ba5252e1c98389041924be0a681f50b4e01640418ade8b2b1b9c371864c82eb15942c540798dd21b9c37286e30db229345248a4b00f228f422e84d7148a252c0ca82db0b2a283411b85a70bfe1fd437f8729023205d402a86e3148a252c03c8a3d0aae0e541c980210052035449741758dc61ba45248079147a11743738a4b0dca29342ca8a0d0b4e1b6411b85ff0fee1c043ee87850fea1bfc39487f30dfa1cf45218ebf1742183c5168a4512960b6c0ca8a0309ae037408a81751321165637186e7149601e475f86e5149a0e4c1c48a410c1e28b410686e90dce06dc0d9859494831b8c3738a4b148a252c16d8a430dd2292403c8a3d09ae117475f86e5149a1b642ab8ba10cbe16944078a410e021e6c74d83c51ca60e642174e9b8dc629144a58079147a00840148ec9125d291650186e30dce292c03c8a3d09ae3afc3728a4d0db20e4c1c48ed91dae036c06c8a2d13220c8c16a865f148a202410a86fd034e3a6a76bca030dc61b9c52586e51dae293276cca4314061b8c3748a490dce292c75f86e5149a28342d38ba11daf183c06d8a2c94871ba437380791485394e02a86e30dd229243738a4b00f228f426b845d0db20b6c32f880b0dfe29140ca8719132201cc497823d0185291602a86e30dd229243738a4b00f228f426b86e5149a1b647678ed90b4a24bc03b8a40940701e473286e50dc6293452286e9149201e451e8ebf1196) (ReplayFast.packedGroup 6 0x1b43738a910db2155c1ca83930c7601e407e89ff0a6e153c0bc8085016a034449a417795de001a0b9c2d50326136c08a406d8dca1b8c3748a930dce2a4402a817712a2065426d82db02e601b475141738dca1b8c3748a930dce2a440b98a350c1e3b5c4ff817712a20b6c26d80550db20e3c1c080e901da01e437682bf0c62196c40486fd0e7a075c03689ba83af06542948b8080db1b8c3748907000e1b9437186e915261b9c5488173146a183c036806f143a174c0b881ab03ad1bb637486e302ee254476b89ff01de2a1c07486e515261b9c5488173146a183c51489070aa61bb42628007009639744dd806d00de28742e98e7503ae05c2376c6e70dc60abc326417394521b8c37386e9152205dc4a882db09b6015448386e51526155c52586ed0e9e001c024804b10162a0c06e8173137615942b483291296109c0da80210eed202e37286e30dd22a4c3738a910db218347638b35172611dc27e850f151905ce37386e91452162c0b983c70dc6155c1c98395120e1bb4003804701a624d43a78ed713fe2a440bb895105b6136c0ca80550dca2a4c36c855301ba129c4dd832917021cf437e8727022a03bc54383b7090629f454684551cbd1bb613f8a290dd21b9c1c783890dda292c405828a8edb1cac3afc7f90ebd06d60ca81b48e9f1b9437186e9152614a429089bb01ba2a0a376c38f0dda28a41c48a4b05151bb60e982670dc61ba476b89ff0dce2a440bb895105b6136c0ca86e515261b641c783810c160a240d583fd1db23b7c37680ed00f20afc318865b10121bf42b38a07137614a41948e548ddb1b8c37386e915220b6c26d81950dca2a4c36c8115162a2c3c58b87270e5a004c38286fd0e0606bc29087c110221d3c249865b0dda11dc318876d142e095a76fc6e70dca15c43b286249db306ac30586e30dce1ba4548817712a20b6c26d8195120e1b9454980e9022a001c393806f0dfa26ec07085290652129472a4a178dc61b9c3748a910aa62c8c2628a1689371b9c372849b0c491e0e1bb81170f061ca640687289daf2af476ac6e30dd23b4648380069d4726ec2948b81104a0452586c78306ed2af61ca8047157928a637186e9120e001c37486e50dc60e541c98381008e012458682271d4628a44ff8089126a01ac03481710ba60c8c5b84b0d8dca1b8c3748a9307120e04023804900962bcc050830f0a262c34764ca630cee2a32760c5690b153a9e75383769d7f065408c80c31d7b1ca440687189d432a0c06e8a349ceb155c0d58df10ada15c4213475b8a022a3214cc56b0b1505de02a817701d21ba437189070dca2a4c3738a910db2155c1ca8007008e0124025875b1d4626ec4ff81930a520ca45c0873f0e861bfc38187c310563a6c14c8e750d6a01e40d585a30202109c5438399094a133424a8a829d371b9437186e915261b9c548860d0c1e2a0c06d8a348e8b089c2f742998dca1b8c3748a93065214a40c986d906960a640aa873b0e861c1c3818745105605ec35885310ce2144c546429986961b8c37386e915220b3c3728a93065214a436c8389070204ac0948a8d14c6144c18486710142094c358829910421dee418877a9ceb1b9437186e915260ca429483951d4627fc07486e715221b641c48381166a2c1c095812902d62a345318513061219c405082530d622d5c41082ad0e0e01e43bd82cf053105de1c9838f07120e040bb8e568eb71b9437186e915261b9c3ad8a9082ef1ba4371890702ee001a3ccc5110ce21ac20bbc3950dca1b8c3748a930dce2a441c08047031a27fc0bb89bb0eb70364521806f00da2a0c0b885d3143a18340ebc5ab174105de0c88049008e008402a86e50dc61ba454986e715221b641c98389070214a41948b810e7a1bf43ad87810f3228740bb8a0905b208cc1bb834f06960d14514807914c6089c72181c104ba075c0d48a3482ef1b8c37386e9152200ec01a8a69126a08d40bb47998dca1b8c3748a930a52064402a8b810e7a1bf43cc871700421b9c548806900e224d40b8845b018608e4504803b14d2135c1e141778dd21b8c3728a930a52117c36c84d703261f642a78537150e1e0438b83290aa60e3c06180bf004200a40bb895106ee38e4167810100f1397e0c9812b0a6239d40aa4aef8dd21b8c2ab839507260e2421483ef009e01441f58a8d01a205847518a7d126a26ec4ff808b02562bba72ac6d90aae1cf44118b810d6a015470ac5a3085d37ee4088dd98fc21cb25d1c5970b9d2e5e027800697071ba437182230bdd2e06194815696ab183c7684b3f8dd21b9c0e9859296371b9c372856d0c4905d637486e702e92c0e1ca83891daa0382516c54f13ab1ca440687da8e37122c07047018e021c6a4d5c8310e891fd62cb85ee8357159c0d541b5823220940ab41ab9dd606d40d587f50ace05ca4a7c47d1bfa095a033c557072a0e4c1dd803f00ce025c06847f58fea159c38f47f594ea01e424f81710aa626ac2ca894f098a1fd44ea8a2d148926ae37386e5051215cc313494f94ea06d40d5811b020a05c437486e5072a26ac2b685cd129e15846ec8007157b012475149ab9356291253ac6e70dc60e3c1c082bb057a130c3254a31823604224eac6e90dce1b8c51841ab8dce1b942b381ab0c4d26ae4a58322835705c42b386e90dce16342c583c11d6e06ac5c38a750647))) (q (q (ReplayFast.packedGroup 6 0x1ba454884d30dca2a4c30680b7065214a40c9806d0db2155c0a9873f0e861bfc38187c31056125435a8399085205c40d5840f15c505e60c982db02ef04644128152816f02dc0288ed481770e241c0830a816f0f7405980e900da1ba43718395070206244ff80b7151a04ac2988acb02ee254437186e70dd22a4416d84db0dca2a4c1948529032601b436c8557072a0e4c0a9873d0dfa1c9c3ec81190a9e008405d8a7882ef1b8c3748381016603a41ca818913fe14c409586e515260ca4294819300da1b642ab83891d36054c59a873b0e8606ac38387030fa620ac28186b50ce219dc2d18a63085e0c342b8871e816f1b9437186e915260ca4294819300da1b642ab817902ee254474d8153166a1d0c0d5870310561ad405b8e1482ef05e437186e9070202cc0748395031227fc3728a930dce2a4407780ed150e01e40bb81b71506120c28885a10d2906de16d84db065214a40c986e70dca1b641c783810916183459a81530c5209fc39e81b7057d05de05986e30dd20e040748395031227fc07680ef0dce2a4426d817909e61b9454983290a52064c178817708162a0c3068b3502a618a413f873f16561bfc6ff84118f86124a0bcc6e30dd20e0405980e9072a06244ff838902d204a45318411150605e4338830e88231b8c3748381016603a41ca818913fe04a45318177081625440b28e9b1daa013c1f781ab160d102e37186e9070202cc0748395031227fc48386e515261b9c54886d90aa6136c16d80ef01da2a1c03c8483098a144431886710ac6102c305860f094e28d42ba825d0ec9102e19485290d623b3432d41b78dfa18c4404865a82f31b9437186e915260ca4294819300da1b9c54886d90aae0e541c9860d09a61ac4411882710561bf437f87030e4e1f643e187430a9e12545c0840b036e0fa453e845508a224d453480d5149200dc0108a0912a20b6408c417787120e042d0830e816f0ca429486d90c1615c424d879881671b8c374806d07260e2405b80b304162872059c6e50dc61ba45498529032602cc37e873d0db21b9c548882302f2168c19486b517021834541817700da241c2ab8395072607d402c893501a2001c20883ad15dd05e605986fd0e7a05e45b886e30dd201b41c48393016e085450e81f9167105de05b806d0dd21b8c1c9838902e205dc10a8a1d0646017c56f4177816e1b94374806d126502de3ad856f1d6e1ba437186e515261b9c548832901661bf441185290db21d6c2d186b50c1a2a0c05b806d120e0eac0bb475b816e02cc37e87c10dca1b8c3748a930a5201b43738a910aae1d6c217839907562a0c3068e628eb705c43ad80b30dfa1cf40bc475b80da1ba437183930712017c1088a1c8e9f1cb438188110cbd1d1e2d1855707260e2402882110ddb10ac191817088231b9437186e915260ca4294806d0db2155c1c48381009a013c21585a30b9e1acc2cc8513061e3b2205bc0b703da24ba138c60f05aa09c205bc0b30dfa1cf437286e30dd22a4c294819300da1b9c5488557072a0e4c06a89350dda183c51a8b8100b228740d9892f0dc61ba405986fd082202dc54146ed8dd21b8c05986fd08222a0c411873d0dca2a4c19485290db21ac435a85a30ce21b8c374855707260e5403680d5126a1b9454983290a52064c5c0815300b6049c0db842f094a12742888b9b09fe2a32208c6e30dd2155c1c9839500da035449a88230f821cf43728a93065214a40c986e715221b6430684d30d6a168c5c0849500b60e6421781b682f31b8c37486e515260ca405cc529016902de52586e30dd2155c1c9839500da035449a80b30dfa1eac39e86e515260ca42948193016e0e641d5817100b6116c0aa8ad30822049c05083dd15d2144c3ad40b78ad61b8c374855707260e5403680d5126a02cc37e88230e7a1b9454983290a521b9c54886d90b1a02d402c805b143a06dc0d9842f146a168c5aa40b58326055a059c6e30dd2064c3738a910e4e02cc4a884db05b60452059c6e30dd202cc51a88090dce2a441c9838f07120e0405a8e571d36036c58f8a8309a61d3c16c8a0900762cca05ac06d0dc61b9c3748557072a0e4c05a893501aa00d401b8592816b1b8c37386e9152202dc54384cd0fb21d1c3728a930a52064c03686d902f20dac167807901fa046c4ff85370a9e05fc05c80b5154505e640486e30dd202cc51a86e7152202dc54384cd10161f643c087470dca2a4c1948529032601b436c838907020ddc74d811b0cb618ec03c80fd13fe14dc1a2854f14c6097418481270dda05e405c8aa290170dcc3a7c6e30dce1ba454886d91d36197a05bc6e30dd202cc51a88090dce2a4436c810100f20b3c74d80db1dba2a0a059c7810e8e1c9c37286e30dd22a4c194819300da1b9c54886d90aae0e541c9860f05aa05cc4a8874f0a82133426984d7150e2a0c534880b01fe04044ff807906960ddc0bf808501a224d405980b6901701b437486e3120e2c7c0d58777894a05da059c6e90dc6154c1c7836d047202cc504817f007627fc07f8e38816f1b8c37486e715221d3c26b8a69099a2a1c2a0872702e6254416a87810e8e1b945498329032601b436c8ac901fe04044ff807906960ddc0bf8239016e282401d8aa28e9f1b8c37486e715220b543728a930c1e202436c865e8ddb1f643a386e50dc61ba454985290326) (ReplayFast.packedGroup 6 0xe5401b80d3126e069c1c080b1002a116455e83f1140111660e9806b0dca1b8c3738a95071e0e0456d8ae3001a00cc386877d0f2e0e941d383fd0c2205dc72c8a36836b1b9437189550dc61b942ab8393072a00dc0698937032e0c9c07486e7152a136c16d81150e5a1f843fd806d08c208f40da432780ee1b8c372855707260e5401b80d3126e065c2a9838f070204940c68955140200a40138a6b141611641db8a7f064e022c57580ed1d32293222cc6e50dc61b9c54a84db05b60e3c1c08a8901de14dc08a872510621f1c2588631141a293452582c280ef00dc37286e30dce2a541ca8553071e1164092895509b60b6c03b4459949611641e3829888b3104425f8aab016615dc5624411956a01ac56086e50dc6154c55d84a709222a1203bc06d0dc61b942ab8393072a00dc069893708c208f40cb81191d7e1cb43f087fb00da1b8c372855707260e5401b80d3126e118411e86d90bfe0a641e38458806f069c37286e30dce2a540108299082201dc01c80371416255416c8549032a136c3b6811888b3015437286e31216155c2d18459085e26f402d8a7a80ef1b8c3728937032e0a6403b84110042069c3738a9500da1b642fe87f70ffa1fe43c5872b0ec61524505803b12aa0b6c729454985b2076214cc6e90dce0a6220ec41d0937012c03e4459872a0e240b08747000d06d636c85fc80ef008437286e30dce2a5403683950aae0e4c2a4854708c2116449b8a7b01a200e401b807700ea01545058955144226f416c83250369104603686e50dc608ec11e8a0b007224da1f8c089044e28aa193c6e30dd217ca0d5c7fb02f31f8438e40db847a118405f40b38dce1b8c325406b80d605e424d81ab0e3e155c05984a5085204f437286e3072a0e241c0804f07de0144184818b02c2299406d89bc816705e437386e507260e240598628836f159c2b14179835601c409ec6e50dc6242c00340b78fc21fec2fe406b835602dc02a860b0d3204f4025806f00d60c9c0d586e90dce1b94371855707120e042b3858b0e3e0f1c184842714ca05e41f881b6864f182c03686e30db21bf44bf891d064e104237ec1ab0c1601b437386e30db2155c0c985290652055c1e4873f0b46169c37f8427143e1f0c1cc84a51cc6286209ec13d000d0f262948b810d2e1ad209ec06d0dca1b8c0d181a50ac2242c4508a75027a169c1e4469980da1b9437186d9024e01240ac8007121621c445081930b4e1a6205bc6e70dca02dc0d586fd0ae212943124703897e041a0bbc6e90dca05dc0b846fd8aae10a4217859b0279140e37286e3141a140c54440b7816e0e4c1c48e4504151bb60ca82db09b61d3c08a46998a520ca435a81530d2f20ac348c7e10e85140e0788b228817102c4dc89a5025e25ca205c40b13d204ac530449b87260e242b9856d0429098e0d2827f04c50fc637286e30d2d0fae1d5842e836f2ca45bd82fb16bd05e637286e30a26166434a40db8dc6102c59440b781b6013c05b413d8dd21b9424d40db87120e5409e81610aae0e4c06881b700a6036c1f583f102f1126e2b685ce81b71ba437281710ba60c8c06d441188c208f42d3841110461bf43f985fe88231b9437189bd0db21ad4357851b0ce2144c4dc440b825a04a44fe43c98b2a2912138c2fb1bfd06de09e86e90dca0e4c1c480530422166c2b685cd07d605e637486e30bd904f602880b681b71b8c1c9838915be084406d891d00be24aa06dc05b00ba25fa05bc557035610ac21484a5163502ce144820a80db1ba43718557072a0e4c1c4890700da02cc4dd8161016e036c52181ab000e013457780d102770f2401f40db871201b41ca86e30dd202cc4dd80db02c2241c3728a93000e04ec3a3813d14c62e845468677175a166434c40b781b601b405b817915c502de05b806d0dc61ba448386e50dce06dc3bb8628836f1b8c37480b3137601b452180b7120e155c06e8b03163610aa0bcc6e30dd2155c1c9839500da035449a80db158202c458386e30dd20e540368389016626ec0b0804d1da102de37186e90aae0e4c1ca806d01aa24d406d8389016626ec0b08907035602da06dc6e30dd202cc4dd86e515261b9c548860d0c1e3a8205bcac115c602c47578b06816701b437286e30dd22a4c3738a910aae0e541c9838f07120e0405980e901b6035472b893512a202dc0b8805b1546009c50481ab15c6183c51a8b4502ef174c1918ade816f1b8c37386e915220e4c1c08389071e02cc07480db1cae254416d84db0aae0e5403680d5126a02dc3728a93065214a40bc860d1506102c7478a69005205da0bcc55700da02dc21585a30dc61b9c3748a9107260e041c4838f016603a406d8e5712a20b6c26d86e515261b6476740db8dc61ba401081b71506036c4a886e5152614a4194840b0dce2a4426d817882ef064c0bb40db881602dc37286e30dd22a4c1948529032601b43738a910db2155c1c983891d36036c51a81530e7e1d0c37f87030ef220ac13886b5034e168c10a86ec881702dc05980e900da1ba43718557072a0e04093818913fe04a40958a63151a144c28786910816254474d8e75093a2b8c5c48b93085210140b841b7816e02cc07486e50dc61ba454983290a521b9c54886d9072a0e0430684d3036e049c0c489ff02562a34289850f0ce211dc35888270dfe10420dbc6e30dce)) (q (ReplayFast.packedGroup 6 0x1a7434d86d30d720e5a40ac46f01a520361828396901713c4072480990123b2c3584805843a0732400c4031dd1018e05880628fff2f340068cb68ff309fc3cd47f7801606b23f7c77f0fd338441f347e588620efa3f1c4fd07760ef421884a907ce38c43bf479989fa1e623f0c3bb0f7210c43c683e68fbb005c37a47db844607323ecc3bb07820e923ebc44b07751f561e0843107751f4e00a80b100121bc438880628fa337dc0d847cd85ce0e5a3e5c2ad03a11f1e3c8874f0b611f0e00781ac8f8316743c447b18fbe20da3d5c1a11d251e7621883e28f370c1c73e47999c661dfa3c5c47d1c120ea23c4c1a11c191e1e024815902911e1620383e28f031da43d4477f89fa12023bec15901cd1de62fd89910e851dde0c98ea480d7065403543c983260f223bac1931c390a6626a82988ddb1b7c37640b7832a02da09ec6dd02791db60c98b808cbf1b7c32f465d8dbe19720aac19302a9054e0c981528d931b6c36446cb8db61b2a363c6db0d8d196e36f865a8d5f1b7435740c3832e030a05fc197017d17e637085f88233065408c4113832a044a08ac195022904460ca8110822f065408b46b18dba1ac235ac6dd0d691ace36e86b28bf71b842fd47678f161d9a3b5c7e10f391d363f0874c8df31df437c47698efa1dd239cc77d0e711cde3ea87368ecb1fe43d847638ff21daa2bcc80d0af11d7640687ca8eb71fbc40047358fde1cd23a7c8050fd11c4640287108e17205c38544dd902a13723a3c8150ffd15e63f285788a9f1f8c2a747438fba153a39ec7db0a9d1cee3ec854e8e5b1f5c2a744dd8fa213721bbc78706ed1bae3c2837680071bac00146f98df2000a377c6ef000505ee0c8817a82fb06440be40c1832e03020bfc19102fd07de37281f682ef067c0bb471f83423a5206dc19701b51c763708ed28e1b0b94754470788d63a3a37fc1a31cb51bf61728e5081ab067c06a40cf833e033a069c19f01a503460cf80d082c3066c0b0418d833206320c4c199031107360d181cc8d871b9436141cf8346073a337c6e70cdd06ee0d081ba837b06840de41b9834206e20dfc1a1037d09860d2826084bf069412f418b8332062a36bc6e30dad1b0637286c08d7f1b9435f46bd8dca1af20fdc19f03f51bce406875c8db31a7c34d469986ee153c73c87888c531dfc1bb461f86ee1e2c3c445ff88960efa22cc04d08b117f641887688ba71bcc00143f38f621fe43e643f18fde206a03cc3f307e21b9403c83f30cea291a281c50107cd11660c080ac88232d4414a8b7e87e71b9403c8a390ce628ea1f8c6790cee00da1cac6e502e2294c3398a50864f283c33a8a1a8647022c04689ca855329c453785a714210a660c982d70231099630f8562846f0694154826506b204120fdc47504a2034a0fbc33d0d8106d637085fc8353067407f818c82ef11cc06841578dca0ba430d866e827b0ca4359412589c239fa05bc4cf01de0452059c19700b6149c0ab407783260c9402c815680df127c243406b85b6136c2a789d5022900de0358037008e04f2035c55700ce01ac2148037009e04f2035c0370dca1b8c485839507260e2453d806b042228840bb805f137a3abc0b0406b8dca1ba41c983890ba6290410540678dd21b9c1e38ec0806f2bdc37286e312161b9c1ca85570aa60e4c1c7838100ce0f4c069893700de049401b818b01fe03f45268651141a2b140588e9315cd00de03383d3072a1b8c37285570726034c49b83811402022451582270dca1b8c50080670aae0e4c1ca83d301a624dc0458a7f076e2a2429b86e7152a133401b83c7071e154c0378125021a0224515806d08c2065c035890b0db20e2415681cb0516282c7628a370aca01dc06c84a7000e252c4de848914420c841f980591d4a109c2938a7a80ef00dc37186e500d61b9c54a8a850c222d040d4894b144101be37286e30dce2a544aa84db05b6019c1e9806d0aae0e4c1ca80d3126e118411e81970db201dc074806f022901de37186e50aae0e4c1ca806707a6034c49b838f070206345008089011628ac53f83b7151202cc0778503154e293401382c30396282a037c0b70e59019e03b86e70dd2162c2b286e50dc60ef42c9806d14d6117454a84d707861e6c3fc872b0f3a1f843fd8787102201ac1ca8553071e0e04033818d140206440da84bd00de2b040928ac512aa196408c406f8dca1b8c1c08395031a28040c880370dce2a54485806d0db20e3c0f3800712960b0c5108a4d046e0b3c1a585ff06ee0c8c0fd832503ee29ec4de806f159d06d637286e30dce2a5403686d90aa61314318865d06e617f2033c6e70dd2162c2b486e50dc60ef4035890b0aa612fc20884a702360384033800680ef1b943718a6b00d61b9c54a806d0dd20e542ab855307260e3c01080d3126e065c11e80b10052255409283bd0b1612fc07f81010aba15a42b28a01149a129c167834b150a01dc56d8ae309222b7203bc06d0dca1b8c22e803712160e241c08e93000e252c0258a210a1e1a4c70c830f0632299201bc299036a043c193807700d61b9437186e7152a1ba41e08a4b0ad60f1c2c681d3006e2c1c5798afb00320034019870d0efa1e5c1d283a707fa18442488a3715fe09ec0d984bf01660c8c2e98a44806f1ba42b586e70b1a0f1c52583c1036a043c37286e31216001c03b85570726) (ReplayFast.packedGroup 6 0x1b943a2441180ce15dc5a5403180f2292c56c855702ea019c21380370dd21b9c2c583d30b1a19c45b486e50aa600c45c58b891bc21a8428684a7170a13ec5388a8b151e2a042d4861114361c34519403196d2019c01b86e90dce162c2c681d30782155c0ba842715b2292c03c86710dca100c208803116b22d5c6f086a10a1a00cc5a844118aae05d40338427006e1ba4373858b07a619c45b486e5158a2b046f086a10a1a2aec019c4fb14e100c6201800d100200643c787910e161e340198031161e1ba437386e514e6104453b432785b6136c193441185b6136c230823d064f197405dc1b51322203a03ccad9006e37c45258deb14ea16542ab817500ce109c3388b690dca143403c84fb14262e7c0b884110ce628fa03cca4b1bd629d42ca855702ea019c2138b6901760c9c03c840314ce2d2c14a8b7c817737ac33880ba942705d45cc840317091d163198a7688570a4c12b4395806e1d121c7c4c305790e0652f8129136d00de59a8b69071e00dc050c55f1d2500de01b8175166a155c1c4838101422ca45bd8513061e14041938569084d0c9e372817114e219d41ca403782ea2dc41c78b350dd21b941c9838907020ff4201803716c615d42b8820d16ea10ac5bd86a11426144c1878b290a022a2c2d4832694270e241c981750aea083470a442b8aba1b9437186930d2a0284024813f01010e3e56c8ad7080e0e042ae86e30dd217b42188a1307120e3c1c986e50d2a02841838e470d260bc42798b3502ea155c21586e702e20f843d2877104b60a3431e864d16ed028637186e50aba1a54178869309e61ba42f782170bda10c459a8393071e0e241c080a10a1e2ca41848b491706062c57b809516252b660ba8b7085531ba437282a89427284c2b48ad8942705d41c483930ad6085459a855708561b8c2ae86e90bda10c437386e5071e0e0456f8ae3174e2d0c574800f03f20f8c50a8a131c1a1e7a571c17515c61a845b84ae3966a05d42ab842b07120e4c10a86e51672285256fc56b02ea1b8c2ae86e90bda10c42b4856717422d045c48ae3001e07e41f1879f1bea378c0d68e5307822cfa56cc393071e0e241c08adf080e2b642018adf82ea2e1c2028ade9cb30ab40824e579bea06ba72ac4fd08fd394e00983a49ca339dc39e4e1d89220e9a70ac04902b20202708ce0108f538363078e0b9bea06c2138c4ff04e101b6133877c806f01b42d280369c0b157c0034095803602526fbc9df13a203c44a14b358aba2cd24f4c67313d137960148ebe9857083403d4bed8d561a623a2c59d16aa1ba4371859d0bda1ba437183930702112c2ce8744974718c43644b3996e22ce40fc8ad6955f076c0214a0380260ea23fac1db037505d63fa83c102e91fd60338a0307fa2d8c37386e90aca16343fa8a4b0b160f4c0e986e5155e07d45d14a3d802628f2557caaf1672003451e4bad9c1211f2589cb13055a382a5cdc0131bd12e4e2b685628feb1fd437486e307260e041138597089617b25c0c5970ac52dfe6f183a6963f2c7c2fd4b5f8dd21b8c1c98381044e11242f64b558346158a382c0130e092cd637486e3088a17b2599c49108f52cbe0d0856f0ac52cb6765873a96570fa42864b239c0a095a50cc4fb14312c7e4c888349637076c0e647898b321e2258bc59b0096107c1fb4b158eca20d23fac6e90dc61fd2587c1710ce60f92583c1970e861cf4380872901820dcc08c4b0382c20cd40724aff8672084257dc36303152bce284848695df0f042c74aeb86ba2b9e17082bc95bb380c2404adb85ba0afa569c35d057d2b3e20183a907ca122c279848695970a340e74ac984f639f255ec01114892ad6284848895570cac1844aa780362912551c5d30e6a04c254ac333047e0e5a549c015148928de51b869495232cbc5968396951b0a5412b4a89880e100c6154a1d880612441d0c3a10f221e341f18431143a0efa543c1ed03792a1623383ba923b07b41e9891c950739b43654a7f8f1a0f9253ec27d04c129ee2f88251015129e6144871e87430e841e083bd143b12a450e4a6f8ad607b41e9858e94d711f4534c3c114cb12a41de4a6383ba0732530c00d17b1292625f8eb1077a11945244a53801a005c3784a4d88060ea2524ce8b0779291e00b8a458de2285c3c687cc8eab1d5412c4a4384b629063b885d294771214259855a946f0cdc36145938bc6164a51ac2e30cdd28ae21f83cb077528a614b825a858b13141de42c1858a0dec1604a2189161f5649583a8875f127424283af09663a423e6c7d507c50bb62c7858b05da19ba182c2830c550c0602481590f0e051407080e706020c140cc87cc943f378c1d24a1d88fa1ee43da878d1bc60f8c3ea83a0943338cc2404a1792560e92506c59d036d0a8e0f282a3039d282e133825694130f9c718847e940f08740f081cc94033a5c0a2492f852e24ba4ffc3d71cc927563dd847c937b122c23f49bb877e0ef421883c1137337a41f149a585b61a624bfc3c707751fde0ea87f692e7002c3ee49558e9a0dda4a8c7650e85252e1e383bc926f138c33749359bca0f8a499c01300162fb2497c26f04ad24ae6f18002923b0314020490b8236010a0dcc1db0371241e00a86f8914303e439185d290e3005437a48318dea1dcc12b48238f520f8a17fc2ff1cf9206e4c881b4901b0c0440648178b3a)))) (q (q (q (ReplayFast.packedGroup 6 0x4ac49e8df713be133c353c73d0eba12ba05ec6dd03320674085819f031e066c4af89171316266c07682cd0696133c2578b190f9e200c353872f0c521cb405e811685eb06640cd8e508537155c1c386710d8206640cd829b05ea3946097812d0cee25c217ac67106fe1b5c318819f0336260417a893d0256245c2308455133e177c4cb42f585ea1a92583c19f0332248411e89e2930306640cd89e50256268201bc199033600da49ec19f03322484230845513c6177c4ed46a58332066c0ce893d0256250a17ac4f909ee063c728429b8ce20dfc2ab86d70c620e1c360819903362c1c17d82f505f21a9414d877b936a04a44fc429b928a18c40cf818f03361b7c16d84db0cba201c40788130ef6264430f8ea51ca23aa4094853b0a6e05a448d89ad13620a6c11785eb0c922602754c19f033224945bd822f13ee17844e54ea5833e06645b78129124a2dec22a89f70bbe27c25b7c19f0336246c5bd84551366177c4d646a5870e19c4360819903363a8c4db86a516dd3a8e094852913f525160cc819b033a251409489409ca31b7c16d84db1ca21972583c19f0332063c0cd819d13c224c452f899d129a297436e852905b6136c32e880f102226445bd8a5b0bbe295429d84550fbd155e1c386710d82067c0cc819b033a102c36d8e9b1d3227844988a5f133a253429e85291d4608f411c822f14b628142ab85850b0e178c52e8a4f14aa136c014845f01162c1a751c19b133a0e1c33886c114be14a4194819913c214f41a9819d129a067c49886db031e3a8c30f88391c423a9452d863314ba160c527845f09b21a62752c18f0c3e1ff40cf8b7b12613a8e0cc89e10a7a06744a6819f12621b6c0c782d705b6281452e858514b611842c481b5149e1fec26c87de9d43030474ec7010dd5255607682cd12aa05fa74dc199033619e433a85949d3306640cd8673006f00dc4f3457f855e073c15786cf0c9a16740d1857f0ac53a5e1dd83bf078212a45b44e9587a61f8a748c2fd1cf93a3e50686d69d17040c0c44e8789420e5a20dc41b07f139fe1de8465077d03de000816501ed39e619d823f041539d62cc869c9cd32e1427f8e689cc70fe423183fa9cbf166435b869a9cbb122c0734e5b841e226a562ce7d05ba387a536c355037e2b145364e5988c6122453884869c2711fc709868098570f1c2b4858e871f0e340cc837f033a04141c78106966712445b18b32962f06840cf819b070e0e4458b8c2a9bff12b46ff4e478d421ef271fc5591c76158c2b2842e9c1b067c0cc8ba09c13075451e47d18fa20962381c199033a1c0a6f8c6610c4d37ae0e985909bc31ca4586482586d20dac41280b4974f0ca43584ba18892029a5cfc64d0bb2162a5ccc1e3169601125a1c46916852e2e17282dd039d2e2610481be970f09ec38f4b8589fe12025c1c31305fa0afa109c3d30775083e107838504252df6021803d09c211cc1cb4b7b847a11840da4b7785b6136c08b8ebd018110061ff84010e792dd616d865a96e313fc23f4b6d83a2073c1308e1f06ae090417282790625081e27384df0779080e103820306250806100820506252da623e8b639c120e9a5abc04f16ad17ce1df85f10be616745124b5f8b42158a5acc59f16af11241fb42b3856607425a8c1db0ad6298c0de87f50063073c1ae82dd006105de0bb8b4b85c2073a0bbc03d02ee2aba5a4c3bb077e1384262439586ce062a0dcc1b905ba0e525a1c243013a03425a0c49115012cfe1b086d6967311941cb4b3587762b641df4b2989f62822589cb2d0d612bde0ed8af6961f088c0e84af783760ccc0de4ae989860422571c4fb15ad2b7e0f381cc95b313843714ad787ce38c42404ac585be2aea560c35f0206063255dc247065a0c4a547c19f033a2a3a54ac199033a3962547c1db00792a2e0cd819d1c7d2a061d48e0908fd29de185814294eb066c0ce80e094e7173c19b86be94e3137c1cb4a678d9e192a525c50507f1292620183e2947f191c51a4a3b89be120c2624a339ce607f2513c0ab0152040c1af804d031128961b086490dad286e27084ef0211284e360859d036e1b0a500c15f01bd271e26183be904b209408a49c3866e158c2ce86c09353157c2c648178a0a121a406c6010f1e20061b285ec8f1f18042f847458c0217420f2c1e5054a073a018c03115290ebe01883ae8e1b00c4524430180620c02385c031102d1ba60188a008dcf00c451d46e580622032371c0311d0d049601881248ab700c474b43978062156a189c031072d0c461888379062516561c089fa806f04ac4d14031806200dc37486e30b3e17bc2b181a316bd155e5128a270ce6288a2a9c76904b10e560ed81ce80630e5401845098a7a0d4c74e441186a61b2a1c9c4910f150e2641786ca855326a44f6812914a105d6284814482e325644e3812d13850506241850e818b158434981410d2901e6062803e806300c45bd406790561a440a940338e021d02018c17100622da456c840300f2155c0ba8067084e19c43728b771bc214340198b6c82e3019c5b1407980ce2d8c3738ad90aae05d4033842716d21b9420181710e8a00c6018803707262da456c84030d422dd42ab817500ce109c0b886730ce20e2410682a91be21432018cad9149601e401884110aa61a842bb8b568aa7155c0ba8067084e2da420181710dce) (ReplayFast.packedGroup 6 0x26042308b770046009c01286f512ea1d644da81cb03922d6c2f386cf14b105460cc819b053627840a88a5b05320e061a9834f08161784511429983360a6c4ce819913c2235c0a88a5b02de0e041948529033a253414c8a5d09b60b6c1d1819f126202f40c78523081614f4365883710721f7c30f8455045e152e52a85e31445148e0cf8931033227840c785e10bbe288c52a822f0a76115434c44118a7a1042284c8090cbd05be1c38a1282a3067414d894d0532297426d82db0746066c4ce819f126206644f0818f070e0e4411e846100d60e0436086c302a2036c1908325029e28bc5078ebf004e204c502415191ae06644f0819b06a61aa420540db82de118411e869906ee05440bc8dd901b6059408a416f847a05ba035c23d09b60b6c194806b02df05bc0b483771bb20452035c3290a52118411e84db05b61a640b3806a85330e8c14d88d7033a25340cd899d033e24c40cc89e1017a15541c6818f070e26dc14c82d7059a0b4c5028a39145e16142ee8a5b0816118429e85230d8619bc2c483810c62293c29484d90a11148e0ce894d033626740cc89e1031e182c30e861b14ae0e0429184d516250e8e14d88d70332278405e819b070e1b6c36e8a9f081624f41c0429985362a644db83a3033a25340cd899d033e24c40cc89e1017a063c1c3839106ee3a2458681791bb227e476586f3149e28d450280270532295c2a586c30702160c294813d03b2296c0d384610b4e030c5078055042928d614d8a99136e0e8c51a4a9991ae06644f0819b06a60d2c20585dd147126de0cd829b133a06644f0838706420ca451789b7070128d60ce894d033e24c40c7837713f2162452749f99bb213643e7454b8c1618641c085290d610e8e0cf8931047208f4502858514b50a6e05e819f0332063c0cd8945053604a418d892510fe0e8c2a0854b0a8a135426784d909b627cc4fa89eb13f20d043af840b0f661f1430f8239047a27042c389f68f8b066416b858913811ece2aa838d033220e441686c90c6219bc30586190f891d7e2aa838d06fe190c39ece8f0cdd0d060cc887f03360d041a389d30a93177420543a383320a6c094887f033e249418d8945031e066c1d189c1004e08e416b87b3081628d44fb86e108c21cf41a089d30bba27e475f82d70472009c0cc819b070e0e4402a805902e2046410a872b034e1d7c2a4473d85ae1cf251ac19f033224940c785df0bc227c405589cb08aa0c8c1a18a991d411ece4a282d7033e066409489250636063c36d83470e790e8e0cc829b025221fc0cf8925128a02f40c7819b070e1ecc1d1836b059a0b6c16989d313f2273c2c289f708c2177420587b10c62191c4fa85350d9220dc3ef8ea3136f186c36147b1833204a40cf8925063615540ab8a351d4627ec30586b10f6220a22eec55506fe19147478a3487470a6c0948199128a066c1d18343068e272c20585e113ee179c2ee89b713d529661bf869b0dad26de0cc887f1d1926d61c386c1127b1aa436145dd833e066449285dd0e561ec64c88b7a8bbb067c0cc87cf12490e8e14d81290f66067c0cc8925017a063c0cd8387074608bc11e89cb13ee17742c385e30bc227ac4f8840b0d3a117c29c86c10d963a8c3d843a3853604a43d9819f0332249418d8945031e2c3439487cf13d60e8c2c489f88f8b1ac44fd43a3853604a40cc83a3139e25140cf8925031e1ecc18d8b0d0e520ddc3e789eb0b0e27dc348861f0f8a20b41c3893d0d86182c31189f30a46266a1d1c18f053604a43d9831b161a1ca44a283a30231266e08c80b3092a008c0128a16927b0a6c18d8129017a06640cd838707223a8c4fd813d0d62183c2d389cf02e2204e0d9820c8f9f00a408c47b383321b8436f89f70b0a27e21d1c199053604a443f838707461b7450989fa87470a6c0cc8129128a067c4928023004a1be43cb802913d6099c43f831b017a063c0cd855906ee1a4405982a90f6627cc1d183ab171a109c2c08b5e8f67066c0ce848b01c51cf601382391bc2046214dc19b05361cf44db46338c661b2239ec19b070e1b04361886f14191aa634281b6853706640cd896b068a067c48d89450d3e0c7414d89b505b6136c3548ebb0e7a08bc11e89870bc226ca39ec69f1d760b6c36e819b033e246c0cc896b031e187c3d987fd16de38644d985df135a14ec04584388d53066c0cc80bd06fe2e9439e86d7081606640cd896b0a7a1b740cf891b031e1f3c4d9823d08c2187c34c88130d52197a3e7c199033625ac29e86dd033e246c0c786cb106620dc41c8e770c3e197c11786a9130e1f7c2f1845513591cf636e819b033e246c05e8199031e18c432e8807102620bc30f822f047a261c4d985e10d8e102a14dc69f128a0a6c75d873c8ebb18744d7473d817a066c0cf891b0e7a2b1c0148027134e16244bb473d833e06742ab85890079155e0cf819d007d13de0228027158d0a6e34f837f05361b5c2ce869a853706640cd896b128a02f40ce86450c86263c08580ed0d9e2c9205ec19903360dfc0ce86710aae1b5c14d86450c86042c05e84f7128a1cf409489b1131e03d4588473d8332067408589d313ea03c458844f78332067408583870ce21b044f08a5f14b228e407a8b190d42198458e40bd8ce20dfc36b8631070e1b040cc818f033a13dc27f84f905ea1a9401b86dd017a)) (q (ReplayFast.packedGroup 6 0x22c2a54741833e24c4046873d0b2a1aa452d85c314a2053c3a080b28d5314a436e814f033e24c40ce894d0332278446b8523011a168c0c7819b00d6118432c8a990e3a1fec3fe899102f2187c35482cd140a195c2c485dd149e102c26c853d0e851cf60a7819f126202342e085cb14b6294402d85270e7a1d0405a473d833e24c4230823d011a168c1b8c9910bf5053e291808d06e20c940a78329141e297c2e08a5b0e7a067c4988461011a168c06181790ff617ea39eca0f011a16dc0cf8931033a253446b873b804e00a45028e8d149d1bce379808d03361bde43586968de702342918199033604b409788650d2d1b2e0cd808d10de1a5a355c199033626cc09489f68d53009c16b80c3029e187a34bc59717251966291865914b91656291819903361652342c3470d9119660cc819b0ef5195e2918199033628e44e8812b1315188613786f708f918362b285e78c02162a2ecc6cf0d3917162cc85c48a4706640cd8147164d14262cb86010bdd13de11e84611c2e0a621f5c60101190e8e0d283218b2e392a14dc44907f50a6611e85fa82ab1a5c0aa4215847a11843bc41d989b626920dac1a50ac505be0d087a2811b06640cd8147011a2c9a0a8c19f033a07b401e40338066030a05ec1ed037502e62b386610b1502ae05586770cea27f2055c9e913c102360cf8199033602f40a8808d025e04b448980ab12da08f423080b902de102c1a383a282df02e40cd8151011a04bc0cf8199025a244c055896d08c21b84432818f070e042c5bd87fb0fbe146c28b897112ce1b04361868504c9042e0cd8199033a24e443284cf09b625a43af896e8173066c0a8808d025a04bc0cc8865070e02e418e831712e225743618621138502e60468151025e04b40cc819b0a5e102c29689650bd6256c1a1819d1272219429589690ebe25bc16d819f122602ac4b68461047a063c70c40ab82a20234096812f0332066c055852f0a5a102c2ef896481570544046812f025a02e40558199033621940b78971063a146c36e819f1226067449c80bd0aaa0e340c787df0a9e20ac39786b10c16042c4b08029036a25bc2c2866f008a2b1c3678eba836b06640ce819b12720b6c08c410b817206640cd819f1226067449c85830b0e25bc4ab82db004e046205cc199033a066c49c84d909b625842c1896e815702340cc8151025e04b40cd886502de25c418e86dd033e244c0ce8939017a063c2a1845508be25944b085df0bc6160c205895b12de0d1c11782db150502360a880bd033e06640c7819b070e1a94055895f124221d414d810b13020b6c046854308c211544f189db0bbe178c509840b139200dc1a8822f06522a0a046c1510d4a042c4c084db05b60a6c0cc819b0156257c28e819f1242063c046840b0a5e153c39780b90f9e0c844eb80270b0e26fa046c29b02a21a94085898109b606640cd80ab12be14740c782990a9e1cbc0ff87df10220b6c43a819f124207644ed81b50bc205bc4e4865f006e08bc046860d0f9e02fc4ee821513ad06d60cc80ab05360544352810b1302136c0cd895f0a3a063c14c87df0ff6278c58381b486431cbc08c4299815606640a8852d13b607662ef80b9815606644f181510d4a042c4c084db05b6066c4af851d10ea067c49080bd02de2dec01b87fb0fe60ca43488ecb0a1204f4306860f0b4a169c4ee89cd13b202e40b8410b85360664055887502a2066c0ec8299021614ac29789df0ebe102a14dc199015621d405e819b070e1b6c36e8a9f081624f44f34299833202ac0a886a509aa13644ee89d7042a160c583819913c607640cf89210b1226fc01380c302f20a6a10ac199033e24840cd895f0ab2015402d83eb13b107660cc819f1242075e230845f13c6160c4eb410b82a206640cd80ab12be14740cf89210d4a063c3ef873b0a9e20ac3b08e1b1cde1cbc08589e30b0a160c4df89d705ae1f3a085c1510332066c055895f0a3a067c49086a5017a0e1c2ac85f7047a042c30586c3006e04f42d285a713b205c40ec89dd0172273416981d70f9e01541f589d6817306640cd895f0652085402a80b8842b0e1c2ac8391042a10bc2b581b30756163a0ecc199033e24840cd895f070e0e44309876d139a015410a81a7036626fc01382d703b1042e0cc819f1242066c4af8387174e279c36186190c3627744e682d306421f3c4cd40ab833e066c0a8812b122e042c4cf8461047a0664055840b053214c405e83a38d96206c41a410b8332066c055840b0db60a640cf81510256245c43585310d4a02f40ce816f0d9600dc75d8833106e20e428d8ba51cee042c4c085850b0613dc4ba410b833e066c48b818f05b6136c32f87df0d56115430f8997045e178c4c140ab8532067c0cd81510256245c4358531017a15541c68199031e042c4cf85e10bbe17640b78983132e02ac2918037045e022422a8b0116161b743678a0d161219bc58289810cae19645f6410b83360544095886b0d4a02f42aa838d03320dfc0ce83a3130217743af898b021603b459286cf0e790e8e0cf819b0256245c230823d0dc214c4352818f09b60e8c0cd83870a36268c36086850a47066c43583870a36145c4d1899904ca1b0a1d1c7df05371fec0da4299833e066c0a8812b122e21ac35280bd03320db41a9816b02ce0d3c1a5840b1306262c2f085dd133e) (ReplayFast.packedGroup 6 0x20bc0bc899d033225ac1a2819d1282148c318814f0cb22ddc07680ef02d2263c4d886c90c92102a0a7c0b3033601144ce819912d60d14437808d031e04a40a78377063225ec2db85c70ac5053e0cd8045133a21bc291808d0dc22a7c35585990b76158a094c19d033601144a0886f059a0b4c4c789890bba036a059c0ab033601144ce8523033225ac1a2819f12361654059853f0a4a148415489af0252053c2058ebb02d60be4060871503b220bc5d142f9833a066c4a0819f123600a40128023134e285c1d58b8c83b302cc094819b008a26742ca831d0dba06644b58345033a250404685a30aaa0e340c7871702f23b2c1bb86af05b6182c337865882d701140cd819912d6067c48d808b135a02244c38523029e102c05981290156267404685a30bc6104458f86aa829f066c0cc804512d6067c48d814f135a05ac04485eb130d05ae022819b029e26b42ca80b3033214fc4ce831d0dba02ac4b58345033a25040cf891b10de063c4aa898f0bba196416d86eb06ee1c043a680c102fe00a407789a7076e26c20a7c19b008a16540598521135e06642918525055214fc4ce831d0dba02ac4b58345033a25040cf891b10de063c0458955131e177432c82db0dd61c043b280c1017e00a402a89a70e0e0f7421a41298b2a066c022886f011a1a8c2cb8b9316e502ce0cd8045133a165418e86dd015606644b58345033a25040cf891b10de148c0c780b30cea102c09489ad011614ec4aa81d9131e177432c41298332066c2918595008a267433a840b10de02342f28e4a8167066c022899d063a1b74055819912d60d140ce894110de148c04685a30aaa0e340c786b3104220ac416882f0c3e0b3416d82d3131e19644c485dd081614f436487df0c6213543ae866e8157066c022899d033225ac1a2819d1282067c48d8523011a168c0c7854d0a8e116c230845505521aac4d685c30b7e16544be80ab0d6620b430f82d705b625dc2c286588157148c0cc819b0cea01ae2ef840a808b148c04685a3033201144a28129015602cc035836b05f20d0432c84db029e1654751813d104e1ca408c8523008a04a40cc819f124a251405580b300d60dac04685a305f2053c7518595027a20ac4fc89eb1052264401389c10b0e1c74355414f8a4601144a28129015602cc03583410cb2136c0cc819b068e102c1a189cb033e249418d808d0b46063c2f086ab08c2053c0b885cb13da016c293816b0ff605e43d687df017e104c21985eb13e105ae0cf81990e3a24920a7c46100b207f473987f30bf502ce0cf81990a4601140948925011a066c37086dd0d5627ec2df85c113da020c02d8a968157067c0cc8523008a04a4492822f047a272c35585e1033e066429180450252249411e86ab011a066c11a81710b8627b42e08ea30b2a0c6c2d180ab027a20ac34880b280d706642918045025221fc18d8945031e066c1c3806b0a82151426784d509b613644fa89f30cb227ac3af87c50816187c3d986711d36186435f406b8332148c022812910fe251404685a3033601ac16682db05a6274c32c89cf0bba102c06d85951d463a6c09e882b029e14d44fa864707d61ec4355414f833e06642918045025224940c787df08c20fac35540db811a0e1c30d80b59cea1afa035c19f0332148c0228129124a0c6c04685a3031e066c375861f1d1226444168e1b00d602d406d86991d46149c15485bf09ee1aaa06dc523008a04a40cc819f124a0c6c04685a30a7e17ec35580db0b2a1acc05585df0bc20c8c4f840db833e0664291804502522494046819b0b8201dc0b840b5831e011418d8e8900d61bac4c88701033e06642918129124a02342d1819b017e016402d81710552170c14c86aa80d7067c0cc8523008a04a4492831b011a168c0cd845b08c20aa435585c302e201645194045811a01142b688d7170101160ce894d008a196426d86df06e6053c0cf89310332278446b8523011a063c1c380b514b601ac11e846101b6297c0b581670d7e2ddc2cc873a816b06644f0852303360e0402286590dbe0dcc05a814f033e24c404685a3031e066c1ba861f0a9620b4507805915c2020c2df85950a521ad21bac19d129a011432c84db0dbe02d40a7819f126206644f08523011a168c0c7819b046a08bc5078a230e7a170c2f0859514a2102c29486b508b614f4596404586e602d40a7819f126206744a68523011a168c0c78a9906ea2a7427b8a5b0b0a160c5028045004e2afa1bac8d70d2e02321b9c0b5029e067c498819d129a06644f088d70a4602342d1818f03360dd416682db05a6195c32c8a2f0bba102c29e83730c3618742ca8a570a52135435a83c91056016402d87df141e0aa423085c314b50dce0ce894d05b6196416b8a0506e6235c04683870b0a393452d86bf0d52165205ac8d7011a0e1c30580b514be1cfe72686be816b067c49880b5141e016411a819d129a06644f085230a521cfc32c84db05b61dd40b388248e7f067c49880b5141e08d43548a5b0dba053c0ce894d0a46063c54c85850b06281452782d713f20dda05ac14f033e24c40ce894d03322784291808d0e7a165436e85290a960dcc11c823d140a296c2c285c30cb2294426d845b00b602d43bb873f02d21ca408a454b8e7a16540cf89310332278404686a914b6170c528845b00b61d0438080bf0112))) (q (q (ReplayFast.packedGroup 6 0xb6c26d819f12261b7c04685a3031e0c74359861f105608f411a87df12da05c422d85c312c5021e0228523004600940968199033a066c097893905b6136c0cf89130dbe02342d1818f0cf214bc1a3808712e2146c18e86b3105620b43ef861f08b6118411a896312da170c0b84087804a0d1c011852f0cf20114291812d033206740cd812f12720b6c0cf89130dbe02340c780870a32258c2df85cb12da05c411e83191505021e046852300460094096812f006e0d1c2978679008a06640ce819b1272136c36f818f0e5a20bc31940378336067c0cc891308b611844b185bf12d900960118523006e04ac0cc808d004a15b443a8b8080d7046424a8e6f0e4d00de0cd808d0dee00960cf819b0046148c043812b122e1a94046806b0a36146401b89950b6a009401380b312e9009604685230046021c095819b033e245c012899f08c208f402286a505b6136c2d180ab02ca045c1b8872a8167066c435819f122e00a474689928157067c0cd891708c208f406081790ff61c72035c19f0336008c29180870256245c012899f0a62011435284db0dbe02342d1818f042900960cd80230a46021c0958531008a1a9426d86df011a063c05a802512ea01ac2a7872f033e066c48b86a505b6136c08c80290b0e264a035c0230a46021c095819b033e245c02286a505b61b7c046819908b611544ca89970b8625e42ef823508160d4c05580b2804b02342918023025602d40cf819b122e14c402286a505b6136c36f8199031e009422d8455132a265c2df803701b619cc03540db8256066c0cf8917031e1a9429880b5004a116c4ca85bf006e170c4be80270472168c05986b302ce209c3948116816b066c28d8519006e16fc4ca4025804e08e4012854f03fe0302059c19f0336245c2d1818f0a8e116c4ca85c30b7e25f401b861f105a1aca043c199033e2484291808d0336021c5838235045e05c44e485c313b2116c2f08523004606640cd840b015614bc4af851d008a1a9426d86df011a168c0c783870fbe20ac09e80b5006d02ae1c386710d7e3a62043c0230332066c4af851d033e248402285230d4a136c36f808d0b46063c0438601042a278a043c523004602340cc85430b46021c2fd860113c5021e0cc84f90336257c28e88750b460e1c3f98ecb027a1cfc01b40458046148c04685a3033e06640c7819b033a0114095851d025a248443a894313ca021c2c4858513ae075c4f184d90dc21c743fd89f90fbe0b3429785490cad021e0118523008a04ac0cc812d137e148c0118045025a06740cc812b1286067c49080270472279443a808d0b46066c0eb80870186015402c805b02e227642dc8e3e810f06640cf892103ae06744a1802704720b5c38c81790e521fec2fd89e30b0602ac4eb40458046148c04685a3033e066c0598045010e1a9448b811101b6118422f899f0b06264a06dc19f0336245c4ba80270472036c0604111833e066c48b8975004e0b5c0cc895f0b460594300899f0e3a1fec6ec81108217130c1de40db833e066c48b8975004e08e416b871902f21ca43fd85fb133e160c4c980ab89b20462043c023015618c4291808d0332066c097886501b6255c043860112d9021e0cc819d0336148c011812f1272067c4898027011a168c38e87f10ff620bc043810b081619e434240879bb20b5c08c40458a46008c059808d0b4601142c48129033e06640c7819b0d4a245c4af899f132614c4370823d08c21c7426c80290ff605e43b587df0182030c1e285190a2e021c00887d48253008c291808d0b46067c0cc819b033a04bc489893912da2584230871d09b200a43fd876b0785036e01185230332066c297852b08161d7c4b440b38332066c4c0812f12dd02ae0118555071a1bcc3374045833601142c289a0808b008c2918199033604bc2c2896e8047023402280230a46066c4ce819f123608f4355823512f616f42d9886f0ac500960b2816d145a045a011c199033601144b5819d1282067c48d899d0a4602cc01181650112022c4c389ad0bd602ac1b783171312036c32c84db022a066c0228023033225ac0cf891b0112261c04589ad0bd62674291840b004a05b41a283890e4902ae0cc819b0a460114059802312d6067c48d8089130e022c4d685eb08161b6c012816d02ca26741a2819d128215541c6818f0156053c32c81290c522c3441787290d92045c31884d50cde18644d7414f89b60b6c3c140ab833601140cc896b033e246c059899d068a06744a0886f011a063c013802912ee269c2c486590dbe0b6c0a74025808a02cc1c38024804702cc02283870046009633886cb0d7d008e0cd8045133a06744a0819f123602ac0138025004625dc37a875302ae0c6418b897b035a26240d98b3682af06740cd8045128202cc0cf891b0156009c4bb8029134e162432c82db0dbe26740cc896b068a21bc046818f029f2c3473b814f0b323a320a7c19d033601144a08977134e162432c82db09b60e1c35f860b0cbd02ae05980ab033601144ce819912d60d140cf891b011a15541c6818f018205e40a7816b0cb219bc09481571cbe262454f831706ed05ae0cd819f008a246c05580c102f202cc4ce819912d60d140ce8941011a0e340c7837f0dbe0b6c5bb837701d203b418c898f12f60afc2db85c70369053e0cd819f008a246c05580c10e2a) (ReplayFast.packedGroup 6 0x6ea4bec13501e6096a111c44b044617cc58747d99492100c3ec497b8b4216f2191c59f064525e620189ba92ef0bec6944975898617fa071c19d070e066c1c68555094e038a4b8c2f104b525be00e86f892db0a4c418496b802230824b4c29314851f6621887d88847108c1cb453f8df61da429f496783a6395a3d9c5650f6524d649a8e5292c312a44afc445077d2576220839692b7100c553495787821f8a3bbc44b18d90c6e18d87768e6f1cdc12d495586fa08321b9c37307511fbe27e87ee929b13f437c87ef8f7e1ea43f749458a160fe2096c3c90ace04b24a1c4911051038e14580e29283007c3ea49218806248249ec12d079124e62ff844b04462c3c3ed8a2700720eea498c13501ea096a492c7350269248629687e30f3e246e1e08a1e922f1f8c00b83d317e5219611385f0906b0d74113482d82ca39aa3fdc1710ff520a637c88258f7e1e5c385481b8ace356a40ac4a91d69204e00d86f8901b103c3fe4809879e12dc1de47fd83f21f4a1e8c4b707a11fee5ab844716691fce27e8de68fe3100c3d147cf86b206223e6c5671b051f1673b80248f67159c6d347b18aca367a3d6c5671a491e8e27e8e330f23124472a478f8ace36623c1c5691b151dee20787d48ef330740088d1c82230934088476d9ab21c4e0fc8c2881271c4c0494737826a1cdc3b945278dea149a3b5c3fd14411d9e1c08cc88db31a7c319461789e61b6430b47618526096a3afc2fb1cd11d7624887d48ea32eb450145238922148a3a7c03f007a0f040e98a3c8e870ae40e747419d56192a39fc769103d1cf6248873b89fa0c72397c4fd0e611cae1b181888e4f0fec1fb84f307fa2a0238cc7bb08f51c5e73f8396876f1d4c3ca87a70f9a394a096c21303ce07340e7812d076d1c563ca8e030e1729ac1d346f7803e37b2379c15901c116f602585bd072e1ba621d83f68d97100c52246c98496094403f46b58c0e17b2359c5df07751abe28883fa8d5701ec40a80808d530a2c352c33501c11a8e0cd819f00f51a160a681328cb30cac145465789fa38d2324c4fb1c8d18ce0d885fb8b621d3c3a845dd9bfa11f22e3ca4104b117161b2864c8b7b10641cb45bb83ce073a2dbc3cd007d16ce1aa85b287a30f441de45b59cc60e5a2d9c35703a1165636786928b270d8c2fa454f80fa0ce403f454d86c606322a5c19d0336037a2a4c24301a50ede1db85928a8f12cc2a2c3cf0779150e362864c8a8313f43f1847f07822d8a20dc4df083514fe13785208a5b13f41f245278ea61dcc290c521035d148e137801308fa18843da8df51bc606c42d58a028a43074c56582568a3b0abc13044f9855a098227bc57d0c9d135600686f8899f0f341dd449598d21244633445b879e12e41de44358df21efc3bf443384de2a32215c3cf072d106e27280e48827012c21e841907ed102e2188212831f14140c78e5907f50fae2428499087e0e5a1b8c37104ad0f261e983bc878b13f46f743c38f520f921c4c01f0df10e06137842a86eb13ec526840306e729fc3c84371851a193a1b7c25b0d060a34362865286d71444011436984de0d1e17d84ff1c0d0d1630382268687111410943418df21efc5b84323888a2cd41fb431d8f7611fa035c4d500d50c5e0cb84f685f30d545c142f580921ba20bbc1db02ed0b5e2b98a6c85a7008c38542a986520f2214cc1a11cb5018e0048062804b136c01242658a522e9a10ac59b083507fe2b884a5076507f60028b1683b3136c5ba41d78b2e1e3a0d9c5971019063e2d08a4a827b14a409e417986be3a2a0b8c04f1c1905ae2b78b8882cf0d9c36b415786ce06320a7ca8f16a104b62718a3e825313cc2548488822311a406840db86761b0205ac37d07160aea059c21d03a102ae15c81d0811b0ac4130408789ae1972022c23f044d00de0ca82d31d11009616d865c804706640cd808d0b46148c0118025025a04bc043840b015600dc29f85430a5a25940228971063a1acc41489910336067c0cc89130bbe0a644b640458332066c2918023004a04bc096808d10ca067c48980450b3217142b189630b8e05c4041805d15a901161c38044815706640cd812d025e21941c3867105ea011634b86be806f06640cd8523010e102c0228023004a04b40ce812f1272136c0cf89130dbe02342d1818f01560da41a1895b016600dc4b886b310561f7c23085e112d900de04680450dbe148c0118025025a04bc0cc819d033624e426d80ab06d202cc06d876706da067c48985a3031e00dc3a189910222258c09480b502e104a602e81fc822300dc2d1819903360442059c199033621941c3851b0a32145c4b8896312ce16d42e282650d7d02ae0cc819b0a4601140118025025a0674097893909b6067c48986df011a168c05587fd016605c418c823501b6151c28d851912e2258c088c5bf0bf625b206dc82d0b4606640c7819b0a9e1acc01b89708167066c0cf81991226063c059854f08b611844b185c312d902ce0cc819b01b502ae0228523004600940968199033a066c097893905b6067c48986df011a063c05981710156036e28d851912e2172c4b140ab8a46066c0cc8023004a04bc0c780450dbe04b40cf8913033a24e416d80b302e2136c04685a3015625c405ac5c1042a25b2059c319046a187a055c0450a46008c012812d033206740cd812f1272)) (q (ReplayFast.packedGroup 6 0x3431881690fc60f4c60142f3802607f60fe87e30fde0f4c37c8017180d07f627e82fb0fde1ce43b4897d0df1072607181c903fa00341ce821906e20bcc1b8856709fa1dfc23f84a909160f2407b828917d10bce3dc878d09fa0bca1b8c56709fa0dc21cec0e303fa13f431887910f721e340b482f2868f15ac2b28d4a85e70f9c2188213145105a63c887bf0ed20bec3b08168843336bc00884fd05f608641cf852d0f4a1cd43b88e01026a27b412d4219945a0d1c32b827104ce100c14989fc83fb072427e836b0432159c1ce848b01ee07f4133896d0512346210cc4951b5d072627e801305e607242b38661073a122c07b81fd04ce25b426e8bf7002e1f7410c843489bb0f241e984a90b221a0c3bf439d8ace150c39d801f002e3a545fb42f380260daa0e4c013073a123c246849517562ea46bc801f052625a44b684350dea0bdc1798269095212ac3a98759079230440ea87f7039208ac34c83c4892b13f417d89691262100674a8bf2873b13f423f873b0f721efc00f87330ed2288c6bc416989fa0bec24887910f46384c51683471cd61ed41ce86dd0c1e09c40c8816901da13742bc840086e3150c24581fd8ace07f210cc4a90ee60dc20fec2fb0e7d038e10c80e303f90b4e00b882883fb07f4169856b1a3d0b4e0fe8d1f0342389a0fec1fd0a7e1e3c0fe81a31c4d07f600981fd0ace366424889cd05a507f600981fd104a122c2488d9901ee099c4b68d5483fb004c0fe42d3870235520fec3891aa9038e07184451c4a15ec1dd40e38b42049c2b18b551012038c2c081fd09161b3c22286b505a507f62d087fb000a068424a8445064600440fe8acc8b0316843fd880916aa004c24a848b01ee27c413386b7002616844b68c6d168e356400d85bd0e26376a24ac825102616846368af5003e16f44fa8c1281c700140d0825308ee0e64071832285a71984367864d051a299c254856704a603dc4f88267066e0b7412b8e4305a626743b94219892a08646ce444783da1c7a10cc12708ee167c22381b7000a0862223c4450426111c2488dae888f11dc093859f088e19fc3df8c8d0b02301a33fc4451c1e11f22c0c00d1025125633f856b0ace12544f98a3f101228ac2488b91072d12562b3856b0aba111424a83bb077e16042548a268cff0bec27f875f148629242a1c66105f613fc5b883470f721efc13388190ed237c412d869f051a150c33f4a4989161cfa521ca3d147e12446cc4a3f85f62dc441687bf0ed2096c1468b0f190528f617d8a3d092235a4149827104b612a43b983c90fba303251ec2fb09fe2dc441687bf0ed2096c1498d6918e6112c2ff8213077612a45f783c1001a2cca4f9c2fb13e612446b48a3d1a7d27ce17d8b71147e1efc22585ff0ed20eec254825b0782284c1498d0e8ebf0bec27f812708ee167c2b182530622144446b4495842611dc093844705f613fc51f849502ca1d7c09a84a90e6627cc3b78760948300345f24a3f85f62dc441687bf0ed2096c1498c6306d231e251ec01312d1111e02784470d5d28d60068be8892b124423b8495002628d251cc04b1c8920b617d84ff1059278e10983d303ce278a39fc0f713e2099c34f82590e7e1a0251ac2fb09fe24c45e44a3383462e5a4f9c491079227cc5f94a2f888e31f2516c4ff05f62dc43df876904b603d47354a29801a301a513cacb04e1288e17d897c943f1adc7304a0f83621a7c5074a1380262da2507c1f50ba925162d089449413005c3914a0589be193a4fecc2f1a2a05ac6bb49fb9a5216b460349f9886a36723ddc7bb170927de00986f893eb004437c49f3801a24c24f8c6610c4927b607a8b8493d70a5c6ff463d8c7a096a4f4c4fd1b39279635b85cc93c707345a1804092cf0934069468392ce1ed231ec63d0d05278616f82bc925f00345f345dd895a12442ee892e8e4712b414b85d31d6a1c8c3b880fb025e28a24efc297095a09c24eec01b137514fe00984910a7e20924edc6b70c5927662488dac93af15dc6aa49d38a1e008a4e8c015129925b600f896c8fbb00343ee49cf880a29124e6c7691049272e00f801b18ed272624889b092d3007c4b449c385f613fc49849c185f636aa498c01714a6174c75a87330ee224c24d8c9b11d2d26fe20283a0937713ec3f4c6f91d6a1ea43f4469987fe1a62385c4910e15200e40184b092af1624328436989220da21b5c95706d526de254826706e10dae2488b630f210c361bf8387061a0daa4dac4fd1ad926ce1e08b7e936313ec2188a08935f07545eb49ad9d4e196a4d3c5771b09269665f82971ab91f663cb87a90fb126862bb8cde933f111c1df499d89e62b72410c01b02ca20842e9499b879e19a42c5498b803e0a4c4c549998d3e1a02492c4ff05f61f6e00d8165124a174a36cc2670db1088e22587db0446161c1dd48218e4603ea3fac6530bca0efa2fec4ad1d6916be25685dd145116b654787f48433111435740f78cc218aa01bc29304b60bec00f829304b6095c17982f704ce06f40df81d303ea07242d685af0b6208c435888211d9617f401b80f70431265e2bb8d9a932b00443bd49938cc2192a4c7c50107c9262e17d8a4281b719840df80db0c4d262600f86ca8feb2bdc58d81db0fea073c0de823f06ba2e2c1894987803229124c1c44b0425260622382128063298c0ee81bd0062) (ReplayFast.packedGroup 6 0x12446ab84b30ab6039a291c4df092910060d18333168e157c1de84dd1aa6148c0d181a10abe2d1c19983bd09ba354c25481a50a820a2c1c28d5b1d021644271866f097a10046ab45418abe0b9417485908a47148c0d081a5034635446858d5b04de157c00285610086074c37e81f105160cd419b80e109161c141fe80810baa30a42078d588a47048c24ac1a30666125226eca7107650cce1e583330aa21814176c55f05d90cce0d1833307fa356c0d1855f079639fc25e83b10952355c2008d528667068c6ad84dd0cce0f2c1dd846308ce068c0d28d510342342c6ad826f0abe158445988e705160ccc19b85d1113623ac2d38d5889bb068c0d08d0b034a3544137855f0c0a162c2c683c107aa0f640e98d5312661ab225fc3cb150a162a24acb47072d104e0d1855f0766354c5a38005077a0eec25484131aae10046ad8495064610fc6aa84031ab218044cd8396892b068c2af83b31aa60eec0d08d0b00262d1c0028323087e1ddc6aa8a45003632fc22d839688270eec1de81a30342342c2af83b31aa6004c5a381a51aa2001425f84bd058232fc4d28323118622f43bb8d5507362a9a200c1a3034a35440d08d0b04de004c2af85610922148c412878b0c42356437d83fd141d0e7e0d18006873b084c5ed437182b21aaa18bc6e1062d063e2d0818e82ef0e2c0bb42a98dba0aa21a3c5671be10d0e2b389f085ef01444a242f38b3e104a169c26712d9053e149801f12da053c450429b82b2037a10cc5990ada2d520fec5a1088a1b3c19185f506fe0e4411341e789e61f6a0a7c267021e039201bc04f000e158414d400181d211dc0008037029e004c00681c903fa08640f341c9825a07220fecbe7158600c20a7c037000203a423b814f03fa159c0e48a090433068c256829704e2283460341fd829e00dc49e8a0903cf300c29f8169955a2f6c018c56b0061053e01b800101d211dc0a7856702d207246028017129a366a0e4c3c907a6079c2c884e3098905a60a78001006e03e41a18a3302d224946d8414f8002053c40989d91049053e01b800101d2094c0e48219002e30140a781fd18d614fc65442199b5a1cf46cd41fd84260f4c0f381cd0b7602741ae8b99057d07260008037068628cc6548bcb09220b4a0b4ccab13862f2a07cc1a30b4206da01bc001006e05a400980f9095a0a5c13885771abe1f0468540f9801a004c00880f882d300dc0008169095a0a5c41081c903fa355421a8777002e084c5f541fd839212b414b882103fa16840db80050ff62bc419141fd839212b414b882104e228bc1098723002e2fda0b4c25301d20b046ae8567003e07f46cd81690df2122c4b689690f52099c17d87f31b62276c6d441fd8526049c07481fd1b6216840db87fb030e322c0b2887283fb0a4c27f82fb04e21f6c254899f191503ce6ee87f6806f00040798491006e0044009800d01f212b414b847d0f7e1da412b82670aee342c2238bea81f3349c2b581a1180a31041e981ed000e06ec0348040806f03cc24880370002150407c89d702d235aa07cc4910b4203e425682970f1620841fe8b57039231b20b4c01f0e76366a07cc0f91aba124400f8d2702d228e462040f981f235720b4c9f5104903e624889cd070103ce000816901e6003407c8dad0aee10046b440f9801a004407c81fd034215dc76d8c2e83fb0d0c5f241c9803e1c8a0b4c01301e736b40b480f30e4505a62568297104228246018981191103ce00f81c91ad1038e00f894c806f000407980110026003401b849101c636c42bb8d5e81c713fc17d882d16e227ac3df876904b60a4c63d8d17186224745fa403781e6004c0088001043200dc07180f99a9a28e462840f3800203e4079849106d605a40d0856b0ac6167c51e8d9c82d325dc2d78d2681f3000407983690bba36c2079c0011b5a038e256829704e236ba01bcdcd13be373a000c0370002068c5068168806f00040d1816901c603cc009800d1c9a24f407c8abf17ca00dc01840f3800205a407180f3002e2532079c1a31c9a24f407980f98fe23002079c921181d00060b480e301e6004c00680010ace198407c81fd08061fcc32b87a509161dc470080f7136e1dfa0fec1fd0f82344a0fec7891d2a2f6207cc567052607f427e829301f21adc3e08d2283fb100c3f986570f4a122c3b88a0b01ed03e62b389f11be2122c1338b22800303cc006801302d2038c00084010fe2342c0d88d588003003400980010ad6159401b87f11a4500de2b58e9517c90006149800d0026004400080370fe21e443db87bf0e421da412b826701f2348c5438c0081f316645978c1d17b60f241e984a901f603e40b2810f00f2319201bc01303fa369c20187f30cae1e843cf87a5091e1c843ab87e70ee200dc69241fd8b322cbc69240f382d2038c07480f30ace07f44048541091627c435b8921002e007c4e58b5317e2257410941fd8cc2159c12984350e7612a4245864b0c9e03dc36882dd057503ce0b480e301e60dac0e486f90f521fcc6928da70363068472640f389fa07f4248879104de1cec3dc87b50f7e381c3de87331bea378c3a3876905ee06bc0d88a030c2a095c16c8233080a03cc3ba813083fb25340e4c01f122d05a607181c905e607f400681690ace0dc44fd41698392038c0fe800d05e605a46d787f1068e27ea0b4c0e303fa))))) (q (q (q (ReplayFast.packedGroup 6 0xac279833303462d1c0d08d0b0abe00142b0848b094a127c2518d531aae004c54083fd01ba356435b85cd024235542028c29072e143c23a815900f904862bc872681bb068c5a38403081e35544bd8c2880570ccc0d18b470342342c2af80050ac204841fc8d550056054c2458269094a127c2518d531aae13ec6af80dd04ce189c35b8d5908061d4447484a90c72357473f874081bb068c002856102420fe46aa82690666054c24f8d5709f6357c0d28d510342342c2528d53002600ac2af82150c4e1a6c06e82f107c21f4210ac1a3000a158409083f91aaa09a41998153093e355c27d8d5f094a354c31186b7042a22ca1f0c1a30342342c2af80050ac207d404085d50ed909a609088e502a6122c0d180050ac20fe46aa83330342342c252849f1aa6355c009840308fe35643da8de3074e0f04015855f0bcd054e01581a3000a158409083f91aaa0ccc2af81a5076a18943158d53066e054c20284031852356435b82690f0e156c1ac830a84d3068c002856102420fe46aa84871aae0ccc2af802b0c4a0ed46a981530806356435b8d5f09f606941f08d5082a7068c0d08d0b0242157c1da8d53002600ac199862b04ce189434f84871aae00142b083f91aaa239427d84fd1abe337c35b8d590c6607d40fc8e15185100ae0908333034606946a881a11a16157c01583c102a60ed46a9826904ce186c28d88e511d6394c24a87548a3709a4199861b034604842af8153076a354c01580050ac20fe42c08d5484d3068c0a984871aae04842af83b51aa600142b083f91aaa0ccc0d28d510c5a09a420284031852356435b8d5f09f61df41f0ccdf06220f82134c1a302a6121c6ab8121000a15841fc8d5511ca13ec27e8d5f035a337a0a9c1a3000a158409083f91aaa0ccc30581a51aa20684685848b0c3218742c188e511d622cc24a851b04d209ac46784a5093e354c6ab875109f613f43588cdf104e20ac394869102a621b406c813710b202dc43c45838666186401581a3000a158409083f91aaa157c2528d530b03100c6ac85830b9900ae0d18333005601bc6ab457988ce0e5a015c3bd095200ac2d7847c842b100c6ac41ad8666068c0d08d0b0c361adc3be8d59185207e414c402b8f6a378c20981a3000a158409083f91aaa00ac27d8d5f0342342c2af83b11aa6004c199848b0c3229343498d590d661732015c1a3077a12a40d08d0b0242157c1d88d53002600142b083f91aaa0ccc305848111ca237c3da839b080a100c6fa88f11852356430c85d511fe07d40d682a903a621bc0398041109200ac5f5412183462d1c1fe85790912355c10a85dd02421c5a1f0c2fb11ad048619986690abe0f840848a1b023f047c09085438b2212862c5824f1d010f863108333034606946a8855f051a095c3b9879507c218ac16e82bd023a0d7c08343e18666068c0d08d0b09161284333435b8cd613c4196c109020e09c61af82bc842b0ccc2bc8993065a068c2bc84891aae0ff45a380050ac21b1410a835b1aaa1b3c6af827109f620743d387e507c109c627d867a842b16540d181a51aa215e42448d570666182c00286630c9e0a341b086210d9e357c10a88b704e2150c47c833719be0aec185814b01d203f4376885c842b15e419986630c9e068c0d28d510b2a0a3431082570d9e357c362860f0b0208540fb46218666157c13384a30c55085619687730ede1e5440c867b034615e42448d5707fa0684685800508f213ec50182151aa9183e2bc83330cc6193c14686c5065a068c0d28d5104b61dbc40c86cf0cfa357a10ac2151aa5165619681a30af212246ab8333168e23ec47f847911ea39fc1fdc4a3072d0d6e7318eaa865b15e419981a3168e06946a8855f000a158434f832d05e2125434d8d5f0b020bec33a8cdf1202052c0b389ef0cc61c5a196c69f034615e42448d5706662d1c0028561065a235434d88d708f2357c27d84ff0ce6234c6aa8cdf11ba398c1fd814b02ce3aac2ef84e701710cb634f81a3065a357c307869f03460cb46af85610d260d6c2bc83330abe06942ca8621057a0b8e16e82e30c4d1886199855f021218840d18b4709e21c5a2cac69f03460cb46af85610b29199e5018d528c432a6c313460f8ac21a4c0d185790912355c36785dd834632fc0d28d511aba0b044d285dc865b068c2bc84891aae06946a880050ce20c441968145065e0c2c1ad83550ca604346ae89a5197e177625688c4865b069433881a306662d1c2af856106b20c2c195832d0c5a189c27485dd1ab2173c23683968bbb122c0d185790bba354c1d583bc8bbb068c2bc84891aae2d1c0d08d0b000a158400983750b6a35522dec30b06b205122c0c1a3034a354400282f105f6052466f4579834615e4199858103fe354a2c0c1a307fa15e42c08d570952068468587510b5f122c209458180de0cca2bcc1a3168e2b622adc00502b2051224ac2f10346158434f86770d36357a200cad907690cce200833309c21252291c49114250cce2918401066615e407380e509de156a2bcc523034612146ab81a5034215e414582dd05d20b9c2a181090c9e32fc2568d5c8af3100419981a3168e0cd407084ef072d150e0d181a51aa20b7417482e7118a042432789a48a471004273849488030ef42008333034606946a881a11a16356c1378b470abe13746a98523116a) (q (ReplayFast.packedGroup 6 0x8c279855716c22d9457a840510260f0a351c011001e05bc59d4683833e066c310868309362b52341c38706fe0c2c5ae8621004613cc2ab819f03322d845bc8b2700220bec3ed86ad15e919ee0cf819b093519ce00286a28c1f06640cd80510da205122f9c1990336141c02881448aaf0224588447b833e0674307425d8332066c33d408983320674082808900461a0c12e8b5c87af0f5c2ab425d84ba152a044c19f03320224356847a8af7002437c447b8d6a19cc0ce81990d6a04141c8837f152a089c04481a506fe167c22285f3077617d42bd8b5f0dad022635a8a9509e606640cd839106fe06741f787030a1e14347598eb9009a01241588107044e12a43748a75091611ec2bb8b9d16122b940448e110f490226279808888f70e441bf8227169e2bc4568847b0f721e34044c3e507ce10c404446e9972a15dc5a646dd8916280a0d7c013035d1b46283850b0ccd1ad63418b5c80e3067c0cd86a300e201f2331c38706fe141401183090d62198a359c04d0cc51ab60278ba08d071a0c35981990336067435680e081070fbc04146b384a60e1c1bf8023061206640cd814504a60e341bf8023070e0c2c002859d0ac628342b5828b0a951ac61c3837f00a20c22356c483020d1aae0cd819d093a038234cc00b03aa377a348c30d16be0e92343ceb50dea13cc3b9897100451a0e5b5819b033a03842a5848b04ce06640ce8105020e0a34254894e8cff0f1c7324667861a06640cd838706fe199c185867d80a2050a339c199033a19ca1c7ca8b0342389c1f785630376199c0ee838e8113067c0cc80890cfa19fc02f891f0122249a33fc19f0332066c48a8091122519f60cc819b00ba022c02d8958811319f402d80888cfb067c0cd892900be24621c7c38d06fe0e3c25e82bb0fe919ee02681448ce70ac408240898332066c4c2808912c90fbe1f786730c4219de0d08e2e8c430e1c1bf86208ce70fbc54583ef070e0e443398663009208442cb8b2e8ce70fbc0d08e2f0ccf0e1c1bf830b0a1a008a1d2c38706fe0e92331c19903360e1c1bf817514ed1886187851300450fbe1f78391070e082c106819f0336188403e8005009239242e4464f83e6163a310c391070e1594106460f807e3a3401e45c98a260bd21f7c399070e0e44106820b084a2d821d2c30913a503ce00c80f2873315641cc807108520e441c3820b034208442e4837f000e18bc1f7802316be0c3a038c3a500e2391217ac0230aaa06641c3855906fe0bd22dcc555033606742a580e10512129a1d2c071074a0ff41c38391041a107c2e485c30c1d0e961cc855907ba10a4038839f07490bd617a830e874b15641cc83dd0852109c2e185c90b7208241fe837f0c9e01142f88431166e0e341c8862103e6004c1f1879f1bc62bbc1d2464f8ab20e641ee842900e218e60cf81990896029a310c1f50c41183e0fa8b3d0c420e7c30746238612008a310c19f033a1d3a307cab7167a0e341c881f3169a2bbc70445e78ad216422eec0b303a20d8c18945d5880a0dca2dac2af016516be27484848b4f0cc4187459583ba1c7a05ec56b0179160e024804b0a2516061af8109030d15e608481888ab7193c36b451b84ba2b6a24ac1a503460aea240c855000d105e123820a882721d400342d780ea0582098c4fd02610a0e23a82d684fb09f41414401803a1bd21fdc24715fd0f861ca85f48567012c351839685430a8413982608443088415943b582c2037a1d9c3b319ba336c27d8cd88767350c28084ff1a790d6e1ad8d7519ca14046b3435b86b613fc27d8ce286b726d4675433389c20eea196c18901490bce04d818685af0944068428385ae39f208ec35d048a0c4a06ec4df0b6900ae1418e7f03460bcc6a982830056047424581a11a1600142b084a90906355c3a880dd07fa1ba428642f3823a12941994283823a0ccc0d18b4707f509a6542858e823b068c5a3811d072e0f2c20941ad88d20eea0c7c4010765054e233858a824323ac14c85a711cd047608e84b3090904760c78121005613cc19981a30342342c2af8d57023a12a4270848103fe1ed46a98df5002637ac0d7411d8346355c199855f02a60a0c0c78625005606940d6864b0c9e1a1c1b08511057604740708139020d06b60d181a50bba0474196418f8666068c0d284e30cc60d6c242818e82a7202c31541218666099c09086210946202a090c1ad03462d1c002856102421b8c59c83f6824306b40d181a11a16054c6a9801300562d1c00285610242141c6ab83970826122c21e8726824306b40d181531aa604846af81a51aa2099c0158333168e157c66f831105f62334134862d01ce234c0fb839b072e105c4674269893e14420d6c12100560ccc0d6849f0a1906b60d181211aaa068468581531aa6099c01584f30a261df461484050359085620283e4831f17746ab41538346099c1998b470abe07fc252862b076a13b437141218346099c1998b470abe037431580e509e204846a983b30dc60ed2090c1a30666157c13380dd0c5a18ac07284f10d72039c5a380050242058410a8d55031e355c0a98396842b068c0d08d0b0666157c13380dd0c5a1adc6ac802b09e6100c0d6c3e50f3e378c72983c10825054e015847705e6143a090c39903460ccc2af826701ba18b435b8d590c5600ac285877d1aaa10b420181ac81bb) (ReplayFast.packedGroup 6 0x6760118b7c8337008c5b6419980462aea0bac023075d05c6011870c828f008c373414380461b9209dc0230dc50496011812481f7008c75540eb80460e5a049c02306250226248837280e3124471a4057897a014601183eb077d011e1588e1e8047011c0cd819f00a21074011804907de01ea028c0eb00a2015c0118071009a022437c87a901260ff43ce40eb808e024c0ce819b01f60382028c057004601c4026808900a2011c35586f90f7e06740cd80e101260eac2458b8f14ca11f2038c071004606640cd80ea81f70eac1dd40eb89e60512049c0fb0112011c0cf819d027601c40b8814315aa13cc04983ef0cce06640cd8023028e015c2ab8b65155a13ec0588b7901d60c1c07780ed0d0e2d720a1c0470d562daa075c19f033a1b440a180ea82e303ec57a4093804601440494089808e067c0ce808881f718e40114093804606640cd814480e301c402384a9129501c60388047033e05c40ce813b05ee015c75a80230be62daa044c13b05ed01c6044802300ae067c0cc819b00e201340ba80930df21ea405384311d6a0f9c5c74093804601340238557033e06640ce8017014e10c409d8ab915ae2ada038c093008e067c0ce813b00e1022604480938d56011a044c19d008e067c09d850d00460974038c2f714ea122c5b580570e31008e038838706fe188c01180470112252c51d867e80e3024c038859f0c41024e02381a51c79008e011859d012601c60d28e3b008d008e1c3837f00e20c3c0114071812603ec038851282a313ec1f240fb8ad2011a049c0470ad2011c35580fb01260c34713800502e207f207dc1510749024e0d185630b3e068c7138620810738dc07d405780ae024c023819b033e10740418425033a03841d68391070e083473d86210ce6389a0a8c047097a252a049c057033e066c023841d07de39ec714862080af011c02b8093001e00241eb8aa88127015c0238acd00160f5c550405795aa054454580470d5606842b4805701261a4202bc00915722ac42ab80890aaa0e341bf82bf098a2b0c256829700ad024e0238575034218bc1c74057833e066c4c68057125901c62cf81b4808f024c0388047034a183a049c04701262d841cc85550ab20acc0cc819b008e01c402881e71d660bd40498b6107320e1c2ac842f036e159435f83b58c02173a17ac047012615642d0859b07da0bd421741e7808e183c038c0470126079c20f859b1c7e01c40238093070e0dfc0d2830907760fa4011439f834a06da038c0470126079c20f807102e22d841fe83c107a60bdc50b41e7808e024c5b083990aaa1564159842e80e3024c5b08399002600440068acd017a2a82023c559012610a40cf819b16c20e6473d85c903ce109c0238013001a06c4554404783ce1564049842916c201c402382f7033a066c3b580e085ef160c2ab41e78ab2024c2148b6100e201241cc8673084e17242cc847a8287017c48740eb833e066c0ce86d112760174486409396c203ac0098011001a024c0418acd15420fbc05e4083833e066c041409381d600440cf819b0126126c0a140938126198c0758011002619ec2dc8acc81d7155c1c3839101d60e7c02a83f503ce0594333820b042215bc0d08b5f0125079e1fa839f012603ac17b81e70cc6205c0d2848b0aae006c3bd8e4d1661079e04980eb05ee155c1fa801b073e01542d0819b033a079c4b0850509e6008c1da86b08a0b0dfc1c3838d07223ad454843f5812603ac17b83f502e22bb21fac39f00aa024c07582f70aae066c0ce86b5009e0fd457e800115f20ed60708555070e0674253827f07690fd62d08505088a0fd235ac0eb012616840f3439f95aa19ec075c0eb073d1ace5108af281d7155c1f786670d661b44075819b033a1c6c3ea45c784ce171a333c6b50ccd1b460cd819d127e067c0ce894700b2244235ac19f0332066c35a896300b2248a35ac19f0332066c02f805d12251ace2028b648d5b10143ea46a38ada287a2c1c01700362a920a1c0130285024e04986ad01260e7e0cf819b01062b52049c093073e18821e1c5010fb50e7e1e1805501260e7c5b28b61080a00442c184f30d4618e602686388d47024c5b28b61080a0f943d480110aae204c57a45838b06121c57a848b0aae006c3ea439f96ca2de45b584fb073d024e04980510b3e079e22283f68127024c0278b5881272c9c5b080110126155c1c3837f061e2bd40f380228ccf067c0cc819b138a256402d891e8b070e1c1bf802304ba0c3a0a1ca8b1599024e1e182f1004613cc33380930b06050c2f9839e8d07382c3cf439f833606745b08ad516ca10141f2879f1bc62a2c07086dd166d050e1e182f10cce008c04985831c3e0a3473e826709e6155c2898b61009e2c9c56a8af50022006c40988210cfa1e5c254848509162a2c59b8ddb00be280a049c39f0332066c17881430046144c049859f07ed024e2ab819903360bc41e18143168e007c5458b3716c2004c73e80230a2619ec13384f3086211245938ad515ea059433e86ef1bb60164049467d803605945514667804606640cd85110cfa14322a5c4310e610f0e33386a3070e0dfc1858023071a06640cd86830286183c359858307de152c1458ad50786004400480bd15651ab633d8ad48d47199c1c3837f0616008c0cc819b0d06050c30786b30b060fbc56a86a30787))) (q (q (ReplayFast.packedGroup 6 0x2dda2d4c88f0b52220a02fc05d00be21a202ec05d00b216aa02ec83d00ba21b238ec56102721c722d5c05f108d16962af858e874b16ac2d2405f874a017c42040338066211a01ac1a30342093401a81f28e3b04dc34d45a5913a169444f4701919e11ac466466f847e091c2d0846504d1099630285510abe158433782ed0b1a099423282410be10bbe30285510abe068c2b081a105de0bb42c684650c6617c205fc7010eca264405f8437080e1c7238dc2911d390f7e1ef851912a1030601080c08a53110c0028561015211d42f840c98886001410f80c901510996302855f034606842c6858b07b207ca033c2650a52019a38cc005014a11a405647178abe158423184670b99090e12182268e2713bc07546ef8dde03c4426470d8abe164423889a88c6b237431a88da8e0b0b9432c4703834606941ab865106111bee149802a8d23068c0d286fa827f069409f86908dfb200c39645ab8b5216ac4824659834a068432c450f87ee143a348c32f061100ce475889b006621b2334c6e10dbe240a1dac60107690d961b283570d290ad615a8c74876b1adc2cc856d0b9a18943348691076a1bf409d858e8dfb19a435b85990ada173414b8b448df70d5415e46ef82c612a407880f510a51ba629e84568bf326442fc43b58b3215b435b83b4856b31746378c53000231c208acdfb02290a960d282b10fea158a13cc2b5054a024a13ac27504f2024a373c5b707791b9620180708dc7046c01f46dd814e1cac05446d1801621c21d4c70f1bc601941d4814d1cb9018e0fc840700c51ad631f86b48d9b026457d42e9866e0ba22dfc5bf084d13461cd851f00d5115e22b851f09a11afe6908d250922347235ac34d0d9914d636d85350c7e3a7a358c6bf0d2e1b0230dc68d0d810ba6174861b05151aae15685b28d531384271860c8d4f11b407546918ada276a0ccc19915911a1e00e8bc0849f19842ae80b90b22093c0f945b384c216cc70f467397a2006c5e045b3865616cc0598672831f15a40c7467b84ee0bfa33ac40317360f920ccc27b03320982339cb8b012519b62328473014d18e61e383d317f5064e2b486388263064c0c881308cd71e5c385454988d21522333ca2b01d518ee13f8260848b167471285f5048a20d230ac661094d05a6006801302d116d60f481ba8a3b13fc2808d9486ef058c254810c855f0a8428e82af0b6a387c2e481d0846708cc18f8376806708d42948032862715a41e489ff0426137c18980ea84af1244009852304de0e9c41287930ed21d6c12b863b0c2906661aa81bf037a0b7c0cc44e989d22812331c405126919461bc8385044d0c1633584a3060918e64a5897f078e0c322a4c09d0a9118ce12081f306f6089a317c2dd057a0de414546238ea606ba310c6a901c9184e20781f90c65125e0a28497029118461c2838b0515183e24f8af289f32c0c07042b382360acc27c42118012174a03bc367031100ce03b8059006506c610881b104151146367859d0bdd10e6228843882af026c0ab45f386061a741b08e1e8bbb0d2c29d817e8bb30d9436b44d38b9a39e42e841ab852a20c2060cb7b03560302011c02314f9121624f848489a313441cd8e7085ab134c16a45d788f214ac353449786b2063207ec0fd03110bbe27882ef0cdd10e629984388853190c49b40c188c203021d6c46301d6175c1f48429075a125c2e785990a19175e2318e848b930cac1ab80928b831dc470083f104b211fc309868085672e2c1568277056604122a3ca2b0a8e03aa2dcc00d00222ec22dbc4ed08ca03aa134c55f04d116862b086050be1167e30285ec8b37119c2c7458988ea17b22c1ca2b0cda03aa1d5c89b075623aa12ac8c71172095446b458185f6301a078c0f1118a03b443e40f181de03c4439457589ca18140754559834606944f042d58c220b5432d45578ac217d21a2c3450bd9053e215814f0779155624c8484829f12a40d28d850342349c015855f08fa154410384b905ee333c6c88013029d141626f84b515e6062226ec241044d126e27384e1090911f61dd847b887e03aa227c1a3034a041c575810c88570f3c212c3cb01d5048e09180e08847091c740441f8b02062a1f5c1a107d510760098a4c87f336041378da687eb0bac002808100fa091c01a8e8087df157c2c543ed867606842e083eb849608321efc44f07be10da1ebc3d302150f5641a88ac879b27a46d243af99e213ec67943ab8342233c47686751b56310c0fc8d28874b016402d889a873315842f843978042045a1c8cc3d071f365c2028d8c871b0d64555438785b21972060c23d0181063e24e818e80d328942fa404f80d200f2025c04f009630521bfc181020d0dce15c84c3077e0ef40e881cf0b1217ac32841e38236041a0efc1df03c6024a191c59d0bb10c4e23183d507610c361d8846305ed0bce2898488817b068405e81ed0bae01061e98040835b026c23482f303160df41af80d3035a28c217ccd470aee34420d6c469035a034a06ec0dd07f201d407041ad823612e407583cd035a16da0c7c18f090909f623284711c49008e011827c831f008c0c742f78046137208ec0230239037601180dc85eb008c53842b38046177214bc023084500c6011803084bb008c4ae4203804610aa100c023064507f60118e8683cf008c10041b580460be20cfc0230405) (ReplayFast.packedGroup 6 0x5041c58264828315440d180050ac211f409284e1018a03ac053847110c9034e2a280d309c203ac2b08005024a11c413e80290cda17c46ea8264827f17bc23385f4824701142af85610d2a1b0c30185ed08c61742069c545018609a407540d1867a0342066c1a3034a11f425b84b90581031e272862080bf14f40bf40458a8a017c02280c589c211cc075407990e6230404888a2808b01e402f80450a8a0334075807309be048a022c045084603541c185830c1a0faa022c07900be03142a48045018e15142af8102818b017c06980290a8a157c38c80c501d5034e124856103f6034c23485f081ab157c21185830b15031627180c48187157c061405f8a8a017c270855f09c6139401f80c5818a1642022c1a30ac201141b286d307da17b2062c4e109c6157c21186a90b160e0c1f5405f805215140d180050342017c1f6833b0102031411f8045041a06cc092847c818b15142b081a10be217bc228812501f60bb4231866f0e4e0832040c25d014d01f620886c7110218dc439405f80f200140d080eb00be11b4364807d0672180c106405f81d601e401481a3000a1584040805f018a118c053851681a31584349813f0d29031600281a100f2020403e8339041a19bc07540818abe158414b85cc80f300a40d180050ac2068410780790b86172c062808101d61c5c05385f106ca0112062c0810189032625b80ea818b01e423780ea8103068410780790b8602042a240798342083c300854500f203ac040c4e309c20fba03cc1a1041e15842af85cd067619bc0d840298052020403c80eb08e60eea03cc0c90a8a137c27280790272038203cc08100f200a42b086cd07c1020601481ad0a8a00a403c8469019e04942af82f701d6032400285610a1604e425c8157018a15342f783ed0b7e0202064c079005215142af80c908d2049407584e301a207ec2c540d18a8a00a403c80c908d2033c0658545005201e40648469019e03ac26f830101a9033e07584e5019d032603c80d100520d9c2a281a901aa05040fd8251033a07c4064414181a201e40148367026e0e62068c02900f2158434e8359026e155a067c0d1019e09340ce41378346090a06ac0790ac2062c1ca83590d3901e62a2813701aa139427080790282157c27184df0b2204f4250862b0706052635486c2828303542a2813702820d9c28284e509be00a404d80050ac2038438e824b00ea143c34d40d58a8a04dc26f84e30abe035431284e5034a06840a483830c4105262a2813709be035427280e10e3a058206ac0d50052026c0a0836702920cdc39641498a8a106c09b414389be039206ac0290a8a04dc2a884e509be0e2c06a819d05ca03920a0c029013602642ab41378052026429480ea8193001404981430e7e0522014c545005210ac272847c818b03142b080770f9e1a52014c5450ac206940d08029026e0cd40a0858309c612bc17480eb02aa1a541b383950192024a0a0c42b007e04dc09ec55f0a82150a09bc029085615142af8247067a04dc09e862b0d860c2435480ea827b138c23e4137805204f409b8247067a10ac2a282f502821b0c184858308510c262af86090b1505062a2824705ea10ac30c8a8507dd04f60148247067a10ac2a2855f000a1584125816101ca0bd418483670d3a050409e84190d6e017c03f43098a8a039417a842b0882062a02cc84f00b22242123c029085600fc2a2855f034615840d0871d01ca137c07582470c4e160c1258695072a03240f9826884970d6418442478a8a137c075871d0abe158409e86930d360d9c184413d89be0e32014c42b007e15142af8005034200a403e807b027a092c2e1846d041a03ac1c184e30e8d04f609e82470b49016626d8114805310ac2a2855f0ac200a406f8155064a13e426f80eb00b21a6c1c6c4830282129c20a83b080b300a40d281a101be10ac01f80590abe0e32192c02901be10ac01f80590abe06940d08325071b0ba42c843258a8a00a406f8155085600fc02c855f000a158434a869b072a1694192862505ea0504233846d07ed0c9627180eb0bc214a20aac1a5071904f601f855f034606841f785830c9d040e07580c389c6164202dc5450abe158435b83b50d46173c26f86a680b3068c0d281a105ca12840f986110c3a13e2014c029095e037a014c127085600fc08186710a561d440148e4f094100a601f874103422244443888b109e20fc43386df05b600a422f80591106016c107405983460694192823500b2030c5d9871b176d016e2d183ed0b86224c4468525065204f402d81548ea310ac2af8dea8a5710ac1f74517808a17c2257c1a503420ba42c18545018a10a40d281a10c3a0ba438e80e0884b138421241038a8a068c0d28103058212bc270827d01d512be2a28103034a068c160835f05760b7c323872a888311041dd432b8ac201dc2c9818886130694184832f0656037a249c8fd11e6145c47c852b08f2124a08ac2db022a0762249c4af092639bc3e444a18abe12823a7c36709e219142bc4747884616422a2ce7f0a8a03aa3a0c197032a20ea396c72d01251cfe19e871c8e5b00142b0821f14f5175e28b85d684e3068c0d282708b5316a4446472b8abe164202fc1a106f2255202ec05d00be226a393c55f0ac2279209bc561027204dc34e4723834606941af8ae68e430d7c2ac45ab804e)) (q (ReplayFast.packedGroup 6 0x61c01481a3034a323403c8e2d058104760e38029195a0bec668408b830a061c069813b18aa1054477887f0116212408e8091115904762b0811d100204da08ecdd5034619440e38029034a0c440d0811d04aa01bc145413b81a600a4289813a85af02d441a413b830a061c01481a30ac20694244885f10fe03b446380b5144a04ea0c2c0d30ac20b5c1ca859303090b5e0148515034a0c4416b8330875f00a40d283110a2a0cc646b82f780520bdc1d78cfa85ef147401483cc85af00a428a81c705ae0bec6ce8da519a2323427e816510fd0b5e01580290a2a071c0d181a519e633ec6568cf118be13ec14988ef10fe231c04880b507a904ee41a85f481a700a4002856101a61aba078c0f105261bbc4a440d38ac200141fb80d3027603ac237803f034211b40d185a50c661682069c561000a0fdc24d855502ae126427c80e509c6057c16b80d2838f071c100c0050401071e014814f082a071c179848709be11ea0e3c14f087e06941f484190822053c20a8545024a237c014831111ae00ac1f6855f03460bdc06480eb0662137c25c801311e20b041cd88c70aee071c6de83c51a01053e01583bb077e0f2c0648577029d10660d28d7c882b00a4289441189f6140467e43ed834a068468d43eb883e041a1d4c0031bb6099c1d443e9834a00a46c343e19b02270467a43b189f60f1c1d8867f07fa122c1f28e311d590eb64a5897f095210c457143a789f605a42018a1907ca12a43cf891b0779096617d8258815311d40544399887a03aa1c6c0eb09c616ba1c5c43f0b3a1a3c2cf43798d0a039a1b3c029036d0d9625c80ea84cb1ea413240f3801603ca1accc87002a30021abc01b002e2f0219ec57718150cee009896a867307e461d43379b4a1a846d043358aee328a095c9e7134604ac52f43339b260cc67338cee865311141dd842512bd0c96192800f00122f7a192cc1f00162ee218cc013001a2f820d7c1d5035d0c261e387d6860b01f436c834285b7100c2d8411785b6045a01bc0370892116428843019a5a336469e8001197104a641081290fb50bfe00d82d085df19ec503809285a3124425689d484fb159461e40c789220b42025c04b003e09f400982ff1286313a025c2ef189a38140638019003a2eec60a804b07a6013462587e31835031e17f8c4f05de3134248827d00260c0417f8c4f05de3134248827d00260f0449580c686030ef425489d485ff182c3d942ef82e23062176c41d08061f1a173c2771d210b4623f87b513661f8214fc0291c4d0a5e2af8eae84fb15ac2b28c2284e71bc437c878d04cb1e5c567424b81fe0622124c4cb0a69091e17285c8828b0b7c0a242438b2e15943a241df83be0732120c2ff04c20a74049423f9c3e1a6c73e833705ba024a11ac67b012609cc14f82608397002c0078bb68363072c00f81b08397072c62980191779072e00e801b039508ce1758b4a845708ac6df85011b7108ae27e84ff1b75083600a8526839700545e741b18036005c5df41ad8aba185c23f41a98fde0bec2a9419d8afa299a0b0c0291c99052626181e30236107a0a2c241039607ca0a1c56b0331050626485d6827f15745cf413d85a208ca091c0110c25019e194806681fb15ac3d6405f86a6017a07bc35f01f9037600985b8818f004c1d340c386aa146a03ec56701ed01ee198861a80eb19842b38625066e03da01cc4730072259a035c1f90fed016e203804589f637ba016c36306ba0412014c0290246151433384e309c2157c2f1858a8053048c03d85450cce138c2af804500b613842a882f709ca131c0028561005222544578851114e0b6c01688a9084e10bc1f4805501ba210c22f82351bc900b62a2866709be00a4455851f09c2229c1cd84e510a2138c45782db00f6182c2af830500d6008401684a1110900a6091807b0a8a199c271855f09be189435c802909ca031c315804500b613842a882f7098e182c33880c305ca12840ab8021007e09342c580930bbe0cfc03a811900fa0d5409e889b10f223a447688cf0456104436f8140827b04f44718909027e23da09ec6db027a21dc44c88e1119a1044115814185b60c64736413d827a220443d813f85b6134209ec6db0a7a104422b883311e639dc16d865e8233031c426885710b6254c43186e910b101d603a842e80fb04f408c87251bb220bc408807d0cbe242209ec2cd05b62322061c5450cce138406141238a8a0ccc33340d3807e04f2068c55f0b35031e0c88195109901ee03d80c701a2034c0148141027e048a068c37901a105062a281490a8a139426f80c701a6158434a870501c9031e06980290a8a1b4c063838b05d60b940a040c78a8a1b3c0d281a10286137c063414384ca03aa0a0c141028603aa09fc0050ac203ac0aa813f034605120aac4430b1202020a2c35709b901ee06981610e0a15140ab80df00f600a42a286d30d9e0554075407b800a011406982eb006a01ec014854502ae02040ce855f03520514346848305ea15d4253827d1c4a0eb41d84145805200142b0814483530014014854502ae034c1758035010206742b081a9028b1a4c0a283310e06142436141a994760bd408d82ee833b038407382e70cb105862a2816102ae048a0c5c0cf007d048e014854501d6048c1bc8385028105862a280290da61b3c0aa80eb02af137c27280e082ab) (ReplayFast.packedGroup 6 0x21140138025006e1b5402f855b0e9e03ac03485eb11a2235429985e111b2114c0428765017e10e438040798052069418880250bd6234402f88d50a66009c01b86d50ab622ec0168085000a104c1a580f502fe1d2c3b28439119a13b433680ea80bf00a40d28311004a17ac46885e111b2114c3708027006e22ec318802d010a001432188db059e017c20980a7032214ec1a580c5119a021c26b880710221ebc4d587df086e05f41ee84f50121017e0138025005a25d403b40258052069418880371176009c318802d000a158446e86530c9a1b6c012834d0b06229410f822501260c5402f80990496028c422848111a217b4711858511121d0416688390472187a02fc029034a0c4446e8025114a00dc013864d0ca6138c45d834d0c6200b404281c7000a104c040853d013a388446888370e9a00ac14985dc806f009c318802d010a00a40d283110346001401b836d0192236c03c8a2502f2237420980250a7a22947108225106620dc3a6805f01d20aec17087c5090101e601b80270052069418886550c9601e42f585df114a08c446c4079804e195432586d5006e00b401481a50622068c002807901160aec05682df0bc2222411d88d880f300a40d2831111a2009c32a864b11aa133401b8631005a021400280e9014a233403c8069020e19b438940798ac222942f8822d0b0e2222034c02d0052069418885e10132236411e8844806f009c3188029034a0c4400280d311ba289432288d511b601e407b848101da01dc07484cd004e18c4016808500520694188852901d601a446880a5119a126c288803706610296299843907e612c2034c19500ee03a436f80270c6200b401481a5062211242ef809b082a236442288d708c201a40a088cd09ce234a03cc029034a0c4401380d311ba191446d8a2511aa133401686d5000a01e424a8107016e02b405285df006a26a205bc0270c6200b401481a5062200142f585e111a2029c46c803508a6222405d838680f3001401481a50622104c01380d311ba191446d8a2511aa18c40168085058e0b842408079016e0d3c45280ed8bd6178446888d908a60c9a05bc53702fe1d2439480b681a7009c318802d010a071c01481a50622068c00286c50db6009445282250192236c32581790826064429e83531c4220cc41b882f1cee1d3402f80e905760b1c17082dd0c521204458826d03b1032601386470bfe00b2012c6c5004e18c40168029034a0c442b0821706a214a42fa8449082a03ac46b852f1c4220cc73b86650052069418880eb004e18c400288db0c9613940128480804f00b40e38029034a0c442b081a1004e059c46e80d3114a14a42fa835101d6112404d84c7082a211446b8197045e03b445d817904e2235417982c70b060b741d988db0c6a032445840ed80520694188802702ce23742b080d30bea00b4224841511ae14bc452852901d6131c1a885ef038e00ac14a828f0386388444488330b0a39dc32e88da81a7009c1b180d301d20622069c029034a0c44013802d0146234404c884508aa021400280d30e4609c439084810b06222446d82390b55034e01481a50622009c01680a311a202640b388dd010a001445d86dd01a603ac50d88cd0972235435a8b150871034e01481a50622009c0b388dd069a00b405188d10132211422a81970a7215842f686db010a0014238846d119a0fdc467841511ae14641ef824909b2235407f8854804f00a40d28311004e23742ec8029034a0c4401388dd000a104c01681c7114a02b405287190892177c07d8415167e1b5c46c84c711ae22ec1bd837d046214c437d80cd8052069418888bb114a0d3c0168085038e00140d0817f0e921d2c394876304360a3c0e18889006a35241cb8480804f00140168027015a01ce225802c804f001401481a50622104c01680850346033406988bb058203a402f87490e521d341a986db032206841ae844f043e0af42ac81010706160c16e88890902236c45884db022e04f40b98027112e21ac42280730415034e0028029034a0c44362802d0ac218fc31b88d511b6138c0aa80ea819b001401481a50622104c1a9853d005a02140e381a31c4220dc3a6805f01d20b0437d88ba81931b7c137826b1359022e0d181a5058201dc1af864b0b060aea016c201005901e600280ef090101a622e8326805b01a4069802b005a0d941f5402d81a600b420a81c701160a4c03c812501d612cc06680ec80f300a40d2802d01a601e404581c7052610540d182f305ee231c06482c081df2354077841281930324373864a8117105401481a50622047404588d680f3034c20a806901f601e41038487025e04741d7412f882a034c07d8207090e00ac0e380290526151451280ed85ee231a069c02d0aa211ea034c02d087e3a0c075402d805a0ee4333402d8ac201a403c85f503461584016834480f300a41ca8107144a0412034c0d300520694188800500d2120403c80918a26235a03cc0050052069418881870826234403c88a50122323462f8501190501e60028029034a0c440c3841300f222ec076808b8052331c656850119a101a60c28187038e00a404584f3023a01a403c802b052621cc0978cfb0cf2232c71685d880f3068c0d282d680d304742798489030e071c014856100560a4c09b82fb18be01a403c4137823a071c015829309e6)))) (q (q (q (ReplayFast.packedGroup 6 0x33bc02b809700ee02a466b8cf1016e01fc00980bb09f602f404c8089016902f600989c7021610c41e0897507ce1e7c3d48de31c3a25bc630405983aa016205dc0131a063424137896d1966130c1e489af00b102de66b807f19e233ec00980af016a0dd4245807d19da0b4c65640b587c233fc4b48cae815f00d44e384c30bca264a054ccd719e20e8c05484fb19f502a600980a9015e33d467b849106e902be6838d090113100c04440ad83f217ec3e140ab8562130c08584f7054902a6131827f0c760d1c15585a6812f33bc02b809719ad001600286b0814f00142b140a5800a2e02051c0051c75027e0028eae813b0014749409b800a375a003c005000d02660098d05131232c204bc07702c233c403a8005002633d467b84031c4e022c2488941195902460098ddf038a20c2046c27f04c61a2c1a3405780ae33ca045c4c3033a042a02bc05700ed021e2018013060a122c1768ec30d3e0216133834680df00142b38563093e01bc34483428103001471e407f800a0c8203cccf302e232b2015c02b077901de4d08cf880eb0014506407395f60412023c7430156023402381e1048d01a6330856900d212fc0f281e100be07f403a406992fe07342f18c2a80bf09e404985c503a10176002869680b31244009826f0e2a188a021c2751cf901060028661036e093c2f382df027d00f606581ef007900fe0f68213017a29bc0208097050500e6245807c806f122c13f807c806b00140db402b80560eea019c1dd170d00b6002821315be24f42f481b68053130c4e38149013e078a013c0eb08f6133a012cedb000b053c002802509c611ea012c3bd0b6e001601b8033007e010c0f88027005a00fc0198043006a00e41288025000a060c0c085df012604440ae802902ae0422014cac10c961c82002c02d006600fc02180270042131c074802500520014083810509be12ec25a8a250ab21a4419f814b165603940128127034606940d0862f0c16046408986ed0e4a242444089ab0a7a05ea01fc039006a00cc01681fb0136041439582df094100e601380330072139426f803f00b212842a080e480b300cc3954039806a00cc016855f006e041c08485df0c961c842c84037804e00cc016855f023d00d601983ee804f00cc2af8026806711940758125005a03a401284c709de139c50d837f020e060c01982df0ab200e4318864b0bbe19a43a08025034a068407086210272182c01b811510ba218442f885b006a20ea01bc66911f223cc48188fd109600d62308140806700b4012812509de041c0c18a1b09ce131c07480290abe068c0d281a100660b7415e86310c96177c3528093051608a4070860b13de04e402c81f70b46124c16c865b022a203c2fc88608067139c27780e4805b10ac1de855f005a040c068802d8896157c186802d006e1394075846700be0e642c582eb1c7200842318467004a068401980d702b6056420b82eb006a00a42af85610ba207dc0f78093067e017461e838f117e22cc14c88e7108e0b2418f831680bb15842af85d1074a0482019c46308ce11341758035034a06841fa80e705d22d1438b803300ba0e9461e405f89ca03ac0128029000a036424b84830876143201bc02d0896157c18680250052068c0028561034a068401b80eb08ce118c234803f0c6603542c585d10b0635241be8385031a0c2c360814b00be120c30a8a3a80bf00940c680050296157c2c585830ac2174403f8029034a06843108661098a1b5c28383ab074a0e4201bc44b004a154427184df0de6039406782e5007e1282016c44b0abe00940d181a503420b0405a864705be07cc2c5846701d60bd4272803f0de6033a015c4b304b9009e0a980ea804b00b42258667004a009c0168225077600a42b081a109da161c1ed84e10bda05142ad40258abe00942c1870d04061642012c027005a089410f80250052157c0028561034a0684049802b01320cac02f80eb0c0a09a4235854f09a6083c1f080370b51017e013802d044a157c0d181a500be1644271866509e20af42bc405f89da286c27089a904e21784325402b804e00b4112855f034600140d280a700be03ac01582bd057612ec332810709de164202fc47304d100ae013802b004a071c02f84e30cca13c422780f10239017e2af83cf0b2100de0158025038e00a42af803703aa16342c784ed01d60f642c08bd4804f158401380730be100de01281c7005206844bb8cd6804f01cc1df8005005a01cc0128037023a02b401380eb0052158425d81670be900de016844b01d200b4002832b0159009e0028467015100960168029034a0c440028027006e009436a805f0a5203ac03488d90bbe02b403b84bb0e9e156a034c029034a0c440138037005a017c29480eb09d2234c26388bb114a0d243188085038e00142b085f7046217c4224841511ae00ac14981c3111201a4422809b049a104c298817f019a1d242c182e51cee236c16a88b080d300a40d28311006e22ec0e3802d00be15842fb85f10892009c012852901d613a420a802b0526235c37088d30daa18c400280af032e118419681410976235202fc1c7005206941888037117600b410f8027004a1b5402f855b0b06024c18a80810bc22364370807900d202644228197010a021c44482cb0dd60a44015408781823a02040c029034a0c4401680790132) (ReplayFast.packedGroup 6 0x140c17d87a50ee20fc41b7403f807e001a051c56d01d502362f9823e80f301241b8406980f21de2020c0690081020606e83248057069c015406d8ad6036a028c4fd00ad00a601480068097099c3cd403d891601b2015c02b013e028a015c051007a028c040818f014600f402880810026012c1e9802a8103064c00780130136311a028c0a30612151c0408051007a362c051803d17fe00643eb83c10df203cc50b87d903ea0ff4202824301363132040c98301450146194803d1b2a014425e8996807b064c01e80a3013601e2025c09b064900f6040804b007a0ca402b80a300ea02346c7898301ad02362ff89830fae12a41e084350a46016600c8c02809700f419480a31306362403a8d9900b22ff201ec32900ae028c01e800b001e004c06780f4807b0ca402b80a3007a012c0468cc3003e1be43df87a901b21e443f987cd01da3602046c04b011a064c0718cc4811b07040b0808d01fe0e2466587f1199903fe3df87d90f22369a025cd7d0096331c00f81c102c2365c0468d990922265407ac09b1871023631d82630ace00d4181868b011a0b8c161404b8102362201ec32900ae028c07a803d01b213f403a8d831682101404d8c34807b00f40c980ab018100f627e80ff02c202ac08187f109222d0439d84050032300401e804b1c55040e2bb8dac81ff159c71540f581ea35f207dc1f9081e0ea207bc019042227d4700866a81eb02ac4cb40d989fa35ec189897f17f210c400c873081470204051832900de015c04e80788147020405140d393ee2092051c0f501a63204194806f00ae028c04e80d9003e304c64284050d650366642817118a9028e051832900de015c04e80d90032007c5e080e118a9036633880d900ca058464340f581a603c61948c8281a7034c194806f01df027402b40e184260f4c37181111215034e19480d3186e30e400e80e1187609cc0b08c3c81c3007406cc6f90f2e1efc03a870b187d034e00e80a3065201bc02b867101a6019406c806782c23632032c0030e1e1be43f6840703f216c46ed806504de019a06cc32900de015c05180d3003a273a069c4010ee600746c480d901a6365206ccab50c1e366406c826f098206ac6cd40d3803a1be43cb87bf01a5028e194806f00ae028c07080ef013a0c4c0e540ef801e004c04e8c4481c30ca4037805701460584040800f002603842bb809d189103563678323048a13cc2a540cd8f6612440d640a381aa31fc06a832900de015c0518d7f156a12f44d340a382c203540668d8100ea00742ce8d83014635ec201875c81db166405340eb8b320ed435b87070b9903862ce83070f361b3c03a8a3681ab05842ce832900de015c183879b04c628dc36986cf0f363ae416e81c10195033614f832900de015c6be85670aca15740e0879b1d720c1c16e8a3706c21b3c065c2c308b6199a061c54b042501be0618329019603340058019010205840b880d501c203ac37c89730ea61dcc2bb80ed191e326c1c0806f193103b60058265035e3254653826f00de3292075cc5704e6316a070c3290186032c06680d5192201dc2bb826f194201bc64f40d582e20584040800b0032320c62a8973190209cc3a981af0aee099c6538e7d097a38b4533838b0719033606580c301c2004c00780d5178603345d740e18196030c19480d503822f14040816102e22f0c5e381b104e5032e06580d50186004c005818f17f5033624e81750842051a065c0cd003a03540618329031e032c070816104a601d403b826f07f209cc6c740e1803a174c3b88171065201d406c40cb831e00742e9877101d605c45e980cb070212a42428c0c819b030c06a8329003a063c07080ed01de058406640ef81c205840b8801d00ee099c1308e7d051a0bc40948cc504e6332a076c18f01c20074075c16117f609cc60040e19afa2ff40b8807704ce098473e828d05e204a466340d9998e0e046cc40d58186084c1e484b308f503366bd82731b01030e06680c300162ffc06180cd00260c4c6c540cd8652030c009800b019a033e31c87e2819b2ff41898d888187030c0668c8481870ca40668161019e00746bf86f50ee6030c03a829f01161d9c6d040cf9b2a007437c8d9f1c561f643c1403d823608dc01e8234819b058406683291906033c03a8c81190e1fc464440cd819a035206bc26f00ee2fea06ac193065200742e98e010006378c6c480d380ea1c2c6cc40d1946e39f2067c3c70fc5033600e894c817f1be405f40cb85262082064cc1d00122f6a061c25300ea030a063c48b08f20de2062c2ab0606387a061cd7f1b4610cc6d040c18aee364205ec0190d0d025e3678244811309bc03b40798026003c61b4057832633bc678807900ae025c05e8cd680f3015c03c809719ae0abc02e8088817f1ea410a40bd80260dcc656822318be006c522840319e9025e66b809719dd02ee00a87e8816f09bc005820c812f01e404b805700fe00b467d8cf1074e33d205ac27704bd02a627d8017895a005c75a409988061ff204bc07900ae33c404b8ced0a7e01d467b40978dfe1aac009807519ee167450385b30482030c11f84f3018d0226676853f19ed01e6677805719ae01fc678801319ea01e4201802d148e2f5202bc05719bd01de00c869880af015c03b8cf1010215a41d88cfa80ef015c0c78cf280830c4c1e3804080af)) (q (ReplayFast.packedGroup 6 0x1ce41e081330546088409a8675029a0aa4049816306b21aec095405187ba0144646408f807a0f741298021011e301c0278bb4811f00f41ee82530042301c5e0808f01dd02b601e80410a7e01d411180ad01c2040661f8c8901c7101404240e180ea02b411180bf807a14fc00983dd1912014604e8051017502b601e853f07ba094c0108c02810b004c5494041807a0f74129802100822fec00582231b263204035c4fb01750106020806b016e088c640406b80ea363a020c3dd04a600845fd403d8a8e34842a380bf1aae00f46cf854707ba094c0108bff0a8e022402e8da0807b151c1ee80bf1aae00ac129802117fe0754042803d013a30ec20380ad0aee0cdc0208da2807b151c1ee825300422ffc6c58403007a30ec1db806a807b151c6c5840307ba094c0108bff0016006403b803d0fa902fe0e0819307ba094c07040858a8e34842a383dd04a6008402b80bf1aae2ffc044802b0032002c6d08da50df2174c28082fb103e1dc43408df904b21a7c0428da2817f064c1ee8253038202fa070c547006a02fc05c8d5701c2151c5ff8319002a030e2a38a45080a027461d40bf806a02e42a3831900ae355c5ff80bf1876030c070c2231909030e2028a92817f151c6908055017e026c64240bf8a8e1b4400a80b7120e207437887d90e66367c0b08da50a020bec34082a9026502e62a38d8a806b00d46be8091807e00d404880b90792084c254843115c6346c0158d868173151c6bf4091806a00b46a84035807e00a618980211a3e00840148cf1012202fc0618013013e320c00e86f90f7e1e5c2bb8d9b0e1636641e98213006a176c05c40c38042362205fc5471b2902460108d55004200a4678809d13c500861898020809b0a240714021807e008201dc011017d008608080c3025a049c01d8007013a01340108c8d009e304a010c0690042007407085d300061be47008de30aee024452288250e16099c202848b187e01f46204101807e151c061812d013a0cec01d8c3b07a6084c202843107c615dc3c68da31306042c08086f0824f00fc01d80c30052049c097802b13063192097c01d013a00ac01080e180d230741ce86f9080a10c441140c3807e030c096803b0a8e027404f8d8b1b2601a464084fb003a20541e440c3807600ac01f8d1c80df027c2a383c907a603841628551018500ee037802d007604c404e812f18520a7c0278d5e826300a466f412f8a8e355a096c029024f00fc02b406f805a354a027c4fb080a04945348a18807700ec014802d009e01bc6a9809d15120e84248881a80df027413e806f080a0e8424887b280df15946b2404f80ae33842b9856f19d22874673403b8052013c01d82970a8e33ca01dc03f0a8e015c04e806f18ce34cc6888c2106761014522801b197600ec085406f8a8e02740378d6318ea30b40098405148a006c660810b138e0f04218866280df0274093806f00771d0c15c803b15d1049e04e810b00df151c037800f1b1610145228101990a006c664406f8a8e30ea027c04f0052027c2a3893919c9013e1e983bb0862013c04e803f00dd013e1de80290a8e015c67281db155e013c08081ce818713940c5406f8a8e04b42b3856500dd00a618980c3005235f2061c029018604bc0988577026e00fc01481270a8e0f5c1804137807e3502098c0c3005204c2097c0c3005200b409740c38052030c09b802b027236741b48001198e36642bb80af1b3504e60148d88826f00a40168d54826300fc698412f807e343a075c101077d030e1898547005236e46e0802d1ace030c01f8d3c8187151c009802b1b9615dc6e4898b07ae3352014c313005101be6888d711ade30b413781f90f0a003c3414029930600fc2a3806f005203ac115802d1d2a151c6978d611926004c061408f80260bec00084fd0fc61fbc1e087390ed21be40988135011e096a075c02900de00b474a80eb023f151c69040eb802603ac086850105f604bc4e3810b098610c41e0897907ce047c3d287350ee20fc40998df305521a02097c2fb0026151c0978c7512d23162097c5010026151c1e18cc101870074061410d8a8e3692075c54701d6043419a8c74821b0bec28080130a8e084c21883e70e621e9400e877107e218f46b940eb8a8e35d42bb8dd0811f0a340b1801302da023c5718b29137212a4320848f091a0ffc0868b210df900a6037802d1d2a049c2a38dc5192e36d46b185771b86020c0148cd281070a4c075406f9d2a04dc2a383c90426058425484c3086200b4097806f1a5e319c6a28cbb1a22100c0b2801b0526020c1f1406f8a8e04bc093806f002635bc660895b056904de74a8547026e00b417c41378a8e01bc0168d56825f358c0158d3282530ca46c441258022047a090c0110ba9047e2028de9042904762b580a6823308cc71c41179a7600446134115865235f2089c00b0679041e2bb80f4820b041c08240ff81fe004c0068bdc82130424088cbfb00163472084c013001a2f6a07fcd2b00163022076c93301d9013e02780fe820f00340088bb6820b30240048c4482072ed40088bfa809f16b40ed8b1b1c0a073c1ae82bf037208cc02740ff83b605dc58d8ad3039d03d64978d3881db298468640eb82ca0bec2808736819f10c406740e381ce03760de83fb037d036e140871e81b31a8416d40d7812608740ef40cf8a02) (ReplayFast.packedGroup 6 0x1945e68cb900d632f200bc477002d00b623b80031a3a010401681688083000c23b8329002a0ecc02180411a3d010e23b802d8016005e2dd82ad039100560c980030016018c3558cb51a3a05a471582ff01f9000e2a38003190a000c00a80af0015005600a80170d56002a00bc0031991005600b801b002a000c1948061005a015c00180610026030a016c0e90026204c3d486311b4a140c2188b48802f000c1948d94802b000c00580150d56332200ac0610652000c6ca801b0b3a2d540098a4508061ec2001c0150006002c3558c54802b002c15780031916018400180150086004c64684fb005a005c5e04043802a000c03083290026002c64584ad02c2321c20183930f3232243fc8056802b03c4001c043002a0184009800b0006019c1578013008e333c15682210166023c4e4808480cf004c157800313ba36c2001c57f0b3a1aac667801b0ba6000c7008de30e16019a021c0150652002c1578d9a802b002c0308329011a02c400980730176015c02180b7002a02646d7804f013a30fa021c6310b660a9c14e82ad008502de0308013018e124405b40c7937636ba05dc01309fa253400a8099017601742d982ad0fc604b466540999392026205dc02d180501ce0058061065202340588cc7055a088405987cb011e36640328072816f004c0694073802601cc4a1801502362ff2058c01b002602c402b80b713ba0b446d7805d0d9636aa05bc013003603a431882d11b3202d65038112816312b400d87bb13f10236046800b00c20ca405880570d56331c3cd8267060e38ac05a8015005a2f4205ac0130ba62914700875b08060332058c00b0d560ca40308013198e24840b08cca811b002c0308329095a006c00985b3051a208402b83070f36099c2ce80130bfa377c27981d3100a0232057c2af1b45011e66880471b61026660382b319a1021666680471b59019e1cf8dac80cb0ab411082a3140e0194049406180c2064c016811080c71bfc33d85b3053a035a030c06103263202030c0610326362a030c19300c2018c09484fb005a02ec5fd406585fa02d2031c1931b25018600586ff0b660a74177403d80ba3662007cbd100022fea005c00f0016346a007c061001e0274005832900ae064c68f803d00bf2f6c0068d1c801f01842a3800b001e0ca40768bdb18ca017c0048c1c80bf01ac68f400f8016003c694404181762f6a01ec03d0fde31944838bda805f1cd43b8804080531bc439984ff0682031c75a400b805231fc0148547005e0ca401a8bf91afa35fc005806a805f00a40078d868053003c017832900520194033853f191a320c6448a070042013c057866110120794609811900c6017a033c065191a32041d68c8280cb151c03240419c020102017c00f0652019c0098085002a00bc01e8021016e1b4437c87530ee62094290848b04ce01f40358dae805f151c0958d9d013200bc61c4099802a004c04e80570002241c36885d3198e1efc3b98735008100be00a801301621b4437c86f100061d4c3b988250e221c242908267005d010617d84ff170a010412d4085802600a40428bfd007a008427d83730ce61fa2042c029180d019e19480290326151c007812f17f6002c6c9806b1b110106020813480cb00f464e4025880a100c611400f801e064c68d8d7b18fe004c1948d7d006a2fe400a802504321b2c6c04025806a2fe400a8d1b1af6004c2a38d7f1286360a007c00f18ca151c69081931a3a0ca468f802917b605a400a86f90f7e1e5c3858d2504321b2c691400f8326151c007806500c2019c04e802500ae02146408bfb022227446c44085804a027402b853f000201d40724067986e304c5da853f187e086461e8067065230e2033c4030109019609580251875018e1438a00801f151c007806100ca32045fd8015016e1bc46c780670e22018c07c8d8880cb0ca40078671025614fc04c800106ae040410c810f19060194643410f801e000c37c86f51bea20943b9848b0a42099c098810f17f904c603e8020820301546cc810118050266072821901320dcc0108bfd1906043e4068d968133331c62a8bd10132332a072cd99199a0dcc0104061865200d2017c48b01ce03940a6810f00c20e6c01740fb801e03ea097cdc1007a36d2096c3c10ce904ae6bf803d1b2902a60408d31196e2f7c69c80a91a7503b60768d2e8087281c0214127855e044e0cd82a7053a010e0da804281db00f469e40e380321fa2070ca351a7502fe0048730811f09d41304041851a0dda010c193008200f42bb808f0026008400c89bb0aee0064009802b01e629140fa83fd0806090c6e9402187ba094c0108c04811f01042bb802b007a0f7412980210226302c6e38051803226ea020c05107ba094c010804101da023c01e83dd04a600845f580bf0136357c0278c28817f31b404280bb017e101427d8c32817f0f742a380bb013a0d6a047c05107ba094c010804101da023c6ae803d00ea1f5c1e082571ab502b624889be811f31b4047803d07ba005404280bb0df2101427e87bf0f2e015c385809d00ea30ba047c3dd04a600845f540519aa60106056803d0082088c0478051002602fc27d804f0176304a05fcc4301c63232028c223011e01541118a07007a14fc00983dd04a600842a380bf00a213ec05d809d00ae0c4428a80010fde1f8c17d87e918aa))) (q (q (ReplayFast.packedGroup 6 0xac6a9836b1035011668e836b1a4901060218e950082354c6af801117d630a4006836b1362356c245863b04fe011413140419d2a13f400385770212011c05580410fd1011e003810909fa038c60240438086337a022c355008d00fe61c81f91b2d00c60038d54805f004c2018044804700c40014011865201542a38d571aaa0044685856b007e016c5f58d5b02de29e40c981f51aa610140118d510fa631b404f8cdf009214b432b87e30f4a122c2c3802f009a028c6af40118022064c6a940119aaa151c6ab80111aa200544df848b0922356c1a1807d0d3e099c091805d1ab100466aa840500aa151c6ab804b1abe13ec008815100e2122c3d28d5b10360fc4131827f0c5a0bc44cc404b8a8e355c0b0876d009601d46ad404b89221e8c761804b19bd016e6aa85471aae064c0568d5280530bec2e3802880b30cdc6cf4053868e3a443cd86c0800b00ac00383291a3e001c015800504a60f7401a8bdb003205841848d2304a60f7401a8d1d00be1b2a024ccdf197e00046a940478efa039c0af830e8087001c02b400f89f6003a016c01f00b5009e20186f7131d00860528c3c801f13fc6784009805e174a003c5470652001c0118009000e0a2433b800e8013001c00485770cee05bc10482890326111c0368049180a366c6c88da909f60064006840315020f14245877d19f1002600382890cee0024007c577004e368a004c021000e0a2433b85770092002400780271b09003e27d8289088e064c0168043008e003a004c57300123102024c573001236c2023c2150f521be404f80bc801f13ec10a87a50f5201845ea802f001d00b61448447032630dc5fd806100ca1efc4de807c804f01740364021800e0a242b986770aee366c004c0a500d9001e2b58199001219dc0138007009236846bf8d95008e00246cf8403013600d46428bff001a014c06c81f5037e0084133802d19e5014e20087ea8093011c00380090cee012401384fb00a6369c201809b006a02f4601800d1bdd014e24886e508fe1efc01a809b180202f426a4049800e011c0048d990922026c01a80bd17fa00341a08062808f002402380070cee36946ce8daf0092009c6d540498dca1fc42798cfb02b201242de8786808f0a1410281be800f011c00486770326362c2bb8d910136001c013c209004e05aa003c1930cee364c0a18d7b1902001c13387ab035233ba003c193028635ec00386771b2606f40df81e70daa0164662808319de014c3be40598986042c15b8956808f064c6c440098ad60664004401189f60482004c0090cee0044023803500b100460338c3b1b2a00442028035130e2ffa035c4051579019e33b819300ce02b4621803500862722033cc39002200d407b8bfc804f165c01340479b5e36846cc8c3f004b101427d80111bdd002633b8193001236dc6d98db5006a13ec604810501c500260c980091b1e19dc0c98d891b1630dc6c984fb006a027c5fd83330049002633b8193038236246c58c371b26320401a84fb003a2fec05f8009086236340d98007008e075a032c1930181018e04e8cf080c300642bd405383da001c2b58e4109d60a6c06e40478ad6067c2da8226808700340814041803e00645e8402d931e1e0412c40278c0229ca012c5c100320842004c00900b500860dd81e900f1005e2a3812a802b069c010400b87ba0242003c1eb01b5000e1118002800b31942a38d21000a000c6854005800e01d41948d1f0652001c0018015000a015c0128035001603fc08380e1002e130c06789c6804b098c31d827f06aa0c3c1c1832f01ce037c251847b004a03ac16140258156009c27540058652001401a809d019100161738005003702740344015865200742a3801507661fa200ac0070016027400e805d0df21ea400a83e509f634a200ac0251a39002e00383c703fd001613f8571094a001431640078652347c0058329000e00d40c98081003a151c68e86bf0d5a3072005c329000e00d40c9801d0016027402b84fd020e1fa2005c00b0652001c01a81930a8e0a7c045809d00ae005400bc0ff0ffe000468e4015803a1afc39d4007802a002c1948003002e001c0298eb900de025c1e8847a802f00540c9800b06520074040801700ae006c1e28d37080a309200bc00b0006005c1838ac51d7216740b080d10da6032a00bc00b1d720c1c00a81930102007400180d4802b002c2ce81930652007401685771a9a0584367801500ae3a5400b402d801638ac0c983290142015c74a801b803a005c2bb8d3901ea1cf200bc67b018a0a8404980ab0d9e13f42ce81610c0e03442288e2505e2085c218872f012a1ffa00ac30701a1002e2a3801503260074005801b09f6005a00dcd4f1a76309c08b84050eb9002e2a38015032615dc694800b1a72353424889c91652102c07a400b87ba002c01a805f0035002e1ee80ab054201fc0058e9501dd002e00d83dd005a002c020815900ae1fc468e4041801613ac13386bf0c9100b669a800d17c5006e27d801d0fd1005e35f8d1d0242307200ac3291a3d002e5208d368007064c0058003023d002e00582af000631940018d2708ee0ca4001800b002a00b400b80e90036001c02481c90151006e00b804102d2006c07482d1008602d469f404381d2277450381271a9d010600b80e908ee072200bc01700ca32da00bc01702d2) (ReplayFast.packedGroup 4 0x355c1948d550022000c0058c2917d6027404d800d19be274463640138326354c0c98129032600840098d7a80430f7400381930172094c01a80051b2604240288bfa80270f74007809d03260f740098003186e001c03480268037000c003800f003600840018013001e09fc3fc8577005a36c403f8052805b15dc003805d04fe0274216802d00a636a2016c4fb04c609fc04e83750806122c107856700a618b46938c4100f607e450840218006004c0078007013a01a40108c37004f001c68e802b1b2615dc6c880ab00fe33140168d8c8043001c0108d25187e00ac6d784fb024a0f043eb8c8900fe00740178da68043001c24880ad183a00ac621837504fa0082001c00f013a00c400180268063027413d8595004f004461440138a8e009c0098d56804f151c6c58d95001e027461d8405000e348401585771b4601fc1738d9f041e10b419c808700b21af450a400f801e004e0198002801f151c0218193004e36546aa80311a3e2d9c6c485770056004c6cd8d9d0156003c03f8cc71b2e007c01b8409081e103461c809b19060c7475a867d0fb61234255831a806f151c6ca8b41150200dc6cc40278a8e010c0c980411b16355c00385771a42368c01580130156043403f8cc9004e367a020c043032601042ce80a706ce3a5408e8109008a)) (q (ReplayFast.packedGroup 3 0x5c0008009000a002c5fe804f180d002e0038019001601ac68f400b80aa002c04480f3007a00fa005c019000a00544df80ad007601dc24584fb04ce01f46d74009800e045468d8bf9005600640128d868003064c0018007006a042400b8001022a346c5fc802b003226ec6c340018326000c00380350212005c2bb8013000a000402b809d187230746208bb5188601dc04489b104ce00e461f40018006001c00b8193006a04242bb801300020024005800d013625d4620400d990602f44a6400b98aa026c60b40098006001c00b8013000200140c98035021200744b7800900523342004c0090fde3672001c5470026) (ReplayFast.packedGroup 1 0x460ca40018577000e004c0c98001001e006c04e8d9b1a3e30e40558cc700fe007c07d8d968003000c0038013006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28812 : (runProg 6 (evenMask 217) (s28812,get4 s28812 0) p28812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h51 h57 h66 h67 h73 h74 h85 h99 h110 h111 h116 h119 h121
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s28812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1133,Z5312,Z1133,Z1133⟩,⟨Z1929,(R (R Z6824 u21 21) u85 85),Z1929,Z1929⟩,(R u119 (R u116 Z2867 116) 119)⟩,⟨⟨(R Z298 u66 66),Z4242,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u74 Z1347 74),Z5845,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7108 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z548,Z4706,Z548,Z548⟩,⟨Z1502,Z6150,Z1502,Z1502⟩,⟨Z2315,Z7442,Z2315,Z2315⟩,Z3335⟩,⟨⟨Z761,Z5103,Z761,Z761⟩,⟨(R u96 Z1647 96),Z6516,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 Z2670 116),(R (R Z7638 u21 21) u85 85),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3615⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨(R u119 Z1192 119),Z5508,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1963,Z6952,Z1963,Z1963⟩,Z2990⟩,⟨⟨Z342,Z4366,Z342,Z342⟩,⟨Z1390,Z5954,Z1390,Z1390⟩,⟨Z2176,Z7150,Z2176,Z2176⟩,Z3163⟩,⟨⟨Z601,Z4773,Z601,Z601⟩,⟨(R u32 Z1531 32),Z6287,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2360 48),(R (R Z7505 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3424⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5145,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6680,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2724 113),(R (R Z7670 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3990,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1232 96),Z5679,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u99 Z2010 99),(R (R Z6980 u21 21) u85 85),(R u99 Z2010 99),(R u99 Z2010 99)⟩,(R u51 Z3019 51)⟩,⟨⟨Z378,Z4482,Z378,Z378⟩,⟨Z1410,Z6020,Z1410,Z1410⟩,⟨Z2231,Z7325,Z2231,Z2231⟩,(R Z3208 u110 110)⟩,⟨⟨Z660,Z4916,Z660,Z660⟩,⟨(R u32 Z1573 32),Z6392,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2457 48),Z7544,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3455⟩,⟨⟨Z936,Z5203,Z936,Z936⟩,⟨Z1818,(R (R Z6736 u21 21) u85 85),Z1818,Z1818⟩,⟨Z2775,Z7741,Z2775,Z2775⟩,Z3708⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4106,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R Z1304 u73 73) u121 121),Z5746,(R (R Z1304 u73 73) u121 121),(R (R Z1304 u73 73) u121 121)⟩,⟨(R u48 Z2050 48),Z7079,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u116 Z3080 116)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4578,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1445 96),Z6090,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),Z7413,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z721 u110 110),Z5063,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1605 96),(R (R Z6454 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2517 113),Z7581,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3514⟩,⟨⟨(R u116 Z1022 116),Z5263,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6799,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u119 Z2822 119),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z5414,Z1140,Z1140⟩,⟨Z1936,Z6829,Z1936,Z1936⟩,(R u116 Z2878 116)⟩,⟨⟨Z308,Z4270,Z308,Z308⟩,⟨(R u74 Z1353 74),Z5862,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7115 u21 21) u85 85),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3139⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4726,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R Z1513 u85 85),Z6162,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2340,Z7487,Z2340,Z2340⟩,Z3351⟩,⟨⟨(R Z773 u111 111),Z5122,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u96 Z1651 96),Z6560,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 Z2674 116),(R (R Z7644 u21 21) u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3619⟩⟩,⟨⟨⟨Z159,Z3877,Z159,Z159⟩,⟨Z1201,Z5583,Z1201,Z1201⟩,⟨(R Z1972 u110 110),(R (R Z6959 u21 21) u85 85),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R Z2995 u121 121)⟩,⟨⟨(R Z349 u67 67),Z4386,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1398,Z5974,Z1398,Z1398⟩,⟨Z2189,Z7170,Z2189,Z2189⟩,Z3175⟩,⟨⟨Z621,Z4805,Z621,Z621⟩,⟨(R u32 Z1535 32),(R (R Z6304 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),(R (R Z7511 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3434⟩,⟨⟨Z894,Z5160,Z894,Z894⟩,⟨(R (R Z1737 u33 33) u50 50),Z6705,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2750,(R (R Z7680 u21 21) u85 85),Z2750,Z2750⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4030,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1241 96),Z5704,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2019 119),Z6999,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3044⟩,⟨⟨Z389,Z4502,Z389,Z389⟩,⟨(R u32 Z1414 32),Z6040,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2243 48),(R (R Z7336 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3234⟩,⟨⟨(R Z669 u73 73),Z4996,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1577 32),(R (R Z6404 u21 21) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2465 48),Z7551,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3463⟩,⟨⟨(R Z957 u17 17),Z5224,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u99 Z1848 99),Z6745,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2779,Z7801,Z2779,Z2779⟩,Z3718⟩⟩,⟨⟨⟨Z276,Z4130,Z276,Z276⟩,⟨Z1309,Z5785,Z1309,Z1309⟩,⟨(R u112 Z2065 112),Z7092,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u116 Z3092 116)⟩,⟨⟨Z512,Z4610,Z512,Z512⟩,⟨(R u96 Z1452 96),Z6100,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),Z7420,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z737,Z5067,Z737,Z737⟩,⟨(R u32 Z1627 32),(R (R Z6464 u21 21) u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7609,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3536⟩,⟨⟨(R u116 Z1028 116),Z5267,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1899,Z6805,Z1899,Z1899⟩,(R u119 Z2829 119),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1145 u85 85),Z5476,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1946,Z6882,Z1946,Z1946⟩,Z2962⟩,⟨⟨Z320,Z4302,Z320,Z320⟩,⟨Z1371,Z5870,Z1371,Z1371⟩,⟨Z2144,Z7120,Z2144,Z2144⟩,Z3151⟩,⟨⟨(R Z586 u10 10),Z4742,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R Z1517 u85 85),(R (R Z6246 u21 21) u85 85),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R (R Z2344 u110 110) u111 111),Z7494,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3375⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5137,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z6618,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R Z7650 u21 21) u85 85),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3635⟩⟩,⟨⟨⟨Z164,Z3881,Z164,Z164⟩,⟨(R u32 Z1210 32),Z5624,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1977,Z6969,Z1977,Z1977⟩,Z2999⟩,⟨⟨Z354,Z4426,Z354,Z354⟩,⟨Z1402,Z5986,Z1402,Z1402⟩,⟨(R Z2214 u35 35),Z7304,(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3181⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4854,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),Z6330,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2405 48),Z7523,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3443⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5178,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6717,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7687 u21 21) u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4066,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1247 96),Z5720,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2035 48),Z7034,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3050 u115 115)⟩,⟨⟨Z403,Z4522,Z403,Z403⟩,⟨(R u32 Z1424 32),Z6050,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2253 48),(R (R Z7342 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3250⟩,⟨⟨Z680,Z5053,Z680,Z680⟩,⟨(R u32 Z1581 32),Z6424,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2481 112),(R (R Z7567 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3491⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5247,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u99 Z1853 99),(R (R Z6767 u21 21) u85 85),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2783,Z7832,Z2783,Z2783⟩,Z3725⟩⟩,⟨⟨⟨Z283,Z4186,Z283,Z283⟩,⟨(R Z1333 u10 10),Z5809,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2073 112),Z7097,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3105⟩,⟨⟨Z522,Z4654,Z522,Z522⟩,⟨Z1466,Z6118,Z1466,Z1466⟩,⟨(R u112 Z2287 112),(R (R Z7426 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3321⟩,⟨⟨Z741,Z5071,Z741,Z741⟩,⟨(R u32 Z1633 32),(R (R Z6476 u21 21) u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2556 113),Z7615,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3559⟩,⟨⟨(R u116 Z1035 116),Z5287,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1907,Z6813,Z1907,Z1907⟩,(R u119 (R Z2836 u115 115) 119),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3869,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5493,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1954,Z6927,Z1954,Z1954⟩,Z2984⟩,⟨⟨Z334,Z4330,Z334,Z334⟩,⟨Z1381,Z5883,Z1381,Z1381⟩,⟨(R u74 Z2166 74),Z7134,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3155⟩,⟨⟨(R Z591 u10 10),Z4760,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1521 32),Z6274,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),Z7500,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3394⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5141,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1712,Z6636,Z1712,Z1712⟩,⟨(R u113 Z2712 113),(R (R Z7664 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3653⟩⟩,⟨⟨⟨Z186,Z3886,Z186,Z186⟩,⟨(R u32 Z1218 32),Z5658,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2002 u35 35) u55 55),(R (R Z6974 u21 21) u85 85),(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,(R u51 Z3007 51)⟩,⟨⟨Z360,Z4450,Z360,Z360⟩,⟨Z1406,Z6002,Z1406,Z1406⟩,⟨(R u99 Z2224 99),Z7312,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3191⟩,⟨⟨Z648,Z4904,Z648,Z648⟩,⟨(R u96 Z1559 96),(R (R Z6356 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2409 48),Z7529,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3449⟩,⟨⟨(R Z930 u66 66),Z5186,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),Z6721,(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,⟨Z2770,Z7705,Z2770,Z2770⟩,Z3701⟩⟩,⟨⟨⟨Z261,Z4086,Z261,Z261⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5738,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z7061,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3056⟩,⟨⟨(R u74 Z498 74),Z4538,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1431 32),Z6062,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),Z7403,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3264⟩,⟨⟨(R u74 Z702 74),Z5058,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1601 96),Z6444,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2485 112),(R (R Z7573 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3505⟩,⟨⟨(R Z1015 u52 52),Z5259,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1863 116),Z6793,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u119 Z2815 119),Z3759⟩⟩,⟨⟨⟨Z293,Z4218,Z293,Z293⟩,⟨Z1340,Z5815,Z1340,Z1340⟩,⟨Z2084,Z7104,Z2084,Z2084⟩,Z3121⟩,⟨⟨(R Z536 u9 9),Z4682,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1482,Z6126,Z1482,Z1482⟩,⟨Z2311,(R (R Z7432 u21 21) u85 85),Z2311,Z2311⟩,Z3327⟩,⟨⟨Z746,Z5091,Z746,Z746⟩,⟨(R u96 Z1643 96),(R (R Z6490 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55),Z7631,(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55),(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55)⟩,Z3566⟩,⟨⟨Z1114,Z5304,Z1114,Z1114⟩,⟨(R Z1922 u97 97),(R (R Z6818 u21 21) u85 85),(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R (R Z2862 u52 52) u55 55),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3848,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1134,Z5362,Z1134,Z1134⟩,⟨Z1930,(R (R Z6826 u21 21) u85 85),Z1930,Z1930⟩,(R u119 Z2869 119)⟩,⟨⟨(R Z299 u66 66),Z4254,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u74 Z1349 74),Z5849,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2110,(R (R Z7110 u21 21) u85 85),Z2110,Z2110⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z557,Z4710,Z557,Z557⟩,⟨Z1505,Z6152,Z1505,Z1505⟩,⟨Z2319,Z7443,Z2319,Z2319⟩,Z3337⟩,⟨⟨Z762,Z5104,Z762,Z762⟩,⟨(R u96 Z1648 96),Z6528,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 Z2671 116),(R (R Z7640 u21 21) u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3616⟩⟩,⟨⟨⟨Z146,Z3874,Z146,Z146⟩,⟨(R u119 Z1193 119),Z5537,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1966,Z6954,Z1966,Z1966⟩,Z2991⟩,⟨⟨Z346,Z4374,Z346,Z346⟩,⟨Z1394,Z5956,Z1394,Z1394⟩,⟨(R u74 Z2178 74),Z7156,(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3164⟩,⟨⟨(R u74 Z606 74),Z4775,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1532 32),Z6288,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),(R (R Z7507 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3427⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5146,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1734 u33 33),Z6684,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2734,(R (R Z7671 u21 21) u85 85),Z2734,Z2734⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3994,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z5686,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2013 119),(R (R Z6981 u21 21) u85 85),(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z3031⟩,⟨⟨Z379,Z4486,Z379,Z379⟩,⟨Z1411,Z6022,Z1411,Z1411⟩,⟨(R u99 Z2235 99),(R (R Z7332 u21 21) u85 85),(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R Z3210 u110 110)⟩,⟨⟨(R Z665 u73 73),Z4926,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1574 32),Z6398,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2458 48),Z7545,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3456⟩,⟨⟨Z941,Z5211,Z941,Z941⟩,⟨(R (R Z1843 u35 35) u52 52),Z6738,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨Z2776,Z7752,Z2776,Z2776⟩,Z3710⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4118,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1305 u73 73) u121 121),Z5749,(R (R Z1305 u73 73) u121 121),(R (R Z1305 u73 73) u121 121)⟩,⟨(R u112 Z2058 112),Z7082,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3081⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4586,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1446 96),Z6092,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),Z7415,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z724,Z5064,Z724,Z724⟩,⟨(R u96 Z1606 96),(R (R Z6456 u21 21) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),Z7590,(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121)⟩,Z3515⟩,⟨⟨Z1023,Z5264,Z1023,Z1023⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6801,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u119 Z2823 119),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1142 u85 85),Z5417,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1937,Z6846,Z1937,Z1937⟩,Z2946⟩,⟨⟨Z309,Z4274,Z309,Z309⟩,⟨Z1355,Z5864,Z1355,Z1355⟩,⟨Z2136,(R (R Z7116 u21 21) u85 85),Z2136,Z2136⟩,Z3140⟩,⟨⟨(R Z563 u67 67),Z4730,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R Z1514 u85 85),Z6166,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2341,(R (R Z7489 u21 21) u85 85),Z2341,Z2341⟩,Z3352⟩,⟨⟨(R Z774 u111 111),Z5127,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u96 Z1652 96),Z6564,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z7645 u21 21) u85 85),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3620⟩⟩,⟨⟨⟨Z160,Z3878,Z160,Z160⟩,⟨(R u32 Z1203 32),Z5586,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1974 u110 110),Z6961,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R Z2996 u121 121)⟩,⟨⟨(R Z351 u67 67),Z4394,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1399,Z5980,Z1399,Z1399⟩,⟨Z2202,Z7172,Z2202,Z2202⟩,Z3176⟩,⟨⟨Z622,Z4812,Z622,Z622⟩,⟨(R u96 Z1546 96),Z6308,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2402 48),Z7512,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3436⟩,⟨⟨(R Z904 u17 17),Z5164,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1749,Z6707,Z1749,Z1749⟩,⟨Z2754,(R (R Z7681 u21 21) u85 85),Z2754,Z2754⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4038,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1242 96),Z5706,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 (R u99 Z2022 99) 119),Z7011,(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,(R (R Z3046 u115 115) u121 121)⟩,⟨⟨Z391,Z4510,Z391,Z391⟩,⟨(R u32 Z1418 32),Z6044,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2247 48),(R (R Z7338 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3235 u55 55)⟩,⟨⟨(R Z670 u73 73),Z5001,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1578 32),Z6412,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2466 48),Z7560,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3464⟩,⟨⟨Z967,Z5230,Z967,Z967⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6746,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨Z2780,Z7802,Z2780,Z2780⟩,Z3719⟩⟩,⟨⟨⟨Z277,Z4146,Z277,Z277⟩,⟨Z1312,Z5788,Z1312,Z1312⟩,⟨(R u112 Z2067 112),Z7093,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3094⟩,⟨⟨Z517,Z4614,Z517,Z517⟩,⟨(R u96 Z1456 96),Z6108,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),Z7422,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3317⟩,⟨⟨Z738,Z5068,Z738,Z738⟩,⟨(R u32 Z1628 32),(R (R Z6466 u21 21) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7610,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3540⟩,⟨⟨(R u116 Z1030 116),Z5272,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1901,(R (R Z6806 u21 21) u85 85),Z1901,Z1901⟩,(R u119 Z2833 119),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1146 u85 85),Z5478,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1948,(R (R Z6889 u21 21) u85 85),Z1948,Z1948⟩,Z2965⟩,⟨⟨(R Z322 u5 5),Z4306,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1374,Z5871,Z1374,Z1374⟩,⟨(R Z2159 u10 10),Z7121,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R Z3152 u121 121)⟩,⟨⟨(R Z587 u10 10),Z4751,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R Z1518 u85 85),(R (R Z6248 u21 21) u85 85),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R (R Z2345 u110 110) u111 111),Z7496,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3384⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5138,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),Z6620,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R Z7651 u21 21) u85 85),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3637⟩⟩,⟨⟨⟨Z165,Z3883,Z165,Z165⟩,⟨(R u32 Z1212 32),Z5645,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1992,Z6970,Z1992,Z1992⟩,(R u51 Z3004 51)⟩,⟨⟨Z356,Z4434,Z356,Z356⟩,⟨Z1403,Z5990,Z1403,Z1403⟩,⟨(R u99 Z2217 99),Z7306,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3182⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4875,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),Z6332,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2406 48),Z7524,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3445⟩,⟨⟨Z920,Z5183,Z920,Z920⟩,⟨(R (R Z1762 u66 66) u97 97),Z6718,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2764,Z7689,Z2764,Z2764⟩,Z3688⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4074,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1254,Z5723,Z1254,Z1254⟩,⟨(R u48 Z2038 48),Z7055,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3051 u115 115) u121 121)⟩,⟨⟨Z404,Z4526,Z404,Z404⟩,⟨(R u32 Z1425 32),Z6052,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2254 48),Z7355,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u119 Z3252 119)⟩,⟨⟨(R Z694 u10 10),Z5055,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1582 32),Z6430,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2482 112),(R (R Z7568 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3495⟩,⟨⟨Z989,Z5253,Z989,Z989⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6771,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z2784,Z7848,Z2784,Z2784⟩,Z3733⟩⟩,⟨⟨⟨Z287,Z4206,Z287,Z287⟩,⟨(R u74 Z1336 74),Z5812,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2074 112),Z7099,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3108⟩,⟨⟨Z529,Z4662,Z529,Z529⟩,⟨Z1472,Z6120,Z1472,Z1472⟩,⟨Z2295,(R (R Z7427 u21 21) u85 85),Z2295,Z2295⟩,Z3323⟩,⟨⟨Z742,Z5072,Z742,Z742⟩,⟨(R u32 Z1636 32),(R (R Z6482 u21 21) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2557 113),Z7616,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3560⟩,⟨⟨Z1036,Z5293,Z1036,Z1036⟩,⟨Z1912,Z6815,Z1912,Z1912⟩,(R u119 (R Z2838 u115 115) 119),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3870,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1173 u55 55),Z5501,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1956,Z6941,Z1956,Z1956⟩,Z2985⟩,⟨⟨Z335,Z4334,Z335,Z335⟩,⟨Z1383,Z5934,Z1383,Z1383⟩,⟨Z2170,Z7135,Z2170,Z2170⟩,(R Z3156 u121 121)⟩,⟨⟨(R u74 Z593 74),Z4763,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1522 32),Z6276,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),(R (R Z7501 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3395⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5142,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,Z6644,Z1723,Z1723⟩,⟨(R u113 Z2713 113),(R (R Z7665 u21 21) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3656⟩⟩,⟨⟨⟨Z187,Z3974,Z187,Z187⟩,⟨(R u32 Z1219 32),Z5661,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u99 Z2004 99),(R (R Z6975 u21 21) u85 85),(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z3009⟩,⟨⟨Z366,Z4470,Z366,Z366⟩,⟨Z1407,Z6004,Z1407,Z1407⟩,⟨Z2225,Z7313,Z2225,Z2225⟩,Z3202⟩,⟨⟨Z652,Z4906,Z652,Z652⟩,⟨(R u96 Z1560 96),Z6362,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2410 48),Z7530,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3451⟩,⟨⟨(R Z932 u66 66),Z5189,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6726,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨Z2771,Z7711,Z2771,Z2771⟩,Z3703⟩⟩,⟨⟨⟨Z262,Z4094,Z262,Z262⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5743,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z7063,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3075⟩,⟨⟨(R u74 Z501 74),Z4542,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1432 32),Z6064,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),Z7404,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u74 Z703 74),Z5059,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1602 96),Z6446,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R (R Z7575 u21 21) u85 85),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,Z3509⟩,⟨⟨Z1018,Z5260,Z1018,Z1018⟩,⟨(R u116 Z1864 116),(R (R Z6794 u21 21) u85 85),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u119 Z2816 119),Z3760⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4226,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u74 Z1341 74),Z5816,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7105,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨(R Z538 u9 9),Z4686,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1485,Z6132,Z1485,Z1485⟩,⟨Z2312,(R (R Z7433 u21 21) u85 85),Z2312,Z2312⟩,Z3328⟩,⟨⟨Z747,Z5097,Z747,Z747⟩,⟨(R u96 Z1644 96),(R (R Z6492 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 Z2666 116),(R (R Z7633 u21 21) u85 85),(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3572⟩,⟨⟨Z1115,Z5305,Z1115,Z1115⟩,⟨(R Z1923 u97 97),(R (R Z6819 u21 21) u85 85),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R Z2864 u55 55),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1138,Z5368,Z1138,Z1138⟩,⟨Z1931,(R (R Z6827 u21 21) u85 85),Z1931,Z1931⟩,(R u119 (R u116 Z2872 116) 119)⟩,⟨⟨Z300,Z4258,Z300,Z300⟩,⟨(R u74 Z1350 74),Z5852,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7111 u21 21) u85 85),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3133⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4714,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1508,Z6158,Z1508,Z1508⟩,⟨Z2338,Z7480,Z2338,Z2338⟩,Z3339⟩,⟨⟨Z771,Z5107,Z771,Z771⟩,⟨(R u96 Z1649 96),Z6544,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 Z2672 116),(R (R Z7641 u21 21) u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3617⟩⟩,⟨⟨⟨Z152,Z3875,Z152,Z152⟩,⟨(R u119 Z1194 119),Z5540,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1969,Z6956,Z1969,Z1969⟩,(R Z2993 u121 121)⟩,⟨⟨(R Z347 u67 67),Z4378,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1395,Z5958,Z1395,Z1395⟩,⟨(R u74 Z2182 74),Z7164,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3166⟩,⟨⟨Z616,Z4779,Z616,Z616⟩,⟨(R u32 Z1533 32),Z6290,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),(R (R Z7509 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5147,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6686,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2748,(R (R Z7672 u21 21) u85 85),Z2748,Z2748⟩,Z3666⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4006,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1236 96),Z5692,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 (R u99 Z2015 99) 119),Z6982,(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,Z3032⟩,⟨⟨Z380,Z4490,Z380,Z380⟩,⟨Z1412,Z6024,Z1412,Z1412⟩,⟨(R Z2238 u111 111),(R (R Z7333 u21 21) u85 85),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3211⟩,⟨⟨(R Z666 u73 73),Z4932,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1575 32),Z6400,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2461 48),Z7547,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3460⟩,⟨⟨(R u51 Z945 51),Z5213,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R Z1844 u52 52),Z6740,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2777,Z7753,Z2777,Z2777⟩,Z3715⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4122,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R (R Z1306 u73 73) u121 121),Z5752,(R (R Z1306 u73 73) u121 121),(R (R Z1306 u73 73) u121 121)⟩,⟨(R u112 Z2061 112),(R (R Z7083 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u116 Z3086 116)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4602,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1450 96),Z6094,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),Z7416,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z735,Z5065,Z735,Z735⟩,⟨(R u96 Z1607 96),(R (R Z6462 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7592,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3528⟩,⟨⟨(R u116 Z1024 116),Z5265,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6803,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u119 Z2827 119),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1143 u85 85),Z5453,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1941,Z6860,Z1941,Z1941⟩,Z2958⟩,⟨⟨Z310,Z4278,Z310,Z310⟩,⟨Z1360,Z5865,Z1360,Z1360⟩,⟨Z2138,(R (R Z7117 u21 21) u85 85),Z2138,Z2138⟩,Z3141⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4733,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1515,Z6168,Z1515,Z1515⟩,⟨(R (R Z2342 u110 110) u111 111),Z7491,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3359⟩,⟨⟨(R Z775 u111 111),Z5132,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u96 Z1653 96),Z6566,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R Z7647 u21 21) u85 85),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3632⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,⟨(R u32 Z1206 32),Z5597,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1975 u110 110),Z6964,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z2997 u121 121)⟩,⟨⟨(R Z352 u67 67),Z4402,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1400,(R (R Z5982 u21 21) u85 85),Z1400,Z1400⟩,⟨Z2205,(R (R Z7295 u21 21) u85 85),Z2205,Z2205⟩,Z3177⟩,⟨⟨Z628,Z4843,Z628,Z628⟩,⟨(R u96 Z1547 96),Z6322,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2403 48),Z7514,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3437⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5167,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1755,Z6708,Z1755,Z1755⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7685 u21 21) u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4054,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1244 96),Z5707,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2030,Z7017,Z2030,Z2030⟩,(R (R Z3047 u115 115) u121 121)⟩,⟨⟨Z392,Z4514,Z392,Z392⟩,⟨(R u32 Z1419 32),Z6046,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2248 48),(R (R Z7340 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3236 u55 55)⟩,⟨⟨Z671,Z5007,Z671,Z671⟩,⟨(R u32 Z1579 32),Z6418,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2468 48),Z7564,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3465⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5236,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u99 Z1851 99),Z6765,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2781,Z7815,Z2781,Z2781⟩,Z3721⟩⟩,⟨⟨⟨Z281,Z4154,Z281,Z281⟩,⟨Z1314,Z5801,Z1314,Z1314⟩,⟨(R u112 Z2070 112),(R (R Z7095 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u116 Z3098 116)⟩,⟨⟨Z518,Z4618,Z518,Z518⟩,⟨(R u96 Z1457 96),Z6110,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),(R (R Z7423 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3318⟩,⟨⟨Z739,Z5069,Z739,Z739⟩,⟨(R u32 Z1629 32),(R (R Z6468 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2553 113),Z7611,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3553⟩,⟨⟨(R u116 Z1031 116),Z5280,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1905,Z6808,Z1905,Z1905⟩,(R u119 (R Z2834 u115 115) 119),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1147,Z5479,Z1147,Z1147⟩,⟨Z1951,Z6896,Z1951,Z1951⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨(R Z326 u5 5),Z4314,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1375,Z5872,Z1375,Z1375⟩,⟨(R Z2162 u10 10),Z7123,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R Z3153 u121 121)⟩,⟨⟨(R Z588 u10 10),Z4754,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1519,Z6252,Z1519,Z1519⟩,⟨(R Z2346 u110 110),Z7498,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3392⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5139,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z6622,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 Z2680 116),(R (R Z7660 u21 21) u85 85),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3639⟩⟩,⟨⟨⟨Z184,Z3884,Z184,Z184⟩,⟨(R u32 Z1215 32),Z5649,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1999 u35 35),(R (R Z6971 u21 21) u85 85),(R Z1999 u35 35),(R Z1999 u35 35)⟩,Z3005⟩,⟨⟨Z357,Z4442,Z357,Z357⟩,⟨Z1404,Z5992,Z1404,Z1404⟩,⟨Z2219,(R (R Z7308 u21 21) u85 85),Z2219,Z2219⟩,Z3184⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4900,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),Z6340,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2407 48),Z7526,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3446⟩,⟨⟨Z922,Z5184,Z922,Z922⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6719 u21 21) u85 85),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2768,Z7690,Z2768,Z2768⟩,Z3697⟩⟩,⟨⟨⟨Z247,Z4078,Z247,Z247⟩,⟨Z1255,Z5727,Z1255,Z1255⟩,⟨(R u48 Z2039 48),(R (R Z7056 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3052⟩,⟨⟨Z405,Z4530,Z405,Z405⟩,⟨(R u32 Z1426 32),(R (R Z6054 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2255 48),Z7370,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u119 Z3255 119)⟩,⟨⟨Z695,Z5056,Z695,Z695⟩,⟨(R u96 Z1599 96),Z6432,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2483 112),(R (R Z7570 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3496⟩,⟨⟨Z992,Z5257,Z992,Z992⟩,⟨(R u116 Z1856 116),(R (R Z6781 u21 21) u85 85),(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2785,Z3756⟩⟩,⟨⟨⟨Z288,Z4210,Z288,Z288⟩,⟨Z1337,Z5813,Z1337,Z1337⟩,⟨(R u112 Z2076 112),Z7100,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3109⟩,⟨⟨Z531,Z4666,Z531,Z531⟩,⟨Z1476,(R (R Z6122 u21 21) u85 85),Z1476,Z1476⟩,⟨Z2304,(R (R Z7429 u21 21) u85 85),Z2304,Z2304⟩,Z3325⟩,⟨⟨Z743,Z5077,Z743,Z743⟩,⟨(R u32 Z1638 32),(R (R Z6484 u21 21) u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2558 113),Z7617,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3561⟩,⟨⟨Z1095,Z5298,Z1095,Z1095⟩,⟨(R Z1918 u97 97),Z6816,(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u119 (R Z2839 u115 115) 119),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3871,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u119 Z1181 119),Z5505,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1957,(R (R Z6947 u21 21) u85 85),Z1957,Z1957⟩,Z2988⟩,⟨⟨Z336,Z4354,Z336,Z336⟩,⟨Z1388,Z5943,Z1388,Z1388⟩,⟨(R u74 Z2171 74),Z7145,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R Z3157 u121 121)⟩,⟨⟨(R u74 Z595 74),Z4767,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1523 32),Z6282,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),(R (R Z7502 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5143,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1725,Z6646,Z1725,Z1725⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z7666 u21 21) u85 85),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3658⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3978,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),Z5671,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2006 119),(R (R Z6977 u21 21) u85 85),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u51 Z3017 51)⟩,⟨⟨Z372,Z4474,Z372,Z372⟩,⟨Z1408,Z6012,Z1408,Z1408⟩,⟨(R u99 Z2229 99),Z7319,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3206⟩,⟨⟨Z653,Z4910,Z653,Z653⟩,⟨(R u96 Z1561 96),Z6370,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2411 48),Z7539,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3452⟩,⟨⟨(R Z933 u66 66),Z5192,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z6732,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨Z2773,Z7716,Z2773,Z2773⟩,Z3704⟩⟩,⟨⟨⟨Z263,Z4098,Z263,Z263⟩,⟨Z1281,Z5744,Z1281,Z1281⟩,⟨(R u48 Z2047 48),Z7069,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3077 u52 52)⟩,⟨⟨(R u74 Z504 74),Z4550,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1440 96),Z6076,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2266,Z7410,Z2266,Z2266⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z705,Z5060,Z705,Z705⟩,⟨(R u96 Z1603 96),(R (R Z6450 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2507 113),(R (R Z7576 u21 21) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3510⟩,⟨⟨(R u116 Z1019 116),Z5261,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1871,Z6795,Z1871,Z1871⟩,(R u119 Z2817 119),Z3761⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4230,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1342,Z5834,Z1342,Z1342⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7106,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨Z544,Z4698,Z544,Z544⟩,⟨Z1498,Z6142,Z1498,Z1498⟩,⟨Z2313,Z7437,Z2313,Z2313⟩,Z3331⟩,⟨⟨Z748,Z5100,Z748,Z748⟩,⟨(R u96 Z1645 96),Z6496,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 Z2668 116),(R (R Z7635 u21 21) u85 85),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3613⟩,⟨⟨(R Z1119 u21 21),Z5306,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1924,(R (R Z6821 u21 21) u85 85),Z1924,Z1924⟩,(R (R Z2865 u52 52) u55 55),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z3858,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨Z1139,Z5389,Z1139,Z1139⟩,⟨Z1934,(R (R Z6828 u21 21) u85 85),Z1934,Z1934⟩,(R u119 (R u116 Z2873 116) 119)⟩,⟨⟨Z305,Z4266,Z305,Z305⟩,⟨(R u74 Z1352 74),Z5859,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7113 u21 21) u85 85),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3134⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4718,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1511,Z6160,Z1511,Z1511⟩,⟨Z2339,Z7482,Z2339,Z2339⟩,Z3341⟩,⟨⟨(R Z772 u111 111),Z5110,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u96 Z1650 96),Z6552,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 Z2673 116),(R (R Z7642 u21 21) u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3618⟩⟩,⟨⟨⟨Z158,Z3876,Z158,Z158⟩,⟨(R Z1195 u85 85),Z5541,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1971 u110 110),Z6958,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R Z2994 u121 121)⟩,⟨⟨(R Z348 u67 67),Z4382,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1397,Z5968,Z1397,Z1397⟩,⟨(R Z2183 u110 110),Z7165,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3167⟩,⟨⟨Z618,Z4799,Z618,Z618⟩,⟨(R u32 Z1534 32),(R (R Z6302 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2363 48),(R (R Z7510 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3433⟩,⟨⟨Z883,Z5152,Z883,Z883⟩,⟨(R (R Z1736 u33 33) u50 50),Z6688,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2749,(R (R Z7679 u21 21) u85 85),Z2749,Z2749⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4014,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1238 96),Z5700,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u99 Z2016 99),Z6994,(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z3035⟩,⟨⟨Z383,Z4494,Z383,Z383⟩,⟨Z1413,Z6026,Z1413,Z1413⟩,⟨Z2242,(R (R Z7335 u21 21) u85 85),Z2242,Z2242⟩,(R Z3233 u55 55)⟩,⟨⟨(R Z667 u73 73),Z4957,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1576 32),(R (R Z6402 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2462 48),Z7550,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3462⟩,⟨⟨(R u51 Z956 51),Z5217,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6743,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨Z2778,Z7768,Z2778,Z2778⟩,Z3716⟩⟩,⟨⟨⟨Z275,Z4126,Z275,Z275⟩,⟨Z1307,Z5760,Z1307,Z1307⟩,⟨(R u112 Z2064 112),Z7088,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u116 Z3087 116)⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4606,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1451 96),Z6096,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),Z7418,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z736,Z5066,Z736,Z736⟩,⟨(R u96 Z1608 96),(R (R Z6463 u21 21) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7605,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3534⟩,⟨⟨(R u116 Z1025 116),Z5266,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6804,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u119 Z2828 119),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1144 u85 85),Z5459,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1943,Z6875,Z1943,Z1943⟩,Z2959⟩,⟨⟨Z318,Z4298,Z318,Z318⟩,⟨Z1362,Z5866,Z1362,Z1362⟩,⟨Z2141,Z7118,Z2141,Z2141⟩,Z3147⟩,⟨⟨Z565,Z4736,Z565,Z565⟩,⟨(R Z1516 u85 85),Z6240,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R (R Z2343 u110 110) u111 111),Z7493,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3372⟩,⟨⟨Z777,Z5133,Z777,Z777⟩,⟨(R u96 Z1654 96),Z6602,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R (R Z7649 u21 21) u85 85),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3633⟩⟩,⟨⟨⟨Z163,Z3880,Z163,Z163⟩,⟨(R u32 Z1209 32),Z5603,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1976 u110 110),Z6968,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2998⟩,⟨⟨Z353,Z4410,Z353,Z353⟩,⟨Z1401,(R (R Z5984 u21 21) u85 85),Z1401,Z1401⟩,⟨Z2212,Z7302,Z2212,Z2212⟩,Z3180⟩,⟨⟨Z634,Z4848,Z634,Z634⟩,⟨(R u96 Z1548 96),Z6324,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2404 48),Z7515,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3439⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5173,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6713,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7686 u21 21) u85 85),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4058,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1245 96),Z5712,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2032 48),Z7028,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z3049 u115 115) u121 121)⟩,⟨⟨Z401,Z4518,Z401,Z401⟩,⟨(R u32 Z1420 32),Z6048,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2249 48),(R (R Z7341 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u119 Z3248 119)⟩,⟨⟨Z679,Z5028,Z679,Z679⟩,⟨(R u32 Z1580 32),Z6422,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2471 48),Z7565,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3488⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5242,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6766,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨Z2782,Z7816,Z2782,Z2782⟩,Z3724⟩⟩,⟨⟨⟨Z282,Z4170,Z282,Z282⟩,⟨Z1316,Z5807,Z1316,Z1316⟩,⟨(R u112 Z2071 112),Z7096,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3101⟩,⟨⟨Z519,Z4630,Z519,Z519⟩,⟨(R u96 Z1458 96),Z6112,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),(R (R Z7424 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3319⟩,⟨⟨Z740,Z5070,Z740,Z740⟩,⟨(R u32 Z1632 32),(R (R Z6474 u21 21) u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2555 113),Z7613,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3557⟩,⟨⟨(R u116 Z1034 116),Z5284,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1906,Z6810,Z1906,Z1906⟩,(R u119 (R Z2835 u115 115) 119),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,Z5480,Z1148,Z1148⟩,⟨Z1953,(R (R Z6920 u21 21) u85 85),Z1953,Z1953⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z330,Z4326,Z330,Z330⟩,⟨Z1376,Z5879,Z1376,Z1376⟩,⟨Z2164,Z7130,Z2164,Z2164⟩,(R Z3154 u121 121)⟩,⟨⟨Z590,Z4757,Z590,Z590⟩,⟨(R u32 Z1520 32),Z6256,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),Z7499,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5140,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z6624,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z7662 u21 21) u85 85),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3641⟩⟩,⟨⟨⟨Z185,Z3885,Z185,Z185⟩,⟨(R u32 Z1216 32),Z5652,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2001 u55 55),(R (R Z6972 u21 21) u85 85),(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z3006⟩,⟨⟨Z359,Z4446,Z359,Z359⟩,⟨Z1405,Z5998,Z1405,Z1405⟩,⟨(R u99 Z2223 99),Z7310,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3189⟩,⟨⟨Z647,Z4903,Z647,Z647⟩,⟨(R u96 Z1558 96),(R (R Z6354 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2408 48),Z7528,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3447⟩,⟨⟨Z927,Z5185,Z927,Z927⟩,⟨(R u99 Z1796 99),Z6720,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2769,Z7696,Z2769,Z2769⟩,Z3699⟩⟩,⟨⟨⟨Z258,Z4082,Z258,Z258⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5733,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),Z7058,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3055⟩,⟨⟨(R u74 Z497 74),Z4534,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1430 32),(R (R Z6056 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),(R (R Z7399 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3260 u111 111)⟩,⟨⟨(R Z697 u10 10),Z5057,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1600 96),Z6440,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2484 112),(R (R Z7571 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3500⟩,⟨⟨Z1010,Z5258,Z1010,Z1010⟩,⟨(R u116 Z1860 116),Z6792,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2786,Z3758⟩⟩,⟨⟨⟨Z289,Z4214,Z289,Z289⟩,⟨(R u74 Z1339 74),Z5814,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2083,Z7102,Z2083,Z2083⟩,Z3115⟩,⟨⟨(R Z533 u9 9),Z4670,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1478,(R (R Z6124 u21 21) u85 85),Z1478,Z1478⟩,⟨Z2305,(R (R Z7431 u21 21) u85 85),Z2305,Z2305⟩,Z3326⟩,⟨⟨Z744,Z5083,Z744,Z744⟩,⟨(R u32 Z1642 32),(R (R Z6488 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7624,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3564⟩,⟨⟨Z1113,Z5303,Z1113,Z1113⟩,⟨(R Z1920 u97 97),Z6817,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2840,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3872,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u119 Z1184 119),Z5507,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1960,Z6949,Z1960,Z1960⟩,Z2989⟩,⟨⟨Z341,Z4362,Z341,Z341⟩,⟨Z1389,Z5951,Z1389,Z1389⟩,⟨(R u74 Z2172 74),Z7149,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3158⟩,⟨⟨Z600,Z4769,Z600,Z600⟩,⟨(R u32 Z1530 32),Z6284,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2359 48),(R (R Z7504 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5144,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1730,Z6648,Z1730,Z1730⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z7668 u21 21) u85 85),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3986,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1229 96),Z5678,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 (R u99 Z2009 99) 119),(R (R Z6979 u21 21) u85 85),(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,Z3018⟩,⟨⟨Z377,Z4478,Z377,Z377⟩,⟨Z1409,Z6018,Z1409,Z1409⟩,⟨(R u99 Z2230 99),(R (R Z7320 u21 21) u85 85),(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R Z3207 u110 110)⟩,⟨⟨Z654,Z4912,Z654,Z654⟩,⟨Z1572,Z6384,Z1572,Z1572⟩,⟨(R u48 Z2456 48),Z7543,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3454⟩,⟨⟨(R Z934 u66 66),Z5197,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z6735,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨Z2774,Z7717,Z2774,Z2774⟩,Z3706⟩⟩,⟨⟨⟨Z267,Z4102,Z267,Z267⟩,⟨(R Z1301 u73 73),Z5745,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R u48 Z2048 48),(R (R Z7070 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3078 u52 52)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4570,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1444 96),Z6084,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),(R (R Z7411 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u74 Z714 74),Z5062,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1604 96),(R (R Z6452 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2510 113),(R (R Z7577 u21 21) u85 85),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3512⟩,⟨⟨Z1021,Z5262,Z1021,Z1021⟩,⟨Z1873,Z6796,Z1873,Z1873⟩,(R u119 Z2821 119),Z3762⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4234,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u74 Z1343 74),Z5837,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7107 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R Z3128 u57 57)⟩,⟨⟨Z545,Z4702,Z545,Z545⟩,⟨Z1499,Z6144,Z1499,Z1499⟩,⟨Z2314,Z7439,Z2314,Z2314⟩,Z3333⟩,⟨⟨Z749,Z5101,Z749,Z749⟩,⟨(R u96 Z1646 96),Z6508,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 Z2669 116),(R (R Z7636 u21 21) u85 85),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3614⟩,⟨⟨Z1121,Z5309,Z1121,Z1121⟩,⟨Z1925,(R (R Z6822 u21 21) u85 85),Z1925,Z1925⟩,(R Z2866 u52 52),Z3842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28812 ok28812)
