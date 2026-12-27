import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s39766 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3539291) (lf 1125977980355657742) (lf 2113540)) (node (lf 31338833174537) (lf 7600770206279531741200) (lf 1126015363751493670) (lf 31338833174537)) (node (lf 129207314784459) (lf 6862999537914772619308) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574767) (lf 909815645750247450) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552835723) (lf 927831143100301328) (lf 891802890870751252) (lf 112711552835723)) (node (lf 11879686313) (lf 6420223625954293252120) (lf 11879686313) (lf 11879686313)) (node (lf 50033618231379) (lf 7896134305132256542774) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259286072) (lf 1157559258746617938) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 46731190509573) (lf 927833893154439208) (lf 7248068630) (lf 46731190509573)) (node (lf 16711622825) (lf 9150512885654113337368) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 137449759055994) (lf 5973385241) (lf 5973385241)) (node (lf 3162371) (lf 693629116653715464) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 1116994973108994106) (lf 945840591525789722) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 6862945487022662680606) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 909815644944941070) (lf 6376087631) (lf 6376087631)) (node (lf 3211559) (lf 1098955282677137420) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3309935) (lf 9224110705267177717774) (lf 13355786375)) (node (lf 3288703013) (lf 6862972500923845558288) (lf 9224281872839343685702) (lf 3288703013)) (node (lf 114912724082829) (lf 7600869301964008489006) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846348531) (lf 90170758905892) (lf 16846348531) (lf 16846348531))) (node (node (lf 1216014783430770703) (lf 900809545872900120) (lf 909835981346619412) (lf 1216014783430770703)) (node (lf 3557072917) (lf 7527046284777389129752) (lf 3557072917) (lf 3557072917)) (node (lf 1089990970954113170) (lf 8855364999165921312826) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204713140467) (lf 1108019659557224564) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 31337759301653) (lf 963864889196724268) (lf 1107996566926999574) (lf 31337759301653)) (node (lf 137451705688218) (lf 6862900449926877265948) (lf 137451705688218) (lf 137451705688218)) (node (lf 51133398278219) (lf 909815644542287880) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522821) (lf 74774172975112) (lf 3522821) (lf 3522821))) (node (node (lf 52228882882575) (lf 1144026466477916236) (lf 90167201546276) (lf 52228882882575)) (node (lf 14295867593) (lf 8855220868584682405918) (lf 14295867593) (lf 14295867593)) (node (lf 1810649) (lf 141297579147284) (lf 1810649) (lf 1810649)) (node (lf 3162419) (lf 7748371178268217606156) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92918464454791) (lf 3449251) (lf 909805197436993550) (lf 92918464454791)) (node (lf 846773498580074636) (lf 9371927853336512643088) (lf 9076743951245441122378) (lf 846773498580074636)) (node (lf 114912858300615) (lf 7896134300734210031662) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104933028053) (lf 134151224066086) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7600842271574581174410) (lf 900809546141335580) (lf 1108000964973576212) (lf 7600842271574581174410)) (node (lf 7986421815) (lf 6715425574329711493144) (lf 7986421815) (lf 7986421815)) (node (lf 1098999269854716114) (lf 9372026963314640552008) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727329366077) (lf 639585916427550728) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 50031738740763) (lf 1135002774548742190) (lf 1126035154961088534) (lf 50031738740763)) (node (lf 12685058221) (lf 7895981168451274506268) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855819) (lf 88520081457164) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490065) (lf 945830695786921992) (lf 3490065) (lf 3490065))) (node (node (lf 270353) (lf 1135026963804553306) (lf 9224281854147646013476) (lf 270353)) (node (lf 118210990497927) (lf 9297996769550045495326) (lf 118210990497927) (lf 118210990497927)) (node (lf 133056612319394) (lf 135250735710228) (lf 133056612319394) (lf 133056612319394)) (node (lf 3227975) (lf 891789699415851020) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13624270987) (lf 3383707) (lf 7247937556) (lf 13624270987)) (node (lf 12752117902) (lf 6198817661073102192664) (lf 12752117902) (lf 12752117902)) (node (lf 5436448785) (lf 7896026217641687826484) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672215) (lf 1157560357452955718) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 114908697059465) (lf 900809546275553310) (lf 84669777526806) (lf 114908697059465)) (node (lf 3825655833) (lf 7379535382582227583000) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 9372026969911710318676) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711704186097745982) (lf 1125974681820758024) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6862900449933387776138) (lf 918834390481076278) (lf 1107970178647638042) (lf 6862900449933387776138)) (node (lf 8523341855) (lf 7822257242551085383708) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 1098966829160628236) (lf 6241820701) (lf 6241820701)) (node (lf 3244315) (lf 639588115450806284) (lf 3244315) (lf 3244315))) (node (node (lf 10773132750418941878276) (lf 5829873768000938803216) (lf 945864778902454310) (lf 10773132750418941878276)) (node (lf 14564270279) (lf 9371765736944066543656) (lf 14564270279) (lf 14564270279)) (node (lf 136354878521512) (lf 10805411862) (lf 136354878521512) (lf 136354878521512)) (node (lf 3359055) (lf 891790796242714638) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 7453178238191565750286) (lf 1204363)) (node (lf 11879653541) (lf 9371657637358869921808) (lf 137447141638182) (lf 11879653541)) (node (lf 1053962173398221003) (lf 8043618180232095678508) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 13503584177088541343790) (lf 88521021685786) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 112711552966797) (lf 1080953530431176720) (lf 90167335747604) (lf 112711552966797)) (node (lf 16174686377) (lf 7379454317788934766616) (lf 16174686377) (lf 16174686377)) (node (lf 185823505580115) (lf 8855401025763917086774) (lf 185823505580115) (lf 185823505580115)) (node (lf 16712130745) (lf 1157562557281550418) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182981059645284720644) (lf 1080956280485314600) (lf 137447141064726) (lf 10182981059645284720644)) (node (lf 516155) (lf 8043744270026546003992) (lf 516155) (lf 516155)) (node (lf 14564384981) (lf 725157614459142152) (lf 14564384981) (lf 14564384981)) (node (lf 3252619) (lf 7305649318299359805448) (lf 3252619) (lf 3252619))) (node (node (lf 990879889489084556) (lf 927851485340483656) (lf 1098962979259252762) (lf 990879889489084556)) (node (lf 2105535) (lf 6862963501421172195358) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 141296774512654) (lf 8523604055) (lf 8523604055)) (node (lf 3326247) (lf 738667307118805004) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271621) (lf 3441009) (lf 78072573640718) (lf 13745036271621)) (node (lf 7315234853) (lf 6863008529720864587792) (lf 108859034009670) (lf 7315234853)) (node (lf 14027432077) (lf 8855256906177794457646) (lf 14027432077) (lf 14027432077)) (node (lf 2007157) (lf 1107975679092113444) (lf 2007157) (lf 2007157))) (node (node (lf 96217938927759) (lf 981874339165716504) (lf 1098987168514752532) (lf 96217938927759)) (node (lf 93091568025198314593222676) (lf 6641611576436974796824) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610133) (lf 8043744288718243676218) (lf 64327403610133) (lf 64327403610133)) (node (lf 139105067032763) (lf 1157562559697469558) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 84628054252200188107210772) (lf 1135001675037114412) (lf 1098993765584617494) (lf 84628054252200188107210772)) (node (lf 4094124061) (lf 7822131141761518780444) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 141296371859464) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 7453376393276635529224) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550798350) (lf 1117005968225271886) (lf 1125990074983694372) (lf 86441664369572614550798350)) (node (lf 1736904) (lf 6862999530218191224862) (lf 1736904) (lf 1736904)) (node (lf 1777873) (lf 10804838420) (lf 1777873) (lf 1777873)) (node (lf 3309875) (lf 9076536751577721241612) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 945833994456023054) (lf 110511187435657)) (node (lf 7449485359) (lf 6198808653873847435288) (lf 9224480033421971603530) (lf 7449485359)) (node (lf 114363102478534) (lf 9298086850338686091310) (lf 114363102478534) (lf 114363102478534)) (node (lf 1135043461982863572) (lf 141304022384678) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9346855575561) (lf 963859940924637212) (lf 137447141638164) (lf 9346855575561)) (node (lf 7986405415) (lf 7896017195049270280216) (lf 7986405415) (lf 7986405415)) (node (lf 65426915254295) (lf 9298086866831360507980) (lf 65426915254295) (lf 65426915254295)) (node (lf 114852675792886373586534460) (lf 9002650693891923230728) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1270064576834289691) (lf 900818892459933748) (lf 7748371185964799000602) (lf 1270064576834289691)) (node (lf 16980091053) (lf 6862972507520915324956) (lf 16980091053) (lf 16980091053)) (node (lf 1126020867820241098) (lf 1157515273583230988) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3293461) (lf 9224317867551502254088) (lf 3293461) (lf 3293461))) (node (node (lf 1319057) (lf 1135043456478969976) (lf 9076743930354720194596) (lf 1319057)) (node (lf 1035941177416278150) (lf 8855364983772758523934) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023655) (lf 90170758299670) (lf 2023655) (lf 2023655)) (node (lf 3424585) (lf 9076707888363561631756) (lf 3424585) (lf 3424585)))) (node (node (node (lf 15944059559941) (lf 3539327) (lf 137447140933652) (lf 15944059559941)) (node (lf 3288719377) (lf 6715326495137909162008) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 8043744285419708792884) (lf 14027448525) (lf 14027448525)) (node (lf 135805995245751) (lf 1157540566511796298) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7674566190327676371080) (lf 963859941058854942) (lf 90162503909398) (lf 7674566190327676371080)) (node (lf 8120639541) (lf 7600959361861928157208) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270019068102) (lf 9150666042126304673878) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153061709118619838) (lf 891787497707847688) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 8043618171440365453450) (lf 981884785264377910) (lf 891797395863027738) (lf 8043618171440365453450)) (node (lf 17114325179) (lf 9150422815860589019164) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 141296773791758) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 9002650696090946486284) (lf 3391773) (lf 3391773))) (node (node (lf 98967590576290) (lf 6862891436130552741904) (lf 1107994367903711270) (lf 98967590576290)) (node (lf 14564270217) (lf 9150485872852442087464) (lf 14564270217) (lf 14564270217)) (node (lf 8389533805) (lf 134151224066070) (lf 8389533805) (lf 8389533805)) (node (lf 3227987) (lf 78072707710990) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 872488965) (lf 3539297) (lf 738668406764765198) (lf 872488965)) (node (lf 12416524425) (lf 7527046280379342618640) (lf 1108019656671526950) (lf 12416524425)) (node (lf 1053962173398212746) (lf 7600977387255553949740) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129856946225) (lf 1098966830100152346) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828892453707914) (lf 734172511369134104) (lf 108856349081620) (lf 918828892453707914)) (node (lf 20535754804) (lf 7895963151853741735960) (lf 20535754804) (lf 20535754804)) (node (lf 120410819158163) (lf 9298276005921082507318) (lf 120410819158163) (lf 120410819158163)) (node (lf 9445854497302812229816) (lf 135250735710316) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 47832447000599) (lf 783720904101576748) (lf 108859033698326) (lf 47832447000599)) (node (lf 8254873627) (lf 9372026936926361485336) (lf 8254873627) (lf 8254873627)) (node (lf 14564368585) (lf 88519813021704) (lf 14564368585) (lf 14564368585)) (node (lf 3318163) (lf 738665113061720072) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 1135017068199903304) (lf 1107970178648227866) (lf 1302559)) (node (lf 2105533) (lf 8043555122140730982430) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 1107974028549603342) (lf 8523603999) (lf 8523603999)) (node (lf 3195179) (lf 1107962482066112524) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133852209157) (lf 3539313) (lf 1125977980355788814) (lf 40133852209157)) (node (lf 90673421238059478307602444) (lf 9297996761853464100880) (lf 1098987168515080262) (lf 90673421238059478307602444)) (node (lf 44535523139655) (lf 7600896323561772761134) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121131061) (lf 111061479538726) (lf 8121131061) (lf 8121131061))) (node (node (lf 113811198697611) (lf 1144003925751349272) (lf 111057922768916) (lf 113811198697611)) (node (lf 1098981675520925860) (lf 7527055291976643887128) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12544308438262711230484) (lf 9150566947541339553850) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9372081034555501134042) (lf 630578717172793352) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 118757994471560) (lf 837765199141748782) (lf 134148204101654) (lf 118757994471560)) (node (lf 8389107765) (lf 9150296715071022415900) (lf 8389107765) (lf 8389107765)) (node (lf 67626072629275) (lf 1107974028146950152) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293453) (lf 9002902895471056437256) (lf 3293453) (lf 3293453))) (node (node (lf 87971601793166) (lf 981901277938794580) (lf 891802893555384356) (lf 87971601793166)) (node (lf 1468220762757857351) (lf 7379535385880762466334) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1712289) (lf 111061479538708) (lf 1712289) (lf 1712289)) (node (lf 3375425) (lf 945832893064986636) (lf 3375425) (lf 3375425)))) (node (node (node (lf 900803498022609030) (lf 3375485) (lf 1098956382189502478) (lf 900803498022609030)) (node (lf 4228243471) (lf 6862891440528599253016) (lf 9076897078030818508882) (lf 4228243471)) (node (lf 113813011087502) (lf 8855419035764380090414) (lf 113813011087502) (lf 113813011087502)) (node (lf 1135043461982617780) (lf 1157540566243360838) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 44531361882121) (lf 1134996726765027356) (lf 1126034055449444372) (lf 44531361882121)) (node (lf 12752191671) (lf 7527091320773662916632) (lf 12752191671) (lf 12752191671)) (node (lf 65426781003799) (lf 9150548944137946316878) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872513900345000124) (lf 738665108095533064) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 120407194837147) (lf 963869287243235380) (lf 9076536759274302636058) (lf 120407194837147)) (node (lf 4228341807) (lf 9371729701549977747484) (lf 4228341807) (lf 4228341807)) (node (lf 1126020317460381850) (lf 909815644810723340) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293463) (lf 1098953083654619144) (lf 3293463) (lf 3293463))) (node (node (lf 24741763391493) (lf 5829855753602429288464) (lf 1107975676206350372) (lf 24741763391493)) (node (lf 44535120453641) (lf 9298140884738121613342) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503794345) (lf 8657354774) (lf 15503794345) (lf 15503794345)) (node (lf 3195211) (lf 76973196804108) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42334217805837) (lf 756694357259911184) (lf 909811792090447892) (lf 42334217805837)) (node (lf 7583703085) (lf 7600770210677578252312) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 9372080995515052818484) (lf 14027432137) (lf 14027432137)) (node (lf 9372063017957968363734) (lf 1098989370558283850) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14161240211) (lf 1134996726899245086) (lf 90167201529878) (lf 14161240211)) (node (lf 12416639157) (lf 8855337958876459368472) (lf 12416639157) (lf 12416639157)) (node (lf 135254360342726) (lf 9372026973210245202010) (lf 135254360342726) (lf 135254360342726)) (node (lf 1056895) (lf 74774172844040) (lf 1056895) (lf 1056895))) (node (node (lf 33537051025429) (lf 1144014371850010678) (lf 9224263834251578359834) (lf 33537051025429)) (node (lf 12819226783) (lf 8855364982673246896156) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 693632416597884942) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 693631310173995020) (lf 3522845) (lf 3522845))) (node (node (lf 161631296618535) (lf 8043483056850111528976) (lf 111058056986662) (lf 161631296618535)) (node (lf 1663051) (lf 9372080988917983051816) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 135248588226582) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375445) (lf 693632409685639182) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 2483134469) (lf 3211631) (lf 738668411462385678) (lf 2483134469)) (node (lf 19998818348) (lf 8043555114444149587984) (lf 909835983628353606) (lf 19998818348)) (node (lf 59928551710733) (lf 9371873825534146887724) (lf 59928551710733) (lf 59928551710733)) (node (lf 140753663295664) (lf 90170758316068) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 43432789811215) (lf 783715955561054232) (lf 7382286356) (lf 43432789811215)) (node (lf 3825639461) (lf 9297915701458217795608) (lf 3825639461) (lf 3825639461)) (node (lf 1089990970954121427) (lf 8043699252721969889338) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 68727731871803) (lf 141303619682414) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1252047979033067543) (lf 900814494413422636) (lf 945866977925742614) (lf 1252047979033067543)) (node (lf 137451705696443) (lf 6346391615862070296604) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564270233) (lf 88519813152776) (lf 14564270233) (lf 14564270233)) (node (lf 3449251) (lf 891787497707978760) (lf 3449251) (lf 3449251))) (node (node (lf 34636696870927) (lf 981896879892283468) (lf 9224480007033692536858) (lf 34636696870927)) (node (lf 1450145) (lf 6715398556030482104350) (lf 1450145) (lf 1450145)) (node (lf 761889) (lf 10804707348) (lf 761889) (lf 761889)) (node (lf 3326251) (lf 9224065668171392303116) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926016521) (lf 3309943) (lf 9076689875064563744782) (lf 40134926016521)) (node (lf 103365905588388) (lf 8043708236831480463376) (lf 9224480031222948347974) (lf 103365905588388)) (node (lf 61029271330887) (lf 9297996778346138517550) (lf 61029271330887) (lf 61029271330887)) (node (lf 68727329169461) (lf 10805411878) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113811198828687) (lf 783715955829489692) (lf 1126010965704917012) (lf 113811198828687)) (node (lf 1098981675520925860) (lf 8043564126041450856472) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134705007206611) (lf 9298239979323086733370) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298289549712696230074) (lf 9076428662987640897544) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269787) (lf 963865988708352046) (lf 135247849963542) (lf 1269787)) (node (lf 12685107381) (lf 7379454319987958022172) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439179) (lf 1157503178955145228) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375377) (lf 909801898767892488) (lf 3375377) (lf 3375377))) (node (node (lf 1318945) (lf 1080981569252753494) (lf 7748542328248197529636) (lf 1318945)) (node (lf 179226167328839) (lf 7896044219945569435678) (lf 179226167328839) (lf 179226167328839)) (node (lf 1892515) (lf 17247862804) (lf 1892515) (lf 1892515)) (node (lf 3506497) (lf 1107962482066243596) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597722763) (lf 3473789) (lf 90162369576980) (lf 9597722763)) (node (lf 12752126127) (lf 7895909108658213191704) (lf 1126035154961088620) (lf 12752126127)) (node (lf 7583965263) (lf 9372026949020989390894) (lf 7583965263) (lf 7583965263)) (node (lf 66528440148023) (lf 141300532625478) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907429036952849055752) (lf 783715955963707422) (lf 891797393312530454) (lf 82209907429036952849055752)) (node (lf 135252682408119) (lf 8043600154838469885976) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426780905495) (lf 9298239990318203011150) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243729007) (lf 74774038609928) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 120407194820755) (lf 1135006073083625524) (lf 945840589646381082) (lf 120407194820755)) (node (lf 4228309023) (lf 7896026204447548293148) (lf 4228309023) (lf 4228309023)) (node (lf 8389369947) (lf 88520082161676) (lf 8389369947) (lf 8389369947)) (node (lf 3424537) (lf 9224479997138087886856) (lf 3424537) (lf 3424537))) (node (node (lf 2751766533) (lf 7526956208386795044880) (lf 1125990074984284196) (lf 2751766533)) (node (lf 14564270279) (lf 9372080983420424912926) (lf 14564270279) (lf 14564270279)) (node (lf 16711753897) (lf 111061479538710) (lf 16711753897) (lf 16711753897)) (node (lf 3342667) (lf 1098955282677874700) (lf 3342667) (lf 3342667)))) (node (node (node (lf 95117487743115) (lf 819744752043212816) (lf 1098962979258581012) (lf 95117487743115)) (node (lf 11879702701) (lf 8855148807692109463576) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 8855274924974350483510) (lf 14027399313) (lf 14027399313)) (node (lf 9372063017957162926262) (lf 1157562556744679498) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 46731190542357) (lf 810740302842593320) (lf 1125990074983677974) (lf 46731190542357)) (node (lf 12416622761) (lf 7600977376260437671960) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 9372081032898448162936) (lf 8120901719) (lf 8120901719)) (node (lf 2105599) (lf 6051225685288554807304) (lf 2105599) (lf 2105599))) (node (node (lf 33537050976269) (lf 954865386523361338) (lf 9002920919765170602010) (lf 33537050976269)) (node (lf 516157) (lf 9298140883638609985564) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 78073982926862) (lf 14832738461) (lf 14832738461)) (node (lf 3473695) (lf 909804095509004300) (lf 3473695) (lf 3473695))) (node (node (lf 26940786663461) (lf 6346391609265000529936) (lf 115455969345574) (lf 26940786663461)) (node (lf 181425459019851) (lf 8043564137036567134252) (lf 181425459019851) (lf 181425459019851)) (node (lf 7315497005) (lf 88521021112346) (lf 7315497005) (lf 7315497005)) (node (lf 3424599) (lf 909805195020648462) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 1138823) (lf 3318163) (lf 6051225688587089690638) (lf 1138823)) (node (lf 10920724719606218145828) (lf 7895918111459421437968) (lf 7382859814) (lf 10920724719606218145828)) (node (lf 120410282221707) (lf 9371765739143089799212) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129856700463) (lf 1157536165243994138) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95118293082253) (lf 954852740864573456) (lf 909817289648668692) (lf 95118293082253)) (node (lf 11879686289) (lf 6641584554839210524696) (lf 11879686289) (lf 11879686289)) (node (lf 1522266157846528083) (lf 8855364996966898057270) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 13872528070710125068344) (lf 1108000967859552338) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 46732801187861) (lf 954855490918711336) (lf 7382286358) (lf 46732801187861)) (node (lf 16711622809) (lf 9298086838244058185752) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 725156514947497992) (lf 8120901705) (lf 8120901705)) (node (lf 3195139) (lf 693629116787933192) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736230924) (lf 1135009371618508858) (lf 9076743924857162055706) (lf 85837127663781805736230924)) (node (lf 1564857) (lf 7379454321087469649950) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 1157536164438687758) (lf 8523604059) (lf 8523604059)) (node (lf 3227943) (lf 1107962482066096140) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3342703) (lf 891790796242862094) (lf 13355835527)) (node (lf 7315267629) (lf 7527055287578597376016) (lf 945864780647383110) (lf 7315267629)) (node (lf 14832738507) (lf 6863008546213539004462) (lf 14832738507) (lf 14832738507)) (node (lf 16577880275) (lf 141298250924068) (lf 16577880275) (lf 16577880275))) (node (node (lf 87420906365063) (lf 927831143637172248) (lf 945864778902454292) (lf 87420906365063)) (node (lf 7852171301) (lf 7600833261072361553944) (lf 7852171301) (lf 7852171301)) (node (lf 1744981) (lf 9298086856935755857978) (lf 1744981) (lf 1744981)) (node (lf 140204713140459) (lf 1157560360539963508) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 48929945346069) (lf 981879287706239020) (lf 1126010965704917014) (lf 48929945346069)) (node (lf 1548349) (lf 7379409283991684235292) (lf 1548349) (lf 1548349)) (node (lf 67626206978131) (lf 945844441561317384) (lf 67626206978131) (lf 67626206978131)) (node (lf 3547567) (lf 1098953083654029320) (lf 3547567) (lf 3547567))) (node (node (lf 86440483642843358226989070) (lf 963883580894396494) (lf 90167335764004) (lf 86440483642843358226989070)) (node (lf 14228750536) (lf 9297942726354516951070) (lf 14228750536) (lf 14228750536)) (node (lf 1810641) (lf 90170758299668) (lf 1810641) (lf 1810641)) (node (lf 3195187) (lf 738667311950757900) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110510650499207) (lf 3473785) (lf 9002920913168100835342) (lf 110510650499207)) (node (lf 1433647) (lf 9372026932528314974224) (lf 111058057265226) (lf 1433647)) (node (lf 114912858300559) (lf 8043708253324154880046) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028021) (lf 141303619682342) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7600842271574581174406) (lf 918823944650850332) (lf 7382859796) (lf 7600842271574581174406)) (node (lf 65424767508503) (lf 7379508360984463310872) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 9372081006510169096264) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419772) (lf 7748272096877392019464) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1270046982769180699) (lf 1144009973803499566) (lf 738675003834531866) (lf 1270046982769180699)) (node (lf 12685058205) (lf 8043555121041219354652) (lf 12685058205) (lf 12685058205)) (node (lf 120410684874907) (lf 725164211797442572) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522833) (lf 945830695921139720) (lf 3522833) (lf 3522833))) (node (node (lf 1319071) (lf 1144034163059310682) (lf 945846088949710884) (lf 1319071)) (node (lf 118211393151111) (lf 9371783745845017919518) (lf 118211393151111) (lf 118211393151111)) (node (lf 958573) (lf 141303753916436) (lf 958573) (lf 958573)) (node (lf 3260743) (lf 9076689873965052117004) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13624369291) (lf 3408255) (lf 7382155284) (lf 13624369291)) (node (lf 1450033) (lf 6346391613663047041048) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 9371765743541136310324) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672183) (lf 1126008769299300422) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 114910844559503) (lf 918823944785068062) (lf 1098962979258581014) (lf 114910844559503)) (node (lf 8120639543) (lf 7600896311467144855576) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415315) (lf 9372081013107238862932) (lf 135804250415315) (lf 135804250415315)) (node (lf 115457138711701987074490430) (lf 693629111150755848) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8043492070650799079562) (lf 927841589735833654) (lf 1125984577425555482) (lf 8043492070650799079562)) (node (lf 12819325111) (lf 7896044218846057807900) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 1107974028415385612) (lf 8389369933) (lf 8389369933)) (node (lf 3277083) (lf 7305550241306580729868) (lf 3277083) (lf 3277083))) (node (node (lf 99517413531813) (lf 6346382602065745772560) (lf 108858899480614) (lf 99517413531813)) (node (lf 13490512009) (lf 8043618178033072422952) (lf 13490512009) (lf 13490512009)) (node (lf 136355549610152) (lf 17247862806) (lf 136355549610152) (lf 136355549610152)) (node (lf 3539279) (lf 909805195020632078) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335435) (lf 3473761) (lf 7748326143371455447054) (lf 1335435)) (node (lf 101716168319113) (lf 6420241635954756255760) (lf 134148204118054) (lf 101716168319113)) (node (lf 981897982156300426) (lf 8855274919476792344620) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1648386740299874350) (lf 141297579819034) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 774704907479523466) (lf 1116982327450206224) (lf 1098968476816801812) (lf 774704907479523466)) (node (lf 16174686353) (lf 7527028270378879615000) (lf 16174686353) (lf 16174686353)) (node (lf 185823505596499) (lf 9298122883533751631926) (lf 185823505596499) (lf 185823505596499)) (node (lf 16712114393) (lf 10805428332) (lf 16712114393) (lf 16712114393))) (node (node (lf 10182981059645553156100) (lf 1116985077504344104) (lf 909835981346619414) (lf 10182981059645553156100)) (node (lf 483355) (lf 9150548914451132366872) (lf 483355) (lf 483355)) (node (lf 14564384969) (lf 1157503178686709768) (lf 14564384969) (lf 14564384969)) (node (lf 3260675) (lf 7453223270889304653832) (lf 3260675) (lf 3260675))) (node (node (lf 990895282853224602) (lf 963880282359513160) (lf 1107970178648211482) (lf 990895282853224602)) (node (lf 1548473) (lf 7527046288075924013086) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 88520216395790) (lf 6376054815) (lf 6376054815)) (node (lf 3424553) (lf 76968364261388) (lf 3424553) (lf 3424553)))) (node (node (node (lf 22541129293829) (lf 3457393) (lf 78072707858446) (lf 22541129293829)) (node (lf 4094009357) (lf 9371765723749927010320) (lf 1098987168515063878) (lf 4094009357)) (node (lf 14832738445) (lf 9150404811357684154414) (lf 14832738445) (lf 14832738445)) (node (lf 8389599349) (lf 1107975676944629796) (lf 8389599349) (lf 8389599349))) (node (node (lf 113810124972175) (lf 1080953530968047640) (lf 1107994367903711252) (lf 113810124972175)) (node (lf 134702591025317) (lf 6715398552731947221016) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327672045589) (lf 9298122885732774887482) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204578791643) (lf 630578715964833800) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 84628054252200188107210760) (lf 1144008874291871788) (lf 1108000964973576214) (lf 84628054252200188107210760)) (node (lf 8389107771) (lf 7895918118056491204636) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694859) (lf 88519813742600) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293449) (lf 7748524298456525225992) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614550765582) (lf 1135020366734786638) (lf 7453376408669798318116) (lf 86441664369572614550765582)) (node (lf 1736908) (lf 7896017198347805163550) (lf 1736908) (lf 1736908)) (node (lf 2105561) (lf 17247289364) (lf 2105561) (lf 2105561)) (node (lf 3326259) (lf 9224110704167666089996) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 9224317870850037137422) (lf 110512261177481)) (node (lf 4228243495) (lf 6346382606463792283672) (lf 1108000964973789266) (lf 4228243495)) (node (lf 936862535504150670) (lf 9371873826633658515502) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1135043461982863540) (lf 909835987185123398) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 26939175854089) (lf 981874339434151964) (lf 134148204118036) (lf 26939175854089)) (node (lf 7986405399) (lf 8043591147639215128600) (lf 7986405399) (lf 7986405399)) (node (lf 52232641470535) (lf 8855419052257054507084) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067245789) (lf 9076437670186895654920) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 87421711769747) (lf 918833290969448500) (lf 738675008532152346) (lf 87421711769747)) (node (lf 16980091037) (lf 7527055294175667142684) (lf 16980091037) (lf 16980091037)) (node (lf 990912328639266970) (lf 88520081588236) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211543) (lf 74774173548552) (lf 3211543) (lf 3211543))) (node (node (lf 1351843) (lf 1144050655733727352) (lf 9224317882944665042980) (lf 1351843)) (node (lf 1035945575462789254) (lf 9298086841542593069086) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1892551) (lf 141298250317846) (lf 1892551) (lf 1892551)) (node (lf 3457353) (lf 945832894810177548) (lf 3457353) (lf 3457353)))) (node (node (node (lf 24740957921293) (lf 734170311808974864) (lf 738675003700232212) (lf 24740957921293)) (node (lf 7583703087) (lf 6862900447727854010392) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 9150548929844295155764) (lf 14027448521) (lf 14027448521)) (node (lf 140204310323415) (lf 141300801044554) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7674638256168252850316) (lf 981874339568369694) (lf 891802890870751254) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 7822320290746845429784) (lf 3825541145) (lf 3825541145)) (node (lf 118761685926086) (lf 9372026971011221946454) (lf 118761685926086) (lf 118761685926086)) (node (lf 140754603163838) (lf 909801896485765128) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 8043618172539877081226) (lf 1080963977066709046) (lf 891797395997245466) (lf 8043618172539877081226)) (node (lf 12819292335) (lf 9297996768450533867548) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 88520215674894) (lf 14832853197) (lf 14832853197)) (node (lf 3440925) (lf 9076437672385918910476) (lf 3440925) (lf 3440925))) (node (node (lf 30239724216359) (lf 7600761199080276983824) (lf 1126008766681628710) (lf 30239724216359)) (node (lf 1646729) (lf 9298059825442386935848) (lf 1646729) (lf 1646729)) (node (lf 7584194637) (lf 141303619682326) (lf 7584194637) (lf 7584194637)) (node (lf 3277139) (lf 1098956382188765198) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1409359877) (lf 3178861) (lf 7305649321597894688782) (lf 1409359877)) (node (lf 828759099802157192) (lf 7600833256674315042832) (lf 1126034055449444390) (lf 828759099802157192)) (node (lf 1679437) (lf 8043699245025388494892) (lf 1679437) (lf 1679437)) (node (lf 111225898279995991998988336) (lf 1107974029354909722) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 918828892453732493) (lf 734173610880778264) (lf 111055640772628) (lf 918828892453732493)) (node (lf 20535787572) (lf 8043537104443686584344) (lf 20535787572) (lf 20535787572)) (node (lf 133604958691475) (lf 9372062982216054931510) (lf 133604958691475) (lf 133604958691475)) (node (lf 2056315) (lf 141303753916524) (lf 2056315) (lf 2056315))) (node (node (lf 47832447049751) (lf 810742501865848876) (lf 1098987168514752534) (lf 47832447049751)) (node (lf 138001394393243) (lf 9372062965723380514840) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885013) (lf 141296371154952) (lf 16711885013) (lf 16711885013)) (node (lf 3326211) (lf 9002749773083725561864) (lf 3326211) (lf 3326211))) (node (node (lf 17044242358287) (lf 1144024267454660680) (lf 1125984577426145306) (lf 17044242358287)) (node (lf 1515697) (lf 8855211861385427648542) (lf 1515697) (lf 1515697)) (node (lf 778333) (lf 1157560353694859278) (lf 778333) (lf 778333)) (node (lf 3244331) (lf 6051225687487578062860) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134925950981) (lf 3211639) (lf 7748524301755060109326) (lf 40134925950981)) (node (lf 97318390243469) (lf 9371783738148436525072) (lf 1107994367904038982) (lf 97318390243469)) (node (lf 61028197556295) (lf 8043618181331607306286) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528305913909) (lf 141300800765990) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 96217938911367) (lf 734173611149213724) (lf 111058056986644) (lf 96217938911367)) (node (lf 134153036562613) (lf 7600842268271616311320) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564368595) (lf 9298140900131284402234) (lf 14564368595) (lf 14564368595)) (node (lf 9372081034555501134010) (lf 7305541231908302716936) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 118759605141657) (lf 900815593925050414) (lf 135247849947158) (lf 118759605141657)) (node (lf 4094009373) (lf 9297870667660967264284) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961290) (lf 1157560353292206088) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211535) (lf 9076689871766028861448) (lf 3211535) (lf 3211535))) (node (node (lf 104464343359642) (lf 1117009266760155220) (lf 9002902910864219226148) (lf 104464343359642)) (node (lf 1468220762757857351) (lf 7527109338470707314718) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1153042465383121056) (lf 141300800765972) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3408193) (lf 76973062012940) (lf 3408193) (lf 3408193)))) (node (node (node (lf 900812294115631238) (lf 3391869) (lf 1107963581578461198) (lf 900812294115631238)) (node (lf 7449468943) (lf 7379400274593406222360) (lf 9224480037820018114642) (lf 7449468943)) (node (lf 1712209) (lf 9298140893534214635566) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 108862456561734) (lf 2023543) (lf 2023543))) (node (node (lf 82208726765350394861289480) (lf 1144003926019784732) (lf 1126035154961088532) (lf 82208726765350394861289480)) (node (lf 135252682408119) (lf 7600878297068635340824) (lf 135252682408119) (lf 135252682408119)) (node (lf 65427317907527) (lf 9371909873022863589454) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153060609606779068) (lf 74769340989448) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 120407060603027) (lf 981883685752750132) (lf 9224110711864247484442) (lf 120407060603027)) (node (lf 4228341791) (lf 6862999529118679597084) (lf 4228341791) (lf 4228341791)) (node (lf 1810525) (lf 1157536164304470028) (lf 1810525) (lf 1810525)) (node (lf 3326231) (lf 1107960283043577864) (lf 3326231) (lf 3326231))) (node (node (lf 3020234789) (lf 6346364587667236257808) (lf 1125990074984267812) (lf 3020234789)) (node (lf 12101460473106039095304) (lf 9371927861033094037534) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16712081609) (lf 17247289366) (lf 16712081609) (lf 16712081609)) (node (lf 3244363) (lf 1098955282677858316) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9887652997286160605188) (lf 774708755769425936) (lf 945840589646282772) (lf 9887652997286160605188)) (node (lf 3288670225) (lf 7822131139562495524888) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 7600896327959819272246) (lf 16174948557) (lf 16174948557)) (node (lf 9372063017957968363702) (lf 1157559258209747018) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14094123155) (lf 1144003926154002462) (lf 90167335747606) (lf 14094123155)) (node (lf 12416639145) (lf 9150485864056349065240) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 9372081016405773746266) (lf 1777753) (lf 1777753)) (node (lf 1056893) (lf 1098953083653898248) (lf 1056893) (lf 1056893))) (node (node (lf 51129237069845) (lf 900822190994817082) (lf 7748542322750639390746) (lf 51129237069845)) (node (lf 17114325167) (lf 8043744272225569259548) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 1157509776159227918) (lf 16980353237) (lf 16980353237)) (node (lf 3359007) (lf 738667307118788620) (lf 3359007) (lf 3359007))) (node (node (lf 161631833489447) (lf 8855139796094808195088) (lf 1098989367538040870) (lf 161631833489447)) (node (lf 50033081294923) (lf 6862972516317008347180) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722466349) (lf 141303753916438) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391829) (lf 738668406630432782) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 2483200005) (lf 3244399) (lf 738668411596603406) (lf 2483200005)) (node (lf 19998916652) (lf 9297933711458680799248) (lf 909835983762571334) (lf 19998916652)) (node (lf 12249052440094493458444) (lf 9298140892434703007788) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577896691) (lf 141298250334244) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863553039) (lf 810737553325326360) (lf 134148203528212) (lf 43433863553039)) (node (lf 3825639445) (lf 9371702677753190219800) (lf 3825639445) (lf 3825639445)) (node (lf 981902380739747986) (lf 8855355991966666555450) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827243499579) (lf 135250735710318) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1252047979033116695) (lf 918828892922937388) (lf 111057922768918) (lf 1252047979033116695)) (node (lf 1126004373065261210) (lf 6420178592157042720796) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711884953) (lf 141296371286024) (lf 16711884953) (lf 16711884953)) (node (lf 3457285) (lf 909801896485896200) (lf 3457285) (lf 3457285))) (node (node (lf 52228882915343) (lf 1080976071694614604) (lf 891802890870767652) (lf 52228882915343)) (node (lf 2105521) (lf 6862972508620426952734) (lf 2105521) (lf 2105521)) (node (lf 1056857) (lf 17247158292) (lf 1056857) (lf 1056857)) (node (lf 3391789) (lf 738667307253137420) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 9224263827654508593166) (lf 40134926082057)) (node (lf 96768634421388) (lf 8855364976076177129488) (lf 945866979670638666) (lf 96768634421388)) (node (lf 61028197523471) (lf 9371783754641110941742) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852433461) (lf 17247862822) (lf 7852433461) (lf 7852433461))) (node (node (lf 6420178585566483398790) (lf 810737553593761820) (lf 115455969345556) (lf 6420178585566483398790)) (node (lf 1499191) (lf 9150368770466037219352) (lf 1499191) (lf 1499191)) (node (lf 16443416787) (lf 9372026955618059157562) (lf 16443416787) (lf 16443416787)) (node (lf 9372076526007534436538) (lf 639585915219591176) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 32437673631771) (lf 981880387217866798) (lf 137447141654550) (lf 32437673631771)) (node (lf 12685107373) (lf 6862963500321660567580) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139091) (lf 88520081440780) (lf 138003542139091) (lf 138003542139091)) (node (lf 3408145) (lf 909801898902110216) (lf 3408145) (lf 3408145))) (node (node (lf 270367) (lf 1117010366271782998) (lf 909817291930681380) (lf 270367)) (node (lf 118211393167559) (lf 8043618172535514284062) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990891) (lf 17247879188) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 1125976880844161036) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10403029131) (lf 3506557) (lf 2550317076) (lf 10403029131)) (node (lf 11812593806) (lf 8043483061248158040088) (lf 1126035154961088622) (lf 11812593806)) (node (lf 5436465169) (lf 9372062977818008420398) (lf 5436465169) (lf 5436465169)) (node (lf 69826975031351) (lf 1098987171535028294) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 79724190736521) (lf 810737553727979550) (lf 909811792090447894) (lf 79724190736521)) (node (lf 16510337207) (lf 9150404799263056248856) (lf 16510337207) (lf 16510337207)) (node (lf 103366625961301253300994070) (lf 9372026966613175435342) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827243728991) (lf 74774172827656) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 102815008776331) (lf 1144013272338382900) (lf 84669643407386) (lf 102815008776331)) (node (lf 8523341879) (lf 9371765730346996776988) (lf 8523341879) (lf 8523341879)) (node (lf 6241869853) (lf 141296640294924) (lf 6241869853) (lf 6241869853)) (node (lf 3490073) (lf 639588114242846732) (lf 3490073) (lf 3490073))) (node (node (lf 3557138469) (lf 7600743184681767469072) (lf 9224471005331995918372) (lf 3557138469)) (node (lf 1646791) (lf 7379508369780556333096) (lf 1646791) (lf 1646791)) (node (lf 136355549855944) (lf 141300800765974) (lf 136355549855944) (lf 136355549855944)) (node (lf 3391821) (lf 1107962482066833420) (lf 3391821) (lf 3391821)))) (node (node (node (lf 112709673787531) (lf 837759150552727568) (lf 1107970178647539732) (lf 112709673787531)) (node (lf 11879702697) (lf 9150296712871999160344) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 9297996782744185028662) (lf 16174948497) (lf 16174948497)) (node (lf 9372058511608756486326) (lf 141301337915474) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29138736029701) (lf 819747502097350696) (lf 108856349081622) (lf 29138736029701)) (node (lf 12416622745) (lf 7822347312344609701912) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 88520082333708) (lf 5973401625) (lf 5973401625)) (node (lf 2105597) (lf 693629111956094984) (lf 2105597) (lf 2105597))) (node (node (lf 85835946946058649289785356) (lf 963872585778118714) (lf 9076707896060143026202) (lf 85835946946058649289785356)) (node (lf 516145) (lf 9371927859933582409756) (lf 516145) (lf 516145)) (node (lf 16980353181) (lf 141296773939214) (lf 16980353181) (lf 16980353181)) (node (lf 3490079) (lf 945832893064839180) (lf 3490079) (lf 3490079))) (node (node (lf 31338833174565) (lf 6715326490739862650896) (lf 115456103563302) (lf 31338833174565)) (node (lf 120410416455883) (lf 8855220876281263800364) (lf 120410416455883) (lf 120410416455883)) (node (lf 68726792233005) (lf 141297579245594) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539287) (lf 945833992576483342) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 1204359) (lf 3375457) (lf 693632410490978318) (lf 1204359)) (node (lf 10920724719606218145800) (lf 8043492064049366286352) (lf 134148204101670) (lf 10920724719606218145800)) (node (lf 129207314800843) (lf 7527109346167288709164) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438094895) (lf 945844442769276954) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112710479126669) (lf 963859940119330832) (lf 945846087204503572) (lf 112710479126669)) (node (lf 16174686381) (lf 6715371531134182948888) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157846528083) (lf 9150512902146787754038) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16712130805) (lf 1157560358258262098) (lf 16712130805) (lf 16712130805))) (node (node (lf 46732801122309) (lf 963862690173468712) (lf 134148203528214) (lf 46732801122309)) (node (lf 1531963) (lf 9371873814539030609944) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 630578723279699976) (lf 5973286937) (lf 5973286937)) (node (lf 3219847) (lf 9224065665972369047560) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186381) (lf 1144016570873266234) (lf 9224317877447106904090) (lf 103914386186381)) (node (lf 1564849) (lf 7895963155152276619294) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 945844441963970574) (lf 6376087583) (lf 6376087583)) (node (lf 3260711) (lf 1125976880844013580) (lf 3260711) (lf 3260711)))) (node (node (node (lf 108861181722759) (lf 3375473) (lf 909805195020779534) (lf 108861181722759)) (node (lf 4094009381) (lf 7600842263873569800208) (lf 945864780781600838) (lf 4094009381)) (node (lf 13758980237) (lf 7600878309163263246382) (lf 13758980237) (lf 13758980237)) (node (lf 16846315731) (lf 1098968476816801825) (lf 16846315731) (lf 16846315731))) (node (node (lf 96216999387271) (lf 954852741401444376) (lf 108858899480596) (lf 96216999387271)) (node (lf 7852171285) (lf 7895981166252251250712) (lf 7852171285) (lf 7852171285)) (node (lf 51132995624981) (lf 9371873833230728282170) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204713140443) (lf 1157562559563251828) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 48929945346057) (lf 1080958479508570156) (lf 115455969345558) (lf 48929945346057)) (node (lf 4094124085) (lf 7526983236581629083676) (lf 4094124085) (lf 4094124085)) (node (lf 52232909905995) (lf 1157540562082611208) (lf 52232909905995) (lf 52232909905995)) (node (lf 3383707) (lf 1107960283042988040) (lf 3383707) (lf 3383707))) (node (node (lf 86441664234464075638292494) (lf 981897979403911246) (lf 1098968476816818212) (lf 86441664234464075638292494)) (node (lf 14228750536) (lf 9371729702649489375262) (lf 14228750536) (lf 14228750536)) (node (lf 2105565) (lf 90168610816020) (lf 2105565) (lf 2105565)) (node (lf 3227955) (lf 738667312084975628) (lf 3227955) (lf 3227955)))) (node (node (node (lf 110512261111943) (lf 3506553) (lf 9224281842053018107918) (lf 110512261111943)) (node (lf 3288719399) (lf 9372080975723843518480) (lf 1098989367538335818) (lf 3288719399)) (node (lf 114912858267791) (lf 8855364992568851546158) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641074869) (lf 141303753916454) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7600842271574514024582) (lf 927831143905607708) (lf 134148204101652) (lf 7600842271574514024582)) (node (lf 4228309031) (lf 7527082313574408159256) (lf 4228309031) (lf 4228309031)) (node (lf 48934106587207) (lf 8043708269816829296716) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658288700) (lf 639585921125171208) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1270064574955225115) (lf 819754099167117364) (lf 7305649328194964455450) (lf 1270064574955225115)) (node (lf 16980091061) (lf 9297933718055750565916) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855771) (lf 1157509776025010188) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178773) (lf 9002956938666584981512) (lf 3178773) (lf 3178773))) (node (node (lf 1319069) (lf 1135039058432458864) (lf 945846089083928612) (lf 1319069)) (node (lf 1035945575865450695) (lf 7600977379558972555294) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 892965) (lf 137449758998548) (lf 892965) (lf 892965)) (node (lf 3293511) (lf 7748542315054057996300) (lf 3293511) (lf 3293511)))) (node (node (node (lf 909811796654784651) (lf 3441023) (lf 134148203397140) (lf 909811796654784651)) (node (lf 3288719405) (lf 6420178589958019465240) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 8043618184630142189620) (lf 5436416017) (lf 5436416017)) (node (lf 136905775308983) (lf 1157562556476244038) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 114908697043081) (lf 927831144039825438) (lf 1107970178647539734) (lf 114908697043081)) (node (lf 3825639465) (lf 7896044216647034552344) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415303) (lf 9298140915524447191126) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578889919) (lf 738665108095549448) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8043618172539944263826) (lf 954863187500105782) (lf 7453376403172240179226) (lf 8043618172539944263826)) (node (lf 12819325103) (lf 8043618171436002656284) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 1157562552583929868) (lf 6241755165) (lf 6241755165)) (node (lf 3293467) (lf 639588120148426764) (lf 3293467) (lf 3293467))) (node (node (lf 94569275629730) (lf 6420169578360718196752) (lf 108859033698342) (lf 94569275629730)) (node (lf 1712329) (lf 7822320299542938452008) (lf 1712329) (lf 1712329)) (node (lf 16846250187) (lf 10805428246) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 945833992576466958) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 693632415322816526) (lf 1335443)) (node (lf 12416524453) (lf 6641602564839673528336) (lf 135247849963558) (lf 12416524453)) (node (lf 1053955576194228362) (lf 9297996777246626889772) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1974385) (lf 88521021702170) (lf 1974385) (lf 1974385))) (node (node (lf 918820095555379338) (lf 1134996725959720976) (lf 1107975676205760532) (lf 918820095555379338)) (node (lf 3959873589) (lf 7600815246673852039192) (lf 3959873589) (lf 3959873589)) (node (lf 120410953392339) (lf 9371909859828724056118) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114361) (lf 17247879276) (lf 16712114361) (lf 16712114361))) (node (node (lf 30238650343447) (lf 1134999476013858856) (lf 945864778902454294) (lf 30238650343447)) (node (lf 1007675) (lf 9371909843336049639448) (lf 1007675) (lf 1007675)) (node (lf 16711885015) (lf 88519813005320) (lf 16711885015) (lf 16711885015)) (node (lf 3285391) (lf 7748371176069194350600) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939724) (lf 1080973872671359048) (lf 1125984577426128922) (lf 8117414157133615939724)) (node (lf 1548465) (lf 7600833264370896437278) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 141296774529038) (lf 8523604047) (lf 8523604047)) (node (lf 3506473) (lf 76973061881868) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40133315338245) (lf 3482023) (lf 1098956382188912654) (lf 40133315338245)) (node (lf 7315234829) (lf 7600896307069098344464) (lf 1107994367904022598) (lf 7315234829)) (node (lf 990906280989769868) (lf 9371765740242601426990) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727597867093) (lf 108862456250406) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113811198713999) (lf 1116982327987077144) (lf 1126008766681628692) (lf 113811198713999)) (node (lf 134702859460773) (lf 6862972505321892069400) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544200349672429731860) (lf 9371909862027747311674) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204578660539) (lf 630578716099051528) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84628054252200188107194376) (lf 810743601377476654) (lf 1126015363751493654) (lf 84628054252200188107194376)) (node (lf 4094074925) (lf 8043492070646436053020) (lf 4094074925) (lf 4094074925)) (node (lf 50033349713947) (lf 141296371875848) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 891787500258377736) (lf 3178765) (lf 3178765))) (node (node (lf 105014032031887) (lf 1144027565989544014) (lf 7748524313849688014884) (lf 105014032031887)) (node (lf 1630279) (lf 6863008537417445982238) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 108862456250388) (lf 1777825) (lf 1777825)) (node (lf 3391797) (lf 891789696731234316) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110512261243017) (lf 3244411) (lf 78072708431886) (lf 110512261243017)) (node (lf 3154436111) (lf 6420169582758764707864) (lf 1126015363751706706) (lf 3154436111)) (node (lf 114363102478478) (lf 9150548926545760272430) (lf 114363102478478) (lf 114363102478478)) (node (lf 1117027414004367540) (lf 1157536168196784198) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 44531361898505) (lf 1080953531236483100) (lf 135247849963540) (lf 44531361898505)) (node (lf 65425170161687) (lf 6863008534118911098904) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426781003847) (lf 9372026965513663807564) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067245757) (lf 74768267247624) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 87421711769739) (lf 927840490224205876) (lf 738675008666370074) (lf 87421711769739)) (node (lf 1564735) (lf 7600842270470639566876) (lf 1564735) (lf 1564735)) (node (lf 1126020867820241050) (lf 141296639721484) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3227927) (lf 1098953083654602760) (lf 3227927) (lf 3227927))) (node (node (lf 1351717) (lf 1144052854756982908) (lf 90167336337444) (lf 1351717)) (node (lf 1035945575865442438) (lf 9371873817837565493278) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577781959) (lf 2550407190) (lf 16577781959) (lf 16577781959)) (node (lf 3539273) (lf 945832894944395276) (lf 3539273) (lf 3539273)))) (node (node (node (lf 42333143965709) (lf 734172510832263184) (lf 84664945688596) (lf 42333143965709)) (node (lf 3288703017) (lf 7379409281792660979736) (lf 3288703017) (lf 3288703017)) (node (lf 16174948559) (lf 9298122882434240004148) (lf 16174948559) (lf 16174948559)) (node (lf 140204310323383) (lf 111061479833674) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7674638256168252850312) (lf 1080953531370700830) (lf 909817289648668694) (lf 7674638256168252850312)) (node (lf 8120639529) (lf 7896107267041817853976) (lf 8120639529) (lf 8120639529)) (node (lf 135254427492562) (lf 9372081014206750490710) (lf 135254427492562) (lf 135254427492562)) (node (lf 140754603131070) (lf 945830694041600008) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 1286173) (lf 1116992774085738550) (lf 9002902905366661087258) (lf 1286173)) (node (lf 12819292319) (lf 9371783744745506291740) (lf 12819292319) (lf 12819292319)) (node (lf 16980353243) (lf 141296773808142) (lf 16980353243) (lf 16980353243)) (node (lf 3473693) (lf 9224011624975863758860) (lf 3473693) (lf 3473693))) (node (node (lf 1324087980348211239) (lf 7822122127965194256400) (lf 945866977925742630) (lf 1324087980348211239)) (node (lf 14027399305) (lf 7896125290236420390952) (lf 14027399305) (lf 14027399305)) (node (lf 7584194605) (lf 135247849332758) (lf 7584194605) (lf 7584194605)) (node (lf 3293523) (lf 1107963581577723918) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 2483101701) (lf 3309933) (lf 7453223274187839537166) (lf 2483101701)) (node (lf 3959808045) (lf 7822194185559232315408) (lf 1126035154961088550) (lf 3959808045)) (node (lf 59928820162635) (lf 8855355984270085161004) (lf 59928820162635) (lf 59928820162635)) (node (lf 13577380161132323012656) (lf 1125988427864424474) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1171471) (lf 756694357796782104) (lf 115454224154644) (lf 1171471)) (node (lf 20535787574) (lf 8855193843688383250456) (lf 20535787574) (lf 20535787574)) (node (lf 133605361377491) (lf 9372080996614564446262) (lf 133605361377491) (lf 133605361377491)) (node (lf 69827377979483) (lf 137449758998636) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1252030385236410391) (lf 819749701120606252) (lf 1107994367903711254) (lf 1252030385236410391)) (node (lf 138001528610971) (lf 9372080980121890029592) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368537) (lf 725164211529007112) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 9076536749378697986056) (lf 3350935) (lf 3350935))) (node (node (lf 34636696870935) (lf 927853684363739212) (lf 9076897047244492931098) (lf 34636696870935)) (node (lf 1515681) (lf 9297933719155262193694) (lf 1515681) (lf 1515681)) (node (lf 778321) (lf 1125988427059118094) (lf 778321) (lf 778321)) (node (lf 3260715) (lf 693631315676971020) (lf 3260715) (lf 3260715)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 891790798793261070) (lf 22541666230281)) (node (lf 103915460010125) (lf 7600977371862391160848) (lf 9076897071433748742214) (lf 103915460010125)) (node (lf 43435743043599) (lf 8855274920576303972398) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389566549) (lf 115459526115366) (lf 8389566549) (lf 8389566549))) (node (node (lf 113810124955783) (lf 756694358065217564) (lf 1098989367538040852) (lf 113810124955783)) (node (lf 134152768102564) (lf 7822203197156533583896) (lf 134152768102564) (lf 134152768102564)) (node (lf 134704738771155) (lf 9371927876426256826426) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372081034555501002938) (lf 630578721870413832) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 972878685320454280) (lf 918829992434565166) (lf 137447141638166) (lf 972878685320454280)) (node (lf 8389107757) (lf 9371657643955939688476) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357961242) (lf 1125988426656464904) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244303) (lf 9224263824355973709832) (lf 3244303) (lf 3244303))) (node (node (lf 855771900802187406) (lf 1135023665269669972) (lf 9076689887159191650340) (lf 855771900802187406)) (node (lf 179225630408775) (lf 7600896314765679738910) (lf 179225630408775) (lf 179225630408775)) (node (lf 1925351) (lf 115459526115348) (lf 1925351) (lf 1925351)) (node (lf 3440961) (lf 76973196230668) (lf 3440961) (lf 3440961)))) (node (node (node (lf 900812294652502150) (lf 3416479) (lf 1125977980356378638) (lf 900812294652502150)) (node (lf 61026049777679) (lf 7526974227183351070744) (lf 135247849963628) (lf 61026049777679)) (node (lf 5436465229) (lf 9371927869829187059758) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511255) (lf 141300532609094) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907429036952849072140) (lf 756694358199435294) (lf 738675003700232214) (lf 82209907429036952849072140)) (node (lf 135252682408119) (lf 7822239225953552613400) (lf 135252682408119) (lf 135252682408119)) (node (lf 52232641372183) (lf 9298140911126400680014) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153060609204125884) (lf 891787497707831304) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 120407060603019) (lf 1080962877555081268) (lf 891797393312628762) (lf 120407060603019)) (node (lf 8523341883) (lf 7896017197248293535772) (lf 8523341883) (lf 8523341883)) (node (lf 6241869909) (lf 945844441829752844) (lf 6241869909) (lf 6241869909)) (node (lf 3375385) (lf 1125974681821495304) (lf 3375385) (lf 3375385))) (node (node (lf 29139809902597) (lf 6420151563962208682000) (lf 1098968476817408036) (lf 29139809902597)) (node (lf 1477229061658451976) (lf 9298239963929923944478) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16712081577) (lf 108862456250390) (lf 16712081577) (lf 16712081577)) (node (lf 3260747) (lf 1107962482066817036) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9887797121270329483268) (lf 783715955024183312) (lf 84669643309076) (lf 9887797121270329483268)) (node (lf 7583703081) (lf 7895918115857467949080) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 7896044233139708969014) (lf 14027432081) (lf 14027432081)) (node (lf 9372063017957968232630) (lf 1107996569813041226) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 15944596496389) (lf 774711505823563816) (lf 1098968476816801814) (lf 15944596496389)) (node (lf 12416639129) (lf 9298059816646293913624) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 9372063014101892137072) (lf 5973401685) (lf 5973401685)) (node (lf 1056889) (lf 1107960283042856968) (lf 1056889) (lf 1056889))) (node (node (lf 33537051025421) (lf 918836589504331834) (lf 909811794372542490) (lf 33537051025421)) (node (lf 17114325151) (lf 9298122869240100470812) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 78067875979278) (lf 14832803997) (lf 14832803997)) (node (lf 3408159) (lf 76968364245004) (lf 3408159) (lf 3408159))) (node (node (lf 161631833538599) (lf 9297861653864642740240) (lf 1107996566926999590) (lf 161631833538599)) (node (lf 181424653697099) (lf 7527055302971760164908) (lf 181424653697099) (lf 181424653697099)) (node (lf 8389501005) (lf 137449758998550) (lf 8389501005) (lf 8389501005)) (node (lf 3424597) (lf 78067875889166) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 9592469058911473827845) (lf 3260783) (lf 9002749776382260445198) (lf 9592469058911473827845)) (node (lf 19998916654) (lf 9371720687753653223440) (lf 9002920943954426413126) (lf 19998916654)) (node (lf 12249124504285802504204) (lf 9372026947921477763116) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16846332147) (lf 891802896977936420) (lf 16846332147) (lf 16846332147))) (node (node (lf 43433863667727) (lf 819744752580083736) (lf 135247849373716) (lf 43433863667727)) (node (lf 4094074917) (lf 6420241640352802766872) (lf 4094074917) (lf 4094074917)) (node (lf 1089988771796639890) (lf 9298077849736501100602) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1702428837122097210) (lf 141303753916526) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1253401) (lf 927836092177694764) (lf 111058056986646) (lf 1253401)) (node (lf 1126004373065261210) (lf 6641539521041959993372) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9150562459341049888920) (lf 891801246032773128) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3482023) (lf 945830694041731080) (lf 3482023) (lf 3482023))) (node (node (lf 52231030431771) (lf 1117004868713644108) (lf 909817289648685092) (lf 52231030431771)) (node (lf 2105505) (lf 7379481342685233922078) (lf 2105505) (lf 2105505)) (node (lf 729121) (lf 88521021014036) (lf 729121) (lf 729121)) (node (lf 3440941) (lf 7305649320498383061004) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740205143287027277828) (lf 3408249) (lf 7748542316153569624078) (lf 9740205143287027277828)) (node (lf 103365905588364) (lf 8043744265628499492880) (lf 945866979804856394) (lf 103365905588364)) (node (lf 100949364644900102929465358) (lf 9371864819434403758126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641320661) (lf 10805428262) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7600770206283894702214) (lf 819744752848519196) (lf 115456103563284) (lf 7600770206283894702214)) (node (lf 3825655847) (lf 9297942723055982067736) (lf 3825655847) (lf 3825655847)) (node (lf 16443449557) (lf 9298276008120105762874) (lf 16443449557) (lf 16443449557)) (node (lf 2072701) (lf 639585915353808904) (lf 2072701) (lf 2072701))) (node (node (lf 50029859676187) (lf 1080959579020197934) (lf 1108019656671526934) (lf 50029859676187)) (node (lf 12685107357) (lf 7527046286976412385308) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139083) (lf 76974471151628) (lf 138003542139083) (lf 138003542139083)) (node (lf 3440913) (lf 9002920909869565952008) (lf 3440913) (lf 3440913))) (node (node (lf 270365) (lf 1135024764781297750) (lf 909817292064899108) (lf 270365)) (node (lf 127007486189767) (lf 8855274911780210950174) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925283) (lf 134151224066068) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 7453376395475658784780) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624254603) (lf 3539325) (lf 108856348950548) (lf 13624254603)) (node (lf 104465417232526) (lf 9297861658262689251352) (lf 9224480056511715786868) (lf 104465417232526)) (node (lf 5436448841) (lf 9372080992216517935150) (lf 5436448841) (lf 5436448841)) (node (lf 1684412239320891446) (lf 1157559257941311558) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 97316511015053) (lf 819744752982736926) (lf 945840589646282774) (lf 97316511015053)) (node (lf 1515577) (lf 9297978751853001097240) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 9372062995410194464846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 115457138711704186634747966) (lf 1098953083653881864) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 120409073901723) (lf 837769597188259894) (lf 84669777625114) (lf 120409073901723)) (node (lf 4228243487) (lf 7379535384781250838556) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 88520082178060) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 5682236762817187397644) (lf 3522841) (lf 3522841))) (node (node (lf 3020201989) (lf 7895891089861657165840) (lf 9224480012531250675748) (lf 3020201989)) (node (lf 13490512009) (lf 7379517376979811090472) (lf 13490512009) (lf 13490512009)) (node (lf 136355549855912) (lf 115459526115350) (lf 136355549855912) (lf 136355549855912)) (node (lf 3457357) (lf 738668406630416398) (lf 3457357) (lf 3457357)))) (node (node (node (lf 95118293049483) (lf 900809545336029200) (lf 1125984577425457172) (lf 95118293049483)) (node (lf 11879702673) (lf 9297870665461944008728) (lf 11879702673) (lf 11879702673)) (node (lf 8855378520966094717072) (lf 9371846809433940754486) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2039929) (lf 115459526344786) (lf 2039929) (lf 2039929))) (node (node (lf 46730922074117) (lf 837761900606865448) (lf 111055640772630) (lf 46730922074117)) (node (lf 16711622837) (lf 7896134288639582126104) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 88520216551438) (lf 5973385289) (lf 5973385289)) (node (lf 2105593) (lf 7305604282303086018568) (lf 2105593) (lf 2105593))) (node (node (lf 85837127537679366701088780) (lf 981886984287633466) (lf 9224281848650087874586) (lf 85837127537679366701088780)) (node (lf 499761) (lf 9372026939125384740892) (lf 499761) (lf 499761)) (node (lf 9298154428528259072156) (lf 891801246435426318) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3522847) (lf 76973061865484) (lf 3522847) (lf 3522847))) (node (node (lf 22542605918217) (lf 6862900443329807499280) (lf 1098993765584617510) (lf 22542605918217)) (node (lf 129206509478091) (lf 9297942734051098345516) (lf 129206509478091) (lf 129206509478091)) (node (lf 13429788193594314162220) (lf 891801247240732698) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3359067) (lf 78072707727374) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 1335431) (lf 3408225) (lf 7305604285601620901902) (lf 1335431)) (node (lf 10920724719606218129416) (lf 9297870661063897497616) (lf 135247849947174) (lf 10920724719606218129416)) (node (lf 120410416439435) (lf 7600896322462261133356) (lf 120410416439435) (lf 120410416439435)) (node (lf 1648379043718479918) (lf 1157540563290570778) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 112711552868493) (lf 981874338628845584) (lf 90167201529876) (lf 112711552868493)) (node (lf 11879653521) (lf 6862945483724127797272) (lf 11879653521) (lf 11879653521)) (node (lf 185823237144659) (lf 9371900852629469298742) (lf 185823237144659) (lf 185823237144659)) (node (lf 16712130777) (lf 1126015366369067090) (lf 16712130777) (lf 16712130777))) (node (node (lf 10182836931263069331460) (lf 981877088682983464) (lf 135247849373718) (lf 10182836931263069331460)) (node (lf 499771) (lf 7896161310237346398232) (lf 499771) (lf 499771)) (node (lf 8120901657) (lf 1157502079175065608) (lf 8120901657) (lf 8120901657)) (node (lf 3227907) (lf 738665108229881864) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 918844286085726280) (lf 84669778198554) (lf 121506572230797)) (node (lf 1564833) (lf 6420241643651337650206) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 88520216379406) (lf 6376054863) (lf 6376054863)) (node (lf 3309863) (lf 693631310174011404) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3408241) (lf 945833992576614414) (lf 1122313)) (node (lf 3020201997) (lf 8855220860888101011472) (lf 9224317901636362715206) (lf 3020201997)) (node (lf 121509793849485) (lf 7896026214343152943150) (lf 121509793849485) (lf 121509793849485)) (node (lf 1126035163149394130) (lf 1098968477689872420) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 113809185431687) (lf 963859940656201752) (lf 108859033698324) (lf 113809185431687)) (node (lf 64324987297813) (lf 8043555118842196099096) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158293) (lf 8043735281518988918842) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204713140411) (lf 1126035157578367094) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 31337759285257) (lf 1116987276527599660) (lf 115456103563286) (lf 31337759285257)) (node (lf 4094124077) (lf 7600770212876601507868) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905947) (lf 88519813726216) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178761) (lf 1125974681820905480) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614550798358) (lf 1080977171206242382) (lf 1107975676205776932) (lf 86441664369572614550798358)) (node (lf 1671368) (lf 6715425577628246376478) (lf 1671368) (lf 1671368)) (node (lf 1810593) (lf 141298250317844) (lf 1810593) (lf 1810593)) (node (lf 3277107) (lf 9002749775282748817420) (lf 3277107) (lf 3277107)))) (node (node (node (lf 92919001391241) (lf 3539321) (lf 945833994321805326) (lf 92919001391241)) (node (lf 3288719375) (lf 5829873772398985314328) (lf 1107996566927294538) (lf 3288719375)) (node (lf 113813078204559) (lf 9150512897748741242926) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664330421) (lf 137449758998566) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1187857) (lf 954852741669879836) (lf 135247849947156) (lf 1187857)) (node (lf 3691307031) (lf 7600869289869380583448) (lf 3691307031) (lf 3691307031)) (node (lf 65426915254343) (lf 8855365009061525962828) (lf 65426915254343) (lf 65426915254343)) (node (lf 114852675792889672121417788) (lf 639585921259388936) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1270064576834273307) (lf 837768497676632116) (lf 7453223280784909303834) (lf 1270064576834273307)) (node (lf 12684992669) (lf 9371720694350722990108) (lf 12684992669) (lf 12684992669)) (node (lf 138003407790235) (lf 738678858970333196) (lf 138003407790235) (lf 138003407790235)) (node (lf 3277077) (lf 9076743914961557405704) (lf 3277077) (lf 3277077))) (node (node (lf 1319065) (lf 1144046257687216240) (lf 9002956954059747770404) (lf 1319065)) (node (lf 963883583378350214) (lf 7896134291938117009438) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 958501) (lf 88521021014038) (lf 958501) (lf 958501)) (node (lf 3342663) (lf 909804097791148044) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155085) (lf 3506559) (lf 135247849242644) (lf 1155085)) (node (lf 3288719401) (lf 6641539518842936737816) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 9150422829054728552500) (lf 7583965201) (lf 7583965201)) (node (lf 140204310421719) (lf 945866983227408458) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 114910844559497) (lf 954852741804097566) (lf 1125984577425457174) (lf 114910844559497)) (node (lf 3825639449) (lf 8043618169236979400728) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 9371927891819419615318) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754603163894) (lf 74769341005832) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 8043618172539944263818) (lf 963870386754863158) (lf 7748524308352129875994) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 8855274910680699322396) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 88520215658510) (lf 8389369885) (lf 8389369885)) (node (lf 3375389) (lf 639588120282644492) (lf 3375389) (lf 3375389))) (node (node (lf 98967322140834) (lf 6715317483540607893520) (lf 1098987168514752550) (lf 98967322140834)) (node (lf 1777865) (lf 7896107275837910876200) (lf 1777865) (lf 1777865)) (node (lf 16779141322) (lf 17247879190) (lf 16779141322) (lf 16779141322)) (node (lf 3195219) (lf 78072573493262) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 89070240874630) (lf 3514795) (lf 9224065669270903930894) (lf 89070240874630)) (node (lf 11342749833) (lf 6862963493724590800912) (lf 137447141654566) (lf 11342749833)) (node (lf 1053962173263995018) (lf 9371783753541599313964) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 62129856946257) (lf 141297579835418) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918828891648401546) (lf 1144003925214478352) (lf 1125990074983677972) (lf 918828891648401546)) (node (lf 168229171806260) (lf 7822176175558769311768) (lf 168229171806260) (lf 168229171806260)) (node (lf 118211795902611) (lf 9372026953419035902006) (lf 118211795902611) (lf 118211795902611)) (node (lf 16711884985) (lf 141303619682412) (lf 16711884985) (lf 16711884985))) (node (node (lf 47830836387863) (lf 1144006675268616232) (lf 108858899480598) (lf 47830836387863)) (node (lf 8254873627) (lf 9298239960631389061144) (lf 8254873627) (lf 8254873627)) (node (lf 14564384921) (lf 141296371138568) (lf 14564384921) (lf 14564384921)) (node (lf 3293443) (lf 738665112927502344) (lf 3293443) (lf 3293443))) (node (node (lf 990895282853224588) (lf 1117002669690388552) (lf 1098962979259269146) (lf 990895282853224588)) (node (lf 1548449) (lf 7895981169550786134046) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 1098966829294845966) (lf 6375989279) (lf 6375989279)) (node (lf 3162411) (lf 76973196099596) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666164741) (lf 3506545) (lf 1107963581577871374) (lf 22541666164741)) (node (lf 59926403915789) (lf 8043618164838932889616) (lf 1126008766681940038) (lf 59926403915789)) (node (lf 1695823) (lf 7527109347266800336942) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 141300532297766) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113810124955787) (lf 1134996726496591896) (lf 945866977925742612) (lf 113810124955787)) (node (lf 103366442524836) (lf 7379481339386699038744) (lf 103366442524836) (lf 103366442524836)) (node (lf 102762974726248130400632852) (lf 8855419042361449857082) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 138004481663163) (lf 6051162634893771505672) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 101165808427144) (lf 819750800632234030) (lf 7382859798) (lf 101165808427144)) (node (lf 4094074909) (lf 8855148809891132719132) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694811) (lf 1157559253780561928) (lf 67626072694811) (lf 67626072694811)) (node (lf 3244301) (lf 891787500392595464) (lf 3244301) (lf 3244301))) (node (node (lf 855771900802187406) (lf 963886879429279828) (lf 891802893421166628) (lf 855771900802187406)) (node (lf 47834058006599) (lf 7600878300367170224158) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105553) (lf 141300532297748) (lf 2105553) (lf 2105553)) (node (lf 3350935) (lf 909804095509151756) (lf 3350935) (lf 3350935)))) (node (node (node (lf 756688309946753158) (lf 3277179) (lf 1098956382189486094) (lf 756688309946753158)) (node (lf 7449468967) (lf 6715317487938654404632) (lf 1108000964973805650) (lf 7449468967)) (node (lf 114363102445710) (lf 9371909855430677545006) (lf 114363102445710) (lf 114363102445710)) (node (lf 1135041812513849524) (lf 945864784204152902) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 26939175837705) (lf 1116982328255512604) (lf 1108019656671526932) (lf 26939175837705)) (node (lf 65424633159703) (lf 7379517368183718068248) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 9372081008709192351820) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060609606975708) (lf 693629111150739464) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 102815008792731) (lf 954862087988478004) (lf 9002749782979330211866) (lf 102815008792731)) (node (lf 4228341815) (lf 8855220867485170778140) (lf 4228341815) (lf 4228341815)) (node (lf 1126020867820175514) (lf 891801246301208588) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3277079) (lf 1125974681821478920) (lf 3277079) (lf 3277079))) (node (node (lf 29140078370853) (lf 5756068777307456864272) (lf 1098968476817391652) (lf 29140078370853)) (node (lf 1646665) (lf 8855419026968287068190) (lf 1646665) (lf 1646665)) (node (lf 16711999689) (lf 10804838422) (lf 16711999689) (lf 16711999689)) (node (lf 3162443) (lf 9076743917160580661260) (lf 3162443) (lf 3162443)))) (node (node (node (lf 42334217707533) (lf 734173610343907344) (lf 891797393312530452) (lf 42334217707533)) (node (lf 3288702993) (lf 7526983234382605828120) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 9372026952319524274228) (lf 14027448465) (lf 14027448465)) (node (lf 140204310192311) (lf 141300801060938) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7674638256168252833928) (lf 1116982328389730334) (lf 945846087204503574) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 8043681219631762702360) (lf 8120639513) (lf 8120639513)) (node (lf 135254427492550) (lf 9298239996915272777818) (lf 135254427492550) (lf 135254427492550)) (node (lf 2105473) (lf 74774038626312) (lf 2105473) (lf 2105473))) (node (node (lf 15944730714125) (lf 1135007172595253302) (lf 9076689881661633511450) (lf 15944730714125)) (node (lf 17114325175) (lf 7600977378459460927516) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 725164211931660302) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 76967290503180) (lf 3490077) (lf 3490077))) (node (node (lf 1324087980348211239) (lf 7895909104260166680592) (lf 111057922768934) (lf 1324087980348211239)) (node (lf 14564270217) (lf 9372026945722454507560) (lf 14564270217) (lf 14564270217)) (node (lf 68727060930637) (lf 135250735710230) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342675) (lf 1125977980355641358) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1409392645) (lf 3342701) (lf 7748371179367729233934) (lf 1409392645)) (node (lf 163831125229612) (lf 7895981161854204739600) (lf 7748542346939895201862) (lf 163831125229612)) (node (lf 59929625469003) (lf 8855364991469339918380) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132188794928) (lf 1157562553523453978) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 25840603766799) (lf 774708756306296856) (lf 7248068628) (lf 25840603766799)) (node (lf 1482805) (lf 9150341748868272947224) (lf 1482805) (lf 1482805)) (node (lf 133605361344659) (lf 8043681238323460374586) (lf 133605361344659) (lf 133605361344659)) (node (lf 69827377979451) (lf 141304022384748) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1252047977422454807) (lf 837764099630121004) (lf 1126008766681628694) (lf 1252047977422454807)) (node (lf 104466222637210) (lf 6198817663272125448220) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885001) (lf 738678858701897736) (lf 16711885001) (lf 16711885001)) (node (lf 3416479) (lf 9224110701968642834440) (lf 3416479) (lf 3416479))) (node (node (lf 52228882915351) (lf 963882481382768716) (lf 9224470999834437779482) (lf 52228882915351)) (node (lf 2105529) (lf 9371720695450234617886) (lf 2105529) (lf 2105529)) (node (lf 761945) (lf 1157562552718147598) (lf 761945) (lf 761945)) (node (lf 3309867) (lf 9076491715581447454732) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852274697) (lf 3277175) (lf 891790798927478798) (lf 40133852274697)) (node (lf 846773498580074636) (lf 7896125277042280857616) (lf 9224471024023693590598) (lf 846773498580074636)) (node (lf 61028197556239) (lf 9150422825756193669166) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389566517) (lf 141301337702438) (lf 8389566517) (lf 8389566517))) (node (node (lf 113811198697607) (lf 774708756574732316) (lf 1107996566926999572) (lf 113811198697607)) (node (lf 134153036538020) (lf 7895990173451506008088) (lf 134153036538020) (lf 134153036538020)) (node (lf 14832804051) (lf 9150666026733141884986) (lf 14832804051) (lf 14832804051)) (node (lf 9372081034554964132026) (lf 630578722004631560) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 972878685320454280) (lf 927837191689322542) (lf 134148204118038) (lf 972878685320454280)) (node (lf 8389107741) (lf 6862945485923151052828) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357895706) (lf 725157614727577612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293455) (lf 7748542312855034740744) (lf 3293455) (lf 3293455))) (node (node (lf 104464343359630) (lf 981902377450422358) (lf 9224263839749136498724) (lf 104464343359630)) (node (lf 179226167279687) (lf 7822257243650597011486) (lf 179226167279687) (lf 179226167279687)) (node (lf 1990887) (lf 10805411860) (lf 1990887) (lf 1990887)) (node (lf 3473729) (lf 1098955282677284876) (lf 3473729) (lf 3473729)))) (node (node (node (lf 900812294652559497) (lf 3441021) (lf 9224480000436622770190) (lf 900812294652559497)) (node (lf 104465417232526) (lf 7600761203478323494936) (lf 1126034055449444460) (lf 104465417232526)) (node (lf 5436465225) (lf 9298239972726016966702) (lf 5436465225) (lf 5436465225)) (node (lf 69827109511223) (lf 108862456578118) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82209907429036952849072136) (lf 774708756708950046) (lf 84664945688598) (lf 82209907429036952849072136)) (node (lf 16510288055) (lf 7896026202248525037592) (lf 16510288055) (lf 16510288055)) (node (lf 65427317907479) (lf 9371927887421373104206) (lf 65427317907479) (lf 65427317907479)) (node (lf 2089087) (lf 945830694041583624) (lf 2089087) (lf 2089087))) (node (node (lf 120409073885339) (lf 1116991674574110772) (lf 909811792090546202) (lf 120409073885339)) (node (lf 4228309039) (lf 6863008536317934354460) (lf 4228309039) (lf 4228309039)) (node (lf 6241869901) (lf 1157540562351046668) (lf 6241869901) (lf 6241869901)) (node (lf 3408153) (lf 9224470989938833129480) (lf 3408153) (lf 3408153))) (node (node (lf 3557105701) (lf 6862873421732043227152) (lf 1107975676206366756) (lf 3557105701)) (node (lf 14027399367) (lf 9372026940224896368670) (lf 14027399367) (lf 14027399367)) (node (lf 16174882985) (lf 141300532297750) (lf 16174882985) (lf 16174882985)) (node (lf 3293515) (lf 1125976880844734476) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9887797121271134789636) (lf 810737552788455440) (lf 84669777526804) (lf 9887797121271134789636)) (node (lf 7583703057) (lf 8043492068447412797464) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 8043618185729653817398) (lf 16174948553) (lf 16174948553)) (node (lf 9150697582724241866934) (lf 1157560357721391178) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29139004497941) (lf 783718705078321192) (lf 1107975676205760534) (lf 29139004497941)) (node (lf 16711622839) (lf 9371846792941266337816) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 9372081028500401651824) (lf 5973401673) (lf 5973401673)) (node (lf 1056881) (lf 1125974681820774408) (lf 1056881) (lf 1056881))) (node (node (lf 51129237069837) (lf 927843788759089210) (lf 909811794506760218) (lf 51129237069837)) (node (lf 9371806279240076607646) (lf 9371909845535072895004) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353229) (lf 88520215805966) (lf 16980353229) (lf 16980353229)) (node (lf 3440927) (lf 891789696731086860) (lf 3440927) (lf 3440927))) (node (node (lf 1384489) (lf 9371648630159615164432) (lf 1126010965704917030) (lf 1384489)) (node (lf 181425459003467) (lf 7600842279266732589100) (lf 181425459003467) (lf 181425459003467)) (node (lf 8389500973) (lf 738678859909857306) (lf 8389500973) (lf 8389500973)) (node (lf 3359063) (lf 891790796242731022) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 9597689991) (lf 3285391) (lf 9076536752677232869390) (lf 9597689991)) (node (lf 1417261) (lf 6715398548333900709904) (lf 9076707920249398837318) (lf 1417261)) (node (lf 14027432139) (lf 9372080991117006307372) (lf 14027432139) (lf 14027432139)) (node (lf 16443662547) (lf 1157533966891794468) (lf 16443662547) (lf 16443662547))) (node (node (lf 1216014783430656015) (lf 837759151089598488) (lf 137447141064724) (lf 1216014783430656015)) (node (lf 4094074901) (lf 7379472332187444281368) (lf 4094074901) (lf 4094074901)) (node (lf 1089990970819895442) (lf 8043708259921224646714) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1702429936633724986) (lf 141304022384750) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 13745439023113) (lf 954857689941966892) (lf 1098989367538040854) (lf 13745439023113)) (node (lf 137451571470490) (lf 6715326497336932417564) (lf 137451571470490) (lf 137451571470490)) (node (lf 1794139) (lf 1157533965012746248) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 74774038757384) (lf 3514795) (lf 3514795))) (node (node (lf 34636696838159) (lf 1135019267223158860) (lf 945846087204519972) (lf 34636696838159)) (node (lf 9445588753034933305504) (lf 7600842271570151194654) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 84671052595220) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506477) (lf 7453223273088327909388) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9740205152083657170948) (lf 3424633) (lf 909805197302775822) (lf 9740205152083657170948)) (node (lf 103365704188044) (lf 8855419019271705673744) (lf 9002956974950468698186) (lf 103365704188044)) (node (lf 100949364644900102929432590) (lf 7822347324439237607470) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664576213) (lf 17247879206) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7600842263877932630150) (lf 837759151358033948) (lf 1098993765584617492) (lf 7600842263877932630150)) (node (lf 3825655831) (lf 9371729699350954491928) (lf 3825655831) (lf 3825655831)) (node (lf 16443482325) (lf 9372062984415078187066) (lf 16443482325) (lf 16443482325)) (node (lf 68727732084845) (lf 6051171642093026263048) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 50031738724379) (lf 1116988376039227438) (lf 1126034055449444374) (lf 50031738724379)) (node (lf 16980091067) (lf 7600833263271384809500) (lf 16980091067) (lf 16980091067)) (node (lf 121510733373595) (lf 141296639574028) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457297) (lf 9076707886164538376200) (lf 3457297) (lf 3457297))) (node (node (lf 270361) (lf 1144031964036055126) (lf 9002920925262728740900) (lf 270361)) (node (lf 113812943986823) (lf 9150422816960100646942) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990819) (lf 141303619682324) (lf 1990819) (lf 1990819)) (node (lf 3211591) (lf 891789699281633292) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10403045515) (lf 3359103) (lf 115454224023572) (lf 10403045515)) (node (lf 104465417232526) (lf 9371648634557661675544) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965261) (lf 6863008549512073887796) (lf 7583965261) (lf 7583965261)) (node (lf 1684415537855774774) (lf 1107994370789785670) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 114908697059469) (lf 837759151492251678) (lf 84669643309078) (lf 114908697059469)) (node (lf 3825655861) (lf 9371765728147973521432) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215052822) (lf 9372081009808703979598) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 115457138711704186634616894) (lf 1107960283042840584) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120409073868939) (lf 900819991971561526) (lf 1098962979258679322) (lf 120409073868939)) (node (lf 8523341871) (lf 7527109337371195686940) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 141296640311308) (lf 8389369941) (lf 8389369941)) (node (lf 3195163) (lf 6051171644292049518604) (lf 3195163) (lf 3195163))) (node (node (lf 3557072901) (lf 8043465042451602014224) (lf 909835981346619430) (lf 3557072901)) (node (lf 14027399367) (lf 7600878305864728363048) (lf 14027399367) (lf 14027399367)) (node (lf 131956832010408) (lf 141301337702422) (lf 131956832010408) (lf 131956832010408)) (node (lf 3490125) (lf 78067875872782) (lf 3490125) (lf 3490125)))) (node (node (node (lf 112710479093899) (lf 918823943845543952) (lf 90162503909396) (lf 112710479093899)) (node (lf 16174686383) (lf 9371657641756916432920) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 9371864823832450269238) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950812216) (lf 141301337931858) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46732801155093) (lf 900812295390167080) (lf 115454224154646) (lf 46732801155093)) (node (lf 12416524441) (lf 8043708241229526974488) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 88521021857818) (lf 8120901717) (lf 8120901717)) (node (lf 2105585) (lf 7453178234893030866952) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736280084) (lf 1080966176089964602) (lf 945840591391571994) (lf 85837127663781805736280084)) (node (lf 96718788214909369626001440) (lf 9372080982320913285148) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 1157533965415399438) (lf 6376087639) (lf 6376087639)) (node (lf 3309861) (lf 76973196083212) (lf 3309861) (lf 3309861))) (node (node (lf 26940786663433) (lf 7526983229984559317008) (lf 1108000964973576230) (lf 26940786663433)) (node (lf 113813212455051) (lf 9371729710346070769708) (lf 113813212455051) (lf 113813212455051)) (node (lf 69826572574799) (lf 1157533966220705818) (lf 69826572574799) (lf 69826572574799)) (node (lf 3391835) (lf 1107963581577740302) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p39766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7c9bdc84b0e954de637786f90df61bf453f8a7d14f60d7c9bbc33105d24dd63179362a6e704e404a9371838606c29b7caaf01362ba29b6c6570cb62c2a9b5d1cb0a5a470255fcabf01362c129b4caab01362b4a9b3c1cb07b64caa9b2caa901362b1a52bca4d0136295a9b1c2a906fe1eb442a87b2a67b1bd425887f30e2e201c41e859f09ae19fa3b0c8350ec14bfe99e92ff002600447ba53619ee600340f4535f8bb229ea9aec1e91ee54d6e140834103c635266a48d47073d4d661c08238a6af071c99785ab073d4d5631085c0a6a70bfc9a5534f83c60d04158533da67a4bfc009801520fd4d361c0838504714d0e1a08281073d4cf60c98139005a00a401580cb019a0254013933d26860e0c1c5934ca687064c04a934306160d349a88193027207049a78a6314c229b4535833306c60d945348b9d26a20afc12985d7261e29e29a1c13906164d0a9a8c1c7025d4d0e0d781cb26860e3c0978a6b067207a20d7c1c3035d4d3e1c3809503612ab6571809b15594cf60c98139005200ac04a8235267a0e0c9a6c395062e06bc185933ea6972e0c9a2c51902614cfe5c082ff14d54cf60c98139005200ac04a8027267a078c99f812f0362298299ed33d25fe064c1859344a68f10d41da5345846a04e401480cb038202540098011004e4d0c1a68387025e4d149a38a6b14de299c1b183690aca0cbc5348a7f03060b7c37893498ede0dfc38f87b8a68f0e1c0d85345843e104c0099281086e42629a1c317268606bc0978a6aa687070c0e38a6aa68336a46d5839e97d715dc36a4a9995324cc45f5533f8386071c530533da5fe004c99e805d21254cf697f816d018e0234212933b8026424a5cecb9d2662299299cd1db266f170c8e94c9199221d2a99ac81f0f294cce20983f6a377170c8dd528187ea4a0410d5331838e146409a532f838e04d2399c0a107ea1ccc42587d0a65b1734995c025001d4ca66488780a64f0fdc992c7d30fd14c8e05093210f814b5626792d5076d4c8641a8734a63f1794208531d876a4c6e3df87050fa20fd298cc4e709411c36167870ca62f0f6c2e683c4a62b1cd4384878303e11b8e378858d0dc54c4e37886e2a62321543b4530f8dee1854986c37f105620b43db530b858e1c32426c83510991d3e1ed83c48e1b04543a7870d0f0a07ca984c00307991fde43087f6a60f20943f0c8610fc1204e4248812a60b4a041fb530380ba10940465301849a4a269448218a5ff00ac0148193049a0b1c0f6c1ed022a4bf63c292fb903e1d3a97cc6ff0df61be466f860119b14bde1ce838902b206ca97ac6ff0df61be462e8c590bde30f2979c39b0712096295cc62325714b7696e83b48f8b200c3e252f1849a0872977c01f01794bb600b8799a596000494b87608e2b1c543cc52eb8f2e1c3e00087110e1d4ba61fc928104394b9e38a8788a5cb1e241dc92e38e2a1f1a970c84b0e654ac695881f4a55b0b2495692d2a5bf1bfc37e85db0bba0f3c0fb83b503e24b763e288030f0d4b6e25183aaa5b34a1c1dc52d787724b5624592878f7e324642587e68fa720d43e94c298df61be46148c91250e1ada969c2c905294b461ed83caa57f10941d5474590921d12648cc290df61be464885b7257d4b2e0b78146990718143008c82a59318bc31692c185264b1424447ed90061fb293cc3fb075549be40f87ea99234b04964861d0c4232449374e5d87b6176a648d2cb19223a3c1c4839705a63a8c37f86fd0df616ac2ed83db09d239742668c890bd2322a648d2cb07120e5c169851f0dfe1bf4648870d0f0a49e2967c1f703e54b36127821899231bf437d87a70fd60a446488488a5970b2475185c31d254b2661486fb0df24afa963c48b052a4b163f688030f514b0e12a81f4a58330a437d86f90c4a4afe94386b2a57b212c3d152bb9d3a10cc73052b98dfa4ade37c839707120b4433952b582de005c0854c918c6618e464852b383e64ac63c087050f460a52953c2c7254d4abe14792ad83ea4aae93387a2a54f4a9c14752a985224a9e3d187050f0207ca952c2c71be54a8e2e58448a5430abc325529f85460a4a396c8490e594a7640f87a6a5370fdc94cc0010fa64a5e41a8706a52b010c07652918b923a7262dc65b18b5337632c8cdc9ce70164739528da4ee0fe25fec6ff0df64a345fe52818f2e49de40187d69ce7008c0074c298df61be42dd85e5250e1ad473985a50a96147c1c4839b04b216ec2da92771c163a341278c2907f21f5c388879706164a02614c6ff0df20e5c1c484331caa4a447498de305b20b3c61485ff18594a4e21983f925170ee493a87d0a4ef39cc2d2854b07120e6c12c85bb0dfa1bec93b85c325163a62948c6fd0df2139c338528f80b2036c05f52778a3e16d4127928f0e0a1e0437f86fd24ee07c2947c7910fa208641fb928d8dfe1bec2f985fb18ad39ce2d2854b0b7639ac37e86fb0b8639cc945c4bb0c912ff65fe85ef17f549c69388e98a5131e44382878103e14a1e1c88389062d4a1602c801f001d4a0e1148e22a5034984746527f80b2003a93ec6fd07360e5c2ed85dd07d6084a93dc797043949e60f9927783ee177293ac84b0f7d49ce41a8792a4e3170c746526f9d02170c73d526d849e4984935c1f524d31e44933c84b0f01499621983b8a4c7093c6f35261849e087292fc24f03e9) (ReplayFast.packedGroup 6 0x31c0098011002a2ab47e1d06b1f863dc2562ca71012e2aca556d34307120e1c0bd800d00124cb40a6875f0052032c06380950026004400a8733043e3dc46cf808d082610942159071155a4e9c9b24aad8052090c10c87970e221f5c1fa8a9d81324e345334a578f660dfa3c9cd9d20d636849a48f7082f74cb40a6875f005a00a406581c1002600449a1834d02f629b404b8aaf0e0b0dcc1b2836b278505ee9a18389070e1d7c06380950026004400a870520d63dc40f1808b0126017421593a70ebe004c0088705002a41ac0139343265a053401680290056032c0bd824306d641b40f6c2c703da0264569417b83c6367c1a681c114ae2a74556833306c605ec9dd93688e0b1c14013809500261d7c00a906b26ce00447b8805d08d602549d74705804e1d7c009801520d64d0c1c293c100223dc40f480950e0a0eac04093668e0b00540088013019600a499693430ebe031c7b8906b004e0e149e081e9043e367c01685110742023402e907126ca090c10c87910f261c1438487bf0fd22b1483983d7268e41ba839c389070e16ca562c36b0946004c3af814d005215a425b8ac520e64e3404c84872707044c5695365869a070452b9365065e05ec3b487170f660dfc17493b8a6874cb40a6802d005202549a18a6d012e2abc9a7c27b04b94d0e996814d0ebe00b401480c7012a004c0088015004e4d3c9c18d9d1b423dc49a1808b0126017421593a788d64ed42d94aab94d2025c5555383a69e02546ce8da126864e9c13d906d049a4e0a9d3c39f04ae0ce4556ca9d155a08549c1cb9d01322aca9a7cd9d20d636847b881cb03d20a049a4c235073d4cb601393508937126c24e86250a9d4af61fd842c9f87078c0454733811607a47c9414d812a070c95e814c8e1b1b7c1d2d38306fd06c61c9838304ad05369a481c3005a00a4015809527560dc438683a515122254540809b151a11ac0d8814b029a3f0a1d2c70d27560dd41b8836d06ce0e241c2834d2692070c0168029019603340e080950026009c9e087330362052c0a68151265a2bdc5708aaf159e4e8457786f10d36160c1d293a70b6613cc9db8af30cae0b8c36f885f0e4a1ec441d837f0cfe0c9c314934f153d4ede289850d15d612b457653a78b061bc42368af10c021b849b7c85f0e4a209430a43a58aea15e41d2532d88d63f0e9d9844e8e6700a49a493ab06e200540098367155a0db49b48375157e0a349b2802d26de009c1c2870d0712070c0c880c7012a00440d8814b029a0544996850b0a2e14449b686752762104c7e18089153a0f6495f90ab216e085421a87329f8714442858aad1f520f640f1849b1f862a747e784cf042a2ada996cabf26d24f0406380950bb24e9c9db932d08e2195c9d853c18396084a996c675265a19cc311800f078213aa9d8d08d1f06078c04753a78b66061c9d3470da7560dd41b68367069a4d243af80290056032c0e0801300221c345248a9b150e4f04542470da7560dd41b6836707020d349a481c303221d7c01680290196070404a801300224ec49e1870d03614f0e5298af715c22b3c9e0c6f1065205ec3b487170f660afc1bf53bf85962b5a386c70d056617442ec93bd8c3619ca386c0290056031c0098011055e078c9d28f750e1a3e0a9ddc7690e2e1ecc1bf82e3277317649dbcb0101362aea9d8d3ab06e20db41b39349005a00a404a93ad27624e829cad39501194ed61ec844aa7670efc00753b188d60f6c22753af87b6112a9d6d369155a0a349b253ab838602540db46758cea16dc33c53a9858e42729d3d3671ee54e9602d808a954718843384a9d953a026c5514b138de21bd458953a3861a0a529b0c00901164d82565c72310212b165658ac707e62b129d0cacf15860a34570539f81164d740e58f72a693070c04a802726924af61c181b68e974af43a5539d8d024e6e38c883ea6e705f49a9c59f0ed221544035349838604ba256c55509594bfe9a4817a8ebf00b4014802b019a070404a80130272064c97f937307060e2c1ca81af26a6291c53082f905e60c045338a6914f61bd414681430ebe1c143a581170316154c2b7857514ee29cc256c57f09594df61d0808ea6a70e540139352859b1bd415487ad0e2e1ecc41e837f059a19fa9b9d2ff032604e4014802726a24dcc52381c526fa0e040c593998aea4e5e2bc83aaa72b11c42275393838a15e4044818c895b13d4240859f095a4e46403938f90aa1fca406c71f101a167a9c6c36514d60dac1468a68a71746d426791c8a6fb064c0148027002a004406680cb005604e497f935126e6291c0e28a6126fa0d0c0c585750af215ec9ad8a6f14fa298c9c4c3350f3d1e7637d86fd0dfe29f453d8a790abe0cd431684ff0be212c411887f510821e729add35b01120eaa9bec027002a004400981c1019a032c0158029005a04e40c992ff26a24dcc5368a611126291c533937d27160c8c1a3834b14c629f43cf8a6f074229cc31c81e92712422a9c5c1c503160e7c2bc857b050229bc53e8a6306621e7a9c4c5d90ca11f7e279850b0a2e144453a8a7b14e60ba4319855f26791e7e2b185fb046210743cf880f0fbd4e1e16f865b270b0dfc98993838f624e06430885ea6ff0fec2a5537d8026005437786f90df61bf453f8a7d14f60cc431782e905521eb438b87b306fe0d541ad8143022a)) (q (ReplayFast.packedGroup 6 0x1ece6b0805b26f91c360e28ab08dc7009c00a8013019a032c014802d029a059c09781c1012a1b8c0cf81a101321f7c38684f30b56142c28b8511150e29f4524827b038a1ecc56b8b0b160e0b7c319828d059a2b941918a9a8f6709ec0e2811315b62b5437a82e90f6618cc256839f267a2b642ae8dbd15a129f657e8a4927051c3613d8aa914fa11ac2ec8709149207143868ad716160a34572833d06ca0e7c37c8675161a195c6e1470d82262b6c3d9870d0df22b7c33a8abf8caa370a386c1c5073e0dcc1b28adf159a19543868ad9156315bc2d947b385d21bd4191834b06fe2b743d9862f0e2e1eb41544a7d84f607145248ad305be2ac42ec8b010dea0a34571833d073e1bec53e8b0295630d941468ae295532b1c3848a879592044c5248ac08fbf025c0e281c1012a1c4455487df09e616842d5850b0a2e144455b8abb156a1bd41748633095a4cf455c855d26862ac23efc46b012e067c0e080950bb22aec37a82e90e122adc3ef8a870df62af453ec33126e91f7e2b78575157212b455a479386fe4e743da474d907e1a02386c2e90dea1c32384c46b0776113a371c027002a004c06680cb005200b40a68167025e299c3c9824304f64e341688a6926be059c0e2814d0052032c0e08013002a0ba414686e314d6028419e8735073e1c2437d874d14fa045c198862f09f20b32371c2e90dea07141468a6b067a0e7c37c86fb0dfe29fc53e8a7906b6195c19885ff074a1b8a3c9ca67112607140e080950e222e7455f84f30b42142c28b85110fbe29d453d8a7314fa1bd41748633095a0d2c99e8a77031615740a981550f2629ba55fca6726f2293242fc85f10c22142543c1c50b65294e9c98a6e8e1b0c9434d870c949b11ac0e293990b6504be0e2812e94930dac168449b8936152a0b3c14d0ebe00b4014802b01960704009801102ce0b745268a5315122e0c59c82fb0606067c5ed8a4917d1294e16e82f905fe0c045618a6d14a62a1c5794a4d82ce0e4c1c1814d005200ac04a8027149a2afc530809704ba2a025f2c6f50dee2a5c2e98a94957f0e549a24a4d82ce0e4c1c182dd029a1d7c01480cb012a004c00882f905e60bfc18082571499299604a81b0949b07045558a4d012e0d5c5238a67149229ea526ca65149a2aa455d8a87833e292619786f525fd05f604d809914c9059e0a6875f005a00a401580cd0382004c008802702ce05f45448b8316724cbc0d084f30a2a146c5f28be90ac21bd49b9417d82ce05343af80290056070406380950026004400a80272662298444a8a49012e067c0d0809915022a340be8a871a7e3dcc69d81e703ca2a741a0827902ca2a6e1b2839e950f00540088013004e4cc45308a49151a05f4235805b011a2a1c1c3838906ca0dac0b28a850ad6044c2d9850b15212a1e9d2870584f2097229fc61d0b8107b61fd844c82fb22546ce906b1b42367c0f381e5153a09e41a08a93073e156c1b9836506d605f454d8a87150a1d9c34d81130e4a2a4442f850b077613bc32986de82f709e411e4167829a1d7c01680290196070404a801300224cb40b38a6d012e067c5578705269d059e0bd932d029a00a406380950026004429f8167070e0e249a381ed153a05941b28abe83db14fc063817b02ce4d1c99680130022009c014802d029a1c441b58243005607b29a4c7bf076d4d1e1c093a5254f078c1574167804e00a4016814d265a059c38882430a7e00540088013018e05ec6b093a500560b440f6c1ed1ee949e628884c08e231c445624d61850235820b3c53f052e05ec0a6802b018e02540098011002a059c1cc839b05024e9454e8f7502ca0c1495341679ac24e9469f8d3b073e0ce454e816582ce00240b24a9d88d62a726b0c1e306822ab26accd590b8635826d9c27b26ce084a399c62105a914fe0bd932d029a00a404a853f00121ccc6d9838707120d941b5816724f202649a4846b1b7a0eac7e18da69b7b0e241c393469b671ccc00a80110026031c29f9361012a36ca6dbcdb70b8636f29a4cac715c60a34569527994d229ac1468a669b670a0412b4733804e00540088013018e4cb40bd853f26c200240a6802d005202543888ac508d61ccc1c3838924f22afc6d953478ad64d0e1fd93a6a4f3031c29f8009012a05349968027005200b43888ac507b64e52399c46b0502004c00887331a7e34ec1cf833b1b67059c54ecfc324f24e9a399c46b05020234399816707f64eba399c413043e004c182833b25021ccc1cf84251b651cce2128db08e23026c04c8b9c8a7f4cb40bd814d0ebe00a40658013002200540138733070a4f0429f824306ca05940b0851f00b6018c9ae8f79043e08643cb87110fae2a741fc453f87120e1c04a853f00b6018c69e9365157e4d0c0b24abf86c62aac1638f748a7f0e149e08389070e02540b1816106d22afc23593b3089614fc93cd2791b4f14442d94abfa6ca1bc455f4733a65a05ec0a68029012a004c0088015004e4d3c04a87330016016c0318d3f26ba34ec140839f067605946d39343a74e3f0e2b4856b0755369e16893ac8e67031c0b0939f06760a043998aad9b4e368c1cf479388e24ecc1fd844a8e6702549b3417ba65a05343af802d0052031c0098011002a05ec0048aad14da025c5578fc304f6003400487330f2641ce1b2836b27412ab60bd80090ebe) (q (ReplayFast.packedGroup 6 0x321c31684ff0abe1a0c41e87170fe612c409b8adf01f229ea526c6f90dfe323c37d8c950bde356c0368a4d16b519465378a850ca129be37c86fd192616ac1ce839705de2a1c53746518df21bf46498c8709fe1bec64a862d0dfe323c54185ef18fe17c460186ef07360e44341883f0e321cf41f58a6d1a5e28ac13b86510c922a042db8a6504812a060338087145607045404a8785da0bbc5f0804d15bd2a1637c86ff191e1bec64a83a118fe17bc541c3eb1a512a0623380d894ff09dc233861694fb0cc43644a7b96b602240c74a79866e159c34186c914ef20f4539c85510a529be09b8ade94db16bc1ce839b010e03ba534c7230eb929960f185dc94c704fc34c8e1694c30c347524a538b560e741cb8132949b16941ce8391031d21261c8838918520c6a256c62509591fae746824f1c751f7e73284331d3d1e2618692c68ebf017c0b5472789161c4600087eb103e1c2a384d2730fd11b8e4248726895b1bec37c86b10a8a30a2166c78925c60eda0f6c3db079106d616392b0834303c402f800e82cf14ac244415b8df216ca0aac56f02aa06320a6c36702b606d2098c28103c6084a097c12f06560c9c5a2412f96760cd45b540cd89f21bd417183570cb21e4a065d39b0f6900b61c481b4805700b4014802b019603340e0809500260054013814d02ce071409782dd072e04c40f68a61151202645468be503422a3c3af84f30b42142c28b8a91152e044c2568a8515260bc45418633267a15749a18a8a83db29941798131012a05f45558ac503da025c0898aaf0e122ada0f6c13102fa2b141798aab06020be41cb838b05ba07045368a6714f61bd4146933f03da29cc27f8633059a0cb45318a4d0a1629d4256933d14ee15740ab8a5283db05f456281a188d60e5c3884131838a0bfc17a81ed03422f740898be70a1e04c20f6c2ff038a4d2a0d0c1c5268904be0b3814d005a00a401580cb019a070406380950026005401386e3025e29845448097033e068404c8a81151a07b43ef86ef0df61bf454c8a9714d229bc5474a698dfe2a541d08a8b0bde36e23efc343112a07145f287df151e1d7c2d0850b1522044c2568a8515260dac563839f04f229a40aa8a9a94d3071424d818d080e0fec04747df88d61c460e285751b4d07b654181ed0dde1bec37e8a9926ee2a5a0f6ca83151211ac5f28711151e1d7c279850b0a2e2a4454b84ad05d218cc549933d0aba07b4545471195121444388475f88d607149cb85b28e232a2423581c50aea16ca386c05b011d1b8e0b381c5029a00b401480cb019a070404a8013002a009c09786e314da228404b819f034202645578ae904f61c441a1875f073e1c341b9836506d613cc2d08af715c22b3c0898aed0a1214345758af30cae2e745778ac70fbe055400783c300491f7e2d083430f3b07140c5475f8dfe2bc437d8af50712358454f85f11b711c361a1827b038a0e7c1b9836506d62bdc5708acf0ebe2bcc32b87df15d613fc5ce8aef0f3a1c323efc1c50aea16cc3d9c469074d1d7e3af83a88f3b11a41d5475f86861914159471184f6071456190730e220e7c37786fb0dfa2bd49bb8af28e230cf452493a08dc7009c00a8011002603340658029005a05340b3812f038a1d7c0e080c7012a1b8c1a1879d033e068404c87b309e616842d5850b0a2e1444388827b14fa0e7c1b9836506d619d45438a6915ae2c34572936d173a2c245638dbd0fbd29a61b9836b0cea2c4c1a1811314f22b7c56d8ac71b7a19543efca6902aa4ec2388c097038202543888899156e2aec55a86f5095a2ae45638ad08f6702640d0819f0382031c04a87df14fe1bbc37d86fd0f662ac43848b0116062bec537c4ff14dd2ac652486fd0df219d45588ad7161a4db46e14ab18dfa1be40898adf157e2b6a543cad502262c1a3d9c3891a7e1ecc6d04a7f84f60d0c0e2839f06e60d941b585d9162629fc3848b0515c62b4c580865705c62a1c57d84ff173a2bfc2b785b308e22be42ae8aa98b3e4e744044a7f8686071413d839f06e60d941b585d9162629f4235870d150e29e456b8b0b161a2b945838b0909fe4db45ce4a7982262b542568ad88fbf068404b81c1018e02543888709156e2a1c55a84f50fbe1bbc37d86fd157a2aec537c62d0abe167c9c884b08fbf11ac3868ab9095a1bd42ec8aba8f3b0d0c0e080c7012a1e743ef85a10a16145c2888a7514f629cc37a84ad14ee2b1c5c18a69838a063424d805d1b651f7e5248a6914de29c43848a750bb229ec32c87df14d229d453d86590dea11ac13d8343038a0e7c386837314ee19d42568aa914e529be5248a6914de1bbc37c86fd0dfe29fc53d8a790b1a0d6c32b85ff26de4c4a537ca4914d209ec1a181c5073e0d341b9836514fe29ac2c685d914f6195c5438a7309fe29bc5ce8ab114ed2e7637885550d362b762cf8add0dbd2e0e0aa8db294df1634378847108ee29bc53c855d0bfe2ce62cf931315bb4e044024aa9868607142ba818b031e016c1d093b08f3b070406380950e221e742d5850b0a2e144453a8a7b14e61bd42568aa914ed2b4654d8155080e126a563c343038a054c0c54aa9838a2a723cec46b0e1229d42ec8a7b0dea2a1c53984ad14ee1c341c4879d26b6298a543c343038a15d40c58a87031d2a6e9d9932a950f016c15781e326f91f7e37c86751b85) (ReplayFast.packedGroup 6 0x1bbc134809701b235b439e8aeb0e32194c3a640b38df21bfc5218a5316220f040598cc1006e1bfc37e8d1315d617242ed40b38552067c37c86ff14861bf467a8a5316220bbc28381bf0df633dc37785a5073a0e5c1c88439012a02dc66d845b0e3e31640598bd70b1e16541bd826f183a04c4637862f01ee1a0c5be883b03161c9409c8ab08b2b1be437e86ff19ea294c58882ef0a0e06fc03386ef072e0e2406a873d0e3a1c641ac85948e3f1be437e86ff19ea294c58882ef0a0e06fc03386ef072e0e2413480d50e7a1c7438c83570b2b20fc11886810ca60b6205bc439012a0aa437c86ff14a62c44521819f0dfa33d41778507037e019c37d8cf70dde02d405b8bd718b20d74134871d01aa034c2ca8461023e29b40d583a10ee63384392862d10761a0a38ec6f90dfa1bfc67a82ef0a0e06fc37d8cf70dde0e5c39e873f0e321c7441f87b70d060dfc317833518de04c460e44398df21bfc5298b1114860f042d78ae5089e1be437f8a430dfa33d45298b110a0e06fc03386fb19ee1bbc66d871f18b2026c1348d8d1afe035421c84330e7e360c38e8425101629b42b1859e8e3f0e6c1c482568783001400186ff0df2271c37e839d0712008c0db8bd70b960f042ed8ceb2766043c66d80991ad90aa637c86ff148600140018a53162206fc03389c717de00d413982a9150a1c7c38c873d01b2034c22d809519b64ecc572471f806a1be437e86ff19ea0bbc28381bf0dde1d6441f812b0f5a001400186ff0df2271c1ce83892766008c66d8d0b036e02645eb42a98df21bfc5218bef04e6294c58880350dfa33d41778507037e019c377801f00420aa406c873d0e321d6441f87ad02550aa637c86ff0b5e116c2278cda833f1be437f8a430552067c230845b08ca29b466d8cc10dfe1be44e38003000a4ecc2d7842508910aa637c86fd0dfe33d45298b1105de141c0df86ef04de3074154812d1a1e1d6c010871f1b3621143d6caeb0ca61a020cfc6f90dfe290c00186fd19ea294c58882ef0a0e019c37d8cf715da00dc66082a9183a023c045819f0c5a0e84670419f872216941ce818b0df61be437f8cf7066a1bf467a8a5316220bbc28381bf00ce1bbc341883f033e1c645eb87b5029e0dfc1848cba8553009c1cb839b0df21bfc01a8bef0426073437e8cf505de141c37d8cf70dde2bbc0988c6f0c5e1eb41544aef8df61be437f8cf7072e0cc40988c6e95db06fc09680d90eb2210439e419f837e20fc42287190e3e1cf43da875b01aa0dfc0cf812895d71bfc37c85ab072e0e2427782d915d333ac0888230878714c467843c18dfe1be42d7839d07360f0c01083c119b603b46608a43006e02646854ae58df21bfc2d7839b073a03b4521845b08c2336c536842508952b8e18e8cba95c318a431782b318dd2b7e0de813d0b0a2b6e9a9818095b3133c6754ad585de19fc0968ad1908a2b3e407875a958f38bc1278e5895870cdc0c14a7d8c5e29f253dce43072e0e2453d8dea957f176c02285dc94f70b4453d4abd8b3e035455b880a95772abc4024ab98eb221044044ab78e3a1cfa55ac5ab073a0e5c1c4932f003e06da558c773035120964128aaf90c21dca555c65f153f1e8c419c84b10652a6e37e86fb0df2186c33886730c96130c15d82971533121c9628290952f1bf437c85cd0ce52a5602d802c95271e14548d29d05212a3e10781e6951316e42ed4a838dfe1bec37c8a83151233da515ce93072e0e2451541e78396079a546c6fd0df61be467c865919d92a2e2cf868327362022544c5f3183d2a0e37f86f915052a1e9528e44950b1bfc37e85e2950717bc2fd8c1c8f5b1a0c3d6885510792a061f583a694f70b1c1184a6f8e461d0a536c6f90df6333c37f8ccd07360e2412c8c3d0bd21faa526c83d0d0528ae71d82d310570b2411848298ed221543ab48278e3a20aa3eec397072218a415c47cb82da087c2f8806b0126356a3e4c6830f370f54328c843105a1f2a1bec7c9108220a2118c6ff0dfa1bec37c86ef192a323c649837d18fa118c28187dd180609c42f8861710521c643e483d50462019c37c8a5315be0df463e85af073a0e6c013803701de28aa118c6f90dfe323c1be8c7d08c61bf464986fb192a1f7460185f10dde09c430b88270e2e1e6c3288e8f0c5e318c19a8397072208c40e682b88fbb1be432886fd19260df437d8c95072e0e443ee862f18c60ae437f86fd03c6178a3eec6f90dfa324c5298adf05de194437f8c8f06fa31f428184630df632543778e8f0d0617bc4218c7f0e3a1f2c1ea86f914a62b7c1be8c7d004e00dc5368a2a8ca31be437f8c8f0dfa324c1be8c7d0a06118c37d8c950dde16ac1ce83970c52194460182710be2185c4148719107e1a0c177813315bd194637e86fb0dfe0df42ed85b70c96178c1cb8391254d10763018e8c86fb1be437f8c8f14de31fc22f86fb192a17bc2b186fd19261bbc1cb83910ca2019c20e87db0fba1c5c38e882710b2185c1be827104ea1b246018be10c5218bc63181e30571194637c8a6f18fe194401385af073a0e6c0778a4d145529be5378a7b1d1e0e8437c86fd0df616ac324861b0c3e3a4c73d83db1caa13a42668c8c94f71be437e8c930df6325431683a1190d29be37c86ff191e1bec64a85f1180629bc32880270dfa324c37785ab0b4a0e741cb83910742)))) (q (q (ReplayFast.packedGroup 6 0x1bfc67b8567066e009c05b8ce10836294c58886fd19ea141c17780b30cd218a407b8c6f0e2f0e5c1c882b28cd31da438b883d0df21bfc5298b110dfa33d428382ef0e79189e70184191a8902ce0de80b28837011437f86f90b5616941ce8397071204e40d98bd7027604f465d8cf10a9e1abc3ed40b7808a1bec37c86ff19ee0cdc2b386fd19ea1bbc2d585a5073a0e5c1c4862d09fe02dc09c81b317ae04f4678854f0a961a4c23f86c510ae1c643fa84af01f21eb205bc6f90dfa1bfc67a86fb19ee0cdc2b385ab073a0e5c3d680b589fe06f417780f9016704b4414817e808b011433486ff0df202d4678854300c60f0c05986ff0df2271c2d5839d072e0e24007801f004206dc2758bd719d6043c3d640b38dfe1be42d5839d072e4bdc0998bd701662c42022c6ff0df202d467883c307360e5c1c8838926ae2c4402292f7016d0f0604c8d88808b1bfc37c804519c21bf41e085b70bb61bfc37c804519c21c9437f86f90cd204e40228ce107821bf467a839b07120e441cb83c326ae2c441778507016a33c42a185470df633dc19b8567037a1bbc08f817f0ed21c5c41e86830d0218a43298626808b1be437e86ff19ea0e6c1c48391072e4d5c58882ef0a0e1bec67b86ef0c5a011420d43c18df21bfc1cd838907220e5c1e19357162216bc1ce804301de290c33480b519e2150c03189c70b56003c38f8725006a2fbc1e085d109d61dcc675810f17ad1c9637c86ff0b5e0e6c1ce804301de290c683806d074229b238fc6f90dfe0e6c1c48391072e4d5c58885af073a010c0778a430b56330401b83c11a4a13ac56c8d1e816b19a403186f90dfe271c2d5839d07121c7c2c085850afe336c5eb8ceb036e02d422384eb01e2003a38fc6fb0df21bfc67b871f19761a64392471f8e3e1d323b9c389073a06dc37f86fd0df216ac55a8023162213ac3388aea8e9b0e441c483188e670e5c1c482d08e4b19a409c83f10df61be437f8cf7066e159c37e8cf50dde0e5c1c885370ffa1c944288ae10d891c7e28f83c30df61be437f85ab073a0e5c1c485e50d62188431282d509da08c467581110f5919a61e186ff0df61be41ce8397071206cc5eb866919e204f45298b11021a08c438f8e170bca1ccc358471f8df61be437f8cf707220e24349869915c519a637c86ff0b560e741cb87ad0ee61be437f838907860e740d98bd70df616ac2d2810f021a33ac118871f0fba3384246854d09da179433486b28e3f1be437f87730e9a1c7c67087dd81f236823b9c6f90dfe0e241ce81b317ae0e4409d8cbb0fba33845298b1101f21dcc349831c8fbb1be437f8389073a06cc5eb813b19761d342d583970fb71c7c3d6c13316211c7e37c86ff07120f0c1ce81b317ae271c2d5810f021a33ac118848d0e3e13b23cfc3370ace1b1453b867e8ee71bec37c86ff19ee0cdc2b386fd19ea1bbc31684ff0d8a1d6642b87190fea12c23a6c3910712179418e471f8b9219a42e043c38786010c37f86f907360e5c1c883890482307438f874d045235223a6c71f0df21bfc021839107360f0c120822d18391c7e37c86ff07861c7c38b88530df633dc19b85670dfa33d43778a7d0d921f74637473f80e2356a1e1c3c307d60f0c1078a8487871bfc37c871f0e2e106c67087690e9a0f0c37c86ff073a0e5c2d58137162203dc63785af0736010c0778a4319822a1439f81e300d630723a6c6f90dfe16bc1cd839d008603bc52186fb19ee159c0de8ac300da29b41d08cc10df21bfc2d7839b073a010c0778a430b560e5c09b8d0f006e2c4220dc6f90dfe1fcc37d8cf70ace1bf467a862d09fe12c437f86f90b560e741cb80f908351cfe37c86ff0b5e0e6c1ce804301de290c2d583971a0e00dc20dc13716210f0e37c86ff0b5e0e6c1ce804301de290c38f87170fb61da437d8cf7066e159c0de85a5074229b403684610302353420d813918520fc46b2854f07851c7e37d86f90dfe33dc19b81bd00861bf467a85af073a0e6c3ab883d0e3e31bc5298b110a0e0bbc0958129004e03e40778ce1148600d401b8bef19821cfc0e681e3183a01ac13783a114da11843cf473f8dde0e5c1c882b90c521a0a38fc7570df21bfc37e8cf50e3e294c588473d8dde1a0a38fc2e9037a141c07b81288e3b1bf437c93bc8b2b1bf437d84bb0c3e192221cc05b001d0dee420875885531ed41bf40a5873a016454a40458e2e2932021c0450df21bfc5298b11138e0e5c1c880a500860aa4007843905661bfc37e86fb0df216ac1cb838906f60b443248231022233ac24784eb152e13b221cc6ff0dfa1bec37c8c6f08721bec37c86ff19ee1bf467a862f14f510e6325837b8dfe1be42d583970712186c30f82d909da2ba2154c6fb0df21bfc67b85a507220e2402c805b00ba35ec614831d0a9e365c65d869919e1010e05286f90dfe294c588839d072e0e2404a81b700862f5a0cfc3e300a1032e37f86fd0b963972052d2f31ba61be437f926318b1028e065837e808b1be437f80450082029462c80a324c6374a051c6f90dfe01145298b110082028c05bcbd701670e5c1c48043821a0b4411840418dfa1bfc2d7839d073603b402180410bc5011637c86ff07360e2452182a90166009c00f8021008a330423280b704be316205bc6f90dfe0e241ce81b717ae1bf467a8a5316220bbc28381bf00ce) (q (ReplayFast.packedGroup 6 0x180c02143c38dfe106c2ff8c35169e1a6c1e14af79c1e14c474f4af59c1e0c4474f4a23944628d404e89fe95e71be41cd83891b1a35cc6cb84330a6235fc2e6825f1b261b64021860318a902966b285af0b4a10b474b841901492bc637f86f9179a2f243008b9e95df1a546644a3b8b6e16d437d86f90d66057c35843bd877a0e9a052ca6d0dfe1bec663807b8bfe30442f88cc880f3029437f86fb188a2f2466c8097147601ec03c8cc70bf6305a39ac0a100024a5c39a475d837a03e4175812c8317062c3ae4aeb806e09bc0358aec8c7f18fc2e04ae9850603aa572c60707ea49dc4104ae39856316c6264ae1a4d2085a56cc47b051603b255dc34b0da52ae6238856b0b652ad637b8614956311e40754a9784d6184a54ac6470ae61b420c7c1c5031d2a36141823c8b330cdc36345938b32164c087879b034e1d565578754950b2abc4284a7b8a1611ac2d94a638ba6175402947cd8b3e2aec0d547c9837a0ca409f817e8f3713ec08781288eb706f4199806b03051d0e17785070b3e2ae4094473380ba102a231c50f0265054e31086b2826b054c1ce85af0b4a0e6c1c8813500b2017c030818d08c603bc2e8c5af0b4a0e6c1c8823d085a02da249c24b261d118e1f58137885a0e9a09ac7330df61be44e68397072204dc00782b314f604d41528c70877f375c08f8d1e859b0b340f941358df21bec1ce839702a616ac00f8135162a032c37e8cf907120b4464a83bf022233b427584ef0783172495c43bf8a0e0bbc0df86ef0252374c3ad82c9101e2114340413789261ccc37d86f90dfa33e41ce85ab072e0e441df8dbf07d604dc58a846319c618cc1e04493800a1bec37c839d0b5616941cb8391077e0fac09b8b1508c6338c07c8b7f151a063a231c7330b5616942608493091e2a1453143bf8e661bec37c86ff0dfa0e742d585a5072e0ea42ed84c10b92123c53181331629054e0a983db077d0f563118a84877f054c37f86fd0b96176a0a9c7330df61be41ce85af0b5616941cd83970722118c0768a4502a604dc0c78b1516fe0efc07b83c1856631c21dfcd3f1a1e03246b441538df61be41ce838902a606dc5ec41538df61be40a980670b5e0e6c1ce846301da291437e8cf9008616ac1cb8137162a0efc66183c1006a2fc42e887c91ad236bc04b809925be36aa1e0c4631a16347c3cd8d2c877f141c2338277038200dc06c83d50e86062e3de87cc82a70efc37d86f9139a054c0c58bd90782003a0c5c39d071206da0a9c6fb0df22a5466185af07360e7423180ed148a1ccc37d86f9073a16ac2d28397072204dc0c58b1501e2054c01b84c109d633cc6928ce3090233b21e0c6f90df616bc1cd839d08c603b4522804300ba01f403f844b183e333c66f85f307812a561df8463151a35a46d7879b1b752a3639986fb0df227341ce85ab0b4a0e5c1c8813703162c5402d800f01e249e41598ce301fe31c2529c0f108711f2639986fb0df20e5c1c88b7f01f203dc6718c7107420ae40f1809288c70fac231479b8df61be42d7843b089e337a231c6f90df6294c58a8cc3004e1bfc37e85e3041e118c37d86f90dfa33e4177873300861bbc1cb8391057231c43cd87c888c71be437d8a53162a0e241ce81b717b2330c01384631b951e6e37d86f907120e740db8bd9054e366c231c6fb0df21bf467c85030086118c37785ab05de043c67684ef0ca61e6c34043bf8df61be41c483bf004216bc1cd8041152a29121dfc6fb0df20efc661839d0b5e16ac1cd8397071203b45228135036e2c545ec80371a16025c5464a95889e095c37d86f919be010c62e8603152d0efe1df8a94952f1bec37c8cdf18ba026c6c64a958df61be466f8a95152e29141ce8389036e2f6404c8d8c953720bc3a0c80f0e812a5e1ce85af07364a5254ac6fb0df2010c1cd83890c062a3612f8c5c877f16bc1df844e8f5b09dc23380d48e671ccc1f587330df61bf437f83970722178c2ed820f0b6e4a82399c7ad07b61bec37c839d072e16ac09b8b150b2a1cca542c6fd0df217243384a638df61be41cb838914c51eb637d86f90dfa0e741cb85ab026e2c5437f83890bb617242e582d3192a13bc3d647c988c6140c3e44a6385aa298a53bc2130bb91cce37e86fb0df216ac2758733192a19d43d64a638f5a3252526c61b148717242e04a1d8ace2b0c3ee86c890a70f741d347ad8df61be454687ad19d920a630d8a9b094619223fac1bf05de141c0948ad10d051fce2b383370d9205fc3eec85b0edf203c3b747db87ba01523d6c1111be51cf639e8b7b16da050459a473d8e7a2f0c09e8cb48efb172c2e04773874219223a6c30b0e991da60a08e168e471c8c3be474d861a385a05bca6d150602da30bd30d0c2d1cf609f813b17a51c962e581ec8e3f0e4438cc39b0479106e37c841b16a119a6188821a88371bec37c8c5d18aa298c61d43c3827e385a05bc6f907360e446ad823d016702cc4fb8071143902ce036806f168d01161ed83a880871bfc37c85a5073a0e440218045031e2df2022c0430df21bfc2d7839d07360e5c1c8838907860114077935714862c4438c8a6d00da341c08f8d3e808b011402185af0b4a19a40de86fb0df21bfc67b8567066e009c05b8ce1083602cc0c0804307360e44038823d18391c662d28045008616bc2164669885a29b2059c6fb0df2) (ReplayFast.packedGroup 6 0x17247378e33049e0e6c1c482591cee172c38fc5ab072e0e2427782d9080d0e762e4839c8e3330d434b8c568c4f3a7c1278e48883b1b64305441b8b72003a203c6fd0df21072201c4031cb10e7637e86f90b5e16ac1cd8397071209641ce85cb089213bc16c840708361076571841d0cae1954613441d8df21bf457182310cb2313a20dc39707120b6495d8a871849101e1cb838905b216ac27783c3158e1be41c883890632100c57c86d9061a3292201ce3f1bce0b2418684d918e90ffe425881887873a741278e44873b1bf437c85af1d3e3924754824f0b96112473287df188e312c32b865502ab4b940fa414d8b6e16ac07884ef094102de75185951d090296672869719cd01fe71d82c91d2501f634d8699026901ee0328cd70d2e335203cce8d08663952032c6fb0df2327c6528695194500b62db85b50dfe1bec37c839d0b5e16941cd8391071201ec04a825d005a1acc3588a3b029a019402e8407080603ac0c6823d016e189c0168a3b185238fa032c02d147630a403c8e32805b0e6c03d80950712097403c86ff0b5e1694016805b00c6354c20e8e6f04a601942168e6b25ea08b405740658e3e00b61cd807b012a0e2412e86ff0df60e742d785a507220c7403e806500ba03ac0c6802d07fe101c05b807f014a094c3a68154805b16941c8839d00ba063404a839b0b5e03ac1c4831d005a097437f86fb0e32100c39f82530786106c0578a25169a30c4580806b1ac91cfe2d28391073a06347078af50e7e2cec5c4813d18111c662d28391073a063404a839b0b5e03ac1c4831d005a097437f86fb016e01fc313c253015e17446228c49144a1f2c5a645d18bfe289c04c8ba0815f2fec2ff8bf680ff16941c8839d031a2bd46af873f180a2cec0368a0e80cb01f41c88389063a0e6c03d809504ba01e4701841d1cde39e40328e6b04a6189c1888bfd00fe30ba03ec07b012a0e6c1c8807d0ba2107203ec7d707220e2418e839d00f60254016839b04ba1bec2d2807d00ba0634510841b0e320f0c5788c49188602bc61847198df63a7c57a87188787106c37f83c30bfe3142510c76900f501f61c88389063a0e6c03d809504ba01e4737806500fa189a3ebc5a507360e442a785d180ba08f20aacc35169230e43e58a20814b0e7404a802d014a09345fa8bf9170e2fcc5fe81411c15029637d8e4915e637ea03cc07b012a1bec37c839b07120fc4541825d00f2016c51d81550fae2bfc0af873f04a602946258c490d2a310a0afc6f915de30620aac07b012a0e6c1ce85af00f2016c0758a3b07120fc412e8a830df60e440aa815f0fae174457f8aef0e7e0294580825318612c0610a869718912bbe2d783f10b4a10b437f8c11182e2fdc3008aee95ff01e402d85af07e21694216839b00f602541c4825d086e2bfc577873f049a2fd23ebc0790e3f016c38f476984a6093471f4079873601ec04a838907e2097454185b70b6a1bec37c80650ed230a435986b1060a147c57f83f90fae200c3cb821b043a094c74685ed00f12bfe21b8e3e8ed30e6c04a838904ba0fc42d28391063a153c3b48aff1862327c1298af695ff0fc42d2854f073a0254016843715ee2eec04e8c328ed30fc42d2854f073a025401686fb0df22bd4129843715e2312c6248c43015f1a5c3b4407b80f62a0c57f805f00c238cc6148aff00c201642d785a50722017c03d8a831c060e740c680af0df20e2418e854f1cf21cf473784490db2173473b4aff80f62a0c2db85b50df61be41ce85af0b4a0e6c1c883891b06017403183ff080e03ac69c818d1ae61ac411e8d891b2e0c7405b822d15e70c44581869518192a0e2d783f1254510762d7844c80f7107403d805f00c22a0c6148e3295070184737805f0b4a0e441ce8059031a0e6c1c4831d04b2189e7018e79062216942a786fb0c4e38cc127871998661a5461c46278df2010c20d8603194901ee20e85b70b6a1bfc37d86f9073a16bc2d2839b07220e2412e8d8d1b06017403180eb1a7206343138d89045a1c6454186b1080602dc03d8c14950735cc37c83910712365c18e831117e6303c3028c068e331bfc37c80b317fa18143008c168c4f0e4402e8718883b16dc2da86ff0df61be42d785a507e22bfc579805900be10b43138c290d661ac4182851f083a29b41fb87d710061e5c10d821d0e7e18143008cc68e7f357c1168e8c883b16941c8839d031a0e6c1c482590dfe2bbc20e8a830e7e4ba45fe85ff1ab601c45a7473f8dfe181430092f916e217ec39f4a83950638ea20ec6ff04361e5c40187d707f210742ff860517f52bbe6af84191d19107637c8043150610745ff46278b4a0e441ce805900be06342d783f1085a0e6c1c4831d0a9e189c5808af715de09641e14aef8df616bc1f885a5085a29b457780a4960329b437f8ccb193233142ff8af48c4f0fc42d2854f07220e740c686ff0df22c0431383110a62327c6578b65196a30242ff80711abd189e3138e0a9607302434b8c1a9603359420c8e9695e72bfc1cd838904ba3634581805b16022bfc1cd83f1071209746c68b0300b635cc2d2839115e52c0e6c483f10b5e16946bd842d1a72093c116841917e92bfe38f805900b62bfc580cc291af52bfe38f805900b635cc1f885a507220e24579c31d0a9e365c57983110a62327a57dd30504350f0e1e18af98c0a))) (q (ReplayFast.packedGroup 6 0x6fc3cd45998de616623dec6f514f91ebe0de8ac28d071bd434146818dea1a020c0c1bd030105fe0de817e830706f40c146df8de21b7a370c6f10dc11b7637886dc81a70704069467f8dea19fa361c6f30d8503660e080d881ab070406a412d837e04b2094c1bf025104ae0df812a8d8b1bcc36246c98de61b22363c6f30d8d184e37b86128e031ef438047718f7a1dc23bdc80f0ef51c4e3d787128f571ebc3d547538f5e1d4a3b2c8030ec91d4640187508e93200c3a4473190061cc2395c8030e550076416801c8ff321043fc47ff90aa1ffa3fec8610ff91d8e40f87628e8f207c3a3472f906a1cba394c84b0e51167e408859e900b202c2cf47b99012167a3dbc8070b3d1c86402859e86ff1ee41bf471b8f6e0dfa00ec71b00391c06390801c80031c0400047138e260002381c703000106960dd81a4834f06ec0d341a9837606a20d1c1bb0345035e0e080d6835706ec0d54b478bca2d1a54ac6fb15292aee37d8aba95d307245744ab183922ac2231c1c708c51eb60e087ac8f93156c3e44a7f8dee29fa098c2f902612b6637d8bea81df072407740e9839203a2076c1c901d903ae0e480ea831307140c4418d838a06320dbc1c3036d06ce0e181b28c331bfc30c4133838e04ca36ac6fb0da91bb637c86ec8d231bf434841e5839607920f4c1cb03d11bae37c86ea8dd31be437446e78df21b9a369c6fb0da51b4637d86d08d9f1bec36747b583922b6238ec02d0e390816102837f0f6a1e2e420878a95970a543d3821a8f770dfc2cf8acb0f752dfe2e2923a8f631ec41bf4b7d86fe1ef43dd4b7b852a08743d3d3350f4d2dc602c80db011d2db61fb848908264b6a5adc0db01752d46992848a84c3133429592d684b7096c1c28260846308c457c84068e7f187c2e0470b96a238fa118c2310dfa1be439f41538e16000203dc6fb0df2054a032c06500fa1bec37c807a96a30b2474e4b4f8192027a5a3c6fb0df2151c31086b0962b49d43d14679805a1bf437c85ab072e0e2416884eb0cf12c4e18292b0961700b496f47818a5e122239bc8030e6d1bbe26c83b880ff14bc245402d8b9601fc01642318dfa1be43778cdd04611bbe32a865b190901fe37785b70b6a1bec37c839107121acc3588545062d00b603f87690b5e0254227839b0712095c377802d0b6a1bec37c839707220c643c08b151602312c6248c310d2e17245898ea88f030e441c4831900fe1da42d78095089e0e6c12b86ff0dfa1be43a68c31186a30dc61d87810bfe195c948478180fe1da458581f50f02212c3c88b471cca10ec74f4b47968e2bd4188843b1bfd2d1e3b4821c8e0f1c1c0004b1385a62c4a58ac54308212c4e61286fd0df2312c32b8c4696231bec37c85410d612c161dc865d0f8620de40f8836909f207c42746ef8b961bba53cc54718511cfe39f8cd2907f2c1474e46ef8b9201fc04a86fd0df21bbc2d785ab07360e5c1c484e905a6113c12f8769080e39847228e851d3a10ec6208c251896311c26284cb057a0b1453c86810d2620fc36f884110c92c1e7328b071d512c2e717843b1c7d2c065858b011cb129e637d807f049a312437e8c470df2312c37f8c450dde0e441c48ea90d2e1a5461892f118860c740ab8791169a212c3c092c30c560b8c2f48a78961b0ee493a8790961710dc21d8e4c961338bc1678dd6960f13347444b059cb2133473f4b01886a39ba57fc11901f60a42579c6ff0df6010c6778697195d2bc696e81f4814b1bec37c80a500fa32b434a8caa95df4a641fc4ae38db22a1e09a8a838bd2010a51dc53107f1029637d86f9014a32a2510c5c31d01206e71f82c71bcd182e36c88351036182a415c42f10311f2e0fa86db8e1e1e1a313ce9d09b2379a1cec39d0db639821cec627073901fe2e4807e8e7f320432b8cd08e3f1bfc37e8ce90cae322236dce5109a2375a313c4cd09b2377a30ac001043a49cc38344ad899e2062201c657258d01fe03f85cb0b6a1be42db86fb0d661ac428f840307360e2412c86ff0b5e0e5c1c882d3062e151c22483c30462320c38f8c25257639da201c3051c7e3a742568e7f05924b1c2688de687871f2c6e982cb150d0e7674284cf1be505366e984cf1c6d01fe30a839d005a16e42da839b072e0e2403f85cd04b20b4c0a6873f07120e5c1698d8d1af6364c36c882a829b173401685b50b56365c3138ea9088e101c208854309d901fe2e4839d0c2a0e441c48319073609640a68403072e0b4c1e1830d00fe1b6a1e1c389072e0b4c1e1824f1441053631385c90b560e5c1c482d31d52101c27485430299100e74f85c9072e0e241698e9d0b5613bc2014a2789b220623efcaf90dfe1be4650860119491cfe22380230822031497b800e8c2b17241cd838904b20e4418e839d07e20e5c169874d0e7e185403f83c30fbe38fc510c6d904620b2c6e9481987721efe00087bf10961c0a03fc389072e0b4c37f86fb0df230ec61c8c3518461a5461983fb185e17bc03f47df87120e5c16986ff0df60f0c12782c918f631e42f48e8c8c2b0e241cb82d30df21b6c1e186151c7e1b6457c8ca48db71bfc37e86f9186230ec61b8c351846195c2ff8e9c8c2b0e241cb82d30dfe1bbc1e1824f048a0b241188c7918e61b6c22c8615260e10f239fce490c4e1cfa3ebc84b26911f2e1648a868e7f4ab4754439d873a) (q (ReplayFast.packedGroup 6 0x130c1e54b9d9c6a16ca16dc7d90e2a1f5494e8aea805f00bc16d85c5173a33942e180050ca6332c6548433086e323467391b2991b18940028023191a40743c383db097649dc6754ccb8c4a0014127825319c2332a673c4bb1a15332e8d28ccb097633ba672cd2d195210cc21b91ad0046405a646cce119123232670c02320212e762e18b9d19c2171416d8d49195210cc21b8e1d1c3e46cc25d8ce719ca03c48a28d3f21d5339670f8e1d1a8a34e46724ca5994a1f626a4cb9d19c2171416d824f1a92466c874843326361bba665d19b234a10cc25d83f5093a1f442618cca9a93170c2098d489a9b13646034d4999a646926a2d01324fe3e7269fc30b05962dea697c2cb180d2e762e18ce10b8a0b6c5ce8d2e9a731f641168ca49a5f337c8d24ce18b8a0b6c0178ce1235a10cc6548d2d849e467a694cbf30f8d32a665485eb0bf2181c10c8715104533862e2802f233e0b6c5cec24f19c208642fc8ca90b960f6c5ce4ce18f2e49dc2e58c6285b7171416d8ce1236243cc84484d90596301c2e18f1123aa34961f58ce29a27090c10e4d0fa53a054a685c625093a33641d44ce58c4a33946754d0781e20c2c83b4cf98d761ac419f86d499ef0bdc3484ce999d20232631c3db18c60f2254bc435152d33d610d8cf38f4e0a4a678c3f719df104c1d54ce78c4a339a639c1f503e6092c32f865d0a061b841768c7299bb12642618cac85b7171466e42d785b60e0c16b4a97952e0ed2676c30b25a533ae24f83a30a3e4cca674c3470471339e00683a919cb0eac24f83e7157133862e28ce099c712ec1d44ce199ba170c8ea8cdf8976011266ec02f2389336e180869099b3142c277453b8a7616ca66bc00d0b81318e2178c6299ab0f6c1d34cd389760eaa668c6250941037606e808a999f004c0a94ccd852e0a42665d27524c92fee5fd86ee999311b430c4cc7879e0e8a5f2c7d10faa20cc94e926f17ca1972662c3f919874c942444c5b8faa49bc1ed84c318b533062e1901c99771c4c3f78487094632d638987c7195b0edc655c3cf075132862518a48830f058c0e281870b6531fe253848698574c941fc47378e6e1e5a524c711090d00be52485c5005e093c63f8ca1185632b43c8879724ce49dc1fa8433195532b612782190bda2b9421990eb059e42045f3c1f50f0e1d443f68be6995732248754c2b849e104c2fc85eb04321e443cb83ff0fda30ac3034ca198fe2f82642c3eb075131fe1278c7f190a3284654c3f515ca1f642f68ca58e2a0862650c3db0b9610bc21b83c9004600846468ebf059e301c7ee4c9987ba0ea264ac3d70791321620985f90bd608643c8879707fe1fb430383f30906128c35bc3db07451ad635b85bb0d6931fe26184d10b960f6c64983c5004210bc1d38ee508260fd482c8bf30fb100be2e28c852362133463a8c1f203600bc00f8c98805f171464291b10b8613348ea8c75192a2f748a6802f183e406c7118e2118fe08b47d283a7075210ac21484bd0b653256266802f0f2e1fb462d4c7f80be46c42668219048643cc16783a90946121c3f3927526f631fc1dc402f899a0f3c1f583b71e221f0c3e3927525f64b9c87982cf023207cc0178702990b171464285cb192a008464cd0f31e220b3c6039088992b0f6c7118e21192932162e284d121e5292664c85c523463214524919b193f10cc93287c118bb1f4c63a83f49493008c808843707b6292462e4c998b8a468c64c919b183b10cc2668c7518392fee3e183ab24de2fea64cc5c51c32386c2e583db192b324c1e487b318a1324e2e592d0876310cc1d84c8f802a1c3a646c0231fe5322616781f4990f170c87a4c8589a243a25a8cb5107ed320e3bd837e98ff046c2178191018931f63e287ed188e0eda420c52d10821f9c3f492750fa60edc53e83f698eb104c60d483785920edc16687c3253a49bc41b8291090e122c32f865d05ca149437084ff18e71a0c638d39b10c931be93b8c6394920fd262ec3f50faa49bc62dcbfb0751315e12681f497cb19f45f24c558b864692628c3a9074e14242b885b2989f14343484c4d8b8a466a625c2391255311e2438c43879e310625183a8987b005c3874c37849a0862617c41318570fcc1d584a30905309e1a28ad896db1fb493b852d16d9308e0fb81e4983f10d460ed28b07e9306e1d383ab079e128c60ac3b7181f4a1c2434c07823e004c601c11925f6054a5fec70f0f520a425fdc4a3090d2fe63898bf78fb20fd25f9c0130e252fbe1898bee97e30a4407f848697df0c541cf4beb88560eaa5f4c0130e1d2f9e24380fd8e1e03f408c4be5890e0a4425182970c992f8626684d121d52f76296932710811cc6398879697b70d2436a4bcd894e0a9454c4b9d885e0f225c3c61d0d961ae25c1c30b15952bae1858adf8526086c56ac297043e07a2562c80d10cd2b0e1d88a9787ea29f61e78a4988260e9a3ebc7d70e051f8e3f1843e943b072c29f4861820a03f43a5c2910e96046242ac3dd00420142425c41907e92106296848a906b10d41dc482d904e201240fc35b270d20460de92fe901f119457545d18c0a17423cfc6f30f3d1d0e0df8742901706f450e48098dea2b52403c55b15bd1fce1798a48816b158405a4679837a1fca0bec17d15890f061e086788ebb14043ae48038dee2a5a38fc71f00851fd637a87f48f37) (ReplayFast.packedGroup 6 0x35fe2f985f1193935ee11c808a9af3104c6c68769168d20fe21a931c814b16ac274883f014a3a7a6bac5fb043135863b48d8c9a9b016411e4d2f8db23a6256dc1bd066601c456d4d2985920552675c01125d532965f4927a95ff07dc57f4b47994a0fd203dc391071201ec5a38316962318945884c6384aa07c262ec0210795316e4a185ff12791c6637f86fb0e31306637d8af30c0230646194c5394e61eda61aca7f15361eb260cc601183130c6946879698331a5c6294c179c920b247544bff87f615225f2cc310dfe1be45f28c3a97f71a543cf4bed9d0a1b647444be58bfe30d25a8c52b16a12f7e36d81f2973b49d41da4b85886e10cc6bf4b0584a6093c6bd40af8dfe1be40574af980221c3a057caf9015e2ffa57ccaf90dfe1be460b860118312b0e2b4854e9067018400747cf868e08f227ec27f0c3110e602682ff265d0ec6312854501e2127a176c7bf07690b061e785de84930bd4169420584fa03ba0f7c43307e9068e1278db881fb00bc07e81a303dd080e1278433195107be102820303ee083c124824f195207bc21987871e562fa48514249a3c23c7487f909505963532102c0cb0e4a324c1ed842f07520e9c65485090ae211a41278b9c840707940f38297040635848f0843321fe0b2c3778b150521080e2e5872507b60e9c2ef846918e5068e0d1802f01fa368462d8ce5040607dc6b48d2f22aa1f04266843318b9080e6728c5b03ca079c6b08341200a41b410183eb00a6036c54642039a5e34a477d41a381fa36842e1802f0762316c0d181f7041e35a410182cb09a208142198bfb0dde104c98d4205a122301c78c4203a0b643ec77384cd0866004c40c41a38ca604e462d8da10b8607340f281e71ac236ec1a083070612081417682cb05820f0c6e68dd11b9e43ec26684331952090c124837f05521dec3c581a3040610e427e910505560e7a27ec00907e208cc1418f8b017e1064278844908d22fb221cc1ad09e22e12176c1e7052e358462d8c6305221e8c3d4883324ee0bb467590fb07ea13446d542ed8f5249dc3d192751585081632982d707e211447fa90231aea35e47ef82cb09a210cc6318c07160a2f7c12482ed04090ec601780fd18b6072c007843900be00bc1d881f7041e35a476090231ec20044266843310310ec601781e503ce35846dd821f0682408c7b0902d1aea35e41838309047a133421984190c3a098c5a883f51fbe149429087d10f9e1f545f2801724ea1cb493782c1076201d42438b7d09fa11942cf4dbb83ca079c10f829719e936e618592ac9ad3093c6b44d61849e35826d5c6050cbd368621b8d9384a632a2561c4cd08662b0a697d155099a4992683c6c519b329cc52b4837842a0a4a2fcc22d1b2514ee975821a85b701dc397870681fb00bc07e8d0705b5123e12692b085b7170c07e8625005e0fc4329848f0a760b6c2fc83f70a3e336441b920a99b312ec1d48cd9093117e62e184130bf22a04669821b1ea21e5c5f490ca8a770fc424785c30396368469786250b2a12ec1d483eb07ca0f9c6d5853b052e127c07882931e0641dc94e8cce9a0f170c1858da11a0d36ce11680171abd341e18581cb07e2123c6838d2fa462463c2a280f10342334482884c3183d341e18586250b2a12ec1d483eb07ca0f9c29d849f093203c468384c31e0634bc870453b8a8a383429d4dab83ce17643264da18b86072c209841919a63682247c1cb0e4a324c1ed83a9074e123c25b8469085a49fc2264da786ce0c5a6d0cfd914a6463a6cfc54501e233426cdc2cb0529308e10f8c229b2f0ce418b4d938436005c975414582a61d8c0a24d898a8a1aea0bdc1b3018903f601780fd02f647ec6b081f7041e3d0c0f892671b1242f26abcd571aaa0e7a617ce071c0a0e7a5b6c43f10834c1c55a417b81fa05ec017884103ee35a2420c02f1ac205ee0178c5b23ca13340bd820f1e424264697910282f7316c8f284cd03ca079c10f834104321e443cb927524ee1fb45b68ac3106a10bc617884107ee05ec28f82792056457412c805f06ca0dc405e808302c9362600987029b07187432386b89acb318c0fb8d649ae707dc63141ef859207ba6b6c2c9052135a61648d6583de1e0c3c29273253a086456a82909ac30b246314d5fa5d608626adc2a517f9318e0f381e5052e087c14887a7043103f607e8c63005e47ec6ad92249a1713646854d5b8592449c85e84d9180e3d0c6a9c20f07d601540f383a91a930bec63ec515026531d62398c73850a186257fc29703cd20de1648ced06161e8c5659267043e308c0f940fd805e090c63180fd099a31d4420824b099a31f42e188390f0e1a4c26682c9106e306c63984130a4a2d42420d02b099a2bfc420915c95ff133402f91032132306c165841315fe301c1fa8f21085e083c94780bf03ca079c1a08a8c81fb4794017911109a20b3c07e87870f5233360f981f7199a079a63acc75183d35169cd86829a7f1b042ac87ba95ff1f443ea87d926f64a7457f871281fb1fb43a89111214e121c16780fc9a731344167811a9a5b13341db4c6398b639f473f91fb049a41243928c9307b611146284c5b8b96324c62d8c62874b0e943704d0b859e301a106c20d0556079a574c47515d133ae2098a811e32424487d8ce789a234ba672cb6d19c31e5c3d48aea999708b403a4c8d879e))))) (q (q (q (ReplayFast.packedGroup 6 0x17d46058c9b084a08f2201c5e9077f00b405283bf0c36170c53043bf8b2a057e01680a50c3649c2052c3bf1d3a057c32b8655080608c423f839107120c64963851f019602920afc40302be0efc74686fd0df60e441c483190bd232f2201c30d00f1057e03c830d077e3a7411880790dfe1bf41c8838902be1a5418c8cb70caa100a0afc6ff0df60e441c4815e877f01e402086ff07220e2436c8e9306320c342f586950bd22bcc1df87df07f617d464d43bf87360e2403c86d91d2617ac2f48391063209641df45eb80f20c342cac39107120c6437f86fb07360ff665c860104b230e2118c02d00f21654118861f0c4617ac1fe8e8d0db23a4a2f5cd2f1d450ff603c830d0d7e0e441c4802d04620c6431185950dfe1bec1cd8397197209641698c3918f6180438542318b2a00b473d83fd046116560168079026a165430d86231d021afc73d4595950e28aa21ec6bf1d310ff630d8a2084632fb473f422396f22f4210bc13d16d501966118216805b00b40328e8d00f20e6c1c8838906320c3412c8be4805b019403c839107120c64186802c816f343c14a407d987230ec34a8c32805b3a34020802d0df61be41cd838904b21fac61d893118721a542e084051831019603c807d07220e2418c8065005a1bfc37e86fb07360c3405b86bf1d32192c1118c0b14ca08e2111c5e9016f01f403c830d07220e2418c80650df60e6c606823d0df601e418686ff197208c4212804080cb010437f86fb016e0c341118595197235fc1fe840100ca32cc2c086fb0dfe32e422c804107e24bcc61c8769108210f22cac0410dfe17c42fd804319361a542008af2816f00b42e081cb250501f603c802d0dfe1bec1cd8391071202dc03e85950b82072c11c8319122e25fc2f889828b2b01e405b85950d2a2a0a2cac13500f202dc03e80410dfe1bec1c88389063232e42ff8ca307fa08c62f58c9c82bf0c6465c40b78b8601e401686fd0df61be42ca86710e32192432584a3052e057c18692c1016d057e01686f90dfa19c4020839b072e0e2436c815f05a6096411883fd07f6270c2e045958b2a2a1c03c85ab0db202dc23f80cb09d11c6603c8ae31d45165637e802d256d0efe38c804280f33a5c1df80cb1cca00b437f86fd0bb60f3c2ca871d1d121e1c03c87c5160e0eda536c42515011c7637e86ff005a17740fb8e4903e60aec38e8c16949f111c20840af885e02ba424c22d0431210e2c8836115b920a61b086e0903717fc3008b468e9b333c97d81148d5f1abc0b0471f9656043452c4675963e043c52745ed81e215140b145af96322e4409f8b888b4b12342a543d58132025c5a343c38b7a16fc358815d0d650f0606d8050877f170c752439d83021eb40d0cab70ed9057e6e68a6c829b0bbc2838681156a209c42140418196010203cc02d0dfa1bec414404187360e2412c814d02be1c7c0208079109216bc0d084490e9a2f920d0c5a5029a057c38f80410a9e01e442483d50df62bdc7468e9f15ea32cc2f48af2829b057c0a6871e82bf01e41ea85af089606841cd838904ae1bfc37d8675161631146248e550be2057a0d0c3d5170a2c046c6414d80f230a4020c1cb00f2010401686ff0dfa16ac1cb83890bba176c10781f7079e068499784eb05a20f041ce83c315ae0b341df8dae815f090c5a34079805a1bfc37e85dd0bb607dc1e7871f041e01e410f81e9015e38bc2d584eb029a17b203cc6fd0dfe00b42ee8389072e0e441cd871f041e346c03c82190f2e1c3c009934080f3090c03c47c188664c7238fc6ff005a49f238bc4c305760b32020c0cb0081189e163829080830e6c1c482590082087c03cc71707aa01e401686ff0dfa1bec37c85af08921c7c56385dd0bb607dc1e78627076a1f0493987d304360fe4182851f00fa1ad47244627849e189a38fc6ff0df6057c624471787aa00b437f86fd0bba176c0fb83cf0e2e38bc56392888e2f10cc40d40799caa01e471d87eb1615057e5a385ef18890106020802d0dfe1bf455f815e8ceb2c146b04041819607941078041004902be2ca87168083010401686ff0dfa1be42d58023003e057c0f281f7015e176c1e785ed09de13ac31186730576347a2f6c397071219d416c8a770e3e2c2469985ed1c752c261cb83890cea0b6438f86fb1caa2c242f88c8a9a670b3416785ed1bc529de6998e61076e1f1c5f98dc282bf00b437f86fd07360e5c53b40af8046130c33a839d0b2a1c5c0f4404187360e2412c804100461bfc01686fd02be07942ed83cf03ee02bc6bc4d1f9ba60b346eb8d1f180e36ba6e9c39b072e0e441c48dd31a36301c9a040af8b5e112456380af103738fc313c62710360b32313c4c30cea189a6bcc5af04321e449338449015e07c471f4041819601020afc02d0dfe1bf41cd839702be007c53b415f805a1bfc37e80411bbe1772020c5af0896000c1ea839b0712379c12e8d8d160201040af8d79011d0f5671983d5049e39ba33ac6fd0df20e5c1c482d10ce90f56719802d0dfe1bf40658e4d0bba176c0fb83cf03e21e1c3e283b71bb6130c26784d91cd20f5473b4b79996604ec5bc4df3861a2dea6f5c2bb0ce5379e2d7839b0712113412e80ae9bbf0e6c1cb80210425373602185ef0269372e00f81a09b7f018c2a1840e8e6f1cdc0504dbd8d2a2f0a5f2c7df17c936ae02e84250819) (ReplayFast.packedGroup 6 0xb841738be318ee31942ea8e1f195e1cf42338591153a1b5434885d916f2194c64b85670a0a210a54ec1c715ce07145b281c3177606e431486450c86329c5bc85610a022a72719c30b0b620e6437b878b8c3232ba3aec30b1c86388471981c715ce07145b281c9145e070c5dd807d03720e3c2d3839906fe295c1548741159e38ec539878b192e38fc5f180350eba329c71b86d516f2174c2b38599040e32bc0e684670be203646048067048138fe1858e431c4238cc71f4e4383862eec0e2836106b21cf470f8c769c4307141858b6503862eec1c785a7065e0cdc6328e2116f138fe0e38ae7038a2d940e48a2f03720dfc71d85d9192d38ee56787410a0a385a71bc6290c822de42b386c49c670724517827304ee2f8c2ea8cae9c5f0e1c711c6610dd9388632186d49c3f0e1c33186ec8bd317a474a4e1b9c0e1b5270cc6290d05385e01b8465025a05bc06c4e07870e1a8c6faca4d0dd936562d883990c312efe5df8cb387d607240e38050977f007c6ca81931be92da61c386ea960707240e189fd04ee2ef2554c1c3038a2efc09e8b68842f070c0e2821694d7070c0e281c714a204f453548318372088a315c7ad02de04a203ec693070e1bac03e42238dea0bbc2838aa880fb169c1c786930da607240e181c50b621cf41118e07145e01f4315826f04ee2c0c6398cae8c5707145b285a7071e1a4c3698cb30ace0cdc0e18bbb0b220d840e38ae7039228bc37881b91c2e2df44238831195e18ac65885d3192e119428287ba8c57169c1c786930da632cc0e38ae70a0e18ac341483183722df441881c917de28ba70bc1c3177616440e38ae7039228bc37881b905d60bbc5f18cb10baa32bc23385d9156a325c4178505101901f62d3838f0d261b4c0e181c50e7a088c70385b107321864657860100fa383e1cc838704b11c6e55b871a9c1704341708c830355088e0e181c50d361a5c1114e078386071434a8217842e2f02701ce011a8610647044dff884a36ac2078b13014a0e9a6fdcb8900f5379e1b9825e970f15ac5c34de38ade1e726efc56f0b2d01ce0de81c100e5376e02a80ec9baf12f425f807a9ba70f2c23583cc9b9b0d0415747378e6e08726e1c40f08d210426d7c56b085931761ee8c5c9b5310dc5774d8d8476246a579c56b075211c45794d7f8b7612826bdc425081533e62f28cf89af30f641d44d6188d2189415b862519a216cc24f4d3389660ea2697c5731a3f15dc1d54d1b8b960f6c2ef4d07839207140464ccb8392070c1cc8387198b09640604cbf839207141c783991af532f626892c69973070c0e38a7102222f1a65bc4cf058e4b1a651c1f70bc132762e18de0993716b42d384c10745322e0e481c325dd31ee0e481c318cf008c22380bc98a30a841494c498d0a192a622c2c71c5930ee0bf81a7155e1d9a61cc37b055130ce2c88361035130a619b86c498331a142f0428f81ee0a3a2d2c0bb1a6d030e2b485a48183030400180c2982f15bc0c743e387c600841e4423f9c620b3c6ec423b84760e3411f4c0d886a2062605c055009e142c23c807a97df09dc2338ab497db025c1ae81aa97cb0bbc33f4b91884a0e9a5c4c5110a120f2a119c233046a01e25c2c36f0cde1bb254ac34515292c4e030844708192c462678486961711e42ef4b0986ea06ba2b6c56d0da52c1e35686e8960b145c580c51307512bf61b986ec95ef1ad435d861d0da92bd61b786e895e701ec571c50b15bb14241d44ac7819616cc1d44abf8756103c1d385110ad211ac03d4ab98a56331254ecc530d892a1e2bc818e950715d40c74a7b83d20be40f2420b8416079a53cc1e50682079a53bc52b09152996234844c94c30d0c0f4403f823e00fa515c54119a1288623d8841851618623f5c50b02691f7e19e81570f391da621183d900f51cc61b681b68e3b10bc06380be8e330a0419d80788e1737e40b78da88dff0e3c1cc82388dfb0c640b046fb8392070c0e38afd13ba026453a46f982360ee42fbc7530f8d17ae2da802107ba214c1d483cb079210ac23485b38a1201ea2d5c541081d16761b3815d0365166e1638bde8b2f0d1c3ce45958cca33da21ec509091a13b2203c5970b36167434b83551a0d100e07b84fb02510ff62b380710bf606043ee86c6877f0ba4317867e873f0dbc33786e887370d2436943978a360c0c99743918a3604ca1c4c22d19961cc410c432187ce178218fc5b90bb90ade2b58571093d0ad6048808d050603b2016c02d18a1061e0168186846300b45f74135805a2ae2065c02d14f502960168a9c80f700b42d94079805a0e7a021c31f07020c82020c2b707160ad2016c02d0086187403c80410bca01ec7518e990df61be47218a79049e0b2458986b480f3170c01680410bca01ec58885ab072e0e2474980cb0fd64bcc16984e9080d010e020802d0bca1bec37c839107121ac43598547062d00b60528135008617a40168079014a186c515407987220e2418c807882bf147c217841080f301e4052813504620c340af4231887a3a320afc0a50df20e6c1c4815f04b2390c1278c3a82bf1bf437c80a5197e18ac09a40a580f21bfc37d839b07220e2418c815f061a0ff41df8079005a029418682310c363a3c1c8838906321bf41cb8695259218dc1598c66877f0e441c4831900f2100c1df869700821bfc1cd83910bee)) (q (ReplayFast.packedGroup 6 0x5d40a081c9038604fc4f08d95165e119c13b86f7038e291c03e85ad072a0e3c2d386d5033a2ccc39e855906560d540f185070b921a44598419b82ee07140b88175028207240e1813f13c23654597846704ee1bdc0e38a4700fa0e3c2d3819b0daa2ccc2ac832b033a1cf435a83551d2a17bc59281e30a02141459483a11645078e0e181c7038a291c2d681b90e421eec9c082e105de1b7c58f8b310ca633da0cec1c502e205d40a081c3027e067458e85a7071e1b54599832b0ab205dc0e489e11b2a2cbc23382770dee071c523807d037216c41cc83870dda1bac10386210d721edc40285e514e62adc36385ef0be22c942d7842d0472019c0f180d9006a2c5a0cec175038605c40a0813f038a169c1c786d516660cac2ac8177039227846ca8b2f08ce09dc37b81c7148e06e41c382e7033a1bb432982070f721eec9cd834f077e2c7c70f8b30840f07140e181c7148e13ec2838b2b1c5e2cc20cec17102ea05040e181c5027e169c1c786d516663654597807d0d6a17a20cdc177038a05c40ba81410392070c09f89e11b2a2cbc23382770dee071c523807d037218a40cd8b330ab20cac362885b101a140427d850716522cac59886451c5e2c7439e82e7080d066e3148177038a05c40ba81410392070c09f89e11b2a2cbc23386f7038e291c0dc819b0c86191c5988b2905de141c2aa8a8a8337169c1c786d302ee07140b88175028207240e1813f13c2365459782770dee071c523807d037216c41cc8387163a0c94173819b0e7a2bdc1aa85e506fe2df43a088690dc2180458d825d012a1eb4033842d047a2c9403785ae833707140e185a7071e1b4c30e88b303331a8c2e0417782e205d40a081c5038604fc45983870afe160c29485270b022cac39e819d164d05d60e481c30b620e640ba89fd02ee119c30c8bbc82ef16c41cc861902e229ac0bb8aa90a0e06e40e181c502ea2c842ad819b03321cf42c1880d105e211417781c913fa2ef434185c314fd06660b88a6b02ee2aa40e181c502ea2c842ad81b9070e066437686530445067637686eb0cd6199c0ce85e50b8106762d8844909ce399a0ccc175038605c42c08bb51b2a2c0c2bf8bb914d605dc554850705de237c0e489fd038a2c841c785b10b4e0e1c37686eb0ca6199c34088451c762ec41dd84490bca065652686d50d7105de0cd81c302ea05c40e28195033205dc2bf8583177238bc39e419b838605d446f807d038a0e3c2d386f10de6340439e8e1b178106660e18175038a05c4535850109f614145db8bb9176238bc39e81990ba62c0c0e18bbd032a07244fe8399070e17645c0803501b21d044178ab50c0209645cd4199838607244fe81c5164201b41d08bb2832b070c0e489fd08ce11945de85d3176105de0b881c3038a05d4590855b039227f453581b9101a1edc2cf885b0f1a4c449c78a6f14d205dc5de85d50ba62e045d8827305d6385a0bbc171038607140ba8b210ab607244fe8a6b00fa16b41ca838f0b4e183413b81770c521b5434882170b9216642f785f1176616bc0ca8bb703322ea41738e1707422ec20ccc1c3039227f41ca838f0332019c06c80350572078c5c04199871e0e6412081e30742177a0cac1c3039227f40e28b21071e0e6407c86390f5e2ea40338241039a078c5c0803505d6081a0bbc1c3038a2c841c785a718522f0436a8641176e03e4258417582e229ac0e481c3037207141c785a7027a16144f481770e7a1bc46ca8b6708ce05d436986d515ee18a42f28195155219043218b6116a6155428080ff0f6e36c49c7852d095d06560e28171027a36542c281c302ee1cf437885a7071e05d436a86290da62bdc53582ef0a0e16d433e81c9038a27a45b384670372176c3418845101a155c2aa8b5f07422d820bac1c9038a05c409e89e91b2a2d9c2338277038605dc39e86f102ea1614535807d0372085c35a85591d2a065455482ef0a0e1eec40686c1108a1a0a0cac1c9038a27a45df8d35006e00d45ae85d9166d05de0e28171027a16c41cc81770c322d9a0bbc171027a07140cd8b4902ea07244f4858514d60e3c2d383870dda1bac0ca86531552141c0cc855916d61b54351862902ee2f94335866d10762d8c5ab8aaf02262fb20cdc17502e2161409e8a6b038a0e3c2d38399070e1bb43758653032a2aa428381990ab22dac36a86a30c5205dc5f2866b1bce19b441d8b63012a2d5c5578113035506660b88a6b0392071409e89e908ce16144184195870e1bb40e481c5027a27a423382770dee161453581b9071e169c70f8e2f16ae2d8c08682e11bc213ec34286d51bd234fc10b4177838a22fc1c785a70ab215545b58b610c7e1b520bac1c502e204f41ae8e0f169105c618585b1073205c43c541738b2220a20b8c1c706162b9c3ae8cb10a0e0bbc71981c516ca072451781c3177606e41c785a7073209dc233819516f21b4c36a817702e60cbc199817102ea31946048aed006a2f8c0f1823882ef25f40e18bbb038a0d84703873c82e7066423382770f760dfc0b981770e822b3c3d681930251066613b8198832b09dc28382ef066e06540ccc19d0336065c1bf8741159e18aa0cac3370ace119c13b850705de1eec2cf8199032a29bc3d6816f0e851d76719830b038e2b9c0e28b65039228bc0e18bbb00fa16b41ca81b9071e169c710875d05d6) (q (ReplayFast.packedGroup 6 0x19c034807d038607140b280810392024c5078a1913c6104c1a98585015e156c19481810d2605c63b38aaf0ffa06a429b80cf84e63832059c06900fa070c0e281651c1207241c785b10b4e0e646a1823d045a02cc2168e03142102ce0e181c502ca01f40348399071e08f47048d43045a07245078a19015e1a4c4f183290ab602042c281c713a60e541f885e50a6e20043b8817f01ee03e45068a151b060aca057c1c9071e169c3698e150d32286a034c07d038607140b280811c1207240e38069015e3804059800300ba01840678d431ade345411680970132014410c83cf033e1e445ce8dfc8167104c1c785a7070e103c2f286d31c2a1bac6838e09039207141c783991a8608f4036822d01662d0c34a8b44819f01740308d43019235ba057c413039207141f88e030126087c0468059074e35bc04b82190f221e5c93a927700b235bc1ed8a971bf901a60e181c502ca01f47048081039201a410f8229045a37dc6a1808b00b201746b78e01012e02640f283f50fa2499c0fb822280d301f40e181c502ca020470481c90b62169c06780691c0210b41ea80671ade01640b88d15003e322c05780ba82e30f546b781c9038606841fb87d10fb249d493387150432090c0b880bb0046371c6fe8df9076a0ee401c811303e506860d283d50b0a170c70881a10bfa1564120835306561a640d48a850d8909061ea8d6f250210bc66541a18b0a33fc1ca81c5071e0e641c387ad03421ce42ad85550a422abc61781a909760d4c5b041a5902a205c93b871507ea05c410c41a1837207140e384670f5a1ce455b8aaf100a06940d4812506f20d4c1ce8a5080d307140e4838f073201a4981823c824f068406c4069838607140b2807d02f2350c1208127167601a429d424182f2350c0e28b4300d2081c6af4179839207149814127810216141a983f1038607140b2807d1c12350c09381a90eea1de43ff8ab702f2081c10c87970f1e204c2fe827708ce2be406b4207840e38320bcc5590d3214da093c07d038607140b28d431c12032468a85c51bee034610781e4819f070c0e2816500fa07241d383db079e37f40678d432606341c7008059107e35ba067c07d038607140b28e090b8638441d58d9d070e0e3c1ca8399097630bc5408d1500260e9c1ed8dfd0946020467f81b9038e019c06880cf047a292459e8aa1182630142bf84c502f2156c09383530f75088e0f88df883c71a142ed419d8d0a17720cdc5c31c1105d660783b881631334694408180fa070c0e2816502ea067404086a30b4e0e3c36a8e0903860e641c386ed0b92381c50e8df7047208a446b40818102078c194819d02ea02c40e181c502ca01f470481c90b620e1c70686ed0c421ae42f28e01044609042f782731ade0ae402c8ccb085e11240cd8b468573070c1c785b10b4e0e64216823d171509ce21b8253168d09060e481c3071e16c41cc8bd1140e2e542ad823d00ce0e7404a8437089a2f2a111c3290392070c1cc83870be208541168bd1140e2e8c2ad839d012a097210bc2ef0a0e1e4a0f1c08103862eec2ad88df039227f40ce8175016207140b2807d1c1216c42d383871c1a1bb40ca85e50d4638045e083370bde17c45d99281085a10dc033839c832b18841c785a703290676058807d038607140b28e0d033a2f0c3008e0f173506760e181c502ca01f405881751c1a0e3c2d38af70bca02040e48399070e0ca40f1855b033a282410b825d012a0e74033806b047a2e5a10bc1c3174a081e1278df8833b3804704819d1c19078e7048e0d1c02070c5e9819d8c0217fc654417580fa070c0e28165070e38540ba86eb033a1a6434b8bd2833b36f45dd4175838607140b2807d1c2a169c1c786d3070e2f445e0869b0dd62f620b8c2430392070c2178170816301f40e181c502ca0e3c2d885a7073202c43698e150c322ef45e7869917a902c60e181c502ca01f4704838702ea02c436b81e304861bb4706819d0c421af430486b91042208c2f292770e2a38046ba83f483c7070c0f18d951741078e0588175038607241c785b107320e1c30c86ed177a2f24310819d0d7a1ae42f28449089a008c0f140b182ea01f40e181c502ca07241c785b10b4e0e6457b86191c1a17945de8bc90892113401180b11742078e05d821500b208f45c940b19c0207240e2824301622b94209808d1c0505d603e81c3038a05942d88399070e10bc0ba819d0c3238345eb86051742332c12e419d8b620e6430c81c3071e169c4768e1b17a905c6060817082eb10bc03e81c3038a05941c386bd0d6a383437686210d7217940f18e008103070c0e285b10732020430c8b2e8103070c0e28b2d1642059403e8e090b62169c1c38e0d02ea2ccc34c85ef0be238545928b190d6a1bb431086b90bca38042168081033a10bc0f1c437199635ba0cec1c9038607142d88b27168e1124226819b848605de01180ba82eb070c0e2816500fa382470688b3071e169c36986d51c0e2cd457b86010bfe17946548e0082e3026c6b7407d838607140b88175028204fc4598387033616d40ce8df5033a18a40cd85b502ee07140b88175028207240e1813f13c23654597846704ee1bdc0e38a4700fa06e41c785a70e7a2bdc1aa86d31666156419586c510b621742e5880d16fa391c73184fb0a0a0bac17082cc833b066c0bb81c502e2) (ReplayFast.packedGroup 6 0x2b9c3384b4386d21bb259ed0e5058e458235ec6bd052e193a59dc30b058e49b259bc2c70f952cd68e480f122a12cce15291b2966343840789126965f4bac9784b2d860a0a52595c2c717f92ca615282908ca31a0432883d2964708a410c4b21888a01ea294c52900a52c7e2a3840e943b1c3c50e4b1d81b6023258dc2531abd05263b18148962f0c2c9304b0786d6095a581c22914212bde33b8ae786de1baa572c4e507952b6e253848895b30d9c0d94ac9a1de03c486a4ac188262dc255fc2290f4d2aee36a86b28f4f0c2c50887a7253d2ad68dc80f1228d2aae186821c9553081c568812a953b42bc0789070952f03c48424a8ba24a03c486f4a85a736081a53fc713086a2fda535c7d903dd28e6116821a854f064c51c40cf854e033a534c9d7250e2c423d0c7450f41299e387830b1459291e534885c948b0a847c04a41894e2c421e0c5110a2a0f0240dc2a5103528fe99183b49473136408d4a338876094c0c987369463151c2084a2f85e20aba516c797043528763cb8c3694374b142454a1981b6013a50ac0db01152846185821a82bf1f1c3f7815e941f04740844a0d83ee013a504c2cb1555281e152810893fb133c3eb49f381b600144f949f787020e144fac239116527ce1e085278a4e014a4f8cad90d7127b626783b893d3093c6af49e7899e4b6458849e386e206ca242c52d0e261fbc24249d7899e0eda459c08b011e15e43ce4843850a0a2c047483f868208e2418c1c50392022a417c339056120b6962848690530fb4029482386c601e2213c421084d20862cb808e903f0cf43ce481b86160a4a40acdc300f5204e6308ba7021e2b02407d009201a10cc803480b90162eac0868ac8901b0c2c7f8480b822604445334809886640fa400c3730dd51ffe296830b25811f6e29683f68f73324408c47b7862249823d7c5690ae2103a313c2a30c4d057e1dc815f09151eb62a085ab1ac210423c9c52d25351e3e1858d0f253d109e213807a8f1b153400e478b8fd610423b4c4cf14911d760df8e0a8eaf1bc440f41958dee06520cfc1c1033d085e0df82168e87159456d418780b6061a3a0c05d1bfd1cf61eb87688e432afc20646c18a0a203a341c337101519e60df8808882b11a420a434f84d60d3a337c1cb1b19100e173840287fb0cd41fe466d8de619e2103c507040d078e2e481e2833b17240ce466b8ace30a2333c3e71a65197e2838be48c7f0184633462b80ba35ea30bc2f5026516ae2f285aa8c2300843ed45998ace1662307c36d036518260308c7a87c7172c1f145e986ea1ba22e9c375036d1656286859487230c0c1c845af86d22c1a1cdc577073510e628c84388a6f15ec55d452980a2149e17f8132896311bc0754417869215cc369441588d60e9a203c43b04aa05521eac38507260b421bcc4d9076d0d3e3018ab485730e4c1c682ae848316d4111c41f074e11ac206420785de1a02096c12d09624e3c3ab41a586f604aa0d0c1c3038a0e641c3809504aa097c58d419f84ee119c30b419588ce20b453f41259a6a34c436c8d2a819f4ad43a280008167017420740af899a306a040c623263101f61cc838704b901a636c865e803b16c40e280b30392007410f808b00ba0164040844d038a007410f80b30392070c0b2807d01160174700809308260fd43e892e100b235bc0348a2d042a027a040c1c3038a059403e80b3003a087c0e4808b00b235bc02e8e01086e383200ec0b300ce01a404081c3038a059403e8e0919fe07240dc81c7019e104c683805d00b238046b78415082e00744f889df145e0ca41a9819f030228e43b393110b1e10d455787b71bfa069c42981251a2900761c780690392169c1c3801d0d261b4c3758194803b01f40e181c502ca02cc1c78399015e08e406784131a0e017470083f31c120eac2518417082a07340338069010233fc0e481c7033e27ac4ed801d1459067e06780b30826341c02e805902e316c4226401d86a616141948181100e1d9c3b684fb155e1ff40d38535024a048c00e8a48819f0e3c034807d038607140b281c90b4e033c3698e1502e22da40cac1950d321a54519419594621a6c522417180fa070c0e281651c2a01a40e4830d145d033e057838f073208e40678171033e072c1c385e5032a1bb20cfc0cf038607140b2807d1c020fdc3ec8715040e08620b8c06900fa070c0e2816503920e3c2d885a707322bdc52086191c1a17940d08a3e819f02bc1c78399047201a40e181c502ca01f470480810392169c06789e9043605c40cf878f066e2bdc51988130bfa38342f281a1903638020cfc1c9038a27a40e5838f0b4e05c419b8e1b146105c60e481c513d2156c0e389d70b0a086c3ca929d05262b2c07b8359021a30ea067c0810b0a1a4c059806700d201f40e181c502ca07240e38353019e273c2ad832902e20602067c0b300fa070c0e281650392033c9818e00819f0e3c1cc806900fa070c0e28165072a07242d38387033e0c1c06785590aaa14844fa89ed185e12ec36a40cf833e02042c2808106a601a403e81c3038a05947048cff039206e42d88399070e033c55786191c1a27cc139881b0c1e184470589f70e42279c37684fb0cde27ba067c07d038607140b280cf0101067e04083530b0a02cc033807d038607140b2855b065206043b38aaf019f033c0d440af8166)))) (q (q (ReplayFast.packedGroup 6 0x87c0f6823f07320e1c12c81c9038602ec2e8cd77092b359c12782190f22499c3cb81c9038e2fa470f8a0d1a1108fe01080231a1235dc6b3801313d107b62d88095089a08fc2e68395071e169c1c382d103da1bac18c84950cf600742738548892f00242d3805b1d4507b62d88095089a08fc2e68621262e139c0f686ff039617040028003038607141c785a7073208f474486af0a9508fe2d88c73047d12560e181c5071e169c1c38319003a15242a78497092a4c240b0423f870e1bb412985b1012a11341cc8259072a070c0e382d9047e2acc5cf8c25021a37bc1648dce847f0e541c382d90392070c21b85d11cea08fc6164cb983262ebe0e18cb9175d3aa60e481c500120232752c433086e35f2751c54b1d1130c661882189d3f084c2ef4e9d8b4e153c74a4bbb862e2eea0a4cd411a860c2c0a44e99841e015a74bc5cf0c912e6e1ca81c3071e0e641c38d67268237146cc8d9d049a0c440c98b9a9d2b0074749c38f070e0c62747c44901793a3628f830500393a262d681c3071e16c41c3801d030e0c5a24bc38f070e125a742ce811b1635dc1278433168d3a0621a8273168e093471e449781e2125c73fc317003920ce00f8832898315c426045f78bee0eda73dc513093939e62878515093939de812902b0866408a737c5090ae601ea735c05b00ba153a734c3831ccb0e041574e618b1a1bc413b85ff2709396617d81329cab1a9c2f4485f8b121a5c36f885f0d892f8e72a916517c6485a72ace55244e14c48b34e558a5a14ac8b843d3875e0f4a21fc3af087d394602e800e9c9b227c0074e49831e2a1c2ba83aa9c8b0a0c11b4e43826638fe28a83a89a8b237c0074579867a0c5a042c0850af1215e6a288569bcf11ec6f34e3b86860aba3e7c2810f9d38de26884869c672c4462189d69c5f12e46d44803904e093c4014e2186ba06a2411c2f1104533ce1858cf31421387e12781f09c370c2c3cb87a914221a7e0ed8292883b107436c869e9027202c4094e1787ca177a70ac56900f5383e7079153229214ac8a34e0fa6d614c429791b89bf737ec2274e0ba41e457429891f0974b2e9490091590a6247b25d2cba50a5e14ac8ab4ba5974a458a6c1c7af1b0538262b583fb0a9d20768ae819322051a7e34f884f1039381e27884ed0a160f22701c1b3017537fe1928df68af315e40c64df785ca1ec26fac0ab26e1379e14580ea9b7b187c0028cff093936a630f849e9b2b047c00981089b1b187c25d849c9b07142440a45b38ad216ca699cd330c9133fe67f83a89af7267c33785f1133535d62398471151134fe2f08d358bb60a249e04d33868a0aba698c36d05a534ae6e1815a9a53010c18c836702c5345619c82ae9a0f19142f04d018fd6108c065841099ff0eac3f5849e99ef16e417c82fd0bc133364a4894d075e2542661c24d04a647ea65ec93d122217c44a04b4fa6422d3a658c30d1e0932be2cd8aff16551d563aa81a8973b17245ce475d86b21d723abc5890ead06560e08194833f1bdc0cf44fd88ee13f23c5c0610f1500fe009803e8f5b17943d64af395e60eaa341c6f30d050d3e22c834e963f018c58f4a3180c628c262ec5cb18b9329e06d801f00a5325e01188328837008c030841a992308040ff936299170bec1584c7b860a06440b54c7785ae24ba633c24d166d2f460f48bd103c906d612681b498cb0cec18b441b88360b02631c47718e52f0e18592f08cfb0b1c26781530e4e19f45dc4ba18bca14fa160c061088e008c5d042ab97860b02105c2ab041505d6217817498c31f0c3e3929d25ce2b866b68ae125a50b0693a9267076a0b040f84b1f8bca2c7a518c5e514612a7e1678c568cfb4bec0a0811a8cbb193c32482970cfa0a4454f865c989317249aa482d899a20b424387e70fde499c3d58ae11ad92efe127806495c30a5c1468bbe905b133441692d280cb2b8414b82930f461e94933927300ca07c2570c1e703d207dc10f8ae103e130ee2848676822b06ec0df8114981f11cc6074c2f858e3332614c1f70bbd304e2f08c0f85121862604c61b1891301630d86850c912fde30d86bda53a213c14986bd0d392f961658cbc97c714bc9104bd98f0e318a5ebc28701d92f5628f92ca97a7343c67642c183ee0b025e8c29703ee4aa23edc4130fb52f3e1ba86ec97970c2c5dc4bc98596134454c4bc38c1a181a5e0c6db25852efe96781e6977b047c08c4b978e1e1e1c3d48b969777152c00e4b5d861a2d723e5c2c7049e1f2a3edc52d19861f6a5dcc2c7016d2ede129821c97570b1c5d54bb58b9a2b9a5d9c30d016d2ec6302869e97570c349364b2f861a2cba5d4c24f0f1b0c3430a431b870e169c1c7831b0f192e9e2958da8974b14b48fb483f850620fa59ec2cb16792e8e16382cb23fd2e560c98b9502a52e0e1148b8297430f243c583cc8293064c0a48152973b1a140f185e1051233225cbc1f315fe35b25cad2fb02352e4e2b88b818aea0ad25bcc2530c292bae0a9870f15d52dc618d801c96d7469c30d91a496cf186c5b347238e4621a25b1c24f0e1e1e1c3cb8b6296d317949aa4b678d0a19323c5c609088e1e2c5894b65849e2d8e10c8c2303e12d86342867096bf14c41fb4b5d97d21e5c3d48ade882f1a140f4864d082e192a5a9c30d22c52d2622383e2968b0b3c0f94aeba53a1e5c5754ae78cee) (q (ReplayFast.packedGroup 6 0x362a07acb25038a07249818029106201649d285b107320e1c07a8257089a2d1e0bc81c31c6237e471e84370326094c5cf40f596ae2c940e481c5260600a441893a500b2000c0bc81c30b620e641c381c704ae2e2c226824d168e1bfc5cf8ab3169a064c07a8d9c968f17345a34b8b87320e1c59281c503924c0c014883100b2095c0f281f713f2104c0bc83950b620b64226824d03e228343c382cf24ee39d474d843707e92d5e0e281c9164a4c0c01493a51d452c965928b57002e00646d14b57964a351c00d8d3a964b2a845ab8d0e954307240e383eb1d3129562518a6890270a944094107823e333c3a38106949727644e7806d13a701c44e949cf839207140e389d9149601bc4e7414382f2054c3b1814293f307240e28029012527864f089f893b307140e38a550392071c550806b13b127fe1168d86828b05e46d88d8102de050e0c981431d1a05124f0c1c9038607144f08b2500d627fa4f0c1c903860714038806f13c12c660e481c30e2618543ec824307f210bc06049f98392070c0e28b8b163201b44fc4b6f813a185251ac1c9038a28d4608806b16dd32760e281c7149601b45504be99c9e3a946fe4145832605125ddcdf90622391a5a7c24f1c1928ce5a787068fc7006c3934149829234da388c1791a86357469b8d4f061628ca0bccc9d1bd21f8c209817919a637741d584a31d5235041c7838701e61c44244851f003a0c6458f8bbb1bb11c463f1841302f23aa46a08d990e2105e60bc8dd90fc6104c0e481c50052024c6a08bbb883237820bcc7e3082632746f48cd3193a37a40bc8d411b3237746638d6b1b92054c9378cef17d22eea677c7e3082616d467784a30912147c00e8d11081d33be67787e2998f37740bc8d411b321f8c20980610c1237546e385b5081e10340a987130a3e10bc93787c709120ed42518cc69b8f32746f481791a821f8c0e481c5071e0e1c5f48dc717760c5c185887b00da22fa6e4c0951a820e3c1cc83870396372411b8dcf04ae089c6f2c24d12211f8e3f18d411b3237946f085c50e1e37243c3879716ca373a752c0f11d49311e6238d2c9b33005c6cc47e38fc605e46ec47e38fc60fc401481c9038a401c41893a500b2371c6b5907307ea1f6438a8d6b038607142d88de5089a094c5cf8b4d02760872803c02900fa016441847e3a00e459c6b581c903860e641c38dcf0fc633162178cc48fc70fc43f1824f1bc9459e6a08d99002e401c50e8dcea00f401c6a050d586320072839c4371bc92fa60e181c500c62fa40b15007845a3782752c1c3038a3a92781c1c3038a017c0b04ea58a86018c0b14ea38392071498186ae9d13188433b49fb858e27ec50682551c1927ee0e481c3058e32e40c98a0d013627ea742cdc709b2384a686c01b1a192fd636d81f0959b070c0e28acc96970064113853a946f089c9404a239bfa36b40b78d4e942f004c5b14a0d8392070c50649ef93de285c0388a3683db07240e181c503da288c7428bf500d62d2a742c09701362f12740c51f07ee0fe421781ec97d3150c2a38be88ba30e3c1c38541003a0c5c68885d0816f0c2c05b4e6d80be17426f7cd7d1c5a07240e185b107320e1c72b825f089e0954506427384e638c26dcc2a117f935361268db89a230e3c1c38063062d343e68680111a75320698a809e98f34a7c00a8d0e93cb279418d4b2d8e4e1c3c28f87a9165a00724f2cb690d5d06867168e57039207142d88399070e35f4227825f04aa06844f2809916992eee5dd831a98af147c3934c379a1e0a4a5f4c31b038607141c783870dfa0c640318160977714fc2f286ae975b07dc02b4b99844e0a844894b578026005c6814b4789ce4b42505c0170e2507b60e481c303da2d1c5ab807113f202745054b578392070c0e289e5013a27825a3c1c3038a01bc04c806d163107b6509806d03d9284e0e481c5142601c44f54acd80be058a514c4cf09b23a0a512cd21023e36c2508c5b10896070c37f86fb190204345e347019ad61c0468447e3968e3762380cc071acd09ce21a8d7682ef104c57d402982ee00a410f81c9038616c42248399070e0964060800304e61bfc38087e3049a094c71e47e3800607240e181c704322acc5128b9f0f2249d41da83b9079e00dc08780511a211c061cc838704b207140e38e5704a636b45a68ab301ea2c6a37fc6ff1c963a9472b46ff886a10ec7364495821e2062147cc3724d2315a139c1c9038616c42248399070e09640608d77092a362a0f6c1c3038a2d3404b8b26832f0f3c1764177871e0e6411e81c9038a023420985b100521124665838704b2087c0bb8e571cda3a046c541778b6211240bb82731d0a35f20bbc1c5038e392c7188d810876095450e8b4d156603d46d84029872a0e1c0bb82d1071e0c5c00e851f073208f403381ed075a1bfc0e6821f0392070c0e285b1038e39b471e8e0d1bca1864508830b058e1e5c3ca8a29159a2eb45ab8c7924ee1c3c94e84670052064c0cb828f07f21c043f1417783da0e540e481c30b620e1c0bb80950e0a38f4226824d05a237941638a0d984a287c04c8b988dfb0e3c2d383870632152400e417783da07240e18399070e09646c5805f02ed1abe1c785a7070e2eea2e8c1c3038a0e3c1c380f10bda1bf211fcd771ade2cec6b541ed871e0e643578d4d043e07b411f85d08d5f) (ReplayFast.packedGroup 6 0x97c374838f0b4e071c5118dad0da6394c2e28e1d1542347408f8a5f14ba1a5c34a92ca828705e406781c503924c0c06080f5071e169c1c384d90fae0f3c18e801d0a3e15346718d5902860e542d6825f024a13bc060838702f2070c0e281c71b8a05bc24241438182169c1c786d31b6e0e1c12f80c10dd216b409284ef01ea07140b7879916ee1a5c5ba40cf81820c6c12f81251bfa3a1407a87d7079e338c0cd8e108183030412f81251bfa05e406780f50ba2381412e8153079e49bc6208b108183033c12f812501ea05e40a185d102923a0c72f84cf0d5e1e5c41581c503924c0c6b181c30182090c4248e908293097c06781430ba205e40e281c9260603d40e1814914521abc40c87870f2e10bc06082431912352c4248e388293049406785d102f2393c2688e4f038a07249818d4f01ea1abc39387970a3e007418281459472394a0a1c25f0b5a049427780cf038a0724981823f029206840bc8193038a072498183f101ea070c0e3871309b2050c3f788190fae2e5453a842f05860514139816f01f2121c38842738386072450181c714ea0e3c1cc86c1047a2e3a0a4c1c50392033c981825f029108fe0bc80cf04be16b409284ef01ea35f46c884d90e06054c40c927524de10bc0a28d85090e128c0bc84d9195905162f28a2b0a82002420840cf84be049407a8179019e27e4209823f05b209cc6be8d811b22361c26c87130fae1e4c3e383cf1b0a338c2e1814484e7049412f80f50e261f641398e751cbe10d41fa427381ea05e409282d90e064dec38787a902861c4c3ec87c704e6392c1fb813f1b3509ce0bc82a70dde0b3c13942d9824a097c0bc8e131bfa38046b784d9183d08fe02c80291061033e092825f01ea05e40678e131bfa380426c8819086638320a4c0f51ac636446e0816f028505160bc84d91ce220d46c740cf81ea08fc0bc82d90e0649d43878787029212ec12f8145019e3a847208675153e363a0a2c25f02f2352c6b18a9f0cea34da067c25f05b200a407a817902a61d1c38192750e0e1d8438787870292128c0e481c7019e13641bc86ef0cea0f3c1398145059e2d1441a8bad0e01033e07a8dc1019e4ad4714829703d119d60bc81c903860e641c38cc50ddd0b661ca825f024a05e40e181c5070e071c72f8a230d560b6471682cf0ce91aae092825f0b5a13bc0bc8395038607141c381c7090b1c7c16c8b58847f0524251812504be03d40bc823f1cbe393c6fe8e4b09a2121211fc25f02f228a42d3854b003a0c1407a870f0e06054c3cb927524de08fc24380f50392070c40c842f106a361468980c0847f121c733414984be16b409284ef029208fc0bc81c9038a1aac72f8e4f1bfa392c6a784d10a5a2f7451e806d16e51aae0bc825f01ea28a465a425d81ea05e451487d6847f189424c41a1824a06820a4c25f0b5a049427785a70936152c2d8842d15a504961c783871cfe097c2d389fb024a153c2a58625008a1df421e8b4c824b172c09285ad04be150427681490c3a0f6c64d83fb078905264fd81250b5a097c2a084ed16ad049628f838704be1ba430481c503924c0c1ca82d5038e215407a81790732097411f86ab049a0b1c50f8c2d0292032409249fb870e097c1ca82d5038e072442a8179038a28349818609080a1794200825b075610f411f89fb0d5528362d88a0d1b5e3352506c029070e097c1ca82d502f216c44188059200e113451d823f058e09345064a3b8392070c1cc838704b203045a38d769423090c30a49e5885e03d45774711872a07240e2838f07320e1c73393031aad1c2e2198a3a8d5f03d438746ab870e0e3c18e8179072a07141cc81c71a964d0468c870b1776047c528467d8a560fda12fc67d0c461aac1ca838705a20e3c1cc86af04be0c5c12c8ccb003a10144f2425f84be2dc2357c623070e1734273867b0ba21baa12fc5b1075a113c0e281c926060e641c3825f01ea0e3c18b85d1047e1c44592814302de2e6a33ec6ab072a0e1c16880f502f216b42d88399063618842f282590d5e0eb427589e5047e113c5928cb9087639f433e8e3c93cb07240e180610176001c52146af8d5605e435786091cae38b459d8dfc8d5f0e641c78179038a0724355930301ea1abc11f8a1116e217344f281cb046e27840c98df9169e2cda5b8c395070e0b440bc8c451bdd2c961cc838704b20e5416881791ade37e45a782c7141928461c781c503921aac9818387062e00741fd81a10b9a279400387248d5f0e3c1c38317003a147c07a814883431c440d08dfd02de36b2355c6af072a0e1c168838f0c460c5c74e801d164a0eac1d48413079e284427386aa94230e3c1c38317003a147c07a87130f8e1f6450884c3076e0fdc7254a11872a0e1c16881c9038616c41cc825908920304508823f847e362a592c38f070e0c5c00e8e9d0c460e5416881c9038616c41cc80c304b21aac22480c116491aae2e6867b0d562d5e2e08b4d800e324a592c0f50e1e1ea41ca838705a205e425d80c3142235dc6b38d8f058e2ca2569c49107552ab62a78b7094231bfc2d8844d02f2071c5d78a110226043c56940f581ea2c9465f8003196603d45568d0d1a2d2ab607a8395071e0e641c3801500262ab207acb25038a072498189f90826071c01488310006016407a8d671b02004c684885500a235f41e7931d0866))) (q (ReplayFast.packedGroup 6 0x3d40e181c5099e1c4c60687d91a6e0fdc28f819b02c5048e0608ea51aa2024c20980f51cda048669b87130fb20fd421b8d5c814305e42678148812704dc0b880931a6e02840d08a811a1102866be80f502f216b46c284eb099e1c4c3ec80a104be147c09240a1838a00a46c0822b03da0fdc037806d1681024e0b8813701ea05e411f8d4f0142024c6aa84cf04ba30346a840939a9e33ec06080f502f207240e181c50b62071c752844b1aa234ec21a80930e1e1c4c28f87970fb205941fa83050c2a086c04b89db13d60b0c091833308ba201a050c171047e353c67d8137018204e407a81790392070c0dc81c50b62071c16a8ea50052112c6a88d3b086a2f145c6809314022c9c383826f0666155c9908181014229c43b7825102420dfa16ac171047e353c09b81790b5a070c2d88d5509d6133c12e844b1aa210d45e3425d82e2353c0bc84cf01ea315c12f423f82e204dc06085ad071e0e6411f8ea504be13ac28f823d04b90b0e07a8179021e1c4c3e383b284bb01f407a817913c207b404c849504b908fe2d8802908961bfc11f41ed82f227840f6810f039207144f742a781ea070c0e280c1075a01f428f827382ca0c14153417184e60eb403e851f038607140608165060a03d40b882a78c2a094c6ae4171875a01f428f81c3038a03040b2830501ea05c430a41ed8392071c4ec89d3139d05c613983ad00fa147c12f8029048607b409b817084e70eb403e851f04be071c0e48855026e34dc684822b0342361212fc0c1163e3a52115c0f50e1e1ea43cb8cfd03860714060851f02ca0c1409c81b91b0200a429289e10c2a086c132835d1c4208ac55787b105260b7c14a41a1818205e40e481c71d4a00a46b3811f149504de06080f50392070c0e2805f026e05940b18305000a284405d419b8182017c0e481c3000a02f421780f5095a05e209bc1370a3e01f40cd81a1003e0c1407a825f1632354212fc07d03360c1401481c9038e292c0bc80f51632289212ec9d900de327211fc1c5146a284c037806d167d068609b85b10a3e01f41d680c100be07240e18e8e83370eb4060805f0392070c0e285b102c2001474741378182017c0e481c3038a0e641c3813702c2001412c80ba826f030458f8e92819f07240e293030c1234da03ec0f50e2601f406787ef1b5a068472587d9098608fc0cd825d1c9e129c09b425d9b5a03040bc839503860e3c1c381c701e212746c686231cb60acc16a8812833701f40678dad01ea054c3a3819b0986030450384891cb6393c0788d8c847f01f40678dad01ea054c3a3819b0946281c2448e5b0976393a0d0c07d019e030409c8be9091201f4067817901ea36b40d08b2b1c59068603e80cf02f2030409c8be909a2397c2538e5b0c36128c0cd81c5038e0a5c08182a10c9e296c70e854703d20e6c1d5419b80fa033c060813901ea05e4088819b17d21c4c5fe87ef091203fc6d6419b80fa033c0bc811101ea392c389870f1b5a1fbc3ec87a9165204de72d93330756334c25184891c9d024e07a92990125033e06784c30006324a067c1370986033a09bc029018207240e285b10b4e0f6c9d28136830f172c3a741438b9a19c2067cc930182071426181c3000a058c2e583db078a0fec1d3409387f2354203ec0c100fa3a940e48179038e024c42a8143030e066c08f80ce833703d46018178830f030403e8ea501ea05e439382c71c69024e03e80c11d4a061a03ec093018203d40e481c3038a01f402f85ed0e261f640c38023017a10bc39383f91ccd061e07a87271c9d01f6049807d019e030407a81791b3e15146d684e7003a3704182870f0f52366a03ec09301ea01f47258d7d0e261f6437f83f880fb030407a81790392071c42a807d0e021c9c1658d851b22139c6cf407d838e072442a80290182061c182801d00fa151424b8830830f03d438987d9018207240e181a101e215140c3819b07f2185404d8a04830f05e45128186834303d40bc870326f6050c08f811703361c9c733419b8e261f645b783f880fb03d438987d90052030400e85450292399c6aa807d1d01052607a8726828703d43938d22812703d40e481c50286052472587130fb20fdc20980290126353c20c8e5282930e3c1c390d5029236c46e28d670052066c69d81a1048603d43c641a181ea4a64740419b8b4e06820a4c029038e072442a80c10dfa03c40bc85a7029236045128187033635440d0ce6b1061066e0e381c910aa34840bc8a2501ea03244ee870309ce10f43948cab0079061e06085ad0392070c0e285b1038e061c52d89df154e01ac6a84149871e0e1c86a817901ea1c4c3ec80290292047c37e802901ea072438987d9038a0fdc1fc8413085e024c0cd81c9038a071c52c89dd154a1bec0358d368337139c21e86b68293071c0e48855038a0fdc20980931a061064693414381821bf407881790392070c0e3805f0286052442a8023144a279405e414981823c0c18280f51632392a0a1c0f502f2050c71682c71805050e37e80231926030402f81c90386008c05e80f1159a139c21e83bb0751049607a87271b09033e07a87271b6903061c785a7070e030455680c104be03d40e481c5071e0e1c98180cf1d4e384c6b187070ec2370418e801d06222f52067c0cf024a07140e493030286353c07a81790e0e1d840608e63070e) (q (ReplayFast.packedGroup 6 0x154c37983370d9221745be824b05420b1418492ae8dff09e412c46fd856e0a8445d4683856e16fc32790c489bb072c48688b509ba1a0c09c830b00ce089c47e88f506760c5c1c2823682df171c0b7463f844e3eca2bdc2b71296256419b85530d260ff42cc891310b61abc3b78067030105be2bd816f05420adc2a9895911760cdc364885b0ede060403382270d5e244a0b7c57b056e16fc09c82a1061622ec4a3816f0c7e193c902463f808616fc00585bd0ae215a43588369062e0cec0488fb28af7171c15b85a30b7e426c0e1864e856f16fc2de81cb0c7e1bfc355864905fa1bf43a082b689bb243433688b4856f1d9c15b83110dfa15ac39084dd0016003439e81690e6e019c38c42b78ece1c8437e856b0e6e1cf426e857b0f261d3c033800b001a05a42df82b7117e01ac43d87990e3308b438c479992fa0034003800b0b7a14c4297816f027a351458480ab082242ba3a7c00b001a05a446989c3130a04fc34c874e8f2715ec39086fd0ad61cf43b386970d2a25f23b3c73709ba072c116822723a51d3e0e5874e8af71374005800d0e421bf42b5873d02d21cdc37f81cb11a2260c4e0813f0af6273434d874f844e454a2bdc6ff0c7e26d437e856b1382002c00687210e7a05a42df82b71306234409f8387090226f4355864905fa072c3308e650dd11376005800d0e421bf42b5873d02d216fc15b86ff0c7e1aac32485a109ba23444da8983138204fc1c3857b09021a6c4de89cd0cc213b226ec7210dfa15ac39e863f0e9e13744bc89b1027e1a642bd474f8e421bf42b5873d117e232c34c830b0af7002c00687210dfa15ac39e81690e221cda26ec737066a1bf42b585bf0dfe18fc355864905fa154c0e5857b0e9e0abc1c084dd0d321a5c47589c306a604ec37481810cc2198c3b389b712d22abc2c58113034d13760e585bf0dfe18fc355864905fa15ec3a782af07021cdc19a87210dfa15ac39e855312fa237c34a8585027a26140c086e90ece194c33086630fee25ec4ae8481022613d426e474f8af61bf42b586ff0c7e1aac3c986990d2e1d3c4e147938e421bf42b5873d0dfe18fc355897d0d2a26143a7cc050bd115ee39b83350016003439086fd0ad61cf40b485bf0dfe18fc355864905fa18a42bd85a10aa6072c335885b0ede06040c180f9055e0e043a7897d115204ec99788eb035e1c9c3c6c00b14291d3e0068007001604fc1c88e4c8e6f1bf42b587210d5618a437f857b0aa624a445b8923066e1d3c39b873d122e04fc34c81810ec31f74335473d801a002c39e474f8dfe1bf42df863f0d56192417e85bd03961d0668a8b868e6f0a5c006800b0e6e245c39ec3391a511cde49188b7001a002c0e58305027e1a640b4916322a6006459590e68e4f0c341858f988e4316fc37f863f0d56192417e871f839638ea1bfc37f0ede05fa38cc1cb0df6452a388c1cb231a08a48a947019306260431689788dff15dc37ec63f07551bee11382291f2919d6035806d123515ee0e586ab0df615dc2bd86748df70d0431f85bf0396192417e82ae8d6f16e42ef46af839608ea33ac67504751aae0e580408ceb002c0e5808d107e024231fc5a30396070c02046098b8e3f4a15cc1cb057117b646885fb118517ae7e38fcb0ffe06022e8c3671b2d16ce83282c7213516c613b80d68b5b0e341c982b28b4f0bec9a845a58ad212cc0e4807b014a1eca256c163067a0c6224bc7a30fce2fc224ac4cd0f461ea493a87ed188d05d695f8dab094605d2242c57b06961e7222ec45d1e260a94768445d85460a8476e443d87ca0e9a213c3a707f711a401643bb893a2b0c25043b38c3e007625d801c873310a401643958a1213a21c7d1750b8a451a1c3c30d23090c7612687368637258c00742c18bca0b0200ec01d09390b660048005017d0b5697281f08587261c2e0401d803a33fa153c01d1cdd09ce00e8d8284bf0074695425d803a2052128c01d1b7908fe00e8e14846700742d94231803a208a115c01d1a0107b600e8dfa8393007459041c7803a1eb20e2c01d084d070e00e8dd6837300743a041a1803a08ca0cdc01d181505e600e87ea82e30074579415b803a35820a4c01d0e31051600e85ea826f00745634135803a1cf2092c01d0e4100b600e802c824700741184121803a04d2065c01d0195029600e80a481eb00740ad407b803a01ea03cc01d00f1033e1eb80c1883e0e9a050c01d004601841e385b30821024e6449329090d01f617a8c7c805348242e19212803b03040e281c9003a4c0c02d8029011500762d380930b6210b403e80c11d4a033c182801d0a3e151c050830d1d0d033e0608ea502f203d40678bb91c69033e03e80f502f21c4c3e380c1099e0494518842f13d901f604985b10b4e10b407a870f0f2e070c0e280c100fa147c0b28305019e051406781c9038618fc07a870f0f2e086c4ff80f50e1e1e5c30a821b04a608b474540cf818203d40e181c502423544091807d1a9e147c13980ce824703040908d5102f2048c6aa80f50b5a070c0e281c7075a133c275870f0f5204dc2a38165060a1da459682931a76040c38f4137824635540bc84cf024b03d462b8e948243024c20980c101ea049402f8120824b030407a81c903860714092807d1a9e147c0b28163060a001430a82a704861692092c1790246355404984130182) (ReplayFast.packedGroup 6 0x414a4d4c89511f6072c1c189051056254c32d86ed121d2626347898780da01ea4a9d0f7054644f248fc46f08d6243643888cb806e23fa463c2cb058e3c9245cc98908f2220201cc0391141215e0e588b90592215c78a48b983963c1c1508ed290b700dc438485785420b2476f4855806a00ec43e483f91ee073c4884835858e0b24833483191f600ec4af482b91f604444824823923a0ebc4904815902a259c08688e8902b043c08888dc9027230446483af1189201e07f80f7118d200e87d9107099a43fa3ffc89503d62262041c915010622f23fdc32906660cbc60047f786121644185830d0e47069c39186de8fd71bdc13a87b08fbb162c2c889be85d318cc174867e8f7b072c15747ad86160c348cc479f899e493a256c00d0016010c1b284ac8f330b1c497479387ca01ea3b8c72326251cee2df800d0e751dbe1ef807a8edb0a84954476789860b523a7c2b9039639a412c474192ce0ebc4af473b8a22142c24e46fd87ce01ea30bc1cb21ee171489946098b8e44f22f6c1fd002a2fd22bec2270032357a2b9c037006a25242ec88f888c311842b180d50d8e29cc39d4103820603fc448453d8a7a244a2b4c9c9136a18cc4ac45538b7e072c02082fb1a65124e0068007001625f409e8d4488570a049e042b793520ebc4c7406d856e15c42b984930aa601b42be899f125201c42b4406d856e15cc2b884930aa615d4215806d039622dc2f684bf0bd7473c15290868afb17ac2b4842b00da072c2be8637239d15f624985530b7a002c15b87af0ae210ac03681cb045a246c20c857c8bd712fc15b456980160adc2b885750926154c048806d039612fc3044493856e15a424986170dfa034c00682b70ad238bc2de800b0f5e17aa37ec00d056e15a42498e2f0b7e16f42b986b9085601b40e5908f054a476a341c9850c0a24c230bc00d056e15a42498e2f001615d40b4842b00da072c8a782a520d5154e15b85750ae20a0a249c5bd00160adc3d785750ae615a403685bf001a05a435c85530cda25f215bcd1f085601b415b85bf0396193c9cb861721161a0c249853c8d07185c15b85bf0c9e01b40e591cf03960adc2df864f00da185c1168beb1f4d185e5f593970856185c31b89b48c2f10ac03681cb0c722344081823b0e4224a2304cfa7085601b40e582a51ee517ae215806d039615f68df82a5210510ae69785eb272e3f0c2f586090d061a4c15b88bb129e16fc327895900da072c2be842b0476244c39080f9113601b415b85a10396185c37e894505ba0c0c4ab862d09fe1e7c16491a48e43421c1168f728dfb16840994683856e00344a785bf0c9e256403681cb1f86127c39b838b0d06423c8ed84a723951a0e15b88bb129e01b40e58683113603e484586bf210d1a0e2d08c85265d18267e186088cdb0c340e5830b22a5182615b89471176256403685bf001a002c2de81cb12a605a435c813f0d32454a2f5c06d056e16fc006800b0b7a072c2b485750bd6251c0b486b906160c348a945eb856e256415b8575117615c44a5806d0016072c1418913012217ec0388fa28aa716fc006800b0b7a072c0b486b91c1d08be11784190cdd14f648f8103116d12e629e840e80db1714036416f8f2e1d940a3406da732072c0b7806d09272fac11d406d856e19b40b785bf1a5e193c4ac806d1226089c2498beb1fa5124e4a7862d12ae17641d4416f82de34bc15b866d12b2002c2b885690d06124c4898091044e18242de800b0f5e128c19b85530c5212e4364885b0ede17aa341c95312b216fc006800b0b7a251c35c8169027e1a648c644938b7e16f419d87370d620da4249466d856e34bc2d1866d038607ea0b7c06d056e154c45d816f1a5e23442ea85d7119e230428182e90f7a18bc42b416f856e22ec697806d0cda15c40b7838d07162a049e0466d8b7e193c0fd416f919a230c22f82b7117634bc468833100da154c2df800b0b7a07ec314864f0c961b242b4830110b205bc35c86b106d2052403c8091116e09ec11388b910063eca0b7c5690b7a002c3d7800d0e6e05a437e816e80db34bc036457b869213760e58285047107ee15082a3218905be83a90b12192034e298830d12f901b615b8553001a002c2de816f0d061ebc2b885690e420c140368959117623e44a58953066e06f40fc81fb03fa13742bd80430e6e04e40b1833b0322024448982271f8e06041f9876d063a253455b80d31eca02ac43b457b856e256437985530b7e16f434986b10d8e0da442e8b7d0496096449644dd856e22ec1c2838d0e6e124e18b81390af501b639086830ad215c40b7855309ba07e40fd81cf050624a445b891b0de60cc40de866d06d2124c1c68737062e1a4c09c86c710b621743b78b7d0302092c036891104fa21ca336c9290b7e16f4358804302720a84151866c89270cc42d183690c320964492891108be093c24942838016072c19d86af011a0a0c11c4737801a002c69447218d0605bc15b872111f2137615082a309b91c860fd81f9056e154c39081d712b222ec4a3833706121bcc0de8a5714e64c442cc831102fd1c8615b872103f607e42b482b70de61bf40de83370542251c4a986990b3221741848b7c8e430a844ac46838b8e1a0a38cc7710ff51a0e0b782b70d061c6447c88b50206240a38cc2b703f207ec37e871912b2040c4da4719837a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x326e4988dff11ed324e34286d498b716e455182f70b7e19ec2de86b3138b0d8c168457982ae15e2391c7dd06c21c8a2f5c5f30bf627120fdc1cb03f617aa42dc85b18b6181430189c6905f072c41744938ac61594468413f892604fc09d88ea99130dcc1b286b298f30d9c0ae81ae98b30d5c1ad8c5898e307ac301902a98bb072c0438e4498af0d8c1694c4f86ea031232ec2cb0cb9276e0c884c3102a044c44e49d58ad601ea4e8c4d1059e259a0bec17d13b6274404e89d495a315ac9bf4207840e141c5688128881317942a08408988f3d7c1169018948b291415282a31ee52bd63318af4988b001401683ca82df19a4188816e98832a0464283eb01a22a3c10780871877352402b4c2d803e016406d8e02983f0bfc9a841078026041a608c6850b922b0c74486e505a1302e16481f29803172c1ed85db0a260112365c6cb0859101e26c82cf080d2ffe1ed8b588ec330145b383ab068a1d824f1c0bd13c602fa5f8c00907652fbe15291c6978b41745e2906697d343d4152905897bb02ac0db4bd58b422ffa5e3c3af013240e25e2c4cd20bd190e1a28642923f03dc07c894e921b0474486891e874b1bc41d24bbba10a0a8c85f4a45948a3e9a5d8cfc704523e7a3b0c5770da5190e17e864305611b7e1b086de8acf1d842b343998d1e10320bcc17907312ebe2858471180a15dc03d4bad8b5213aa5cfc0cb074d2e6e20f807a972b17946d58b91257e11ac0e14b938d0a16d40f185e10512084a5c7c43b13cd2e3625d8da8971701840e34b77896e01ea093c26f024d2dd60468ddf011d2a961d88aa5163d2dce2dd864c8a0316dc326412d8a0204b2049c4d101252dc6235847901792dbe1d481e308e6070a5b6c5a317252d86221840c96b30f2c21383c896af11cc0164b4f88ea0e9a5a3c1fd0ed92d162238724968313342434b3f89c201ea596cf0f0b863c4a593c4351b252c961868cf496433cb42e18f3081bb016406e4b198b52112a4efc3cd192a277a527c061149d2c5628c8e3e95e70b84088812895df0d940a44231867208c2576c46900f52b4e28b86908c473174642885307c614242d2c571082a01ea273c3db0b96139c31183cb078a001402285a509412b3602e81c6958f144c61d4ac38b922d823edc4a30fb51e8614887a11b292ae61c0838d04ad2ab60f481e5052e07dc6ca8c43007d1bbe3778b151b352a9e311849f093a14e4271807a954b107c21189e0950f05ac0b1833d150d2a8600785b917120ea254fce4300a92a6e1f6805094eb058c4ff816894e30e341c982b094bf10bc518427384e6127a52ec0e10179296e6e980f4940b150424f46b586ea06ca2b7c4850f3a15bc35a475b8b1228122c3c5890b0d049e3ad806b024d12e62f284b894031194500443f88ae10fa22cc45916d929662c1835b0cae295e36f8c710d01159e2b383370301274e41a89d320b529461b986e894970a84152914e904b30cc4128bee947b17148b44a3b8b8a462251ac5c51f2928a60fe8a2585921db2511c2c917f9287e2328505006e0b9c07b8aec89071fb42414a1597de2a6c2d84a13837a159c629859894230f9c1d44a0d88e611dc1d34a098d0e01ea350c68b00f506663508198940f0d4c0d44a058caa1b7a501c6410d211bee37d8f93045a452a500c09704d2035a27fc10d05c204aa174c4ff05d127fe1b381b68c2711c403d45878cb61b7a22fc45f0c2510fe2c3843e93f7198462745b188ce16c24fcc9f9235e08b47ce49f98452089c7df49ef88d24af24f5c10f02552796661902693c312cc03d49dfa57e08cc31549dd884a04924ecc2cf09b20462128c4bb04a126d65048d9a843b14ac1868ab909121fa4939884d1762087242ac2a312a11a3e28b830188d601ea17bc2f700da16e4180868f136a01ea01cc855007221aa4e9c2cb2751273e151920a939311744a249b1918e0b2477a498987d6015242dc937134e18044d6482b918e3b9a3ffc96303d624da2b9c7ff11390bde17b898887bf096405f4303864a0cc44c142f790560bf418182f707be226c2b9803b10ee11e44a442f7860216e44e782f708f6177a17bc30305fa0c044d8885b05ee25144e4882a939f0c0c17e83011362216c17b8945105611e44e4c9c910ee2534003800b125a02fc0f5809b1d8127261c989c1870609624d8c007009e11e402a488f913200d443a468da022171c81643df86060c0441583930706096417b89c113621a34003800b0b7a072c34486ed13920f3c23c847107be02fc20689cf1172223c43a8605051a482c63c91a2939f00d445189c311312726003800b0b7a16e42ef83c908f611cc42a80bf081a228c44c886b1387026c73b49c1913a20c401a847910f126c63ff81eb007600d4499847910e926a6127892e90b71a340e5845c90571a34036800703960c0417e82f706060e4c1c188f910b61a2441589011352066c12c86ed11ee243c30289b11e2120ae41583010b7226d44c3482b90b60bf418088f90d1a001c17b83030a1a145c02a882a936b11ac23685de93630a8c7a8491f90e2001c0278901112a23ec00588d5017a043404c8ebc905722540e5882b1dca0a8c779485b8d120c0418188951312247c48082f711f616e41c9838304b21bb447b890f0c0a26c42ef88ff08f6216a4d8c8f71202001c005847910e202fc04d902b0592) (ReplayFast.packedGroup 6 0x156418286290a66254419c83170272069c14987750f4a29cc93986c5066a086a299c629137a1bcc0dd85bf052e0cc432586c505ee214442e8aaf16fa06ac1318245012a12be03c8ab91271123e2df85b9220e19dc17b8685039643a4882882f10a904a616481cb080643a2041c5bf001a16f40e58c5b010604a44df82d712ce0b24165865713760bdc24789510c861acc3588305105e147c322849d21fe286c149448f85ae259c16581cb05921822201c5c522010d864c28655130104a604181290fba316c2df800d05ae0ba417285530cfe0d8432d86c3091e18a420186a90c8212844b4896509ea12042aa85330fe212bc07f8391113914ce003869327021ff437085330a6a068c07e91f888070b5c17482e50cfe196c3618297091e18a417b806d0b7e16f434986b10c9e25bc28981330fbe276c44e88bd0cd6291c20146c38cb60ba417282f7039634544a2467f85ae0ba417282f70b7e00344b882c9059619fc4ad882f0c8a127414d88028cff072c304cc5721d1154e0418c5b05ae0ba417285bf0b7a072c35986430aa625c44c2828d12b5154e0418c5b05ae0ba417285bd0b7e0a6c0e586b30c8604a4006865b091e190424e83910aa516665578dfe8aa70b5c4b2894513b6227407f8bc4891f0bdc3488ad316010d961b282a1054642a21b2cb3321010d560e58bbb17de072c1508bba862b256c32a895685d3195432c897085cb272c32d896c8537001c2dc83cb0a2e1d6a0c1c5170751040623a807a816f01b440f40838252316c04180b705360c1400685bf093a1f7434982d705d225c44b389db0dbe219c3bd81011866060c26782e5091e47a2172c0070b720c520c1c48f23fd04063ee869305ae25c436f8863262229cc4b382e912ca00342df849d020247fc59d924e82030c143498481052a25a43d487a50d521d94387927312de051c2af83370b32040451c81828537020c0948c5b00da185c0868113114e0eac1d484710533146403d42758e1e386a0fcc113061625ea05bcc5b010604a405b81f912f6044c30b41f9851a185c0868113114e25441c88552816f316c04185bd0b7e1aec09487dd039607e405b82750e1e1e1c3cb87a905220a54192835305ca38ac846829b053208540fa4315879614643ad42998376287414c821885cb1c3c3d48291054217148634299848a320c710427598b6072c8d385c5240d07e60e58275211a072c00981f91e2909d600a801b1dbe07e61d583a907d204820eac2d712b9020e09487dd0b7e16f434981f901061acc656897112ce1b7c433886927021dec4ae87f713b635244a2832506c21bc40dd830b1866025463e82dd05fe06c45be824704e9020e18281f902521f740dd8c5b0d260b5c4b889670de20d8436f886710d21dec17489db1a9225140418c33091e02540e591a722c20a6414e831516fa098c1238257125d020e0fc8c5b05ae04a44b389db1a9225140e58083234e0a8484e40838252064c62d82d712e20d843ee81bb0d262cec5bd8243048a0b5c14a8bb90f46499c0f980070016072c17281d5074a407c191832f065a02ec48a80831c890ba63ee82d712e21b7c433877b06c2441c39181ab027202541268355125d07e609481bb18b6072c1ac8865137e044c88382bd05d2182409c8365125619fc4a981f912b519fe0e590f7045208846f886930c5219fc4e6833519b21b0a1b2d107000e002c0e5833b18ca0e0c1c28365046e250c0f5824d121e3ffc5ad93c08cff072c87b833f062e44cc1c28229189518264df87dd21ca069c3ba877714e64e6c304862911ce190433f89ca91cf16fc2de86930d6227340ab866b11a518260e5860921ed0ba62df85bd03961acc4c2828d05d2256a432c7dd0b7e16f40e586930dbe21949cd8aef220e43dc47382bd0fee1acc4bd85c7227a19044c0867f89f219fa577c1cb021a044c16388a7234e352462b895091cf1f7436f88670ef60d640e5910721ee1c8c0d58139012a09340fc835518ae24b21aac36515720c5a0fcc1cb06720c5c1c182ae8253316c0e5869311d223cc16b88dd06b6196c2c3886506f60d540948893102a13ec1708af30256441c87b81fd0542235446d82f91a2904a662d88f30252239c1aa88e90d260b5c46e835b0b0e21a432d86f11a92236c65982d711ba0b7c0e58ded220e43dc14e8b7d048a08840fc88d911ae235417f8aee996723a416b88dd0cb6072c16391a718af0a844e9435598b604a447385bf0b7a0d54359475b80da001c2dc8dd300f50d56006800b000e351416b88dd03960a3446d82e98c8e0102094c8f311d2316c2df800d09461274174812911d6120416b88e911ba196c8ff82c722550ba647988e918b616fc2de86b311e20d5417b8c5711ba196c17486290c7220bc46d42e9894616fc0e582e91a2a193a1aac8f1094623a42df864911de18b432a82e9a4220b5c89e82c711b904a600685bf0946127447484f511e6316c003800b0d261aa46a28355196623bc32a875b10ca4e6c1bd82e911b632d444982d7102a197c177912b094e04a265ac4a30aa532ce0e5864311b6003400580070d523514656828d11b932b662d82d69957110c12d4c5b8b722a8c17b85bf0cf6316c64ec38105a1326e2b0855d1185316e2dc8aa31926316a044c0890475324e0368c9284eb24b447b8c9b04ea09b449e857b1221)) (q (ReplayFast.packedGroup 6 0x4a40138453000e13e426484d7022624bc4b584db00a6257c23784f712c60f4c1be834e89b711e4235887912c6025c3018a1489af002c2de88dd11b207ac35b847908d611c443788e5081a270a264c00708f611dc029412b8b72069404185bf09ae136c09582b70b72001c0d28dd30b52028c16b8339042e0bfc9978027009a011c264811312be21e4544846d178e258a264c4c90b72237447788e105c6176c229846d11ca0ebc32844db834a136c04144f991f6044c46a412b834a020c09584db8d520dcc355412b834a020c095837304ae09ec10b412b89b60adc0d285a90146072c36282d721ee441c361892f1262236449f835905c60a34185858b09f217b449681a70eee39641bd812b11311b160d280830b7e16e426bc6e509ad1b0e883824d1ffd1aae2df85b90dda09641ea86768d53001c00580bb08de031226dc1a5010616fc1b482b70b72185c26bc67705a20bcc10b44c989f213dc4c744c788d6176a15bc6530b72001c0d28dd308a6028c04185bf001a0b5c15b847f1b3e28ac668849d0a3e1a9435684c70672136426b84c909b6072c34982cb11ba25bc4ae86f3117a04ec509802f22c9136e6f1838b18f9131e329845303961a4c26d82c921f643f486b8dd121d2131c269802f1c360c2c3b289831426051a26dc2d7000e002c46e895d09b6258c57e846f125e21e405d8655812e203226dc8dd06a6136c406809d0d55136e46e858b000e002c04a8b710356257c3bb84f7075e1fe426d42b78ca60b5c2dc8007034a374c05180830016072c1ae82c911ba0adc32a84cd0d52258c36180bd01be27e411d89148d873fdc12686ab813224bc43c837304fa095a354c2d7000e002c57e846f125e02ec1268ff68cab0d7416b80070016443432a895f075e258c57e846f125e02ec1268ffa8cab2374003800b16e211e423586551ff50ade46e85b9000e06946e980a30016274426c82b7074e2dc423c846b2066195643c809912c50ade20f921701fa488a0d2c1a5056e12be71f8986891f07dc3b6435d90060d748f484cf23fd0d7626884d923c10ade0d2806d0531091e40182c90c2d0696041806d000e16e40d283cb07c2296a0d2c5850106091c29a80a3067216e432a85e10bb60a240d282b709f20d7215bc1a50b0a195404182470a6a028c19c800d091e200c87d82b714561122247c2c915fa24fc127913886bb07dc0e5865905c6441c87b91150d020b1441d8aaf06ba224c450858b075e06ac247824d19010d763408845159e20ec0e5820702560a8401384af04260be446d41a5848e22742c2896d05de028c27d88dd0b1619544af85b90bc2176c14480830a6a0ce40e589870a3a1aa44b18afd125e1bb4227835d0706025410981ab004e06943bb46a983960ebc87585c7097a444a33fc2c92279197e164912a8cab01b437e4609849e3ff22a9c0070016154a2c2c06d160a01ea2a9c25904b609f405e453580da14ce2df85b9141219da257c58b155e06ac12685ec891f2fb457e88988673276c40a8892848f01b412382f705e601ec2dc8320853723640878898848f020c1b782d0842f16e42f08477063d04a6003800b0535039e0738258814723a404185bf0b72085c09486e505a2259c33b824701450a6e07080ba81cf039c003800b04b609ec5b88052814704a410b80830dca0b444b380a312f623a41468951053604ec38f88c88537028c4bd81cb0b7216fc094821701061b94168867712ce0a344a886430b7a1ae414d800d00160ce438f816121c2093c3a789388673147c86b90fb2206367c2a390ff21fa122c2198c2a848f04342a94129842e028c12382d712ce25ec09488e905ae259c4bd800d00161c7c0b088c902762cf2123c21701460b5c4b3897b11d20034005828d12a21c7c0b088c9027608c686b82c921c9085e47480a312f60d4c0dd85b907060e4c16e82f7137608c4453821712a20be44828339048e0c9c1958921137a15ec2ee433984ce096449c42478a0e1bd40e58b7d108e386402042178462229c17b89bb0dea0e4c1c188e9014625ec1a98325048e0b5c1798653120a096449c8267042d091e051897b051a259a118c0a312f60bd417d896702530a344a840a381061a9c4de8129014614d440a88a704620bdc17d8532846304a404186a7137a028c29a8815114e18a441789510c7231f44d740a391d2020c1b486ad136e123c2c286a7137a156434980a313760bdc168896706b208c44a8833105be091a118c3390f79028e09488e901060da435689b7091e161435389bd0ab21a4c0518967102a0d6417188a70462091c19183310f7a2542123c6f303761b14428885d155e2df40d48263012a091c25742318de606ec17d82ff12a2241419886c510a221745578b7d0352099c136809512721c1449040a38d4e26f4379836903760b5c1ea82d105e6194c118825905ba0bd448289511272229c198835d04ce028c32f45538722229a29ac2d707aa198c1188533937618bc4a8448f827204f418b833d119104a604188e9091e04a44b3448f8d5a26dc35389bd0ab20da40dd85bf0d260b5c1ea82d10cc608c412c82dd1376254432589390c5e0cc41ae8535220904a61ac82bb0d5a26dc35389bd0ab20da40dd86930252123c15e85330d56254419886370a6b1bcc362913710ba093c5be893904c60962299c585137a) (q (ReplayFast.packedGroup 6 0x230a1fec721044e08a47be439d90f20a3443d40898396022215bc257056e028a19bc06d0c821b5215bc5b90b7e19dc1a58c92814701341ba80a3025e2c2415b806d066e037c0c4433780da002c19b808f03110cde0368007001611a405f8259066b0e343ce42b7809a04bc0368596825f16fc2de815108bd028e2dc84d70016072c05181f7056e04bc11d8b0b011904be26b85b9014607dc097846b0bbd0b0e1cc887e83a317ac21f412f8d26013426b85b901460adc0058091000e374c2de81cb081a0cdc1e7847909b604bc43688b7118a23444fc806f066a2ec421a82c2825f16f4005840d09b602440e583990c1216f4005840d09b60e6404881cb025e27e45d885fb1fa23e8c21981d105d904be2de800b081a136c048869310e6249448e812f0bde1ab47e383f312450e6633a807110e50cde26b85b91852028a15bc1f70b72062e23885de8147002c05186ad0b7216fc12b867709ae01341ba80071ba61a4c0c5846908e211d427c84c885070a0435b418b801a16fc25082f70b72001c6e984530016072c1418091056e062c43f899b132e267c46189990cde1bdc2f886750afe27e47e584c51425062e17b800b01220adc2de8dc3001a16fc25085b9000e374c0c5839908a2025405c8337116e234413785eb00de0cd423043378cea0e74492892904ee17bc19b8460873b09bc2f583331fa23ecc230824f12810e6617b800b01220adc2de8dc3039611f42ec8901116a23d448383f30cea2ec215bc47908de0ada0c5c1cb11122234436888710e617bc0388bb107fa14b47e540a38b7216fc12b867709ae01341ba80071ba601b400585bd0d26028c23c846b08e20e6404684db025e21c4191818a825f072c11d839d116e23144fc85eb00de04ba1cec1cb047619d41ce8609925226ac4fc85eb025d0e760e5823b073a025412d8b0902720ff448e809b1221136e0e5800b011a08ec43f899b132a267c461866f0be219d44fc812f976210cc7e840a38b7e16f435c84d70b72001c6e9804d00161a4c26d846908de023430480950172028c0978975126a0854337412f8396002c046823b03161aac45b812f11a201bc16146ab839608ec1ce89291306124e18586fa873b072c11d867509260cdc161891706160e72161c26f0bd611820c5c1cb047621d443d821510e5028e02684db0b72001c6e982570b7e16f435c86090172072c005846f08d2023411d867709ae1a4c09c82c30d6e028c0c5439d924a22dc33a839c83171a4c0e5800b011a08ec0c585b90b7e19dc17b839704263044538812b03f6117465e8655842a19464398037112d1826584854708a1136e2dc85bf04ae19dc17b804d09b60ade15b85d28ac7072c143804704250ade2dc80071ba6072c07180e101be4f0411d82b689b7013400385b91ba60dd427c84da89ff072c45b881313f113e612c825b0dfe09ec06e82b689b70134003800b0991135e0268375000e002c236847b08ee132605f85d2858716fc2de85b912320b0c46083fd13210ade0e5890511ea240415b88fe88ef09fc12c445f829e1ae221fc9250bde24a21e9c2ff042d0df60e5888510e6220443e82b7875e27e2123c111048d09ae2dc83e50bb5095e5e7804c834b00340058e550d4a05a20c5c98312ea22fc1fe8916825725644a5891307fa22ea073c2c50e35035e0fe8a1481470e44028404d81460adc095804d05ae185c1c883388107001c00581cb04f6084c52e8256809b04ac17b85b9000e06946e980a301061b94331804d01ae039c0c5826b064709ec12c426b88de11ac2348453001a001c00585bd0d261aa42288dc3163e1a94356826b11da238c4788d450bde0c2c86f426b86460f4c135837d126109ae2c581bb101a025c4998935128213dc195826a87a725fc32a893c8647162c0dd887f10fa223443d84f706562224135c5630dee17bc62986c68317154c354818b11ca24dc4d386f704d60c8c440837d812e0d3e3048ff48647258c49b83570376072c06382871172084c03c84f7004e011c19188a309fe0b8461c418b8aa61aa422981cb069e05f423c8287042601e4013804706460df404e892f1266226427b83d3031613fa1bec8dd11b223b4449835704d6180c0df82e1261d05f60be88d9013621ba1a7c00b0b7a3fdc7fa8ffd075e10cc1278ff9126604a6238840c81cf06942dc80071ba604ac04186e50cc6013406b80e7025220a20bec09d013221d2094c12b034a16e40038dd30106198c02686e501ae2c2a073c5b9072e2c2c003800b0b7a1adc5b8846b08e2096c20680e7069e05f40948035111e2204301888882533b9c77481291dd505f62b9817d1fe90d3e0e5910321e607f477840e784b623544388909120223dc30180991ff9035e00585bd08da11cc23d84770aa6103406b83970baa039c01c8ee71dd23bac778812988661ffa073c90d1129035e23d800714c50136041812b0cc61b942dc8007034a374c0518339072e009c0738129069e013402385d506fa2364470886f11da035c4728603075e026c81b40d784d2114c0068007001616f4349846908a2238c6e186a50d5a23c46a285630bde0cac3638859156e209c06b825308bd0df6229800b0b7a06ec2c58113125e25ac4af88790dee13dc04b8a010e722adc3f0880506fa258c234845112c2370c2b186a512dd0df6301843e869f) (ReplayFast.packedGroup 6 0x4ac123812f014601b403d82d101ba0dd42df85b9158e1bb206ec0a300da01ec06e851c864306fc4354247869604ba054c0a300da01ec58280a881bb028c036807b00da1a2c36a40a98b7216fc0268355035a04ac1688677000e0f346cf80a300da01ec27986930b0e0b9405480dd037a1bfc42d92330f3e44e20dec5bf0b7a15ec14281230d65037617280dc815301341aa81ad02560b442c382e5014601b403d84f30d2602a406ec9bb12ce26fc4d182e306b6163452b40a9809a161c17485b906aa06b409582d11462367c09c80a300da01ec34980a9085a03743c693c1064102a62dc8007079a16fc33b835d05ca13cc00580910cc618cc16180a9037a249c4678071133906f600580910b72001c1e6835d0c6613cc37a82e3048e247445b8911123624ac2c681bd06ae181422a85651671091e2dc8007079a072c4fc866f1026146412388908cdf06f41998071132a24d44d0858d06ae181413283a48cc725b44b18971117a24544b086f50b1a11543a14647859218ce1638f9086ff09941bf41038b7216fc33b81028b0f01340958355035a15fe2dc85bf05a219dc37641038afe161c0814355809a174c2dc80a300da01ec1aa8687154517ee263891f11350d562fd804d05d2028c036807b025616fc2de81cb1a6206dc4ff8381070a0dc43598b150c660d5432382b086ab028c036807b0a22144c1aa463380da01ec2df81cb055e0ea428b86098c9a165a2fdc04d014604ac3298d310b0a0b92124c6530a36092417245f1807221c446588948bdf22944818035110517ae15091d48b2f16e42df86770206165c456889b114a227431984c70b65165e2cb896d128a259431980ff219d165e0e58111220e20d44a9891f1175040e4dd8967135e254431981030b65161e123896d128a259431980ff2152419426c90ce8aff16e42df8677114e22b444d88a5113a0d743198659246a4944267867e898b44544a98ccc82570e4c0518619025511662dc8007079a0d740e582c90222445487b84c5106904ae095838b009a01b42bf86d508b204bc35a457f8afe16fc17b82f90c9a028c03685b900f614442ed457f85ee0c7a27cc8ab112e17c445744db8b721782263c103100e2292095c12b05ee0e4c0518619063d11f617b85e083f714442f0412b870601340958bdd03f50d5630c847c83f716e400383cd03960e2c1c98239009a028c17c812b098e0bcc2df82f70cee0e0c036807b036606dc6cf80db14220f9c25181c309b613fc0fd85c503962fa41aa84f913a241fa27fc951128a0b241ae44f983962fbc5f482a513a2469226dc5b9000e0f340e584db236a3c548e4908d21ee004c3b444db89b617140fd44db8b72001c1e68913199a08a491644c787260844077447d8b72001c1e585bf0cee0b9442d84c682570be417985b90b7e0bdc33b81cb07160e4c11c80a3009a002c045847d09b60b0c09582e51faa17147d444db85ee0e0c03685bf13de10b437681a519f111f600581cb07160e4c11c808b0706028c026806d08fa10b451881b288fb16e400581cb07160e4c11c808b0b7e0bdc33b80a3009a01b4161812b08b21b540d2c1c30c9904ae2df81cb0d261ad409c81a50256192c52240a3941a028a22cc38b070616fc2de86b30d62057418b426b8396322a051c0a3025311e45a740a384d611c4051812905ee16e4005845908fa022c26481498bbe16fc2de814905021acc1a480788993072c9a6447d88e211a4051804d00da001c00582e908fa02fc0d783810f3911f602685b908f911661358471009a16e422c847d8646177a22cc04d0b72001c6e980a304d611a4238847d039608ec1be806d001602fc22c806b09fe0ba40c68381035d116642d892b1242249448e89191222162413b88230136116223ec1cb04761adc191885b1f8211f41ccc1cb0afd09ae02680a302520bdc2d485bf039616e4349826b0cf61a4426d823b09f20b0c1cc84c90aff3e941148fd08993072c2dc80071ba608ec161839913f216fc33d84530992216c235857f0b2e271c4dc8889131a266c4b58c59119a1bc42c481c109ee161c2b28ac48b2f17cc4d08601126915fe7ea8fb3059226a2264c00b0b7a072c12d84d7012a10345d884331102269c4ca85f318690e662dc85bf0cf624ac4908925122a196c7ed84c90bfe135c48e42c385860e6448d44f980da16fc2de82e9031a1b3419e86b289b7001c00581cb0b72023c046834705d208e41c2828104f206bc2ef846b017d10fe21585de85d316fc2de8151029e1aea135c04d02520bdc1b682d08253028c02685b90b7e19c4135824905ca10fc09484db05d2216a26dc46b1511135e05c825a899324ac4928601122104a6174841502510ba6191831e8253001c00580bf025109261b68248825316e40038dd3001616f48299233241a093449c8937075e10d44998129248d0b9617482e51375131e0e591d724664334262c2a1199909ae2dc82b7009a001c18f8a9b03960c8c13581b707060e1410942e985d226fc32b896686470dc4191420785de081a135c007001616e426380be8147095c051866309ae09aa230c00d0016118223ec8231231118635286a702d1117e45b891301ee225a1ccc2c3073222da21fc5b9056f11e42ed40a3809a0dd4006800b01461a9435382b702d206ca161c43f00d60b0a21fc86d00de)))) (q (q (ReplayFast.packedGroup 6 0x1b42df806b069603dc174812701ce1592093c03900d60d2c03686d5009a00e403582a706960f7c0368641031e002c0938d75011d049e2dc857b0bb503de01c848500d700e41ef812f009a01b42df85bd0312207c35c8179074d00e600383df00a20134036800b039616e401c808d011601ac1428473047201ec1c5850d048d01ae141806a818716fc0e586490081030606080c2814711b4239840c80d7001c051403980d600e400383df01470144044c1cb0b722a2417b8e9e80d70f7c026806d00d6142403d8473074d01ae1ef83a8807300e400383df009a01b400585b9070a06bc035828904fe02fc236807b0a1a1782035c039071a369c026838507be01b42df85bd1512388c35986d50c820ea201cc00707be014409381cb0272028c17b80d901122274435889111360b7c19780f7043e09bc0358249007222542ea821304f622ac1c688990dee0d5c408819f06aa0cdc27c40f78112072c11d889681130f7c05180d9009a049c04480f70786081c34282f7000e01442dc83330af610fa199c00700a2072c48c89130ca21172103c04d0a1a0bdc50183b109d903de02680e786ea388a06cc04d05ee072c32182af07860e04711408980da143403d845305ee001c028832101ce25244a288bb10ee0224170806b1a0a0362073c2f70272001c02880e701ee2304035887c81ef01b4286807b043e0b0c2348473065a0b9c22983210a6a141407b803700d6147442b88c5119a0b1416486611cc2234a07bc32d027221b4444888101ee1bdc1ce815d110e156c2c0935302fd039e19682e7000e01440e582070a6a092401d803710e221b410980f704c6039a124c1cb1d5e0a847554207865a0b9c4af88c110fa03dc13780e79a7a3dd416288108147001c1ef8051024e12bc27f80e701460a241c582f9047a0ccc124898f1142257c460887d129201ac07b82071ee9092609383df095e13fc073800700a2028c17c8289071608f41998249115a222c46784c712ae09bc50f4249824e001c1ef80510d2604e425784ff01ce028c16e82f905120e2c11e83330a6a140c22f854b0c8e226c146889f02ba22a452c88b108c2092431788ae8a97072c01b886d10ee03dc1038f75044e41fa103c2c70592081a29ac89d10f222f44a280f70d81117e28e85030dea0c8422f886b1122119406c451d83963c1c1138eb088bf0b1c1648aa88667001c02881cb122a249c48c845f1226225c3288ed11da60a8c16387f481cf001c02883210396242c47d88ff112a21c445a86f505de00dc23280d9047623d206cc33304de01ac06c80e71d6113fe1ef85b91945131e0e5888b119e01ac11d8926895f0f7c544449b923a24942ff892a87bf0134036850b0f250e660e5823b1ece0e646f28fb486ab131c2fd88ba84af0fb403d4249915e159c44841bd8b7e16f49b885d313fe3622095c37104b1049e026806d000e002c398836d07aa049c065850b00f611e41ef4127809a0b5c1b682d105e6199426d4103800e16e422283c88153072c02088a71136228445183af06c9028e2dc8d348113009c01d803711f221dc14393c0809b0134051806d00f6022456c85bd0b7e1ad435981b307020e141b686bb015200340818a2b0a3e06f46fa8ad1024e04ac2dc867b0f3a002c0e5808d046e0b0c7cb8f9116763ee2093c5b90d6a16fc33d806d0016072c12482e50a2e144c321879d16ea08dc1618126825700340818a2b015216f42df804d01121ad456c86bb0a3e16e40d9836d0cf6028c036812b00f506f62dc86b50b7e06cc1b6867b06e20e14036807b0c32216c095c12b232248349199139249e0c2c65b412b960a0b92081c04d01121ad42df81b30b7a2b6435d83810d66028c036807b001a152c24d84b50da903764b1892f0c0a25c2054c5bd0b7e013404486b515b21aec9b880a300da01ec00680070b722e24160849a8113028c036807b009a001c2dc80a901ba040c174808906ea2c7c22486ed0796145c25741038206028c036807b037a02a41f0844e8207028c036807b037a14442df8517025603740e581031b9a193402681ad05a212bc2cb86ed05c9091e21585e0837b04ac05180070b720f2c026851d035a0b4429a80dd0256001c08180a9009a16e41e5851d0156014421581ad0bbe1bb40de4103814601b403d8519048d0376051806d00f6001c2dc80dd07c20f2a06ec0dd014601b403d812b0b7e072c12b85190a2e14440818041055e1b3432441038256013428e81ad05a2367c2df864d0205095e095804d01ba14740d682d1014614d406e80a9009a147405580a300da01ec5808256824f001c028800b01160d542c3812709fe131c4e94127917a24544af896510f2119407c8561006e049a28ec0a901460034005844b0a8e29d212bc04d04ae04ac69882e5048e028c036807b0a3a128c06e80a9085e367c003800b0396022c028857f055e161c323858d21ee2e64833458d8b1a18ca323c891112e01ac43546339e8e279c799458d8022047c86087692155161e1aa8f911d72047c7c1457f80da0034005831302d227bc1d344af825616fc2dc8aa30dca0b4433b4247814612ba06ec0a300da01ec095804d0b7e04bc12380dd0a3614543de85658c9a1b5206ec0a300da01ec06e8517009a0ba41ba812b0afd0d56453889d0c8e0d72190c1c10641037602682e906ea) (q (ReplayFast.packedGroup 6 0x4e402480b70182244446c8937125e21d41ac858f08b609bc0d48779156e035411381728183012401c800b000e031406040b7809202240058039000e0314026800d016e058407380c181820362073c06d0336072c4978931051a24b41a18cf7056102de0058039000e0314044804902720c4c05b82dd05ee04a4073826b02e604bc060c5c7018104be0058039000e03140b980d71222236449b892f025e24fc44c858f0dea08943ae41738396404406c87991fe504a605b82f7001600e400380c50092072c094901d01b218c449f4129816e0bdc0248089001600e400380c501ae048c48888d9126e24bc097893f107e0cb42c786f505fe1d7444c412385460302073c00b0072001c06280d7125a253446d89451226255c06c81bb06b2163c13286f51c422abc11287b0816f01240448139001600e400380c501ae20bc0918287051602dc06080d9054625544a6894518e223e206cc1cb0292406a060c12920a102de48888d9126e24bc49688f7127a06ec1ac858f05be0cb43f58aaf0351012601c81890396012414680c0809300e40c480970112002c00380c501ae012446c893712620d64073812f01b202dc16e82df105e06f2097c0d71222098c1368271024623dc49e82110f69039e01c8937012e28c4026806d000e072c2dc843b086e066c1e481732355036648881cb065a030602081bc816f00e446c858f037601340368693074a250c5a186a70d5a19840cd8941127624fc49986f30ab2115c28187ba809300e40c48097011228c406b804d00da001c2dc825306ae02dc02488e511ae099406088d503d647c421a91e503360f22060c0d70072235c04b8693050e048c16e82f705fe0be44778893037a1bd40df8507065a1ec41549381273604bc4798b430d4e194c1df88f08093094c01c8189012e02240058007018a035c2dc809d123a0124060812305ee0c7c10882b701d90306129809703960a1c5388901037a07ac0e791a2809316e43da828b02460bdc10885e1120201240f588a3021a440a05bc0b711bd022601c80c10112288404b40b7813a25da044c0b7001600e400380c501ae022406c80e71222236449b892f0b1e0d640dd832703960c2c80290031ae206a415e82211905039e185824f20090366498824f03961a32060c0b70182002c01c8007018a035c06c80e702fa247410a893682fb05f44928215127905f60e58603125e0a34020892c81cf25fc498860312ed03660e5900d2036414455f904c818302dc01c804d00da16e404b819b0182036417b89fb06ee177c143807881b316e4036804d0072025c0cd85da818316e4036804d016e00e404b819b0b7e16f41c080c1068a036435940c18716001c036804d016e00e404b819b0312002c06285bf0b7a06f4544850d13f601ec359885b0d7603041a5828d02f902de0058039000e031406b804d0b72039c0d780b710b60da47118317071a0cf404882391562176a11cc00b0122001c06281cb012e0b0c7b48f5f1eca2afc7ae40b78016001c06281cb016e02446f3809705863da42e38f5e835f039c026806d035e081e571807a835f11cc42d83691c4635d2073c1af000e039c0058039018a0134044809708ea00b20dec92d129a027446d41af81ce0e9a0bec46302f9039e06b8039037a0e3419e80e7035d06f6026803901ae0c5c1c281bc8113072c04441bd8a1601b43ce8613035d05f61aa817c835f002c00380c501222ac404b82c31ecd05f684c9063036a3fa206bc04d00da035c0be819b8a1611e403d418991ba258c04e892e82fb1abc06b8087074d05e6127902281af013406b850b0a1a16e4003850f00a21784285850d0b7210ac2ed838b09b905ce2e3921c8293093c8084129849e40b206bc04d025215ec2dc806d01ae032c0e583490bbe0a0411c40d782520d242bd803900da001c00581cb017a096c04b814910b6406c81584c904722f6c1c98281033a0b4c82982c910f225ac06b88fa829304a42bd804d0b7205240b985da829301b4094807b069215ec1f68149009a10ac18f81738992388a0a4c1cb072608e2097c1730dba23bc32b88dc82531abc036800b039601ec0948473108633a2094c06d00f601342dc84c90252039c6ba82f71c460522094c6af0992013400581cb011a0d1c11c82810252388c18f41298b7e16f435885790d65039e026850b01cd03de234844f01d3139403d40e780da184a04bc17d11ca220404b893681c7237c43d80971261022682885c7203500e601c8089009a038c003806d025203a2071c08901c631e401c806d0016039c03d847501ee02440a881af16120e042b740f7811203dc26481ae81ef00e407b85b9000e013403680e700f611e41e480e30a8a13aa07bc06d009a00e4237813681d301ec28780e881c7038c04485d281c716f4071806d0b7e1aec07380f700f5049e17b8a8881ef00e423d84790b7203dc09182f70bb503de23d84790b720a1c2ef40e981d603a4143819a81cf2b8c02640e3811216fc2de81af16120d9c35d4089809a2b8c01c806d00f611e423d80e301c2022206cce230bb500e606c804d00da00e4287807b07be001c00585b90bb6085c23683c9064613ac05f81bc81b30e4401c406b8cc213ba01cc04d0b7e16f40e5803900d6036432185d101ce1aca035c3df000e014401c85b919ee34fa01cc039009a) (ReplayFast.packedGroup 6 0xf5e270839507f60f5c1d343fb89c20e545bb83aa87bf032c5c841b9837239421ecc38304250f0e03d83bf896e2faa1dec83907731d445de40ef87ae0ea2050c5e5019e008c0308a4f088e1e2c05085471b56326407743b18b960f6c1404301831e0592102c395096e102418083a682f72fc4669822b19c503be4f180ef040a0e140bd43a58072172c29f439588462e6a1bbc06116c10d262e58dd306920f2a1b3c0170032004476843598b8a3f2a1abc30d03690d2e83f80191ee90d261f0807a866f093c93592cc855b0ab403c4333875213041d3417f82fe2a143b5432f83ca079c10f829716490cb621d8b0d176d0cae00984cd094e2922193c4cd02bd0c8e0fe8e1e863f133c08d43178a1e2752023c2ff008e4cba043c08715d10c4e02f80c485d3142c2754177849a2fd2045c08b011a087c0bb41b9800a002421292bf172206e43998853077a2e241eb8447170201ea0dcc005037216d420289de8347133460a417582ea068a154c009257e2e44120c7af0a2201ea0d1c1a3233e16d40048241257e1094248840e8483062c0d1919b0b92469c83f90e91f360b2c26c8c3d002e1f5c3d483cf16520ea425d91a483470aa40c582410b9246c40d191b484830aa4174824103464712120c2e90b920aa4004824106260eac1d484230df90c4e004824105ae0b2409c85b70b6a12ec24884b3096e010420880f519f210bc18580430dde2fa462f42e98b920aa48eb8b3b21ed0aa60c5817515920ba42e480f1229a2cd48a1914520d60b3c15487870f0a1f1494e837905220f3c6718a4a85530b2492f41758b6a062c00280090b9205d48da91a721ee423426782c702be1d4c9738119177a07cc08e8f1503ee26220bac18b17c205d48d8919b210243ac164824f17cd05d60c58be10b6a0024154907f02be05d45058f9a8553062c5f085b500120b240af92e703ea0aa412790f285531eac3a98d3913b2093c84482a90e250ba62db85b50316003456491ad2292290c8e28b35233e13641678bab049e472c52f815485a700141698009079204d403d8fc308150b7e24b811885bb1ca401f42d387b22b92161d0e301e244a215bc425163d0aa607d810d05210a9e66787471b290a0e2f08c0f0bb50a0660985da84fb14e403d42718d0a2bdc124423f8a2208fa137c27904fa22ca136c11925fa07d2091c32b10bd036609180d884632cf4118426587b22a82050c447014105ce2518172845f019c117425d89f627aa11ccbd50471092630d8ac2848f189450242398ad62bb20f1c1fd1921071e342861b0c920d145b3404b88f2012c5eb418b800a045e2e58bfe82072dbc1d340318fde00c438940e78b8a42c206bc5c51fcd00ce150901a80631f9c9bd84cf24ea035c4eb8031022e06441dc843b24ca499c01983cf085e0044009802701ce3f8c5c88f5a81cf0e9c0028009018a02f4121827d08ea07c40778b912125035e00a80130fce1fbc3d59267211230bc84c404d81120142024c2e105de25b201cc04d0072012428685bf0a12193432486cd0a16072c67b82ae8147311c11382291ec900e6036807b007216e421e8473031500e6051824300720134261806d001a002c2de807b0d52035c0e3825d0a3e151c08180d901ce093c0dfc5c52051039e826904901ce4032081c00d0016071c02684c304a603041268cc322ba480c073c48b0e122c0a060c2530396030206bc06d00f601340df81030072028c121806d00f61aa406b804d0016078c1e7819b08e2025c04780d90472039c301891d117201bc4ca4239a09a4104117839883c7013402481030b72001c1e4860d0752338c0f18394844b036410ac5c52099040e01c80a300da01ec06b804d0206089410a85d7074d085612186a900da23b44928b9f000e16e44d3809d01b2325410a422584861aa400385b914ca11cc2388475134e24941e48097042a0362081c04900da01ec026800d000e002c2dc81c7020611cc5768246820701b400585bd173e1032051c049009a01b4006800b0b7a040c11281c700f608e4051893c847301b403d860d049224dc065844104710926306806d00f6001c00585bd0b7210bc206824788e20f2411cc1e309d1089606b8103122200e403680070b7201ec354822508f211d423d846f126a24f449b83c90be608e41239229086e4862123c43b086a490a11cc1cb042a4062112c6a91222001c0e585b9087a29942388937012e0f2410a901b202a10cc8094215842a08a481a421584522024826410383ee012406b8039009a130c03685bf000e002c2de81cb0b72096c13d80d504b20e041c18c8900f62dc408180e1017a10bc6648cab173a2bb42ed808f1406190c0c782c3042a0b547dc8fb3005e3eba110c30b0c2908560e589f90a7a3dda0dfc0cb0f6506be0dd81bf112505ce0b985690c5a255a0d4c7b300f505f624f8e0682e718e42b4412988da2a22024c04d00da16e4024859502520bcc0b9807b0a1617820b9c12900920bcc0268595042d04a60268049170a0f54094806d0b7a16fc024807906c62aea097c2a50bd504a664e8048811302b412d404980da013402480cb01120e9a073c253049e3d8206ac1cb04f6270410940c1849a468a05bc07b09ca1122044c04d009201b406583fa809300e403685bf0b7a01242a983810daa3222024c0d70072001c00580c50112))) (q (ReplayFast.packedGroup 6 0x16f400580390a9a103c02181cb0b0e1094258823b01c6028c48b44218b7e16e4343867687e701b401c854d03da06c49b8804305ae0dcc2c3897d12ba25ec118835d0cbe0b24297914086e7205419c88a683db001c0a1808100da16e422081ed1af201ea0dac2f309b5050e12d8373036a050c25a41b5810200e403685bf001a0eec59f844a828706d41b980810072010c03683f3058e050c210844b00f613842b644218072010c0408373036a0fcc16381430b7e00341dd856c828725740a182d6821f25ec0878d44828701b42df80070b72112c07481430d1e0f2a1f9c5390072010c2c3893112fa09347fc8ff10a6240020dac373010214e401c804300da16fc0068007001616e407a8b0916322e2424f84b507e6161c6a2893112fa06d4296824d0b190fce2df80810a720034003806d06e603d42dc8b191712127c25a803900860b1c5a6839f0ada25721e4ce4d12e600dc43d437d86fa07e21c3c06d082a02621bec30d049a403a1b9c415010107e601c8b52836307e40408415036107e601c808100da16fc00681f91cf201ec2358273062f38241d341f980da020c04c41b180da001c2dc807b0896143c28c83ca81332c5403d4083807201b400585bd0a9a370a040c0830616026401c808101060c34807917d086e034a04cc081010615b403680390102153c04c89a5010616fc006849f094206c48079163049a096c49b41b180720034003800b0d361a644d689ab073e2a5418d828d1299026618580828103020c040800b0b7a072c206841101320404210823b0926247204cc5bd001610440408099020104fe01c80430b7e16e433d8587027e259c11881f911d104fe01c84cf013b0c2c1c340998b7a002c20680830072001c2dc842108e611c41e4845b04b602640e5823b01062444069843b014502660e5823b0106034c21d860301462492041c0810072010c00585bd039625dc041840d0822096c498809d0202108404c8564820300e403685bf001a153473c807a8133087c00385b9079a002c2de840d0396108423a847101320df204ec1cb062e108423a823b10f6245c04cc09b0145020e29c800d001600e4021800726e235144bb808100da25f4080850f013201ec0418931013a1b9c330813f07e635d44ba413f89224102041c039036229441b986610106085a04cc0810202143c01c8043001a002c00393711a8a02640d88132820300349b885bf09421542069c03906160c348c940998072010c4bb89310d060274806904101a64152040c45d0072010c036800d000e002c2bc80991c9a02042a7897c810300e40218977001a002c9b880071a8a0404498809d0a3e15ec040895d021a04fc2c6c0d31ff1020601c804312ee00340059371000e3514498809d0b7e128416b839f01021a0c40780d3208115ee4bb8931013a00e4818824f20a9040628f800d001600e40219371000e35140368ab90afe25740868101027f003486d82311fe210d404090d8820304fc3ce88be813315e49b8845d0af6161c2c6857f001a16fc28f84a1093e142401c806d06160c348be900f22c60b1c4b188dd07e602644b0810110f116362c3851f26e200e4006830b061a45f48079163058e09340c4893705ae020421a845a8b0f0c2c01c830d21cd15ee9b8845d0af6203429c89a511d6096c04e893a8b0300e4186913a8af7117401c806d0a9e15ea14dc29b127115fe1ea8b068af715e49b8845d001a269445488eb021a25a416b83d501022c1c49d809d0616203a2bcc45d26e2154625a80390aa2010c0068007001615b44be8d45036a14b4298852f22320d5c81e452d8af214b48258193225915e68228193224506d601c80430aa225f425a857921ce06d480745798af2402c1ab90dc8af314ac86d81b5201115b625a803906160c3433690e7201e319c00d907c896b00e42a88043174a25f41858b5288bb00e4036800b0b7a10442a685bd0016103422e8394891b1714796445d8b7a002c20880390b7e003422e84b5093a14343268649068a15b222ec5b9000e1cec1e48039090a116c2d485bf001a072c020848d093a3334289828d0a6a0b5c1ea867106de0b4417980551bb617c422e45358e82258a246c73b15b912162dc80070e760f242de800b082200e4021800d039625cc7268977090a010429a8947075e25ec24684e312f20b5c07f89d312b912162d48039008616fc00684b5093a2a9c4bc850d05ae19244ae848513a603e445f456f92f203fc4a343d9800e002c0e58e0300a20f62145c00700160e141458e028acf39ec03d45658476245a026c0070b72178402680d484830e9c00585bd08d609022b0cb0515cd1566297897c84e716fc006800b0b7a09cc25041a98a1206a22a5c977135a1a5c4d5453d80da0ea41d5850b0c2514e601c806d0a9d14d60e580410072010c22d851d86ca251a283c30d06164632280c41309460fdc27fd32502cd13e6113930089d34aac594427984f24d6412c44e5897a4afa26ec05d16e913260788d7f1b7d0e8e1f283a2898f110c03d44af855249fa248c253049e4092245c47b017d11862b889e0889316dc28084490c91117e259827c87370e6c369834503d1116e1858457861a45c2224c3450da510fe2d68341868208f2205c4bb0c3e1262204c2c70f41101658283b084cb00841324285850a178a1fdc50916ed) (q (ReplayFast.packedGroup 6 0x2c04080bd01a6040403780d501b6161c39382c7021b089c19b406f810201b4003800b0b7217742ef807100dd038e040807f003a034c042803906e21bfc24d830b061a1c42042c01d0102021407180d300fe216a071c01d007219b4071810d00da002c2de854d021e15f420784250e4d043e01c801d085e034c185830d22fa32a428340e3803a038c080410d807201b42df800d021a00e4040806d098e09cc39d8316821b14e41dd849f019606a2071c24f01a502de00d8bf8810b00742c3806d0102020c03d8085003a00e400385b90516043421780b708b60f841a485e10a1e0f6405580e2821b0404163801d0102001c00580c50d6a06cc069836d01b902de08082c700da0204041807b003a16fc00680070016043426184cf013a39e439d810f018a02dc18d410f81020a2c04280390b7e16e457382d70bc20dcc05583d8821b040416386f90322038a080c01d061607e2071c0810106001c00588410175028e16b8372810b02042c28083800e002c236848a80e3007401c806d0b7e003400385130a1a1a1c3738349093a116c16b813e80df2dc403d40438b1606ec0d58777155e0dec3d8829f0f35007604080390086001c00585b9003a25ec038806f12ee0f3404186e7130a028c04280c512ba196c89c91150bfe0ebc4bf84fd12e5028e01c804301061b9c4c2801d12f6028c1b0865b05ee34c44ae40a3810600e4373804300de25dc038913903660dc4341408983ba077c592408380de007404085bf0b7201fc33d80b7010901fe01c800700161bac4008c4e80df0074040803900da16fc2dc807f00de19ec40086eb06ea1aa4299406f8072010c00e897b00fe257437389850cb6162437880a30106020404a806d0d1e25cc27b80e3098e01ec29c808908a611bc236846912fa24c443d897f12ea01bc0e082770aae2af2071c03900862574038801d00da16fc0068513093a08c48a0912b0a9a1562051c039069a0d6c3758984810700e402180831301022600e8039008616fc0068539077612d4086897c810700e4021801d12f601fc4ae865905c610bc03881cb046243dc883913922821edc12787910f2a24c41ff929d0b8a0224303829310f60a740cf407f803a02dc01c801d0b7e16e403f82d701462b9a03fc039008600744bd800d0016001c6a2858b00e2020404a834d07020e0c1b7836b035624c4557877b10ce0b5c4c286f112f6162c0dd803900da16fc0e585b90ca62b9c989860112fe175412488fd05621b441338947060637da038c039008600744bd808100da16fc00680070016072c2dc807f058e257416b83d5010602dc071808505ea10bc29c83bb15ce0b444be851b072e0e041b58e0f039224c405d8be3049e036c2678237031a3f3491e8917117e01c451b40b785ae16fc2dc86b506da19c4051c2f705a10216003800b01460312041c03900da002c2de8083010a153420840a386d6154a042c039008601fc163895d05ae0074040806d0b7e16e42638ae705ee146c168836d01c5020e01c804300fe0b1c4ae82d7003a020403685bf001a16e424e8083098e144c5734083801a16fc250808100da001c00585bd014501fe00e808100da16fc0068007001616f403f808309420214051c40d13c611d403d81010909021600e800d0b7e01fc041849d0072010c4bd808100da001c00585b9098e39e42898e4d15ce04440ea40838102007401c804312f600342de841b00da16fc2dc835d0106158403d407f8072007403685bf001a12d42a784a0803b00e4021801d1262020403685b915c601ec03f847b08f2038406a85de80ff01fc04080070016278a03fc06d15c601ec2298039008600744988801130a1bc40408095001a001c00584c7019611bc236846909ae153c4b9887b12fe25d46a2897d038209dc2ab859100fe227c0378abd0a06260417b846280df25d40e5806f04f2245a03fc1c10a0a00dc2cf8a6f0b61007600e82d7003a020400382430016183c062810f00fe0e0c1c08039008600342878e4d0a1a2604177850912f235140dd839f130a0d7c37880bb0d5201b42de81cb09c602dc2a6840f12fa021462e8555117e245c157813d01f21fec1bf407f8a1a01b406581b505a1007612180810072010c036801d113e143c051810f036601ec1ba807e821f01b4354807a814700e4021895d058e028a086c03901ee093c92d8531232103de1279246803b00e4021895d00da0034003800b003a04341638d450d6a081c03fc03900862614121808100da01fc2a7897d1c161a0c300897708da25fa03fc007001616f41bb844308ea02fa00ec4c30072072c05190d7221243a407b82930f52171c3f6910500fe007487f40f7839643a4150905a8147093c051401d8b7e003400e40a3839643cc8708e1b0e1e006c83140818072010c0068007001606c49b8810f1c9a3514040895d021a096c498834f04a6093440e408185ae020403680a3019603dc1d3410f8146130c0a18081085e00e403685870616043c0fc82c702aa116c22080e904b631da051c143010200e42df800d014609cc24e8e090481043e01c830b06f9028e0f681b126e2050c01c804300da020c2a6807b07e610842bf80a30536038c22d809d099e26dc474814106f9027601c809c81c70034003800b021e3932051c08126e201b40a1808300f60fcc21083d50afe) (ReplayFast.packedGroup 6 0x5842cb85af05c902b605686e905c9037601b85bf001a001c2dc850902f902b601c81cb228243dc7c8830d044e245a051c0ad068a00e4051806d0b7e0694367404d809a26fa069c037000e16e41e681cb128a14d485582a12369033605d82cb069d00ce0038037001603140e5894501ba062401940bb928624fc32b892e81730a844a240ad80da00e4369403380663fa2051c0a300da1a82051c03900da1b3a042c173129e05cc2b4862f1365010e01c830d24b900ee4a88947129e24b418a895b12b205cc1a8855f024500de036803b0b720b5c2df803701961a3c01c8ae6807701b401b80cb0b7e16e401d868f0ced00ee01b806d019600e401d80b90a2e1b9c172403b806e01b43478043007601b401b80cb000e02b405c873b01460fbc04240b9806e11ac4c340ad806e11ac03680ad00f60fbc01b40ad808625b401d803708d601b4065801d027200e41c3889d00f6144439d8965010a0ce42f48971015a257405c89690472054464d88bd01f20ca40bf40b98d36120492940ad803a00e42df815d029e1cf430440858396441c87b81fd1de901be1b98616808700dc235806d00f601b401b80cb00de23ec2ec808505ca185c4b8803b12da1464021889d067206dc05580b910f224bc13485d712d61804233814c810b11ac01c806d01ea010c374406f807600dc235806d019600e403785e900f6021430b873b00da001c051c349013b0b1c1ae408585ca196c2ec890e80df00ec01b846b00da032c01c868f00f6146419c861705ca1964374890b0087072c1c18385008500ee01b806d019600e42df85b9007626fc34786770dcd010e1f78212807701b401b80cb0dae00ec34782e4807701b401b80cb0086241401d85bf0b721b5c33d846b00de0a64026406f936e007401c800d0016072c0b4873d0e6e254419d833f124226f40e7869523b9010e01d806d006e032c36b80430bb20b9421c804d936e16fc2dc86d70cf6259c01c804d12f61a6c90a82c7228101364db85830b7e16e436b867b12ce0d6c00e81390072053c1b984ad11d2441c0d38939049e1dc2021c46b003a00e4036800d0016072c0b4873700e20e3410983ef00f500ee2df806d006e032c2dc86d70cf6259c235868f00f60b9428c8511114e26bc01d88c901f220d484e403b803a055c0a8897b06e61fdc4744037806e00ec17f81331c7e00da01dc4db072200de01b846f00da16e403d8b01050100de01b803b0b72001c21380390b7e01449e0838507aa010c375867a808700dc01d800700a24f041c28039071a0c641ea828904c610ac02684270dd2010c15c806e8087001c028800d0016010c04280a30792001c028808506420c9432a899313162634300875680870c84497895f113a25744b8887912d611941738351064a180498740378076109c01c85bf000e16e41c182f705e601c417c86770dd20b940938477008601440378037010a3d64186895c806f028c04e895f113a00dc43c409d864202b4453886b115a227c134809c815b0e7401b82691316263c4b9809d864a0332037c00700a225144a4889b10ee00dc04240438076010c21382f705e600e41c180710b7216fc33b86e905ca0be41c981cb042203b4055837320ce450487b82a10139010e17b81288077010c01d80d3084e16e403785e105ee0404168836b0d5101be01d80d3003a16e4037409d861a251a021c03b0102034c2dc801d001a010c3af806f835a11f41684043884e034c01d82d70b7200e403685bf0a921584263403b884e034c03780ab06e606bc056846f012a001c02a85b90796007409c80390396178407180bb013a040401d835d0ae6197c16482e109f637c488a914121ee132c162830d03fa23fc47b88d507a209143e680430b26148c25292c080772414453803b1315040603685bf001a159a05dc3731dd23b9c05d857281c701b42df85b90cf61a1c07a40bb9dce007409c80851dea23ec497896711ba134c175824b0eaa0972037c0d3000e0154213842f007216fc00585b90be217842ef80e301760dcc121880100de3bdc33d851f1de20c3420e8ef481c711b400e803900da16fc0e585b9035a1bac03d867b0d16021402089c881a71adc23680070b72109c1e5844e817b16fc2dc867b0ba60dca05ac1d11af5028e4998899006e21d204ec831113902164d8882a810301c44e2404d839609ec02682f7042501be05c801d001a01bc3af407180720e0c1c5831880df00e405c84ac809f00e41869116803b00e40368007010200740808085048601bc21780ad0b0e0b1c051804f0986055422d81c9088a03a428782d700a221e44af889d006e01c2027c0a3020200742c382c70102021403780ad017210bc121803900da16fc00680070b720f2c22d8155099e02741dd849d098e145402787f306e5028e080801d0b0e0b1c042808100de02e42178243007201b42df83cf01962bc422d81c90d1e14645da80a2809f001c02780710be2007401c806d0a221cec2f7809d0a9a120448388a9006a221a038c01d00720c2c658406f810a0074040803900da001c00585b900fe01bc13f847702560e041c1836b017a11ec03d8071016a17841f0819b0e7604fc22d40b5810a040400e808100da03542b1802701b6161c0c682c706e622f444e896d11ba1424194813b016a2592037c039003a19b404280e3000e))))) (q (q (q (ReplayFast.packedGroup 6 0x25e4168c431a59020e1648b9680e3001c3be40478d0a011c124404fa2e6013c333807100d902060038a4280f32a3c6428d4900f101fe0098d5a80f3083c54083eb08c211d402b40718816338c0908cd280df0abc5b3404fa2ae013c036d1790b8645d2027d173009e45ec25d83ab175e0ea2027d1730c3e013c8b284bb190a05c48388eff19ba1f0c86d92fb00d7047c4ec404fa2e601142738623094612ec77f907122f20a9411887a121b5011e33b836f041a0b42021c0071ca100e61f48256806f093442440358976334c1d48413079e1f0200ec1f30f0e1cac3a8803f191a2ef2006c5150a220142005c625085a12ec25985e504be33e2003c0070016003400e847108ea01442d48526803b2a04005c00d0b7201bc70b806f008e003406a800b08f2028a005c035127a00dc00e81390072001c005807910ea02fc0db86eb11b2025c42d8825128500d601a800d0016090c01b8007017e038403f8083008e01b201ac243001a00dc01c8043008e013c040806b00e2030404e8479006a025c0fe89ff241e0c3404d409d808e00dc04e80a3012e01e40db40a3801a16e423d82870bb60bdc9e0409d801a16e42ef847b0be100d60068037001616f423c8471012e10340db8079006901c6027822480d7003401b80070b723252027c043008e00dc121800d0072094c1a7806f10b6174c37386eb07060e141b793c100e20dca023c00d0b524cbc1cb83d280870034021803707c600341f685a9007216e42ef85db03ee027423a804700da0394373806b15ea1abc05e834f04a6013a04ec00d07da16e42ef81f70bb600dc1f182430b5200e40038051023a027442d825302f21b9c375806b0d0a0e0413580d91999027601b82430072027404b819113fe026c2c0930b061a483a04dc03712ee026c43d409d80720d3c8159055058e021618692b2810300e47638f211eaa0d5c7784035806a21c2036c00b006e16f40068475081a16e423c81cb0bbe176c0fb828705ee084c07080e504b6216c3578399009e413480d822f2081013e01c825b073201b40e58081016a190c29b86cf0c820d5402784f9211102060e591cd09f2480a01ac037006a24dc47b888f1e5e10d479d4035806e026c4518901006a09347904079801a001c1c1838515364f02038c661042d01be506800c809f00e40e590992346483c026c01b054201261868c36808711cc540403b85920b1c890400d801a01b404c400d801a00ec006806d030601ea01dc06d0067144c03d400d814601b42dc8033001a0aec1b6808105ae0b441c582f305e21cc403d803b03f6021201dc4f30b7e192c32985b9008607ec01d40438072072c84d90d121160c344c0889f11fa07f433c403b80da0d54056818f0076001c50c403b808600ec01c8b47061a3d5a021c03903960c348ed403b80720c34909400d8066028c00e803900da16fc2dc800d0a3e054403d803b0c96010c33b8ac709c6130c042835521a216cc3c490be808700ec0368033001a01ec00e81510b3a028c01c85e9008608cc1aa8078808716fc3258037000e16e41e682e50b2e144405480f901a604444bd89bb137a254431780428077028c0e580410386030a006c0a3003a00e403685bf001a002c0e5803b0082192403d851100921cf40b4404999ee1c7a01dc03300760dc405185bf006e007401c806d001a001c0e585b900f601bc2f480dd00920f3425082e5029e013402786170a2202749c580b900f101be01c85bf0b721bac339403b814616fc019806d0b7200ec03d806f009313cc2df864b006e00e4036800d000e16e42f480dd079a1284172859724f202a40278049137626f44df88c912a226dc3178bfa807700cc05185bf00da16e403d803b00df19dc563853c807700740a78037007216fc0068007039616e42f480dd079a1284172804d009e185c288938b00760a8403c404f806e001c2dc83cd0b7e192c054845901a500ce051801d007201b42df800d001616e4027816302d612b4038833d0e3e0c64325836906c619cc019807b01ba01ba019c037000e002c06280bb0066033416481bd0182094c4e7404f809e08cc0b840ad8ade227a03cc5bf0b7219cc0e58649008200e403c883512da25bc4ae8971128a18bc34b90d080f316fc32480392136427c1868700809f028c2df81cb0b7202b4027807906e619dc07182e501ea419c7c890f7060a0064080c2a1186d038e2dc85bf0cee007401c800d001616bc0b086eb07022a0a03cc01d0b7e003400585b901020b5c0b0867101c62a0a027c0a3015a00742dc85bf001a002c027808105ae0f540b08671030a0dbc11f807905e61782027c0a3015a007400380370b720f3403685bf001a002c0e583730cee013c0b080710b5e0b9403d911520ce43dc28882a11a2a3332027c5b90b7e19dc1b980a3015a00740038037079a00e40e58157030a03d411f86eb07060abc3258101009e1472080c037039614d46668c5717d103e601b80070b720f340e584c481eb16e42df867706e6001c01b83cd014600e403682e500f644548a08511061a152c4b983af12f502b601c806d0b7e0034324849d015a4afc2a440ad803a16fc006800b0b7202b404082d702c219c460b80e386de0e2c16840ad803a00e42df85b906e619dc0718c1702ae0e041a380ac81c716e42df86770396010400e800d0016) (ReplayFast.packedGroup 6 0x3dec06381af002a3aaa0d8c11d034a01d42f2813d0362006c38787a9061631420d8c0611f063dfc193824f0e2a0ff410c4075823a069403a801900c2179409e80c700321c3c3cb8bd31606492a0d6c2a11445031e3df81ac80eb069408e80190e1e1e5c11392cd0bca018438983270e0e1cbc3bf8075036a06c40fe82a103c101d65408c8507d6007c2098075018e01460298051042231f20d8c13d036106d63c790cb022243320d9c5e5027906c611392cd1ea506b62a086250b56002c66e41a58bca06b409e81a51ed60b245c18f64834b17940d68019027a06920d7ca81001632120d6c5e5027a06646a681a98b8a3f52005c41f0ae215040d48009001506ae2e290ba83530fec51541a78b8a3d920d2c70f0f2e2f4c58b9052806f3f6c01b925481b3179406c419f802a066e2e28eb48253173409d411d823a04a42f285cb05820362094c11d0252005400d80190c463aaa094c11d03360b042f2812902e6067c3c79050833f1794094824d0b8e15f47ec419b8b960472050c5e5088e2c4c01180a1026a0f1a0ccc01902fd065e2128377055100e601c8b908313171c2e2922a823b04740c4818d803205ea0c4c173018505fe1138a1c82f717147df4171943a074c0bb411d8b8e17145ca922a81b32e442128dab014a02ca062c05d13b9030e2e292288183171481a40bf8b8a411a05ec17b081502ee1d4822b093102e6376838106d227c205bc1fd191e2f62017cd8d01b22e3200ec01d0b96172402780bb005e066405b916122ba45548ac80b922c502de2e585c9016e46648c8916f230614ac219824f07f230c40b887d0816f172c05b80bd2326460429584cd0fc6047205ec18d099a030c8c240b78b960622017c04f003a172401780c122c100be027801d0b9202fc05b804f003a172405d80bf005e02f402785c5031a13348bf402f809e007401785cb22d102ee00e85cb0b92013c05d80c502fe46448b7907b0866006c2e39195032e338a0bfc04f003a17242e580bb018a05fc8ae915520da10cc00d8a2721ad05fe027801d0b92172c05d80c502fe464c83b82c900362eca0bfc04f0b96066c219824f0b8e05fc67183cf05922bc20cdd16b049e115c95640c5a286454c8a89145229a030e16480c28177172405f80b70b9202fc06285c90b9602fc23f80ba817f02fc8a84199a2a645448a491450172453208ed07d023a41ba0c2cb5114fa4b5204ec2cb17f9007600e809c81c7186c07a8aa30d46070c32440cd849e17b200ec04f003a06140718185030617148b480cd230d06168a6914b049e36846549003085e10cc0c2418f8046045a0c6c24f086605cc0ec82d4831345ac837801b02e506168a280230e49060e31183db012505fe8cb9079231e006c5d4417d89761d820bcc6210d0a12ec0e38c0516ce0abc0a682f10ce505ce38189e902e3499c0e98e1e82c70a8414841618e2629aa066c433049e03343c892cd03ba1c0a003c0071b95057600384ae82af001c0dc4151800e1cfa0a7c0071741053600381988287001c4194141800e39ca09fc007192d04f60038c488277001c5b44133800e4a12095c00714a504a6003853e8223001c526400f800e003a07ac0070b8103961278433019b0ffc155401d803a02760629142803b007405b9150803b00740668111009e04a404e80e501e9049e00c80f980363dc2072c0e5099a28f2072c0f90a56075c0728c850946120c3d48d6c81cb049c9628d6c813b45c416484cd01ca3c1464284a3013a41f2094c623025203e476782a11ada1ea43f68a7709a23b8a094c0e51e09049e77e84cd14ed048e6428501150104862668cba823b02e483b4111819a038c06e84bb190a03e476782c9021f006c6dc40f983fa03d62e28a2520e903960fe8a2520f9033600e80cd22a5035668d8e5d1802336a05cc43304c1007606a801d016f17148c5401d81aa013c00e80b901ca2a0420985c5230e45a483a8433016d03962e28f01230e45a40fe8433049e133416a40b98c4602e2071c5c7147502e62e290751e02461c00d81fd0171007600e80dd8b8a45fa00ec04f003a02ea06cc51f09864a4a05dc5c70b8a41d48b49189230e006c25d8433049e289c6428a8b1e0236340fe8766803b188c2e385c520ea462405d90df1e02094400e40d5a2a202fc02740d383ae2ff2066c2c9061a2dec127914c803b07f400e40c3849e030a062c5c522b5030e0fa84330c161e0a060c02f22b502fe017914a817b00bc8c340bba2b60b3c86f406989a201a205ac7e50e8a3652036c677005b2eb4174802c80d30ef4034404f80da02d41c7820f009d02d677f80b520e2004c8ab917701731b6c70f40b583ee45d405a804f809e17241c781e5033a1a1463185e0816b170c8bc40ad899e0b1c16640a98b9a0f740108b588147133c1638a98813717340028b588127001c2e4861b0d0a29345c985e107060bcc17c867318120664375404f8126026c027915722f6025c3119164813b0a8454c409ba28e024c027917b190a188c251916516821fbc389801b20e1024e8bd8093071d025e630809681273bfc04d917901264594838832b009d024e8ab804f008a045c251802321b6024c12690088137455c027809b03ee302c3c387c50fda025c8b28045094638dc86d409ba2ae013c0f382971ada1e8c93a809722ca0f6c02285cb1a0d)) (q (ReplayFast.packedGroup 6 0x26c01c80b9003a03c406540b9861602e412786150b8e006c85a40cb81962a046428571098216a41e0842c80eb03340b8803900ea2dfc078801d02ba039a03ac0cd02e200e416480f700ea007454e80f10eda07f479b407580ea2f4a07bc2c9019a05c4002809b007232141f584bb097a48f4294810d01b63f12073d24716764482066c03902e2058430e80f701ce03342e481110d0a024c1e783e501c6130c60d83b707421f0c5b98c05253a0a5c0a68deb0521033601c8f3f019a491a073c03902e205840af82a101cd03de01c817102c232141f584a3097a072c0728005013600e407b857d1f92036c29441cb82be0b245a082a10fce42cc933925e82c3062c0cd40d980be058205dc0bb18c60672065c1cb01b207f43b682c70195072e2e390b4839307640ef92a8838b07f400a859a838300540fe859b0bda093c8934171813605c402f8161037217140e0801b1db1070676c82a116563bba0dcc1fd002a1c3c3bf87870f2e1ea40f881f30372076c146821a837b006c0c78ed48377133c65d41b9906e0782007c023001d06d616387031656499c0d8c1d703e50556219824f02a906a6113870f17fa1dfc2be81eb03c1069e12181910625066e2e2921882e300e400e8135007209d400e4161803e003a072c3eb0205035e06e81708163006400d8f7a8137026c058801b01ad02c606e809b813605c401c80b10e0617140b085c901ca41320b0c70f0f0e034c0cd8a8108260584829409b82e20304311870f0f0e026a0cdcecb03fa387c82941998b8a42920bdc43302c229f41764179800a045c853415f892a35b20aec5c902f1056e82185c3207d034e38192670592034c605413583ba077c67941278b8a3d0207cd13d0b8644ca03ac01500e903760ee81d9260103662e38f3c8197171c88f40c995021f6c64240c38b8648c205dc5c9183102e62e39244816f17142e3904e8167008400740b18b8a40fa04dc5c51d8a0c8c82640758b8a3ce2005c6250a82179400485ab0016104201cc03900ea18942a085e502ba128424f8509040901d604d80b100ea0f9c5c840b181b2026e04d80391f4202c47868011238a093c59b90ee816302c404d80391f4206ec8a491c5049e050c5648a97002e2cda058c0390136471405890170bca04f48778407239102c601c809b202e3e848d68039013609343118f0d002203241109149163e104c1c491c2807300e415b80390a8e28c458f80b108861794211839507ce04f41d481c30a260a0c2db8cf9179e1bb41c08369060100e605880610bca02cc01c809b01b902ce2a086250b56370c23080ba8163036404d80b314622c7c2a380b1017e026c059854714622c7c058819906b102ce01c80b301723d72059c039017203e2005c00b08460ea40658498816303c40ad409b813602962f280c4814302945c8409b816e026c0508a31085e02c4059801720b2133c1638155049e4222058c42f016202ce7d281271f1102c6217870f10321e5c26790f321e208b496640a1816e02cc7c98135016602dc050806101361794389815f099a030a050c09b016e02cc2f280a11ebe3e4c1268a31085e02c40dc40a18142026c58f8a3108d20eb422740a1816e02cc0508135802e41aa050c0b3016e400c12680a0818704f48a840a18e1e1e5c424914a813702dc04d80a12362093c875811d166d026e05b80c314622c7c234809b026a3e7204dc0b70136179480990190b860e9480e409b816e030c0d8824d146210bc03185470e1e1e5c42491af013605ea061c0b70166400c8a28f93018645345e082c9025245420bdc24d0c2a31ec0da4135880a0e52061c0110c463be205bc135146202dc21785e5018604f42e28fd51fa2093c05840c3885e179400c822710321c3c26684cf0f2e4b3409e9138816f02dc05089f902f6028400c89e9018505fe2e2910e826b04d405b80b3146a179409e806100321c4c2e2815f099a462a09ac0b70166028451e4127849e05fa05bc0b7024e04d4518842f0bca04f40d3824d016206a20bfc2c7099e055209ac12701663d7407cc0f9049a1c3c3cb8b231f29049e00c870f0f2e089c0bf92cd042902e600c80b8816f02cc0938b1f00c602dc00c8015026a026c1ca8265033504d60598127031a02de58f8063026a06f404d839504ca069c6338f8f016e3ab20dec9f9143a3d8a09acb1f0826018c2a38135013629d40b6822705b504d64fc817f13d240da093c12701723e1c6338f5c8173089c0bf89e92019026e58f8a31026a108c23485470bca311404d83a90b6e070c05c8cf8836b093439a40b3836a02cc23f81bb836a00e409c81bb034a03cc0a141bb80720c2c3878797162e473410d822d1f4906e609e8fa8836b03640da41b7998240620dac1b5007206dc7af80171fb906de6a681b5007206cc7d48017211906d601c870f0f2e2c5c5e1901a8007000c08b41b1823a188c0d241af9f4a005c84441a586ce3abc0098f7282bb05d466b411d9f3a005c84040b38bca04e4059407580ba179403a81c5081901d602e84c7038a12e201cc0750bca04e4059807500ba179409c8038816701742128dab082a02cc0ae80a716e900e62128dab082a02cc25c84dd007203b615a833501d900e6212805d097200e2063c797164501d60d280750362047403085e5027a06bc00d870f018e1ea46768fce835f) (q (ReplayFast.packedGroup 6 0xbbc78891a3058e05c45bd901b04860bb40d780db05e327dc61642efa1e6422400280090026047c66782210e064a7412187291036475425d8cd30752104c1e78a7f17f200f438e901a855f0bac01783b3055d0bb65e591a285d700bc8e290f3099e0bac7889089190a468c25182c702ba1da2175d0f302aa42220c2c4cf0a560612101c0132111055600981ba81f746ec8df407d802605ea017c20300de0bac017801d00fa026401a87970f522c5c40d91a480fb416459d907e805f0bac219820300de0eb407882ed000e1144017804104b60bbc1278c2117d20b1c5d58c2502aa10cc0bd810501f630fc03e8ab285df0104808819305dd0bb607882f120b241fc1638bab02ab0bb40aa42f1805e05ec0098f071dca3c4c16384e924bd0bbe1298c2085db130c6cf908e85d7080c23f806f233a43b41638bab1676497c8e0801d156a1e142a2929d21062e3459491be84db0044519420380de080c8dc919f0866093c87782c724be2bc43c383cf18dd080e101806f233a093c87684cf058e09b492f9267092e420a174c0172105080e172820285630ac478b42e5899e327a101d0e9040643c2171cca521050b8620c801717f10b1600982b985da29f45fc42b18026423a155cceb147107c6116830d15f228b20d1c4a3257d05d618782b0812716a41f3868b050101be155806f2346473401c91d9061a024c2128b91257e334c1e784a3238a068c60a91d70986186c0f840939f4a06bc162406f855601bc83f91a1012646a42f2814f027a2e540ba91a71f3636cc15c8253233e2e2c80840938c521a4c18680931f361094669919f1836130c26691a716d607c2049c5f9234101be155803900de474c1278039211e36cc16f8faa80df0aac186824f00720b8495882bb059247442e4861b0d0a039433980930dd60f941c08383038601ba170cbab049e0aac17182df05c10b8e6d9905885c32eac7c442df97224afc1f281c285570abc155803905c20b7c99b42e18072476c16fcbab05a50b6e2e191a085b30b1c4eb84cf024d0b56078854317190b4e64390f085a32e4495f83cf14a90b3e2e483eb15020394141868706650b16387822d14590b06217862a85731334159c01719750ac629792ec855f47342e191d4855731548d0409d855602740de82af002a08e2157c6231dbe006c1508b2b1de90aae069809c82cf059c29584a319e1027604e862305563c9204ec09d05570054154c1bd047301142518cd508261c4c52487d909860fd4217818680d30b2c034409d8c463b9c04e8ed281a708e406941bd81de06f43118f0d233e43bc155801305510aae07781bd21090aa607787cb238906f631181bd055207f400a80ef0b8a166c89242a981de0a8e2e291f8837b03bc1d68f1d05463bb41868357177206f476142a39e3a00347a4429f849e0a7a01bc03720a50a7e1648d731ad106961ee8021097a14a423a81a4853b0c3413f429b854235b214cc2c71ac90a2e5fb87d4851317148f7427f858e099213acba30cbe43fa134c5c52339099e2ec827481df139c0774211a212301c84f414d8b8a3d3a077ccdf01de008c10885cb0299064e13382a104d105360a681930e4909ee10f8aac829b008c0a642798db226d213bd1050b86440213ac1e714f21a24159409d80360272139c30b16f109c61868b7884df43b400690fc84bb09bc00980171d6d095e12e825684df3dfc0088eda84d73dd40088ed2834b03ac1c9828718fa18420cfc1a506ce067a134c2a52349099e83f82a32135098e1648263051d09965658263843e2f42130c2611d7e006c75d4261802a004c7ee425d8026005c75642579d9a00447b7424b9e4e00447dd4241847e3ae400b8ede847f00440098f8284773b94009905884730b240ec81df1526302a11bcf07002641fa119d08b045f170c843422b85922f42113cfeb0b863f9a112c7870f2e2d9210cd0c30b86432a10bca2315fe302a0bbca1d184605da10ac1e70f9e07a2109c5e701e903be66f85cb09ce0f6c07781ed01aa33541e28473032508462d084e10691081e2e39130840b1ea43cb830d15bd0276150809c83f7171487441f9896608120f8c5c904e107be30d841681df0f5c07741ed8b5210120f0c5cd05a507561c6826e81ab172c06a41d1883e0eaa0e7c5770735072e2a184c88393108c1d5400d839a00320e0c61d182103be27385cb01de070406a40ef84a203ba0e0c3db16ae33520c9c5cb01aa0ec466483930d2105e62e2920882e7171484b40ef8e4a12ec077844c82e3064c21a831c82c313440aec8611532121c07d87b8829b111464a40f7800a03da093c7c324ea4bec16f410d8946283a070c1331da903363e181d7152102e609a82748137089c67940998f8a49dc06640758fda38ca006c00d002a006c00c8171013601d416381c880eb00147b78ecd01b632141f583c10a510036006807502e2001404d8039017209d400e80f103821c4c09387c70fb22a0464283eb019a104c2b88bf9085e2cc459b859b048607dc16c805501c2026205cc00d0b8a06ec0b9912e801b05c4002809b031602e400c801b002a06f40068f7681ef0f044f940b982e202e459587cb054205e205cc18b0171003606d8c8507d600344f940e787d6329a066c43303de29f41da40cb8d0a0f3c1f287d70986038a05cc173222101d603a8171000a) (ReplayFast.packedGroup 6 0xb241158097043e0a3c7f24241848205dc7f643599fc2098c855423f86d209740d2836703660d64008823f1eee025c7bd4367802632bc3878787044a085c0d9913886cb004c19ec70f044a0cf4387822502ee170c826433d82ee414212ec073067a004c0088f791eee0d1c12e43598e1e32bc1129062867b1c3c6578225226e170c3878225195e44ba184c5c32175080e10190a884af170c85842038b864292100c01300223e042e18f7c832f08043878caf040a170c89f407380e6065c101825684f31c3c6578083044a44e212bc2570026004412e8f7d1ef236840c78f5a84af03bc3878caf044a447411c8358832f095c039413f888e065c09f426d87b6040a12fc43704d9095e12f825702ee063c7b6833d1ecd097e008812684af004c12b414f8976334c0e78c0480e701cc1b440cb8b92032c081407383e601cc00980111eee3dec04b824104ba0d1c7bc85c9029d07ce30e84bb0766334c1d4800b08e236bc21686cb08161684324868509dd01ce0f98072848b1aec5e7816483e71c3c041822503e633840d9919083e71c3c1128caf0bca18748978365163e108c20980630a8e000439685e5045a0aac03b830502da1aec0b2825f04f22f3a039c629195e1c3c1128f8f0e1e08943cb878700021cb438988170fb232bc897822d055621240398309060e0914349911103e60d9c88e436b839e1dca1b4c1270026004412bcf85053a095a15ec39503862842093ccaf0e1e0814112913a80eb0b1c267812700ea0cda100ccaf0e1e081489a41f3857a08040f943678832212c03b8431261e17f43798cd90cd50d96040836504ba0a7c11f43658e1e020c1128fda86c70b1c26783b9066d0d863878caf040a445a1afc4ff0cf90d6e16392b286b332bc893433182a61c1c186929d24e62b7a10dc52b061a086c67a8afb0f2e1e543f6884f091229dc34e855d09ea17d419887590d910d56295830d052633d43d487a524ee49cc426867d07f22aac34e8455048a4e221a8c1a103c9030e0619228869f17944ee4265861609921a6d23f0b8648ea19cc33924310b368b685c322d1033606682cc86933d042e18f44868f026411243458faa0c3c35e433f802206ea19ec30d177d007e10783eb003e2a7a19dc22d0cd10ce62e1921c866f1e1c3d48c2e863b170c88f42f784c648e2037c5c900dd00865a4802084870c7459641b785ee090a05bc0b7036d0c06180933883c3016458e41618596058208ec18d0239065e06781e08143065c050409d839a02720e4c4b703910cd60e880232035074619382ed03a2087601191a2840717941d241d1805e08740e880390046080c8de41d183a20baa101c623040608e2195cbf30fde2b6a091c52b024509f601191d483a3188c1018b2e817b187c25d80bd01ea07440e4827d0892145c6714327805e03bc10e4323804643ca190c5c50b8e431218ec5c7063903b60768821056903162da80c4863b17147a641db8f2e1ea414981db04350c6e18683198e1e14ec3d4869e862f12ec95f41cb884a150c0e583bf07be18aa18ac01b002a3b52101c023040502860048dab084a0284207431380464222181c0151dc10c062e385c524ad0be601791b085ef006400d8f7885eb199c1e142138c3e084a179c401074609f2177c01b002a3b5a176c02323890bae01191d8847708ec8db42e395820fda158c29325821ea4251927719e10aa63d187a924ea01d2080c01b02010a2e2e28fd6850f171c91b426f805e0872130c11f0e9909562e290c8847717149174237823e2b5a110c5c52499087601191b0837b17dc5de40c98b8e1714898406f8b521a1c1f3828080470324077802f00de404c011919b007246ac21b845104aa096c0de914501e20ecc0208365184101be06480ef005e466c0378007228a06f60778b3b21d506965c585e5032e002a064c06f0c4600bc0d291ab0192404c6d091ae819300bc0d291ab235a01bc0648c8507d645148cd80d921d603dc08e87ca834b00bc01180392335055e1ed80450666144c1d8406f80de06940ab81bd1d7e368478741bd837a08e400982611b42421a075d279075501be0d28157004600bc1ed806f043a00e407584910442007210ec237202209cc8a1406f80de467407587cb04dd01be01c8a3117224044783842f00de3e6a0d2c18f02af00bc028919b0f9643aa011c02f004603bc8db80ef05d505265f58c05038e1b4a011c02f0046055c0a482b1033e01440de821d09460ea46bc8beb0edd055e3119081236e46b4295830d043a128c25391b3075643ac2098be507ee0a2c8da414982920aa40114149805e0bb48db4023805e008c0758149034a00840ab41a5833e109466a805082af29b408e414982922d2417591b682930ac411b8bab047503ae8d590830c46004c7854051a102004c784402380460522010c021019e0f740ab83a9074e01440d280eb06660a1c28a8610855f109466a4149855e0c340a442afa04246a41578bc0804700bc01191ab23824674311830d049e0b8c78542eba3362eac8754023805e0bac176802316890bb65d4919a85d746dc0118b45236d080e1018f1085d310a421e42afa3520b1c87c427987ce1724343828284870ba47cf414984e2052430a41af80c62c7c2a38a8682e30c3413c406f84a609b2017c06f005e46f417582af001203c400e90f30616)))) (q (q (ReplayFast.packedGroup 6 0x9440c980411841031e0e6801d026a031a084c0c5015632140728a6d094603245c791f9164e47b2063c0c722ba042453340c784e6094c38780c722b50426114920281b7036c02c800705e2075412c838113e9041678f85c31e4503e62e1902c81db47cc5d3921281cf03bc0ab40e18b8e171490240c58b8a478a061d10113da47e2055c5c52405029e0e6801b0695020606d80590a620c440404097806e0baa047c03704f9022e0708fe08103022c0b6814702de1d8c10f87d505c5019631a8637054d00ee02e84251722012c047403780ca00ec16f803680eb0ba40e14071819e01c4022863d076101ae20f82bc8077019401d807500d6063c7f1826d04c642da035c065006e034401d8075214201ac8578097216e044405385e680eb00ec032807504da274c0c78d65049a093c7f44075806e00ec0358075214e093c14c905c80eb01940688075012e020405383472199029e03280ab03ee02ea040c09700ce019404090d3029207bc2518297014641a2040c0650c5207341aa8ad5043501d61a390bc80d7042401b403b80760194027c0ef008a0f6c66a84bd16de13b42d28186807700ec053804f0102487c164803700ca083490b921f221613c416b8c4126a2134411b8f28809f029c01d804f006e025c62091191e6e01ac3a88336809f020401d80a7248201d4890403b814e020403283b301e2013c01d82648103029c0408065047e3ca40098b63243502ae03286850b9202ac06183cf175a0a02040c065006e02ec0fb80d10c36020408183cf0bce030e34285c90c361b9405587170ce502ee05d81e481571b9412440a7818a02ac01b806505d2029c061827900263cbc14f8f3281870194068838505d21864053861d0b921a1408180e30dca06741e784c30ce607dc15d82f50186039c5b187031e5e0b7488840e78026057477440c5806e031405540d1841a06841a881e904120ab2062c06505d20d1c0538109018a09e40098f43012e3d4a062c34700ca032c0818013079e3d0c16c8ef081873cac50b9224814f03441078a8f190a0fac63980a68157030c04380ab006e030c03280c500ca0ba4073903b05ee070c0a440e7839a081419887ed0026041479540c58c3e0ecc66984bb01e2073c1d4864908b6193c2ec829703ca087c67a40c3815600dc03285e701da031407380c3024d03b630f8cd3097605440e78e970751039e79a801306c1030e00980c28157039c04380aa81cf00dc05580c5841e039a055c0ab018a004c09340c5818a030c19840c59e9201d477b40c3839a081414e87ed020a3bb2055c0650c3e334c25d81cf075219242e78212814f19142f14057841e2a3c1f5801f05fa0bec2f18a2100ad020e174842501d901ce03783db06650196039803700ca020c2128cd5040501ce01b808302ee02940534065821601cc01b808300ba109495f812501d60d0c2d185750c564c0c048821f018a111c0f080ab04ba004c53382cd02ca0c14032824f018503162278145056901ce0418037014a01cc01b8083014f0eb402e8425257e03145c8815b024a03ac3e187c70f8a16ec1a185a30aea4a749738ce1066e18ac9818ae1089e029c02181971836130c07c826715cd065e16185c31515056e02e8425172204941e7834305820ed2039c083006e029401b8083024e01740098073012a10940e481cb02b501ce536807301bf037c95f417780ba109495f81c90396037c0adc2e9150203b206fc4b30396072421284c70c56117c06f84dc81070864041819702b605dc12b41978216020c12b834d031e0ce418e83630679042e100810985d20bd2041c2011882020c0848227049a0a64147410981060d94039824d05320a12041c201032e07e412e8083031e080a041c06700262fcc657821700022d8c04187ef06160c1c3a29137054a170c13f84a7065631fc08581090a4a148427d81810e32137a13fc18f244509760c78b2083f3065c13f81f900260a3c19b87c50fda38cc12e41f983f20db213fc347195e0d0489b41f9868e0eb41a481f904563bc20cbc19704333104100419781de065c10183470431065e0cb827f00260c245b182a516560d062e1912e8613004c5b19137058e0d04603830b0986367c8c7427f81de2c841a38366832f065c184830d04fe0a3a1b6ced90b863b720cbc36d0026065a1b6c3710b860db47ab43719e9e0db614e828486d3004c00b8eb286cf3d2c2e18f50811b023402583a6803f007c04343599daa00447bb434388023f0c075c0eb074d055e067815682ef0cf400981768683333c381853b04f71d1c394827a863b0c7488d433d9e7a170c79c4309a1a2170c864428fa0c2170c83242859dde170c779425d861242fa05ac4a7016a290212bc2572169085610a83431c9100de01b8241841e034454783eb190a10fc1a08645050908fe10780bb01a1021e10780d1151e0fac5408c85010e30ea029c20f01a20fac53c8a8d00a5041600b83550a560414244422b858e133c0ae4225841e0cba100c201006d085e61b8ad50a750806068843f151d00de01b82011d5a0a641278eb68403080400b8ecd0532093c76d4201995e1c3c1128ef083f332bc77483471de101ce76285c31d9100de01b8073031e080419e403786d2097411f80370017002c0fc8246806f06cc11580130e1e1e1c3cb8225042e00da115c3590482) (q (ReplayFast.packedGroup 6 0xd4070403d8b86478a000c5c323c601942e385c3095612a42518629002600043718ccf0e8e047c013807107520eac55683cf18ea1f5c01f803d09aa07dc0ca81e70b4e309c58740f581ea09aa0a8c36906b1033e01a80ce827f00d4094c00701f3170c84b40f58026005c7584035897632146698413020e03d426180350c3e12ec0778129006e0ecc1d480f1079e032c5d780f9027e4552094ccd3025210a417a40f98a6203e2094c035061a067c18c8326820f334c07a8ce30a160e5207ac0350d2612ec20583ab025203d207cc34516bd03d620580350d2612ec30f83ab0ad6338c2f380f50b9e1122049c199210100d604980f9213e34947938013006a032c16a83172412458c7dd822d14cd00d604980f901de47ac01a920e81f3041c07c413fa1ae08c483681bd1df5041e25d83a919a611c417a40bd80360054769409381de00dc049800d04dd024e0778037047605f405e8093097632147708145035a3d6205ec093006e12ec6428f16812700dc049908f21f205f468591dc8127009c25d814502fa024c66983a908260f3c3eb84c30816147c94d90b914524922049c61f097602f408385b50f8e024c1798cdc8253100405e4107806e1eac692817d020e04a45f9908e82534b9c0fe8c0b02a1041e01b8ee11eb20a6c78b40cf8b86001a019c5cb07b6011466a80cf0502108c019407b9f8601ea076cc4d23c50356182816902d605b40c88107051a098204ac0e1039a060a003d20b02a602048f38007019648140c780948123094c12f4007800e02048f3812901a9020604080571e450206003809123fa020406580a51f6e0cfc88240959b42012a048c0070016032c040c07d2135001e9098091009602548fe80ef23ce055c0658433000e3c8c162909a800f055c06580ef23ce001c8af870b062214c43ea876321364b2c0408fb6812b0254065812b2425025604a8091009611fc882813f23ce015c0378f2306660cfc1e78fb7034629a204ad211242644142688170812302548fe80ed0122032a076c0ef23ce10ec84d82b90026005c7918c411f6d025604a80571e46058458d80ed043e079401d815a82c3004c84d415382a648120abc00b01230724909920502c23edc02e84250396457c18881570a76087c1148091234a29843ce4161a40a484c84d8017045a0c3429d415b9f6e08b49024157a136004c00b8f2314da3eda0a9c5c523490446114863e8197054c041c1571e36020c088826d23be4cec0b74083a3ea47bc134808323da055c78d81cd2676032c0c7812123bd055e0ab91ef0b8a31048ce4157851209048ce4083810647ba07fc1610596133c3b48bfd01fe300a0a9d1f30b8647ba0a7c20f1b75032e025919d00021b8c0a9874723e2424c58d821f155a43f2041c2690106032c0ab814f23e9055e2e2919d01de477c06585c323e6187c25d8cd3039e43f426c865c8197055c06590930036004c8ce8c411e35032e04190fd0e261f1c07791df09760ea41e78379019647d20abc08301f303bc0f9407384da01ca05bc6850b9219dc1b78248813313c49df40838b8647ca038c02f233501a6268816480973f7c0ab8ec10026012c8128069204639dc15c40699fbe055c76080130096409404c8239204d012e07c804b200a01c48188099204e40a40ab80b7094612fc3c087e924e605dc04180711fbe012c8029031013201a481340b780e23f7c02590052062026481392bf00d305d47b0404b82b602dc03890312052171419a81571d8201a4817861b0d0a02ec08181ef00960dac098870d032d01a603481571d82408c04c902700e240c40578425032f07c47b0406982b602dc03890310132409c8158fdf00423b04136902f00d23fd20bbc0712062018c02e900506763d82038c1b3205e0264813807100ba3d840ab8ec100220484001902280e301c41a78f6080e317940cb813d0bca05dc03880d4832f00440ab8ec082ef408c04c9027024204f48174157810e055a0b7c0cb0bcd035606780d482cf136416581bc816f02dc01b902c82cb0b2c3a5415d80220cc20abc1bf0669026604c903102ba03c48028fdf061e040419a83310026055c197415d876603e607c902882af083c760409981de057400480990bca15046e1844f263d02660ab90252056057407881571fbe40140779023013200d43d4881b205905760ab815d205a40ac0779023097600d4123902482bb055c0adc5c32051055e01b800d0669053617d82ff03cd002e052800a807300dc01c4149a3f22a948ad4147806e0b1c19a81b10521025e04b8623029a025c0a48a29012e00dc0a3818302a3171492c414984aa025a06ac0d5076218641c981ed0d21051600d8144828f00dc1804145801a0c0a09ad15f0b86456a095c0db0409049e6739096821748bc00691ae8213029400585e5018e04f41d690ff1f160d74159905a81b749dc3f68166818f43ec02cc18f1fea016487e82af22063e2c82d82531b66440202cc6231dce03bc87f82390026416a007c0ab0c4617149018f1f002a003c02c818f2051016600a80ef23f209c490482b7047247ba007d15b001e09cc814400f81de0164079800e8157031405585c70b8a481478f910105d2040c00a82f5079e27f48fc40ab839a031c05581be818f036c16740ab821202ac062809514da114421d809504b6073412980c70256) (ReplayFast.packedGroup 6 0x1408b80550082011c01680ec808f008402a8017000a045c78c9091023e000423f82d706ba47a427882cb00d22b5c063814d26a10106000847f004203cc00b805500622c4425183a9079e01047909099008e059c90640478002008423f80f300622c44251806d038e2d9c0168a2e80830004010847f01e600c458884a307520f3c02a89d70f8e010417280ca8083005c02a80ad01ea1c4a018c0210002133c00b800900aa1f9c01892751e4249944f68a5f0195005e0048005022e0154000847f0042321425180470126133c58887e724ea005c03880f313da171421792031462499404140178002008464284a301262c443f787ab099e011c1f5805508fe03cc1998193008204e427985130a2a14245e48a99052631ac40582bf0d02052c0ac883d16aa31a4988855b065206043e480170ed1024e0238005022e0154050919a808f00146a94009800a045c02a8093013200248cd80571e31002602a8047000e0024049800108fe008426780a30196034454083eb190a015c21183332342064c02086cf0a121afc63640d180aa026402381048147026402a8047000e034400481230001026602a8047000e00040108099099e00c463f80f881330154023803d800e001408b803c808f001408b8055000211fc01080f1004e028c106935101ca424408f802d05ae0d7404c91e8805b000423f8005022e00b402340e580020084078802700120154267803114ee032c16880e48147024c05140f18126001408b805500e2002402a800101e204ac06540f1804201540028117041a007c78c8001015a039607a81ba8013024c02a91a90012038602b8f268013015407080210002001408b91eb099e00c463f800708fe03fc10880092429038602a909e8143001408b80550189024e002811700aa0314049830d1696015405080cb015a033e2e28fb2815b00041688020814300040108185012705e402ac0010142008404982d9000a045c16380ad02c6006c15085c50eda1ea40fb81fd0e92015479640ad806e028e002811704dd024e050800108fe008407982c7006e024c26780cf015a0edc96a87c30aaa4bec94e8115063e0464148829506a60b9c31d81d7064a04b46d281e28127001408b803701250286000847f004203cc0028117058e00dc1e783a90946033c050826f02c60662050c037000a045c1e780a100020ea425187a908fe03cc0678b91023a1c3a050c00108fe008407983a90946033c0028117058e00dc05090a12356058c00d82a10f5210243a48f29091e0152050c005022e028405140cf80420b1c0008005099e2c444f387e70fde10bc9bd92670f56046c0fa81a7028d028e1d384130752128c0008021006e0d7c06780a303760b940ef9088819f00dc840800d215902861d48005022e008416380370142031c5fe801b00a2047407b8334818f0a8413740a18002008411581ba80130aec03640018142000401b8009006a0382050c0fd0003002409f8009018e03bc000826f019e028401a810481a3170c78f4001801200d400380ef054a000401040cf806a03c409a400180020a9a064c0cf23c5031e00480f1018e039483640c780120c2c06380a7814e0c62063c30b01de00840638a670e1e08a43d48d9b015702ac90340c7803600d484b8abf000d02060ee8aca8013002404080c701fa062c8f040c781e6425401b8a968103031c004c081001203cc0d58a96810303f400490950192467a023c61b0b92011a004c037212a47ec8fc80090b860202004d1fb004203cc00491f901a204241a78b9124020f3c186810d00962794196843b1be6044c51f410da57e12fc21284e51722001400484c703861ccc0ac8b70821347e406880f300123ec410a807d002e08b4198853b24020c142f2861d163e28c42a38223170e04dc0e0824481a347ec065843305720b8406840fd806e039407e82ec820f004c1638c0704c22ee42cd84d5140e0d4c0ff859881fb00dc19340e5819200fc01a8021058e1db40fe81f70542006c0e682910f521d2402a824281930324151406d8b92062c30d868500d9032601082c70eda07f40fb82a100360a443d485c50e923d0402ac00507d632140868054818f17140c59222816f29b412040a18616053a03ec393071608f453d402180fa0084047c03504ed008603e8035006e008410390f0804301f401080f1006e007401a8c8704522afc67982a120c901f6047807d006e02da047c07d006e008488d912521e2418400682a1226a14ac18682b080fb00840659101011e01f400280fd220d023e87f802121fa4404884812b03f501f601080c721fa440c82d82cf00fa3b9a029c035000d0086010810700a6170c010810700a6001c2e2808e80a744bc89885c7004600dc880402180a60284010803721fe44240639101220e170c00380c91dce02bc21281f11f150326105801e8043014c05b90f1220244cc8929061054228a40af8eef0042443a05bc5c50645028601c810880a70324029810704ed014e0d9805301920394874818b21f643fc8808f8b014210942dd8c1b0986170c05b800680a7032407290e9000a019c0299109220207c477340e58806032601c81530b8a44bc064913520c2039477781fd061a387c9558c5082a700dc19140e1864208ca068c0131f62310478e40b7816e0342032c013199e1c0c13d8b1a807f))) (q (ReplayFast.packedGroup 6 0x4c66a8413003643fc0018045004a3c7417480010042012c5b680e9030e10bc1fa87d10fb24b84389802b13ca027a009c00b004600dc01280131e3900960058023006e00446208fb08027002c0118037003a0004010802500260ae421991fa804b009c01140118016008c01b91fb00ce090478e801100020084048804b031e05ec00e40018002006c2e6802501cd000601180b7001600040118037003603d4198802c8003002c0118001003601740528425257e2db407581ef017604c401d400180160074000802f00464afc5c8851109460f3c01b8a6923f2170c00384bf0f2500be01192bf006e44042e18075000d0006011803700023e2c773800b004600dc880801b03e200b60d980048003002c0118061006e03d401681bb1f623c7484a8aeb03e20aac8ac8001000900b60058023006e3c7c7d9833f23f1008e10e826f00460cd400d81830c4600f41918313025e2caa00dc01b003a00b40c78334805b006c016804f003900b601b8007003600742e180370c4601640168f1f024e481a016c00b006e47e200dc02f00ae006a013c00b006e425200dc00b005e00dc00d80271e3a004c84a4027806e009c7928f21015e3074010842501e9009e01b80110026427401b80af2132307401084251ee9006e0058037075a006c14b81e7004e425478e835d05ae13c487f8275183e08da00dc01b004f00dc09081bb220d006e0058037075a425478e91ff06ba43fc08f81648003151c000400f819a0eda004c00f0012032c04a809c801f003c06580098036171c00380b90b8a3ecc8ad8b4b060a0c3400485e50c3a151c034813d179e1aea00dc1730036171c1508007172a00b200bc1dd03be33d2007c017004e033c00e800f0096011c05e801d0b8a0484055400f8062171460684cd001e481a018c01b0082416a013c01d0016006438985c50f8e480c21980c2803b002c00e802700620c340198101214500ce18680db03b500c6018801d001a42b400d82a11656445a00ec01d04dd009e013803181da007600e803723c500760188037003a032a018c00b006e4784019803719ca455401a8419045a00dc036805f1e32004438382ab0e5e1f4c182807700620fda019c033006e3eb2019c00b006e478400e8037019600dc01990fa806b012c6d091e4806700dc67291552122016c1748c411e32004c673821723d20004037807a803b00fc01c83f1003a00dc0218f1922aa004c01b8331042e00cc18280a50069010e01c803700c6455201fc037212100e61f8801d006e073401c830b027236ec10b815100ba109495f803b011a2db411a879c80733c64030919b23c6170c003803f0012179401c403f96ba4242013c01d006e09bc2e28027061a010a013c48d03fa0d6c0bf401d804e012402a803f00da008400e91ab01360a848504049810e0cd40248a6d0335012619a89f9018a063450e80c0808700dc085403f9f7a011c794403d80a2067a012c3db0d0a009201ac547006900e60358124806b085401e403182da147c01e402d80920022012c283074d007e06e8b2e8017023c016800b003e024c01c803701de46dc5d582f8803f002c01b802f001600d403f808e801700b4012800b07e2007c19a8f9b234202840f880551e0d007e23f8111003e002401f85c5006100fe3d38052803f0c34053400b805a007c0058008803f0094016803502ae170c03e801f1f66057478f4025804a011c021803f0669010e016802500ca08940044025805a03bc0388025008501c606f802d805a01e407780c8805b01e404782c7010200b4038800d01de2ecc01a828680e300340778015003601c41ab90ac805b020401b807901de0cd4023802d01de00dc03c808f058e1c3c5d987a901062ca48404081811e0b1c01b807901de020438787a92746020c59486272101020e01b80ef0106003401a91b2810703bc01a9236810300dc077811c80f3023c03c8035006e00bc03fc2c700fe0034087809880ff0c340408bb280f300d40038083006a001c03f85c300f23c7a03fc035011e028c03f8037000e170c0458013006e425a045c5c3006e05ec901407f81160b1c056807f038a08bc056c1c503a2389c712908b058e004c5fe8bcb020d028e047802101960b1c01a80fb03fa171c3b690b48143032c0d28008811f028401b808e8143028405180ad006a0b4a056c00d0b8e00d4026913e81430284051c03f21d1028682c800d20d2022618680890631026601b90d10b8e423a049c0ef006a0622045c0070107171c16d400180020352038c001011501b600080d880d300040d740438002010a032c00115990156000814280a300040a04047800204ca01ec00102d1005e2e385c5000e00d48fc4009802e0016004800523d500ce01991ea806300e40a4402d862a0142014c037036d008601b80ca80134804884800900423eec620909f02aa3c9a010c029004246a2014c33f01c1008619f8f27099e00646508c84800b000c002803301950016000800501de4804059824b0471005e01a8028801348242e291a8800b427c00081410096188c793910902f20cd4032920e8003005c002811700aa000423f8021005a001c004835d008e00c41528bcd016a231a018c055005a04a2004c055005a001c000847f004203cc00485c90276032c01e84cf006231fc020c2e5213100f602a803d005b) (q (ReplayFast.packedGroup 4 0x400280071fda013482b40098002034c00140078002002c003800905de0c6c00080050016001c11040098002000c0058007001202c40da800b000a0004004800701620c6c896400d8006035c00040098002000c002800b000e002406e800d18ce44b2006c001003e000a004c0010016011c05f400780060004004800d000e011c311801d01ae1714008800100060b1c267800f079e2e4481f4011808e29b47fc40078002000c00285c501ae00440038f8d058e166c00c802900aa3db2008c0010006074c0eb81d91abe07ac5fe400d8006000400680030022007400982c705524e8a009c0010026005418d8000803302140014013800217147774011800202240018005012d0026000803300120004001800d800a05140dc81b51ded002600280010006002401980a9008e007406b90011fde08ac0da400980020024006830d164a077418c400d80020014003828a801300040028007054200241868f84801300040ef8318800f001c000800300320c6414681d717bd001e0018001003206a2002c003001a0002001c0090003000c0118001004200dc008801d000a44042678c9f2405001600580110036172400180230002008401b812b000a01bc2e180070d0a040c1f284eb01c5004600580730035000e009818f0016008c01b80111f62) (ReplayFast.packedGroup 1 0x1400081b90005001600680070012002c0028f58801b0c34006400b80060004069800b001b000400b831880170014003800b00da1eb2005c009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39766 : (runProg 6 (evenMask 217) (s39766,get4 s39766 0) p39766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h25 h50 h66 h74 h75 h83 h85 h89 h98 h111 h116 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s39766 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3741,(R Z7067 u75 75),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z997,Z4776,(R Z7617 u83 83),Z997⟩,⟨Z1905,Z5432,Z1905,Z1905⟩,⟨Z2796,Z6318,Z2796,Z2796⟩⟩,⟨⟨Z283,Z4018,(R Z7206 u74 74),Z283⟩,⟨(R u96 Z1238 96),Z4938,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2084,Z5681,Z2084,Z2084⟩,⟨(R Z3077 u52 52),Z6644,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z477,Z4282,(R (R (R Z7327 u75 75) u83 83) u118 118),Z477⟩,⟨(R u96 Z1457 96),Z5033,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z5951,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3317,(R Z6788 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z695,Z4542,(R Z7470 u119 119),Z695⟩,⟨(R u96 Z1643 96),Z5197,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),Z6138,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3500,(R Z6914 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3824,Z7094,(R u65 Z118 65)⟩,⟨(R u21 Z1096 21),Z4815,Z7775,(R u21 Z1096 21)⟩,⟨Z1954,Z5513,Z1954,Z1954⟩,⟨(R u113 Z2930 113),(R Z6386 u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4082,(R Z7257 u74 74),(R (R Z326 u3 3) u5 5)⟩,⟨(R u25 Z1315 25),Z4957,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R Z2135 u97 97),Z5728,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3132,Z6702,Z3132,Z3132⟩⟩,⟨⟨Z568,Z4346,(R Z7375 u75 75),Z568⟩,⟨(R (R Z1518 u85 85) u89 89),Z5062,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2300,Z5998,Z2300,Z2300⟩,⟨Z3338,(R (R Z6814 u83 83) u119 119),Z3338,Z3338⟩⟩,⟨⟨Z742,Z4618,(R (R Z7496 u83 83) u118 118),Z742⟩,⟨(R u98 Z1749 98),Z5231,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2477 112),(R Z6176 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3553,Z6952,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z173,Z3861,(R Z7148 u119 119),Z173⟩,⟨(R Z1147 u118 118),Z4897,Z7801,(R Z1147 u118 118)⟩,⟨Z2004,Z5560,Z2004,Z2004⟩,⟨Z2984,(R Z6438 u83 83),Z2984,Z2984⟩⟩,⟨⟨Z350,Z4150,(R Z7276 u74 74),Z350⟩,⟨(R u25 Z1364 25),Z4979,(R u25 Z1364 25),(R u25 Z1364 25)⟩,⟨(R Z2185 u74 74),Z5785,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3176,(R Z6735 u83 83),Z3176,Z3176⟩⟩,⟨⟨Z634,Z4414,(R Z7397 u75 75),Z634⟩,⟨(R u96 Z1556 96),Z5096,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2338,(R Z6038 u75 75),Z2338,Z2338⟩,⟨Z3397,(R Z6864 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4702,Z7545,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1800,Z5266,Z1800,Z1800⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R Z6226 u74 74),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,⟨Z3645,(R Z7005 u119 119),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3881,(R (R (R Z7183 u74 74) u75 75) u118 118),(R u65 Z233 65)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4921,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2045 48),Z5592,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3031,Z6596,Z3031,Z3031⟩⟩,⟨⟨Z386,Z4214,(R (R Z7303 u75 75) u119 119),Z386⟩,⟨(R u32 Z1419 32),Z5002,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2217,Z5849,Z2217,Z2217⟩,⟨Z3235,(R Z6763 u74 74),Z3235,Z3235⟩⟩,⟨⟨Z665,Z4478,(R Z7421 u83 83),Z665⟩,⟨(R u32 Z1582 32),Z5141,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2361 48),Z6090,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3445,(R Z6888 u83 83),Z3445,Z3445⟩⟩,⟨⟨(R Z904 u17 17),Z4751,(R Z7598 u83 83),(R Z904 u17 17)⟩,⟨(R u116 Z1852 116),Z5362,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R (R Z6274 u75 75) u118 118),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3680,(R Z7044 u74 74),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,Z7074,(R u65 Z28 65)⟩,⟨(R u116 Z1028 116),Z4783,(R (R Z7626 u83 83) u118 118),(R u116 Z1028 116)⟩,⟨(R Z1918 u97 97),Z5459,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2811 u53 53),(R Z6330 u118 118),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z293,Z4034,(R (R Z7211 u74 74) u119 119),Z293⟩,⟨(R u96 Z1245 96),Z4942,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5694,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3087 116),Z6652,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z483 u9 9),Z4298,(R (R Z7331 u75 75) u83 83),(R Z483 u9 9)⟩,⟨(R u25 (R u21 Z1477 21) 25),Z5042,(R u25 (R u21 Z1477 21) 25),(R u25 (R u21 Z1477 21) 25)⟩,⟨(R u112 Z2269 112),Z5958,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3322,Z6797,Z3322,Z3322⟩⟩,⟨⟨(R Z719 u74 74),Z4558,(R Z7480 u118 118),(R Z719 u74 74)⟩,⟨(R u96 Z1647 96),Z5211,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),(R Z6152 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3506,(R Z6918 u75 75),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z152,Z3828,(R (R Z7102 u83 83) u118 118),Z152⟩,⟨(R u21 Z1102 21),Z4838,(R (R Z7787 u118 118) u119 119),(R u21 Z1102 21)⟩,⟨(R u98 Z1963 98),Z5528,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2946,Z6394,Z2946,Z2946⟩⟩,⟨⟨Z334,Z4102,(R Z7262 u74 74),Z334⟩,⟨Z1333,Z4966,Z1333,Z1333⟩,⟨Z2152,Z5738,Z2152,Z2152⟩,⟨Z3141,Z6712,Z3141,Z3141⟩⟩,⟨⟨Z588,Z4362,(R Z7380 u75 75),Z588⟩,⟨(R u32 Z1522 32),Z5066,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2310,(R Z6012 u118 118),Z2310,Z2310⟩,⟨Z3352,Z6848,Z3352,Z3352⟩⟩,⟨⟨Z748,Z4638,(R Z7500 u83 83),Z748⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5236,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2481 112),(R (R Z6182 u74 74) u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3560,Z6957,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z185,Z3866,(R Z7154 u119 119),Z185⟩,⟨(R u21 Z1152 21),Z4905,Z7817,(R u21 Z1152 21)⟩,⟨(R (R Z2024 u111 111) u119 119),Z5564,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R Z2993 u114 114),(R Z6448 u83 83),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z354,Z4166,(R (R Z7286 u74 74) u118 118),Z354⟩,⟨(R u25 Z1375 25),Z4985,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2199,Z5794,Z2199,Z2199⟩,⟨Z3184,Z6745,Z3184,Z3184⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4430,Z7404,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z5104,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2342 u111 111),Z6048,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3418,Z6868,Z3418,Z3418⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4722,Z7550,(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1814 u97 97),Z5288,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z6238 u75 75),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3654,Z7014,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z258,Z3886,(R (R Z7187 u74 74) u75 75),Z258⟩,⟨(R u32 Z1209 32),Z4925,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),Z5638,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3041,Z6604,Z3041,Z3041⟩⟩,⟨⟨Z401,Z4230,(R (R Z7307 u75 75) u83 83),Z401⟩,⟨(R u32 Z1426 32),Z5013,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2236 u111 111),Z5857,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3260 u111 111),(R Z6770 u75 75),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z669,Z4494,(R Z7456 u118 118),Z669⟩,⟨(R u96 Z1602 96),Z5145,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),(R Z6104 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3452,Z6898,Z3452,Z3452⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4757,(R Z7603 u83 83),(R (R Z934 u66 66) u114 114)⟩,⟨(R u98 Z1859 98),Z5379,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u50 Z2745 50),(R Z6282 u75 75),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3701,(R (R Z7049 u74 74) u119 119),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3764,(R Z7082 u83 83),(R u1 Z36 1)⟩,⟨(R u116 Z1035 116),Z4804,(R Z7630 u83 83),(R u116 Z1035 116)⟩,⟨(R Z1923 u97 97),Z5473,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2844,Z6338,Z2844,Z2844⟩⟩,⟨⟨(R Z298 u66 66),Z4050,(R (R Z7218 u74 74) u83 83),(R Z298 u66 66)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z4946,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2116,Z5705,Z2116,Z2116⟩,⟨Z3101,(R Z6682 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z522,Z4314,(R (R Z7366 u75 75) u119 119),Z522⟩,⟨(R u21 Z1486 21),Z5053,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2279 112),(R Z5966 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3326,(R Z6802 u119 119),Z3326,Z3326⟩⟩,⟨⟨Z724,Z4582,(R Z7484 u119 119),Z724⟩,⟨(R u96 Z1651 96),Z5217,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),Z6162,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3519,(R Z6930 u75 75),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z156,Z3832,(R Z7106 u83 83),Z156⟩,⟨Z1121,Z4857,(R Z7791 u119 119),Z1121⟩,⟨Z1978,Z5534,Z1978,Z1978⟩,⟨(R u50 Z2961 50),(R Z6418 u83 83),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z342,Z4118,(R (R Z7267 u74 74) u118 118),Z342⟩,⟨(R Z1355 u89 89),Z4970,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2162 u34 34),Z5744,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3152,(R Z6718 u83 83),Z3152,Z3152⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4378,(R (R Z7389 u75 75) u118 118),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1532 32),Z5070,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2315,Z6022,Z2315,Z2315⟩,⟨Z3378,Z6853,Z3378,Z3378⟩⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z4654,(R Z7535 u119 119),(R (R Z772 u75 75) u111 111)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5258,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R Z6202 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3614,(R Z6964 u83 83),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3873,(R Z7167 u119 119),(R Z189 u66 66)⟩,⟨(R u21 Z1162 21),Z4910,Z7830,(R u21 Z1162 21)⟩,⟨(R (R Z2029 u111 111) u119 119),Z5577,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R Z2998 u114 114),Z6576,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z366,Z4182,(R Z7291 u74 74),Z366⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z4993,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2205,Z5825,Z2205,Z2205⟩,⟨Z3207,(R Z6750 u74 74),Z3207,Z3207⟩⟩,⟨⟨Z648,Z4446,Z7409,Z648⟩,⟨(R u32 Z1574 32),Z5114,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2347 u111 111),Z6070,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3428,(R Z6878 u119 119),Z3428,Z3428⟩⟩,⟨⟨Z895,Z4734,(R Z7559 u118 118),Z895⟩,⟨Z1825,Z5305,Z1825,Z1825⟩,⟨(R u116 Z2664 116),(R (R Z6243 u75 75) u83 83),(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3663,(R (R Z7027 u118 118) u119 119),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z267,Z3986,(R Z7194 u74 74),Z267⟩,⟨(R u32 Z1216 32),Z4929,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),Z5652,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3046,Z6618,Z3046,Z3046⟩⟩,⟨⟨(R u65 Z450 65),Z4246,(R (R Z7315 u75 75) u118 118),(R u65 Z450 65)⟩,⟨(R u96 Z1440 96),Z5017,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2241 u75 75) u111 111),Z5865,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6775 u75 75) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z677,Z4510,Z7460,Z677⟩,⟨(R u96 Z1606 96),Z5168,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),Z6111,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3458,(R Z6902 u74 74),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4763,(R (R Z7608 u83 83) u119 119),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1871,Z5417,Z1871,Z1871⟩,⟨Z2749,(R Z6287 u75 75),Z2749,Z2749⟩,⟨Z3707,(R Z7053 u75 75),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3820,(R Z7090 u118 118),(R u1 Z41 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4808,(R Z7771 u118 118),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1934,Z5487,Z1934,Z1934⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6350 u83 83),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z309,Z4066,(R (R (R Z7223 u74 74) u83 83) u119 119),Z309⟩,⟨(R u25 Z1309 25),Z4950,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R Z2130 u97 97),Z5720,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3115,(R Z6692 u119 119),Z3115,Z3115⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4330,(R Z7370 u75 75),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5058,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2286 112),(R Z5978 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3333,(R Z6809 u83 83),Z3333,Z3333⟩⟩,⟨⟨Z738,Z4602,Z7488,Z738⟩,⟨(R u96 Z1655 96),Z5223,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2464 48),(R (R Z6170 u74 74) u75 75),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3525,Z6945,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z160,Z3856,Z7143,Z160⟩,⟨(R (R Z1143 u85 85) u118 118),Z4878,Z7796,(R (R Z1143 u85 85) u118 118)⟩,⟨Z1994,Z5540,Z1994,Z1994⟩,⟨Z2965,(R (R Z6430 u83 83) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z346,Z4134,(R Z7271 u74 74),Z346⟩,⟨(R Z1359 u74 74),Z4974,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2168,Z5748,Z2168,Z2168⟩,⟨Z3156,Z6729,Z3156,Z3156⟩⟩,⟨⟨Z618,Z4398,(R (R Z7393 u75 75) u119 119),Z618⟩,⟨(R u96 Z1546 96),Z5078,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2326,Z6032,Z2326,Z2326⟩,⟨Z3392,(R Z6858 u118 118),Z3392,Z3392⟩⟩,⟨⟨Z777,Z4678,Z7539,Z777⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5262,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2514 113),(R (R Z6216 u74 74) u118 118),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3618,(R Z6969 u83 83),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3877,(R (R Z7174 u74 74) u75 75),(R u65 Z221 65)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4915,(R Z7848 u118 118),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2038 48),Z5583,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3009,(R Z6588 u119 119),Z3009,Z3009⟩⟩,⟨⟨Z379,Z4198,(R Z7298 u75 75),Z379⟩,⟨(R (R Z1411 u75 75) u83 83),Z4997,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2209,Z5833,Z2209,Z2209⟩,⟨Z3222,(R (R Z6759 u74 74) u118 118),Z3222,Z3222⟩⟩,⟨⟨Z657,Z4462,(R Z7416 u83 83),Z657⟩,⟨(R u32 Z1578 32),Z5132,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2351 48),(R Z6082 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3434,Z6883,Z3434,Z3434⟩⟩,⟨⟨(R u50 Z899 50),Z4742,(R Z7563 u119 119),(R u50 Z899 50)⟩,⟨(R u98 Z1846 98),Z5312,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u116 Z2674 116),(R Z6262 u75 75),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3670,(R Z7031 u119 119),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z276,Z4002,(R Z7199 u74 74),Z276⟩,⟨(R u96 Z1229 96),Z4933,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),Z5659,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3050,Z6628,Z3050,Z3050⟩⟩,⟨⟨Z472,Z4262,(R Z7319 u75 75),Z472⟩,⟨(R u96 Z1450 96),Z5021,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),Z5872,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6779,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z688,Z4526,Z7465,Z688⟩,⟨(R u32 Z1627 32),Z5185,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2389 112),(R Z6119 u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3464,(R Z6909 u74 74),Z3464,Z3464⟩⟩,⟨⟨Z990,Z4769,(R (R Z7613 u83 83) u118 118),Z990⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5426,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2753 50),(R Z6298 u83 83),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3719,(R Z7060 u75 75),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z7068,(R u65 Z24 65)⟩,⟨(R Z1011 u52 52),Z4778,(R (R (R Z7623 u83 83) u118 118) u119 119),(R Z1011 u52 52)⟩,⟨Z1906,Z5453,Z1906,Z1906⟩,⟨Z2797,Z6320,Z2797,Z2797⟩⟩,⟨⟨Z287,Z4022,(R Z7207 u74 74),Z287⟩,⟨(R u96 Z1241 96),Z4939,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5683,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z3078 u52 52),Z6646,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z478,Z4286,(R (R (R Z7328 u75 75) u83 83) u119 119),Z478⟩,⟨(R u96 Z1458 96),Z5034,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),Z5954,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3319,(R Z6789 u119 119),Z3319,Z3319⟩⟩,⟨⟨Z697,Z4546,Z7472,Z697⟩,⟨(R u96 Z1644 96),Z5198,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z6140,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3501,(R Z6915 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,(R Z7098 u83 83),(R u65 Z127 65)⟩,⟨(R u21 Z1099 21),Z4817,(R Z7777 u118 118),(R u21 Z1099 21)⟩,⟨(R u98 Z1955 98),Z5521,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u113 Z2933 113),(R Z6388 u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z331,Z4090,(R Z7258 u74 74),Z331⟩,⟨(R u25 Z1316 25),Z4958,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2136,Z5730,Z2136,Z2136⟩,⟨Z3133,Z6704,Z3133,Z3133⟩⟩,⟨⟨Z569,Z4350,(R Z7376 u75 75),Z569⟩,⟨Z1519,Z5063,Z1519,Z1519⟩,⟨Z2301,Z6002,Z2301,Z2301⟩,⟨Z3339,(R Z6815 u83 83),Z3339,Z3339⟩⟩,⟨⟨Z745,Z4626,(R (R Z7497 u83 83) u119 119),Z745⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5233,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2478 112),(R Z6178 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3555,(R Z6954 u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z174,Z3862,Z7149,Z174⟩,⟨Z1148,Z4900,(R (R Z7808 u118 118) u119 119),Z1148⟩,⟨Z2007,Z5561,Z2007,Z2007⟩,⟨Z2985,(R Z6440 u83 83),Z2985,Z2985⟩⟩,⟨⟨Z351,Z4154,(R (R (R Z7283 u74 74) u118 118) u119 119),Z351⟩,⟨Z1370,Z4981,Z1370,Z1370⟩,⟨Z2189,Z5788,Z2189,Z2189⟩,⟨Z3180,Z6741,Z3180,Z3180⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4418,(R Z7398 u83 83),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),Z5097,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2339,Z6042,Z2339,Z2339⟩,⟨Z3399,(R Z6865 u119 119),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4706,(R Z7547 u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1809,Z5267,Z1809,Z1809⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6228 u74 74),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3647,Z7007,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3882,(R (R (R Z7184 u74 74) u75 75) u119 119),(R u65 Z238 65)⟩,⟨Z1201,Z4922,Z1201,Z1201⟩,⟨(R u48 Z2047 48),Z5597,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3032,Z6598,Z3032,Z3032⟩⟩,⟨⟨Z389,Z4218,(R Z7304 u75 75),Z389⟩,⟨(R u32 Z1420 32),Z5004,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2218,Z5852,Z2218,Z2218⟩,⟨Z3236,(R Z6764 u75 75),Z3236,Z3236⟩⟩,⟨⟨Z666,Z4482,(R Z7422 u83 83),Z666⟩,⟨(R u96 Z1599 96),Z5142,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),Z6094,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3446,Z6892,Z3446,Z3446⟩⟩,⟨⟨Z920,Z4753,(R (R Z7600 u83 83) u118 118),Z920⟩,⟨(R u116 Z1854 116),Z5368,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z6276 u75 75) u118 118),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3688,(R Z7045 u74 74),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3761,Z7075,(R u65 Z29 65)⟩,⟨Z1029,Z4799,(R (R Z7627 u83 83) u119 119),Z1029⟩,⟨(R Z1919 u97 97),Z5460,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6332 u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z294 u66 66),Z4038,(R Z7212 u74 74),(R Z294 u66 66)⟩,⟨(R u96 Z1247 96),Z4943,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5696,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3092 116),(R (R Z6674 u118 118) u119 119),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z484 u9 9),Z4302,(R Z7362 u75 75),(R Z484 u9 9)⟩,⟨(R u25 (R u21 Z1483 21) 25),Z5044,(R u25 (R u21 Z1483 21) 25),(R u25 (R u21 Z1483 21) 25)⟩,⟨(R u112 Z2273 112),Z5960,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3323,Z6798,Z3323,Z3323⟩⟩,⟨⟨(R Z720 u74 74),Z4566,(R Z7481 u118 118),(R Z720 u74 74)⟩,⟨(R u96 Z1648 96),Z5213,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),(R Z6154 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3510,(R (R Z6919 u75 75) u83 83),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z153,Z3829,(R (R Z7103 u83 83) u119 119),Z153⟩,⟨(R u21 Z1103 21),Z4848,(R Z7788 u118 118),(R u21 Z1103 21)⟩,⟨(R u98 Z1968 98),Z5529,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u50 Z2957 50),Z6395,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z335,Z4106,(R Z7263 u74 74),Z335⟩,⟨Z1348,Z4967,Z1348,Z1348⟩,⟨Z2155,Z5741,Z2155,Z2155⟩,⟨Z3145,(R Z6714 u74 74),Z3145,Z3145⟩⟩,⟨⟨Z590,Z4366,(R Z7381 u75 75),Z590⟩,⟨(R u32 Z1523 32),Z5067,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2312,(R Z6014 u119 119),Z2312,Z2312⟩,⟨Z3357,Z6849,Z3357,Z3357⟩⟩,⟨⟨Z749,Z4642,Z7531,Z749⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5241,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2482 112),(R (R Z6184 u74 74) u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3561,Z6958,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z186,Z3868,Z7157,Z186⟩,⟨(R u21 Z1159 21),Z4906,(R Z7825 u118 118),(R u21 Z1159 21)⟩,⟨(R Z2025 u111 111),Z5565,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2994 u114 114),Z6570,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z359,Z4170,(R (R Z7287 u74 74) u119 119),Z359⟩,⟨(R u25 Z1376 25),Z4986,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2200,Z5807,Z2200,Z2200⟩,⟨Z3190,Z6746,Z3190,Z3190⟩⟩,⟨⟨Z645,Z4434,(R Z7406 u118 118),Z645⟩,⟨(R u96 Z1561 96),Z5106,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2343 u111 111),(R Z6050 u83 83),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3424,(R (R Z6874 u118 118) u119 119),Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4726,Z7551,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1815 u97 97),Z5290,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6240 u75 75),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3656,(R Z7017 u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z261,Z3974,(R Z7188 u74 74),Z261⟩,⟨(R u32 Z1210 32),Z4926,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),Z5640,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3042,(R Z6612 u118 118),Z3042,Z3042⟩⟩,⟨⟨Z403,Z4234,(R Z7311 u75 75),Z403⟩,⟨(R u32 Z1430 32),Z5014,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2237 u75 75) u111 111),Z5859,(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,⟨(R (R Z3261 u111 111) u119 119),(R Z6771 u75 75),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z670,Z4498,(R Z7457 u119 119),Z670⟩,⟨(R u96 Z1603 96),Z5146,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),(R Z6106 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3454,Z6899,Z3454,Z3454⟩⟩,⟨⟨Z941,Z4760,(R Z7604 u83 83),Z941⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5380,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u50 Z2746 50),(R Z6284 u75 75),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3703,(R Z7050 u74 74),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3810,Z7086,(R u1 Z37 1)⟩,⟨(R Z1036 u83 83),Z4805,(R Z7631 u83 83),(R Z1036 u83 83)⟩,⟨Z1924,Z5476,Z1924,Z1924⟩,⟨Z2864,Z6342,Z2864,Z2864⟩⟩,⟨⟨(R Z299 u66 66),Z4054,(R (R Z7219 u74 74) u83 83),(R Z299 u66 66)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z4947,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2119,Z5706,Z2119,Z2119⟩,⟨Z3105,(R Z6684 u118 118),Z3105,Z3105⟩⟩,⟨⟨Z531,Z4318,(R Z7367 u75 75),Z531⟩,⟨Z1502,Z5055,Z1502,Z1502⟩,⟨(R u112 Z2280 112),(R Z5968 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3327,Z6803,Z3327,Z3327⟩⟩,⟨⟨Z735,Z4586,(R Z7485 u119 119),Z735⟩,⟨(R u96 Z1652 96),Z5218,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2456 48),Z6164,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3521,Z6932,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z157,Z3852,Z7138,Z157⟩,⟨Z1133,Z4858,(R Z7792 u119 119),Z1133⟩,⟨Z1989,Z5537,Z1989,Z1989⟩,⟨Z2962,(R Z6420 u83 83),Z2962,Z2962⟩⟩,⟨⟨Z343,Z4122,(R (R Z7268 u74 74) u119 119),Z343⟩,⟨(R (R Z1356 u74 74) u89 89),Z4971,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u98 Z2164 98),Z5745,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3153,Z6722,Z3153,Z3153⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4382,(R (R Z7390 u75 75) u118 118),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1533 32),Z5071,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2316,Z6024,Z2316,Z2316⟩,⟨Z3384,Z6854,Z3384,Z3384⟩⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z4662,Z7536,(R (R Z773 u75 75) u111 111)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5259,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 (R Z2487 u111 111) 112),(R Z6204 u74 74),(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,⟨Z3615,(R (R Z6966 u83 83) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3874,(R Z7168 u119 119),(R Z190 u66 66)⟩,⟨(R u21 Z1164 21),Z4911,Z7832,(R u21 Z1164 21)⟩,⟨Z2030,Z5579,Z2030,Z2030⟩,⟨Z2999,(R Z6582 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z374,Z4186,(R Z7292 u74 74),Z374⟩,⟨(R (R Z1408 u83 83) u89 89),Z4994,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2206,Z5827,Z2206,Z2206⟩,⟨(R Z3208 u118 118),(R (R Z6751 u74 74) u83 83),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z651,Z4450,Z7410,Z651⟩,⟨(R u32 Z1575 32),Z5116,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2348,Z6072,Z2348,Z2348⟩,⟨Z3430,(R Z6879 u119 119),Z3430,Z3430⟩⟩,⟨⟨(R u50 Z896 50),Z4736,(R Z7560 u118 118),(R u50 Z896 50)⟩,⟨(R Z1843 u52 52),Z5306,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2671 116),(R (R Z6244 u75 75) u83 83),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3665,(R Z7028 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3990,(R Z7195 u74 74),(R Z268 u5 5)⟩,⟨(R u32 Z1218 32),Z4930,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),Z5655,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3047,Z6620,Z3047,Z3047⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4250,(R (R Z7316 u75 75) u119 119),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u96 Z1444 96),Z5018,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,Z5868,Z2242,Z2242⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6776 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z678,Z4514,Z7461,Z678⟩,⟨(R u96 Z1607 96),Z5178,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2386 112),Z6112,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3460,(R Z6903 u74 74),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4764,(R Z7609 u83 83),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1873,Z5420,Z1873,Z1873⟩,⟨Z2750,(R Z6288 u75 75),Z2750,Z2750⟩,⟨Z3708,(R Z7054 u75 75),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3821,(R Z7091 u119 119),(R u1 Z43 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4811,(R Z7772 u119 119),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1946 u34 34),Z5501,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2921 113),(R Z6352 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z310,Z4070,(R (R Z7224 u74 74) u83 83),Z310⟩,⟨(R u25 Z1310 25),Z4951,(R u25 Z1310 25),(R u25 Z1310 25)⟩,⟨(R Z2131 u97 97),Z5721,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3121,(R Z6694 u119 119),Z3121,Z3121⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4334,(R (R Z7372 u75 75) u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1515 u89 89),Z5059,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2287 112),(R Z5980 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3334,(R Z6810 u83 83),Z3334,Z3334⟩⟩,⟨⟨Z739,Z4606,(R Z7492 u83 83),Z739⟩,⟨(R u96 Z1656 96),Z5224,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2466 48),(R (R Z6172 u74 74) u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3528,(R Z6946 u83 83),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z161,Z3858,Z7144,Z161⟩,⟨(R (R Z1144 u85 85) u118 118),Z4879,(R Z7798 u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1996,Z5541,Z1996,Z1996⟩,⟨(R u50 Z2966 50),(R (R Z6432 u83 83) u118 118),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z347,Z4138,(R (R Z7273 u74 74) u118 118),Z347⟩,⟨Z1360,Z4976,Z1360,Z1360⟩,⟨(R u98 Z2170 98),Z5749,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3157,(R Z6731 u74 74),Z3157,Z3157⟩⟩,⟨⟨Z621,Z4402,(R (R Z7394 u75 75) u119 119),Z621⟩,⟨(R u96 Z1547 96),Z5091,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2327,(R Z6034 u74 74),Z2327,Z2327⟩,⟨Z3393,(R Z6859 u119 119),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4682,(R Z7541 u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1796,Z5263,Z1796,Z1796⟩,⟨(R u113 Z2515 113),(R (R Z6220 u74 74) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,(R Z6970 u83 83),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3878,(R (R (R Z7175 u74 74) u75 75) u83 83),(R u65 Z225 65)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4916,(R Z7851 u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2039 48),Z5585,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3018,Z6590,Z3018,Z3018⟩⟩,⟨⟨Z380,Z4202,(R Z7299 u75 75),Z380⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z4999,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2211,Z5834,Z2211,Z2211⟩,⟨Z3223,(R (R Z6760 u74 74) u119 119),Z3223,Z3223⟩⟩,⟨⟨Z658,Z4466,(R (R Z7418 u83 83) u118 118),Z658⟩,⟨(R u32 Z1579 32),Z5137,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2352 48),(R Z6084 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3437,(R Z6884 u74 74),Z3437,Z3437⟩⟩,⟨⟨(R u50 Z901 50),Z4743,Z7565,(R u50 Z901 50)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5342,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z6264 u75 75),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3672,(R Z7032 u119 119),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z277,Z4006,(R Z7200 u74 74),Z277⟩,⟨(R u96 Z1232 96),Z4934,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),Z5661,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3051,(R Z6636 u118 118),Z3051,Z3051⟩⟩,⟨⟨Z473,Z4266,(R (R Z7323 u75 75) u83 83),Z473⟩,⟨(R u96 Z1451 96),Z5029,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),Z5879,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6780 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z692,Z4530,Z7466,Z692⟩,⟨(R u32 Z1629 32),Z5186,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2390 112),(R Z6120 u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3465,(R Z6910 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z991,Z4772,(R (R Z7614 u83 83) u119 119),Z991⟩,⟨Z1899,Z5427,Z1899,Z1899⟩,⟨Z2754,(R Z6300 u83 83),Z2754,Z2754⟩,⟨Z3724,(R Z7061 u75 75),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R Z7069 u83 83),(R u65 Z25 65)⟩,⟨(R Z1014 u52 52),Z4779,(R (R Z7624 u83 83) u118 118),(R Z1014 u52 52)⟩,⟨Z1911,Z5455,Z1911,Z1911⟩,⟨Z2807,Z6322,Z2807,Z2807⟩⟩,⟨⟨Z288,Z4026,(R Z7208 u74 74),Z288⟩,⟨(R u96 Z1242 96),Z4940,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5684,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u116 Z3080 116),Z6648,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z479,Z4290,(R (R Z7329 u75 75) u83 83),Z479⟩,⟨Z1466,Z5035,Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z5955,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3320,Z6792,Z3320,Z3320⟩⟩,⟨⟨Z705,Z4550,Z7473,Z705⟩,⟨(R u96 Z1645 96),Z5202,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),Z6142,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3503,(R Z6916 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u83 83),Z3826,(R Z7099 u83 83),(R (R Z139 u75 75) u83 83)⟩,⟨(R u21 Z1100 21),Z4818,(R Z7778 u119 119),(R u21 Z1100 21)⟩,⟨(R u98 Z1957 98),Z5524,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2936 113),Z6389,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z332,Z4094,(R (R Z7260 u74 74) u118 118),Z332⟩,⟨(R u25 Z1317 25),Z4960,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2143,Z5731,Z2143,Z2143⟩,⟨Z3134,Z6708,Z3134,Z3134⟩⟩,⟨⟨Z574,Z4354,(R (R Z7378 u75 75) u118 118),Z574⟩,⟨(R u32 Z1520 32),Z5064,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2306,Z6004,Z2306,Z2306⟩,⟨Z3341,(R Z6816 u83 83),Z3341,Z3341⟩⟩,⟨⟨Z746,Z4630,(R Z7498 u83 83),Z746⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5234,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2479 112),(R Z6179 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3557,(R Z6955 u119 119),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z177,Z3863,Z7151,Z177⟩,⟨(R u21 Z1149 21),Z4903,(R Z7812 u119 119),(R u21 Z1149 21)⟩,⟨Z2010,Z5562,Z2010,Z2010⟩,⟨Z2988,(R Z6444 u83 83),Z2988,Z2988⟩⟩,⟨⟨Z352,Z4158,(R (R Z7284 u74 74) u118 118),Z352⟩,⟨(R u25 Z1371 25),Z4982,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2191,Z5791,Z2191,Z2191⟩,⟨Z3181,(R Z6743 u118 118),Z3181,Z3181⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4422,Z7402,(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z5100,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2340,Z6044,Z2340,Z2340⟩,⟨Z3412,Z6866,Z3412,Z3412⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4714,(R Z7548 u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1812 u97 97),Z5277,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6230 u74 74),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3649,Z7009,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3883,(R (R Z7185 u74 74) u75 75),(R Z244 u85 85)⟩,⟨(R u32 Z1203 32),Z4923,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),Z5603,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3035,Z6600,Z3035,Z3035⟩⟩,⟨⟨Z392,Z4222,(R Z7305 u75 75),Z392⟩,⟨(R u32 Z1424 32),Z5006,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2223,Z5855,Z2223,Z2223⟩,⟨Z3250,(R Z6765 u75 75),Z3250,Z3250⟩⟩,⟨⟨Z667,Z4486,Z7453,Z667⟩,⟨(R u96 Z1600 96),Z5143,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),Z6100,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3447,(R Z6896 u118 118),Z3447,Z3447⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4754,(R (R Z7601 u83 83) u119 119),(R (R Z932 u66 66) u114 114)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5375,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u113 Z2724 113),(R (R Z6278 u75 75) u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3697,(R Z7046 u74 74),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R Z7078 u119 119),(R u65 Z31 65)⟩,⟨(R u116 Z1030 116),Z4800,(R (R Z7628 u83 83) u119 119),(R u116 Z1030 116)⟩,⟨(R Z1920 u97 97),Z5462,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2840,(R Z6334 u119 119),Z2840,Z2840⟩⟩,⟨⟨(R Z295 u66 66),Z4042,(R Z7213 u74 74),(R Z295 u66 66)⟩,⟨(R u25 Z1255 25),Z4944,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2110,Z5697,Z2110,Z2110⟩,⟨(R u116 Z3093 116),(R (R Z6676 u118 118) u119 119),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z518,Z4306,(R Z7363 u75 75),Z518⟩,⟨(R u25 (R u21 Z1484 21) 25),Z5046,(R u25 (R u21 Z1484 21) 25),(R u25 (R u21 Z1484 21) 25)⟩,⟨(R u112 Z2274 112),(R Z5962 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3324,Z6799,Z3324,Z3324⟩⟩,⟨⟨Z721,Z4574,(R Z7482 u118 118),Z721⟩,⟨(R u96 Z1649 96),Z5214,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),(R Z6156 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3514,(R (R Z6927 u75 75) u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z154,Z3830,(R Z7104 u83 83),Z154⟩,⟨(R u21 Z1105 21),Z4851,(R Z7789 u118 118),(R u21 Z1105 21)⟩,⟨(R Z1974 u118 118),Z5531,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2958,(R Z6414 u83 83),Z2958,Z2958⟩⟩,⟨⟨Z336,Z4110,(R Z7264 u74 74),Z336⟩,⟨Z1351,Z4968,Z1351,Z1351⟩,⟨(R Z2158 u34 34),Z5742,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3147,(R Z6715 u75 75),Z3147,Z3147⟩⟩,⟨⟨Z591,Z4370,(R Z7382 u75 75),Z591⟩,⟨(R u32 Z1530 32),Z5068,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2313,(R Z6016 u119 119),Z2313,Z2313⟩,⟨Z3372,(R Z6851 u118 118),Z3372,Z3372⟩⟩,⟨⟨Z764,Z4646,Z7532,Z764⟩,⟨Z1765,Z5247,Z1765,Z1765⟩,⟨(R u112 Z2483 112),(R Z6198 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3564,(R Z6962 u83 83),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z187,Z3869,(R (R Z7163 u118 118) u119 119),Z187⟩,⟨(R u21 Z1160 21),Z4907,(R Z7826 u118 118),(R u21 Z1160 21)⟩,⟨(R (R Z2027 u111 111) u119 119),Z5574,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R Z2996 u114 114),Z6572,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z360,Z4174,(R (R Z7288 u74 74) u119 119),Z360⟩,⟨Z1379,Z4991,Z1379,Z1379⟩,⟨Z2203,Z5813,Z2203,Z2203⟩,⟨Z3191,(R (R Z6748 u74 74) u75 75),Z3191,Z3191⟩⟩,⟨⟨Z646,Z4438,(R Z7407 u119 119),Z646⟩,⟨Z1572,Z5107,Z1572,Z1572⟩,⟨(R Z2344 u111 111),(R Z6052 u83 83),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3425,(R Z6875 u118 118),Z3425,Z3425⟩⟩,⟨⟨Z883,Z4730,(R (R Z7557 u118 118) u119 119),Z883⟩,⟨(R Z1817 u97 97),Z5291,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2615 113),(R (R Z6241 u75 75) u83 83),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3660,(R Z7018 u119 119),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z262,Z3978,(R (R Z7189 u74 74) u83 83),Z262⟩,⟨(R u32 Z1212 32),Z4927,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2064 112),Z5641,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3043,(R Z6614 u119 119),Z3043,Z3043⟩⟩,⟨⟨Z404,Z4238,(R Z7312 u75 75),Z404⟩,⟨(R u32 Z1431 32),Z5015,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2238 u75 75) u111 111),Z5862,(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨(R (R Z3262 u111 111) u119 119),(R Z6772 u75 75),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z671,Z4502,Z7458,Z671⟩,⟨(R u96 Z1604 96),Z5147,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2377 112),(R Z6108 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3455,Z6900,Z3455,Z3455⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4761,(R Z7605 u83 83),(R (R Z957 u3 3) u17 17)⟩,⟨(R u116 Z1863 116),Z5384,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u50 Z2747 50),(R Z6285 u75 75),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3704,(R Z7051 u74 74),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3816,Z7087,(R u1 Z38 1)⟩,⟨(R u21 Z1044 21),Z4806,(R Z7632 u83 83),(R u21 Z1044 21)⟩,⟨Z1927,Z5477,Z1927,Z1927⟩,⟨(R Z2865 u52 52),Z6346,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z300,Z4058,(R (R Z7220 u74 74) u83 83),Z300⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z4948,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2121,Z5707,Z2121,Z2121⟩,⟨Z3108,(R Z6686 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4322,(R Z7368 u75 75),(R (R Z533 u3 3) u9 9)⟩,⟨Z1508,Z5056,Z1508,Z1508⟩,⟨(R u112 Z2281 112),Z5970,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3328,Z6804,Z3328,Z3328⟩⟩,⟨⟨Z736,Z4590,Z7486,Z736⟩,⟨(R u96 Z1653 96),Z5220,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2458 48),Z6166,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3522,(R Z6941 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z158,Z3854,(R Z7140 u118 118),Z158⟩,⟨Z1138,Z4868,Z7794,Z1138⟩,⟨Z1990,Z5538,Z1990,Z1990⟩,⟨(R u50 Z2963 50),(R Z6422 u83 83),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z344,Z4126,(R Z7269 u74 74),Z344⟩,⟨(R (R Z1357 u74 74) u89 89),Z4972,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2165,Z5746,Z2165,Z2165⟩,⟨Z3154,(R Z6726 u118 118),Z3154,Z3154⟩⟩,⟨⟨(R Z616 u75 75),Z4386,(R (R Z7391 u75 75) u118 118),(R Z616 u75 75)⟩,⟨(R u32 Z1534 32),Z5072,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2318,Z6026,Z2318,Z2318⟩,⟨Z3385,Z6855,Z3385,Z3385⟩⟩,⟨⟨(R Z774 u111 111),Z4666,Z7537,(R Z774 u111 111)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5260,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2511 113),(R Z6206 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3616,(R (R Z6967 u83 83) u119 119),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3875,(R Z7169 u119 119),(R Z191 u66 66)⟩,⟨Z1167,Z4912,(R (R Z7844 u118 118) u119 119),Z1167⟩,⟨(R u48 Z2032 48),Z5580,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3005,(R Z6584 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z377,Z4190,(R Z7293 u75 75),Z377⟩,⟨(R (R Z1409 u75 75) u89 89),Z4995,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2207,Z5830,Z2207,Z2207⟩,⟨(R Z3210 u118 118),(R Z6755 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z653,Z4454,(R Z7414 u83 83),Z653⟩,⟨(R u32 Z1576 32),Z5121,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2349 48),Z6074,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3432,(R Z6880 u119 119),Z3432,Z3432⟩⟩,⟨⟨Z897,Z4737,(R Z7561 u119 119),Z897⟩,⟨(R (R Z1844 u34 34) u52 52),Z5308,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u116 Z2672 116),(R Z6258 u75 75),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3666,(R Z7029 u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3994,(R (R Z7197 u74 74) u118 118),(R Z270 u5 5)⟩,⟨(R u32 Z1219 32),Z4931,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),Z5657,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3048,Z6622,Z3048,Z3048⟩⟩,⟨⟨Z470,Z4254,(R Z7317 u75 75),Z470⟩,⟨(R u96 Z1445 96),Z5019,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),Z5870,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6777 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z679,Z4518,(R Z7463 u118 118),Z679⟩,⟨(R u96 Z1608 96),Z5181,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2387 112),(R Z6117 u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3462,(R (R Z6904 u74 74) u83 83),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4766,(R Z7610 u83 83),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5422,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2751 50),(R Z6290 u75 75),(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3710,(R (R Z7055 u75 75) u83 83),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R Z61 u34 34),Z3822,Z7092,(R Z61 u34 34)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4812,Z7773,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1950 u34 34),Z5505,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2924 113),Z6366,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z320,Z4074,(R (R Z7225 u74 74) u83 83),Z320⟩,⟨(R u25 Z1312 25),Z4952,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R Z2133 u97 97),Z5723,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6696 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z565,Z4338,(R (R Z7373 u75 75) u119 119),Z565⟩,⟨(R Z1516 u85 85),Z5060,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2292,Z5994,Z2292,Z2292⟩,⟨Z3335,(R Z6811 u83 83),Z3335,Z3335⟩⟩,⟨⟨Z740,Z4610,(R Z7493 u83 83),Z740⟩,⟨(R u96 Z1657 96),Z5225,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2467 48),(R Z6174 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3530,Z6950,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3859,Z7145,(R Z163 u3 3)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4889,(R Z7799 u119 119),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2001,Z5558,Z2001,Z2001⟩,⟨Z2975,(R (R Z6434 u83 83) u119 119),Z2975,Z2975⟩⟩,⟨⟨Z348,Z4142,(R (R Z7274 u74 74) u119 119),Z348⟩,⟨(R u25 Z1362 25),Z4977,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u98 Z2176 98),Z5750,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3158,(R Z6732 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z622,Z4406,(R Z7395 u75 75),Z622⟩,⟨(R u96 Z1548 96),Z5093,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2329,(R Z6035 u74 74),Z2329,Z2329⟩,⟨Z3394,Z6860,Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4686,(R Z7542 u119 119),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1797,Z5264,Z1797,Z1797⟩,⟨(R u113 Z2517 113),(R Z6222 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3620,Z7001,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3879,(R (R Z7179 u74 74) u75 75),(R u65 Z227 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4919,Z7852,(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2041 48),Z5586,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6592,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z382,Z4206,(R Z7300 u75 75),Z382⟩,⟨Z1413,Z5000,Z1413,Z1413⟩,⟨Z2212,Z5836,Z2212,Z2212⟩,⟨Z3233,(R Z6761 u74 74),Z3233,Z3233⟩⟩,⟨⟨Z660,Z4470,(R (R Z7419 u83 83) u119 119),Z660⟩,⟨(R u32 Z1580 32),Z5138,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2359 48),(R Z6086 u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3439,Z6886,Z3439,Z3439⟩⟩,⟨⟨(R u50 Z902 50),Z4745,Z7566,(R u50 Z902 50)⟩,⟨(R u98 Z1848 98),Z5353,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z6266 u75 75),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3675,(R Z7039 u74 74),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z281,Z4010,(R Z7201 u74 74),Z281⟩,⟨(R u96 Z1235 96),Z4935,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2079,Z5671,Z2079,Z2079⟩,⟨Z3052,(R Z6638 u119 119),Z3052,Z3052⟩⟩,⟨⟨Z474,Z4270,(R (R Z7324 u75 75) u83 83),Z474⟩,⟨(R u96 Z1452 96),Z5030,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2253 48),Z5883,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6784,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z693,Z4534,Z7467,Z693⟩,⟨(R u32 Z1633 32),Z5189,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2399,Z6134,Z2399,Z2399⟩,⟨Z3467,(R (R Z6912 u74 74) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z992,Z4773,(R Z7615 u83 83),Z992⟩,⟨Z1900,Z5429,Z1900,Z1900⟩,⟨(R Z2758 u53 53),Z6314,(R Z2758 u53 53),(R Z2758 u53 53)⟩,⟨Z3733,(R (R Z7064 u75 75) u119 119),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3759,Z7073,(R u65 Z26 65)⟩,⟨(R Z1015 u52 52),Z4782,(R (R Z7625 u83 83) u118 118),(R Z1015 u52 52)⟩,⟨Z1912,Z5456,Z1912,Z1912⟩,⟨(R (R Z2810 u51 51) u53 53),Z6324,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z289,Z4030,(R (R Z7210 u74 74) u118 118),Z289⟩,⟨(R u96 Z1244 96),Z4941,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5692,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3086 116),Z6650,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z480 u9 9),Z4294,(R (R Z7330 u75 75) u83 83),(R Z480 u9 9)⟩,⟨(R u25 (R u21 Z1471 21) 25),Z5036,(R u25 (R u21 Z1471 21) 25),(R u25 (R u21 Z1471 21) 25)⟩,⟨(R u48 Z2261 48),Z5956,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3321,(R Z6793 u83 83),Z3321,Z3321⟩⟩,⟨⟨Z706,Z4554,(R (R Z7479 u118 118) u119 119),Z706⟩,⟨(R u96 Z1646 96),Z5208,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),(R Z6150 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3505,(R Z6917 u75 75),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3827,(R Z7100 u83 83),Z141⟩,⟨(R u21 Z1101 21),Z4822,Z7781,(R u21 Z1101 21)⟩,⟨Z1959,Z5526,Z1959,Z1959⟩,⟨(R Z2942 u89 89),Z6391,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z333,Z4098,(R (R Z7261 u74 74) u119 119),Z333⟩,⟨Z1327,Z4961,Z1327,Z1327⟩,⟨Z2146,Z5733,Z2146,Z2146⟩,⟨Z3135,Z6710,Z3135,Z3135⟩⟩,⟨⟨Z579,Z4358,(R (R Z7379 u75 75) u119 119),Z579⟩,⟨(R u32 Z1521 32),Z5065,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2308,(R Z6010 u118 118),Z2308,Z2308⟩,⟨Z3351,(R Z6817 u83 83),Z3351,Z3351⟩⟩,⟨⟨Z747,Z4634,(R Z7499 u83 83),Z747⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5235,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2480 112),(R Z6180 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3559,Z6956,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z184,Z3864,(R Z7153 u118 118),Z184⟩,⟨(R u21 Z1151 21),Z4904,(R Z7813 u119 119),(R u21 Z1151 21)⟩,⟨Z2016,Z5563,Z2016,Z2016⟩,⟨Z2991,(R Z6446 u83 83),Z2991,Z2991⟩⟩,⟨⟨Z353,Z4162,(R (R Z7285 u74 74) u118 118),Z353⟩,⟨(R u25 Z1374 25),Z4983,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2197,Z5792,Z2197,Z2197⟩,⟨Z3182,(R Z6744 u119 119),Z3182,Z3182⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4426,Z7403,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z5101,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2341,Z6046,Z2341,Z2341⟩,⟨Z3417,Z6867,Z3417,Z3417⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4718,Z7549,(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1813 u97 97),Z5286,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6234 u75 75),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3651,(R Z7011 u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z247,Z3885,(R (R Z7186 u74 74) u75 75),Z247⟩,⟨(R u32 Z1206 32),Z4924,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),Z5605,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3037,Z6602,Z3037,Z3037⟩⟩,⟨⟨Z398,Z4226,(R Z7306 u75 75),Z398⟩,⟨(R u32 Z1425 32),Z5007,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2229,Z5856,Z2229,Z2229⟩,⟨(R (R Z3258 u111 111) u119 119),(R (R Z6766 u75 75) u83 83),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z668,Z4490,Z7454,Z668⟩,⟨(R u96 Z1601 96),Z5144,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),(R Z6102 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3451,(R Z6897 u119 119),Z3451,Z3451⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4756,(R Z7602 u83 83),(R (R Z933 u66 66) u114 114)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5376,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R Z6280 u75 75) u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119)⟩,⟨Z3699,(R (R Z7048 u74 74) u118 118),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3763,Z7081,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u116 Z1031 116),Z4802,(R (R Z7629 u83 83) u119 119),(R u116 Z1031 116)⟩,⟨(R Z1922 u97 97),Z5463,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2843,(R Z6336 u119 119),Z2843,Z2843⟩⟩,⟨⟨(R Z296 u66 66),Z4046,(R Z7214 u74 74),(R Z296 u66 66)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z4945,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2113,Z5704,Z2113,Z2113⟩,⟨(R u116 Z3098 116),(R Z6680 u118 118),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z519,Z4310,(R (R Z7365 u75 75) u118 118),Z519⟩,⟨(R u25 Z1485 25),Z5052,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u112 Z2275 112),(R Z5964 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3325,(R Z6801 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R Z723 u74 74),Z4578,(R Z7483 u119 119),(R Z723 u74 74)⟩,⟨(R u96 Z1650 96),Z5216,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),Z6158,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3517,(R (R Z6928 u75 75) u119 119),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z155,Z3831,(R Z7105 u83 83),Z155⟩,⟨Z1114,Z4854,(R Z7790 u118 118),Z1114⟩,⟨Z1977,Z5533,Z1977,Z1977⟩,⟨Z2959,(R Z6416 u83 83),Z2959,Z2959⟩⟩,⟨⟨Z341,Z4114,(R Z7265 u74 74),Z341⟩,⟨(R (R Z1354 u74 74) u89 89),Z4969,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2159,Z5743,Z2159,Z2159⟩,⟨Z3151,Z6717,Z3151,Z3151⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4374,(R (R (R Z7388 u75 75) u118 118) u119 119),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1531 32),Z5069,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2314,Z6020,Z2314,Z2314⟩,⟨Z3375,(R Z6852 u119 119),Z3375,Z3375⟩⟩,⟨⟨(R Z771 u75 75),Z4650,(R Z7534 u118 118),(R Z771 u75 75)⟩,⟨Z1770,Z5250,Z1770,Z1770⟩,⟨(R u112 Z2484 112),(R Z6200 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3613,(R Z6963 u83 83),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3870,(R Z7164 u118 118),(R Z188 u66 66)⟩,⟨(R u21 Z1161 21),Z4909,(R Z7828 u119 119),(R u21 Z1161 21)⟩,⟨(R (R Z2028 u111 111) u119 119),Z5576,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R Z2997 u114 114),Z6574,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z365,Z4178,(R Z7290 u74 74),Z365⟩,⟨Z1380,Z4992,Z1380,Z1380⟩,⟨Z2204,Z5816,Z2204,Z2204⟩,⟨(R Z3205 u118 118),(R Z6749 u74 74),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z647,Z4442,Z7408,Z647⟩,⟨(R u32 Z1573 32),Z5111,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2345 u111 111),Z6066,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3427,(R Z6877 u118 118),Z3427,Z3427⟩⟩,⟨⟨Z894,Z4733,(R Z7558 u118 118),Z894⟩,⟨Z1818,Z5303,Z1818,Z1818⟩,⟨(R u116 Z2662 116),(R (R Z6242 u75 75) u83 83),(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z3661,Z7020,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z263,Z3982,(R Z7193 u74 74),Z263⟩,⟨(R u32 Z1215 32),Z4928,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),Z5649,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3044,(R Z6616 u119 119),Z3044,Z3044⟩⟩,⟨⟨Z405,Z4242,(R Z7313 u75 75),Z405⟩,⟨(R u32 Z1432 32),Z5016,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2240 u75 75) u111 111),Z5864,(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,⟨Z3264,(R (R Z6774 u75 75) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z676,Z4506,Z7459,Z676⟩,⟨(R u96 Z1605 96),Z5157,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2378 112),Z6110,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3456,(R (R Z6901 u74 74) u75 75),Z3456,Z3456⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4762,(R (R Z7607 u83 83) u118 118),(R (R Z958 u17 17) u51 51)⟩,⟨(R u116 Z1864 116),Z5414,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2748,(R Z6286 u75 75),Z2748,Z2748⟩,⟨Z3706,(R Z7052 u74 74),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3817,Z7088,(R u1 Z40 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4807,Z7769,(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1932,Z5484,Z1932,Z1932⟩,⟨(R Z2866 u52 52),Z6348,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z308,Z4062,(R (R (R Z7222 u74 74) u83 83) u118 118),Z308⟩,⟨Z1307,Z4949,Z1307,Z1307⟩,⟨Z2128,Z5712,Z2128,Z2128⟩,⟨Z3109,(R Z6688 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4326,(R Z7369 u75 75),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5057,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2285 112),Z5974,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3331,Z6805,Z3331,Z3331⟩⟩,⟨⟨Z737,Z4598,Z7487,Z737⟩,⟨(R u96 Z1654 96),Z5221,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2461 48),Z6168,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3524,Z6944,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z159,Z3855,(R Z7141 u119 119),Z159⟩,⟨(R Z1142 u85 85),Z4870,Z7795,(R Z1142 u85 85)⟩,⟨Z1993,Z5539,Z1993,Z1993⟩,⟨(R u50 Z2964 50),(R Z6424 u83 83),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z345,Z4130,(R Z7270 u74 74),Z345⟩,⟨(R (R Z1358 u74 74) u89 89),Z4973,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u98 Z2167 98),Z5747,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3155,(R Z6727 u119 119),Z3155,Z3155⟩⟩,⟨⟨(R Z617 u74 74),Z4390,(R (R Z7392 u75 75) u119 119),(R Z617 u74 74)⟩,⟨(R u32 Z1535 32),Z5077,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2319,Z6030,Z2319,Z2319⟩,⟨Z3388,Z6856,Z3388,Z3388⟩⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z4674,Z7538,(R (R Z775 u75 75) u111 111)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5261,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2512 113),(R (R Z6214 u74 74) u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3617,(R Z6968 u83 83),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3876,Z7172,(R Z193 u66 66)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4913,(R Z7847 u118 118),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2035 48),Z5582,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3006,(R Z6586 u119 119),Z3006,Z3006⟩⟩,⟨⟨Z378,Z4194,(R (R Z7294 u75 75) u83 83),Z378⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z4996,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2208,Z5831,Z2208,Z2208⟩,⟨Z3211,(R Z6757 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z654,Z4458,(R Z7415 u83 83),Z654⟩,⟨(R u32 Z1577 32),Z5127,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2350 48),Z6076,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3433,Z6882,Z3433,Z3433⟩⟩,⟨⟨(R u50 Z898 50),Z4740,(R Z7562 u119 119),(R u50 Z898 50)⟩,⟨(R u98 Z1845 98),Z5309,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u116 Z2673 116),(R Z6260 u75 75),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3668,(R Z7030 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3998,(R (R Z7198 u74 74) u119 119),(R Z272 u5 5)⟩,⟨(R u32 Z1221 32),Z4932,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),Z5658,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3049,Z6624,Z3049,Z3049⟩⟩,⟨⟨Z471,Z4258,(R Z7318 u75 75),Z471⟩,⟨(R u96 Z1446 96),Z5020,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),Z5871,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6778 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z680,Z4522,(R Z7464 u119 119),Z680⟩,⟨Z1624,Z5182,Z1624,Z1624⟩,⟨(R u112 Z2388 112),(R Z6118 u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3463,(R Z6908 u74 74),Z3463,Z3463⟩⟩,⟨⟨Z989,Z4767,(R Z7611 u83 83),Z989⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5423,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2752 50),Z6294,(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3716,(R Z7059 u75 75),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3823,Z7093,(R u65 Z115 65)⟩,⟨Z1095,Z4814,Z7774,Z1095⟩,⟨(R u98 Z1951 98),Z5508,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2927 113),Z6368,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4078,(R (R Z7226 u74 74) u83 83),(R (R Z323 u3 3) u5 5)⟩,⟨(R u25 Z1313 25),Z4956,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨(R Z2134 u97 97),Z5727,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6700 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z567,Z4342,(R Z7374 u75 75),Z567⟩,⟨(R (R Z1517 u85 85) u89 89),Z5061,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2295,Z5996,Z2295,Z2295⟩,⟨Z3337,(R (R Z6813 u83 83) u118 118),Z3337,Z3337⟩⟩,⟨⟨Z741,Z4614,(R Z7494 u83 83),Z741⟩,⟨(R u96 Z1658 96),Z5227,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),(R Z6175 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3533,Z6951,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3860,(R Z7147 u118 118),(R Z165 u3 3)⟩,⟨(R (R Z1146 u85 85) u118 118),Z4894,Z7800,(R (R Z1146 u85 85) u118 118)⟩,⟨Z2002,Z5559,Z2002,Z2002⟩,⟨Z2978,(R (R Z6436 u83 83) u119 119),Z2978,Z2978⟩⟩,⟨⟨Z349,Z4146,(R Z7275 u74 74),Z349⟩,⟨(R u25 Z1363 25),Z4978,(R u25 Z1363 25),(R u25 Z1363 25)⟩,⟨(R u98 Z2179 98),Z5751,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3163,Z6734,Z3163,Z3163⟩⟩,⟨⟨Z628,Z4410,(R Z7396 u75 75),Z628⟩,⟨(R u96 Z1549 96),Z5094,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2330,(R Z6036 u74 74),Z2330,Z2330⟩,⟨Z3395,Z6861,Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4690,Z7543,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1798,Z5265,Z1798,Z1798⟩,⟨(R u113 Z2519 113),(R Z6224 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3644,(R Z7004 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3880,(R (R Z7181 u74 74) u75 75),(R u65 Z231 65)⟩,⟨(R (R Z1199 u83 83) u119 119),Z4920,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R u48 Z2044 48),Z5587,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6594,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z383,Z4210,(R (R Z7302 u75 75) u118 118),Z383⟩,⟨(R u32 Z1414 32),Z5001,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2214,Z5837,Z2214,Z2214⟩,⟨Z3234,(R Z6762 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z664,Z4474,(R Z7420 u83 83),Z664⟩,⟨(R u32 Z1581 32),Z5139,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2360 48),(R Z6088 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3443,Z6887,Z3443,Z3443⟩⟩,⟨⟨(R u50 Z903 50),Z4746,(R Z7597 u83 83),(R u50 Z903 50)⟩,⟨(R u116 Z1850 116),Z5355,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z6268 u75 75),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3677,(R (R Z7040 u74 74) u83 83),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z282,Z4014,(R (R Z7202 u74 74) u83 83),Z282⟩,⟨(R u96 Z1236 96),Z4936,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,Z5679,Z2083,Z2083⟩,⟨Z3075,(R Z6640 u119 119),Z3075,Z3075⟩⟩,⟨⟨Z475,Z4274,(R (R Z7325 u75 75) u83 83),Z475⟩,⟨(R u96 Z1456 96),Z5031,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z5895,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6785,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z694,Z4538,(R Z7469 u118 118),Z694⟩,⟨(R u32 Z1642 32),Z5192,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),Z6136,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3495,(R (R Z6913 u74 74) u119 119),Z3495,Z3495⟩⟩,⟨⟨Z995,Z4775,(R Z7616 u83 83),Z995⟩,⟨Z1901,Z5430,Z1901,Z1901⟩,⟨Z2795,Z6316,Z2795,Z2795⟩,⟨Z3735,(R Z7066 u75 75),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39766 ok39766)
