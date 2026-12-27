import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s32899 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3195219) (lf 13153894450) (lf 1204363)) (node (lf 11879653521) (lf 9371783744745506291740) (lf 11879653521) (lf 11879653521)) (node (lf 999913480378695822) (lf 9372026969911710318676) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1974385) (lf 945832893065084940) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072140) (lf 3416479) (lf 137453047332946) (lf 82209907429036952849072140)) (node (lf 34638576115739) (lf 9298077834343338311710) (lf 34638576115739) (lf 34638576115739)) (node (lf 65427317907539) (lf 10804936724) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372058511608756486326) (lf 9224254820455253835790) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 120407194837147) (lf 6862891436130552741904) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 9372026947921477763116) (lf 1564857) (lf 1564857)) (node (lf 122610245066907) (lf 141300532297778) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093889002893577273406) (lf 909835981346619412) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1319065) (lf 8855256894083166552088) (lf 1319065) (lf 1319065)) (node (lf 128107668906181) (lf 9371909859828724056118) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990887) (lf 1126027460996972648) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 1044919782924927002) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597722763) (lf 3318163) (lf 15838576690) (lf 9597722763)) (node (lf 16443220149) (lf 8855419025868775440412) (lf 16443220149) (lf 16443220149)) (node (lf 16174948557) (lf 9372063014101892137072) (lf 16174948557) (lf 16174948557)) (node (lf 16846315731) (lf 127552744914956) (lf 16846315731) (lf 16846315731))) (node (node (lf 3556974613) (lf 900827137522073616) (lf 3556974613) (lf 3556974613)) (node (lf 4094124077) (lf 7379481348182792060968) (lf 4094124077) (lf 4094124077)) (node (lf 122609976631447) (lf 137449758998548) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445854496202495295672) (lf 693636807732150292) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8043618171440365453450) (lf 9371765723749927010320) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 9371783754641110941742) (lf 1630403) (lf 1630403)) (node (lf 6241820749) (lf 891820489163980868) (lf 6241820749) (lf 6241820749)) (node (lf 2105593) (lf 15570108436) (lf 2105593) (lf 2105593))) (node (node (lf 15637815465) (lf 6198817663272125448220) (lf 15637815465) (lf 15637815465)) (node (lf 8634058124478226456770) (lf 9298077849736501100602) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1621361843598065704) (lf 1157562559563251828) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3457325) (lf 9224263834251578359834) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112709673787531) (lf 3309929) (lf 129755526299716) (lf 112709673787531)) (node (lf 93696104730989123407757334) (lf 8043555122140730982430) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410953375891) (lf 141296639721484) (lf 120410953375891) (lf 120410953375891)) (node (lf 1117027414004367540) (lf 1107963581577723918) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 100615582834835) (lf 1135014319756378152) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980091053) (lf 9371783751342576058408) (lf 16980091053) (lf 16980091053)) (node (lf 5973385289) (lf 88521021112346) (lf 5973385289) (lf 5973385289)) (node (lf 140204713140467) (lf 909811792090447892) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 17044242358287) (lf 7600761203478323494936) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757857351) (lf 9150548926545760272430) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523603999) (lf 1157552660871446598) (lf 8523603999) (lf 8523603999)) (node (lf 3293455) (lf 82466727837718) (lf 3293455) (lf 3293455))) (node (node (lf 15906250925) (lf 6862945485923151052828) (lf 15906250925) (lf 15906250925)) (node (lf 114912724082885) (lf 9298239979323086733370) (lf 114912724082885) (lf 114912724082885)) (node (lf 8255283307) (lf 891789696731086860) (lf 8255283307) (lf 8255283307)) (node (lf 3350935) (lf 945863679390810150) (lf 3350935) (lf 3350935)))) (node (node (node (lf 43433863667727) (lf 3277175) (lf 137452242026566) (lf 43433863667727)) (node (lf 8120639513) (lf 8043600158137004769310) (lf 8120639513) (lf 8120639513)) (node (lf 64327135043605) (lf 1157509776159227918) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672215) (lf 909805195020779534) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107210772) (lf 963886881576763476) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292335) (lf 9372080988917983051816) (lf 12819292335) (lf 12819292335)) (node (lf 1794139) (lf 10804936742) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 135247849373716) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 105014032031887) (lf 6715371531134182948888) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729796874311) (lf 9372080995515052818484) (lf 57729796874311) (lf 57729796874311)) (node (lf 1056857) (lf 1157560357721391178) (lf 1056857) (lf 1056857)) (node (lf 3244315) (lf 107762206408726) (lf 3244315) (lf 3244315))) (node (node (lf 104465417232526) (lf 7822230220953321111580) (lf 104465417232526) (lf 104465417232526)) (node (lf 44535523106831) (lf 8855419052257054507084) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429788193594314407980) (lf 84671790792716) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3375433) (lf 14093533222) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 172045) (lf 3342675) (lf 1062958370958917682) (lf 172045)) (node (lf 1378133375436881971) (lf 8043699236229295472668) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465169) (lf 9298140915524447191126) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161131920359472) (lf 107761535320076) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 114908697059469) (lf 3539325) (lf 114908697059469) (lf 114908697059469)) (node (lf 8254873651) (lf 7896161313535881281566) (lf 8254873651) (lf 8254873651)) (node (lf 65426781003799) (lf 141300532297748) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440295481) (lf 9224263827654508593166) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 120407060603019) (lf 6862900443329807499280) (lf 120407060603019) (lf 120407060603019)) (node (lf 1548473) (lf 6863008546213539004462) (lf 1548473) (lf 1548473)) (node (lf 120410684874907) (lf 127554154201138) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578693311) (lf 1126008766681628692) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1409192) (lf 9371783742546483036184) (lf 1409192) (lf 1409192)) (node (lf 1663051) (lf 9371927874227233570870) (lf 1663051) (lf 1663051)) (node (lf 133056612319426) (lf 1108015261510713452) (lf 133056612319426) (lf 133056612319426)) (node (lf 3408169) (lf 1125984577425555482) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13624270987) (lf 3473761) (lf 1126035154961088562) (lf 13624270987)) (node (lf 31339772796951) (lf 9372026939125384740892) (lf 31339772796951) (lf 31339772796951)) (node (lf 16174948497) (lf 10805583892) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 137448349712396) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5704491029) (lf 878304192119652376) (lf 5704491029) (lf 5704491029)) (node (lf 8389107765) (lf 8855220874082240544808) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068487) (lf 141297310810134) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979451) (lf 891795194289242132) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 33537051025429) (lf 9371846788543219826704) (lf 33537051025429) (lf 33537051025429)) (node (lf 46734412161093) (lf 9298077843139431333934) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 1157552660737228868) (lf 6241755165) (lf 6241755165)) (node (lf 3285391) (lf 16375513108) (lf 3285391) (lf 3285391))) (node (node (lf 3959808045) (lf 6715326497336932417564) (lf 3959808045) (lf 3959808045)) (node (lf 8634058124478159274122) (lf 9371873833230728282170) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835915945) (lf 7231763265011608305676) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162419) (lf 127553684439066) (lf 3162419) (lf 3162419)))) (node (node (node (lf 112710479126669) (lf 3375473) (lf 135253084520516) (lf 112710479126669)) (node (lf 1107989974287310998) (lf 7600842271570151194654) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8929206032956583854226) (lf 1157532865769537548) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827109511255) (lf 7231799294908138962958) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782161559) (lf 900827140340645946) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341791) (lf 7822347321140702724136) (lf 4228341791) (lf 4228341791)) (node (lf 5973286937) (lf 882794047985975322) (lf 5973286937) (lf 5973286937)) (node (lf 138004481663163) (lf 1098962979258581012) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 52228882915343) (lf 9371648634557661675544) (lf 52228882915343) (lf 52228882915343)) (node (lf 118211393167559) (lf 9150666020136072118318) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070879) (lf 13288874054) (lf 14967070879) (lf 14967070879)) (node (lf 3457297) (lf 945838390623125526) (lf 3457297) (lf 3457297))) (node (node (lf 15906218125) (lf 6862963500321660567580) (lf 15906218125) (lf 15906218125)) (node (lf 112713566560397) (lf 9372080998813587701818) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007723) (lf 1125976880844013580) (lf 1007723) (lf 1007723)) (node (lf 3473729) (lf 1098986069003108390) (lf 3473729) (lf 3473729)))) (node (node (node (lf 96217938911371) (lf 3424633) (lf 9076743951245441122378) (lf 96217938911371)) (node (lf 12416622761) (lf 7527109338470707314718) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771155) (lf 1157552657113350158) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775308983) (lf 945833992576712718) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14563877015) (lf 1135039060579942512) (lf 14563877015) (lf 14563877015)) (node (lf 17114325167) (lf 8043618180232095678508) (lf 17114325167) (lf 17114325167)) (node (lf 52232909905995) (lf 115459526115366) (lf 52232909905995) (lf 52232909905995)) (node (lf 114852675792886373586534460) (lf 111055640870932) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7010483411371519295630) (lf 9371720692151699734552) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12101460473106039095364) (lf 9371783759039157452854) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1827033) (lf 1157554860700041298) (lf 1827033) (lf 1827033)) (node (lf 3375389) (lf 108861718052886) (lf 3375389) (lf 3375389))) (node (node (lf 7583703087) (lf 7896026204447548293148) (lf 7583703087) (lf 7583703087)) (node (lf 100948774286038799349235726) (lf 9372026965513663807564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 76969169698828) (lf 132507057873069) (lf 132507057873069)) (node (lf 3490121) (lf 1108013059601661990) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 13490135185) (lf 3359063) (lf 1044946171204288562) (lf 13490135185)) (node (lf 1482805) (lf 8043708243428550230044) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 9372081014206750490710) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011597390000) (lf 9002902897670079692812) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7674638256168252850316) (lf 3441023) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 138001528610971) (lf 9371909846634584522782) (lf 138001528610971) (lf 138001528610971)) (node (lf 103367511432038939215052822) (lf 141302814277652) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950812216) (lf 9224281842053018107918) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 102815008776331) (lf 6862963493724590800912) (lf 102815008776331) (lf 102815008776331)) (node (lf 1515697) (lf 9150404811357684154414) (lf 1515697) (lf 1515697)) (node (lf 999919527894007962) (lf 409633) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153061708849987774) (lf 13556596756) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1324087980348211239) (lf 7896161310237346398232) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1486246157188956235) (lf 9372062982216054931510) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 135255501365446) (lf 16375513121) (lf 135255501365446) (lf 135255501365446)) (node (lf 3522857) (lf 10335174682) (lf 3522857) (lf 3522857)))) (node (node (node (lf 3020038157) (lf 3162467) (lf 9224263857341322543172) (lf 3020038157)) (node (lf 34638307680295) (lf 6862945487022662680606) (lf 34638307680295) (lf 34638307680295)) (node (lf 185823237144659) (lf 141303082745889) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675407238955171892) (lf 78068681179150) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 30238650343447) (lf 878304192388087836) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107381) (lf 7822239234749645635624) (lf 12685107381) (lf 12685107381)) (node (lf 8191327264458147414166) (lf 1157552657650221078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243630683) (lf 10066509844) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 51129237020685) (lf 9371900831738748370960) (lf 51129237020685) (lf 51129237020685)) (node (lf 117111747322053) (lf 8855364992568851546158) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087631) (lf 13154656324) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 1126034055449444372) (lf 3449251) (lf 3449251))) (node (node (lf 163834346553388) (lf 7600770212876601507868) (lf 163834346553388) (lf 163834346553388)) (node (lf 59928551710789) (lf 8855401027962940342330) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789159081) (lf 78074720927756) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309875) (lf 107756703334438) (lf 3309875) (lf 3309875)))) (node (node (node (lf 918820095555379338) (lf 3482023) (lf 111063962566726) (lf 918820095555379338)) (node (lf 3825655849) (lf 9371729702649489375262) (lf 3825655849) (lf 3825655849)) (node (lf 48933972369429) (lf 1157554856002420748) (lf 48933972369429) (lf 48933972369429)) (node (lf 1684415537923154006) (lf 9224047654872394416142) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 819742003801809042) (lf 981891933633462330) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8523341879) (lf 9371900844932887904296) (lf 8523341879) (lf 8523341879)) (node (lf 16711885015) (lf 1157540563290570778) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034554964132026) (lf 107756703236116) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52231030431767) (lf 7379409281792660979736) (lf 52231030431767) (lf 52231030431767)) (node (lf 963883583378350274) (lf 9371765743541136310324) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587343) (lf 945866983227408458) (lf 17114587343) (lf 17114587343)) (node (lf 3277079) (lf 891795194289471510) (lf 3277079) (lf 3277079))) (node (node (lf 3288719399) (lf 9371720694350722990108) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323533) (lf 9371909869724328706120) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250187) (lf 7305586270103599759372) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 1062958370958917670) (lf 3178821) (lf 3178821)))) (node (node (node (lf 927828394321764490) (lf 3539321) (lf 9076861044835752968266) (lf 927828394321764490)) (node (lf 16711622825) (lf 8043618172535514284062) (lf 16711622825) (lf 16711622825)) (node (lf 118761551708356) (lf 1157559254183215118) (lf 118761551708356) (lf 118761551708356)) (node (lf 140204310323383) (lf 1107963581577969678) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 50029859676187) (lf 5829855753602429288464) (lf 50029859676187) (lf 50029859676187)) (node (lf 516145) (lf 8043699245025388494892) (lf 516145) (lf 516145)) (node (lf 67626072694859) (lf 1318950) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606910140) (lf 135247849472020) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 8191210140627843072142) (lf 7895990173451506008088) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119310502125765) (lf 9371846809433940754486) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 1157559258746617938) (lf 1777873) (lf 1777873)) (node (lf 3490077) (lf 9076743922658138800150) (lf 3490077) (lf 3490077))) (node (node (lf 3288670225) (lf 7379535384781250838556) (lf 3288670225) (lf 3288670225)) (node (lf 114912858267791) (lf 7896161339924160348238) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091565) (lf 945832893064986636) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260747) (lf 1126029657402867750) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 13423018128) (lf 3359067) (lf 1107996566926999602) (lf 13423018128)) (node (lf 11363716799950966136882) (lf 9371900838335818137628) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027448521) (lf 9298276025712291807322) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 9002920912068589207564) (lf 16846332147) (lf 16846332147))) (node (node (lf 115459056910483) (lf 878287698908119056) (lf 115459056910483) (lf 115459056910483)) (node (lf 1126004373065261210) (lf 9371927861033094037534) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804250415303) (lf 134151224066068) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554777) (lf 127552879132686) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6862900449933387776138) (lf 7822203192758487072784) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2105521) (lf 7896044228741662457902) (lf 2105521) (lf 2105521)) (node (lf 6241869909) (lf 141303619682354) (lf 6241869909) (lf 6241869909)) (node (lf 1056889) (lf 1062964968028782612) (lf 1056889) (lf 1056889))) (node (node (lf 1384489) (lf 9371909843336049639448) (lf 1384489) (lf 1384489)) (node (lf 113813212455051) (lf 9371846811632964010042) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129453998121) (lf 17248993398) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260715) (lf 107762474844186) (lf 3260715) (lf 3260715)))) (node (node (node (lf 5167620109) (lf 3309923) (lf 115461874925636) (lf 5167620109)) (node (lf 65424633258007) (lf 9297915704756752678942) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211795902611) (lf 1157503178955145228) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641074869) (lf 945833992576466958) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1252047977422454807) (lf 878304192522305566) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685058221) (lf 9297978760649094119464) (lf 12685058221) (lf 12685058221)) (node (lf 5973401685) (lf 1157559254720086038) (lf 5973401685) (lf 5973401685)) (node (lf 13946306041455445884986) (lf 84664945688596) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 103364831715482) (lf 5829873772398985314328) (lf 103364831715482) (lf 103364831715482)) (node (lf 116561924366530) (lf 7896161322331974303790) (lf 116561924366530) (lf 116561924366530)) (node (lf 8523604055) (lf 1157560357318737988) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 7231817313704694988822) (lf 3383707) (lf 3383707))) (node (node (lf 7315365933) (lf 8855148809891132719132) (lf 7315365933) (lf 7315365933)) (node (lf 44535388872717) (lf 9150566947541339553850) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110232232) (lf 675616911396077580) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3359031) (lf 409638) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1171471) (lf 3277173) (lf 9003074066341757288518) (lf 1171471)) (node (lf 3825639449) (lf 6863008537417445982238) (lf 3825639449) (lf 3825639449)) (node (lf 64327135158293) (lf 1157560353560641548) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672243) (lf 9076491716680959082510) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 963870386419851410) (lf 963882483530252364) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819325111) (lf 9150566937645734903848) (lf 12819325111) (lf 12819325111)) (node (lf 14564368537) (lf 10805788698) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084845) (lf 127550328455188) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614550798350) (lf 8043492068447412797464) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1646665) (lf 9371864822732938641460) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 1157554860163170378) (lf 778329) (lf 778329)) (node (lf 3424537) (lf 1125982378402398230) (lf 3424537) (lf 3424537))) (node (node (lf 104465417232526) (lf 8043564128240474112028) (lf 104465417232526) (lf 104465417232526)) (node (lf 1062963875027697804) (lf 9372081006510169096264) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68727060930605) (lf 9224047653772882788364) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227975) (lf 1126008766681628710) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187857) (lf 3277179) (lf 137452510462026) (lf 1187857)) (node (lf 33539064487963) (lf 9371783745845017919518) (lf 33539064487963) (lf 33539064487963)) (node (lf 1761367) (lf 88521021014036) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968363702) (lf 7748515294555805351950) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1270064576834273307) (lf 8043465042451602014224) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1056825) (lf 9371909854331165917228) (lf 1056825) (lf 1056825)) (node (lf 104576584825608357357961242) (lf 141304022384678) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827243728959) (lf 945863679390810132) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 270361) (lf 7379517368183718068248) (lf 270361) (lf 270361)) (node (lf 14564270279) (lf 9298086854736732602422) (lf 14564270279) (lf 14564270279)) (node (lf 1712289) (lf 1157554862176436328) (lf 1712289) (lf 1712289)) (node (lf 3473695) (lf 9224480004834669281302) (lf 3473695) (lf 3473695))) (node (node (lf 16174686383) (lf 8043618171436002656284) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 9371927887421373104206) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135039063399415980) (lf 1125976880844161036) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3457357) (lf 1108019656671526950) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 1597579) (lf 3227987) (lf 1107993268392067122) (lf 1597579)) (node (lf 16174686377) (lf 8043681221830785957916) (lf 16174686377) (lf 16174686377)) (node (lf 5436465229) (lf 9372062998708729348180) (lf 5436465229) (lf 5436465229)) (node (lf 62129722695761) (lf 9395650572) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035389090458612408334) (lf 3441021) (lf 135255768875116) (lf 10035389090458612408334)) (node (lf 67624193450035) (lf 9371864810638310735902) (lf 67624193450035) (lf 67624193450035)) (node (lf 52232641470487) (lf 17247387668) (lf 52232641470487) (lf 52232641470487)) (node (lf 2039929) (lf 7748524301755060109326) (lf 2039929) (lf 2039929))) (node (node (lf 102814874558611) (lf 7600761199080276983824) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564849) (lf 9372062976718496792620) (lf 1564849) (lf 1564849)) (node (lf 138003676356811) (lf 111061479538738) (lf 138003676356811) (lf 138003676356811)) (node (lf 14093889002893308837950) (lf 945864778902454292) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1319057) (lf 9297978751853001097240) (lf 1319057) (lf 1319057)) (node (lf 14564270277) (lf 8855419040162426601526) (lf 14564270277) (lf 14564270277)) (node (lf 1892547) (lf 1157562558757945448) (lf 1892547) (lf 1892547)) (node (lf 3260711) (lf 1062934181702844442) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10403029131) (lf 3375457) (lf 16375513138) (lf 10403029131)) (node (lf 134153036562613) (lf 9150566931048665137180) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027432081) (lf 9372081028500401651824) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 129751768203276) (lf 2007157) (lf 2007157))) (node (node (lf 5704458261) (lf 954870333050617872) (lf 5704458261) (lf 5704458261)) (node (lf 4094124061) (lf 7600842277067709333544) (lf 4094124061) (lf 4094124061)) (node (lf 135804116164807) (lf 137447611514900) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 82465922400276) (lf 2056315) (lf 2056315))) (node (node (lf 8043618172539877081226) (lf 7527109330774125920272) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1663171) (lf 7896107279136445759534) (lf 1663171) (lf 1663171)) (node (lf 8389369941) (lf 1157536168062566468) (lf 8389369941) (lf 8389369941)) (node (lf 2105585) (lf 15838576660) (lf 2105585) (lf 2105585))) (node (node (lf 1515689) (lf 6346391615862070296604) (lf 1515689) (lf 1515689)) (node (lf 8043708269824413548682) (lf 9371864826031473524794) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803303) (lf 1157562559697469558) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506477) (lf 111061009776666) (lf 3506477) (lf 3506477)))) (node (node (node (lf 112710479093899) (lf 3178861) (lf 9003074065242245660740) (lf 112710479093899)) (node (lf 135802505322647) (lf 9371720695450234617886) (lf 135802505322647) (lf 135802505322647)) (node (lf 8929206034056162730178) (lf 88520081686540) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135041812513849524) (lf 1125977980355641358) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118207768879251) (lf 1135014320159031342) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 8043681228427855724584) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 141297579245594) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140459) (lf 945840589646282772) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 34636696870935) (lf 7822122132363240767512) (lf 34636696870935) (lf 34636696870935)) (node (lf 179225630408775) (lf 9298122879135705120814) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070935) (lf 1062958374515998790) (lf 14967070935) (lf 14967070935)) (node (lf 3375377) (lf 882787994900414486) (lf 3375377) (lf 3375377))) (node (node (lf 130304007577741) (lf 8043537106642709839900) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 9372026955618059157562) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742795) (lf 909804095509004300) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 1044942872669356070) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1216014783430656015) (lf 3309943) (lf 9076897071433748742214) (lf 1216014783430656015)) (node (lf 12416639157) (lf 9297978755151535980574) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726248130400632852) (lf 141296773939214) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672183) (lf 9529769998) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10330573028833030774806) (lf 1135023667417153620) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819292319) (lf 7527055302971760164908) (lf 12819292319) (lf 12819292319)) (node (lf 51133398278219) (lf 17247387686) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 137447141064724) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122606218076303) (lf 7895963151853741735960) (lf 122606218076303) (lf 122606218076303)) (node (lf 57730333745223) (lf 8043618185729653817398) (lf 57730333745223) (lf 57730333745223)) (node (lf 729121) (lf 1157562556744679498) (lf 729121) (lf 729121)) (node (lf 3277083) (lf 9076680872263355498518) (lf 3277083) (lf 3277083))) (node (node (lf 12752117902) (lf 8043591149838238384156) (lf 12752117902) (lf 12752117902)) (node (lf 52232104534087) (lf 9298140910026889052236) (lf 52232104534087) (lf 52232104534087)) (node (lf 13429734148749316948012) (lf 9002704739286475030540) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3408201) (lf 1098993765584617510) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 565261) (lf 3391829) (lf 13288128562) (lf 565261)) (node (lf 168228903354419) (lf 8855355975473992138780) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448841) (lf 9371927891819419615318) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279994892218925104) (lf 9224254819355742208012) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 11879456911) (lf 3359103) (lf 11879456911) (lf 11879456911)) (node (lf 67623924949019) (lf 8043735266125826129950) (lf 67623924949019) (lf 67623924949019)) (node (lf 65427317907527) (lf 111061479538708) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528306077785) (lf 8707773007988211138574) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 120409073885339) (lf 7822131135164449013776) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548465) (lf 7600878309163263246382) (lf 1548465) (lf 1548465)) (node (lf 138003407855771) (lf 141302814277682) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204310257855) (lf 945866977925742612) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1474728) (lf 9371864807339775852568) (lf 1474728) (lf 1474728)) (node (lf 50033081294923) (lf 9150666024534118629430) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577798375) (lf 1157560360003092588) (lf 16577798375) (lf 16577798375)) (node (lf 3424553) (lf 882790193923768346) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13624369291) (lf 3490145) (lf 7453376426261984362564) (lf 13624369291)) (node (lf 65424767508531) (lf 9372062967922403770396) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728595) (lf 141300398063649) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 675618010907705358) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 900827138058944536) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 9150368779262130241576) (lf 4094009373) (lf 4094009373)) (node (lf 122609976533143) (lf 141297310908438) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727732002907) (lf 909809593067159572) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 51129237069845) (lf 9371864802941729341456) (lf 51129237069845) (lf 51129237069845)) (node (lf 5704851525) (lf 9371864819434403758126) (lf 5704851525) (lf 5704851525)) (node (lf 8389369885) (lf 1062957275004371012) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 16509747220) (lf 3318163) (lf 3318163))) (node (node (lf 163831125229612) (lf 6862900449926877265948) (lf 163831125229612) (lf 163831125229612)) (node (lf 1679437) (lf 8043735281518988918842) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 7305550241306580729868) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195187) (lf 134150754304026) (lf 3195187) (lf 3195187)))) (node (node (node (lf 112711552868493) (lf 3408241) (lf 137452107808836) (lf 112711552868493)) (node (lf 135252279746710) (lf 7822203200455068467230) (lf 135252279746710) (lf 135252279746710)) (node (lf 8929206034056095482002) (lf 1157536164304470028) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69827109511223) (lf 7453160223793056235534) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100615985488019) (lf 918841538850160698) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341883) (lf 9298086847040151207976) (lf 8523341883) (lf 8523341883)) (node (lf 8120901657) (lf 1157532866709061658) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034555501134042) (lf 1107970178647539732) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 52231030431771) (lf 6198817661073102192664) (lf 52231030431771) (lf 52231030431771)) (node (lf 127007486189767) (lf 9372026949020989390894) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967038159) (lf 13288611910) (lf 14967038159) (lf 14967038159)) (node (lf 3490065) (lf 10066640918) (lf 3490065) (lf 3490065))) (node (node (lf 130304812884109) (lf 7527046286976412385308) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871693) (lf 8855355999663247949896) (lf 130305886871693) (lf 130305886871693)) (node (lf 876619) (lf 5682272791614206427148) (lf 876619) (lf 876619)) (node (lf 3506497) (lf 1107993268392067110) (lf 3506497) (lf 3506497)))) (node (node (node (lf 113810124955787) (lf 3449251) (lf 127556905664586) (lf 113810124955787)) (node (lf 12416622745) (lf 7600896314765679738910) (lf 12416622745) (lf 12416622745)) (node (lf 134704470319301) (lf 1157554856136638478) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310421719) (lf 1062927584633176078) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 972878685320454294) (lf 1144046259834699888) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 17114325151) (lf 9297996777246626889772) (lf 17114325151) (lf 17114325151)) (node (lf 52232909905947) (lf 141302814277670) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067245805) (lf 115454224252948) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191075032088930599054) (lf 6862972505321892069400) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12101532535098593321030) (lf 7527172402059630149686) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1827025) (lf 14094180434) (lf 1827025) (lf 1827025)) (node (lf 3391773) (lf 111060741341206) (lf 3391773) (lf 3391773))) (node (node (lf 3288703017) (lf 8043600157037493141532) (lf 3288703017) (lf 3288703017)) (node (lf 12322848423588720590862) (lf 9298276018015710412876) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104127639725) (lf 882782497342275596) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539273) (lf 1126027458379579430) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 13490266257) (lf 3424599) (lf 1062960569982206002) (lf 13490266257)) (node (lf 64325255864371) (lf 9298086840443081441308) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436416017) (lf 9150666044325327929434) (lf 5436416017) (lf 5436416017)) (node (lf 1153054011328954544) (lf 9076689873965052117004) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (node (lf 104466222637210) (lf 8855419026968287068190) (lf 104466222637210) (lf 104466222637210)) (node (lf 103367511432038389123694614) (lf 141303082745876) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113643749955258445145505848) (lf 115458251046926) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120407194820747) (lf 7527046280379342618640) (lf 120407194820747) (lf 120407194820747)) (node (lf 1515681) (lf 9297978763947629002798) (lf 1515681) (lf 1515681)) (node (lf 1126021967331868826) (lf 1056818) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105473) (lf 1098989367538040852) (lf 2105473) (lf 2105473))) (node (node (lf 161631296618535) (lf 9371900836136794882072) (lf 161631296618535) (lf 161631296618535)) (node (lf 1486246157188972619) (lf 9372080996614564446262) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1908841) (lf 16375881844) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 1107970178647736346) (lf 3162411) (lf 3162411)))) (node (node (node (lf 24740957921293) (lf 3195235) (lf 8707773037675025088580) (lf 24740957921293)) (node (lf 34638307680279) (lf 7822176178857304195102) (lf 34638307680279) (lf 34638307680279)) (node (lf 185823505580115) (lf 2105377) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664576213) (lf 882783596853755918) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47830836387863) (lf 963877533110681628) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107373) (lf 7896026211044618059816) (lf 12685107373) (lf 12685107373)) (node (lf 9076798002144061571222) (lf 1157554856673509398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827243630651) (lf 1098960780235292692) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 85837127663781805736280084) (lf 9372026932528314974224) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 954875284611965122) (lf 9150512897748741242926) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523604059) (lf 13154394180) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 1126035154961088532) (lf 3482023) (lf 3482023))) (node (node (lf 163834346553390) (lf 7822131141761518780444) (lf 163834346553390) (lf 163834346553390)) (node (lf 42336231399437) (lf 9298122885732774887482) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835670185) (lf 9002650696090946486284) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326259) (lf 108856349179942) (lf 3326259) (lf 3326259)))) (node (node (node (lf 918828891648401546) (lf 3506545) (lf 9224281872839343685702) (lf 918828891648401546)) (node (lf 3825655833) (lf 6862999530218191224862) (lf 3825655833) (lf 3825655833)) (node (lf 51132995625029) (lf 10805673996) (lf 51132995625029) (lf 51132995625029)) (node (lf 1684415537923153974) (lf 693632411296284686) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 963857191877664914) (lf 1135014320964337722) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228243487) (lf 9298122875837170237480) (lf 4228243487) (lf 4228243487)) (node (lf 14564384921) (lf 1157552657918656538) (lf 14564384921) (lf 14564384921)) (node (lf 9298289549712696230074) (lf 108856349081620) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86440483642843358226989070) (lf 7600770210677578252312) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1035941177416278210) (lf 7822257255745224917044) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 14966972575) (lf 1157540566511796298) (lf 14966972575) (lf 14966972575)) (node (lf 3293463) (lf 909809593067388950) (lf 3293463) (lf 3293463))) (node (node (lf 4228243495) (lf 6862972507520915324956) (lf 4228243495) (lf 4228243495)) (node (lf 130305886822541) (lf 8855419050058031251528) (lf 130305886822541) (lf 130305886822541)) (node (lf 137454793089226) (lf 7453160222693544607756) (lf 137454793089226) (lf 137454793089226)) (node (lf 3293509) (lf 13288128550) (lf 3293509) (lf 3293509)))) (node (node (node (lf 927837190414786698) (lf 3187075) (lf 9224434997425697816650) (lf 927837190414786698)) (node (lf 16711622809) (lf 8855274911780210950174) (lf 16711622809) (lf 16711622809)) (node (lf 134154915848402) (lf 1157562552718147598) (lf 134154915848402) (lf 134154915848402)) (node (lf 140204310192311) (lf 1125977980355887118) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 50031738724379) (lf 6420151563962208682000) (lf 50031738724379) (lf 50031738724379)) (node (lf 499769) (lf 9150503889449974857772) (lf 499769) (lf 499769)) (node (lf 50033349713947) (lf 2105382) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609204256956) (lf 137447141163028) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1318945) (lf 8043564126041450856472) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 9298077847537477845046) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105561) (lf 1157560358258262098) (lf 2105561) (lf 2105561)) (node (lf 3359007) (lf 127553416003606) (lf 3359007) (lf 3359007))) (node (node (lf 7583703081) (lf 7527109337371195686940) (lf 7583703081) (lf 7583703081)) (node (lf 122609439695047) (lf 9298122896727891165262) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057627309) (lf 1044912086343532556) (lf 132507057627309) (lf 132507057627309)) (node (lf 3293515) (lf 16375513126) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 13423149200) (lf 3391835) (lf 1126010965704917042) (lf 13423149200)) (node (lf 93091568025198314593337364) (lf 8043744272225569259548) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948559) (lf 9372063002007264231514) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 9224281840953506480140) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946361877) (lf 878288798419763216) (lf 1946361877) (lf 1946361877)) (node (lf 137451571470490) (lf 9298239963929923944478) (lf 137451571470490) (lf 137451571470490)) (node (lf 119311441649815) (lf 141303619682324) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 134149948997646) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8043492070650799079562) (lf 7895990169053459496976) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2105505) (lf 8043618181331607306286) (lf 2105505) (lf 2105505)) (node (lf 6241869901) (lf 141303753916466) (lf 6241869901) (lf 6241869901)) (node (lf 1056881) (lf 14093533204) (lf 1056881) (lf 1056881))) (node (node (lf 57727649128487) (lf 9372026936926361485336) (lf 57727649128487) (lf 57727649128487)) (node (lf 129207314784459) (lf 8043699252721969889338) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500509225) (lf 16778535034) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309867) (lf 9076680874462378754074) (lf 3309867) (lf 3309867)))) (node (node (node (lf 42334217805837) (lf 3342691) (lf 9002956971651933814852) (lf 42334217805837)) (node (lf 65425170161703) (lf 6862963501421172195358) (lf 65425170161703) (lf 65425170161703)) (node (lf 133605361361107) (lf 88520081440780) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664330421) (lf 1062927584632930318) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1252047979033067543) (lf 927848736225869854) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685058205) (lf 9371765736944066543656) (lf 12685058205) (lf 12685058205)) (node (lf 5973401673) (lf 1157560354231730198) (lf 5973401673) (lf 5973401673)) (node (lf 13946306041455445753914) (lf 84665750994964) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 846764701413228684) (lf 6420169582758764707864) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1630279) (lf 9298113871936450363438) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 1157536168196784198) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 84672461881366) (lf 3244301) (lf 3244301))) (node (node (lf 7315234829) (lf 9150296715071022415900) (lf 7315234829) (lf 7315234829)) (node (lf 59928551661581) (lf 9298140900131284402234) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020816129196200) (lf 693631310173995020) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3424567) (lf 135247849472038) (lf 3424567) (lf 3424567)))) (node (node (node (lf 25840603766799) (lf 3309941) (lf 9076861042636729712710) (lf 25840603766799)) (node (lf 8120639541) (lf 7379517371482252951582) (lf 8120639541) (lf 8120639541)) (node (lf 64327672045637) (lf 1125988426924900364) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775538391) (lf 9224065669270903930894) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1253401) (lf 1135019269370642508) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 9298140890235679752232) (lf 12819325103) (lf 12819325103)) (node (lf 16711885001) (lf 17248239642) (lf 16711885001) (lf 16711885001)) (node (lf 68727732019293) (lf 129749620146196) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 86441664369572614550765582) (lf 8855148807692109463576) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 44535120453701) (lf 9371909858729212428340) (lf 44535120453701) (lf 44535120453701)) (node (lf 761945) (lf 13557309514) (lf 761945) (lf 761945)) (node (lf 3473689) (lf 7305793441184017317910) (lf 3473689) (lf 3473689))) (node (node (lf 12752126127) (lf 9297942725255005323292) (lf 12752126127) (lf 12752126127)) (node (lf 1062963875027648652) (lf 9298113888429124780108) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129722466349) (lf 693631310979350540) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260743) (lf 13556596774) (lf 3260743) (lf 3260743)))) (node (node (node (lf 26939175854093) (lf 3342715) (lf 9076897073632771997770) (lf 26939175854093)) (node (lf 4094124059) (lf 8043681222930297585694) (lf 4094124059) (lf 4094124059)) (node (lf 65426915254355) (lf 141297579147284) (lf 65426915254355) (lf 65426915254355)) (node (lf 9372063017957968232630) (lf 8707745986390446866446) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1270064576834289691) (lf 5829873768000938803216) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1056817) (lf 8855419034664868462636) (lf 1056817) (lf 1056817)) (node (lf 104576584825608357357895706) (lf 107762944606258) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093889002893577470046) (lf 13153894420) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 270353) (lf 7600878297068635340824) (lf 270353) (lf 270353)) (node (lf 15638012103) (lf 9371873831031705026614) (lf 15638012103) (lf 15638012103)) (node (lf 1153043564894748832) (lf 17248878696) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3490079) (lf 84665751093274) (lf 3490079) (lf 3490079))) (node (node (lf 11879686313) (lf 8855274910680699322396) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378728646) (lf 9372026966613175435342) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1080994218401956012) (lf 882782497342373900) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3490125) (lf 891820483057057842) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 1597587) (lf 3277139) (lf 1126007667169984562) (lf 1597587)) (node (lf 16174686353) (lf 9371846795140289593372) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 9372081013107238862932) (lf 5436465225) (lf 5436465225)) (node (lf 62129722695729) (lf 1125976880844259340) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10035389090458612408332) (lf 3473789) (lf 137454792163436) (lf 10035389090458612408332)) (node (lf 4228341787) (lf 7822347315643144585246) (lf 4228341787) (lf 4228341787)) (node (lf 65426781003847) (lf 107762944606228) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 8707754993589701623822) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120407060603027) (lf 8043483056850111528976) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564833) (lf 9372080991117006307372) (lf 1564833) (lf 1564833)) (node (lf 122610245001371) (lf 141300800766002) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578889951) (lf 1062958370958917652) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 12148121769) (lf 9371765728147973521432) (lf 12148121769) (lf 12148121769)) (node (lf 15638012101) (lf 9150566945342316298294) (lf 15638012101) (lf 15638012101)) (node (lf 1990891) (lf 17248911468) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 10335076378) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13624254603) (lf 3408225) (lf 16509747250) (lf 13624254603)) (node (lf 1499191) (lf 9298140883638609985564) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 9372081032898448162936) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867093) (lf 9224434963340837355532) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801155093) (lf 963877532305375248) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107771) (lf 7822203205952626606120) (lf 8389107771) (lf 8389107771)) (node (lf 118211661586583) (lf 141304022384660) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827377979499) (lf 82466727706644) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1286173) (lf 8043618164838932889616) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 8855337970971087274030) (lf 1728707) (lf 1728707)) (node (lf 6241820701) (lf 945863684692525124) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 1108015258624950292) (lf 3219847) (lf 3219847))) (node (node (lf 15637881001) (lf 6420178592157042720796) (lf 15637881001) (lf 15637881001)) (node (lf 8634004080183119200394) (lf 8043708259921224646714) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404841) (lf 5534662810227242549260) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359023) (lf 9076707896060143026202) (lf 3359023) (lf 3359023)))) (node (node (node (lf 112711552835723) (lf 3244397) (lf 9224434994127162933316) (lf 112711552835723)) (node (lf 104465954168982) (lf 6715398556030482104350) (lf 104465954168982) (lf 104465954168982)) (node (lf 8043744303020015894674) (lf 141296639819788) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135043461982617780) (lf 675618011981463566) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 100615985504407) (lf 1135014320695902262) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341815) (lf 9371846801737359360040) (lf 4228341815) (lf 4228341815)) (node (lf 5973385241) (lf 88521021210650) (lf 5973385241) (lf 5973385241)) (node (lf 139105067163835) (lf 1062934181702746132) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 52228882915351) (lf 7895909108658213191704) (lf 52228882915351) (lf 52228882915351)) (node (lf 179226167279687) (lf 9371909855430677545006) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070927) (lf 1157554859894734918) (lf 14967070927) (lf 14967070927)) (node (lf 3408145) (lf 891795194289373206) (lf 3408145) (lf 3408145))) (node (node (lf 12684992653) (lf 9371702679952213475356) (lf 12684992653) (lf 12684992653)) (node (lf 114912724082829) (lf 9298276008120105762874) (lf 114912724082829) (lf 114912724082829)) (node (lf 893035) (lf 9395404812) (lf 893035) (lf 893035)) (node (lf 3408193) (lf 1062957271447273510) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1216014783430770703) (lf 3375481) (lf 9224471024023693590598) (lf 1216014783430770703)) (node (lf 12416639145) (lf 9371765731446508404766) (lf 12416639145) (lf 12416639145)) (node (lf 102762974726248130400518164) (lf 88520215904270) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775440087) (lf 882783596854001678) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10330573028833030774804) (lf 1135024766928781398) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 17114325175) (lf 9371765739143089799212) (lf 17114325175) (lf 17114325175)) (node (lf 51133398212635) (lf 107762944606246) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658288700) (lf 107756703334420) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 105014031999119) (lf 9297915701458217795608) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729796874309) (lf 9150422830154240180278) (lf 57729796874309) (lf 57729796874309)) (node (lf 1056849) (lf 1157552661676752978) (lf 1056849) (lf 1056849)) (node (lf 3293467) (lf 9224254824853300346902) (lf 3293467) (lf 3293467))) (node (node (lf 3288719401) (lf 9371756723147742019612) (lf 3288719401) (lf 3288719401)) (node (lf 43435743043599) (lf 9371927886321861476428) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788191944845393964) (lf 9076491715581447454732) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3424585) (lf 1108000964973576230) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 565269) (lf 3424597) (lf 1126008766681628722) (lf 565269)) (node (lf 168229171789875) (lf 9298077833243826683932) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965261) (lf 9372026971011221946454) (lf 7583965261) (lf 7583965261)) (node (lf 132507057856721) (lf 7453376395475658784780) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026940559) (lf 3383707) (lf 14026940559) (lf 14026940559)) (node (lf 8254873627) (lf 8043744273325080887326) (lf 8254873627) (lf 8254873627)) (node (lf 65427317907479) (lf 115459526115348) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955258445950943320) (lf 111060204470286) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 102815008776339) (lf 8043492064049366286352) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548449) (lf 7822239238048180518958) (lf 1548449) (lf 1548449)) (node (lf 138003407790235) (lf 129753177489458) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445881521099733975230) (lf 1044946171204288532) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1474732) (lf 9298086838244058185752) (lf 1474732) (lf 1474732)) (node (lf 58829979623499) (lf 9372026953419035902006) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257863) (lf 1126029660020228204) (lf 15638257863) (lf 15638257863)) (node (lf 3457321) (lf 891797393312727066) (lf 3457321) (lf 3457321)))) (node (node (node (lf 909811796654784651) (lf 3514795) (lf 108864805060676) (lf 909811796654784651)) (node (lf 65424767508519) (lf 9372080982320913285148) (lf 65424767508519) (lf 65424767508519)) (node (lf 50033618231379) (lf 141300800765985) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407239156768852) (lf 693632409685622798) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 5704687637) (lf 1135014318682636312) (lf 5704687637) (lf 5704687637)) (node (lf 8389107757) (lf 9297942731852075089960) (lf 8389107757) (lf 8389107757)) (node (lf 135804116066455) (lf 1157532866440626198) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732002875) (lf 945838390622994452) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 33537051025421) (lf 7822347307946563190800) (lf 33537051025421) (lf 33537051025421)) (node (lf 5704884293) (lf 7822347324439237607470) (lf 5704884293) (lf 5704884293)) (node (lf 1826911) (lf 1157554859760517188) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 16778215444) (lf 3350935) (lf 3350935))) (node (node (lf 1342130966965370924) (lf 7379409283991684235292) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 59928820162635) (lf 8855392020763685584954) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803273) (lf 7453124193896525578252) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227955) (lf 135250265948186) (lf 3227955) (lf 3227955)))) (node (node (node (lf 112711552966797) (lf 3441009) (lf 9224480030123436720196) (lf 112711552966797)) (node (lf 1107989974287310998) (lf 7895990176750040891422) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1744981) (lf 1157540562351046668) (lf 1744981) (lf 1744981)) (node (lf 66528440148023) (lf 82472901722126) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118208171532435) (lf 927848738104918074) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309039) (lf 9371873823335123632168) (lf 4228309039) (lf 4228309039)) (node (lf 14564384981) (lf 1157536165243994138) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034555501134010) (lf 1125984577425457172) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 34636696838159) (lf 6420178589958019465240) (lf 34636696838159) (lf 34636696838159)) (node (lf 127008023060679) (lf 9372062977818008420398) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587351) (lf 17248600134) (lf 17114587351) (lf 17114587351)) (node (lf 3522833) (lf 1107967979624382486) (lf 3522833) (lf 3522833))) (node (node (lf 1062952877965025420) (lf 8043555121041219354652) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306155323589) (lf 9298077857433082495048) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 675616912469835788) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 1126007667169984550) (lf 3522881) (lf 3522881)))) (node (node (node (lf 113811198697611) (lf 3473785) (lf 129755928952906) (lf 113811198697611)) (node (lf 16711622837) (lf 7822257243650597011486) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771141) (lf 10805690382) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805995245751) (lf 9529868302) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269787) (lf 1135043458626453624) (lf 1269787) (lf 1269787)) (node (lf 9371806279240076607646) (lf 9371783753541599313964) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 52232909840411) (lf 141303082745894) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067245757) (lf 129749620244500) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8191210140627843104918) (lf 7600842268271616311320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12101532535098593321028) (lf 8855337975369133785142) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105567) (lf 17248698450) (lf 2105567) (lf 2105567)) (node (lf 3440925) (lf 9076707893861119770646) (lf 3440925) (lf 3440925))) (node (node (lf 3288702993) (lf 9297978754052024352796) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 9372062994310682837068) (lf 114912858300615) (lf 114912858300615)) (node (lf 130307900154029) (lf 891789696731234316) (lf 130307900154029) (lf 130307900154029)) (node (lf 3195211) (lf 15838576678) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 13490266265) (lf 3490135) (lf 13556596786) (lf 13490266265)) (node (lf 64325524299827) (lf 8043735265026314502172) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965201) (lf 9298239996915272777818) (lf 7583965201) (lf 7583965201)) (node (lf 9445818463007429755056) (lf 9224263826554996965388) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 137451705696443) (lf 9150566932148176764958) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748167) (lf 1318932) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 9002956941965119864846) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120409073901723) (lf 9371720687753653223440) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105529) (lf 9371765740242601426990) (lf 2105529) (lf 2105529)) (node (lf 1126021967331803290) (lf 2105394) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056895) (lf 1107996566926999572) (lf 1056895) (lf 1056895))) (node (node (lf 161631833489447) (lf 8043744270026546003992) (lf 161631833489447) (lf 161631833489447)) (node (lf 120410416455883) (lf 8043681238323460374586) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 17248977012) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195179) (lf 7305793443383040573466) (lf 3195179) (lf 3195179)))) (node (node (node (lf 42333143965709) (lf 3228003) (lf 111063828348996) (lf 42333143965709)) (node (lf 30239992635415) (lf 7895963155152276619294) (lf 30239992635415) (lf 30239992635415)) (node (lf 185823505596499) (lf 134151224172660) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028053) (lf 891790796242714638) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47832447000599) (lf 981891931620196380) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107357) (lf 8855256902879259574312) (lf 12685107357) (lf 12685107357)) (node (lf 9076798002144061472918) (lf 10805755926) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243499579) (lf 1107967979624251412) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280076) (lf 9372062961325334003728) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112163609419970) (lf 9298086850338686091310) (lf 112163609419970) (lf 112163609419970)) (node (lf 6376087583) (lf 17248583748) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 693636808537489430) (lf 3514795) (lf 3514795))) (node (node (lf 1417261) (lf 7895918118056491204636) (lf 1417261) (lf 1417261)) (node (lf 59929625469003) (lf 9371909862027747311674) (lf 59929625469003) (lf 59929625469003)) (node (lf 1117024664621465800) (lf 9076437672385918910476) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3391797) (lf 115454224252966) (lf 3391797) (lf 3391797)))) (node (node (node (lf 918828892453707914) (lf 3539313) (lf 115462009143366) (lf 918828892453707914)) (node (lf 8120639543) (lf 7822230222052832739358) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158341) (lf 17248124940) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684412239320891446) (lf 7231817309306648477710) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 963870386017198226) (lf 963880284506996808) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341871) (lf 9371909852132142661672) (lf 8523341871) (lf 8523341871)) (node (lf 14564368585) (lf 1157554856941944858) (lf 14564368585) (lf 14564368585)) (node (lf 9372076526007534436538) (lf 111055640772628) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 86441664234464075638292494) (lf 7822131139562495524888) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1035945575462789314) (lf 8043618184630142189620) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 17114587295) (lf 1044946175029739594) (lf 17114587295) (lf 17114587295)) (node (lf 3375385) (lf 945838390623223830) (lf 3375385) (lf 3375385))) (node (node (lf 3154436111) (lf 7600842270470639566876) (lf 3154436111) (lf 3154436111)) (node (lf 1062963875027697860) (lf 9298239987019668127816) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941613) (lf 7748308127873434304524) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 1098987168514752550) (lf 3162439) (lf 3162439)))) (node (node (node (lf 927837191354318991) (lf 3219847) (lf 134153975529546) (lf 927837191354318991)) (node (lf 1531963) (lf 9150422816960100646942) (lf 1531963) (lf 1531963)) (node (lf 134154714497220) (lf 88520752545812) (lf 134154714497220) (lf 134154714497220)) (node (lf 135805189939383) (lf 7305793436785970806798) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 50031738740763) (lf 7600743184681767469072) (lf 50031738740763) (lf 50031738740763)) (node (lf 499761) (lf 9298077842039919706156) (lf 499761) (lf 499761)) (node (lf 67626072694811) (lf 141303619682342) (lf 67626072694811) (lf 67626072694811)) (node (lf 2089087) (lf 891820483057057812) (lf 2089087) (lf 2089087))) (node (node (lf 270367) (lf 8855220865286147522584) (lf 270367) (lf 270367)) (node (lf 13490512069) (lf 9371864823832450269238) (lf 13490512069) (lf 13490512069)) (node (lf 1777825) (lf 1126015366369067090) (lf 1777825) (lf 1777825)) (node (lf 3408159) (lf 135249997512726) (lf 3408159) (lf 3408159))) (node (node (lf 7583703057) (lf 7822257242551085383708) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 9371909873022863589454) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127393965) (lf 9395552268) (lf 139104127393965) (lf 139104127393965)) (node (lf 3342667) (lf 16509747238) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 13423149208) (lf 3473755) (lf 14093533234) (lf 13423149208)) (node (lf 11363716799950966136852) (lf 8855401011470265925660) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027448465) (lf 9372081016405773746266) (lf 14027448465) (lf 14027448465)) (node (lf 16846348531) (lf 115458116829196) (lf 16846348531) (lf 16846348531))) (node (node (lf 29139004497941) (lf 878294295977984016) (lf 29139004497941) (lf 29139004497941)) (node (lf 137451705688218) (lf 9372026940224896368670) (lf 137451705688218) (lf 137451705688218)) (node (lf 122609976631495) (lf 141303753916436) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812229816) (lf 135249460641806) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043618172539944263826) (lf 9371729694952907980816) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 9445588753034933305504) (lf 9150422825756193669166) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369947) (lf 137449758998578) (lf 8389369947) (lf 8389369947)) (node (lf 2105599) (lf 1108000964973576212) (lf 2105599) (lf 2105599))) (node (node (lf 1333122668064800809) (lf 9372062965723380514840) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 120410282221707) (lf 8855355991966666555450) (lf 120410282221707) (lf 120410282221707)) (node (lf 1621361844068098120) (lf 17249026170) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3326251) (lf 9224254827052323602458) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9887797121271134814221) (lf 3178857) (lf 9076743947946906239044) (lf 9887797121271134814221)) (node (lf 65424633159703) (lf 7527046288075924013086) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410819158163) (lf 141296639574028) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461982863572) (lf 9529622542) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1252047979033116695) (lf 963877533244899358) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091061) (lf 8043618178033072422952) (lf 16980091061) (lf 16980091061)) (node (lf 8120901719) (lf 1125988427595989014) (lf 8120901719) (lf 8120901719)) (node (lf 13946297033705294348346) (lf 882790193923571732) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 103364831715468) (lf 6715317487938654404632) (lf 103364831715468) (lf 103364831715468)) (node (lf 47834058006599) (lf 9371900848231422787630) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604047) (lf 945864784204152902) (lf 8523604047) (lf 8523604047)) (node (lf 3211535) (lf 9076491721079005593622) (lf 3211535) (lf 3211535))) (node (node (lf 11068532865974057410572) (lf 9297870667660967264284) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 100344827939109294114947084) (lf 9371927876426256826426) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117024664621220008) (lf 76968364245004) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3506487) (lf 137447141163046) (lf 3506487) (lf 3506487)))) (node (node (node (lf 43432789811215) (lf 3211639) (lf 9224434995226674561094) (lf 43432789811215)) (node (lf 3825541145) (lf 7600878300367170224158) (lf 3825541145) (lf 3825541145)) (node (lf 51132995510293) (lf 1157562552583929868) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775538359) (lf 882783596853903374) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 48929945346069) (lf 1144026468625399884) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325087) (lf 9371927866530652176424) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 1157560354500165658) (lf 14564270233) (lf 14564270233)) (node (lf 68727732019261) (lf 311316) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 87421577519247) (lf 9297870665461944008728) (lf 87421577519247) (lf 87421577519247)) (node (lf 48933166964805) (lf 8855419039062914973748) (lf 48933166964805) (lf 48933166964805)) (node (lf 761937) (lf 17248632906) (lf 761937) (lf 761937)) (node (lf 3490073) (lf 7453367393773962166294) (lf 3490073) (lf 3490073))) (node (node (lf 11812593806) (lf 9371729701549977747484) (lf 11812593806) (lf 11812593806)) (node (lf 1695823) (lf 9371900864724097204300) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 693631311784656908) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293511) (lf 1098989367538040870) (lf 3293511) (lf 3293511)))) (node (node (node (lf 44531361898509) (lf 3375485) (lf 9224480033421971603530) (lf 44531361898509)) (node (lf 67624059232283) (lf 8043699237328807100446) (lf 67624059232283) (lf 67624059232283)) (node (lf 48934106587159) (lf 10804838420) (lf 48934106587159) (lf 48934106587159)) (node (lf 9150697582724241866934) (lf 107761669537806) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 87421711769747) (lf 6346382602065745772560) (lf 87421711769747) (lf 87421711769747)) (node (lf 96718788214909369626001440) (lf 9298140892434703007788) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245066955) (lf 141300398063666) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093889002893577470014) (lf 1107993268392067092) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1319071) (lf 7822239225953552613400) (lf 1319071) (lf 1319071)) (node (lf 128107132035269) (lf 7896161326730020814902) (lf 128107132035269) (lf 128107132035269)) (node (lf 2900074) (lf 1157559260223012968) (lf 2900074) (lf 2900074)) (node (lf 3522847) (lf 882790193923670042) (lf 3522847) (lf 3522847))) (node (node (lf 11879686289) (lf 9150422815860589019164) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 9372081009808703979598) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135037413930401964) (lf 891789696731332620) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3359055) (lf 909834881834975282) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 13020315786) (lf 3293523) (lf 945864778902454322) (lf 13020315786)) (node (lf 32439284441139) (lf 7822338307344378200092) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965263) (lf 8855419057754612645974) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132188794928) (lf 7453367388276404027404) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 9731956877) (lf 3506557) (lf 137455463252086) (lf 9731956877)) (node (lf 3959840795) (lf 9371873817837565493278) (lf 3959840795) (lf 3959840795)) (node (lf 47834326425623) (lf 141300398063636) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440295513) (lf 108861181181966) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 102814874558603) (lf 9371648630159615164432) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105535) (lf 8043591159733843034158) (lf 2105535) (lf 2105535)) (node (lf 138003407855819) (lf 115459526115378) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578889919) (lf 13288128532) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 12081004712) (lf 8043618169236979400728) (lf 12081004712) (lf 12081004712)) (node (lf 8560262142083443769540) (lf 9298140897932261146678) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925315) (lf 1157559260491448428) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 1107970178647638042) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10403045515) (lf 3440993) (lf 16778215474) (lf 10403045515)) (node (lf 31339772796967) (lf 9371927859933582409756) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027399313) (lf 88520082333708) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 134149814779916) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3557007381) (lf 1135014318145765392) (lf 3557007381) (lf 3557007381)) (node (lf 4094074909) (lf 7895990182247599030312) (lf 4094074909) (lf 4094074909)) (node (lf 135804116164759) (lf 1157509776696098838) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827377979483) (lf 882787994900283412) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 15944730714125) (lf 9371783738148436525072) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 9150485876150976970798) (lf 1613893) (lf 1613893)) (node (lf 8389369933) (lf 1157540566109143108) (lf 8389369933) (lf 8389369933)) (node (lf 3252619) (lf 1126029657402867732) (lf 3252619) (lf 3252619))) (node (node (lf 1908905) (lf 6641539521041959993372) (lf 1908905) (lf 1908905)) (node (lf 8634058123378647646346) (lf 9298086856935755857978) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136904835915977) (lf 639588116256112652) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522863) (lf 115459056353306) (lf 3522863) (lf 3522863)))) (node (node (node (lf 95118293082253) (lf 3285391) (lf 134153572876356) (lf 95118293082253)) (node (lf 135252682408119) (lf 6862972508620426952734) (lf 135252682408119) (lf 135252682408119)) (node (lf 8929188018558074372242) (lf 882794047046451212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 675618012786769934) (lf 2023543) (lf 2023543))) (node (node (lf 118208171548823) (lf 1144021519950659638) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341807) (lf 9371864816135868874792) (lf 4228341807) (lf 4228341807)) (node (lf 8120901705) (lf 141297579343898) (lf 8120901705) (lf 8120901705)) (node (lf 139105067032763) (lf 10334978068) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 34636696870927) (lf 8043483061248158040088) (lf 34636696870927) (lf 34636696870927)) (node (lf 179226167328839) (lf 9371927869829187059758) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587355) (lf 13288128545) (lf 17114587355) (lf 17114587355)) (node (lf 3440913) (lf 909809593067290646) (lf 3440913) (lf 3440913))) (node (node (lf 15906349229) (lf 6420241642551826022428) (lf 15906349229) (lf 15906349229)) (node (lf 130305886871749) (lf 9372062984415078187066) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255266891) (lf 1098955282677137420) (lf 8255266891) (lf 8255266891)) (node (lf 3440961) (lf 13153894438) (lf 3440961) (lf 3440961)))) (node (node (node (lf 113809185431691) (lf 3408249) (lf 115462277578826) (lf 113809185431691)) (node (lf 16711622839) (lf 7379535385880762466334) (lf 16711622839) (lf 16711622839)) (node (lf 119311307530437) (lf 882794047180668942) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775440055) (lf 891790796242960398) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12416393367) (lf 1144031966183538774) (lf 12416393367) (lf 12416393367)) (node (lf 12819226783) (lf 7527109346167288709164) (lf 12819226783) (lf 12819226783)) (node (lf 67626206978075) (lf 141300398063654) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792889672121417788) (lf 108856349179924) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122608365592719) (lf 9371702677753190219800) (lf 122608365592719) (lf 122608365592719)) (node (lf 57730333745221) (lf 9297996782744185028662) (lf 57730333745221) (lf 57730333745221)) (node (lf 106390194915959185433296928) (lf 1062964971585765458) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326235) (lf 8707754997987748134934) (lf 3326235) (lf 3326235))) (node (node (lf 3288719377) (lf 6863008536317934354460) (lf 3288719377) (lf 3288719377)) (node (lf 52232104501263) (lf 9150666036628746534988) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057873101) (lf 9224065668171392303116) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457353) (lf 15570108454) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 11342651537) (lf 3539285) (lf 945866977925742642) (lf 11342651537)) (node (lf 168229171806259) (lf 9371864809538799108124) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448785) (lf 9372062999808240975958) (lf 5436448785) (lf 5436448785)) (node (lf 1153054011597586608) (lf 108861046964236) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14026940557) (lf 3408255) (lf 14026940557) (lf 14026940557)) (node (lf 138001394393243) (lf 9298122870339612098590) (lf 138001394393243) (lf 138001394393243)) (node (lf 65426780905495) (lf 141301337702420) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445950943288) (lf 9076707889463073259534) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 120407194820755) (lf 9371702673355143708688) (lf 120407194820755) (lf 120407194820755)) (node (lf 2105533) (lf 7896026214343152943150) (lf 2105533) (lf 2105533)) (node (lf 1126021967331868874) (lf 141303082745906) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153061709118423230) (lf 1062960569982205972) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 30239724216359) (lf 9371873814539030609944) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486246156383649867) (lf 9298276005921082507318) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16577781959) (lf 1157562559026380908) (lf 16577781959) (lf 16577781959)) (node (lf 3506473) (lf 945840589646479386) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1155085) (lf 3539297) (lf 9076689904751377694788) (lf 1155085)) (node (lf 65424767508503) (lf 6715371534432717832222) (lf 65424767508503) (lf 65424767508503)) (node (lf 1522266157846528083) (lf 141302814277665) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675405039931916340) (lf 78067875872782) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1237015) (lf 878288799225069596) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 7379517376979811090472) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061571270) (lf 1157540563022135318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727731871803) (lf 1062931982679457812) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 51129237069837) (lf 8043735258429244735504) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459212463857270853) (lf 7896134300734210031662) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087639) (lf 13153894433) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 1108019656671526932) (lf 3416479) (lf 3416479))) (node (node (lf 163834346455084) (lf 7526983236581629083676) (lf 163834346455084) (lf 163834346455084)) (node (lf 51132458688581) (lf 8043744288718243676218) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803241) (lf 7748272099076415275020) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277107) (lf 137449289236506) (lf 3277107) (lf 3277107)))) (node (node (node (lf 774704907479523466) (lf 3457393) (lf 8707773038774536716358) (lf 774704907479523466)) (node (lf 135252682399894) (lf 8043564129339985739806) (lf 135252682399894) (lf 135252682399894)) (node (lf 48933972369477) (lf 1157552656979132428) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826975031351) (lf 9076473702282449567758) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782145171) (lf 963877535123947578) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309023) (lf 7896161319033439420456) (lf 4228309023) (lf 4228309023)) (node (lf 14564384969) (lf 945844442769276954) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034555501002938) (lf 3355754516) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 52228882882575) (lf 6862900447727854010392) (lf 52228882882575) (lf 52228882882575)) (node (lf 127008023109831) (lf 9372080992216517935150) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967038111) (lf 1126008769299300422) (lf 14967038111) (lf 14967038111)) (node (lf 3211543) (lf 882787994900512790) (lf 3211543) (lf 3211543))) (node (node (lf 1433647) (lf 9297933718055750565916) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 9371864833728054919240) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 7231799293808627335180) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 909835981346619430) (lf 3547567) (lf 3547567)))) (node (node (node (lf 783713206245908618) (lf 3506553) (lf 9003074068540780544074) (lf 783713206245908618)) (node (lf 12416524441) (lf 7896044219945569435678) (lf 12416524441) (lf 12416524441)) (node (lf 1098997070630109380) (lf 17248141326) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204310323415) (lf 1098956382189010958) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 32437673631771) (lf 1144052856904466556) (lf 32437673631771) (lf 32437673631771)) (node (lf 516153) (lf 7600977387255553949740) (lf 516153) (lf 516153)) (node (lf 67626341195803) (lf 311329) (lf 67626341195803) (lf 67626341195803)) (node (lf 1153060609606975676) (lf 409620) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8191210140627843104910) (lf 7822203197156533583896) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912455614661) (lf 9150485880549023481910) (lf 114912455614661) (lf 114912455614661)) (node (lf 1826977) (lf 1098993768604794962) (lf 1826977) (lf 1826977)) (node (lf 3473693) (lf 115458787917846) (lf 3473693) (lf 3473693))) (node (node (lf 7583703085) (lf 9371765730346996776988) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300559) (lf 9372081008709192351820) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091597) (lf 909804095509151756) (lf 139104396091597) (lf 139104396091597)) (node (lf 3244363) (lf 1099008059235991590) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 11275534480) (lf 3539287) (lf 1098989367538040882) (lf 11275534480)) (node (lf 64324987412501) (lf 9298113862040845713436) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448525) (lf 9372026973210245202010) (lf 14027448525) (lf 14027448525)) (node (lf 16577896691) (lf 111060070252556) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161240211) (lf 878285499884830736) (lf 14161240211) (lf 14161240211)) (node (lf 1126004373065261210) (lf 9298140884738121613342) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804250415315) (lf 2105364) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554793) (lf 9224317870850037137422) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 120409073868947) (lf 6715398548333900709904) (lf 120409073868947) (lf 120409073868947)) (node (lf 1450145) (lf 7600896323561772761134) (lf 1450145) (lf 1450145)) (node (lf 1126020317460381850) (lf 134151224066098) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1056893) (lf 1126010965704917012) (lf 1056893) (lf 1056893))) (node (node (lf 161631833538599) (lf 8855401009271242670104) (lf 161631833538599) (lf 161631833538599)) (node (lf 129206509478091) (lf 9298059835337991585850) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642281) (lf 16510099574) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244331) (lf 7748515301152875118618) (lf 3244331) (lf 3244331)))) (node (node (node (lf 42334217707533) (lf 3260771) (lf 9076707919149887209540) (lf 42334217707533)) (node (lf 65424633258023) (lf 8043537107742221467678) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410953392339) (lf 137449759055994) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028021) (lf 909805195020632078) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47832447049751) (lf 1135014318951071772) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091067) (lf 9150404808059149271080) (lf 16980091067) (lf 16980091067)) (node (lf 1777753) (lf 17248206870) (lf 1777753) (lf 1777753)) (node (lf 67627146502203) (lf 1125982378402168852) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 85837127663781805736230924) (lf 9372080975723843518480) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 116561655931074) (lf 9371873826633658515502) (lf 116561655931074) (lf 116561655931074)) (node (lf 6376054863) (lf 1157559257807093828) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 693636809342795798) (lf 3547567) (lf 3547567))) (node (node (lf 7315267629) (lf 8043492070646436053020) (lf 7315267629) (lf 7315267629)) (node (lf 59928551710733) (lf 8855419042361449857082) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117024664621465768) (lf 9224011624975863758860) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3424565) (lf 129749620244518) (lf 3424565) (lf 3424565)))) (node (node (node (lf 918828892453732493) (lf 3178869) (lf 127556637229126) (lf 918828892453732493)) (node (lf 3825639465) (lf 8043591150937750011934) (lf 3825639465) (lf 3825639465)) (node (lf 46734814781461) (lf 1157559254048997388) (lf 46734814781461) (lf 46734814781461)) (node (lf 1684415537855774774) (lf 84671925010446) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 963870386419859607) (lf 1135017070347386952) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341855) (lf 8855419032465845207080) (lf 8523341855) (lf 8523341855)) (node (lf 16711885013) (lf 10335035418) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 115454224154644) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798358) (lf 7895918115857467949080) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1035945575865442498) (lf 9297996781644673400884) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 778333) (lf 1157552661139882058) (lf 778333) (lf 778333)) (node (lf 3408153) (lf 10066739222) (lf 3408153) (lf 3408153))) (node (node (lf 11142112670088899641358) (lf 7822203199355556839452) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 936861435992506508) (lf 9372026963314640552008) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727060930637) (lf 82472767504396) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211591) (lf 1107994367903711270) (lf 3211591) (lf 3211591)))) (node (node (node (lf 927837191354310794) (lf 3244411) (lf 135253487173706) (lf 927837191354310794)) (node (lf 4094124083) (lf 9297996769550045495326) (lf 4094124083) (lf 4094124083)) (node (lf 134154915848388) (lf 141297310679060) (lf 134154915848388) (lf 134154915848388)) (node (lf 9372063017957968363734) (lf 7453367389375915655182) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1270046982769180699) (lf 7822104113566684741648) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 466993) (lf 9371864818334892130348) (lf 466993) (lf 466993)) (node (lf 67626072629275) (lf 141303753916454) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243728991) (lf 909834881834975252) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 270365) (lf 6862999526919656341528) (lf 270365) (lf 270365)) (node (lf 14027399367) (lf 7822347328837284118582) (lf 14027399367) (lf 14027399367)) (node (lf 2105553) (lf 1157562557281550418) (lf 2105553) (lf 2105553)) (node (lf 3440927) (lf 137449020801046) (lf 3440927) (lf 3440927))) (node (node (lf 11879702701) (lf 7896044218846057807900) (lf 11879702701) (lf 11879702701)) (node (lf 122609439694991) (lf 9298140911126400680014) (lf 122609439694991) (lf 122609439694991)) (node (lf 1135039063399416012) (lf 1098955282677284876) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3391821) (lf 16778215462) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 109962438312080) (lf 3490139) (lf 15570108466) (lf 109962438312080)) (node (lf 16443187381) (lf 9371909845535072895004) (lf 16443187381) (lf 16443187381)) (node (lf 14027432137) (lf 9298276037806919712880) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 9224317869750525509644) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 878301992559493136) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124085) (lf 9372080983420424912926) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068499) (lf 137447141023764) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302006923448) (lf 137448483930126) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8043618172539944263818) (lf 7822239221555506102288) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1614019) (lf 9297996778346138517550) (lf 1614019) (lf 1614019)) (node (lf 6241869853) (lf 141304022384690) (lf 6241869853) (lf 6241869853)) (node (lf 2105597) (lf 1126015363751493652) (lf 2105597) (lf 2105597))) (node (node (lf 1450153) (lf 9372080980121890029592) (lf 1450153) (lf 1450153)) (node (lf 129206375243915) (lf 9150503897146556252218) (lf 129206375243915) (lf 129206375243915)) (node (lf 1621357445551554600) (lf 1157560360539963508) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3391789) (lf 108861986488346) (lf 3391789) (lf 3391789)))) (node (node (node (lf 95117487743115) (lf 3211625) (lf 9224317900536851087428) (lf 95117487743115)) (node (lf 93696104730989123407855638) (lf 7600833264370896437278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 133605361377491) (lf 1157509776025010188) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863540) (lf 1098956382188765198) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 87421443301523) (lf 900827139132686376) (lf 87421443301523) (lf 87421443301523)) (node (lf 12684992669) (lf 9297996775047603634216) (lf 12684992669) (lf 12684992669)) (node (lf 5973401625) (lf 1157562553255018518) (lf 5973401625) (lf 5973401625)) (node (lf 13946306040904549089338) (lf 891797393312530452) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1302559) (lf 6862891440528599253016) (lf 1302559) (lf 1302559)) (node (lf 1468220762757857351) (lf 8855401021365870575662) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6375989279) (lf 1157540566243360838) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 9224065673668950442006) (lf 3244303) (lf 3244303))) (node (node (lf 11879686285) (lf 9371657643955939688476) (lf 11879686285) (lf 11879686285)) (node (lf 100344827939109294114897932) (lf 9150666026733141884986) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 76969169551372) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 891820483057057830) (lf 3522871) (lf 3522871)))) (node (node (node (lf 43433863553039) (lf 3252619) (lf 134153707094086) (lf 43433863553039)) (node (lf 8120639529) (lf 7822239229252087496734) (lf 8120639529) (lf 8120639529)) (node (lf 64327672045589) (lf 88520215658510) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204444672231) (lf 891790796242862094) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10330428900450345598996) (lf 963883583041880142) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 17114325179) (lf 9372026945722454507560) (lf 17114325179) (lf 17114325179)) (node (lf 16711884953) (lf 1157562553523453978) (lf 16711884953) (lf 16711884953)) (node (lf 68727329366109) (lf 134148203528212) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122606218076311) (lf 9371657641756916432920) (lf 122606218076311) (lf 122606218076311)) (node (lf 57729259987013) (lf 9372026952319524274228) (lf 57729259987013) (lf 57729259987013)) (node (lf 729169) (lf 1157559258209747018) (lf 729169) (lf 729169)) (node (lf 3522841) (lf 7748515298953851863062) (lf 3522841) (lf 3522841))) (node (node (lf 104465417232526) (lf 6862999529118679597084) (lf 104465417232526) (lf 104465417232526)) (node (lf 44535523139655) (lf 8855401037858544992332) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788193594314408012) (lf 7748326142271943819276) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3342663) (lf 1126010965704917030) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10035389081661512728588) (lf 3391869) (lf 135254024044626) (lf 10035389081661512728588)) (node (lf 4228341811) (lf 8855355976573503766558) (lf 4228341811) (lf 4228341811)) (node (lf 65426915254343) (lf 17247289364) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372063017957162926262) (lf 9076680867865308987406) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 102815008792731) (lf 6420169578360718196752) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564861) (lf 9371927868729675431980) (lf 1564861) (lf 1564861)) (node (lf 138003676356819) (lf 108862456250418) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711704186634616894) (lf 1126007667169984532) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319069) (lf 7896026202248525037592) (lf 1319069) (lf 1319069)) (node (lf 14027399365) (lf 9371900852629469298742) (lf 14027399365) (lf 14027399365)) (node (lf 1925351) (lf 1157560359734657128) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 891797393312628762) (lf 3211559) (lf 3211559))) (node (node (lf 16174686381) (lf 9297996768450533867548) (lf 16174686381) (lf 16174686381)) (node (lf 999913480378728590) (lf 9371909876321398472788) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1135039063399170220) (lf 909804095509250060) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3162451) (lf 945863679390810162) (lf 3162451) (lf 3162451)))))))
set_option maxRecDepth 524288 in
private def p32899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46ba8dcc7230e3e1e842fb85f90e3a2e343908b910b2a2dc42cb8abb066246be0c286449b07355c6c1871d0ada143c6b284f117111e8618a830f235e1e848dbc6230445327664e868519211e868db85d50e3a1c8c5c6871f17261c4c01781c915ca07bc15681bd0f3e1e84397873310962214374855d0c0d46de8d785cd0b9e16142bf85d50e3a1c845c88723171a1c7c5c987130aee0c6c187813d13de14ac15786e910fe1cbc42591ad0c7a46dc8bd85ff16ea06142068abb03e6165c30551af8b0a1c743908b910e3e2e4c5a8863f0c4e46bc8d651b78e3a0c1c187829516d21c845c88723171a2dc42da8595236b342c1448d82a36703cc8d8c6af19bd36866d082891a3146be01785d50e3a1c845c88723171a1c7c5c987130ae6072457285ff03de0ab40de83d30f4211dc3998b7f110a189429186e8a35b326c0048c56a3570c6c187813c962b1c744638cf5234e2c548d4c097000d2c5667a871d06320c1c0138c7103b2075458a51a7861e0c1c3948296a233188488c51a5851243e28d1c027024546861448baaa2331c7c38e86cb0a161ca23c3c78722320d128cfc2350e4946762528356a337025c8ccc027000d465e0da9092a32b1c742a8857a82230b74088816ea32716bc35049cfa3260a9415089cea327272415689fea3231c6425e852f0acd0d5e1908356a31f0c1c2b6816e820f041c0818006a31b0aec8c5c17f027146262b386ff1116208a8c3c2bb02fe041409c518182fe46028c2c05f00ba25328c1c6190b1146062a2857a823f1354239411d823e000408e516f863e10642a2916f0af60e5426a8338a2ff08e411e8de89893311c624831ca2fb1874124517b86620f5a30ac7230c2945e61ca83fca2ef254c02d896ca2eb1f1417e50938afa424c0d7517383aa064a8b7c41922de15ea8b8c31f066d45768ae82fca2df0dc41fe467f8ba6162233dc67b0b0219fa8b6c2351dc145ae011804ea2d3187433b50ef8e6e20ba3a7d0ef0e9d459e3988868a2cb159c3b588811049458e0bf804d02754586440880a90571cd44158566a2bf0ab429385dd037a0efc3d187fb905a1fea8aec7c311172234445515b872a14428acc8750e9d455e44087b4a2ab136c34f515381f64546401876190be1d828a7c5cd0bf945362d986a0a29717342fd51498ba20f523dbc137043a1db443587b6a28f18742c4416982fa05a28a2c5cd0b11450e2bf86d4a2830f941a1513f8e6a1f2a89ecc7d18fe0c7289dc2d905254446888874ea2731d8c89bc8470f3144d62e581aea267172c1c790cba19606c2898c5c5036144be0be82dd02d144b63f78802a227422c3f64781890e444c1a2473f80ca1e04241c85f0e7d11f6241847d0acd1c0e38a8702a2571c5c29582fd026e1f14894c8810ed5449e38d8609224b0bf442788510f91178638b871b0bc1448e440884aa243200c875c85f10ed2046446881090b722343fe472b8866201c318872b10b51e4e3c9884390e6210a85ec1d5217a06ba419d0cb07211d4687f81928d6f20cc2be46b3908e1d42087c56d06360c1c0878513012a05b2356c319060e076a355c71f0e3a1aac35686b30d6e3072358c61f21d51aae38f871d0d622ef43558bc88d631ac43528bba8fbb20843ee479d83aa06ca396c72d0f39447e2e58393219606ca88ed0c10685446e3968786a2331cb43ef473d90ea1cf288bc4a501b142be1f290ae8e4b1c940cb4b8b8e461c842cc859b171544563eb8346a22710d43ebc7d7222321d440050af8b8643323f7c85f0fdd1ca638f871d061e0c1c857872905261b42887c47316fd443622a88368e531ca468a50fd8e461c7c87e510b86460f2419c5109862a0c3c1115107824e03e2882c6270c4a43ee10690f5a1ee10ca879c821100d20de2be8433106e201642388048e5343d485790f30c3218743948d6c971f0dcc2da47299b2a15b428890fb060e0c5412384e1171e1ca441b857d220a17146c251058e461c7c2fb9103878e44061e58d35001631525c7c7210e3e1ebc402820b171e10ca87fc57d0efe21d441950fd878e17da87dc2371b3143ce857871f0e3a43ca87cc435041e43de40388210f6143d6857871f0e3a1884879d0b10d9943c611b90e2a1df21d43d550ed846e43562be90d5041d43ae390871d062a0c1c33b8679094e0912874c43d000d2e3e314862b171d1c963bf87250f56083a873c20b0f564396392877f0329438e11a8cbaa1c308dc10750df906e15f286ed0d50af9436e2e190c4a12342443f750d9842e435e2be820d21ab20dc869c8470f5d434684a81b0a19f0eac8624b4d8c9e2d32866d0b70725432e3cd90c990421fca863c3b10721431685b8390a17b1e54392877f032542de39387eea15f16142bf90af106e1ca43d790b7217a336a861c347218342943f647d190e61f4285fc7210e3a128c33b50bd9a2a42ee143820ea17300840438072a16f1c8438e82250cf242d66cc82371a2942ce19883d4a1630c3c1838292a15f16fc2be50ad847a06522c3c5872157008400350a98afa0d1c853c833214b21d43eb50a38afa424c0d9479790be1e5a850ccdb1aba13cc6b647278e4e427e41a857ca13b06ec1db8af0a137161c2c29099894a112a84bc5db0bba305284ac57d21271e5c848c85f1069423e0cb908d8f2a422e43a877ea11310440f985990c11) (ReplayFast.packedGroup 6 0x1c7c5c9810908de470c6c385d716ea360c5b488c70ae60c6c18a847301d6025400380452359360e38e8723171a1c845c8804316e21654237871f17262b942ec8d791713069c0c441098e3a1c8c5c687211722010c5b8859508221c7c5c988c70e260c6c18786231b0616d42c0863f237e2b940f785d9055a182c425872f10fe1ba4295851d13de2e2409c91870212001a8dfcd830e421c7c39180430b6a160431f91bb830a16f2081c02f0e3a1c8c5c687211722010c5b88595098e104438982610d2a21a4398810302f21d1c4f78047124207d40424103805e1c743918b8d0e422e440218b710b2a131c38f8b930e26472408185d71242012c5ba4d838c461c743918b8d0e422e440218b710b2a131c237871f172615dc6bc85d90bae2b945ba8d8307b600bc025804d124227bc8df81029b071c743918b8d0e3e2e4c23787211722010c5b885951af2175c5ba85d915ca188c5b484c708d646ec01783c9009601346c1892113de1864081863f04be475a8ddc71d0e462e343908b9100862dc42ca871f172611bc6bc85d915ca0c6418781cc96d31c7402188c7066e1c7c38e8b930e422e445bf86250e462e340218b710b2a11bc2bb91bb16ea0f6c01791d1239e2da46c351d18aee11bc38e871f17261c8c5c6804316e246ec5ba83db005e1c845c885951af22da62ec8ae50096013449089ef16d246fe12f825b237e2aea8e7c7230e421c7c31e85810b6946ee2eb83291a5946be049800697030cc423b41038e3e1c745c982af0a561c8c5c6841503ea05ec3908b910e260c6c0814b698e3e1c745c982af0a561c8c5c6841503ea05ec3908b910e260c6c31284c302071a5443388690e5e1cc43b58747104e04d4040856701da052402c918f14c9010e38e8723171a1c845c88b810b2e2aec38f8b930e26474c00a8013130a24840bc841500862dd42eb8103005e02143a5873510a6181a081c71d0e462e3438f8b930bae11bc6288035235d010e38e8723171a1c845c88b810b2e2aec0098921002a26148ec91d308de15dc02183db0662040c5b48ae5006646be8d589eea21f00ac0034b698e3a1c8c5c687211722165c55d871f235e46ea081c71f0e3a2e4c3908b9116fe18942378723171a314462b85d90c8a061457240438e3a1c8c5c684150e422e44265817908de1c7c5c988c70e260c6c187802f010a1d143a387490e5e1cc4399876b10fe1d643e4882901c605444f7804d008604e45728007012e040c2ec82ad221e343c5b482890dc50546057871f0e3a2e4c389856d06360c1c29582af0ace04d417e815101da05b45324b8188de1c743908b910e462e3438f8b93118e15dc2b991d50bb2175c5728b7523be476c8e883d507b60094017804b009a24844f7817b03ea14ac157855f0e8a1cbc3b58135026e473c23884bd170210e400351df8e3a1c848ec8b90a3bb011400351db8e3a1c845c88b7f09861c7c5c986250e261a5443687330f1a21a439887470e462e348ea85d716ea1764572846f0aee474c2af83db070a35f40ce864523af061455d455f805e012c490817b0abd4756237871d0e422e443918b8d0e3e2e4c3898d7906f60e148e991d5109a1cc443491d923ae2dfc31284c30d29475e38e8721172211bc8ec8d7906f60e143918b8d23a6475442687310f16475c2658985002a067455d51d984be098455d80151309475e2378d7906f60e1438e8723171a474c8ea884d0e6221a43908b910e2615cc34a862308ed4756237871d0e462e3438985770ada182c2068407082a2dd45bd892107b6021c20051d383e607d455d801312414746237871d0e462e3438f8b9306622dd42eb83851af1473e076846f0e3a1c845c88723171a1c7c5c987130aee15cc18d830f08ee04e431189ef0d2a472409388690bb2175c3988ae516ea1d1c1ed804b12421e860fa855f882a0212237c7a10e3a1c845c887230e3e15cc2fb855f08de130c2638b7f16e20cc423851cd83ea105430551cb85521ba2237c55f0e461c7c3d085f70bf21c7418d830f221e11bc4f7804d027911be23785d50e3a1c845c88723171a1c7c5c987130a560abc37491c910fe0bdc12f82610e5e2aec4c2884b0c1600542088b70a21f1c743908b910e3e2e4c2b986230c4a443a8e4c2af0a561a5437491c190ce3686440887e8abf470c38e8723171a368455d81f30e422e4412f846f0baa1c4c8e086950abe182c8e3c84d238b1cc43c5819ca3871c7c38e872117222e4c18a830f0c46189c1118b50a3831c743918b8d03e61c845c8825f08de21b48dec7330f1a06726d0c7230e3e1e842fc87211b42186c8de47d390421f4a6d0c71d0e461c7c3d085f91b4246fe0c28b509b431c743908b910e3e2e4c58ac6271b2911be3d0871d0e422e443918b8d0e3e165c55d846f162a186c8df85f8962b1c743908b910e3e2e4c3918b8d0b2e2aec3d085f9030a2d44313846f19ea2c5488c8da116d146e602c81de88df1c743918b8d0e422e442ca8b710f421c7c8dc85f90bee11bc1e9833123771c7c38e8b930e422e445bf8625235911be38e8723171a1c845c88597157606142374d718e6e1d7a237c71d0e422e4438f8b9316a2189c6b8857308de34dc5bf8457193546e639187a10e3e17e48dc91baa37f1c8438f91bd830a18fa8ddc57308e21c743908b910e462e342cb8abb0e3e)) (q (ReplayFast.packedGroup 6 0x28a460680430cf612f43268255059e33746b98d1b01e203bc8828bc30d22469c43882410ed31cdc3df414da3b602bc01787230e3a23ac18d830f060e001c0108023004a05348c78a29153a478c8f380430192303429d91e50e3e1c743918c23055e14ac0bb8713061e0c1c09a87690ee21ce439a8773110e055c37282c90d4647a614c8bc2a3cf1c7c38e872318460abc29581770e2615b416791e7026a1da43b887390e6a1dcc44381570dca14d43518515182d479e38e8723061e0c1c8f247b9911a1ee28f2c0ef05262f0a8f1c71d0e461c7c611872118420c5418791e18c46189c1118b5ea3bf0c6c18791db012604e20a6c31b061e05328edc31b062a15cc0755165a2ca04d28ecc7230e3a15dc18d8319061e0f5c1ce802900560e6460b80910276463c5fd893314522a7402e80f118c1475e416875ca3ab35341af8d7aa3970abc09b4d198c4e472a67acd1919ea0c541838cb9048a283a5e7c7230e421c7c31e85850bf12b16391871d158a16545e74ac58e461c745628bd6a3a7470c41151d18ace473e3ac886b104d1cce3998748a38722343b951bf81ca2da409b51bb8f56217643a885ca36b0a2c86a51ad8e421c7c38e86170cee19e431f8479044a0844891c43121ee082a5f2c7210e3a2f92871ccb31a1e0c5418382491b1608e402150918e421c742c7867897db008c8c74be98e421c7418a8307048a091c30b858f17cb12b433b4bdd807e001a58acd451ad212146c54ac78e461c7c38e8ac7162a308a5e7c59b15bd2e8e69c83b11ac12b162cb8ac496eb2674326899896b31c8438f871d184a19346084b2b8e3e1c742b68307063605c454f8721184a1c4c2bb8573070e31a46948d4119622f640a7835d0ace1a548b38826962b176c5824ac78e461c745634af79a36438c67b4ac78bae17745804a83870a0cd2507c2350085262e39b874c8f3f050463441018e3a040456387210e460c6418a83070f3e16dc2c581db048e2cac02188dd831e33ca19fc33f109b429c2be479f8e421c745f6872317d2040456385971af50406426802f0e3a23743908bed0e3e2fbc3918be90e2604045e784c7082216543cf8af7030a2d6419a86270552096c34a88670e5e1ed410c87b71afa46b42da47b78e421c7c2b9863f0c8a186c238479f83de176415681bd0c16448c3cf4101909a00bc38e871f17de1c8c5f48013125605ec0fa8415010a1d14397879f02022d640c28af70bb20ab40de41018e3a00544c5801312561c845f6871f17de189c080428382ee1eda0a6c02302710406390871d17da096c38f8bef05521c8c5f481f502f6213446e871306360c5418783070996053404e8a0f0272008c58a872f0f6a21fc10c810105fa1f1c39888690d22191c08380071746024c10382490085040638e871f17de1c4c5ba8a8301fe04045d18be5050614743724b758e3a23741648b74962b1c8438e8bed04b61c7c5f782a90e462fa40fa817b11ba1c4c3e282fd020e001c5d180fd05922a0a0a6c7210e3a2fb4265825b0e3e2fbc154872317d210540fa817b109a00bc389856d06360c1c10e87b50e5e1d143ab87c50102038417e8059015e05340b88a82909b1c8438e8bed0e3e2fbc3918be906360c3c42685950b2e2f3c5638013125642440bd8b15030a2d64154813d141e096c00a898b09960274072821d22ae1d5a58ac71d0e422fb43918be9109a16545e78597158e004c4958b150e3e2fbc18d830f15ee1764628803317b9424638e872117da1c8c5f4884d0b2a2f3c2cb8ac7002624ac58a871f17de0c6c187862716b2061457b8abb17b921368da884c97bb04f4507484da376424438e872117da1c7c5f787230ae616f4426862517ba0e1423b484da1221c8c390871d109a2fb28ddd0910e3a1c845f687230c4646d4426cac70b7a097c38e91bb12561c8c38e8be9082a07cc389819d0f161cc44268608a3771c8c38e8be903e61c845f68713002206744c5878d09961ccc4368694a36b069c84851ad862a0c1c2c58cf51b3e091c11b8042a123313c0048c90906320c42be4d83897a1a525c8c57d21220e3a58ac7210e3a2fb43918be90e3e0c3c18385ff162a17dc2bf85cd030a16dc56382950b2e46d45d14b158e3e1c743908bed17de2d645b88b1496eb041c5d14b718e461c8438f863f0b0a17da5b4c76b11021d5a5a8c733109d2b9626591c8957704940da85d90066015c62849e58e461c842db80150b69248639187211afa157e0d385bc88df1a541b6886d021321443f34103814a027c4f240438e461c8438f871d0e2615cc5c98b8d1722010c5b88411098e16545b4810902062b940f785d90c16213439887e502a3157c1b641038e3a1c8c5c687211722010c5b8859508de1c7c5c981030c4e2d440a88b750bae35e4463c7230e4246ea2afc32708ed054638e87211722231c4c2826102f2010c5b884c70e462e342088abb005e013402589ef124207d42af87450e8e1d2439787310e661dac3ac87c9105205440714abb8e3a1c845c8871f1726040c3138b51118e26141308723171a010c5b88595098e1044237857707b60c9c0c2836d15761fac0f9819d0e6e1e42081c71d0e422e44463898504c204243918b8d00862dc42ca84c7082211bc38f8b930e2615dc6c386950bae21b45ba87330fce0db4081832707b5231e38e8723171a) (ReplayFast.packedGroup 6 0xda2060c1cd158d01f6034872f10fe202c38f871d0e46308c157852b007e23ac3908c210e2615dc5eb84c700fa300431286e90baa0cdc1ed810106522b1c69b84650c8a0614089407f8baa15dc18c830f005607341ec8ac7020101f6034872f10fe1ed438f871d0e46308c157852b007e23ac3908c210e260c64187807d022603045af862704b6346404e86e5043217544cd8153000e0554013807f06d3073458041558d461c74391830f060e0a5c1448bc282a70c6c18a85730f7e03aa089c03f0e461c744758721184215dc18d8319158a16f46588c4f024e006c66980910223009c8d740c180d21cbc43f871f0e3a1c8c61182af0a5600fc3898577030a2c0488486230dca1ba42ea8ac702020f6c23586a300d21cbc3b5871f0e3a1c8c61182af0a5605dc2b6830f060e0a545e186af182e144c07681bb026901fe38e8723007e15dc18d8319012224cc0198c4123d630e203ec0690e5e1ed438f871d0e46308c1578721184201f45af807f0c46442203fc71d0e461c7c61180690e5e1c8461082af0f6a01f45af807f118e06145628c9080ff1c7c38e872318460abc034872f10fe14ac38986e902ee1dac8e581bb160101f6313825b043901ee0c2801a80d31c7439181770e4230843ab80691336132c13080e280d315cc18d831501d6219c01f871d0e421c8c610871300fe303425e806912660554007801115be16f412f8c4f19221a4c093807c80d31c743908723184201fc606807b16be0da4034825f02262b7a034c71d0e4601ec5af807f181a1f140bb871f0e3a1c8c61182af0e26219c1b482fd104a044c18a80790e3a1c843918c21097a23ac389830f003601a400380c10446188c34840698e3a1c843918c21097a1c7c611852b02ee00fc38985770ada01a454e853b05a6159c5a5840f081204045fd91d900da0e641ba83fc80d31c8c38e856d0636031402182c5059a2f0c5a580690221044e18d871d0e421c8c61084bd104a1d1438f8c230a5605dc4758713002a2f5c20985672322020c29d8c1700b22a7405f918f0226001a03fc71d0e461f1438f8c23055e05dc3908c210e26031c0648a9d0086095416782fd0e3a1c8c03d8b5f0eea05dc01f8721184215dc18d831900fe0da4499800f012205542de80591922313c093815286d31c8c38e81f103da2b7c0c28b0080ff1c8c38e8011002a24cc0f88ade80f71f143ba87570e3e1c743918c23055e05dc01f872118421c4c2bb831b0632096c8f2899b00f6156425e84c7181a2f5c8ed80c701922a7402182cf05fa056c02c809112661c8c38e81f1002a2b7a03dc71d0e461c84610875723ca266c12d871f1846189c433874502ee23ac389857306360c54348869506d202ac0758c010182001c03d815512661f8c03f80848fc700fc391871d081e104c0808bd70662476203fc7230e3a0c6418381f103ce2b7c5a5801517ae104c8dc807e82ab003c0088ac480f70c6c18a871d0e461c84610875723ca266c2b9836901d6096c38f8c230c4e1c4c43386910f8a1dd41578177007e15dc18c812700fa303406380c9153a010c167815305fa016403d87e280fb20943ba871f0e3a1c8c611852b02ee00fc3908c210e2615dc18d83190c9a010c0628a9d0a76159c0aa805900fa1f8e048893281831c743908723018230821b4c71d0e421c8c610825b0e3e308c313871310ce1a4434a875723ca266c1088c3d06d2326a060c0c301823034326804286d31c7c39086450ae6191c41287e30e3a1c8c611852b02ee3084389856d0f6e0c9c2358c8f23de0cc45eb8ac5001e24cc209856706d2120419d84af181947be38e872311d6040419a8035002224ca61ec03f1879479612d81770996027407051bf82f214ac04e91caa36303c48d84c9d993a326a3c6c8510f1944160bc91be99eb128c1244ced8e421c7c2358cdd8c3618f2639c09318c7008c0034bed90d61d623e3c7c705f9053618d802117d9040e18d830f01fa04e201fc7230e3a23ac3908c2118e600fc003809302062a7406580cd0086303433d864d19ba33dc68d8729234e368c1458bc282071c743918c73029a266c057872118420984265817902061cbc3ab80e282071c7c38e872318460c3c63988eb007e001c049831b027228a4157852b029a266c0818623012a05e401787130ada1dac43f81350dca03c43518513182d00fe391871f0e3a0c6c18c83070042008c63181d9231e2d2c54e805b1266010401f81010bfe2b1c8f58cec82071c7c38e872318461c84610857306360c5418780950126088c239813916be30040818627193531ce38e8723029a266c4758315061e32dc8f28c63000e33d411187230e421c7c38e85730ada0c541838c73048a18f402180b5181a10e42589091096533d639187210e3e1c745af91050e3e1c743918c230e4230843138cf4a20b18fc639c7230e3a15cc2b68315060e185c30d824d09664412631c71f0e3a1c8c611856d061e0c1c0108023004a318c39482990a2a31cc5e186af182d479665b871d0e4605344cd856d06360c54183805902e2479454e51ed86f616d28f5c7230e3a0c64183805903b207545a551e780be31ba8f2c0b1048a010a8f1c17901ca02148efc75910d61d1a882cc0d016a010a0a6d1db029a1efe05787230e3a1c7c611872118421c4c05f91df0186030404a8093153a))) (q (q (ReplayFast.packedGroup 6 0x304187830705260c6c09d873118aa336c0938c968e631c7438f8a2d144e1cc450040c18e3e1c74060477d8e3e1c742b685150a22173431086cc8e6f1cdc3be480b8e3a1ed43e2ccdf0512331a166c21900520164187831b018e04ec31183210e461c8438f871d0aee15b4183880b0afe161431e880d0baa17fc2e683d722f6145414c8ced06a60d54033806b00da0ee43e2884b059a312c61f8c4d035213cc5de484b8e3e1c745828a4315fe46c457642cd82ee00fc0f487210e3e1c74389857306360c5400c80eb0192010c42584150066020c5828b030e960abc89f82cc909700fc390871f0e3a1c4c49a8937125209542ca84c72391203601483210aee0f640808113158e019c6ac8c5106a60ecc1ba8d2c901700a42bb839f07b204045638d84873f1c8c38f85f884330c3c18d80c702761c8c38f857706320c1c0488219005a044c1ce8399073e077c40585f91b09202e187831b027600fc38f871d101628b42ec89d090170c6c8c785770632024401f871f0e3a202c2ec8937169e2ff4019805f1871202e38e8a4315fe03c466d41138e461c7c08085ff158e044a3e2c03f0e421c7c38e8713145628b448389d1140226fc4e7817b082a07d42ec82c910162714406887f0e5e1f1442582fd0c1609842ca8949002a2812406c71f0e3a28b4389856d0dd21b8c28e86a30a2a289a405c59704be1f8e892860a8f7f00fc390871d178e165c56047b581e603bc54c47758c2e424210cc0c7061e0c6c09d830706320a4c01687230e3e07342e785f7073a1c7436881df07722fa402188dd061e0c6406381cd005a173c87e87b70aee0c6418d80910e3a061410c890e87731c741dc89dc86d30a340d8421986320c1c18781cd018e00b42e787230e3e17dc38e839d05261b440c28be9008600fc0fa841502f60c3c18d813b06320c5418381df06d208641dc87751986049c89e47758e3e1c740c78add15c22b04398c6af1b390ee638f871d169e2d1c8d98b2084331c7461c8c4118ba30fc0ea828d1641031e01f87230e421c7c38e857706360c64187830700fe009c048813d018e0404206811316e217fc0c285f70afe16142e681df052a16dc5f480430cf208640bd81f506d200d46208c45046e31621b4c03f0e421c7c38e8a2b145a28044e28255054a0b142cb9126843300fc390871d126a243c48e8597031e33aa089c71d06320c3c62881cd0226241c01d8914822700d401b89d0818f0c3c18d802b027a15dc18c802701220c8439187210e3e15cc2b6830707b20f5c676811322f608642fc807b0c7e160430c861706aa143c14a84b3023a031c00c4219864215dc2b6857f07fe0d4a0aacceb1afe08dc68541138aee0f5c034c32106ea0cda01fc7230e3a0c6c187803f00d204f451440c18b9a1b42034c71d0e46030460083b913361c7c611852b055e01a43908c210996098404d811280fb33341db8c3e80d301f403480af0e461c742b9856d06360c5418380ed02da2a7407780f11786305c28a86c90431030603e8069015e1c7c38e872318460abc295872118421c4c2b9856d06360c54183862509860304076816d153a03c460b85150a221a8c21586e511061cc44068463013e0552060c71d0e421c8c610871f184601a405782af0a5615cc18d831502aa130c0bb8261013e030203ec07d0e461c741b48c17005601a43ba87230e3a23ac00347758a1a02bc391871d0ae60c6c18a810f01d62a744cd80b10cdb19d4021436980fa00ac03480af0e3a1c8c47585730ada0c6c18383690a6214d42978bfb153a30340b883f5235212c21b4c71f0e3a1c8c611836917861abc336436986d21dae187830705290b3612a82cd05f919d618a8307048919b603e80ed07121c7c38e872318460abc295872118421c4c18a830f09f6206439c887d23c21b921b4c4e100d202bc38f871d0e4615cc2b6831b062a0c1c2e886cb0c3a188412484b30086303405a815480fb01a405787230e3e1c742b6831b062a0c1c0b68a9d00fa305c07883b9133602c4021836919be17448be86ca86d31c7c38e872318460c3c18386a30d5e47a2089c177018304cc3b5872f0eae039203ec069015e1c74391857306360c540aa81130e3a1c8c183856d00d202bc18d816d153a1c7c2b980b301623034021807d06d2300421b85130966174433686cc80fb1c743918113018201f46008369813e31ea089c71d0e460c1c2b68069015e0c6c0b68a9d061e05140778bc306d230041dc899b013e044c3518298877301a405791da86d31c7439183070ada01a4057831b02da2a740778bc3018215cc18a821980fa0556075899a80fb1c7439183070ada01a4057831b02da2a744758573016602c46068043086e12cc33a807c82a7470434841138e3e1c743918c23055e14ac0bb872118421c4c31284c30dca21fc44188870e5e1cc439a8757104a20343b8856708ca472c1dc8101072a2fec204840512662f5c009801115be266c12f80e481830c3c18385d1053101f6336858880d301a4397887f0e3e1c743918c23055e14ac3908c210e260c54187807d0baa346437491b716bd01f603e80690e5e202c38f871d0e46308c295803f0e4230842bb8319061e03041ed83270662300431284c308ca027c4cd8015039a0622060c101007e0c64187811301823142089c03f0e461c7418c830f0076) (ReplayFast.packedGroup 6 0x1c0a68a9f016209345c941318002061402740c98e3e1c743908c2508fa132c13080c5145a05dc31188ef0e260c6c2b683071922032434a809f10de3014416875d01c602bc098835b000e025c21e816d19a630740788a9e86b71c7c38e814d0046008454f879f19a504c638f871d0e42309423e84cb04c228b40bb86230e261a54437882d0eba038c05780c5019234a464888ef0aee15cc06383b9189e0e1c6a0809702622f641ad9199165511f6062871f0e3a28b40bb86230e42309401f8713063615dc2b98315133e03ac23e838700220054063893715c200bc0fa84150b2e097c04280c90e9612944168c1110de360a23ec71d0e3e03143908c25007e2f642ca82559922003469440c98e3e1c742b984710e6a3012062c71d0e3e28b40bb86230e42309401f8713063615cc18a832719da11f45ec84110b2a131c6488d6508de0db417782f704aa097c13087e10fd21f945c98ae1133e2234416886b001e03ac3b9886f0e8e24dc05780c9018a1a340428c11153e049c240815688fb1c7438f8a2d0e3e1c743908c2508fa097c1308ae1002a267a23ec37519da188c38f871d0e42309401f87130ae615b4347899f099611f42cb8ae1002624dc0fa84150eb21a4432384af182212345f78331180a027c6478645191112360bb8529006a02143a687490f9e2144417875b0ace12340714759807e10540fa871f0e3a1c8461284cb02ee21a4437886b105a1d1c3ae808501ca00d404f8bef0662301223ec71f0e3a1c84612868f133e132c1ba8ced02ee188c01f87130ae615b46488d650d2a027c434886f180a21ac4168331104e1d745f780e3081a14a4057847d0d7312c4608468f86ea33b40bb86230e3e1c743908c25007e1c4c0088015126e2b840fa84150b2e35946a086451afe1a3c30b88690c7a21ac198874717de00d404246458e3e1c742b9856d0c8e12142578c1085031c7c38e8a2d0c461c84612803f0e26084412d87b7064e0a044cf846f0c8a2f62237c4110b2a131c2374645802a062a140c7210e3e084431f86170c321edc6768645054e1c74612825b02ee00fc38984cb013a32446418ca50b2a2f641988bef16e214a43da8c93015e18142e080e10afa1d743ac8835105a21ac42f87cb0eda21dc17e813305021ae225ec24909791cd66488d2908ae359225ec4bd17251cc638f871d063615b4187830700520e74015829302de04ec5e486d1101628b2397c6170b1616222d5c5ab0b1119b62bb856d07fd0b3638f871d0e4230942b9856d062a0c1c25982491822010c32680b71975054e29591cb118e1ba2063c2cd018e0c848d78152873f1294069415382a62fa402142ad86420dd419a41538cda08943ba815319da0e7c0808ac7055a0e7e2bb83d707b6173c1cf42ad8e461c7c2ff90e282a708943ba831b062a15cc075830f027a19b4311803f0e421c742b684b302a612f439885d9055a28ac3978a1e8e631c8438e8b0315f21cbe3268730855b08943ba85730ada12cc311866d061e0c6c09e831501d6054c25e8179059a03b419087230e421c7c38e8713055a2374607809f016a300c65984710bfe0e7c198857f06a912f638f871d16b21cc460842ad8996094c0bc803f0e3a1c4c2b988dd0a560abc406809f0dd2165c2ca887f110e1cbc39a88670ee21a4409a864d15f22ffc56a8bd1006600ec2388013066224aa0a9c03f0e421c7c38e871312d225244ce899f13321f14156852b04aa176425e81530dd119b616680c70c460c84390871f0e3a1c4c2b9856d06360c6418a830f039a175409e80070126025c33680eb11d625244ce899f0a560abc374887f0e5e219c48780430eea095425989990f8a12f4348490f86360c5419080c7059a15cc003809301d6025c487466d859a031c1908007012619b465582250eea43c465448eb81b60c3c18c8321018e0b340038093012e23ac18d813d039a1754311803f0e421c7c38e87130ae615b448780430eea02d42598c11181e287c406809d0b2e2d6c0c28ad4921f1c8438f8573062a0c1c12486170c7e18f40c287fd08e123ae4758c76920f185c8d6844d0c7923ae6418be9141e31fa46ec52b055e1ba409988c7910e212e4168770901b098457247fd86ea00723e2c7210e3a2dd23dac03f0e3e1c742b9856d06360c5418384b321c603ac12485d700862d64608899f0e6302d465d42cda1620b321f4c3e9144e280407a89be87d31ed453c80f117790ee66278cd3024e3242166c0c706421c8438f856d059a0ee4289861b21d218f21dcc2cd018e0c84390871f0e3a15b430c86cd0ba218f48748510859b0b3438f871d0c321b3a166c30f063604ec38e857706320c1c1668219177a0fa4048918f124e29e40788c6100b6077c1dc43e98e3a08645de830f063604ec16680c70ae615b418a830707d2337c3e28ccd09e2334439880eb02da329c4c48a79016202cc0218cf517691f1619087210e3e15dc1fa83a3075215fc2c285cf06a618f439cc33107b50fa602c871d0e3e2f24157852b177a188c19d803f0e2615b418d830701e229e40b687310f8a35dc37284f309d621f46b1873907ea1ff45d4840707d11f1627a8c4d024e323a398c321012a186c84c42198f8a0a3410c42cd8e3e1c745168a2714021abc3e28219850e347a063c319061e0c1c063821900520b340e682930efa)) (q (ReplayFast.packedGroup 6 0xc3c0e683d9022504c61c2855e819b1e1c0ca40c9801e0164062871f0e3a1c84612803f062a0c3c0648c05098604c42ca859717b22b840098015019a24dc4cf817b082a020c130874910a21d6c07280a507f904c638e871f019230143908c25018a117c6be40c9826232440628d7d0e3e1c7418a830f019104c6098800f00b2031438f871d0e423094477803f0ae616542cb8bd915c20cc400980cd17de001c49b840d02f6020c3a687cf105e11cc21c843d1822307428d91908263003c02c871f0e3a1c84612803f06360c3c0108027027628b40bb81310b2a165c5ec8ae10026033400a8937133e105413084cb01061d24428875b01ca027c04e8c0516c20cc40c2811282631c7c38e800f00420c3c18d802702760ee451640c18efa0302064c2231a16085c5b0407f8e461c842c68b8e80f3163c098400f801e031438f871d0e423094477803f063615dc18c8315061e01e449b809100fe2f642ca892108fa0cd40258223031901fe062871f0e3a1c84612803f06ea0dec009847d15c2165c6be4079801e031438f871d0e42309401f831b0ae60c3c064813d145a01e41ba837b08ee11f46028d7d1936315c055859700662d845708185160901e638f871d061e0c6c064813d145a00fc20a8079001e0cec3908c2511de1c4c2b9831517b2006400d8595098e03ac0d383b906d6024c3f48007105a01fc42991cc819300fc20a81f502f6003c19d871f0e3a1c84612802f010a1d343a487cf10a220bc3f5875b01922f642ca84c706d5032600780c50e3e1c743908c25007e1c4c18d85730ada0c1c1ba837b08ee3014261814f08fa31c46be8d370b2e11745708567002a267c0648261029a038a23ec71f0e3a1c8461280c50ae611dc602845f862a0c3c22dc62907fb088c5b0414f9936321c64e84550b1e323c098c61f217d01261e48047804a0142008c09718c5003e38e871f007e1c84612800f0b2a2f642cb8ae1002604c2007c71d0e3e04c4007814f070a033438f871d0e42309418d857706320244009801115c2267c12f8179099601241fe8c0508b62c140238a2d013e03941adc35b0eb9116e38e871f17de031401f8723036a176c2ff8d871a5a116c64943fd818a15cc23b40498e3e1c743908c25099600bc0628573009601245828a2d05561234140c09f0a4a44120a7c00f019a00fc38f871d0e260c6c2bb85730ada0c641c3814f0c121054203840d126e2ff45f7809107920ff20a7c00f019a1c7c38e8721184a213c42a88510f9e1e440a7899f002a2b840f9c25f0339053e3ad886d185e350438f871d0e42309438985730ada0984265869301c6191c24780af0501033601f871f0e3a07cc0fa8ae1002624da007c0c50e3e1c743908c25007e1c4c5ec8411098e03344cf814f1afa324422d836d0fd220b44298609211207d4570800f126d116e062871f0e3a15cc19384610919053e38e871f019a267c39087230b7a003c098c9370aee15b418c830708f9033639087230abe1c7c38e8721184a1c4c1308bd9098e04c4057817901c61d74416886f0d26191c01f84110ebe1f3c3f5836b105e23bc18d85770ada0c1c634814f0ace116c1f3848b153e2ff460880cd02de443c1fe445b98d21c7c38e85770ae615b429f853b0a6a05245fe8c11183a334c1fe8509095d053e01f871f0e3a2f642088721184a131c057817904c2038c3af87cf0fd60db419387130eba20b44378695018a15cc22d848c82631c7c38e8bd9018a0c6c2b6830702e22a7c8ed899f026235f46348cb1029e05d438f871d0e423094263803f0b2a104406287130ae615b413080b3182212d4323869310d221b4437886b10a220b441387e70eba159c1b680e508be0c9c246c477180911f620081e10e3e1c745fe91e7169d11be416874a859b07d420a8080829b05c40a78a9e818b03142c986230e3e1c743908c250e461c4c18d85730ada0c541878307029a0dec166813d145a05dc237899f04c2132c34a886f105a1d7407180af08fa004c2db858b096a12f223ec1a7002d11be38f871d061e0c6c166813d145a05dc062814d070a164c3908c2511de15dc2b9831501d6279400880150afe160449b8ae10c7a097c2388095000e11bc01a8bef0e6245ea237c03f082a07d4042874b06b720b43c7819c859b03140a685930e3e1c7401f8713005e0b344cf8011126e05ec0fa8415010a1d2c41688530c110b3601780c50b26188c38f871d0e42309401f871302f20984265869510d221ac3a382cd0f4224da166c71f0e3a1c8461284cb04c205e431180c50b261c4c34a886f105a1d7407180af029a0dec391831b0ae615b41838087002605c42db8a9f0b1602cc140c4b51821053606281318e421c8c2af40c98e3a1c7c4cf88ef063615cc1878c73027228b404f8c0508e202542528007029a034a063c6170ced0316187831b018a04f409c802301da188c38f871d0e423094477803f0e2615cc2b68315000e041c04b8103020a024c5e48a9f183a03ac16682c902ea14d44cf86470c2e098426586910c7a2194238888d064e1dcc237815717b202cc1ba86b8818b031438e871f05022d8451681770c461c8461288ef007e1c4c2bb8573062a0c1c23e8261099603242ca859717b22b841c38013018e24dc01781f5082a02143a58749105a2144437875b0d22038c32380af0262) (q (ReplayFast.packedGroup 6 0xa2c3b6491180861c8438f84f1170e2e14354864921f1243e391871f007e30543548bb688831c8438e844091df138421a47878e3e1c743c3875d176a1a9c5d948eb99a6355c46ec5c709ee0e4a3c3c71f0e3a1e1c5d747278e4e21da463c7230e422f4c609859b15ad21a6390871d0ae615b4434480d8e461c84406487f99e6345411a8cb690db347c11a8cbe90d319d4258867a90cf11c431e410f8e3a16042bf871f021e1b2c36683070076160c1878293022e001a427c45f1afd1f9e3f38ca915ee08e4671483b8fba0d1a419c6bf224210d2405c7230e42202a2ccc5970b322c9a406cb491552166c59247c58126057406c410f821e36742e4879f0f89202e5a08aa70b2e2cfa220c441012a19d433d410f843236742e4810f044a193686a8d14821f043c2c78d4d1b3a193438e87210cf611e42e4803b0b0615fc2b68cdb0f8a129c2898d6d075213d421a83dd2229043e18c830703b61fcc2c9864d0b2231bc01d85830afe0fd41d48077021e001a3f9c7f30b1635ea3f9c2191b3a33cc2e48d9921da34523f5c7210e3a2c8458e8b090c9636623f0c7230e421f845c58b6d0b2e2dba3f3caf7046e08f465547e18e461c8455a8ab70b2a2aba347d0ff032919366ae868f0c9a31bc01d8319060e076c2bb856d0b1e0fec3d087210e3a15cc33a867b0962025c3b847c599e632dc68a87b785121ed611a90d48f3f024c3b8445f8e421c7422f464d8f3e1a3a22fc45f0c9a192c3248b0e8c9b1c74390845f008619345a247a182ba01da3cfcd991b3a00ec2c18007012e024c6b684f119e632dc68a823d091246923c8cd9f1ae633b469c478798121aa4605477d907615f23bac64f0d7d1dce23c83468ee300ec2c180068edb1c7c0218b630d4e2d9a3aec6b50d5e003a3a6c4e121991d2e3988bf90d522fda355c28d21451a3e2bf87230e3e35742e586ab0bee0eac85b868e8d5715b428a830f060e0a6435582190e461c7c6c2868d15d22edc2ec8bba8e93160c19a47318e3e1c745d28ba90d4e2e9a355c5cb036a0864868466d8b962e421cec5cb0d71044e38f810117421a9c5cd406d8762332a01dc7230e3e15fc38e858100761b2c336839d0bee009436682751b0a1d7c2e290d0807701b401d802b1ab900ee01d857f0e461c7c08985f90cda0c3c18d802500b20c1c14c918f0d560e74187831b0276336c10c875f139228ec0788ae88d570c3c18d8059063215dc048830705320c3c18d813b043231543af8ae7139200d44884113822606d418783070532367410c86ab21a119b60368d5c822715fc391871f0ada0c641878515073a00942fb81cc80db01b40da803b0b9633cc060c1d5212501f62bb838907b21d64577406d80da008c2bb83890afe1c8c38f85f907b20c6401d8059060e077c67987590ebe0754571406d807601b4089831900b20c1c0ef83890ada0c3c14c8515043201f43468ba480fb0e242b68515063601648c7868d14e2018458d406d87ba15fc391871f071219b4010802700ce01ac03680c10bf201f4089c72919e503062e583890afe1c8c38f8319061e06d40e685f707560e3c3f988210f3606c413a80c1043101f61c4830f063604ec089857707b21c8c38f856d060e0a6428a874d0e961d2403e892313e62e7455d8ba080fb0e2403e84f70e611d26391871f0e911d2e3a6857707120f6438f81a90eba2ca4354874a8e9b0e242b685150e3e1d3403e873109ee1cd23a6c3890ada14542bb83d90e9a1d2a3aec38900fa0a3439846b987562e4201dc03b18de00a46ae403b8b0215fc391871f0e3a172c35c85f918de008401d86cd0d9609d4270875d07221fcc410879b03621d7e62a81bb1b091d762bf87230e3e17e43accc55076e361201dc30f0042009c2bf87230e3e17e42bb838907b215b418382990a2a00ec3468219173500ee1c4856d0a2a0c3c18d813b0e6201f414684f713f22ba401d8c548e9b2b9c35a8af08e970e242b685150aee0f6462e8cdf1b1e42740dd8ae701ea28f23a4cbb713f22eec55d892480fb01f466a473595d21aa457e473198ba0edc6c746b98d72008463746b9836a172c2c0857f0e461c7c38e8319061e07342fb83ab18de1ae436686cb04ea138441981b08d73009c18787230e3e15fc18c81cd0bee0eac0da85cb0d1e1fcc410879b03621ae40048c3f051a317235ccc7b051a3292347c5cb07221a3666d84f71b39191627b86338b8e4312304cbe317c21764578455f8afa429c1a144c382ee027c12e80e4897b18cc2c4448d83fa0242245c5470e2111f62a684ae88bf2c445a68b4088bb42340d6445b882e45e221ec41f0af50ff638d8608877f18ec37743b98e3e09b431b869c827b05fc09e436b83fa07320a7c2af0dcd053630e858b228904e6267854b083215ea098c32908160efa083c56723a6056a082c177054603cc099410382ee0aac01981368193098426580ab8ace473c070408b8116067c00d400f8192003c01080590e3e1c74477803f06360c3c0438007126e02ac0bd81f5082a020c51687430272041c0818105111a03b45e48a9f183a1dcc164853502b1032638f871d235602ac51640c58c3a1b32055c0c9018a1c7c38e8573062a0c3c23b8c05026202ac1fe41318e3e1c740628573019211dc6028721184a0c54187845b19350326391872102620322089c5770632) (ReplayFast.packedGroup 6 0xedc2f2459d8d0a18b42eb859c945343cc21843418682289e1c78359143f0eac19a4a0fa25a0e423a7c0ad0146082c3a780ba924f0c84639488d86ea0062440c6190c8121d627982870726083c3d987f490e713cc21a486b87ca0d1a42fcb51104d03260bc80c882a705dc0a94283854e0a0a42cc7172391215e0bb912a850313141404851a30a45da423c02b124d130e26284c282631484098414f8e2e053a422c7191a3120b60bb91ca90431c848c9481f84ca09123e7c72122991a5638c86948d271c64349413582ee04d2099c177026504de0bb81368dff1c5437f47018e2a1c0237dc7150df51bf638a86fc8d231c6434846e38e2e1b8a042c17b010902060bd80808c171c6c30540e582f20392070c17901c1037e0bc80de81c705e407146e58e2e1b92374c7170dd11b8638b86e08dcf1c5c37346078e36181a3d3c7cf0f4d2056416881e8fd320b440a47c1905a1fa23bdc82d0ef51ece3e087b28ecf1f043b3476590421d923a9c8210ea51fe642887f8902721ac40947e590d61f923ddc86b0f75206e440881a8fef22043fb4819911a206241fc84710b11d8e4238762907b217c422473b90be1cea41cc875107d20be4398856905321cc41e457d907215f22b3c82f0acd209e4148566904b209c2b34823904a159a3e5c8230acd0bf63e582fc8f931f2417e4a05863e42aa0abc17502ad05660ba8158810705ec041415b82ea056a2ccc5d10b31116e2a2845a89171c7424543bf8e3e0efa500c72122a912360c1848c859b05ec16641058a3e04124f2c71b2399274601d8be4866b0c7c19a40918306024209dc17f02751ac601d86b0874b0c8c1d2417182fa05c20b6c17d02d9184e39186128c231c8c308460f8e46183a19cc31f0671111e1928446888b0c942224443864a110a4cec5cb07210cce18f833286ab0c841aa435186420d421a9c32106a51126192844888970c9422543a186460e821d4c323075103ae0c080ea87470c8c1d143a786460e9a4c4c5cf21f91bce38f86f28d431c8435047118e3a1c4234fc7210d3d1a76390869c92d3025484d416b82fa05aa0b7c17d02dd1c3e38e870e8e1b1c7438646f18e3e1bc2377c71f0ddd24de18f8a82926b0afc8b1478b90d61e2a499c20f0f5e06c243cc6d70da51f3617e856721de1f323e1c7c305f921de17e87cf0f9921b610781b30f5f44dc3d7484f82ba01c241ac021010e014a403c09302ba468a3d0c08700e11dd62be90d5107220d4410885f100e21dc3ba843483c7009c3d041dd83ba0c0c0f147f38762436a3f3c61b0b111f8685a8cf28f4b22343d2477f890e42a23b8c6210b111d2e86083928e83171c6ae40c58e3e1c7406247318e621d7439fc71f0e3a1d2a33ac5c11b09166638f871d0a1a187436544418422083218dc73f032d045e4108740821f123c1a340cf89ea10d201dc319062a0c3c18385830076043c02c80cf022e163c0f08441048e1f9c00380970b3224a414982191611045e08b8199019e043c02c803b0b0615fc2bb856d06320c3c18381d90b320a542208675080224a43b8892319e6249c18d81928ee31c7c38e8b17166e2cd458586a910da33e2220c0cf012a1dc208bc0cf021e016418c8315060e076408b8599088216342c787e11252091c4274599819e16042bf871f0e3a0c3c18386cd0d96142c1494441821e24a42b6857700b2100418c830703b2033c01d85830afe1c7c38e8315061e0a543f9892712462cdc59a8b171af61aa42c58da3048e21e218dc77f10ea1e546ce830f060e0a6410c892906320c1c02c81d90e3e1c7458f8b210d4a06ca08bc319060e043c02c81d9019e15fc18a830f0b3224a408b858f19ee091c68d9119052a0c6c6d1411786320c1c087805903b224a42c980cf0076160c2bf85770ada10042c8811712460ea422087708b330c64183810f00b2076418a8647048e24cc4948599069a117a499c6470b261642495c6850ca9249e28483a890f32c2c390871d166e192c59948618e3e1c7428386ca9017211c43047eb908e21e218dc2890fd5045e391872115462ccc2cb8b30819f043c08b8929019e11e402c8307063207842c783151b32091c22f40cf821e016408b8307063207842c7803b0b0616042bf871f0e3a15cc2b6830f1252001c18d880b0966033c04982930d9a08643f5480b821e24a402c8307063207842c6892710150c6e18d856d060e05bc0498170924f043c02c830706320784494872116821c8c59f858d06962c8c2ca8d7a90d31434394479f924e366208bc5810afe1c7c38e830f060e1e7c36686cb0526045c3b8479f925621a43cf830f060e0a54087892900b20c640f0856d0aee100401d85830afe08642898b170752248a2ccc7210b3124ae08780590ae615b418c8315060e12bc12381e11252117c6cc491b83321d42463c721118d202e3918721165e2cfc5a08a4d00ba35ec48d880b0b2a004c591492392463532406d0950f39166640685991556165455048c7918e2b642ca8ac29253075467949279a9a12146b6492387ca35723f0c58f060e0c54123858d069a12943f387e11af524865dc859715792476390871d007e306c2cb8adc922b15b428a80970a1d1db605d80a10415010e3b6875d0e3e010c3b686a9170d24461838315048e0c3c6ce8cf31b3234546ae8237122235b404b829719b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2bfa23dc47b0689287e2448bd68d1308f432b43ad890a0d12086c1cf021a0eb46b58d6d1fc207547498b1d0da22e3c1b983f107f22dba1d6c10d0d46287c2c6909f0afa1adc86f87ef21e621748698689075a2a9c1c743ad90e60ec41d68f98954f0f745fd4a1f8b1a0c845c78a1f06e611e43f88bc9066d04360e7810d1fc207547498aa7163b40e45b883dd02c3002c0b04aa7821a3f840ea8e93213e20f43f78797039e2ef41c783dd168e15fc2c08b5b02c342e470e4159a2ba1c02086c1cf0baa2aec0ea8aa70afe1604086816117862c7484f87970fde20f44ce838f16b613cc0ac4b1d963a395a5e1c3b11f32437c8698c2f200105866388bbd213e15f43cb87ef107a11441c78b5b02b30f74641410d8b0215fc0e881d503a60c840e786a3178631ec0ac8027039e191c84f87ef133a0e3c27083dd00ee058c0b087110daa04340034c7b86420edc1d88e0918e615f435b90df1ec243cc42e90d309120eb25e1c5810afe0c845de815917860cdc2268c69a13e15f43f790f3071e10c41ee847906a1056684f87970fde20f44ce8b5b09c231a42408489047a06e40ac4aa783aa073c5538c7b18fe0ec45b8909f07ba1fbc4ce84f31cae002c641d0b91bc131fe7cc909f0afa1fbc879868910e531ee5de8b4698e3395c59fc4510af92a9e0ea81cf167e2a9c5b883dd001a002c71e802700e6021c6e24aa7839e1a8c3238e7d004e427c2be86b721be1e5c3f790f310ba434c34483ad086a0e3c27083dd154e0d4c1ab8077099e31c259fcb3f168f427c3f78b4698e3153c2594b3f83aa15f487983ab066a0dbc1b883b706422cfc23c848906ae31a408883f9196e32d42bd4c699b6231cc7264c6198c23efa0d2c1a5043f087c0c54c61801a3b4a246c423091931762288c598f361ec455b4c57834e0dec2dc4bd397a61fd261cc375187210e41aa4c4d812e3bbc1438ec698970a1c7cc4c458da61b34172848a856f1b5436582b70de5310615e86f2987f099c34e4b5987562d6261ec3e5144d30e61ba835307ba0e3c1d58332974f06c43d7c7af04192c060cb819503a6195c32a84c70e02097c5d3424f888611e4580424b849e0c041254a27944e0d0a617c28721c12d7e3108bff089211e4226865516be0cba610c46b22e130761f290af068e138423c8bfe982f0274072410986da04244134c0f812e3e141438fb8981b13fc2bd4c0b8da61bcc17f87109813210c4184c0388d60ce25ffc62108952fee1bd835295cb2b9421a483b87ca20ea5fcc21104152fde20d861097df0e4c5f4d12d08652f9608d817f0af5045e08b879a97c70e148b84bd986f60d525ebc23d01792f4e39681ae97a30dbc1a946d18b1a0dcc1a946cf8da216143674a1f86e60d4c1ee8a1f071d2f26226880508612e3e2c68b8e9787009c01d836f06e20d2c03980770306058c2bd4bbd87560ab25dac37506a92ece11b886c82b31adc2be915910ba43cc05d80bd0cae1954439817904c215040ac871517531dec17e48639452218a5d3c69522ce22425c9c1d5032d08ee84781ae845b08ec11687cc971f0dcc1aa4b8b8d6e15f48528b87a1e610c41958344970b213457f9171089a2cba5bac84d06892dc61d88b9096df45c4266857a96db0d645b0c44d22e12d7e2cd819496b706ec1db848116b313841c84b4d83aa06ba5a4c35f06892c9632a86510e2a0b44554870090f31214816800d1e0d13a61d5838b0672113421744818362179413a887888f70d645928336807b121423d8489090200f47b44451a1e64324279899d086604161d5844d067100f66a38d4b18e604447078e8703760edc0d781b10bc60e441c7805f0c06138c004803d104644a408243b59f32003476343ad876e0ed41d883ad1c1234bc69989271ec23bec21884352002114427482390f96195c107888b05961c02344c47909120d5c1ee8393071e13cc1db83b11f3238244938f608d0f1a1434386891b221f325a3c38f07ba2d061ba8352967f0eac5928338966306d45988b3383320622598c3ab0bb60cd41ac859e8b3b0eac19c8335089a0d642ce462f8d0a18ba597ca290af92cae1f290c3071d2ca619a833906b211341a28b278fae10c2592c44d08612c8e84f90df0f2e434c55b4b1d89e64312587c28f161d2c6e1ee8b90962f082c0528430961f0a4418e4b058d821622581c82f0f512c068b88aff86b20d12051c0a301752be6108864095ef11e41ee835695df13cc1a9835507ba11e41c9912d10e52bb6279887315cb44b44ce4add83d21f1a56cc2c10de52b5e22c821722452b1e1438932958b008c561c31f000d2b0618f9182957722047f64ab7850e2a8255ac685149b1adc42e865491033f9c2be90c921e622047c284f3072210cc1d583b1089a0ce47e34a2b856607320dbc605036e178a440cfb91456437c869909f0f2e15f487990c90d6e21748528431089a29347a582390416195410886830d0a22047f94a4d886a138455789271fa629341c783dd07ca2a9c7314aaf9bea2aae0048edc955320ac4494aa783c6201c0e7827503652a8e34387cc949b10d41c58347149928ae84f883d0f2e15f48648479090a12247e98f4b124e37d40dd83b7145606c44ce838f0dae09d427083dd06ae15fc2c086d2954308340d88a83842206d40c64a4d876e0ec46f68fbf14870c7c6394a2b8376) (ReplayFast.packedGroup 6 0x20f45ad8831105e1adc42e883904ea11046888d131c0600447c8827b050a09fc0db838f0722138429884e518fe1b54369848120461bd436b81b50bbe06343018b470892110c04a84791eae195c328822f154509fe1d883ab04fe4002220c275032200f40dc909f0f2e15fc31087ef107a2d6c86f90d3106220bc35b8839050e11041c884e10da612040da818d031208441348bd7168e112404b8095041608e479d44418762326c1b2ce0900223e620dcc57f0c42427c86f87970fde20f48698b5b19210646647819116e2427c3f783b1072214c41ee883d036e15f43e990df21a61adc42e908b0f2e00f422081b1037606e41b2859d801a3bba1b2cbc906ca02548768f4a88832dc484f87ef07620e4429883dd107a06dc35b885d211615f43e9803d0d0e06ec0dc859d06cb13843108449089a0cbc1ac835f06ca0d9c22083531a8e13946a58fd3045a2d7a343c275213e1fbc1d8839109c21adc42e857d0fa620f42f285e30dae1b3c37a8c830b3b0034626444186b20d7c1a98e0f00223e7a0c8d09f0f2e06440d981b1036a06ec1159001191e20c441786b72116427c3f7803d0c4216740c68189072208440cc84e1088202547ab90ad1f711106224844d08d618bc7f98e2703aa281474d422ba13e1e5c0d4c1b1036a437c869844103190646647822b2002323c2ce909f0fde0e4427082750d6e21748458797007a17540d481af036a06340c481990d0e02546078f57047a0642343c62108922ffc235847918821b3c37a86510d0a408a0d4d09f0fde0e3c1c8853109c220f40db82750d6e217401e81a9058e17842f285e30dae147415286030d9e1bd43438095181e3d5c3448c3920151a1e310844917fe11ac23c86870ca116766478831105e1adc41c803d075609fe2ce833908d6408a115d09f0f2e00f4143822b1f322c740088e7d1c1206ec0d7827783aa3f1a115c287106220bc35b885d1072422c84f883d0fde00f464d838f072214c40db827f04ee0a1c13a842b045620660da81bb035206240cc8b25102b3e140088df48457138435185e10bca1b5c28e86cf09f21bd440c881510fa1b943428653046e08ac67782fc99370eac1db859d067211ac71380111f55323e6479095007a06bc0d981bb1c4200447d48287203d324671080111921323e86f90d3213e1e5c6478c919f522adc80f4c8f807a2c7474c81d51fcd32260da818d04220eac2ee8c87867211343184c7f8d0a31fa641c62117fe112423c844d0ca216541974c7f8c421b5436986f50dae19443168479089a110a63dc50b012e2ffa599c1b51665061e0c38c7186160c441114bd7857a088a5e4c239041d00461928010963b0c948cd4689891e1a22440c2b903ee0c7201ec881007a427c3cb81af036a2c747f04bc3801a3b5a5c5cc410d99220601e8abb11012e1630885b69103220484f8797035e2d260da8b88968f186431d86d2964b08dc0c84b1d92360622580c23704152aee48d91970311289e2bc817f03060f54028410d88aa3b7a01ec1cf007a3f840ea8e93021a2c72274c4d901d5043601e810d039e3f840ea8e9320aa13a480e473b83fe1842274c57d0fba427c3f78a2707ba1d4c18f8237076a3e9c27480271ede01dc247873a88a308440c543b5846e30bc14387ab1266422c0da8b3303290d0686f90d30d6e422c12fc23703a706540cc8b468147427c2be87ef0fba30f201ec1cf007a0434051848508a20d040e981d108f6097c2be90f310e60ed2553c1a70315097e2c98341154e1214351857d0d6e1f74845885d068e0f741f18abb032a195c32a825f0e0247144484abb847a3d5c0f18e6c954f1a8c11b84850afa1adc86f87dd21e6422c42e90d3068a0d1c218865504160f8c3148b0088f712145c24341890a398c1a08b8b1f8d0d0624285d506822a9c7c24341863e121408880271e963b747dc8b2904720eac1a0838f07ba069c85c80730312062c15c836a88a307541f28b2b16e20eac5948fc68147073c7e981d50146427c22887ef08f5028e743831f164a3da4244823d1576028c3c287b1032a06648058b4797f2062a592c31f02222aee59f8f9e8edb3df40068eb882c339740068e2e821f3d6c0068ea8807b04340e7803d021e415481c8b7107ba0f940b08e92821f043401e810f0eda3e9a43cce1d00123c6a3b6d09f21be434c3cb8ab720391cee09f80bc821f0c7c086803d039e17541c49055213e15f43f787dd09d23dbc247810f068a0f741f283591d260cd40138073084642e41ec44e998e6044470e8e93076e138e1f2838e86831fb43f8915921a61db201ec03d213e15f41a087ef0fba43cc23d848510e63ea45a48f9888f73e7c57f902c868300f40e785d50afa1f743a98341157607542288345068e0f7423d802703c601dc09f8a1f1ec20d7c7b9447b9d320d7c73e44518afa1d4c8168e8716e2009c1ee81e300ee3da409f8a1e86c739f41b0c00d1c790d0643c803d839e17543518abb03aa00f4638909f0afa1adc3f7883d0fba43cc228885d1f3e3ea466b8485068a0d841b1834107ba13a41f190b9133a378427181bb164a16542f1403d8baa2aec18f909f0afa1f74879803d08f6028e87987531d0e04447b48f07086208f4051403d907a1fbc3cb873b090a00f482b4aff89e6431a576ce75001a38d2553caed10e60eac4008335214a)) (q (ReplayFast.packedGroup 6 0x1b4639187210e3e1b443ae86a717822f142cb8abe8da31c7c487868d0b2e2b6c3548abc8d1b1c8438f8c190d522ee2344c7210e3a306c3ae8bc68b331d7438f871d17321a9c5cb40c5861e0c1c0628599052517861af855e873b188443040438282019200ac6ad0086173c1ce80150642091601d8588843311545974043903a15dc2b6804307fe1a2401083dd1aba091469a87410d4617840e4838f0fe21d8c3688cdb04321a3407c8125102b021c02746d1839206342b98315061e2c741118471179d1a262bb804307ba091469a8d5d0e461c7c62a83d7076617fc0da9133091f0a2468a4043848a34d46ae85e10e461c7c1228689125231bc24785ff036a33cc6ae87410d4600542b68315060e040402184e10a2a143c1c881e300f21fd465b824d1b321cb411e8b730d5206c2021cd5d0d46005418a830f060e0a543688815048e010a344cd5d0e822124391871f0afa1df4864872d133a1a240d748498eba428a344c1b50d1120f619085770632318c048480b9b42208a122c315060e09143238247103a0914405801506420e7401d85890b9a0c3c18382950e4215b43688d1500860a242878b6519da1a146ca481d802a0c841ce803b0b1217346ce4245802a0c841ce803b0b12173418a8307103a368c84889d1048920766cc801506420e7401d85890b7e0e7400a9091044a205468288198512435240ac39d002a424401d871d0e4219dc23c822500f235b427891a51a29202e00a807f1af5194e329880b21bd1cfe86e820a87330e64003439d8e3e1c8c2c285f7073a440c6ae47318512172487646d199e60894390871d216a21fc256867a8d0f43d4105439d873a1c7c39185850bee15dc1c4856d07fe005401d83530d0e0dd41eb46878e461c7c2c281c90bf10e761c4868707ba1c8c38f8585073a17da358c6b710721682343c01500760d4c38f87230b0a17dc1ba848f8aee42e41eb40158196005223fd11d071d032e39087230076069c2db4015891e357400a8c6f0b9603746794015819600046bd8d4d0bc615dc2b6848f07f61c8438f8713061e0164502802718aa04ec66d86870d62004c00a8cf30e52469c6ce868d0432145439f89f917722eec4c3892507c60f7c2958127099611fa358c7230e4215b46798729234e1a3410c851512422eda344c3ab0bfd1a1e2478cf30e461c842b68729234e1a3410c8515176e2ee42ca8b948197178c18f848f019631bc00389230aee15b41fd830f060e1a1c6ce8915052a1cc2065c5e30aee15b424783fb00ee01cc2e5831f00761c8438e8573062a0c1c0038d150d0e367414486890b0a1ac4065824902da19dc58e84b08d63245401d87210e3a19e448846899a2a0c7c01d87230e3e15cc2fc8589036a24cc0d48cf3002642d48b886b10c2e11ca343c5cb063e00ec391871f0e3a17342fb85f90b120eac0da86210c3a35b43cf909515ca06c427082750d9d195e35390cc8ca317348c146039aae34ec1af8d228bc734d40068c968bc31c8c38f83ab076617fc0e48c5489f3173c01283cb0749123e4c485cf0e461c7c88085f68903173c1d2426784ce1a7a23fc17b104e20943998bed01060bdc07244418122080400e43eb8052001a1b9c2bf03990d9654080ef141909fe1b89170845b18842858097089108262c68c56837300346df41b7801a3a8a0d4c189031606d41088ba683230a1c5d940b98dca02366d09174807b064405c857f007a188484f86b721be1e5c3f7883d2116434c5ad81b704be02340dc839109c22d24240408d807a064405c909f0f2e1adc84590df21a615fc31087ef107a2d6c0db825f011a06a20dbd0df21a6427c3cb8815156e3ee205cc0b90322427c3cb81a9969206c205cc275036e06442c9808d017209ec84f86b70f2e1fbc41e885d035203740dc838f0722138429884e5034e06240da81af0bc217942f181d10dae180420383fd0d9e16dc42486f50d06216c329865107d6344423f822c835308240db808d007a3f4c7e38b7107ca002c60781a91cc508260c885d5021106e61d8900083530c9400380211c0504260d3837b18ae06241a981ff17ed02e60db808d0322164c01e842b0d4602e484f81b901ba3e4458e80111b6103760ea8aba81733f1c0058814811b06442c9803d0baa0e240d4909f0afa1fbc10487530fba0e240d483270b2624dc1d5838f0722138429884e501ea402c1ef808d012a31347ab8d111a26123c05c834501ba0422046c621064a0e240038449066209fc50283d9034e023400d427f81da0e240168041034e006a104c57d0fba427c21586a303723e4404b8b1d002208220dcc83d0fde1e5c0dd83b7071e06e41c842099b62307470741b7807a06dc84f90df0f2e434c0d88ab7036a06ec0c68211102a08dc104422f837643420dbc1910b2600f421586a3050e427c35b87970fde20f484581b7071e0e4440c81b98a6206bc2f285e30a3a07a420384f907fa2d4440e41b78baa0eac1db83b106ca0ce419a846b06fa06dc0c4818b0572088c188826d170906de0cc8815046e06520d4c3250da22e3c1b9854b066e0cd421c841707b228141ff4191832200f40dc909f0f2e15fc31087ef107a2d6c0db81b3035208bc1c783dd039e380c85c8fb903aa39b2117c831105e1adc41c827e8353427c3cb81a9036f064401e81b9213e1e5c2bf86210fde) (ReplayFast.packedGroup 6 0x29e22cdc025000d11fe01283c9074910fe2ed85d917410f8e2e18b9080fb005418c830f039a01f40dd8c5487bf0c641878015039a1d7c489805f15c501e66cc80791ad90d9e1f2847e867f0eac23f40c7818e0cfc6ae80150aee0d9c1ec8d4d06320c3c00a81cd0b861c8438f871318aa1d646198b91037604041ef83e315ea10fc57943678aee15b41fd8d5d067e03fc1b3443f8db21b7c342868b15521bea1b3cd4d06320c1c1b385c30abd0d9e1f28366818f031c6ca433f802a031c6c38d5d0b9603fc687877d067e1ecc6498479002a1c8438f871d042e082c106822504ea0a24143867b1b1e335458a850b0d9d0cfe00a85cb16ea3512063cd5d002a0cfc6a2843f19da166c316801500761c8438e8479018e2c52316c01519da35a4390871f16520eac1988ae50c7a13c430c8d8e8b370cfc21f8ced1aba172c8b8844d002a343c00a8d69007646b42be8b15145110fe00a833f1a5a0034649433f81fe164c00a87230e3e15dc2b9833f087e33b41ea83870b36176c2ee8bd48b371c8c38f8bcb0bb22f3221fc7210e3e03fc6ae843f0c7a11342e1803b0e3a166c33b8479109a00ec31691ad068a34fa316c3451a01166e6ae843f0e421c7c2cd863c8c071214597459b889a170c6b6879f165d10fe18783070c2e186430d82950ada143c2b68573095e10fa19fc5730ada0c3c183833f0c2e186430d84af0a1e0a5421fc79f0f0e367219fc33f19da178a19fc7210e3e18f42268d5d0b8603fc6b6909f0afa1e5c3e990f3036209d419f8d3507620cba19fc7210e3e18f4226801500761c7418f85890ba610fc21941318c920cfa07fc577026215b41fd80ff06b2164c00a8d4d23aa36146ae8d350b860cd41d583d90b36177e01e8d988b3700546c285c300761c8438e8319060e187433b847916560d9e63781db217103fe07f8d9c826335740f7813106b20d9c5c88b71075621fa2c3c92918dd131e11c8a4c887f1384367443b8c8e1bfa21cc61d0965104615783bb806a45921d7c30f0042009c09d436787ba00ec1a94329876234d2098c5c31ab903fe1ac80150e461c8438f85770ada1a8c098803f03de17041b386a70db203fc19483af07aa2f8428783bb218a33746af43bb8e4615dc00a83d50ada2f84287803f00761c8438e843b0f7e19dc5ef8649218a35821d7d17107760ebc86f8805089a0c9c676841108f210bc8628d52882300fc01d87230e421c746038649018e10cc3c843bb8d4615b42878ced075f43146af4329802a1c8c39085770ada304c5f389150a2a0f6456283d481ff0d9c098803f0d521a8c391872101fe1dac5df40ff86ce04c401f86a70d4615b4187830701fe03b428a8299121d03fe1ac813107560d9c0f783350b8200fc07f853d065200fc32b8d22865307bc2c9835902620eac1b38335007e03fc37b8ba30db21c8438f85730762180c6af80790c2e219a07fc1ef06b20eac1b3833500da0ebc263840b0db61c4c41180ff22520ca21d7cc2b076230b2036c06d19990ca6351856d06b204c40f7803f06ce1a9c36d86dd0652143c36c859300761c8438f83af0762180c6af861b0c7a1efc1aa43af8ada143c01f803b0e461c8438f871d1a4634dc1db861b0c7a04d43df8677143a19245d1432987561c8c5108335026a0eec1db8d2281ff07bc1b386db098e1c4c20587cb238620ac2cd85dd07561b64098803f0d4e1a8c1ac87230ae615b41d783290a1e243c19a80ff17462a4c37c864902ae301c05784b286530d9c0f783ab026200fc35383590e460c54183832901fe042c54982d702ae0cd40578ba30c9609345c14329875607bc1b386d9026200fc35386a90d460d6439187210e3e243c19a8ba30c922ec421f87bf0c7a2eb41948d36875f21bc3518015007615b4323869104b60ebc28783250cfd0ebe39188c715f606145ae436782621a8c391871f0ada0c3c18383670a1e30543ae829517810d9e38f87210e4604c460f88e906b207bc2e0803b06ce0ebc2c4861b1062210c2ef83ab066a2e8c3428d5f076234da1d7c5850e3e1c8c09888e90076162435180150ba50d9e38f872311d2248a0f7c0151b0904c609880151b0a165436c85d703de1aa43538d950d460c3c18382950d46005439085770ada2e7c34683d519da143a0f7c6a3002a15dc2b6830f060e04041ea8d9519da0a542878688826335742ca86a306b20054390871f0aee15b448881310bb62fac1ea917103de143c60c84f11ad907be2268577002a1c7c3908beb07aa171c6768831105e18b46ca41318e421c7c2ca88ed1aba171c1ac801500761c7449089890262362c03c861f1a8a162433b835f08f234b48b88439066a161c1d58b2b18d504c61ac85951aba26240178921122207bc390871f0e3a30942e38411002a15dc37b90df0c0e20fc429813117d60f548b88ced089a18b46c341318ff600546188713026218b46c38ced1a5a0d9c1d7882a93130054390871f0aee0f64628898917d5244600a89111b09262619a83b31a59248e3518015007619fe30f867e92431a8c00a87210e3e15b46b4850f09e23062488c5c71222247660485e492230eac1d8887f866a34d2430c82f1061216e14481b28ef31ccc3bc484980762d0240ec7210e4600ec8f647bf8ada10dc28747418b961d02228c19908a11d065e9838e8da31b443df875d1239))) (q (q (ReplayFast.packedGroup 6 0x111a138c2710f9d04d62958da122521b9c146813484b7096c3138690872f0f1c2404365858217d4378431d89be03aa18acb6901c10c3e2838621074e0004224430787a60cd2007c00f11010a760078b6e8537003c5f24255801e30320f7c00f161d06b6007843c8273003c09c4155801e45ba062c00f230101fe007857a807f003c18e403b85360bfc14e400f801e00fc30c803b1b2900f60158292807700f400785d1018a0c541838247007601fc0aa8685007a003c2e880c50e421ab43f08b1080ff055401e800f0ba2161c014807f07ea0ea44348cf280ff06b40f785c5007a003c2e880c50d6e21746a684850fc224aa01dc1ef0b8a1adc852803b0e461c8403f85871af616d41ac815519e600f401481ad001e174443483ad07520fd46a64155807a003c2e880c51b3101fe0f785c5007a003c2e880c500761c8c390807f19ee1e446bf407f807a003c2e8839d018a06b40f785c521be434c2be90f30e3e15cc2b686ad08be11e4257807f1a1633ac0aa8431160218ac589407f835a07bc2e286b7211600ec39187210b6e01fc0cc821919fa2c9467341ad807a003c2e8839d1ad900fe01e800f0ba21c7c38e830f060e1b2c366850d05250056025801a801f00fc6ce80150cea003c30b8d991a2a0a248768cf2801f36740d6800f002a09546c2431987560f741d241ad861e0c1c01f81ad052a185c18c8d9d002a19d4390871f1b0a365468a86d905122f14390871d21aa1df411287b30cf6083423c8629165d06b66cc81ad0c960d9400a8d9d0cea19320d6c3650e421c7c1878307052a06b45e24365891e36720d6c3191b3a1a9c0d64319807e00546b6861b1b2a36146ce8d1505121b641878307007e35b414a861f0e3e0c5412387e116cd095636c8d94848b1c9c54b41ad802a19d46cc87751a2903fe07889fe81972ccc0d6403f83de367401f86d91b2a3454390871f0c7e08446ce82890b82435a01fcd9d1a2a0a241878307052a00fc2e086fb0e3e36741448aeb0e422f143918bc1001e30cc2e0871309c214cc0658ba10a36103407f86d10c0a1df40c2872d0c7e2d5c0d68d950426085416a868b0f9903fe38f87231782003c619803b0e4235ec2db81850d5a33cc31f8b57163e07446ca8213042a0b5489340cb9b3a17041d5891c807f00f400a87230e3e032c68a82890ebe00fc5e0843f072e1c7c3568b1f2172161a01fc03d0e4617642ee803f173a1a9c1cd890e819700f41918244818f0a2486b407d87ba0d0a03cc3c9126d01b60cc818a80d70fd41d4403d80da032c01e80c706423574003807d00421b6c0638321007600f4003807d004e09542c48319061e005401081cd075e07bc065807901fe46744b4806b0d920d9466d40ff818e00f4190800700fa009c18c830f002a00840e681ef019615b428890a101fd095638f871d0ada0c3c183863280fb00f403c8255018e357400a8927107a1d6403e4255818e00ec03c85770ada0ffc8ce83070e3e1c741878608819701e401e8255018e15dc6ae81ef0b8600ec2b683ff06ae12b42ef407980f232da01ec0791aba07bc2e180150aee15cc2f183d9109e1ca46558097195e219c19c8473019600f2433c07918ee003465645e3909e01e465585e30e5301e43948ca8807b00f465d45e380f235740f785c300761c8438e8011195e31dc01e8cbb0c3a19e42f180cb044a11e456b8cb8909f1c7c38e856d061e0c1c04a80930c1101e66ae81ef00f20ec41d580c7055a34d2380c54105ae462221cc2d70e0101e603680c700f210e423c803b06ae0f746ae83e303dd178e01d87210e3a45a203cc42b00f110e603680af00761c8438e85730ada178c21c84b30cf2089442745e3802a15dc2f183d5018e00ec5da44398ae615b431084388bc7031c15685e280db01b46ce484f9ada325c68a80cb15ae3652424c9b501622512421c9a9016624f2412c22508f22b5a40eca0914fa03bc5cd43df812e142c08d407d863215dc2b6830707fe077c63780150aee0f640f78d5d07be01f23b5c5c300790d96391871f0ed60d9421f8b9c86cb1c8c38f83650bb229fc0778a0a8ed72b9c4e580ef14791b6e15686da8ebb268c52080f3147518ce31086098a220a4c36740799aba07bc2e180c7007a01e22ccc05d00b61d02194c0870031095600a857707b228141ea411389122cba080c3ab106903fe391871f01fe2bc457e85d715f503fe0da87230e3e425c304406d818e207403640cb80761c8438f890680db032c12a80ff0d46031c036876b06ea1662036c2551aba005438f857706320c3c1ea806d0db6073408086a70ebe2bd2036c577002a0f5412a84e10eba357427b84f10d461dac0898329002201b466a4329802a35a41d88d2684ab35742e390c51aba095419481ee84ab031c5de86331ab9032e06583dd04aa212406340cb802a35e46ae85c701960e3c1c988eb076e13c462780111ac9032e3f78d5d0b8e427a063c0c7019635ea3fdc28d03651efe23c822501991e7e013884e8f23246c2db4787895a091a393cbbb01de289237dc7270d791be6144886c8def129422546dd89ee0a3488f46098e461c7c30446db86320c5418783070db60edc62483b10db7005469683b318a11a3627984328d13459c412467f8b8a24ca32bc02b0a120e9a08bc1b3022e0192316ca6f14b202d44a745db8d4e) (ReplayFast.packedGroup 6 0xa7c12c80a5098a30a436f89c315b628840fa86928dbf07c4349c87f01c916ce186817f047e2894379817d136e0b243528579062e288c13084cb0b66185451086930dbe0a8414f8279139a278c0c289c30b2e3422386c02f01091b7e0bf8183120a07d426582610e32188c2b78173060a21dc4388af28d2705fc0c18905062e15e411f8a250d4a288c13084cb0b66185451081f50e3205f44db82c9069205cc1f4854104f605622d9c17f14461c6418686f10de61864311817d136e0b240c18905116a05cc2bc83170b261a543088871144207d443b82a1053e27344f1825b0daa15fc0c285b684b715bc18286c30e5e1c4211fc17d02fe26dc1648183120a1a942bc82a5047e288c13084cb04b61b7c2c985b30dae1b3c26582610e2e15bc0b9830510ee21c434946df8dae0984265825b0d9e1c5c0bf8183120a15bc0b98579062e0c1430a8a2103ea21dc17e887108de475c36f86938e1a1a4a36fc88902fe0c5c2bc861514421b5c367834902fa165450186df0dc61b9c34286250a4e362450a881d0c3a0cc48a486d28dbf05fc18b85790c2a28844388183120a105426582610e2e05f44db81730dbe159c0a48145059a002407046df899615bc18286df15e71e44386c6470e21096e38b817f030624140be89b7069215bc0b98579062e0c146c6825b0e1a0fa42a08af30b26185451081f502b12bce0be817f136e150438b8183120a05cc37e8a2103ea105443b87cd10e21b7c34a46fd8af20c5c308425b8e2e05fc0c1890502e615e4323825b0b261a4c43888770b6707b40fa89cd0e76288212dc6470692363438b817f030624140b98579062e18546c08a2103ea165c2ec887713862734438825b030a278a11fc2a50e2e05f40bf89b70592060c48286a5069215d418981730af20c5c11f83e90b66185434f86a11442191c31181f50dfa223c44a8da110ee1b9412c852313c62bc631c8a148b67060c0c087c30b66005a3e1c1830302006211fc56f060a1c44152871702fa05fc4db82c90306241435281730af20c5c323866313d602c41298611144207d414387c30f7208fa1a4c56f060a1a8c387834895cf060c0be890903ea29ca572c17d02fe29d407889fc81ff05f40bf80fe927f05f40bf8181127e03c44a74ae3859a049c0704aa9944603bc54a473581de14ac54b46a582fa05fc0c0895901de251a324c71904c2132c344869286930c3435186f1030605f40bf857907d22aec5518925069207b40fa87350e762eda1a4c17f13f20c3435186f1177614ac157817d14e2150416b8181130e060c492871502e615e418b8aa905fa21dc44a88710e06191c5718bb70c2a164c1a48bb90b5a2e5420984c90f990d260bf89f9061a1a8c3788bbb0a561a940be8a710a8206044c38183124a1c540b9864909962ebc41586950826102436c8b9502622e941a48d4295c705cc43b88550302261c0c189250aea0c4c20a88350f9a164c265869f17712aa60be8a710a820b5c0c089870306249438a8575062605cc12e825304c2096455e8b6317722d5456d8bb7082a2b8c34f8a410c8e19a45d58703175e12e45544ae38b2616cc1fe8b9510a613244154adb8af20c5c2d7861495af0c5c18281da958b020c39987c8957f02c41298ba902b52aee0be817f0d6a1aa41224aa382fa05fc35380ff81fe29da540c3c908fe0e9c3af8155066929fe0e3807e83c30ba40f04a798b064662526c35f16e90136026813c948309b431c86a0947711b403f4a29878e0e9a50ec35508320d5a505c61d0b9a1b524e8c0cf09ea454a4e5c3a7082e0ea24c4c5cd0c321bac369494583760edc440441b8836184a49ec5550e191c4e8b8841f0e25211e1918097108e1424494c5850895248e1e483a29243174415b4563882e18845ff85630891247623391709237115c2194915872e15141d3491184ea43ea3c3c31302fa0c140c080d10f0e034a487c48921f1241e0c1817d11db0fd403848eb86b20062474c18302fa05fc028839500e10e7e0be8181012a0e7a473c6970c7d231e36c891c910326742e590ca90ff2fb43e34869855e1b92433c6970b75213e0c181810332007a41ec1c9031920d60fa841507f92066190832308360fea3f0c2610996038c8ef80828a7b14fc29e88bd05d6239a3e7c05b05a6056a3c8c2610d211dd63ee8b868ecf13d4219474987921d220e3c4d5099a0d520e2c1c7038200fa0dfc1bf038a00fa1dfc2bd077d1d7e01483f507491d6631486130852006a394c48708611c8e1e581c900a51c86736901507ca402a38fc2eb0aaa05ba19bc4db09ae0cda38ec6cf0daa186437947138a8601fc26784cd066d1bee19c83a7066a13542a2841900fd1b6e1a983570bbf150c2ef46d18db218c2356c4f117dd1a2e40586e48ceb13c421941098b1a0422333c1a3031119360d1818a8c671d9c3fa4629884a184a304c1890572062a302c5510e1d178e2838bfe8bbf133c0d645dd86e201fa2c3c1fb056600fa2bdc295023107e620d81f90c2515de2bf85fd0bf2108430945738a9e05aa2b6c57f06ea0ab48b8835506a6105c2b1c4cd09a3152c03f448f8b922062240c507074d117e16e8549022a05b221fc021010e20d4028843d857e462a21bcc3f0cba199c8a2440d89a21a7a1d7c4cd086e12ca05cc55b0ac2158c35482cb01710e7604a84a70c3e)) (q (ReplayFast.packedGroup 6 0x964168885687fb08fc573817d14e60b140c189090b260214237885307f910e60ed8a4685e305f40c1890902fe26ac2bc802f006a1ce4534423f8af20c5c11f42c582fa060c4848579062e10542098a7314ce08fe2d6861483e7052c0be817f028e26ac28f8183121224fc0b98579062e20ac4118567110e1e3c894898b1ae207cc539861515b616b45188a6703e2097443f41f3829605f40bf81471356147c0c18909127e0d242ba8313061a15e430081f503e6188c37986a10d3a03fc2c9858b029e175c2ec8a690eba08fc53682c514a609648df887f005e1ce453342c582fa060c484870d0af20f6c0c283310b7108fe0be862b14a60614518825d033907ce0be817f13560c344348a770de618d431b8a6d14a609645124147829624fc0c1817d02e605fc18680f10a6a24040a383e90e2a1bf44fd841503e61bc4379871d0c46174411f8ae50c6a18dc4fa89df0a3213140528823191645842798462847f0c340f986f1028e1c742e8857f0de6188c0c1817f029603c448086fd13f610540be83e90e2a14d449f857904c2132c17884390b2a27c4162817f029603c437e89fb0a6a05f40a383e90e2a060c4808415127e132c1a481731056224c11f443982e6355434a84e50d110bc6341818302fe24044fd841502e615e42c985b50d2a21bc41582c58a3614644f990b313e907ce0a3834903c31b3c6cd414782fe052c0788579062e051c30889fa828f052c078817f028e274c0c189010a6a24fc2b7830d060a1c4438782c50c8e2b9426582f10a3a27fc37986c30c4607cc3c8866f0ce221944fb89e7238602dc3e74147828e052c29a80f1127e15bc0bf830d062e0c14388870f0c8e0b1457284cb05e214744ff86f30d86188c0f987910cde0784338886513ee01644f391c3016e056a178c14b127e132c130818302fe03c4480841503ea1c6c0a3853502e60c3432487cd1056165c43789c10d22188c37980ff139e0aa4166c18513bd0b160bf80f1127e05f40c086630b66279c06b80b1196907ce0bf88b1061a147428c89ff13ea12f43794147830605fc0a580f1120224fc0be82f105ae051c0a182cf07d2279c37e866313f62b9420a87e0829707cc2bc831702960b1211fc5410871052e0c081f3130e08fc5dc84cb04c21e2c0bf89f9030624940be8a7102e607d420a814b025604a409691e2829706044c38183124a05f4538812f828e050c3f0412b829610540fa87cd05fa04ac097846f23ae0b340a080e0829707d40a5468b83ea132c13082af0d16052e0a58149028a0bf423791d715c51a2e157852b082a07d426582610f9a159c0a3814313160b3409380c8847f1e2c0f98181130e05fc4fc8183124a05f453883490aea0c4c0b9830d144608fc12e825304b22af45b18b5515b6198c5db83e9082a150434586f30d3a09c43938647172a14ac26487008d1706044c3817f13f205f453881730c4618e431b8bab0e4e1494262868a8f1707cc2bc83170e360b163088bb6847f07cc5278a23047e06044c3817f13f205f453883490aea0c4c0b982fd22ea1f1c8eb8da10f16280c55e84c317560b1435085930339280e0f98a4f144608fc0c1892506922b6c5018415176d293e0be8a7102fe0b5c16783e90cc62d8a511c17f03e627e40be8a71061a0a9c1578b5514461c9a501c181130e05fc4fc8183124a05f4538857502e60bf48ba91d71b421e345ca8271058a2eac29284c5013e1f340a280e08f1b475c23784c910fd0b1631186350e4e14ac372423f830624940f881f5157a2b6c5db41f38692060c0be817302fe1a9411f80ef054624340f985590ac2156c26284bf0992132c5458a8d14f62a5416285b307d2198436f887703e207d451b8a0315251b7e2ba817d04ba096451b8a570c7209c2330c575062605f444a88890dfe191c34e86230c6a2bd22d9c56f060a198438842c582fa05fc16282cb14c20b1e33183e883e705f411f80ef0306243415186a502e605fc1638a3703e216cc1f486fd15261c6c20a8693058a29843318a950b2e1b7c04287470f1607ca36fc25d03e2049c072875b0f1a07ca349c25d03e20bf436f846f0d2516ce352825d030605f4077890d03e20a8c0b98579062e1c5416586df05fa049c2378085082a2bca163c17d047e03bc0c1890d0d4a0d240b9817f061a16cc16382ef04a6098412c8a61152a295c56d8a93082a198c1f488350c8e19a454685390dfe224c4158735144718dc379483582fa03bc0c1890d054615d418983b90d3e30fc39a8a970b26188c372888516a220d2331c56f060a198c38842c7847e03bc0be8a23058e2b5c5274a23847e03bc0c1817d121a15e418b8a2303ea2bce3088a92944708fc07785b3030605f448682a30d4a0d242ba817310ee1f1c17e888917da11bc43f8a7b15e6295c5118a9504e2188c31b873515eb1b9454b4a23847e03bc0be8af314ae1a940c1890d02e616cc15187c717da0bf4237887f14f6280c549887711120c3451186f30c7628945454af382e608fc07785b305461f1c5f68c170d49289604f80e4944708fc15180ef069205f40bf8735152e053c37286270bb2295c0c2875c940715e418b85b10c2921fe209872f81ca1a4e09380848b6705f438d871915262b6c54a423f8d4a060c0be817302fe0c344db8905059208fc51286f30b6618dc31a89e3142a) (q (ReplayFast.packedGroup 6 0x10dc5db86ef05e60912040c181130e234405c8575061a188c0968bbb0dde020412982610a6210dc2db4081861a188c0c089870626020404e86888103060c492808115d207b40948181130e051c0b981bd0ac2156c26581030b6e212c52782fc837b060c492808115d200cc0f68181130e06f42ae91e2837b060c4928181130e0204574803302524412096c2a70b6e18945d58181130e09840968183124a0204574803303da188c0948147017217542ba8477066206f45ca878d0f450a9e3118183124a020457481ed05e62edc38b81290302261c0a38575062605cc3508a4f104216b455e8b9504ba1e3417e412d8c46060c492808115d207b41798bb70aea0c4c5cd812d0b6e1a8441085ad109e2af2096c183124a103c0408ae9006607b431185750c4a2eac23b832722bd02063118183124a15d418982a7048a02040f881f5157a2edc41085b70c4e06145aa4081854e09142958183124a05f453880b90baa15bc2bc82f3176e17cc5cd840f006a1a2c39987f901020ef402c805d02591a2e0c1892501720a9c12282f3176e17cc5cd80350302261c189830d0ede46fc344c22316a90bce29587170252060c4928181130e05f45388147017217542ba831302e605fc34584150b6e1a84527859313ca214c42a8b5108de21dc3448253157a14c41388663172a0fa42648541104d0a9e0948183124a06044c380b90be217d45db8b9b006a14a4153876f026e0bcc04e8b5485e70c4c1868222854f060c492841503ea02e42ea8b510c0d04b61c483ff174904a60a380b905e60bd4155812d054e04a41578ae916aa2eec2f88bb70306249420a8181130e02e42ea8575010a478c23784c50996214c5d585b70c16164c520472f8dd2103c405472783ea10543f1471d82fe060c48289f9028e02e40f681f5139a17c4361470d8bde2a8a37ec41510be2792315c40f006a208c3fb83bc88c705f40a380b913121b9405280f10a3e24fc31186350c6e29b452984c5013e096423140a5828e1b9449f80b91312188c2ea817d02fe0bc41f4862b0c6a18dc4fa89df0a32131412c80a508c7328427a8463101e35c4072462b82fa05fc4d582d70a6a060c48085750626060407f8aa30a3a1b8443e888511162d4437f86470d3e164c4f2862b13f51b9605c89890c46051c2ea85750626060c0be817f030203cc07a88fb05e20fa435a853305961b944de82a50dc621f4442888b16a21bfc323869f0b26279431589b88dcb05f40c0817f127218d431b89b3134e0294650421b82fa05fc0a380b913120bc41f489b705921a94311817304fa2aec14586350c6e28544f18259014a45d48ab821a8d8705f40bf8a2101de2a4a357c5db0c911a2612e8085025a21da324c57506261a7c0c181810c5716bc30ac5ad003d176e2bc83170d2e184a2dbc1470b6e2ee22ecc1f104ba46f43e44245828e05f40bf82448baf15d4189830d013e0274111847316a516de0be817f155114c60a3817d02fe2d8c52c80f113cd13b6418882f0c6113ae01283a689cb15d423944bd8b9a2c121fec61f0946112a0efc317060a077a1a4c5cf004a0f2c1d342f18ade0c1438742a98af20c8c18f83d484f705fc0c180490aea15e40c089070652005c0d3838683c3060c0bf81e084b71a5c2da423f8d2e16da0f9c5c1118d0786012804e8297052c35786a91531052e2ed8a70828f05f40bf811d19b102e60be817f023a33640be817f0296051c07a80f3030224e42b7830501720784388866f0ce2035c4da89a9016a32d20f0c0b90afe0d24186871d1b3502e61a4830d01721bcc0f0817f0296051c07a817d01e60c3437989bd054a14740f9818311f61bf44dc841503ea1c6c1a4856f02e615e418287110e1e08fc30e86d31046209c2e88da10e661b9c2eb89af0e1a0f6211fc17f02fa060449c84bf099626d42d989ba817307cc0bf814b028e03d40c1817d01e623ec37e89b9082a07d438d818112720d240b98623047e26f428e82a50dca221c41584c5097e132c4d989b5137618e42d989a707d2096405c423f83e605fc0a5814701ea060c0be80f311f61bf44dc841503ea1c6c4578181127205cc18686f10c3208fc31b863b137626cc2c4826109961464361882b07d20b2c13d82fc847f07cc0bf814b028e03d40c1817d01e623ec37e89b903ea1c6c0c08939069205cc4d3829f04b208fc1f482cb02b108fe0bf817d061a1bc430c88af0d8616220f9c14b028e03d40bf817d01e622bc2b783050a5e14cc27684eb0a6226d41f4823f1361051e0c1817d0af20c5c0a3890903e610543088a7283e715e418b8611029624fc0f98ae5099605cc0be817f028e26ac28f825b05520fa429983fc8553052c49f81f315ca132c130825b02fa05fc0a389ab0a3e060c48481730af20c5c15485670c220bc21fec56704c2060c48482f195ce0b166b8898b0e5d0aa60a5817d028e14bc27684eb0a6229bc535817d117215bc182823f8e221c3c337866b047e17442c4423f8ade15e41fd84a31aa107ce12d817d028e052c0bf82c5047e07cc297853314de16cc1f4425b82fa051c45c834902fe0c342bc83170e361c5438b8c3714e60fa453b861504b61bca11fc17d028e05fc4d5814b127e15d418984c5097e13245368a6f14ce16cc1f4823f15ce0bc41fe869f0d422904334863514a6296407f82a9013a) (ReplayFast.packedGroup 6 0x162407f86590cba196c30e814b0c5a035c65e412f82fa060c48483130aea1a8409685930302253c0f8874708de2fb43f288530986182c5368a730b5a299c2648150825b10542098a730b5a299a052c081028e02e409780a5025a096449f818302fe24044e081f104ba0c4c2ba86a10b26175413e824513f509f60c181810c2909661898575010202943508593028e060c0be817f030203d44d082590c2a26e212cc17d030205fc0a3808101ea24e40c188fb03e2097405c85d5048b471c4f2412d828e020409783130aea0294350859301721754096827104b2060c0bf893f120227ec12289f084b30c4c2ba8081014a1a842c98147017217540c1817d02fe060407a88fb127226e44d6824583ea10544f284c910a611bc3e0808500160db2097c17d02fe2b9407a89ba825b02042ba831302fe04b44fe80a5104104b604081470aea0c4c0be817f01ea26ec37288208103051c2ba8313030605fc04089f9120a04b40f881f513861b0c09785b7104216bc2ed869e825f0204096817f030624140f889c305ee05f44db8181128e0c14265812f01c602bc058881f13d504be040812d0e3a09140bf8183120a07b44e680b9028e27e40fa86c30be6282429382f50baa1d5c6d0812f0dcd086e0a0814923a2038a096c17f010204b402c817d136e060c482805b03be27620a6cbed01c504b6153814d02fe02044fc814702fa26dc1648181128e060c4828173061a04b4351827d0dde0bc41f4871504360bca096c2a7029a05fc04089f902fa26dc1648183120a02e42ba831302e6020c237812d05f216dc34e8259077226244f18c37053e0bf217cc17f03060204482814d02fa26dc0c0894706260c143f080af016209244f5412d82fe060c0408905029a020c3a1888b08de27e40be89b7059206044a381470c8e04b42db87e1016202cc0a289eb14361bfc33983e8825b0a9c0bf808113f205f44db82c9116a02e40b98259077a0bf4150829f139a278c2f5812d0cb20be21dec17f010222d40a380b902fa1c5461b83e90b9a1b0417cc65f0b1109660c0817f0102251c129825913d6278c331812c854f05340bf808113f2051c0be89b70592060c48282a70aae04bc17c83e9077a020c3a18437111610ea21bc12f02fe02044fc8245054a1c5c0be89b7059206044a380b90baa15d418981730e8a11bc6d082fd0dc60984311869d0b6d0ef617c86cf02fa05fc0a382a7025e02041228523142a149c40e89b70306241405c85750ade15e402c814100ba32f4508840107fe0e7c1e3847085f305fc0be8081136e060c48282f900b62b5c4ec42f9810205fc12282a702fa155c4fc82a50e2e05344db82c90302251c0c1890502e62afc4f5866305e716dc1308ac4854f0914153812f8d4615bc182817d02fe051c1228081025e27e2153c17f010227e41528717029a05f44db82c90302251c0a380b90baa15d418981730dce21f44438889111621dc129826104b227ac2db89e30cc60fa42a086ff1056191c2628af10d3905360bf808113f205f44db82c90302251c0c18905028e02e42ea8173062e15942ae840f082a102440e86c3142217cc2f78245139e0534373888910ee097413089c30b6e16bc20d414d828e15bc0be817f060a1a8c097c6a902071c3c1f44081828e0204097814d050a040a0a6c18302fa051c04080ef121a02e40bf871b0e2e1b0c54b85ef0be229f402b8035184d04be0c1817d028e0204077890d017215bc0bf830503da07d43ae86c30bd217c4097870f0e2204d630e86d2825f060c0be8147010203bc48681f50d8602e40bf81ed0eba17c412286cf02960a1c68e410382fa051c04080ef05461a940b9817f061a040c2ac855b097e131426584c9151a2a2c2db8a7b0b661b7c1f488770cc21a8c55d86350ddd040e0be8147010203bc35280b90baa05fc081825304c2096453085b714ae198c1f4812d048a1cd455d814f110e21f4445812f0a722a343348649106a1b0a097c18302fa051c04080ef121a05cc41584150dfe1b0c3238648825b02e42ba830d077218dc50586ee8207060c0be8147010203bc48682a30d4a05cc3e4917505fa2d443c681030d26051c04080ef02fa28dc53d80b90baa15e418b86070d8604ae2d88612825312f43694103830605f40a3808101de243415180b90baa05fc2078415103a1b0c2f785f3048a1d740198134810306044c3812d0b6e132c38c81030252060c492817d14e2051c0b98081176e07d420a812f025502060be8a7111a2051c05c856f02fe15e418b830501020b5c1f486130e1e053438841538c3a4512040c181130e04b42db84cb020602040948183124a02e40b98579062e054c0dec5930c25054e38c85d510b21a545dd88710be221dc0f68ae8825b040c0408129030624940c08147017217542ba831302e6293c0968c350d42164c3938bb710421852096c147149e040c0408129030624940c0898702fa29c405c85d502e605fc4c482f107d21c543578bb703ea04ac43b855b098a22245d586e90c6a2eea081c0810252060c4928181130e05f45388147017217540b9817f05f2094c13082590a6216dc5aa866307d2150408186370c7209145d5852b098a027c3748153110e00cc01a882b15d2207420a85f3176d040e0c0898704c216dc129853104ba2af417b88d1017215d4189830d1042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7420785f3135d00d60528147010200c4079817d030205fc07a893904c2132c0c188fb0e3202e42ea81730d6a14cc1658035137a147415286e7110e22244158877081e10540f689af137217cc3ae403580620b2c04085330d6a02940a380f302fa06040bf80f5127209840c188fb0e3202e40b980350a3626bc2f785f513721d740fa82a102b100d605c8147010200c407980f500660b2c29986b5014a05f40c0817f127209842658719062605cc18287cb0ace222c6b886ff0c8e192c4d480e3015e0922019c17f030605f447d840f082a26bc2f789b88063029438c8081028e02e42ea818302fa05cc0bf893f099609840188623131200cc078851f12120bc41f48533006a104c097808310560bd40f688870dd21d742f880fe806b02040be817f028e02e40188989006603c445c82f107d214cc0c189090a3e188c052893f09961c642ea817314ce02341d5840f006a18ac41584f709e60e2c1c6886f110e316c6ba8a6b0f221b8402b861b026203fc2f585890696353a046c081028e00cc078817d02fe02e4018898905e20fa4299851f0c46029449f826109961c642ea8579062e29a404185ef01fe06f442c408382fa060c484817314e62b9c0a54037813e039423291610ead00ce0be817f028e02e4018898905e20fa404089ab0a6a060c4808623014a24fc13084cb0e3217540b98033006e27ec04182f503da27242f985f113e61cbc07f408382fe05cc49f8183120205f44d58535006e27ec16b80c9081e023438689f2806f07d420a80c8806705fc0a380b900622624040893f0a3a146427380ff13ea18ec4ef80a1194100c60528147010224fc13084cb0e3202e40c1817302fe00cc29a80f1120200dc4fd81f5082a00c44e480c90a3a146c07f85f513e500c605c81470102040c01980f102fe146c4f9851913ea060c480803713f610540fa80a5127e098426585d501060504071875b0e6600c40424083830605fc480841503ea15d4041846f10a627942ca8477066227c2081c18302fe02040a3803301e2240401b89fb082a07d429a80a5127e0984265871902e6032201bc17f0102051c01980f10a6a029449f84cb0e3202e42b7817d02e60c14122814d138204b42b3882b1316221c10d89c9006e27cc2f781f1020603fa10dc24502fe17542f880ff108a0b3201bc18302fe24040f68037010907c612285d502fe17cc2f789cf0dce03fa096c081028e00cc078817f029a27040c18901082627c42d8812c829b02e40a3808101e209140c1817f120214d4052893f04c2132c38c856f02fa05cc182821b081e27cc2f780ff029a040e35186a702050536078817f030624040b9893f0a6a091410d840f13e617bc07f85f3139e07c42ea808d0dce050c0a68882848b05fc28e851b01fe17bc4f9421b83e2032610d85671316020a046c18302fe24042ea81730aba103c4f985f30bde273c07f887711121b9a019c0a5028e020449f8261017215d40c1817d02fe24244d5808d07d20324138840f082a29a453985f30bde1d7436782ab0066316c14083d308ee29b2046c17d011a28c40c18909014a02040a380b90ade0c14122840f082a29a453987110e1e179c2f78134848b24fc0be8183121207c40bf89ab0a3e22e413084cb0e3217542b78173061a0c14162888910aa159c277814f01fe1bbc360812914e604b48a281f98b161c42094c59713c902360be88b9030624240a380b902fe15e418b808d15ce07b43ae85f314d2103c06482590c250236040817d02fe26ac28f8183121202940a3893f04c2132c38c80b90baa05cc09483e90a6604bc533824504e203242078415081229a45398a6b0be617bc0fc875d01fe291c15586e705aa0232064c147010205f40bf83e904e214cc4d5851f014a24fc2658719017217542ba856f062605cc1868305030220ac443814f01fe1bbc2e68a0b0daa18842eb80c9015e0924259862c84e30c3435186ef154509160be8183121205cc2c985b104e104be209812e825302040be817f1356147c45c8183121202940a3893f04c2132c38c80b90baa05cc09482450b260964138c6fd14e509662b783050b4a1c440a9870e848b05f40bf89ab030624242bc8317048a184c539424582e6052e20a812f858a159a094c17d1172020405c856f060a14bc53787110e1e19ac33785cd025104b62bc83170c2502960408147017217542ba8313030605f40b9817f03020294078851f01e624244a78a75025e052c13886a11042299c2c9812d14e62b9c264871b13ca214c3c6882b04a614cc1638530829704bc0408147014a03c40be80f314ea15e418b814b15ce05462d786128297188c0528147010203cc078817d14ea118c07f82af0a3e02e42ea86e9110a2d4443e888b02fe262417883e9154614cc0978183121215d4189814b05de1bfc323869f0b2616bc096860b14e5052e31180a5028e020407980f102fa29d423180ff055e147c05c85d50dd222240bf898905e20fa438a817d02e60c5c182887705aa10e2097c081028e0294078817d01e629d40c0894f0a3e02e42ea817f146204bc311898905e2118c1f480ff15460abc374888317da130c536863914a60274650412f828e020405280f3030205f40788183121207c453a88b9017217542ba831302fe1a74350858b025a04bc0428033006a1d7453485f50bda) (ReplayFast.packedGroup 6 0x3fe34b818d01fe18fa3b7c1350b751b4610b86d080db01b40ca46058cfa19dc30283568e8b43fc3a2475d801637c23adc6cb0eaf0b7c388474b8efa446c7588edd0e8a3bba3a3c22103191d1611a873f08a206523a1c6430c7a1036136840c89db174427647398f2e1ecc55b472f8dae1cba39ac239091d1cce2e887708e5f084432147279d52025478147238f5220bc317471d8e3a024c04a8fa68e3b3cec04b8f6e8e333c6c04a8eb08e270ac4111470f9cd2025c729470d842e1cfa080c1b502011c062ad837700fd1bf6251835687f30fe41f8807e8df712a41fc83568def14341a44633933a18cc07d412d825a006a37ac2350de743fc5c946e98a1a0e9a35ac2351fa1146e00086b489db13b4281851a8dcf122411c8863125513b61d484ed074d1b9624c837906a91b8e0a086da8dbf1a1424484c68db7454c21946b58ebe0fd40de86b48d930a1c2fa46c383aa1c92360c67d0c0b0b9430246bf89320d5235ac6db075119a62e186688d5f15c41ea843e8cd30ec433446a987ca1d2c43546a7815203e2352c09701263d7a350cea7012a3be2305c60b1d451a567cb80951e711a4e07680988d1b3b5c04b8eb8885b02f407a820e858b0ec42be90c50eea10b4162468b8f4a075a344c35f0a3d19ce78c80971d8919663398659012a3a82339c0ed012e1962335cec101263aaa334c4f3141e198e22a868c8cc300340058dba8cbf00340058dc28cbb003478941b9801606e232dc217041919260dd913081b7036c32446599d5a024c761416d8aa605b2325c3dd0ee519261ac801c8c6f0024772463188aa1ca2316c51f0fae1ca2117c5c5045d18ae2438455164e147a081c019003a080408146278c4e002c0048ea68c4f373c0068db88c4b189400580091dfd1896705800d1b91185622b84551b8d182e0498eb88c0f36e40498dba8653135426c83288beb07548cf45f18096005a2f7c00d1dd517b628683a88bd711a422145e98b8246d229ac3dd0a69179e7ce8287200917762e290408bb7021c00b45d99d4a024c75d45d7850e06c22dbceb301263b221c5c7df10120e2a2d9cec501263aba2d2ceb10b2f024c76345959f22024c7ab45678b8a40822b2d0a50759158e3ee83468abb1ecc43d455b810e0ca4094c1290035156626e80168a670004299453d8de61b4a299c0870a6615240384533800214ca29ac1cf21710d1e24383468a67021c85c80710a630b9c0b6451f890e0d1226ec0eb09ba006a28ed18b009d146e01283c500fe0fb41d244ef88f22f62276c3f30789139e1bd801c89a3172c2e48e90899705fc0c1804e89871b642e084ec897b151428942f38b960bca259c42307a9120687b843088df461c02a446587a2023c029446385b200fa1e2c3c500fd10ee2e58e8c88730ea44e584d0886f15a423b441d8ae211da20ac54902d5102623b84468397072c0e1803e87d31bd433c43bd960618c21dcc4f3050e43ea1d7c4f307210e3688880ba85e7171474542ef85e60bbc74a42f388aa0bca1c5c34707ba23bc1d443818a0e07dc2b183a886db11e4597433da2b202ea19bc4ad06a90b162e183b10afa1f4c19782c5067a1dd218ec4f10b8e20da187c20f0d7e089437a868085fb0a2c27a90f885f3144c01842f7851613d487d42f58bbe0ea2179c4611c710bc628383491241049609281b500a90bbe22a84571c7d0b362e580dc806f131401b42c982f61762163c1750e010b162e18b708537008c14d42bf8b9621d2153c02515010a8618f8712853f0dbc2ee42858df60e92064c41701910a061e3891484fb0004474425b8b16096a11fc58b047d09c62e78a2884df14dc29e42618702247212cc02911d9092604a86f6848b0094491421b804a1c8a0fcc543075d07de2e8848083eb174418741f18b960e3a0a7c52b029d07b6295882c809b0afc02641bd8052241a0b9c551103105362c68bfa82970bac49e4147863e0cda09ac273063904c62708479089504b60038019012604a613780ea8207107404840ff85821bc2079c3c70559032620c8334813b2c1c4ec809d12e502e60fb81d8814b07240c4408d831e038c12087b90ea9020e2bf83c1066a10641d240818a8e1c3a01ac6c9052900ce2b7830503f100c62b7817d02fe0c1405c8147006a0fa4018870f0e22173409a403182fa05fc0a3803507d2020401880f501e602e404180330a5e26d404688af097a0bc2046c56f060a19bc38840838d460bc2019c14700620a140be817f028e00d41f480a5010200c4079818101ea24e413084cb030623ec4578719017217542ba856f02e615e41828083011a1d7415080330a3a146c28c89bd135e26cc2f789b90e4e164c2ca89ad0e1e1c4419884bd0b1e0e1a019c8890baa05f40b9817f0ace1b9c01989bc811b05fc0c1817d11f605cc0468567081e10544d785f3137102360be817f0191020e0528147010200c4079817d030205fc07a893904c2060c47d8719017205cc046875d0106032628e851b137a17d44d74083828e05fc0be8081006203d40b980a50e3203cc0c188fb030224e4130808d0eba132c05c85d5010626f4019882716a217c44dc81f502521f344d0829f030a269a046c2a103da21da041c0a5028e020401880f302fa06040bf80f512720984265818311f61c6405c85d502e60a943738877110e07d40f6882b1372)) (q (ReplayFast.packedGroup 6 0x18962e886e88bdb17442f6432f8e3221a207ac48704720cac42c87810a3e1ec43ed8bc90d6603d405e431986320cba27cc6430c7a0844341820b23761952273ce13014a416a20dc4f907961bac2fb85fd03fe106a240c58b228d07b60f6886f0c4a0034273406d890210c4400880921161ecc0368b008c4b21bc312800d10de217c42c87850f62081c771485f8e32217c437c1ed0e32003443785d91dce17240a1486f8b920a2411548698e8a3b4a103c23503a501b6108820700d91206242848121c1032e22e8211041a1eac3d6908b0f2e032c0c9445d831606340cc81b508ba064a431cdf7107a3fba308c3590a3d16ee27883b1110112f62dd82030c2107b60f684bd0c4b003477944bd83da03b42158327001a189459185cb0b8a3c5c7938349097a13e228dc4850a35217e0068f0890b31f74879851f06561ca20f6c1ed0b3920ce30b86970c791ad635a8f668e5f434c3f5872f0419033e05b80ce8e5f1cbc35e42ab8472243a0d8c5cb10a505162e388528287121c42c8b2e826f13d414680cf13a220cc4018143028a1d843cb870301f206c4005888f055644a409b48598d6e4294195851e90af069c05248558b92172c829485389e6214c41b471988561c62429c32d2189213e2e390268ff30034778446f86920f2c0e4846f10791dbe2e48f768e3303142ce448b8b021bac4c486cd0aee0c0c24540c5801a031230ac63f0c9a1dba062c0c50e3202bc30a47e5907a02943ebc2110332439a38cc0c50e311f4e7b680931f491b9e17587108a3712046174113822608e424487f889cf1f9475b40c5801a1f5c06284e70a363b7411a858d0b0215fc2cb80011e461f4c79084890f7a1b9c21a848f1e52138479683a907e61d6a3ebc00d0fad20d68a891068eb71bac3ad89888faf146c27380c51dba1f5c2cb8f231dba15fc00083f5037a1d7c1d485a5078620d459146f5850e1bd241ac4e11e560a1c41682370a0643e403f84790c0f0de41a845b38dd6190a28dc00d0a3616cc06286068fef0fcc1ab46078b7e172476e80051e563cb43f091830c0d146e00687c909ce16cc2df851b018a1f5e2d282871e5638f437ac2370d8516ce2d98745001a1bd42d9c00d0b65182e2e891828b67182c3eb84e7164608dc2cb85b30b9e146c37987f68faf003427380c50c1620d42e7851b0fae212e7208845850e203241ac597001a3c92305c00d1646182a273c4e70b961e2a3b7c4d70d3d139e06284e70ede16042c68745001a3b8476c84890472044c36f873f098e113410886830c823b7a3f0c4890f7a10c23b7c76f0e8a139a3dec2350fc11dbe00684e70deb03142cb8ee11db61bd40618ed88deb08e400286df091e3b7c3288ee289cf003437a42bf89e60a1c15f8af721f1030e3b78bd9034e030c27346f58afa432434985a509e60ebc19688368d272c8c335421b8a2200c2062c00d018a02bc10d86158d26203a302c14101f516de2e4908488cb17242e5907285df13cc5f483ae843716dc177800b0b1e00142c4861d08ca086c2abc8351e5911962cb8f2286db00040e480a50026014a177c58f018a119400585b705de086e37287bd0306086c61d42ef8b1e031400285b70b12187430282ef0aae0db41ee86ad1e210db61b6835685df163c06280050b6e162430b845505de1bd476f46058b1e002c00285890c2e187405785570c2a20dc2788c8b0c0a370a30ac4550c2920d62e38f108f7b163c00086fb06a60d5c1d284a903591bee1f683f300fd185630a8c990c09181e22a8f288b6f03142c785bf08ca054c2db85568c0b163c37d45b785121ed476e45578e8a3b8a232c5970e8a3b6a1dcc19901490be62c7860483db172459140c5801a1c6441a858f000a162430e8617001600340f682f9018a13d414585c9108903162c780050b12185c30e85971e62372479384550dca20f4062821107723c5a17cc00b001a163c00288350b12187430b8597064e16cc37282f90126181c23a8ecd018a145c2db42f98b2e16cc17c8607018b000427c81c908ca0d241e580c500a907b6323860b1dbe1154771828b09ea0bdc3b386db042a084c40188090ec243ac3d980f9041e0b3c12087bd0f76212c448813703da155c38186ba908b0034005909f21be435488688370ec2434c113845301f20a0c1064835801a16942df8b228b6f024c76085b709e2115401d91a082a700140a942f985f2003433585b70b8e13c488642f9801a3ada14bc305061a0a5c17c482d8b923cb2413c5cb1ed5208611b907e903f08d411c8fe4903b3d2c0498f8490333c7c04b8ecc901f3c6c04b8ec68ff31cfc263844d0e951fde71580931c591f960498ecc8d831b0433b425b8d2e096c2dd820317ed1f8e244823921be43543598805143e03d421a4597801a165c77747e19002202484587b3032a114458045978f9600342cb47d79d96024c75a47d38b1e3caa3a5c68315f1165e2cb874a8dcf115437347cf8ba20ea23e6cb231d9d1f2e2e28b228f93003476e47c7891212045e447c1801a3b523d4c6170f191e9600685a48e6f1c0c0ad873711291e8e72680931cad1d2e2e2874a8f2317448a3478d8d2e190217ac1bd07ea0bd43af47398ece1c06401873910111bee37d86e50e011e2e0068f108eeb1a5c33b46f983aa1be23b7c1a706f61dbc27347738e8a19623b8c4f70721) (ReplayFast.packedGroup 6 0x175a237c6eb0b9a2624232c6cd0a8e1442230ca7f080104360868fc11f921164768410d88c2043476b446188c2115c7f1416d80de05b403944538ed22252227c7a7112908161028090885b186c22444258c32190c31e84db04da1a7a160c5fb0bee0b04377441b8b0215fc224844b099a10e21d8c4cd0a8601fa1d7c1850b710da61b491708733272c8ca83a88703177c09c83a886d30ce42ef844886bb151403f433787920cd2103c7850f62081a01bc525006d0b1e38a82c68657172c83642f786461cca061c58d01850bd601482f485e31a9434a42bf8ba20e02150c62105e109ee012827a85070a8419c42818b920da213cc5c508c9096e2e285b68467163c37242298b921fea0e9c5cf050106ae0158624832f00ac2f6412f8b1a2f6207bc58f066d03d6043801a81cb05ec09740cf832e121c067835f0d12003431687810c561f543ec87db08a6113c07a88290ec21e5c35990d3001610b4114823504660a1c10682110506062c07b8199028206342cf85a1036a1a440d5886503d21a2a067c197019e03940068ed8832f065c0a081d304f20afc3e04197832e0afc13c814304b60bcc0d88e6085e70c8485542bf84b6065c1908143022609e414386c90f6a42ac179427984b6065c19081430b35096e005825b04f206c46f7427980160a1c3da85cb1c2d096e0058df5032e0c840a180070052002c3648db084af00346de420f831a1f5c0c441d3850e13cc1074197832e074c7e784f30b96316438090c908660cb41d741d3832e074c0898745043b172c2e2904e841f18cc19686da83a7002c0d88e0c832f065c7e9419d86461e420cbc00b033a00a40cb419d828606720cbc6c9032e0a1c74285c50f6906761918006832f36ac0898e5e828b07ec16081cc826f1bac3654113846a1f92084c4250e75033e06781a703160844143820d10b21ec2072c00d090e08d442c87850f62065c0ca820f0416079413c8257033a1e3c3c491d722ae0874318862b10020d7407240cf819e02bc1258137001a3c1c190858d0212122411c82fd028a074c12d8619230616fc08941d38642182c77141458472122417e858d06421f8c2df814523061a4c0e98872828b0a1c11c8143028a1f1a084c00d015e092c770858d064208d415f828705ee194408442f781da10ac01d851716c613d4279907c857f08d40a1814505ed096e076842b0076145c7ef828709e62d8a09bc0cf026e115412d800d057e115477082f78b1a08d414386e284b704dc22a80cf0016096c15fc2870f8d096e7eb8235050e069c0c484e7036a19fa09bc0cf026e1634005825b057e0cac17b8fdc865708e424487bd10e638643f287cb20dd0afe7fc82bf20f5096e00680af04963cbc76f823902861f840a2c32d06560c840a6837b07322daa09bc0cf20c63f5411c800b1c221f943e59058819f033c09b800d028a0ec42c5825b064219421f4c5cb0e890ec61d882351da50ec630e84f307d21bac78283b10b862bfc17787f1089a434c5fc878c87d320cc20d844d04221a1a0a2c137028a162c17bc37b0b962bba15fc235057d05160058137028a3f546f68669034e02947e84145846a002c09b81450cc620243d990ba828b38440d38189014a06d482c85c3158d033e2ae8137001a051406782f707d2074c77143e98b1613bc43941d3846a2004404908b0f66074a17bc4f307d1051609b800b0cd2198c400880921161ecc0a282071bf2215c7f840cf801a3cc400584f30516171c17b832d075e1fc43b190d3100a03ec067820e85ef171c23782f705de0bf410883b1046a218a2aec13709e600342d28f0907d3171c1f4844d0ab9169600585bb08aa19a433188090f661694107820b0516084482e883d1c29169605782350d6a16947ec45bb80163844832828b034e062405281b50b7641622aec28b0ab904de09b86bb064218742c5914502111b8e10787b121e613bc218425b8b1605341bd825a8d7704dc35d8fcf046a0a1c0058e0d034e062405281b50cfe413a35dc5d106461202349c00d1e2d0fa634b8617051613d42c5876705ee200c404821121d61ecc20d820f0dae08941f486ba8b4b0a2c3b382f7101208443d9883d041e08d40058dec826f04dc0068f2c826f0a2c27a81371fb608d410787b121e6246c7884137851613d42c586470b4a113422b845508a61b8c349828b1fe608d42e4886d026e075423c85651d351b8e82f86938b9215722d2c28b0ece20243d9820f046a3f4c2d28e6307ea05322d2c28b09ea1b8a2aec6170f1a20cc10886d7041a157435e456587ea0d5a237c4f505161d9c40487b3041e02dc36d441b8c2e239a0f6c6eb229d050e00681430b4a00340f68eee8633000423741ed801a07b418c85bf0ba2173442987cb1e1d0c6618c85650b96106a2b2c3191e21106e0a188530d250c6676e86e908360c6228dc7db0fbe434c12fd11b04bd01b6242806c8837146c617832b0aca1eaa18cc1ed06321c6400587cb1e46106c6e243198f9607b438c86e900023ca422a8f231e420d7c0058319086613841a48dc4863320043ff90a50fa20c641a14719800a1204795432f8b962c8a0a1c00d1dde003419787190286217e2e58f108e330034374c7191e0d0cf62e28f2281cb039419e432f865e003442c87850f62081c76e432f801a002c38c8001065e37042e2846f1e09))) (q (q (ReplayFast.packedGroup 6 0x2761d98c47013a06f405c81af04fb077c0c1817f22d6132c664802108b506f604e8c47085615bc288818302fe03c60d7916a817310ac078409d988e02e4215809d01e305fc0be89b7030225642ba8c8508e2027c545409d8302060c00b80b9085615d40bf8c8508e2027447c8905013e24ba04ec025099603c463380b902fe0c5c182818100b606140ec809c81e302e401882750856077c01985750ade05f40c081bd1a4212c42438995151a02c487c8cfa81730c8c05c8c6704fa42aa05cc025099606d402383cb1a5617140c18181002e33940cc90bc808f060c0bf80b901e213940238c4689cb02e41d940f1817203c421740b989ca02e4078c18302fe03c2272c00b030605fc023800d1875039626480e488b70504633442f8766311a14ac29500160ece0048c84873f173c2fe42958172311a095c0970255086e00184ca83bf00cc65a412b82fa05fc284802b023503460c1817f0092086a066c183030200642d58016806700cc31880cd19c21e1c3128cfe807b2ab45658061147100ce019803102fa05fc1868305052600f43194035830605f42bd403389c203340be81810066024c0688d030b9600d43158c65073e034a01ac0cd0066024c068803519f60c7c68181af030605fc2bc850f022206240c6916b188604ac0ef83d90f86173418f8313061a0c5c111861915821bac2d5857683bf13844ce87ed107206240c18335052a34340dd81df12250a561ac81990b9a17ec30085b10b3e3422095c1890af20c5c1d583b7066a34342e6812b0bf5077e270899d0fea1cb489a818302fa0604632859900be28f4446845b147d0346284850d052900d606680330126034462184e102fa060468185cb076626743f88805006a009c0698c6508f2077c1cfc479019a0e7c3548cfe83bf341c6408457085d00d62bc80d1064e0f5c68181af188613840be817f0232198c13a86c7006a25142fe8d0c81a3008c0224033819a060c0bf80d1043600cc012804919f601160c1817f099601140284033819a310c33280cd18860344683856f0a26086c27080330ba206d40dd8d0d078e063419c85fd0422113436b86eb0e56345a019c0cd1886086c2e8830d060a0a4c2bc831703be07341e3833909ca1a2430c86eb0d9a17dc019861283bf086c0668cc5030605f418b83051902049c0ef802903b601ba0efc17d02fe268c0c188fd18ca077c02d89c68ccb002c67d462b804e0f7a078c1af00ad033606680d1812a0c4c0be83050302034407880d2807b0c34182803c895b172c1c94035861a0c1401a4297878e0cd2078c4a7048d033606682971ade15d4189830d08e6088c64682170d1603343158ce901261892066c4ad052e15d4189830d019a024c2398223192a116410b80f119b103360be818101a208940698479095a1a4431580cd18f918960be818101a2034c1128479019912b66c98297852e18ac0be8181012603440698479044a033467842978c560a5c2568695030205f433880d708f2034435286690cca18640c180191ad60d1459487db0662434c4028641086a0844270862504191a960c1818111d519c634a8225095a060c0c0801703321a2433886890afe0a5c30c818302fe0c3418b830504360a4c02486cd0dd607340c6821104161eac845819519e11a56315833b0d6912b614b817d03021a5425686a501a112b60c0817d052e1a54069847901a20894315830d060a0a4c01884e1095a033487c828719811a56315833b0d2a1ad42c586688d6b15d42b7831302fa0c140c084af048e035a34ac5750c560cec0c1857903020e1c00c462b9a9218ac34a8183030222340a18d308d4b0c4c18282468d2b1e1c6a446898d120a5a348c17d0302034441280d281e305f40bf89e114aa03c407790fa8c5718ac69e468b999e05fc186830503020a4c143897716a6027c4ef462b8c5606040c1888c852b0a5c0be817f061a0c14287829500560462344cac10ba2086a14bc56f052d12b60be818101a2034c1128479095a33a469e80cd8306060406680168cd30674318462b991a003469245ed87562202066c1830302066447580cc835f18ac0da81af0b96356a0d7c6690d0e35242f68183030206bc3ca90a511d60d0a343cd4907ca356a33fcb4d211a2e4a334c18302fa15bc2bc83fb062e0c140ed807518d9198e31683df0a1d18ce049811a8c630254318462b8306060464a800d111a34c22bdcb0b122e0174522421b8ade0c34182821a8a1f15bc287862a87bf05f40bf830d060a025c1ef857a8c6315bc18683050126086a14dc62d0ade1884288829a8c5b15bc28a862a84370a4c10d42a9808a02e214cc32307d502e6006800b187501161938305008a072451382a904f602e43168631064e289c2848305061a141c14c827b000e0254006831302fa0c3418b830518be44f46508c7518f207541468141148d18c600381430b2e359a316c62b0c5a001c0a1800d191918b6018817d02fe0c3418283df052518ae018830d060a0a52312c27500610a6e2ba856f02fa0c342bc830500620a6c14945ed83aa33c20a3c1470d3d177e014807689a7134c26c84468baf0ce41c345bb830a190a2dbc5ad0c511696266807e81ab0b8c06a816a8b430c8c88744fb9046206c27d4205885208122aec19f0311145e0fd837289df0aec09e446384c6118a273c2870f5e) (ReplayFast.packedGroup 6 0x186431e842d04da054415c844f075e1b3414881c4875f17342fb841f0ae2160c13681c504da1c1c1d7869e889f1734375861903fe06b401f86cd0e121c1c22785710c1a1a7a227c45b0c2510862a1807e83af075c2108a8500b62cb2210c05d00be292a0ebc92d03ae246205ac85111ea23c403088f2813b027442180b7016a24e2168ca13145a26f44ed89ed05a2113a059c4b709b602ca202c54522b507b626f813501b2152403f40b3816602dc05a895312a224e40f6895c8167210c210853b016614a44bc897b13061c5420284628843297452d8a6303db14dc202871708c505460f686190dd618f42e685f9084205440c445b384a205621dec3bd041916c61c1917109b200622d5c58f0df916962e885070741167e1e3829709aa0ce22c2c32b06a90ece25183f30b1e0ecc1aa453189ea20d43b3436985020a341b44057860e0f4c41e81c9014a004c8c680568a0b24dc5f1838517122a9c0d3804b003e09ac274436d860e0f4c1b64319804a0c6400341b7836e3d0a1f6c505048903460d3838501a10e8e284802b0cae0e8c2c283f307da1124154844a82571bac19a81ed025617da039c0710a6201ca295c001062514a64c280b712bd104e20988228a4f02cc05a8a5e8a433bf478e8ef11d6a033c76542d585aa148429185251419148616a8a070a562f6a16ac5210a4e14a450b42d385a6113a0acc71502b1080e101861284e7137c139869e83af24c448588f7123e0b54058844e81c3027c070418f831e075a16bc2d70dfd12c62b58571096116662e883a087e30fc41b783508b0f0f0403f442d8c3216ca09bc6190b9a04da1cbc46b085903360668029049a0fbc1cb457b893a01fa21ec8610c5d014e028843d00a512ce0e483d103d90156000804f09660152280c5810c810e062c783808837140420d45798a3e0d645b087288aef108c15645758b920a245d3456f8b9643520f1c1e30c961f122b6ce35001236aa207c00b1b610ac61f286b90671094e3ee90c9187901ae014806a838f163c251844b02af111c1ab8a1d0a8a071c03f4085810a1de40ab40e184a602d4070427d804a09f214dc2b105350eee20783ba88231c5c20184108a83151420b807e8657152c0de412f825e2f8c0a684cd0a960cac03f4265804a09ea0f0c2d9031a062c13281e08a27162c3ba4331866210fa287c3c9055913b625583f306a1139610b87231601132e2d38a0082e31a14358411b823605c409043e387ca0f8a245c357143a060218ac507089104ce7528287013e149418a813282a3080c0a8447186020bfc075813d18e6462a120c251031e0902055c1790a4a027c055444f8a82018439b41d78e06113c0eb42cf859e14fc0ad446382ee14ac405814e88c3080c2d8862888b71a6c03f41078a7e041a0b8c2dd02e110e621c845b12c602dc4b0445b816202cc5594439946a252c05a8a2e885f1c6c56e441b8c3e127c22543f985620b6c01f43df872e09c40aa829687ab119c03f43c58792074a14ec84d07590a4e14e89cb094a0fd41f9829308890ece26d83b1883201fa1ccc23922d90e06254835686fb08d411b8eb481ab03540b743698f360d763b280f886b70d6c70282871bcd0d6e14682891bb90d2e3d58801162d0cae20b831786fa0cd2189c61b08d600c2186c3250c424512182c3211712069c0618bdd057f0dec00d4031888e00c41b442a980621692153c03107310a7e0188438853b00c420d429b8062118a14ac03107010a4e0188460850b00c437d428380620fe213ec03109d909ee01882be84ab00c41e241cb8062072a126c0311475086e01882a6837f00c40df41c5806207120f7c03105050786018858683bf00c42b641d980620a7a0e9c0310509003e018800e837b00c414e41af806209520d6c03103dd060e01881ac827300c409c4155806205520c0c031232901fe018807e807f00c401f417f86de0f0419a417d806200a41a883b1075104ae0ff862881e3094405a835b01c103460c4818b066a45c42f985b90b7a162c26b863904da1a72066c02903a502e60188375094a0d441aa8581017245c4124841708ce0d7205cc34b0669029e2518c7a813b21244f4409b8ba2178c2838001075101263108442808f171419540458ec603e2019c3c70b9e17da018c045006205fc0c18049035e132c0108c6d19e200c40238045030605fc02481af099645ac01081df0ade05f42bc8317060a06040ec803307fe075404e8687149225b44ea8141013631e204ec031006b163c2518bb480670c5c1828045006205fc0c18049035e132c01081d903be00cc2b783130af209341ff81d5006a08f46cb4047806205fc0c18045009206bc8b580d0808b32540048c52806301140238031055215e404e81e107b50276022804707960a52022c30d0af2011c1eb8031008a008c18282930aea060c0c0801900020a6c154821b07aa18b42e680cd070e0c4c41e91450446163c2454031808e15e401883d7035e132c13e80210172319a018c42f19f60274270803104ea011c1e58d2b004a132c0da91310f32434c2ba817f061a0c140c0829307be3214238820d014e02840568942813b0ecc623809d1a4a060c0bf827b18ce06f4664812b01e109ee1d98c470042132c13d81ae837b077c0a080b9990a01640be817f062e0c140c081d919ca07544d2809b1299)) (q (ReplayFast.packedGroup 6 0x1a7c3668137084a01740e4805b09c209d413982b90d061754351803f05360b7406b917101e2026c31380b3013a018402f808d086a2004401885d0ec2195411e8de90016441c772408d9c02049c775405f80be3e3a030c23909f1017e1558ebb001a3e2a01bc619085a1bac31e826d02a217342fb801d081a1b3409b842500b609cc15c8037007a00fc14d82dd01ae3dd202ec1370dd6173430c86cd085a054431e826d0a1a06b48b881c301e1016e0858934806f1bac2e686190c7a10b4136801d0d3e109420682730bee054401b803d83f607f400f40378dd6173430c86cd026e02bc22f8571085a054431e826d035a0a6c04e9171039203c401b809b0122026414c40378dd6173430c86cd085a18f413683f9026e117c03a829b035a03c404d852102e636d40938e58803b1bac2e685f7085a054415c86190c7a09b434c805f026600fc38386cd026e0a440c2801d0a22060c03f839d084604d400f401d885a1864375863d04da05442e685f70d3204cc0c282b9007e1c1c3668291126a04dc2a082dd07f20a6c16186470baa188c351852d0a8600dc01e808d013e007402e84b905a205dc292805b01562a7c5a78c2300c21c6c203810681571c5437f88911126204c3bd882b09220f84203815b1535016e5bc8bfd166a1bfc2298240803b12e4077887d1116470c3dc88110dfe02ac02d8175016e056c00e849104820f8459b405b8e2e26fc54e805b150d02ae38b8b7b13de016c5c6409f857209b401f82c30c4604d4057809f01de21f444591c30dfe2fd45488b4500c2056a04fcb43151e30441698bf2811b0ae4136803f058601740468251013e1bfc50c8b3d180a300415782410f7605dc217409f911e22446d087bb0482275c0a78b3a811b2dfc52f8b0d05a62dda02ec0af026900f601e8acf156228cc05b805c807b023437f888f112636843bd80ef15a62ae451c803d159602dc167408d95aa2b845668adf138a12e438b805b880e118a01bc42d0c321bac31e8151057209b42e685f70d3204cc01f8707026e1b3414885430a5a061449a854105ba0fe414d82c30c8e175431186a3006e016c02e808d0dfe2b544b38ae1159a2b7c25f8179013d023644788911b422fb40778ad305a225940708ab880bb2b445198aa505a62b2202dc6470d46016c12e805d0156038c3aa888b0dfe29940468a50815712fc2628a8880bb097402e80ab05ae22445f680e3097e13145f840ab84ba2fd459b8b7b097e023202ec25d00ba02ac030815b0eee2fb43dd80e3048212fc2628b7c815727745a78b3d16961c5c26284070155017616b82d311222fb407184bf098a2ce202dc05b127224ec4a082d31291016e05a805b12de264c169895480b705dc292805b0162017425c899905a625c205ac177131a263c4b6897b055e07942d940b1880e266c169897480bb0074163899e80b704ec4ab4037885a1864375863d02a20ae413685cd0bee1a6402f8133007e1c1c09b86cd0522150c296856b07f224d42a082dd05360b0c32385d50c461a8c04e817700b6012c048818507ae016421c8327006e017405a80b1027725744ad8953080e04ea05ac999132e25fc4b881e9031d02c605b84b912f6260c4c0809f880e007202ec97d132202dc4aa403784ba00dc2938a8901622df202dc151085a0ae430c86eb0c7a09b401f85cd0d9a0a4449a82dd0536027409b854107f2188c02d85bb014a10e41eb832700b9016e21686190dd618f413685cd0d9a0fe40a882b9007e0b741488935026e138414d83ab00ea035c13a81b50392016c4408e3680bf0f0c03f85030e0a04da02ec0b503ae097401b405b80ea05ec72680b503ae016c04f805f00b905ee03a809d02e6395c0938db080b702d40eb809f1362240c02d89d480bb269402e88fe82e702d404f81d680bf02d40eb806100be027c47d413b89720072099c1c102a10466001865081df148c370401d8e2e148c00e40038c321bac19183250232000c07740f18ae20f5a077c5cd08ca1b4a072c1ff0c25000e00186190dd610b431e8151023217340c280e50bee07fc3ac40e584da0724192831f0646039409b82df03890396288856b07ad00764118da10dc1000e216815105721864375863d04da0ba40ff803f058616b42d785f30d3620cc2c9800302320c9400283210b9a175431186a3014a04ec00e86d30d9a31142a38173039611f4373807701b2081409a80ef04de039445488d3119a232445888cb09921c5c201846281cb039445388a3113e225c44d889d1142226415284c104a202dc04f813281cb0b54072871705f6158447188c1118a22dc456809f01e103960bd81ed1b421b8446b88c31182231445b88db115a12ec0f38251054603941dd41ed859207b415288d684df09bc29d88ba859307b445f82c9115507b60bd84bb082503be16a88bd11b2239447088df114a235446788b302ea14fc07784c1082100760a882e90dd6046421682b90c3218f42d7826d03fe00fc2d6860d064a001419182df053604dc288854303da0072070c4b901c10ba630c86eb02a20c7c19185830b9a17dc2dd80a50b72107c1eb4119885a05440c2811883970ba400741198c321bac31e842d04da054415c85cd089e17dc1d781cb000a000c0e280a5027a0b7c175811883970c7c19185cd0dd61864366829103960f5a1d7c6eb0b9a) (q (ReplayFast.packedGroup 6 0x11ba153c6210a0e174400081f707520a9c221813922e109f62a5834f0801081617b8621004a06741c0827c83b306ac0cb83f303b20f1c20b850d0ba2161410291710b02093416f892083070de40c1419d8b1e06721fec0250ba2075c1d283a90a0609520f2c5d1079213ac28181e4854f18841e083c70a0e0ff400082a687fb141c1cb85e305520b3e2a68920856f126c07480d285431744035850307ea0b3c0ec835083cb0a9419b4155854a0cd2041c0830e920f2423f815509d5020e0128749221611fc04181e48527178c15b849d092a0a4a13ec5070ba209f415083490ad20b7a1c0c5810a0e0ff42e883a913960e021fec4950bd50a5614a830c85bf1c4417f82df0a790ade2f186210a0e17441fe849d056d0ffe04a8a0485470254151433f86b20cfa1fcc83b0af90fbe0da81cf22690b461688de0879b0f3441b43d78332176a1e9c4f1063a0f3622690cf06710b468558e5683830b440e043cb812a092a1a9c35306a90eb672990ab1bb903d61ac80f482af1294124809502ad0c163ee82bfa1e615e20f9c1f30db20eac643414f8b1e0dd40a74209890e08d489142058b1e053e1aa814f095206f2036c51b00da2db41d6414d834e05341828209057e019c10243c3861a308460180e30a8e060a1d8c46b00d107061868c03038215041ab42d1893a125423582d100fd0d4e1d88352854b0e0c152401989b2135400c42a78c420f6c1ec846b08ce17441538920825304a400c43bf846e08d47b643bd8e623a7a1ddc15d00dd0ec624a8282875f1dbc85143a38aa20ffa1d0c2370de503562e486aa81a7035406940b7826e154405b4053804a014a1cec0971252195a199c41903010b062e782c083af0fbc0eb42e586660b921cac06f0aa60fea1c5c2970c1d0e1e04a911686e315a4239415b842e056a163c29b00fe0e9c163800108950d962c7861f091619da199c46706e20cca172c36502fe0b941c0c3f300fd0d96174857f0672119c19a836f0fee01fa18cc3190ebd0d7e0d780488573160428082b90c790d2e233829a865701ac18cc57f0ac90b0e1b282c30de10c5618a8287051a403218acf8d05123e8215cc2bd0de1073663882b903990c36235861b08850bee22584450c3610da17ac58f0c3e0ecc360410387ea0fcc1ca83cb05260de41aa85810886136408142ef831a199c38942eb883e0e1a174c49d092a161c174836f06690ba624a857a85cb05fc14d83a085bb07ec51542d782720cda03dc02900e601ec1a942d588d6300c0c1917085a70f3c19a42d186de45c215bc2b700ba302a167c5d102fe0bd40858068853f161c2d283b106690a562958c03052a3082142c02b053e173c0158285074908a614682292272181214fc5cf0786108414f42c98b1a0c32163c5430a960e82161c2bd03190abe28c84fa855711ac00142a586fe01fa151c62100fe06bc250844a853b0924252858106ad0a6e27e807e85270f0c03f427b8bce0a341448f8a84ef0a242fa426f9cca07547d84267844200fa066c3c70b3e0ce4066847284bb11cc8b842518312062c0da82110ae9090e1af829c8103187c225858b010109062e482370df107fe015809704f507f6242838a817b050424380bc83db012c24641e98646166a028c04f00a206d42f641e78d0a194a0f2c4d503af0fdc03f41cb88d2125c221418f831e0e0403f41c3869602ea0e0c371092a0d520c7c3710d7d05f62b9816b0aa60d5a0bdc0470ef905e67b180931f3505de0048dea815708d4055417587560bba0b9c4bd0b6905be13b8e7c81031a5c071867d05ca02020b3c63f0c86135c133415b85121b641de4151976a0dd40a7832b06a5053e0648bd08277122c3404133812a0a4a08cc0970745045622c84e482170fd40be40b78b9a02da083c5c70d59026e2b5809a81e313545c040ef86460c62071c6170a2503863108314800b00142c440d78aaa1b9a05bc6190eb502d634b86170c7a0af43d440b1860e0f4c0e480a5107a11848a580b0816707541f28193222607c2058c18906720cd41df84610bfd02ae11c8fca813f172442d409d82863bea04dc5710962090c257408d8a9601fc24c83fa80f7133c213807e80c308dc11c8f4a80b7105c200849900fd00f62e58b2a803b3dc411b8f54801f0dfc1e683348007054400181ff0c321bac31e801d001e10a408c85a30c2500760a886190dd618f400181ff0b6d003e216807b02a1000e30c86eb085a173431e826d003a000c2c485f70d36003c3668151057200dc0e5805b0079017e2a482dd022a05ba02ec54d0ead003e37585cd0bee186431e801d0d36000c01b842d04da054415c800f00b6162401ec5a7007a006a02dc42303fa012c048807f007e2f8c1eb81670bbd00f62d48650806f105c2a08181026d007e62282d9048d003e16d800e803b1bac2e685f7085a054415c86190c7a09b400e869f04e610942b88037039600f402d83cb00ba061400f405d83fa024401f802905d601da01ec6eb003a109421686190c7a09b434f85cd0bee00f4369839500b705448b881c901e100f601b86190dd618f4216826d003a1a7c2b48756806f1864375863d085a09b400e869f0ae210942e685f702a204dc02e81c9006e0e542028c2107ad00de30c86eb0c7a054400e842504e600f401b8619085a1bac31e826d02a217342fb801d081a) (ReplayFast.packedGroup 6 0x125424e828504aa046c277839e81d705bc057824b03ba00ec075827b029615cc5908b090c9e2c6202ac035033a00d428382050ba2015417b814500020e9c3e789cb069e040c1ed41458a0e178c149834f0b3103ae0ee816f0c8e40040b08f9880ab00d428382050ba218841909183070200042f180e108260f8431d818b028a063201ac0551d1a01540d980b901d63d4c07581b3017201540f080351ed9078607581b3017201547a38237041e06d4413867e81d706cc01a805501d641da0c8c0091e2105ee19085bf083241da075c1b300aa07840bd80b1202a08f40d98b930f06434c1058211017201a4326819108ce03ac44641e180aa3f6a0bdc23d1726446c0bd41b3836601543c541b380aa40d20cdc5c920f1063e174817f06ea0d448b883f307a9061e17482e50792054c0bf82f5031d054e15385e2827740d42cb906c822f0b4c03f41139c92003471540a7a0920034795405f9dba00347e3405580aa017c251858f02261884119818706aa28741ab81af06be0ccc1b28477027618e431a81e10d9d015602f81130712029c251858f0c4208cc5da81c706aa28741ab8153035e0d7c199836508ee04ec31a86cf22760ad4159805480bf017c08b81878172061a0c8c577017205f60488311040213a43fe411780be044c05c862107620dd40ef8069055a0c1c23383cf02520c040f68351031a0bbc0c08b8a80bf017c2ce900100bf017c08b8177801a002c6e2411780be02ae70480091df5023e0bb8ed080bf044c008808f0156003471e800d1e560034310838902fa092402f84e1008e1fcc76281171db505f60db86f51d4102ae0478011001a38f41cc8f2b0156104475c40ab8dea3b72047c11300221884055808f02fa3922047c16f002218841c484a5012a092415b805f09c206bc0238377011e0d4400d83dd03320e4c3f687f10fea422c869872d03262adc7be417d8b963d8c1d081b681570e24057824b03ba05bc0be80ab087606420bec71f02fa10548979142832339fc72a816f03223972055c0ab02c2172c3798f7c82c302ac0a08a44822710ac19081610b1e128c30f8157006a071c1ab8589012e0f742df819b059200bc0898e811cca0c3c72a41138b1e00342cb8e310226390a0cdc1610946187c2c7838906ae0c842c48a1d07461a040ab8035038e0f742df8225012e10ac0cd83ef03663ec47a78f8b028209bc18d43ef9eca3f347ce814103aa0c6a0d9c30f05e209dc7be419b8c3e163c19085890b7e128c1ab83dd038e025c0ab800d0016165c0cd8ecf1de63aec0ea86dc8337025c30f842b1e5a044e1878dbb1d423ae4089867282c30e240b081b301720b24493819b1cfe399413d8e5d09a243b21dcc933036a083a0cdc161036600340cd8e311c861cc472041b382c202e416681b2853b075414480ca8367066c0a68fcd0b8e3b440048deb124e2c8c7be419b801a059c493819b0f9a3ae20cfc68f08a21cfa08bc1d5050e1c940d982250f360e1c3b2813f01f6045c27083dd053905860cf81611c8e394472787311c8905860b0837500d20ab423383ab0b9604a4211830116360d420b0c19f02c2172c1f78011081a39c47328e731ca608f427b87f30d1e0ee4735440d8b960fbc0088235022610347408e550bd239ea206c00d1c5a390c2f48e3a87df1d146d3800b1cc90b262078da9001238ca0cfc19f05920b347a042c9833e0b247a5801107de3de479e85c7051620321f7c2410dea3cfa164c19f030e189a114c237041d067e164819f1f7208a4814823d109e1bca114c01107de3e4c27b81d504510fbe11e85c70de5067e16483e9030f0ec41ba8069055a119c0948423012207b40cf818687d306e431b8dfa85930fa416443c183da083a164c2c906ea01a415684670756066c094842306020d441ee8ff7071e43241c642c985923f340068ee285931cd47e5800d1dc1059e005825681a713dc114405f8c42129404a824918f613fc06984d300be02e4204405f8b9a0b2431086eb00be007e00f816680bf188402f434d869a0d7a020c32106ea0ab4446800708460104220439f8316145c0c6439d8e5a1e72187c4f711ba0a2c3f890d30fd60c3a1c6c7b10f360a24550405f894a09241c38c7b0e3e017c366414d81723ec2061c0c306420534003429f88ce0a7a163c467058d04ee2c7813a81ff185c07f42b78ad20ada1b2c4a306c90b061e382c0831f163c0c7405b8a96016a099c13305390e2e04a840c86130f0419c430188ce15ea165c6290715071e30f81c684c714241ce4215878e0e7a109c3250fcd072e30f81ca83cf171c3b8401f84c6007a095c5cd0255066e2e38ff680cf0064033835082b308dc39f90d5156a079c347821504260b2c29c819b02b102863a79123086202841c641758b9605d20e1c7db214a1acc0e142eb85d610fa0b6c0870ab20c04184816d07de1472213c3210221101e8558dfc87e312941f88406872b03241ca4425889a2442210c5cb167d10662c7858887cf021c2ac43a9804e2b0a1bdc3290ab508fe80380951ea104261d48109047d0d4e1bd835281eb066407a43538b1a0d4a1f0c6cb00ba1b4a157c3e107ce13041574417863e46ba209c98900ba04da208c5cb0de51036310800f0062101e23382a2880b3d5c8569024879b170c1e643a98b16219a0bac2ad00d211340ba42df8c32))))) (q (q (q (ReplayFast.packedGroup 6 0x4ea01bc01d003e3e8c1908c630cbe40d201ac459006d00760978157003a00a400f8321006a04447d34035825e00d42e58029029e3a4c02a86f2803b04bc0ab812f0052053c01a801f003a047407b837522e20cd41d58029029e0c840458027029a0dec03b837104ba06f426c83510ffa0f740cc81f121ca1fb207bc5cb041e06d433f8e9281b303dc049832101b1006600c812c823b00a47d34035825e0dd401a9171066a11341d585cb18d101de013846d049a0a0c0b1835100ee07e40ed82ff05b604f408e40d98956057c1a880d90a8a091c16c84710239055e2e58375066a45c4226815682b30dd42368129084605f20abc3ab18d105362b884230259052e1668db6825f04bc08a83210052031400382cd0296318c01382c8829704bc08a801f0cc20b3401480c505e605260068e2c82670754065412f825e04542e582cd0e8a3d842138e7c825f007c7cc41159f8e04540058321005203146318256822b007c3b640d785124342067c457063900de10b843c803f04cc80a814b003e04cc0a4814f06ea04bc59185bf033641dc023800f066a45c40a88581006e02e683580cf20e900de23680370dd609341a8854307c1007e00f813300f5007e0998b23029640d400f80d70172066a06bc0c3029204cc8359077019f0454788401f8b9205240678029018a04cc07680d7003e1a4a06bc1330cb9007e061801f104d02e6323861d02f5007e2df80290642460c30c858f008e02e437584e1003e0f8436580d701b1052e0998fda829304cc0a2c02920cd04ce0a2817502650516014832f2039013e0008087039220f48c6804e817302e400186eb04221852099c13303620cbc80041418b864082099c32f00523ffc01485ee81d700246fc40b98006109416f40678f66097a02ac8211fc1007640f801d1e9100d67f08029817200d40148321022201547d180670172015480a819b1645015601484a5006a0fd41958055063102e601a8029012a03ac17981b9017103ae01a8029012a0c8408882f301720cbc33040b9805202e48008321006a00a404a81c701d6044405c80670b96046e13d8b2321da3e6a075c029012a00d4179816701d50466144865a820708943e240eb8052025401a82f30172019c2e58b1d1f9a05346f58ed104f63df462c812709ee0d72033c0eb006a00a404a84a50c42111c1f88321000e10241bc806681d700d40148095094a1884223846905460a0c1bb8350805300d401485ab04660a0a03dcee900e700347fe406b84721cfc3a584c6805300a41a9803480c3172c2e4901a805300d458e802900d6092c0c7806100760ec40268fb91eae407c8128f91204e408c11e8685051a1a3c5b2819904e61ff2030c02900d6063c81290151dde1dac00490210162380a014c035163a01cc035818f005201340308f75210e08d4247406180c203aa014c06b00e6063c08180291f5a0cbc83b4029831e00a435181191f46335c7d4807b1f55046661787ab211642b40cc818b0c12088c13587fc820711ac0e0917104fe0dbc1a64073806a2c740358ff51f0a01841438073006a0a842b78fda80d701ac053c59d200100a611b8f3b091e0a1c7bb90ed0052209a03dc5cb02b101ce2478ff680d700d458e80a700d600d402c832100c201ec03940eb891e43b41438fae80f710ac03d800d001603ac143885f21d903ae40782d080f740d41978f9880e73e147ed82870add00a601a802907ea141c3e7406b80f615fc01a802907ea01ac1d284fd00e6108c14d84950c0d01ee01a83f50aca127403d404d8b96066a01ac035009a03ac04a81c7094a178c74e8e63077a39b2075c03501d6061c026836281d700d40c7804d1cda013474e806101d6123c74f40eb806a39f4102840e809b00d40c7804c81bf002c6ed40d5801637a202ac35109fa060a026c0eb01aa01342c7861f02ae0462026c0d501d6015401a804d01be3e4401a80df1f0a3eb41208fae809b013479e8f3f1e6e090479a40df8a1200ac4b4813281ab03ac02a80ed0076046c06a858f0c3e055c7ab858f0c3e055c07684a30206191c0ee842b06760a1c7a581d50e4a2c645238225044e00340a4867d0926205c6b880df026a25aa06ac1451f72075406a814500aa050408d8035012a07a40058e04828b0504252811b00aa03b401d81dd01d610ac19d8287028a3fd40ea86c316320894118838702962c8429c84930fd2224c3814145806a02540f486f502cd050602a80eb02823d047ac81d50ede1aaa0a0cf750dea06da08dc0ed01d601540b7827b0236163c30f8157075d046e80090490dea3f1a08cc04d1e7503ae07580550b1e128c30f803505f20ecc1ab41038e3e05a4171868081d7015407581030ff2003477082771e65040e7e5900304ee4132075c0af006a013402a842b01d6040c2cb81190236003475d411b801a1db412088188233003400581191dda03bc6df411984720464077835b0d8636f208cc6f51db5040e01a8055015e01340758103001607a408d41038282046402a80af009a03ac00580af049601340a2810302d6105417d414583d200d208cc055006a02bc026857301d6092c0f481190016046e6ed8ddd04ee379a08cc1410016040e01d835b22fe2962026c0350a12046404b802b0206211c22583f30c36046c0268667031a0aec1114103806a00ac04b81190a12) (ReplayFast.packedGroup 6 0x1bc0ae855880eb02ac03a8029000e053c079837501220ab400c80d5045207b42d8812909da161a06ac12501aa00246f288451b6903564258eca80eb0354055807501da054c09f8009023e0cf209fc15302ea047e068811e81ab02ac03a80ed01aa04fc055807501da05ec06ac153032e01dc1ee814b01a9060e10781b50475052e43c814b1d62158c103414b8012070c6eb40ed829603b40bd813f801204fa0bdcb231bc103b6076814b8b96064470b40ed8e8a02ac076800901f70c7c7588f11022209ca076c31f1c2e0b3412a40d58e8a0a4a05ec1a717120e14304836b003501d603a882d0b9200247144075817a03ec055807501da00247668287108a1ed47218eb701520352076c0ab017a38a403ac075027d0356066822f1e4501d6144827f0eca1edc004807500120a2412581d11bc102f607d80ab0056090406a80bd0b9217140bd80091e4d02f6015824100ee0e2418f8295029603b41428f1f193e328c75b80bd1c85035601580d482970a243db813304aa00241178eae81f702ac0c1814b01f638a40048f2c81f702ac0c180fb027f2c8c76340fb851209fc87987650f6e0c9c004826f049601d65918276802713dc1c981e701f60f741d5813f066a004c03a42779b96025418990d91bc509be14480ad1f4607460e884f50d4d092e5918dde8307155c004818282970c7c14a826f01da052c00482768297052c70d40ed81da0c7c58e811107520a1475b824b10310a160048e1f01423762137c28904fe1edc09990f3052e0a141448327001236b46d28093015a36bc189826e815b0024056429784fe43cc3db80ed064e0c7c58e811107520a5c32c83d30cd50a5e0048dd31baa02b604f84f1015a10ca14ac2951e12002470a429585121edc0998293022215b2149cea900123742142c2731c6d05e6625893282ef03b40bc85a1206d028611a80a0815705dc05542838532168472b40d58482035404b812084ff17241c64153854e0c4c0a94215859a39b20a9c62101b20a9c0a980e0839b08547cf418b859a38d2090c02b0a12062c0e684ef05de048213dd017059a39ba13bce43059a3c5a139c2cd1c7902e62e08861017109be86c8db28233410c08c904484c740fc81d81191df1097e04985a0838708d424381c3068d09566eb81111b61092e1828206849308d424381c3057e081a123c569099e145418642418b9e0f1c0e94081894e02020c1c5c9030508f67248b2318e6395200bc1890c120dac00b423396461dca113cf65053a392206bc5cb01ad08362788289041a43ec3d890c9065a06da0e8c5c90e71027e2788289041a2e9c3d887ad21921e5c87581b7095a027c35e840303a2457a10ace8702223da2105d00116463e62102c1bf031108065918e5683fb05bc3a841f383e639d20fcc7451eb907d603381fc83e70e8481741f18ba20f120f0c2870771071e0ca8193044a073c17641c18382170c2e3905c8383413c2e09052837b037473341b99f5e317483c41b789e226720d9c0dd1cd5062e0c6818b073e0b7409041b1851219220d5d0c921e62674082c1050ce906763a28e4c817b08d405e8206833706640c58189042206d40f9401981220062062c0290189041e2e38106817b121c3ee875321e60d1c28f80bd08620abc21a418f87ca43320c3c037064a186c23582950b120c2414d82b909b630820c1c5cb1c35041e1f28106806711ac601833f22e1003e007803282fb17242e2904482f717242e28e2482eb1714711416b8b923bca0b1c5cb02c505a62e585c52065054e2838153059e0a7a0a0c1410b8a404a095c3b707c500ce06c803700661bbc160830b0595047e00782970b3e0f1c095811f0bad058e1f283f902624332041c57f01050586235910a82bf0f24284826305ae09120abc389000d05361e381aa828b0f743a6413d84c201fa09dc33106f504be2e585c520e104962e2908281cb121c2be8b2f0fba0492019c21501ca00ca092c44d0c2245c2050c487014103e6000828d0502049407c412d8442190a095c3c70255042e08f8338816b20cc05a86f081230dd40a8806902fe042a00cc02b064605fc20b83750a1e45c419a801902b2024412e820109b21ff2085c57f021504762358c0316b2093a08ac3cf062d02a6192809507d501163f880a90089041e083844d0561039e19181108147172c051404381ce010a07bc49f00fd039e241873d0fb21fb461e40d9878e173c31081f5058e15ac14f407d80fa091206ac0970a120e5a05cc4590da1022e1fb83ec80ef00ac20b4041800203341ef4037878e300a00ec1430531001e00e9015006e055c0034037803a00a480e4007803a00a4003801fa002050c2f74007806e007400f8321000e010403b8c63004e002c1668da680ef0c8401b801d003e0b3400583ac80830c840038f8b004e0b347324037803a00a401b81571f6900de00e8037008201560a18fb08083007400f83211f623dec63180d4806f00740148fb4803b007c190801d1f46030c01b837522e20cd40a78055028a01040008093003205341df83c101160dec03b80b920ed010600e8037029e41dc00e803706420dd419a9171003e3e8c0a8805518c629e402084d9005209740ac80e701b201fc007804707423a3202ac01d1fb500de00f801d1f4600a408a8037018a024c77b8f5d046a083c0048e070392)) (q (ReplayFast.packedGroup 6 0x186c192900d005e00842038b1d010e040c032836d02763e3418a8c0309ee0b0c028812d2315042e03283e6802300340084103864a019458e8087009e1abc17581288023004480080b9002b24dc5c481a7070a0052008c011200102ce1f287df0fea21ac09884ac80c30f94059401181720184008901d07a6409a019c25304d50046058806100860c4c30d8c0308d600440198095058645c41ee863d0c86091c13682d50d3e127c18685330e41020604a8080816702cc599874081e31fd43ef80430c360472066c6390b7903060d1821e817301d4060405d8cde017203ec1571ff5014e8b88339083e0f6200dc385034e2e2449b81ed0035010e021807d0052014c077807502d60fa203ec04300a603bc03a807d019a047c1f4407d8086014c077807507d2003e07780bd001d014e02180b901e201d4081807d01e201d405c8043067a014c3a28b23021605b203ec04301e201d405c807d02070cf40f480a9828608ca03ec0f100ea02e4021833d00a60c8c3a286b716460374852807d0481014e3a28b2301ba014c719815f1c59014e02980a91d4d03c677780b9801a03c403a8043017207942ee8119008602e4078807503ca1d1406e8b23020639d472489271ca9040e05c815d01e102e602180f100ea040c085817d21be052c86980b882170f240854119808603c403a811903ca177406e8e7d02bb010c03a81e50bba039e59187451ec2039c7cc414b81ba052c0ae411984b6040c078807500861adc86f90a521a601f413180b98232411c05c904a80fb00941e4833703a60d640ba807c8207010c07880750856040c13281e50bba052e3a28b2305e1040e07881030085044e05480531ec1040e12d810280a7014c885410388561d1406e8b230e3a0a0a078c00d2002010c06080250792074c07881df201503c60608043004a0f2407881d302ea09141ee833706b2159c2af40f181824004021910b0ace014c044c0dd1cd9014e233815f0792075c122834b0112014a060c0091c05019619280f08087081c02180c100ca20f405281c918e209a411182bd0226069c08185bf0bfa17e41e88612822720f4052826904460aec0e4811280cb03040c7804301820194081c14b001a037473b407b8e8a2c8c06e8fa318e6392a032c0c10086081c03d8065031e1d145918fa303663c2c7898eab1dee086423c8103033d06ce5918fa30d6e021c003802103660eec3cf81cf07ba03d40c9c00d205503d684590a5068603d40c941b3801a07e203dc0c100862c747d1807b1646063e42f800d02d103c604a90aa8183081c0588043040e019402380bf810a008459187451f46105c7b5408596461d1406e8fa31486392a032c0432029018e2e5909f0fde1e5c35b908b0e7a42940ea80c117261e740c783f907ca138c8a09173046a08c4143852f00c6019420581eb0109010e0218207107a0294134822301620aec0cc81c90226172c166836103f9010e0788043040e02fc00385cb059a1d1459181b3045609d408781bd028a2bb2100c00d1ce905160438144837b3afc0068f94836706cc16683628367021c0d985cb164608ac13a8145037a3b0c76282c51d7906f62e58145001a082a0a2c807028a1e7a0d9c5cb0e8a3d840068ead058a3aba05fc007040e010c07885cb059a1d1459180bf063e073205fc31f059a172c5918745017e06767268c731cad049672d8c731ca102fe18f8087215616c409280be82db3af475389271de903f60888eb681e3081c07e883d014a07241348223057602c408982cd01e1044e010881481fb010c2e580fd000e044c0a4c00d2001044e7758eed1dce0b1477240fd842a0c7c0218207000e42ac04385b104ba0d6480580bf8b96427c3cb86b7214a021c010834307ba42e403880fd039e02643a880bf07ad03f60438021217201c40e780fd226a06d48b5404380860c94103819d02da044c63982cd0b962c8c0a48e548227172c1668745022505b6192816d040d06762e582cd04aa08041928c730339010e0218206809f013c855404380860c9416680f102db00848558b1d012a05b2078ce65001a38c2021c0430022015a021c0290b9606f411485cb049a000404b8095008605b43b581b28087025c7c89025012a08a401485cb1eae03c43908e6d03aa010a078c095012e1884043843f0b6204a408480f1054a127c221426b8f3621045988b4c837b06f412ac3ff00422c740b6422981620b34215824d0002025c04a816d045209ea0b6c5cb213e1e5c21f816d0756066433685350ea108a62e5909f0f2e437c41f8e6b1ce608a4387424d864a42ac10a424b864a14145c48937012a4772120cea71d7a0444719423b851208ae2e5822a845319146448280840f01d470180091ddd074600685dc838b003419e41c3834e0f9c00b4191a15638e20bdc0c907f505d61cd810b82160cd20b5c17f06ea0244034825d0b621364220415d853239e20a5c0dd1c6d04fe3e28e36824b0d6412e403f807e07142ae4117854a045a084c4ff035e0a9416940ed807e06fc2ae40cd80ea0fa40768e0300123b9c0b58ef3019a037471840cd9dd60a640668eed045e039414685d881db01d41f4806101da381470083d31bfd03b60048ef31dd20f4c77540d589da093205ec0d10179005e0d38b89154e182400b836b04d61372055c1a700df04245c44027804e) (ReplayFast.packedGroup 6 0x215c03a40218022005477480050086081c41e80a504223c5c2ab80c6802b001c002802103922e240088043004200140528015004620f410880b1005e01347968027041a3c6a013c0271df1008e0088033002a010c0108005014a02c4026818b00463c84023c5e107ca38f2019c021000a02c40814005808e00440028ee9008600cc42f80630efa019c0cf8f15044a185c34b858b0cf21c1c78b80ff0422031a023c007002200147748f0d1e1e3c0442f80471dee067c11287451d56293423c87cb01ba04fc7d14047806600440028f0f1dd217143a287cb01ba19ac5028e368067004400280751dd100160088f23000e00447838005002200cc2e18efb058a3c6a019c0050042005400883250b863bec0548745059a1f2c8558e2b18e638b2011c0430c360c942158eff05121ed435090ab1c660e74059400580223c8c00385c30042005400880050046170c783804300c63c6c03680471e56010c019819900dd011e0368327063e00bc0218c5d059a009c7998ecd016a03fc2268211041203f47214027813e2a0c06b40238086008418980950022005408a8261004e0df404b820f036a008c5638ebe804700840218c030626004408a8261004e025400a837d041e012c03f80970a5611ac30d82b100460d7c0d7854b0a9e093c03887dd18b238b2011c1a50ba601f2002c021002a0014008831f0046170c0088745167e03ec76340238b860b341198190800b00540108043062610ac00885c3000a1d143934005808600140278050804301d400aceef0023001c05c801101620082008c011002a064c05c804300c201ea00ac011002a01cc0428043017201ec0318023046e011c0cf4023a0e241a409787cb033e1adc2be874501ba3e8c3e98225077e42948798e8f00461f140f1816508f20b6c4778122810b011c03983410172004400a807b0496026a039c011002a050480c8073201e11ec30184571ff901ce008807b00e6092c05c407b802241440088085002a02e4023808d0156023418f8b23033e01ec7d18111077d02360a0808c8157067c11b809b801a40da046d011201e4064242847b149a3ff2042c011002a02fc042800d02d20d0481b4085802202fc039403380861a5c2c586170e0e00cc042867906b2026c0b940858d2e162c30b870700661efc33c4027804e0f0a00ac0150043004405640158022405402380150022021405c4015817202ac021861700261c1c0108087002a0b6c17082e700e205ec064808d0a8a450c34040bf81720014055c011015602b600690348157004405c80ab04f202fa055c0112029004e06081bf0e8e03b2008c0b90022215c00940338e0e038a013c49f0279004e2e58043017200440d2801300662e240d380ab036a00348248237030605e40e7816f010e009a031c1a5037e08140c681a104cd00ce03080428023004401980130172172c3a2822b01ba2c8c0878275037a0514100401181720044009803301620874031905518ba0c7c3a280dd0399018e021846b22e2300c1e7852b062618640608383054a0d7c2a5854d093e1d0c2a7859107961bb410980ed0d8a0bb43d081dc800b010c06086190626300c23583cf22e20e0c152810906be1534127849f0e86153c3ef83cb0dda446c0024033802602e401980ad001a00bc03140a58b9a1bac05281c90966080c2fc406380c639f2056c00d0b961d14115820b1ec209d40a24033802602e400880ad00660b3418f85cb1d26092462e819c8067010c0608021010e00540e7803307ba01c417381bf0aba076a056c0430182172c30c8313180611ac07883cf22e2446c1c182a506be153c2a6849f0e860f2c376800581da164400286c5038e0bb40cc810b03b9004e05c80130292010c0588061822a2e240d38aa717c60e1439d80cc8027402c00981488067172c07a87950fda44d4080838e802702e400980b10ace39b4810901f03aa00ca009c0b9002202c42b380211586004c80e8b3f01ca165200ac08700420e5485c40138086021c2d880c10162159c0328c0308d6042c07882d5079e0d7c0cc911b093e1012008c0150026004411d800d2061005600980b9016207040308011002a02b406782cd1d11033e144827f219243cc0678105036d033e0998e82815b010c06080b10c360c4c601846b012e0eac16191710c7a0a9418a8147093e0c3427083910fe21fd4397872d0f3a3a22030c0610026215400880b90e8a08ac0878275028a0c5203ec61b180611ac10982c322e2132c31e40618172004c42a80110086013c830832704fe43cc056905480270034008801300c202e4017823b00c63a02030c013002202e402880b104f20c7c166823b1d2e092462e8124806700cc0304051816209e402180c10c360c4c601846b0496025c04a82c322e20a9401d812d0c7a03c40768135028e446c385849f061a10540e381990be20622009c011002608ec006904a8027172c02180b9009e0084008831f1586004c8408249037231cc7bb4013864e172c14482510f6e09fc0658765219243cc0e78013015a1c72027c08700420304192861b163a042c02781a70206300c23582c3025a16ec28e40118022403405c8051200e13c406980cf00f9034e05883cd20110146008900d0172010c0288e6703aa034c189800d00f90146060810b034e0142069c42b012e08fc0698f8c80a3))) (q (q (ReplayFast.packedGroup 6 0x65c1ee80131f82097c04f8f428027001401386f700a6065c1ee800b002500f602a8fb4804f3f6c01e8027012200fc02e8bc2807f050c006885700de011c76c402780a60214029803d012200fc4c48027045a000c7e0805f008a3d2a01fc03d051e0a440e48667007d00f6029803d0161009e23a841d012e009a042c50b000613840428fc0807b002401e40b180a6095c6f540918122059c0488053011d024604086f7000d02260058fbe80bb08b463d84cd0a16014c02e84768103014c630405d8b9a084c4c4805d026d014e0588005155d013e11c8088808b121c041403d80163b4201bc0051f72001404580a31f0a2c74731402388d6008c351803d006e300c1d5804f000a0c4c0f7809700763f6c7678f7b051a079c27b80451755013e6018037007a11e4011861b08d600a4189809722e20d641d580051fb6013c7bf83450fba09fa027c4f7009d00de60180230d4600dc01e861b08d630842678587093e0b0c5f18742807b008c351846b061a0ce4029803c809f079c04887f0807b00147ed846b06720eac18684e1133a4324002802304fe3ee2011c005009e11ac7de803d0045013e00280b51fb60014027804b08d600a40408ed31f6600f4017404f88d645c41bf838306be0c4c04a852b005202cc25a804f0a9e152c3d0408188d645c41ac8c030756020205ac46b01c2058415340538736061a027c31308d60a9c1558052807b45c41bf838318060eac18980950a56442c16a8fdb007a186c0148f451fb20d7c23c849f00d63f5a01ec359009e0d7c23c81390a9e1e8401e8e62809f00a4040804f1cc502461458090816745c41c1837f01ee0d7a056c0051f6500867a580731fc1004e0108012815700841214035804200d2023c021008d02a60108c5c80d7008403540a5804210f2050c0210bc1027e010877e813b00840b8409b80423162048c0210e5d0236010870081170084591408980421c32043c0210dbd0216010883681070084597408180420d9a03fc02121bd01f60108ab680f7008486c40798042179203ac1a700d901ce01080e480bf017c639407180421df2037d0ab00bf001418f805e80db00840d4406980421ada033c0210c050196010847a80c7008441840618a1e004202dc0210af9014601084e6805714240158097062609c40af8120809b0084526404b800a398a001c44d00060432024c1e502a5010e7f0803382863f1a017c0091bd9009e310844917fe10dc1544021800a0082012c1ff029a3f02011c0eb1dc5008601080231f8d008601085c51fda172c7ed85c91fee03cc08f40238b8a3fb42e58fdb001603bc6fa40218b963f6c2e28fed0b923fdc06c85071f8e0d240b3401d95b231040c6401584fe13c40d540139be617846f540058026030c00a801d000a081c07781c4802b0084011801501ba0d0474e40238112005600e8027002a008410380050646010c05790ab02861e941da907e802b009c00e800500b2005200ec005040e03bc0118033003a0084012802f03e605bc0248237030501260028389207a3bf473f8845014205dc7cd4025840e004c0028079205a0014191801300921744010820700f200cc0128043015e42ac824823703ea0784178404980420014103801300f200cc00283230086044408d4043840e010c00981a5000a03bc0e1401d803a004c0218005040e058430d803300c60094191802702de012c2e891830a0e272c3e7827d0802012438486d50d9609d431d845c8097032c144904d07423a0200ec013008600141038161006603bc037801d01fe02040c2804b041e08d4113404b800a081c1078235022500ce800802f840e001403c8012804f001410380430026069407780650385008e01181e50bb9008e077825a8027008c0028207004e004c06281e880270014013820701de004c2df821b0bb9004e00280130046081c01781e500c1009e01080050646010c013802f8026013401140278ba216448c14013800a010c103802707ea021c00990b905ce0962013c021000a0c8c02185910c16008c002820701de0c8c12d90ab004e050c3a28b230e39009e0028023040e009c077825b0065008e0538207000a020c0a880050086081c885844d02c200840778567204a4074301900a8043008c0108051009600bc0028207064642ac04e8f1a805f00141038027000a081c077802e80a3008c777402180463bbc010804b800a081c0778023005f0cf40254021800a008c7778207085603bc19e8323046642aa00ec01d0041008e011802f000a081c02881e500b60034030c207000a0c8c06e87450479016e002820701de0742028c023005e0136002820701de096c025c00501ba1d1459187a30505008e1038087000a0c8c85580430182185c012802300960ff434c83290c82088407683030e0e013404c851d01d206142ed404d8ba214340d686d48097001410380ef04b6009c017800d0067039c0024023808600141038027005e019400e800d000a081c077825b004500be0178005040e03bc2b38088805f003400282072002009e1e4910b066e055404583308043174430b802503fe141c0fb802713961f3c02d835f03021b5401086ca804f141c0e540238e8a3d82010c6ed0c6a44ec33d401d8a0e072c1fe4015a03a0074736401182fe0ab40348375012203540ac40058022005477480050042) (ReplayFast.packedGroup 5 0x3e0a017c28903761b640178aeb007207ec1b989fe804b00441448df5001608bc7e240119fee01240b38fc6801b004c0128ff7006e03bc008828900ea0c9c0068ed91db6013405087cb08f20f74423876c8023004c0128ff705123b740088fc6806f00a47e9401380c200dc0148005007e3b4c0068fbf00463fcc009804f1fad018601b8029000a3dfc1438ed3001a00447df4037800a3f6c01b823b1fee18840238fc71cc6002c00c8df480bf08ec7fb405d889a029202dc0051f61015e0458fb080ab00a4056405388423dfa000c0012155011e0008162808700041d4404180022b0a019c00103d100c60008a04804b00041324021800200c200fc00105310066000806e802f00147ed400980520022000c005006600840a78001000a3fd2000c005002e007c0128001010e3fcc11c81430032123c02086191f9900660028017003e009400080871fe600840308006802f001401280170042050c7e18019029e3fa200cc0190042001400b802502863f0c7f58007004200942158001015e076404c40198042001c0028017003e0094000823909120bf47c081431f8600842158018808300040128489003e020c226806a8043008401ec0051fa5008601e8001004a10ac05780210085005e0208001015e1414068801680830014019c033004900f600f8001046a00f40ca805b033200040128487003e08d43ee8753068a036c05d403da11601a200fc03d004a10ac00f403d804a00f400280411f663f6c012842b000202bc00c8098808300140ab8fb2807b01cc0004025800a3ee4012808b0d1900967dc8025004d00460118010804b00f404580970eda025c012809700ae3e0c0208045806e3f6a020c0231fe6025c8858049089a056c7c4403d80523ecc04b802901163dfa013c0051fc1004603d8ff280030014000803f012a3f82004c01102d500060228005103a022c002803f0126025401e8f7b1d9e01047db80011f7a13d4004844d2216009c6f44009851a13d42198531100637a43b08797079203e2000c005007e025401e8ecf000207c40048de8808b00140228fdb007e024c0028f7b012a108401e4045800a3f6c40e800502860a1c279809b015202343b28ed10d4e10ca01fc0051e9500be36c81bb03621e4c03c4027824e06ec1b440258012376a009c0970c3e00c404b841b08ce3b4c08b802e8007001401385cd004a00fc0098323090201147f9804700a63f2c242842b0006020a023c455001a019c77040458b9a004c0028027064612040cb850d016d0096002802703fe1bdc3ae8024807f00140484013800a004c19d80908027017400980050101004e0298005004e)) (q (ReplayFast.packedGroup 4 0x22c0398f8700ee3d32005c011000a0cec18f800b0086007c00c8017017a02a400a85911f0e3e047fb876b1f0619447f980351d7100460008026801f001400e8de8801700440058005003e3f6c0078fbb002602ac02d4013808610847bd400f803e00147ed800b0032003c0218052802300640058005003e3f6c0538043017a10847c0400f811237b2005c0051f6a0006002800b00023ee2005c029007a0034011800b000a3fca005c00b001a018c417800f000a3f9c76e801300223fd430f8021089a130c7fb80490089004602e80108027085c0094011800a45c401083590c4202740cd8ff6801f00147f6400d801a00147e3400d800a1f22005c013001e002c00b80050022017a005c00501de023c077800d00fe01c4869872d001601f412f8dda802700147dc400f8022003c0098055000a017c7ed4013800a003c0224011802200147dc838b0019004631080050006004407780191fb6012c0028029008e3dfc0458fb28023004400183e9000a022c06f4011800a000c02b8f7c800300143e4800d064a00145c48aa7036a08440088001022202f40288f7c8023001400d8fc6801b00140068013002237d4007800b011d00760458dda8023003400980110d4600940118ff30056007401d8037005e1f2c6ed402f851200bc03640378116) (q (ReplayFast.packedGroup 2 0x102007c00d000a002e7318043002200340008017000a10847c24007801a002c003803c801700340008017000a028c0188e6280030034004814f006600040028aaa80030004006803d000a37c4039800f00ee3732004c00b007a0034003c0070a1e0022005c00d0022019400580051f76004473180a3002e) (ReplayFast.packedGroup 1 0x24006814f007a003400280030016001c0008017000a3fb40958df48007001c008800d0002005c002800f00b2041c7fb8003005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32899 : (runProg 6 (evenMask 217) (s32899,get4 s32899 0) p32899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h67 h68 h74 h82 h83 h85 h89 h110 h114 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s32899 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3699,(R (R (R Z7693 u55 55) u89 89) u119 119),(R u65 Z28 65)⟩,⟨(R u96 Z1244 96),Z5147,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2028 u119 119),Z5849,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2840,(R Z6985 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z377,Z3875,(R (R Z7829 u55 55) u119 119),Z377⟩,⟨Z1478,Z5283,Z1478,Z1478⟩,⟨Z2201,(R (R Z6190 u74 74) u89 89),Z2201,Z2201⟩,⟨Z3051,Z7136,Z3051,Z3051⟩⟩,⟨⟨Z648,Z4757,Z648,Z648⟩,⟨(R u96 Z1644 96),Z5505,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2334,(R Z6500 u89 89),Z2334,Z2334⟩,⟨(R Z3235 u55 55),(R Z7257 u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4998,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1858,Z5697,Z1858,Z1858⟩,⟨(R u113 Z2512 113),Z6670,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,(R Z7417 u83 83),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3756,(R (R (R Z7723 u55 55) u89 89) u119 119),(R u65 Z221 65)⟩,⟨(R u82 Z1351 82),Z5183,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u112 Z2070 112),Z5870,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2936 113),(R (R Z7023 u55 55) u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u2 Z473 2),Z4012,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u32 Z1521 32),Z5330,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2228,(R Z6230 u74 74),Z2228,Z2228⟩,⟨Z3104,(R Z7173 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z669,Z4848,Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5541,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2359 48),Z6534,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7279 u55 55) u74 74) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u82 Z1028 82),Z5057,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1918,Z5723,Z1918,Z1918⟩,⟨(R (R Z2652 u50 50) u51 51),Z6708,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3531,Z7460,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z277,Z3799,(R (R Z7759 u55 55) u119 119),Z277⟩,⟨Z1385,Z5217,Z1385,Z1385⟩,⟨Z2122,(R Z6052 u83 83),Z2122,Z2122⟩,⟨(R Z2996 u114 114),(R Z7051 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z541,Z4308,Z541,Z541⟩,⟨(R u96 Z1560 96),Z5372,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2253 48),(R Z6298 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3132,(R Z7194 u74 74),Z3132,Z3132⟩⟩,⟨⟨Z735,Z4913,Z735,Z735⟩,⟨(R (R Z1787 u3 3) u33 33),Z5574,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2411 48),Z6580,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3388,(R (R Z7321 u83 83) u89 89),Z3388,Z3388⟩⟩,⟨⟨(R u82 Z1134 82),Z5077,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1951,Z5748,Z1951,Z1951⟩,⟨(R u49 Z2686 49),(R Z6908 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3613,(R Z7590 u83 83),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z320,Z3855,(R (R Z7793 u55 55) u119 119),Z320⟩,⟨(R u32 Z1432 32),Z5253,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2156,Z6112,Z2156,Z2156⟩,⟨Z3031,(R Z7099 u83 83),Z3031,Z3031⟩⟩,⟨⟨Z588,Z4652,Z588,Z588⟩,⟨(R u96 Z1603 96),Z5417,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2295,(R (R Z6406 u83 83) u89 89),Z2295,Z2295⟩,⟨Z3179,(R (R Z7225 u74 74) u83 83),Z3179,Z3179⟩⟩,⟨⟨Z764,Z4940,Z764,Z764⟩,⟨Z1824,Z5652,Z1824,Z1824⟩,⟨(R u48 Z2466 48),Z6624,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3445,(R (R Z7358 u55 55) u119 119),Z3445,Z3445⟩⟩,⟨⟨(R (R Z1199 u83 83) u119 119),Z5120,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z1984,Z5807,Z1984,Z1984⟩,⟨(R Z2756 u50 50),(R (R Z6942 u55 55) u119 119),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3652,(R (R (R Z7614 u55 55) u83 83) u119 119),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3706,(R Z7700 u89 89),(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5160,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2039 48),Z5855,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2865 u55 55),(R (R Z6997 u55 55) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z383,Z3879,Z383,Z383⟩,⟨(R u21 Z1484 21),Z5292,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2205,(R Z6200 u74 74),Z2205,Z2205⟩,⟨Z3061,Z7144,Z3061,Z3061⟩⟩,⟨⟨Z653,Z4773,Z653,Z653⟩,⟨(R u96 Z1648 96),Z5521,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2339,(R Z6510 u89 89),Z2339,Z2339⟩,⟨Z3253,(R Z7264 u74 74),Z3253,Z3253⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5011,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z6682,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,⟨Z3509,(R Z7422 u83 83),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3761,(R Z7732 u89 89),(R u65 Z233 65)⟩,⟨Z1363,Z5189,Z1363,Z1363⟩,⟨(R u112 Z2076 112),(R Z5887 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,(R (R Z7033 u55 55) u119 119),Z2962,Z2962⟩⟩,⟨⟨(R u2 Z477 2),Z4080,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u32 Z1532 32),Z5336,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2232,(R Z6244 u83 83),Z2232,Z2232⟩,⟨Z3109,(R Z7179 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z677,Z4867,Z677,Z677⟩,⟨Z1723,Z5557,Z1723,Z1723⟩,⟨(R u48 Z2363 48),Z6548,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3324,(R (R (R Z7287 u55 55) u74 74) u119 119),Z3324,Z3324⟩⟩,⟨⟨(R u21 Z1044 21),Z5061,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1923,Z5731,Z1923,Z1923⟩,⟨Z2663,Z6891,Z2663,Z2663⟩,⟨Z3553,(R (R Z7475 u55 55) u119 119),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z288,Z3826,(R (R Z7764 u55 55) u119 119),Z288⟩,⟨(R Z1409 u89 89),Z5227,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2134,Z6064,Z2134,Z2134⟩,⟨Z3005,Z7058,Z3005,Z3005⟩⟩,⟨⟨Z548,Z4516,Z548,Z548⟩,⟨(R u32 Z1575 32),Z5390,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2260 48),Z6310,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3151,(R Z7199 u74 74),Z3151,Z3151⟩⟩,⟨⟨Z739,Z4920,Z739,Z739⟩,⟨Z1796,Z5581,Z1796,Z1796⟩,⟨(R u112 Z2431 112),(R (R Z6586 u55 55) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3395,(R Z7325 u83 83),Z3395,Z3395⟩⟩,⟨⟨(R u82 Z1140 82),Z5091,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1957,Z5752,Z1957,Z1957⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6916 u74 74),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3617,(R Z7594 u83 83),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z340,Z3860,Z7801,Z340⟩,⟨(R u96 Z1450 96),Z5259,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2165,Z6148,Z2165,Z2165⟩,⟨Z3035,(R Z7121 u89 89),Z3035,Z3035⟩⟩,⟨⟨(R u68 Z600 68),Z4716,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u96 Z1607 96),Z5459,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2306,(R Z6422 u83 83),Z2306,Z2306⟩,⟨Z3184,(R (R Z7240 u74 74) u89 89),Z3184,Z3184⟩⟩,⟨⟨Z771,Z4965,Z771,Z771⟩,⟨(R Z1840 u4 4),Z5662,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2473 112),Z6636,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3451,(R (R Z7366 u55 55) u119 119),Z3451,Z3451⟩⟩,⟨⟨(R u32 Z1210 32),Z5132,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1999,Z5813,Z1999,Z1999⟩,⟨Z2764,(R (R Z6960 u83 83) u89 89),Z2764,Z2764⟩,⟨Z3658,(R Z7621 u83 83),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3716,(R Z7706 u89 89),(R u68 Z185 68)⟩,⟨Z1307,Z5167,Z1307,Z1307⟩,⟨(R u48 Z2047 48),Z5862,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2890 u119 119),Z7006,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z403,Z3883,Z403,Z403⟩,⟨Z1508,Z5302,Z1508,Z1508⟩,⟨Z2214,(R Z6212 u74 74),Z2214,Z2214⟩,⟨Z3075,Z7151,Z3075,Z3075⟩⟩,⟨⟨Z658,Z4802,Z658,Z658⟩,⟨(R u96 Z1652 96),Z5529,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2343 u110 110),(R (R (R Z6517 u55 55) u89 89) u119 119),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3262 u119 119),(R (R (R Z7268 u55 55) u74 74) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5036,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5706,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2626 u83 83) u119 119),(R (R Z6689 u55 55) u119 119),(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩,⟨Z3515,(R (R (R Z7440 u55 55) u89 89) u119 119),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3765,Z7740,(R u2 Z259 2)⟩,⟨Z1371,Z5197,Z1371,Z1371⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5934,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7042 u74 74) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z518,Z4148,Z518,Z518⟩,⟨(R u96 Z1546 96),Z5356,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2237,Z6272,Z2237,Z2237⟩,⟨Z3119,(R (R (R Z7184 u55 55) u74 74) u119 119),Z3119,Z3119⟩⟩,⟨⟨Z689,Z4888,Z689,Z689⟩,⟨Z1749,Z5562,Z1749,Z1749⟩,⟨(R u48 Z2403 48),(R (R Z6554 u55 55) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,(R Z7291 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z5065,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z1930,Z5739,Z1930,Z1930⟩,⟨Z2673,(R (R Z6897 u55 55) u119 119),Z2673,Z2673⟩,⟨Z3560,(R (R Z7578 u83 83) u89 89),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3830,(R (R Z7772 u55 55) u119 119),(R Z295 u66 66)⟩,⟨(R u32 Z1418 32),Z5234,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2140,Z6084,Z2140,Z2140⟩,⟨(R (R Z3020 u51 51) u57 57),Z7067,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z559 u67 67),Z4536,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1579 32),Z5402,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2274 112),Z6324,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3155,(R (R Z7217 u74 74) u83 83),Z3155,Z3155⟩⟩,⟨⟨Z743,Z4927,Z743,Z743⟩,⟨(R Z1813 u67 67),Z5597,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u112 Z2435 112),Z6602,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3427,(R Z7344 u89 89),Z3427,Z3427⟩⟩,⟨⟨(R u21 Z1149 21),Z5101,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1966,Z5778,Z1966,Z1966⟩,⟨(R u113 Z2724 113),Z6923,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3632,(R Z7600 u83 83),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3864,Z7810,(R Z348 u67 67)⟩,⟨(R u96 Z1457 96),Z5263,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2184 u74 74) u110 110),Z6160,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3043,(R Z7126 u89 89),Z3043,Z3043⟩⟩,⟨⟨Z622,Z4734,Z622,Z622⟩,⟨(R u32 Z1629 32),Z5476,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2312,(R (R (R Z6434 u55 55) u83 83) u119 119),Z2312,Z2312⟩,⟨(R Z3208 u110 110),(R (R Z7246 u74 74) u89 89),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z775,Z4973,Z775,Z775⟩,⟨Z1846,Z5671,Z1846,Z1846⟩,⟨(R u112 Z2481 112),Z6644,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3456,Z7381,Z3456,Z3456⟩⟩,⟨⟨(R u32 Z1218 32),Z5138,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2010,Z5817,Z2010,Z2010⟩,⟨Z2775,(R Z6964 u83 83),Z2775,Z2775⟩,⟨Z3666,(R Z7626 u83 83),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3733,(R Z7710 u89 89),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R Z1329 u18 18),Z5177,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u112 Z2061 112),Z5866,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2924 113),Z7013,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3980,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1516 u85 85),Z5306,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2223,(R Z6222 u74 74),Z2223,Z2223⟩,⟨Z3081,(R (R Z7159 u55 55) u119 119),Z3081,Z3081⟩⟩,⟨⟨Z665,Z4819,Z665,Z665⟩,⟨(R u96 Z1656 96),Z5536,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2349 48),(R Z6524 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7273 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z989,Z5046,Z989,Z989⟩,⟨Z1901,Z5716,Z1901,Z1901⟩,⟨Z2647,(R (R Z6696 u55 55) u119 119),Z2647,Z2647⟩,⟨Z3522,(R (R Z7449 u55 55) u119 119),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z3773,(R (R Z7750 u55 55) u119 119),(R u2 Z265 2)⟩,⟨Z1376,Z5206,Z1376,Z1376⟩,⟨Z2113,Z6032,Z2113,Z2113⟩,⟨Z2988,(R Z7046 u74 74),Z2988,Z2988⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4212,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z5361,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2243 48),Z6284,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3127 u57 57),(R (R Z7189 u74 74) u83 83),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4904,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5566,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2407 48),Z6564,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3341,Z7297,Z3341,Z3341⟩⟩,⟨⟨(R u21 Z1104 21),Z5069,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1937,Z5744,Z1937,Z1937⟩,⟨(R Z2677 u114 114),(R Z6901 u74 74),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3572,(R (R (R (R Z7584 u55 55) u83 83) u89 89) u119 119),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z300,Z3847,Z7788,Z300⟩,⟨(R u32 Z1425 32),Z5247,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2146,Z6096,Z2146,Z2146⟩,⟨Z3026,Z7080,Z3026,Z3026⟩⟩,⟨⟨(R Z564 u67 67),Z4600,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1599 96),Z5409,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2281 112),(R (R Z6334 u55 55) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3163,(R (R Z7221 u74 74) u83 83),Z3163,Z3163⟩⟩,⟨⟨Z748,Z4932,Z748,Z748⟩,⟨Z1818,Z5624,Z1818,Z1818⟩,⟨(R u48 Z2457 48),Z6612,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3434,(R Z7352 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5110,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z1974 u110 110),Z5788,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2749,Z6931,Z2749,Z2749⟩,⟨Z3645,(R Z7604 u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z353,Z3870,(R (R Z7814 u55 55) u119 119),Z353⟩,⟨Z1472,Z5267,Z1472,Z1472⟩,⟨Z2189,(R Z6174 u74 74),Z2189,Z2189⟩,⟨Z3047,Z7130,Z3047,Z3047⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4746,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1638 32),Z5498,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2318,(R Z6448 u83 83),Z2318,Z2318⟩,⟨Z3224,(R Z7250 u74 74),Z3224,Z3224⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4992,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u68 Z1853 68),Z5685,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u112 Z2485 112),Z6656,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3464,Z7397,Z3464,Z3464⟩⟩,⟨⟨(R u96 Z1236 96),Z5143,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2021,Z5831,Z2021,Z2021⟩,⟨(R Z2782 u114 114),(R Z6970 u83 83),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3675,(R Z7630 u83 83),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3701,(R Z7695 u89 89),(R u65 Z30 65)⟩,⟨(R u96 Z1245 96),Z5152,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2032 48),Z5851,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2852,(R (R (R Z6988 u55 55) u89 89) u119 119),Z2852,Z2852⟩⟩,⟨⟨(R Z378 u4 4),Z3876,(R (R Z7844 u55 55) u119 119),(R Z378 u4 4)⟩,⟨Z1479,Z5284,Z1479,Z1479⟩,⟨Z2202,(R (R Z6192 u74 74) u89 89),Z2202,Z2202⟩,⟨Z3052,Z7138,Z3052,Z3052⟩⟩,⟨⟨Z650,Z4760,Z650,Z650⟩,⟨(R u96 Z1645 96),Z5507,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2335,(R Z6502 u89 89),Z2335,Z2335⟩,⟨(R Z3236 u55 55),(R Z7258 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5000,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u68 Z1859 68),Z5698,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2513 113),Z6672,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3503,(R Z7418 u83 83),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3758,(R (R (R Z7727 u55 55) u89 89) u119 119),(R u65 Z225 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5184,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2071 112),Z5871,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,(R (R Z7027 u55 55) u119 119),Z2946,Z2946⟩⟩,⟨⟨(R u2 Z474 2),Z4024,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u32 Z1522 32),Z5332,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2229,(R Z6231 u74 74),Z2229,Z2229⟩,⟨Z3105,(R (R Z7175 u74 74) u83 83),Z3105,Z3105⟩⟩,⟨⟨Z670,Z4850,Z670,Z670⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5545,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2360 48),Z6540,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7283 u55 55) u74 74) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u82 (R u68 Z1029 68) 82),Z5058,(R u82 (R u68 Z1029 68) 82),(R u82 (R u68 Z1029 68) 82)⟩,⟨Z1919,Z5724,Z1919,Z1919⟩,⟨Z2659,Z6712,Z2659,Z2659⟩,⟨Z3533,(R (R Z7464 u55 55) u119 119),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z282,Z3810,Z7760,Z282⟩,⟨Z1405,Z5221,Z1405,Z1405⟩,⟨Z2130,(R Z6058 u89 89),Z2130,Z2130⟩,⟨(R Z2997 u114 114),(R Z7052 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z542,Z4416,Z542,Z542⟩,⟨Z1572,Z5377,Z1572,Z1572⟩,⟨(R u48 Z2254 48),(R Z6300 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3133,(R Z7195 u74 74),Z3133,Z3133⟩⟩,⟨⟨Z736,Z4914,Z736,Z736⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5575,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),Z6582,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3392,(R Z7322 u83 83),Z3392,Z3392⟩⟩,⟨⟨Z1137,Z5083,Z1137,Z1137⟩,⟨Z1953,Z5749,Z1953,Z1953⟩,⟨(R u49 Z2687 49),(R Z6909 u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3614,(R Z7591 u83 83),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3856,Z7794,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1440 96),Z5256,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2159,(R Z6120 u83 83),Z2159,Z2159⟩,⟨Z3032,(R (R (R Z7103 u55 55) u83 83) u119 119),Z3032,Z3032⟩⟩,⟨⟨(R Z590 u4 4),Z4668,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1604 96),Z5422,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2300,(R (R Z6408 u83 83) u89 89),Z2300,Z2300⟩,⟨Z3180,(R (R Z7226 u74 74) u83 83),Z3180,Z3180⟩⟩,⟨⟨Z765,Z4946,Z765,Z765⟩,⟨Z1826,Z5658,Z1826,Z1826⟩,⟨(R u48 Z2467 48),Z6628,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3446,Z7360,Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5122,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z1988,Z5809,Z1988,Z1988⟩,⟨(R Z2757 u50 50),Z6943,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3653,(R Z7615 u83 83),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3708,(R (R (R Z7701 u55 55) u89 89) u119 119),(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5161,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),Z5856,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2866,Z7000,Z2866,Z2866⟩⟩,⟨⟨(R u68 Z385 68),Z3880,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1485,Z5293,Z1485,Z1485⟩,⟨Z2206,(R Z6202 u74 74),Z2206,Z2206⟩,⟨Z3066,Z7147,Z3066,Z3066⟩⟩,⟨⟨Z654,Z4777,Z654,Z654⟩,⟨(R u96 Z1649 96),Z5524,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2340,(R Z6512 u89 89),Z2340,Z2340⟩,⟨Z3256,(R Z7265 u74 74),Z3256,Z3256⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5028,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1873,Z5702,Z1873,Z1873⟩,⟨(R u113 Z2603 113),Z6684,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3510,(R Z7434 u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3762,Z7733,(R u65 Z238 65)⟩,⟨Z1364,Z5191,Z1364,Z1364⟩,⟨Z2083,Z5914,Z2083,Z2083⟩,⟨Z2965,(R Z7037 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z478,Z4084,Z478,Z478⟩,⟨(R u32 Z1533 32),Z5337,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2233,(R Z6252 u89 89),Z2233,Z2233⟩,⟨Z3113,(R Z7180 u74 74),Z3113,Z3113⟩⟩,⟨⟨Z678,Z4875,Z678,Z678⟩,⟨(R u2 Z1727 2),Z5558,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2364 48),Z6550,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3326,(R (R (R Z7288 u55 55) u74 74) u119 119),Z3326,Z3326⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5062,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1924,Z5733,Z1924,Z1924⟩,⟨Z2664,Z6892,Z2664,Z2664⟩,⟨Z3555,(R (R Z7483 u55 55) u119 119),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z289,Z3827,(R (R Z7765 u55 55) u119 119),Z289⟩,⟨(R (R Z1410 u83 83) u89 89),Z5228,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2135,Z6072,Z2135,Z2135⟩,⟨Z3006,Z7060,Z3006,Z3006⟩⟩,⟨⟨Z550,Z4520,Z550,Z550⟩,⟨(R u32 Z1576 32),Z5395,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2261 48),Z6312,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3152,(R Z7200 u74 74),Z3152,Z3152⟩⟩,⟨⟨Z740,Z4921,Z740,Z740⟩,⟨Z1797,Z5583,Z1797,Z1797⟩,⟨(R u112 Z2432 112),(R (R Z6587 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3397,(R (R (R Z7328 u55 55) u83 83) u119 119),Z3397,Z3397⟩⟩,⟨⟨Z1141,Z5093,Z1141,Z1141⟩,⟨Z1960,Z5757,Z1960,Z1960⟩,⟨(R u49 (R u21 Z2700 21) 49),Z6917,(R u49 (R u21 Z2700 21) 49),(R u49 (R u21 Z2700 21) 49)⟩,⟨Z3618,(R Z7595 u83 83),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z341,Z3861,(R (R Z7804 u55 55) u119 119),Z341⟩,⟨(R u96 Z1451 96),Z5260,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2170,Z6152,Z2170,Z2170⟩,⟨Z3037,(R Z7123 u89 89),Z3037,Z3037⟩⟩,⟨⟨(R Z614 u74 74),Z4720,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1608 96),Z5462,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2308,(R Z6428 u83 83),Z2308,Z2308⟩,⟨Z3189,(R (R Z7241 u74 74) u89 89),Z3189,Z3189⟩⟩,⟨⟨Z772,Z4968,Z772,Z772⟩,⟨(R Z1843 u4 4),Z5663,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2474 112),(R (R Z6638 u55 55) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3452,(R (R Z7373 u55 55) u119 119),Z3452,Z3452⟩⟩,⟨⟨(R u32 Z1212 32),Z5133,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2002 u55 55),Z5814,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2769,(R Z6961 u83 83),Z2769,Z2769⟩,⟨Z3660,(R Z7622 u83 83),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3719,(R Z7707 u89 89),(R u68 Z186 68)⟩,⟨Z1311,Z5170,Z1311,Z1311⟩,⟨(R u48 Z2048 48),Z5863,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2891 u119 119),Z7007,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R u65 Z443 65),Z3885,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5303,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2215,(R Z6216 u74 74),Z2215,Z2215⟩,⟨Z3077,(R (R Z7154 u55 55) u119 119),Z3077,Z3077⟩⟩,⟨⟨Z659,Z4804,Z659,Z659⟩,⟨(R u96 Z1653 96),Z5530,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2344 u110 110),(R (R (R Z6519 u55 55) u89 89) u119 119),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3264,(R Z7269 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5041,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5707,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2628,(R (R Z6690 u55 55) u119 119),Z2628,Z2628⟩,⟨Z3517,(R Z7442 u89 89),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z261,Z3767,Z7743,Z261⟩,⟨Z1372,Z5201,Z1372,Z1372⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z5938 u55 55) u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2978,(R Z7043 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z519,Z4168,Z519,Z519⟩,⟨(R u96 Z1547 96),Z5357,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2238,Z6276,Z2238,Z2238⟩,⟨Z3120,(R Z7185 u74 74),Z3120,Z3120⟩⟩,⟨⟨Z694,Z4900,Z694,Z694⟩,⟨(R Z1759 u114 114),Z5563,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2404 48),(R (R Z6555 u55 55) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,(R Z7292 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z5066,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1931,Z5741,Z1931,Z1931⟩,⟨Z2674,Z6898,Z2674,Z2674⟩,⟨Z3561,(R (R Z7579 u83 83) u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3831,Z7775,(R Z296 u66 66)⟩,⟨(R u32 Z1419 32),Z5236,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2141,(R (R Z6086 u55 55) u119 119),Z2141,Z2141⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7071 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z560 u67 67),Z4548,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1580 32),Z5406,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2275 112),Z6328,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3156,(R (R Z7218 u74 74) u83 83),Z3156,Z3156⟩⟩,⟨⟨Z745,Z4929,Z745,Z745⟩,⟨(R Z1814 u67 67),Z5601,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u112 Z2436 112),Z6604,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3428,(R Z7345 u89 89),Z3428,Z3428⟩⟩,⟨⟨(R u21 Z1159 21),Z5104,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1969,Z5779,Z1969,Z1969⟩,⟨(R (R Z2731 u85 85) u119 119),Z6924,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3639,(R (R (R Z7601 u55 55) u83 83) u119 119),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z3866,Z7811,(R Z349 u67 67)⟩,⟨(R u96 Z1458 96),Z5264,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6168,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3044,(R Z7127 u89 89),Z3044,Z3044⟩⟩,⟨⟨Z628,Z4737,Z628,Z628⟩,⟨(R u32 Z1632 32),Z5478,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2313,(R (R (R Z6436 u55 55) u83 83) u119 119),Z2313,Z2313⟩,⟨(R Z3210 u110 110),(R (R Z7247 u74 74) u89 89),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z777,Z4974,Z777,Z777⟩,⟨Z1847,Z5678,Z1847,Z1847⟩,⟨(R u112 Z2482 112),Z6648,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3460,(R (R Z7384 u55 55) u119 119),Z3460,Z3460⟩⟩,⟨⟨(R u32 Z1219 32),Z5139,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2014,Z5826,Z2014,Z2014⟩,⟨Z2776,(R Z6965 u83 83),Z2776,Z2776⟩,⟨Z3668,(R (R (R Z7627 u55 55) u83 83) u119 119),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3735,(R Z7711 u89 89),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1330,Z5178,Z1330,Z1330⟩,⟨(R u112 Z2064 112),Z5867,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2927 113),Z7015,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u2 Z470 2),Z3984,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5308,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2224,(R Z6224 u74 74),Z2224,Z2224⟩,⟨Z3092,(R (R Z7167 u55 55) u119 119),Z3092,Z3092⟩⟩,⟨⟨Z666,Z4820,Z666,Z666⟩,⟨(R u96 Z1657 96),Z5537,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2350 48),(R Z6528 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7274 u55 55) u74 74) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z996,Z5053,Z996,Z996⟩,⟨Z1905,Z5720,Z1905,Z1905⟩,⟨Z2648,(R (R Z6698 u55 55) u119 119),Z2648,Z2648⟩,⟨Z3524,Z7451,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z267,Z3774,Z7751,Z267⟩,⟨Z1378,Z5211,Z1378,Z1378⟩,⟨Z2115,(R Z6034 u74 74),Z2115,Z2115⟩,⟨Z2991,(R Z7048 u74 74),Z2991,Z2991⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4224,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z5362,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2247 48),Z6288,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3128 u57 57),(R (R Z7191 u74 74) u89 89),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z721 u110 110),Z4907,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1765,Z5570,Z1765,Z1765⟩,⟨(R u48 Z2408 48),Z6572,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3375,(R (R Z7303 u55 55) u119 119),Z3375,Z3375⟩⟩,⟨⟨(R u21 Z1105 21),Z5070,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1943,Z5745,Z1943,Z1943⟩,⟨(R Z2678 u114 114),(R Z6902 u74 74),(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3575,(R (R Z7586 u83 83) u89 89),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z308,Z3848,Z7789,Z308⟩,⟨(R u32 Z1426 32),Z5248,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2153,Z6098,Z2153,Z2153⟩,⟨Z3028,Z7081,Z3028,Z3028⟩⟩,⟨⟨Z565,Z4616,Z565,Z565⟩,⟨(R u96 Z1600 96),Z5410,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),(R (R Z6336 u55 55) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3166,(R (R Z7222 u74 74) u83 83),Z3166,Z3166⟩⟩,⟨⟨Z749,Z4933,Z749,Z749⟩,⟨Z1819,Z5642,Z1819,Z1819⟩,⟨(R u48 Z2461 48),(R (R Z6614 u55 55) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3436,Z7353,Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5113,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R Z1976 u110 110),Z5800,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2750,(R Z6933 u83 83),Z2750,Z2750⟩,⟨Z3647,(R (R (R Z7608 u55 55) u83 83) u119 119),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z356,Z3872,Z7815,Z356⟩,⟨(R u21 Z1474 21),Z5272,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2192,(R Z6176 u74 74),Z2192,Z2192⟩,⟨Z3048,Z7132,Z3048,Z3048⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4751,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1640 32),Z5499,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2319,(R Z6494 u89 89),Z2319,Z2319⟩,⟨(R Z3232 u55 55),(R (R (R Z7253 u55 55) u74 74) u119 119),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4994,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u68 Z1854 68),Z5686,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z6660 u55 55) u119 119),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3465,(R (R Z7412 u83 83) u89 89),Z3465,Z3465⟩⟩,⟨⟨(R u96 Z1238 96),Z5144,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2024 u119 119),Z5834,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2783 u114 114),(R Z6982 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3677,(R Z7688 u89 89),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3703,(R Z7696 u89 89),(R u65 Z32 65)⟩,⟨(R u96 Z1247 96),Z5156,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2035 48),Z5852,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2853,(R Z6991 u89 89),Z2853,Z2853⟩⟩,⟨⟨(R Z379 u4 4),Z3877,(R (R Z7845 u55 55) u119 119),(R Z379 u4 4)⟩,⟨(R u21 Z1480 21),Z5285,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2203,(R Z6194 u74 74),Z2203,Z2203⟩,⟨Z3054,Z7140,Z3054,Z3054⟩⟩,⟨⟨Z651,Z4763,Z651,Z651⟩,⟨(R u96 Z1646 96),Z5508,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2336,(R Z6504 u89 89),Z2336,Z2336⟩,⟨Z3249,(R Z7260 u74 74),Z3249,Z3249⟩⟩,⟨⟨(R u82 Z920 82),Z5001,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u68 Z1860 68),Z5699,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2515 113),(R (R Z6676 u55 55) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,(R (R (R Z7419 u55 55) u83 83) u119 119),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3759,(R (R (R Z7728 u55 55) u89 89) u119 119),(R u65 Z227 65)⟩,⟨Z1360,Z5185,Z1360,Z1360⟩,⟨(R u112 Z2073 112),Z5872,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2958,Z7030,Z2958,Z2958⟩⟩,⟨⟨Z475,Z4028,Z475,Z475⟩,⟨(R u32 Z1523 32),Z5333,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2230,(R Z6232 u74 74),Z2230,Z2230⟩,⟨Z3107,(R (R Z7177 u74 74) u89 89),Z3107,Z3107⟩⟩,⟨⟨Z671,Z4854,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5547,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2361 48),Z6542,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3320,(R Z7285 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u82 Z1030 82),Z5059,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1920,Z5727,Z1920,Z1920⟩,⟨Z2661,Z6885,Z2661,Z2661⟩,⟨Z3536,Z7466,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z283,Z3813,Z7762,Z283⟩,⟨(R (R Z1407 u83 83) u89 89),Z5223,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2131,(R Z6060 u89 89),Z2131,Z2131⟩,⟨(R Z2998 u114 114),(R Z7055 u83 83),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z544,Z4508,Z544,Z544⟩,⟨(R u32 Z1573 32),Z5381,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2255 48),(R Z6306 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3140,(R Z7197 u74 74),Z3140,Z3140⟩⟩,⟨⟨Z737,Z4915,Z737,Z737⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5576,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2429 112),Z6584,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3393,(R Z7323 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R u82 Z1138 82),Z5087,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1954,Z5750,Z1954,Z1954⟩,⟨(R u49 (R u21 Z2688 21) 49),(R (R (R Z6913 u55 55) u74 74) u119 119),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3615,(R Z7592 u83 83),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3858,Z7795,(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),Z5257,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2162,(R Z6126 u89 89),Z2162,Z2162⟩,⟨Z3033,(R Z7118 u89 89),Z3033,Z3033⟩⟩,⟨⟨(R Z591 u4 4),Z4688,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1605 96),Z5453,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2304,(R Z6410 u83 83),Z2304,Z2304⟩,⟨Z3181,(R (R Z7238 u74 74) u89 89),Z3181,Z3181⟩⟩,⟨⟨Z767,Z4950,Z767,Z767⟩,⟨Z1830,Z5660,Z1830,Z1830⟩,⟨(R u48 Z2468 48),Z6632,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3447,Z7361,Z3447,Z3447⟩⟩,⟨⟨(R u32 Z1206 32),Z5126,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1990,Z5810,Z1990,Z1990⟩,⟨(R Z2759 u50 50),Z6944,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3654,(R Z7616 u83 83),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3710,(R Z7704 u89 89),(R u2 (R u1 Z44 1) 2)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5163,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z5859,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2878,Z7001,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z386 68),Z3881,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u21 Z1486 21),Z5298,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2208,(R Z6206 u74 74),Z2208,Z2208⟩,⟨Z3073,(R (R Z7148 u55 55) u119 119),Z3073,Z3073⟩⟩,⟨⟨Z656,Z4779,Z656,Z656⟩,⟨(R u96 Z1650 96),Z5525,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2341,(R Z6514 u89 89),Z2341,Z2341⟩,⟨Z3260,(R Z7266 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5034,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1879,Z5704,Z1879,Z1879⟩,⟨(R u113 Z2604 113),Z6686,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3512,(R Z7435 u89 89),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3763,(R (R Z7737 u55 55) u119 119),(R Z244 u85 85)⟩,⟨Z1369,Z5192,Z1369,Z1369⟩,⟨Z2084,Z5922,Z2084,Z2084⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7038 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u2 Z479 2),Z4116,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u32 Z1534 32),Z5338,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2235,Z6256,Z2235,Z2235⟩,⟨Z3114,(R Z7181 u74 74),Z3114,Z3114⟩⟩,⟨⟨Z679,Z4876,Z679,Z679⟩,⟨(R u2 Z1730 2),Z5559,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨Z2401,Z6552,Z2401,Z2401⟩,⟨Z3328,(R (R (R Z7289 u55 55) u74 74) u119 119),Z3328,Z3328⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5063,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1927,Z5734,Z1927,Z1927⟩,⟨Z2671,Z6893,Z2671,Z2671⟩,⟨Z3557,(R (R Z7484 u55 55) u119 119),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z293,Z3828,Z7768,Z293⟩,⟨(R Z1411 u83 83),Z5229,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2136,Z6076,Z2136,Z2136⟩,⟨Z3009,(R (R Z7064 u55 55) u119 119),Z3009,Z3009⟩⟩,⟨⟨Z551,Z4524,Z551,Z551⟩,⟨(R u32 Z1577 32),Z5396,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2269 112),Z6320,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3153,(R Z7201 u74 74),Z3153,Z3153⟩⟩,⟨⟨Z741,Z4923,Z741,Z741⟩,⟨Z1799,Z5585,Z1799,Z1799⟩,⟨(R u112 Z2433 112),(R (R Z6588 u55 55) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3399,(R Z7330 u83 83),Z3399,Z3399⟩⟩,⟨⟨(R Z1145 u85 85),Z5097,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1962,Z5759,Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R Z6919 u83 83),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3619,(R Z7596 u83 83),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z342,Z3862,(R (R Z7808 u55 55) u119 119),Z342⟩,⟨(R u96 Z1452 96),Z5261,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2176,(R (R Z6154 u55 55) u119 119),Z2176,Z2176⟩,⟨Z3041,(R (R (R Z7124 u55 55) u89 89) u119 119),Z3041,Z3041⟩⟩,⟨⟨Z618,Z4724,Z618,Z618⟩,⟨Z1624,Z5463,Z1624,Z1624⟩,⟨Z2310,(R Z6432 u83 83),Z2310,Z2310⟩,⟨Z3191,(R (R Z7243 u74 74) u89 89),Z3191,Z3191⟩⟩,⟨⟨Z773,Z4971,Z773,Z773⟩,⟨(R Z1844 u4 4),Z5668,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2475 112),(R (R Z6640 u55 55) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3454,Z7375,Z3454,Z3454⟩⟩,⟨⟨(R u32 Z1215 32),Z5136,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,Z5815,Z2004,Z2004⟩,⟨Z2770,(R Z6962 u83 83),Z2770,Z2770⟩,⟨Z3663,(R (R (R Z7623 u55 55) u83 83) u119 119),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3722,(R (R (R Z7708 u55 55) u89 89) u119 119),(R u68 Z187 68)⟩,⟨Z1314,Z5173,Z1314,Z1314⟩,⟨(R u48 Z2050 48),Z5864,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2892,Z7008,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5304,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2217,(R (R (R Z6218 u55 55) u74 74) u119 119),Z2217,Z2217⟩,⟨Z3078,Z7155,Z3078,Z3078⟩⟩,⟨⟨Z660,Z4812,Z660,Z660⟩,⟨(R u96 Z1654 96),Z5531,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2345 u110 110),(R (R (R Z6520 u55 55) u89 89) u119 119),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7270 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5042,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1899,Z5712,Z1899,Z1899⟩,⟨Z2645,(R (R Z6692 u55 55) u119 119),Z2645,Z2645⟩,⟨Z3519,Z7444,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z262,Z3769,(R (R Z7744 u55 55) u119 119),Z262⟩,⟨Z1374,Z5202,Z1374,Z1374⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5943,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2984,(R Z7044 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z522,Z4172,Z522,Z522⟩,⟨(R u96 Z1548 96),Z5359,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2240,(R (R Z6278 u55 55) u119 119),Z2240,Z2240⟩,⟨Z3121,(R Z7186 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z695,Z4902,Z695,Z695⟩,⟨(R (R Z1761 u66 66) u114 114),Z5564,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2405 48),(R (R Z6556 u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,(R Z7294 u83 83),Z3337,Z3337⟩⟩,⟨⟨Z1095,Z5067,Z1095,Z1095⟩,⟨Z1932,Z5742,Z1932,Z1932⟩,⟨(R Z2675 u114 114),Z6899,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3564,(R (R Z7581 u83 83) u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3832,(R (R Z7778 u55 55) u119 119),(R Z298 u66 66)⟩,⟨(R u32 Z1420 32),Z5240,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2144,(R (R Z6088 u55 55) u119 119),Z2144,Z2144⟩,⟨(R (R Z3023 u51 51) u57 57),Z7072,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z562 u67 67),Z4568,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1581 32),Z5407,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2279 112),Z6332,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3157,(R (R Z7219 u74 74) u83 83),Z3157,Z3157⟩⟩,⟨⟨Z746,Z4930,Z746,Z746⟩,⟨(R Z1815 u67 67),Z5603,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u112 Z2437 112),Z6606,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3432,(R Z7346 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u21 Z1160 21),Z5107,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z1971 u110 110),Z5784,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2734,Z6925,Z2734,Z2734⟩,⟨Z3642,(R Z7602 u83 83),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3868,(R (R Z7812 u55 55) u119 119),(R Z351 u67 67)⟩,⟨Z1466,Z5265,Z1466,Z1466⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6170 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3045,Z7128,Z3045,Z3045⟩⟩,⟨⟨Z634,Z4743,Z634,Z634⟩,⟨(R u32 Z1633 32),Z5479,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2314,(R Z6440 u83 83),Z2314,Z2314⟩,⟨Z3211,(R Z7248 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4975,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u68 Z1848 68),Z5679,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 Z2483 112),Z6650,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3462,(R (R Z7393 u55 55) u119 119),Z3462,Z3462⟩⟩,⟨⟨(R u32 Z1221 32),Z5141,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2016,Z5827,Z2016,Z2016⟩,⟨Z2780,(R (R (R Z6967 u55 55) u83 83) u119 119),Z2780,Z2780⟩,⟨Z3670,(R (R (R Z7628 u55 55) u83 83) u119 119),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3738,(R (R (R Z7714 u55 55) u89 89) u119 119),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R Z1333 u18 18),Z5179,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u112 Z2065 112),Z5868,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2930 113),(R (R Z7018 u55 55) u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z471,Z3988,Z471,Z471⟩,⟨(R (R Z1518 u85 85) u89 89),Z5309,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2226,(R Z6228 u74 74),Z2226,Z2226⟩,⟨Z3101,(R (R Z7168 u55 55) u119 119),Z3101,Z3101⟩⟩,⟨⟨Z667,Z4825,Z667,Z667⟩,⟨(R u96 Z1658 96),Z5539,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2351 48),(R Z6530 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7276 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5055,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨Z1906,Z5721,Z1906,Z1906⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6700 u55 55) u119 119),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3525,Z7452,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3793,Z7752,(R Z271 u5 5)⟩,⟨Z1380,Z5213,Z1380,Z1380⟩,⟨Z2116,(R Z6036 u74 74),Z2116,Z2116⟩,⟨(R Z2993 u114 114),(R (R (R Z7049 u55 55) u74 74) u119 119),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4232,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z5368,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2248 48),Z6290,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3130 u57 57),(R Z7192 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4909,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1770,Z5571,Z1770,Z1770⟩,⟨(R u48 Z2409 48),Z6574,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3384,Z7305,Z3384,Z3384⟩⟩,⟨⟨(R Z1121 u18 18),Z5071,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1948,Z5746,Z1948,Z1948⟩,⟨(R Z2680 u114 114),(R (R Z6904 u74 74) u83 83),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3578,(R (R Z7587 u83 83) u89 89),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z309,Z3852,Z7790,Z309⟩,⟨(R u32 Z1430 32),Z5250,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2154,Z6100,Z2154,Z2154⟩,⟨Z3029,(R Z7097 u83 83),Z3029,Z3029⟩⟩,⟨⟨Z569,Z4620,Z569,Z569⟩,⟨(R u96 Z1601 96),Z5411,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),Z6344,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3167,(R (R (R (R Z7223 u55 55) u74 74) u83 83) u119 119),Z3167,Z3167⟩⟩,⟨⟨Z761,Z4935,Z761,Z761⟩,⟨Z1820,Z5643,Z1820,Z1820⟩,⟨(R u48 Z2462 48),(R (R Z6616 u55 55) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3437,Z7354,Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5114,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z1977,Z5801,Z1977,Z1977⟩,⟨Z2754,(R Z6935 u89 89),Z2754,Z2754⟩,⟨Z3649,(R Z7609 u83 83),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z357,Z3873,Z7817,Z357⟩,⟨Z1476,Z5280,Z1476,Z1476⟩,⟨Z2193,(R (R Z6182 u74 74) u83 83),Z2193,Z2193⟩,⟨Z3049,(R (R Z7133 u55 55) u119 119),Z3049,Z3049⟩⟩,⟨⟨Z645,Z4753,Z645,Z645⟩,⟨(R u32 Z1642 32),Z5501,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2332,(R Z6496 u89 89),Z2332,Z2332⟩,⟨(R Z3233 u55 55),(R Z7255 u74 74),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4995,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1856,Z5687,Z1856,Z1856⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6664,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3467,(R Z7413 u83 83),Z3467,Z3467⟩⟩,⟨⟨(R u96 Z1241 96),Z5145,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,Z5837,Z2025,Z2025⟩,⟨(R Z2785 u114 114),(R Z6983 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3680,(R Z7689 u89 89),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3704,(R Z7698 u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1255,Z5158,Z1255,Z1255⟩,⟨(R u48 Z2038 48),Z5853,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2864 u55 55),Z6993,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u68 Z380 68),Z3878,(R (R Z7851 u55 55) u119 119),(R u68 Z380 68)⟩,⟨(R u21 Z1483 21),Z5291,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2204,(R Z6196 u74 74),Z2204,Z2204⟩,⟨Z3060,(R (R Z7141 u55 55) u119 119),Z3060,Z3060⟩⟩,⟨⟨Z652,Z4767,Z652,Z652⟩,⟨(R u96 Z1647 96),Z5516,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2338,(R Z6506 u89 89),Z2338,Z2338⟩,⟨Z3250,(R (R (R Z7261 u55 55) u74 74) u119 119),Z3250,Z3250⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5007,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1865,Z5700,Z1865,Z1865⟩,⟨(R u113 Z2516 113),Z6680,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,(R Z7421 u83 83),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3760,(R (R (R Z7729 u55 55) u89 89) u119 119),(R u65 Z231 65)⟩,⟨Z1362,Z5186,Z1362,Z1362⟩,⟨(R u112 Z2074 112),Z5879,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,(R (R Z7031 u55 55) u119 119),Z2959,Z2959⟩⟩,⟨⟨(R u2 Z476 2),Z4044,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R u32 Z1531 32),Z5334,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2231,Z6236,Z2231,Z2231⟩,⟨Z3108,(R Z7178 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z676,Z4858,Z676,Z676⟩,⟨Z1712,Z5548,Z1712,Z1712⟩,⟨(R u48 Z2362 48),Z6544,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3322,(R Z7286 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u82 (R u68 Z1031 68) 82),Z5060,(R u82 (R u68 Z1031 68) 82),(R u82 (R u68 Z1031 68) 82)⟩,⟨Z1922,Z5730,Z1922,Z1922⟩,⟨Z2662,(R Z6890 u89 89),Z2662,Z2662⟩,⟨Z3543,(R (R Z7470 u55 55) u119 119),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z287,Z3823,(R (R Z7763 u55 55) u119 119),Z287⟩,⟨(R (R Z1408 u83 83) u89 89),Z5224,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2133,Z6062,Z2133,Z2133⟩,⟨Z2999,(R Z7057 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z545,Z4512,Z545,Z545⟩,⟨(R u32 Z1574 32),Z5389,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2259 48),(R Z6308 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3141,(R (R (R Z7198 u55 55) u74 74) u119 119),Z3141,Z3141⟩⟩,⟨⟨Z738,Z4916,Z738,Z738⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5580,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2430 112),(R (R Z6585 u55 55) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3394,(R Z7324 u83 83),Z3394,Z3394⟩⟩,⟨⟨(R u82 Z1139 82),Z5088,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1956,Z5751,Z1956,Z1956⟩,⟨(R u49 Z2698 49),(R Z6914 u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3616,(R (R (R Z7593 u55 55) u83 83) u119 119),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z330,Z3859,(R (R Z7799 u55 55) u119 119),Z330⟩,⟨(R u96 Z1446 96),Z5258,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2164,Z6130,Z2164,Z2164⟩,⟨Z3034,(R Z7119 u89 89),Z3034,Z3034⟩⟩,⟨⟨(R u68 Z599 68),Z4692,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u96 Z1606 96),Z5455,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2305,(R Z6412 u83 83),Z2305,Z2305⟩,⟨Z3182,(R (R Z7239 u74 74) u89 89),Z3182,Z3182⟩⟩,⟨⟨Z770,Z4951,Z770,Z770⟩,⟨Z1832,Z5661,Z1832,Z1832⟩,⟨(R u48 Z2471 48),Z6634,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3449,Z7365,Z3449,Z3449⟩⟩,⟨⟨(R u32 Z1209 32),Z5127,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1995,Z5811,Z1995,Z1995⟩,⟨Z2763,Z6945,Z2763,Z2763⟩,⟨Z3656,(R (R (R Z7619 u55 55) u83 83) u119 119),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3715,(R Z7705 u89 89),(R u68 Z184 68)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5164,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z5861,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2888 u119 119),(R (R Z7005 u55 55) u119 119),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨(R u68 Z392 68),Z3882,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1502,Z5301,Z1502,Z1502⟩,⟨Z2209,(R Z6208 u74 74),Z2209,Z2209⟩,⟨Z3074,Z7150,Z3074,Z3074⟩⟩,⟨⟨Z657,Z4798,Z657,Z657⟩,⟨(R u96 Z1651 96),Z5526,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2342 u110 110),(R Z6516 u89 89),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3261 u119 119),(R Z7267 u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z941,Z5035,Z941,Z941⟩,⟨(R (R Z1894 u5 5) u33 33),Z5705,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2615 113),Z6688,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3514,(R Z7437 u89 89),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z247,Z3764,Z7739,Z247⟩,⟨Z1370,Z5196,Z1370,Z1370⟩,⟨(R (R Z2105 u9 9) u33 33),Z5930,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7040 u74 74) u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,⟨(R u32 Z1535 32),Z5353,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2236,Z6268,Z2236,Z2236⟩,⟨Z3115,(R Z7183 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z680,Z4884,Z680,Z680⟩,⟨(R (R Z1733 u33 33) u50 50),Z5560,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2402 48),(R (R Z6553 u55 55) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,(R Z7290 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z5064,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1929,Z5738,Z1929,Z1929⟩,⟨Z2672,Z6894,Z2672,Z2672⟩,⟨Z3559,(R (R Z7485 u55 55) u119 119),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3829,Z7771,(R Z294 u66 66)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5230,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2138,Z6080,Z2138,Z2138⟩,⟨Z3018,Z7066,Z3018,Z3018⟩⟩,⟨⟨Z554,Z4532,Z554,Z554⟩,⟨(R u32 Z1578 32),Z5397,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2273 112),Z6322,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3154,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3154,Z3154⟩⟩,⟨⟨Z742,Z4926,Z742,Z742⟩,⟨Z1808,Z5586,Z1808,Z1808⟩,⟨(R u112 Z2434 112),Z6598,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3424,(R Z7343 u89 89),Z3424,Z3424⟩⟩,⟨⟨Z1148,Z5100,Z1148,Z1148⟩,⟨Z1963,Z5760,Z1963,Z1963⟩,⟨(R u113 Z2713 113),Z6922,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3620,(R Z7597 u83 83),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3863,Z7809,(R Z347 u67 67)⟩,⟨(R u96 Z1456 96),Z5262,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2183 u110 110),(R (R Z6156 u55 55) u119 119),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3042,(R Z7125 u89 89),Z3042,Z3042⟩⟩,⟨⟨Z621,Z4732,Z621,Z621⟩,⟨(R u32 Z1628 32),Z5473,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2311,(R (R (R Z6433 u55 55) u83 83) u119 119),Z2311,Z2311⟩,⟨(R Z3207 u110 110),(R (R (R (R Z7244 u55 55) u74 74) u89 89) u119 119),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z774,Z4972,Z774,Z774⟩,⟨Z1845,Z5669,Z1845,Z1845⟩,⟨(R u112 Z2476 112),Z6642,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3455,(R (R Z7379 u55 55) u119 119),Z3455,Z3455⟩⟩,⟨⟨(R u32 Z1216 32),Z5137,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2007,Z5816,Z2007,Z2007⟩,⟨Z2774,(R Z6963 u83 83),Z2774,Z2774⟩,⟨Z3665,(R Z7624 u83 83),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3724,(R Z7709 u89 89),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1317,Z5176,Z1317,Z1317⟩,⟨(R u112 Z2058 112),Z5865,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2921 113),(R (R Z7012 u55 55) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3976,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1515 u89 89),Z5305,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2218,(R (R (R Z6220 u55 55) u74 74) u119 119),Z2218,Z2218⟩,⟨Z3080,Z7157,Z3080,Z3080⟩⟩,⟨⟨Z663,Z4814,Z663,Z663⟩,⟨(R u96 Z1655 96),Z5534,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2346 u110 110),(R Z6522 u89 89),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7271 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5043,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1900,Z5715,Z1900,Z1900⟩,⟨Z2646,(R (R Z6694 u55 55) u119 119),Z2646,Z2646⟩,⟨Z3521,Z7446,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z263,Z3771,Z7746,Z263⟩,⟨Z1375,Z5203,Z1375,Z1375⟩,⟨Z2110,Z5951,Z2110,Z2110⟩,⟨Z2985,(R Z7045 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z531,Z4184,Z531,Z531⟩,⟨(R u96 Z1549 96),Z5360,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2242,(R (R Z6280 u55 55) u119 119),Z2242,Z2242⟩,⟨Z3125,(R Z7187 u74 74),Z3125,Z3125⟩⟩,⟨⟨Z697,Z4903,Z697,Z697⟩,⟨(R (R Z1762 u66 66) u114 114),Z5565,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2406 48),Z6560,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,(R Z7296 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R u21 Z1099 21),Z5068,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1934,Z5743,Z1934,Z1934⟩,⟨(R Z2676 u114 114),Z6900,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3566,(R (R Z7583 u83 83) u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3842,(R (R Z7783 u55 55) u119 119),(R Z299 u66 66)⟩,⟨(R u32 Z1424 32),Z5242,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2145,Z6092,Z2145,Z2145⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7078 u55 55) u119 119),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4584,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1582 32),Z5408,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2280 112),(R (R Z6333 u55 55) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,(R (R Z7220 u74 74) u83 83),Z3158,Z3158⟩⟩,⟨⟨Z747,Z4931,Z747,Z747⟩,⟨(R Z1817 u67 67),Z5606,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u48 Z2456 48),Z6608,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3433,(R (R (R Z7349 u55 55) u89 89) u119 119),Z3433,Z3433⟩⟩,⟨⟨(R Z1173 u55 55),Z5108,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1972 u110 110),Z5785,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2748,(R (R Z6928 u55 55) u119 119),Z2748,Z2748⟩,⟨Z3644,(R Z7603 u83 83),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z3869,(R (R Z7813 u55 55) u119 119),(R Z352 u67 67)⟩,⟨(R u21 Z1471 21),Z5266,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6172 u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3046,Z7129,Z3046,Z3046⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4744,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1636 32),Z5480,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2315,(R Z6444 u83 83),Z2315,Z2315⟩,⟨Z3223,(R Z7249 u74 74),Z3223,Z3223⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4980,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u68 Z1851 68),Z5680,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u112 Z2484 112),Z6652,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3463,(R (R Z7394 u55 55) u119 119),Z3463,Z3463⟩⟩,⟨⟨(R u96 Z1229 96),Z5142,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2018,Z5830,Z2018,Z2018⟩,⟨(R Z2781 u114 114),(R Z6968 u83 83),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3672,(R (R (R Z7629 u55 55) u83 83) u119 119),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3739,(R (R (R Z7719 u55 55) u89 89) u119 119),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u82 Z1348 82),Z5182,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u112 Z2067 112),Z5869,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2933 113),Z7021,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z472,Z4004,Z472,Z472⟩,⟨(R u32 Z1520 32),Z5312,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2227,(R Z6229 u74 74),Z2227,Z2227⟩,⟨Z3103,(R (R Z7169 u55 55) u119 119),Z3103,Z3103⟩⟩,⟨⟨Z668,Z4842,Z668,Z668⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5540,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2352 48),(R Z6532 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7277 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u82 (R u68 Z1027 68) 82),Z5056,(R u82 (R u68 Z1027 68) 82),(R u82 (R u68 Z1027 68) 82)⟩,⟨Z1907,Z5722,Z1907,Z1907⟩,⟨(R (R Z2651 u50 50) u51 51),Z6704,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3528,(R (R Z7457 u55 55) u119 119),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z276,Z3794,Z7753,Z276⟩,⟨Z1383,Z5214,Z1383,Z1383⟩,⟨Z2121,Z6044,Z2121,Z2121⟩,⟨(R Z2994 u114 114),(R Z7050 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z539,Z4276,Z539,Z539⟩,⟨(R u96 Z1559 96),Z5371,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2249 48),Z6292,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3131 u57 57),(R Z7193 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z724,Z4910,Z724,Z724⟩,⟨(R (R Z1786 u33 33) u51 51),Z5573,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2410 48),Z6576,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3385,Z7306,Z3385,Z3385⟩⟩,⟨⟨(R u82 Z1133 82),Z5072,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1950,Z5747,Z1950,Z1950⟩,⟨Z2681,(R (R Z6906 u74 74) u89 89),Z2681,Z2681⟩,⟨Z3579,(R Z7588 u83 83),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z310,Z3854,(R (R Z7791 u55 55) u119 119),Z310⟩,⟨(R u32 Z1431 32),Z5251,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2155,(R Z6102 u74 74),Z2155,Z2155⟩,⟨Z3030,(R Z7098 u83 83),Z3030,Z3030⟩⟩,⟨⟨(R Z586 u4 4),Z4628,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u96 Z1602 96),Z5414,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2287 112),Z6348,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3175,(R (R Z7224 u74 74) u83 83),Z3175,Z3175⟩⟩,⟨⟨Z763,Z4936,Z763,Z763⟩,⟨Z1821,Z5649,Z1821,Z1821⟩,⟨(R u48 Z2465 48),Z6620,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3439,Z7355,Z3439,Z3439⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5116,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1978,Z5803,Z1978,Z1978⟩,⟨(R Z2755 u50 50),Z6939,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3651,(R Z7611 u83 83),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z375 u4 4),Z3874,(R (R Z7828 u55 55) u119 119),(R Z375 u4 4)⟩,⟨(R u21 Z1477 21),Z5281,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2197,(R (R Z6184 u74 74) u83 83),Z2197,Z2197⟩,⟨Z3050,Z7135,Z3050,Z3050⟩⟩,⟨⟨Z647,Z4754,Z647,Z647⟩,⟨(R u96 Z1643 96),Z5502,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2333,(R Z6498 u89 89),Z2333,Z2333⟩,⟨Z3234,(R Z7256 u74 74),Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4996,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u68 Z1857 68),Z5692,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2511 113),Z6668,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,(R Z7414 u83 83),Z3500,Z3500⟩⟩,⟨⟨(R u96 Z1242 96),Z5146,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2027 u119 119),Z5842,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2786 u114 114),(R Z6984 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3697,(R Z7690 u89 89),Z3697,Z3697⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32899 ok32899)
