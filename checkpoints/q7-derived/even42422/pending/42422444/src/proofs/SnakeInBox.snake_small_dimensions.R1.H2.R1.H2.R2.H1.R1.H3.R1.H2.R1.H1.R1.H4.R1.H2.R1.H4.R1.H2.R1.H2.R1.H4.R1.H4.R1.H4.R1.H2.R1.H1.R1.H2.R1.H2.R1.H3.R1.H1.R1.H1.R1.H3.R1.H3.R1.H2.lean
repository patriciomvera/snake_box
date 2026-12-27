import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s34254 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3449251) (lf 90165456814116) (lf 2113542)) (node (lf 3154436103) (lf 7527082313574408159256) (lf 3154436103) (lf 3154436103)) (node (lf 14027399305) (lf 9372081032898448162936) (lf 14027399305) (lf 14027399305)) (node (lf 17047617710) (lf 1062924286635638792) (lf 17047617710) (lf 17047617710))) (node (node (lf 112711552868493) (lf 981874339434151964) (lf 9076861044835752968266) (lf 112711552868493)) (node (lf 11879702671) (lf 8043618171436002656284) (lf 11879702671) (lf 11879702671)) (node (lf 1712209) (lf 1157560353694859278) (lf 1712209) (lf 1712209)) (node (lf 17114554555) (lf 909805195020632078) (lf 17114554555) (lf 17114554555))) (node (node (lf 30238650327047) (lf 963869287243235380) (lf 30238650327047) (lf 30238650327047)) (node (lf 1515577) (lf 9371864810638310735902) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 1107975676205760545) (lf 8120901657) (lf 8120901657)) (node (lf 3293461) (lf 738675003700232212) (lf 3293461) (lf 3293461))) (node (node (lf 33537051025421) (lf 6641530507245635469328) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325111) (lf 9298077846437966217268) (lf 12819325111) (lf 12819325111)) (node (lf 14967038111) (lf 639585919380340744) (lf 14967038111) (lf 14967038111)) (node (lf 3178821) (lf 747680009300525078) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 3506559) (lf 9076861023945032040484) (lf 1543577607)) (node (lf 11342766245) (lf 8043735262827291246616) (lf 11342766245) (lf 11342766245)) (node (lf 59928820162635) (lf 725162012505718792) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727597867061) (lf 882782497342128140) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 43433863667727) (lf 981874339568369694) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702697) (lf 8855419025868775440412) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 141303082745876) (lf 16174948557) (lf 16174948557)) (node (lf 2089087) (lf 7453178238191565750286) (lf 2089087) (lf 2089087))) (node (node (lf 963857191877664914) (lf 1144014371850010678) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16711622837) (lf 7822230227550390878248) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 141300398063666) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440925) (lf 1107975676205760532) (lf 3440925) (lf 3440925))) (node (node (lf 34636696870935) (lf 6420223621556246741008) (lf 34636696870935) (lf 34636696870935)) (node (lf 466993) (lf 9371864823832450269238) (lf 466993) (lf 466993)) (node (lf 1827033) (lf 6124994647185017716744) (lf 1827033) (lf 1827033)) (node (lf 3359055) (lf 82471157383190) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740205143287027277830) (lf 1080953530431176720) (lf 1062940778772971558) (lf 9740205143287027277830)) (node (lf 19998916654) (lf 8855148809891132719132) (lf 19998916654) (lf 19998916654)) (node (lf 112713566560397) (lf 141296639574028) (lf 112713566560397) (lf 112713566560397)) (node (lf 13798732086666477617206) (lf 8707601870102859120652) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 26939175854093) (lf 1080956280485314600) (lf 26939175854093) (lf 26939175854093)) (node (lf 33538661834789) (lf 9150368773764572102686) (lf 33538661834789) (lf 33538661834789)) (node (lf 46734814781461) (lf 88520753037334) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105585) (lf 8707610878401625505806) (lf 2105585) (lf 2105585))) (node (node (lf 972878685320454294) (lf 1117004868713644108) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124085) (lf 7527109346167288709164) (lf 4094124085) (lf 4094124085)) (node (lf 8389369941) (lf 141300398456900) (lf 8389369941) (lf 8389369941)) (node (lf 3211559) (lf 1062957271447273492) (lf 3211559) (lf 3211559))) (node (node (lf 8191210140627843072142) (lf 7896026197850478526480) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105521) (lf 8043735281518988918842) (lf 2105521) (lf 2105521)) (node (lf 974887) (lf 738665109035188232) (lf 974887) (lf 974887)) (node (lf 3440987) (lf 8707610884998695272474) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10403045515) (lf 1080953530968047640) (lf 135247849734194) (lf 10403045515)) (node (lf 130304812884133) (lf 7822203199355556839452) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 141296640360460) (lf 1695823) (lf 1695823)) (node (lf 66528440393817) (lf 882782500563746828) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10403111059) (lf 1144008874291871788) (lf 10403111059) (lf 10403111059)) (node (lf 103366442524836) (lf 9371765731446508404766) (lf 103366442524836) (lf 103366442524836)) (node (lf 14564384919) (lf 88521021751322) (lf 14564384919) (lf 14564384919)) (node (lf 3178761) (lf 909805197839646734) (lf 3178761) (lf 3178761))) (node (node (lf 120407060603027) (lf 1144034163059310682) (lf 120407060603027) (lf 120407060603027)) (node (lf 16980091061) (lf 9372062976718496792620) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 5239505895649074839560) (lf 1826911) (lf 1826911)) (node (lf 3227955) (lf 693636811490279446) (lf 3227955) (lf 3227955))) (node (node (lf 160532187676709) (lf 6862891440528599253016) (lf 160532187676709) (lf 160532187676709)) (node (lf 1687752) (lf 9372026965513663807564) (lf 1687752) (lf 1687752)) (node (lf 1639371844329504812) (lf 74772294025224) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3441009) (lf 9076707896060143026202) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 7453367401470543560740) (lf 1204363)) (node (lf 95668787273890) (lf 9297969744653746339864) (lf 95668787273890) (lf 95668787273890)) (node (lf 181424653697099) (lf 88521021857818) (lf 181424653697099) (lf 181424653697099)) (node (lf 1657395039200706608) (lf 6051171644292049518604) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 7526974222789667537028) (lf 1144003926019784732) (lf 135247850012754) (lf 7526974222789667537028)) (node (lf 1450033) (lf 9371783744745506291740) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 90170758299668) (lf 5436465169) (lf 5436465169)) (node (lf 139654889947322) (lf 1107963581577723918) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 10256632915856673923078) (lf 1135006073083625524) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3825639465) (lf 7896161313535881281566) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 141298384650278) (lf 14564384921) (lf 14564384921)) (node (lf 3326231) (lf 909811792090447892) (lf 3326231) (lf 3326231))) (node (node (lf 85837127663781805736280084) (lf 7600761199080276983824) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819292335) (lf 8855392017465150701620) (lf 12819292335) (lf 12819292335)) (node (lf 9371950412022486253726) (lf 675614712372822024) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3342661) (lf 82468875419670) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617434119) (lf 734173610343907344) (lf 91264968441894) (lf 2617434119)) (node (lf 11342766217) (lf 6198817663272125448220) (lf 11342766217) (lf 11342766217)) (node (lf 59929625469003) (lf 88519813251080) (lf 59929625469003) (lf 59929625469003)) (node (lf 1675405039931916340) (lf 76973598736396) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 113809185431691) (lf 1144003926154002462) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879686289) (lf 9372026939125384740892) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 17247928340) (lf 16174948497) (lf 16174948497)) (node (lf 14093889002893308837950) (lf 6125057700878335901710) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1253401) (lf 981886984287633466) (lf 1253401) (lf 1253401)) (node (lf 9150418326558640242840) (lf 9372080988917983051816) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 121510733373595) (lf 141303082745906) (lf 121510733373595) (lf 121510733373595)) (node (lf 3359007) (lf 91264968343572) (lf 3359007) (lf 3359007))) (node (node (lf 52231030431771) (lf 6862963493724590800912) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564857) (lf 8043744286519220420662) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 675614716399370248) (lf 1810649) (lf 1810649)) (node (lf 3162451) (lf 6125057707475405668378) (lf 3162451) (lf 3162451)))) (node (node (node (lf 92919001391241) (lf 734173610880778264) (lf 1107976775718043686) (lf 92919001391241)) (node (lf 7315267629) (lf 6862945485923151052828) (lf 7315267629) (lf 7315267629)) (node (lf 130306155323589) (lf 738678858970333196) (lf 130306155323589) (lf 130306155323589)) (node (lf 140204444672215) (lf 7453232280287582666764) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 82209907429036952849072136) (lf 783720904101576748) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 64324987412501) (lf 7527082316872943042590) (lf 64324987412501) (lf 64324987412501)) (node (lf 120960776315076) (lf 88520753315862) (lf 120960776315076) (lf 120960776315076)) (node (lf 3252619) (lf 909805195020877838) (lf 3252619) (lf 3252619))) (node (node (lf 32437673631771) (lf 963883580894396494) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074925) (lf 8043699245025388494892) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 111061479882826) (lf 8389369885) (lf 8389369885)) (node (lf 3506473) (lf 111058459639828) (lf 3506473) (lf 3506473))) (node (node (lf 270361) (lf 7527172381168909221904) (lf 270361) (lf 270361)) (node (lf 46734412161093) (lf 9371927876426256826426) (lf 46734412161093) (lf 46734412161093)) (node (lf 16711753897) (lf 8707601867903835865096) (lf 16711753897) (lf 16711753897)) (node (lf 3408225) (lf 909811792090644506) (lf 3408225) (lf 3408225)))) (node (node (node (lf 24740957921293) (lf 734173611149213724) (lf 909834882371895364) (lf 24740957921293)) (node (lf 1062952877965025444) (lf 7527082315773431414812) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1504253957957607438) (lf 725162012908371982) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 13872528070710125068344) (lf 1062926485121810444) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 46732801155093) (lf 954858789453594670) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 7822257243650597011486) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650839) (lf 90170758414372) (lf 16577650839) (lf 16577650839)) (node (lf 3293453) (lf 1107963581578231822) (lf 3293453) (lf 3293453))) (node (node (lf 102815008776339) (lf 1144052854756982908) (lf 102815008776339) (lf 102815008776339)) (node (lf 9298010295745849426076) (lf 9150404811357684154414) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6376087583) (lf 630578717978099720) (lf 6376087583) (lf 6376087583)) (node (lf 3391797) (lf 738672805616582678) (lf 3391797) (lf 3391797))) (node (node (lf 810742502202319010) (lf 9297861658262689251352) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 48933166948361) (lf 9372026966613175435342) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057627309) (lf 7453367386077380771848) (lf 132507057627309) (lf 132507057627309)) (node (lf 3539313) (lf 1062934182240288794) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 9463472261) (lf 3473789) (lf 9076680879959936892964) (lf 9463472261)) (node (lf 26940786663461) (lf 7822257240352062128152) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813212455051) (lf 141303753916449) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974509) (lf 639588118403596300) (lf 1974509) (lf 1974509))) (node (node (lf 7527046286980976582788) (lf 810737553727979550) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7583703087) (lf 8043699236229295472668) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 17247387668) (lf 7583965257) (lf 7583965257)) (node (lf 68727329366077) (lf 7453160223793056235534) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 118207768879251) (lf 918834390481076278) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120639529) (lf 8855419026968287068190) (lf 8120639529) (lf 8120639529)) (node (lf 16711885001) (lf 91264968343585) (lf 16711885001) (lf 16711885001)) (node (lf 3473689) (lf 1107970178647539732) (lf 3473689) (lf 3473689))) (node (node (lf 121506572230797) (lf 6346391609265000529936) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 9372062981116543303732) (lf 17114325151) (lf 17114325151)) (node (lf 778273) (lf 74770146295816) (lf 778273) (lf 778273)) (node (lf 3162443) (lf 7453367393773962166294) (lf 3162443) (lf 3162443)))) (node (node (node (lf 22541666164743) (lf 819744752043212816) (lf 7453367402570055188518) (lf 22541666164743)) (node (lf 11879653513) (lf 6715326497336932417564) (lf 11879653513) (lf 11879653513)) (node (lf 59928551661581) (lf 88519813513224) (lf 59928551661581) (lf 59928551661581)) (node (lf 69827109511255) (lf 6051225687487578062860) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 113811198828687) (lf 819747502097350696) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686353) (lf 6420241643651337650206) (lf 16174686353) (lf 16174686353)) (node (lf 185823505580115) (lf 725164212468531222) (lf 185823505580115) (lf 185823505580115)) (node (lf 2105473) (lf 738668409717555214) (lf 2105473) (lf 2105473))) (node (node (lf 48929945329673) (lf 918844286085726280) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228341811) (lf 7822230229749414133804) (lf 4228341811) (lf 4228341811)) (node (lf 14698504347) (lf 141303753916466) (lf 14698504347) (lf 14698504347)) (node (lf 3490079) (lf 107756703334420) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614550798358) (lf 7822194185559232315408) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548473) (lf 9372062982216054931510) (lf 1548473) (lf 1548473)) (node (lf 1777873) (lf 6125012661583527231496) (lf 1777873) (lf 1777873)) (node (lf 3293523) (lf 738675006787321882) (lf 3293523) (lf 3293523)))) (node (node (node (lf 756688309946753156) (lf 810737553325326360) (lf 107759924707378) (lf 756688309946753156)) (node (lf 4094009357) (lf 6862963500321660567580) (lf 4094009357) (lf 4094009357)) (node (lf 130305886822541) (lf 882794047046451212) (lf 130305886822541) (lf 130305886822541)) (node (lf 140204310421687) (lf 9076545758776975998988) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 114908697059469) (lf 918828892922937388) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987297813) (lf 8043591150937750011934) (lf 64324987297813) (lf 64324987297813)) (node (lf 14765695172) (lf 738678859909857306) (lf 14765695172) (lf 14765695172)) (node (lf 3326211) (lf 1107963581577969678) (lf 3326211) (lf 3326211))) (node (node (lf 1270046982769180699) (lf 1080980469741125716) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8389107757) (lf 9371864818334892130348) (lf 8389107757) (lf 8389107757)) (node (lf 14832853149) (lf 7785300001) (lf 14832853149) (lf 14832853149)) (node (lf 3244331) (lf 135247849734164) (lf 3244331) (lf 3244331))) (node (node (lf 1319065) (lf 9371864802941729341456) (lf 1319065) (lf 1319065)) (node (lf 178126521434181) (lf 9372081006510169096264) (lf 178126521434181) (lf 178126521434181)) (node (lf 16644636840) (lf 7231871349203642138632) (lf 16644636840) (lf 16644636840)) (node (lf 3514795) (lf 1107970178647736346) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1206988891270283277) (lf 810737553593761820) (lf 107759924822084) (lf 1206988891270283277)) (node (lf 8707709976289488437388) (lf 6863008536317934354460) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448463) (lf 747686058359308302) (lf 14027448463) (lf 14027448463)) (node (lf 1153058410315055288) (lf 9076861010750892507148) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1243039680132481045) (lf 1135002774548742190) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 101717107859607) (lf 9150422816960100646942) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 1157536165915082788) (lf 5973401673) (lf 5973401673)) (node (lf 3375377) (lf 747680004065902612) (lf 3375377) (lf 3375377))) (node (node (lf 8043492070650799079562) (lf 6420151563962208682000) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341791) (lf 9150503890549486485550) (lf 4228341791) (lf 4228341791)) (node (lf 6375989279) (lf 9076428662987640897544) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 8707601875600417259542) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 8043492068447412797464) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 9372081013107238862932) (lf 14564270277) (lf 14564270277)) (node (lf 131957301805228) (lf 9076680864566774104072) (lf 131957301805228) (lf 131957301805228)) (node (lf 3309941) (lf 7231871364596804927524) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 13221601413) (lf 3383707) (lf 1062939679261343780) (lf 13221601413)) (node (lf 10920724719606218129416) (lf 9150503878454858579992) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 119860459298954) (lf 725157614459142152) (lf 119860459298954) (lf 119860459298954)) (node (lf 1974449) (lf 693631310173995020) (lf 1974449) (lf 1974449))) (node (node (lf 25840603766799) (lf 918823944785068062) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288670225) (lf 7896161312436369653788) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 111061479538708) (lf 14027448521) (lf 14027448521)) (node (lf 114852675792886373586534460) (lf 6051225688587089690638) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 118208171532435) (lf 981884785264377910) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639129) (lf 9150666011339979096094) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278219) (lf 1062940782329954342) (lf 51133398278219) (lf 51133398278219)) (node (lf 3277083) (lf 909817289648668692) (lf 3277083) (lf 3277083))) (node (node (lf 8117414157133615939724) (lf 8043492064049366286352) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516129) (lf 7896107283534492270646) (lf 516129) (lf 516129)) (node (lf 1056849) (lf 1062924286098046984) (lf 1056849) (lf 1056849)) (node (lf 3293515) (lf 909809593604456470) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40133852274697) (lf 927831143100301328) (lf 9076680881059448520742) (lf 40133852274697)) (node (lf 163831125229612) (lf 7600770212876601507868) (lf 163831125229612) (lf 163831125229612)) (node (lf 130306155323595) (lf 1157560353292206088) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528440148023) (lf 738667308058443788) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 927837191354318991) (lf 927833893154439208) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 168229171806259) (lf 8043555122140730982430) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327403610195) (lf 88520752775190) (lf 64327403610195) (lf 64327403610195)) (node (lf 1056881) (lf 747675606824828942) (lf 1056881) (lf 1056881))) (node (node (lf 84628054252200188107210772) (lf 1135017068199903304) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107355) (lf 8855256905078282829868) (lf 12685107355) (lf 12685107355)) (node (lf 6241869901) (lf 141300398178372) (lf 6241869901) (lf 6241869901)) (node (lf 3227941) (lf 7785037844) (lf 3227941) (lf 3227941))) (node (node (lf 105014032031895) (lf 7379481334988652527632) (lf 105014032031895) (lf 105014032031895)) (node (lf 1515697) (lf 8043699252721969889338) (lf 1515697) (lf 1515697)) (node (lf 1712289) (lf 693629114908885000) (lf 1712289) (lf 1712289)) (node (lf 3424599) (lf 747682203894595610) (lf 3424599) (lf 3424599)))) (node (node (node (lf 900812294652559497) (lf 918823944382414872) (lf 111058459639858) (lf 900812294652559497)) (node (lf 97318390243469) (lf 9297933718055750565916) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 141296640081932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144050661371822262) (lf 1062926485121548300) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 7674566190327676371080) (lf 981879287706239020) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 103366442524836) (lf 6863008537417445982238) (lf 103366442524836) (lf 103366442524836)) (node (lf 65426781003799) (lf 909815645750247450) (lf 65426781003799) (lf 65426781003799)) (node (lf 3482023) (lf 882783600075374606) (lf 3482023) (lf 3482023))) (node (node (lf 87421711769747) (lf 1117010366271782998) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107357) (lf 9298113870836938735660) (lf 12685107357) (lf 12685107357)) (node (lf 16980353229) (lf 141303753916498) (lf 16980353229) (lf 16980353229)) (node (lf 3375405) (lf 6051225692985136201750) (lf 3375405) (lf 3375405))) (node (node (lf 1351717) (lf 5829873772398985314328) (lf 1351717) (lf 1351717)) (node (lf 112163609419908) (lf 9298113888429124780108) (lf 112163609419908) (lf 112163609419908)) (node (lf 68727060930605) (lf 747672312719130632) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342701) (lf 882790197145141274) (lf 3342701) (lf 3342701)))) (node (node (node (lf 95117487743115) (lf 918823944650850332) (lf 1107993268392460356) (lf 95117487743115)) (node (lf 4228243495) (lf 7379535384781250838556) (lf 4228243495) (lf 4228243495)) (node (lf 13893197967) (lf 88520216166414) (lf 13893197967) (lf 13893197967)) (node (lf 16980533467) (lf 738668406630416398) (lf 16980533467) (lf 16980533467))) (node (node (lf 30238650343447) (lf 900818892459933748) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974287311014) (lf 7600977379558972555294) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901717) (lf 90167738400801) (lf 8120901717) (lf 8120901717)) (node (lf 3490065) (lf 82468875190292) (lf 3490065) (lf 3490065))) (node (node (lf 8043618172539877081226) (lf 8043465042451602014224) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341879) (lf 8043618184630142189620) (lf 8523341879) (lf 8523341879)) (node (lf 17114587355) (lf 6124958618387998687240) (lf 17114587355) (lf 17114587355)) (node (lf 3473729) (lf 7231871356900223533078) (lf 3473729) (lf 3473729))) (node (node (lf 3691323431) (lf 7527046284777389129752) (lf 3691323431) (lf 3691323431)) (node (lf 1777865) (lf 9372026973210245202010) (lf 1777865) (lf 1777865)) (node (lf 17114734767) (lf 9076707886164538376200) (lf 17114734767) (lf 17114734767)) (node (lf 3252619) (lf 747687705881919524) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 1138821) (lf 3506553) (lf 1062939679261081636) (lf 1138821)) (node (lf 3691307015) (lf 7822230218754297856024) (lf 3691307015) (lf 3691307015)) (node (lf 1663051) (lf 88519813898248) (lf 1663051) (lf 1663051)) (node (lf 16107815086) (lf 9076861008551869251592) (lf 16107815086) (lf 16107815086))) (node (node (lf 112711552835717) (lf 1080953531236483100) (lf 1107996566927343690) (lf 112711552835717)) (node (lf 12819226791) (lf 8855274910680699322396) (lf 12819226791) (lf 12819226791)) (node (lf 5436465229) (lf 88520752545812) (lf 5436465229) (lf 5436465229)) (node (lf 16309248187) (lf 78070828662798) (lf 16309248187) (lf 16309248187))) (node (node (lf 47830836371463) (lf 981883685752750132) (lf 47830836371463) (lf 47830836371463)) (node (lf 3825655861) (lf 8043708244528061857822) (lf 3825655861) (lf 3825655861)) (node (lf 14564384981) (lf 1107975679092113444) (lf 14564384981) (lf 14564384981)) (node (lf 3326229) (lf 747682203089190932) (lf 3326229) (lf 3326229))) (node (node (lf 51129237069837) (lf 6862891436130552741904) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325103) (lf 9371864822732938641460) (lf 12819325103) (lf 12819325103)) (node (lf 17114587343) (lf 8707502788712033533960) (lf 17114587343) (lf 17114587343)) (node (lf 3227973) (lf 9076545764274534137878) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 1107975676206415908) (lf 2617319431)) (node (lf 11879653543) (lf 9298122867041077215256) (lf 11879653543) (lf 11879653543)) (node (lf 51132458688581) (lf 725164211529007112) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528305913909) (lf 909804095509004300) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9961448981879765196806) (lf 1080953531370700830) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11879702673) (lf 9150566931048665137180) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 7784898580) (lf 14027432081) (lf 14027432081)) (node (lf 1720445434923499614) (lf 693632413443768334) (lf 1720445434923499614) (lf 1720445434923499614))) (node (node (lf 963870386017198226) (lf 900822190994817082) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416524441) (lf 9371765736944066543656) (lf 12416524441) (lf 12416524441)) (node (lf 12765570287955625000986) (lf 111061479538738) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3473693) (lf 91262820859924) (lf 3473693) (lf 3473693))) (node (node (lf 52228882915351) (lf 6420241635954756255760) (lf 52228882915351) (lf 52228882915351)) (node (lf 401441) (lf 7822347328837284118582) (lf 401441) (lf 401441)) (node (lf 1827025) (lf 675614714251886600) (lf 1827025) (lf 1827025)) (node (lf 3408207) (lf 1107967979624742934) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9740205152083120300038) (lf 1116982327450206224) (lf 91267250405414) (lf 9740205152083120300038)) (node (lf 1417261) (lf 9150296715071022415900) (lf 1417261) (lf 1417261)) (node (lf 130306960629963) (lf 725162012774154252) (lf 130306960629963) (lf 130306960629963)) (node (lf 140204444672243) (lf 738667312487628812) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 44531361898509) (lf 1116985077504344104) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538661834773) (lf 9297942726354516951070) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158293) (lf 141297311170582) (lf 64327135158293) (lf 64327135158293)) (node (lf 3162371) (lf 747675611254013966) (lf 3162371) (lf 3162371))) (node (node (lf 7969822190145161576584) (lf 1135019267223158860) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094124077) (lf 8043618180232095678508) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 1157560357318737988) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 107759924707348) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 9371765723749927010320) (lf 1318945) (lf 1318945)) (node (lf 2105505) (lf 8855419042361449857082) (lf 2105505) (lf 2105505)) (node (lf 16712081609) (lf 7231862342004387381256) (lf 16712081609) (lf 16712081609)) (node (lf 3539291) (lf 747682208323780634) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13624270987) (lf 1116982327987077144) (lf 129750157590578) (lf 13624270987)) (node (lf 130303739076749) (lf 8043564128240474112028) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523139599) (lf 1157560353560641548) (lf 44535523139599) (lf 44535523139599)) (node (lf 66528440393785) (lf 9076680866765797359628) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10335994003) (lf 810743601377476654) (lf 10335994003) (lf 10335994003)) (node (lf 1499191) (lf 7379535385880762466334) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 1107974029354909722) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211529) (lf 9076707889463073259534) (lf 3211529) (lf 3211529))) (node (node (lf 102814874558603) (lf 1135039058432458864) (lf 102814874558603) (lf 102814874558603)) (node (lf 12684992669) (lf 9372080991117006307372) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 630578715964833800) (lf 6376087639) (lf 6376087639)) (node (lf 3277107) (lf 8707556839604143472662) (lf 3277107) (lf 3277107))) (node (node (lf 99517413531813) (lf 7526974227183351070744) (lf 99517413531813) (lf 99517413531813)) (node (lf 1753288) (lf 9298276018015710412876) (lf 1753288) (lf 1753288)) (node (lf 1639378441399271468) (lf 1062924286098292744) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3457393) (lf 1062934181703204890) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 882795692421578788) (lf 1335435)) (node (lf 100066833784994) (lf 7896026202248525037592) (lf 100066833784994) (lf 100066833784994)) (node (lf 181425459003467) (lf 111061479989322) (lf 181425459003467) (lf 181425459003467)) (node (lf 13577380161132188794928) (lf 6124958620587021942796) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7527046280383705464964) (lf 756694358199435294) (lf 1108015258625015916) (lf 7527046280383705464964)) (node (lf 3288719405) (lf 7527172387765978988572) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 141298250317844) (lf 5436448841) (lf 5436448841)) (node (lf 138554707230906) (lf 6051207674188580175886) (lf 138554707230906) (lf 138554707230906))) (node (node (lf 10256777031044749778950) (lf 1144013272338382900) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 3825639449) (lf 8043735266125826129950) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 882796797234806822) (lf 14564368585) (lf 14564368585)) (node (lf 3375385) (lf 84667898478612) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663781805736280076) (lf 7822122127965194256400) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292319) (lf 9150539922645040398388) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 693629111150739464) (lf 778333) (lf 778333)) (node (lf 3424585) (lf 1062931982679687190) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1122313) (lf 756694357259911184) (lf 1062940778772709414) (lf 1122313)) (node (lf 11879653541) (lf 6346391615862070296604) (lf 11879653541) (lf 11879653541)) (node (lf 59928551710733) (lf 882794046778015752) (lf 59928551710733) (lf 59928551710733)) (node (lf 1675407238955171892) (lf 1107962482066096140) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 96217938927759) (lf 774711505823563816) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686381) (lf 9372080982320913285148) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 135250735710228) (lf 50033618231379) (lf 50033618231379)) (node (lf 2089207) (lf 738668407570071566) (lf 2089207) (lf 2089207))) (node (node (lf 13745439023113) (lf 1116994973108994106) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 7527055302971760164908) (lf 1531963) (lf 1531963)) (node (lf 14832853147) (lf 10805477426) (lf 14832853147) (lf 14832853147)) (node (lf 3408159) (lf 1062940778772611092) (lf 3408159) (lf 3408159))) (node (node (lf 34636696838159) (lf 7379472327789397770256) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564849) (lf 9150548930943806783542) (lf 1564849) (lf 1564849)) (node (lf 1810641) (lf 675614718681071624) (lf 1810641) (lf 1810641)) (node (lf 3195219) (lf 738675004639838234) (lf 3195219) (lf 3195219)))) (node (node (node (lf 110511187435657) (lf 756694357796782104) (lf 909834881834975282) (lf 110511187435657)) (node (lf 4094009381) (lf 8043537106642709839900) (lf 4094009381) (lf 4094009381)) (node (lf 130306155323533) (lf 1157515273583230988) (lf 130306155323533) (lf 130306155323533)) (node (lf 140204444672183) (lf 747674509460684812) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 82209907429036952849055752) (lf 810742501865848876) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 64325255864357) (lf 7600869293167915466782) (lf 64325255864357) (lf 64325255864357)) (node (lf 120960776315076) (lf 141297311449110) (lf 120960776315076) (lf 120960776315076)) (node (lf 3260675) (lf 78070828908558) (lf 3260675) (lf 3260675))) (node (node (lf 50029859676187) (lf 1135020366734786638) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074909) (lf 8855355984270085161004) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 1157560357721391178) (lf 14832853205) (lf 14832853205)) (node (lf 3522857) (lf 1107996566926999572) (lf 3522857) (lf 3522857))) (node (node (lf 270353) (lf 7600977371862391160848) (lf 270353) (lf 270353)) (node (lf 1459212463857270853) (lf 9372026955618059157562) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16644964552) (lf 738665113464373256) (lf 16644964552) (lf 16644964552)) (node (lf 3440993) (lf 84667898675226) (lf 3440993) (lf 3440993)))) (node (node (node (lf 42333143965709) (lf 756694358065217564) (lf 909834884653596740) (lf 42333143965709)) (node (lf 1062946280693858444) (lf 7822230220953321111580) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 1157507577135939598) (lf 14027448523) (lf 14027448523)) (node (lf 16712130777) (lf 76973599244300) (lf 16712130777) (lf 16712130777))) (node (node (lf 46732801187861) (lf 963865988708352046) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258023) (lf 7896044219945569435678) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568621101206) (lf 882795697723179044) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3326221) (lf 1062927585170522126) (lf 3326221) (lf 3326221))) (node (node (lf 120407194820755) (lf 5756068777307456864272) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564735) (lf 7527109347266800336942) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 7231754255613330292744) (lf 8523604055) (lf 8523604055)) (node (lf 3424565) (lf 7231862349700968775702) (lf 3424565) (lf 3424565))) (node (node (lf 774711505958748292) (lf 6641539518842936737816) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1477229061658451976) (lf 8043744303011894837332) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 139104127393965) (lf 882780299258789896) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178869) (lf 9076861018447473901594) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 11074084997) (lf 3506557) (lf 909817290185850916) (lf 11074084997)) (node (lf 31338833174565) (lf 8043618169236979400728) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410282221707) (lf 725156514947497992) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175177937) (lf 8707502790911056789516) (lf 16175177937) (lf 16175177937))) (node (node (lf 1171471) (lf 819744752982736926) (lf 1171471) (lf 1171471)) (node (lf 3288703017) (lf 9298077833243826683932) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 107756703195156) (lf 5436416017) (lf 5436416017)) (node (lf 14020102025498824900668) (lf 675618014934253582) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 100615985504407) (lf 927841589735833654) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639513) (lf 9150566932148176764958) (lf 8120639513) (lf 8120639513)) (node (lf 14564270233) (lf 91270270304294) (lf 14564270233) (lf 14564270233)) (node (lf 3490073) (lf 747687700647411732) (lf 3490073) (lf 3490073))) (node (node (lf 121508719730829) (lf 6641539514444890226704) (lf 121508719730829) (lf 121508719730829)) (node (lf 9371806279240076607646) (lf 9372080995515052818484) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 761945) (lf 882780298318872584) (lf 761945) (lf 761945)) (node (lf 3195211) (lf 882787995840184342) (lf 3195211) (lf 3195211)))) (node (node (node (lf 40133852209159) (lf 837759150552727568) (lf 882796791933206566) (lf 40133852209159)) (node (lf 12416524425) (lf 6862900449926877265948) (lf 12416524425) (lf 12416524425)) (node (lf 100344827939109294114947084) (lf 1157554855733985288) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69827109511223) (lf 6125012663782550487052) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 783713206245908618) (lf 837761900606865448) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 32439284441139) (lf 6862963501421172195358) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823505596499) (lf 738678859641421846) (lf 185823505596499) (lf 185823505596499)) (node (lf 1056895) (lf 8707601871202370748430) (lf 1056895) (lf 1056895))) (node (node (lf 48932092846101) (lf 954873083104755784) (lf 48932092846101) (lf 48932092846101)) (node (lf 4228341787) (lf 8855247897879028072492) (lf 4228341787) (lf 4228341787)) (node (lf 999920078253801626) (lf 909834887673495620) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522847) (lf 111055640870932) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614550798350) (lf 7895981161854204739600) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548465) (lf 9372080996614564446262) (lf 1548465) (lf 1548465)) (node (lf 2105561) (lf 693629112761401352) (lf 2105561) (lf 2105561)) (node (lf 3342675) (lf 8707601877799440515098) (lf 3342675) (lf 3342675)))) (node (node (node (lf 900803498022609028) (lf 819744752580083736) (lf 1107993268392067122) (lf 900803498022609028)) (node (lf 7315234829) (lf 7379472334386467536924) (lf 7315234829) (lf 7315234829)) (node (lf 130306960629901) (lf 1157532865769537548) (lf 130306960629901) (lf 130306960629901)) (node (lf 135805995245751) (lf 882782497342373900) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 114910844559503) (lf 927836092177694764) (lf 114910844559503) (lf 114910844559503)) (node (lf 93091568025198314593337380) (lf 8855247890182446678046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120960776315076) (lf 747686059164614682) (lf 120960776315076) (lf 120960776315076)) (node (lf 3350935) (lf 7453367389375915655182) (lf 3350935) (lf 3350935))) (node (node (lf 1270064574955225115) (lf 1117009266760155220) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8389107741) (lf 7822347323339725979692) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 10805477458) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 129750157590548) (lf 3260715) (lf 3260715))) (node (node (lf 1319057) (lf 8043735258429244735504) (lf 1319057) (lf 1319057)) (node (lf 178126521466949) (lf 7896161338824648720460) (lf 178126521466949) (lf 178126521466949)) (node (lf 136355549610152) (lf 7453232278088559411208) (lf 136355549610152) (lf 136355549610152)) (node (lf 3539297) (lf 7453367395972985421850) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1207006483456327693) (lf 819744752848519196) (lf 1107993268392181828) (lf 1207006483456327693)) (node (lf 1433647) (lf 7896026204447548293148) (lf 1433647) (lf 1433647)) (node (lf 1695947) (lf 88520215904270) (lf 1695947) (lf 1695947)) (node (lf 17114833139) (lf 1107962482066882572) (lf 17114833139) (lf 17114833139))) (node (node (lf 1243039680132513813) (lf 1144009973803499566) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 105015642742935) (lf 9297996769550045495326) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901719) (lf 90170758676516) (lf 8120901719) (lf 8120901719)) (node (lf 3408145) (lf 82466727706644) (lf 3408145) (lf 3408145))) (node (node (lf 8043618172539944263826) (lf 6641512492847125954576) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8523341883) (lf 7896026217641687826484) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 639585915219591176) (lf 8523603999) (lf 8523603999)) (node (lf 3375425) (lf 738672810045767702) (lf 3375425) (lf 3375425))) (node (node (lf 30239724216359) (lf 9150296712871999160344) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646789) (lf 9150666042126304673878) (lf 1646789) (lf 1646789)) (node (lf 138554371571884) (lf 909801897023062024) (lf 138554371571884) (lf 138554371571884)) (node (lf 3342709) (lf 7453232293481722200100) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 13221798021) (lf 3408255) (lf 90167738777636) (lf 13221798021)) (node (lf 97318121824421) (lf 9298077831044803428376) (lf 97318121824421) (lf 97318121824421)) (node (lf 119860593516682) (lf 88519813005320) (lf 119860593516682) (lf 119860593516682)) (node (lf 16175177937) (lf 738667307118788620) (lf 16175177937) (lf 16175177937))) (node (node (lf 43432789811215) (lf 927831144039825438) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703081) (lf 8043735265026314502172) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 5503197204) (lf 16174948559) (lf 16174948559)) (node (lf 16980484317) (lf 6125012664882062114830) (lf 16980484317) (lf 16980484317))) (node (node (lf 118209782145171) (lf 1080963977066709046) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 9298239963929923944478) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278171) (lf 1107976778603741222) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293467) (lf 90165456699412) (lf 3293467) (lf 3293467))) (node (node (lf 990895282853224588) (lf 9150296708473952649232) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1056831) (lf 9371846809433940754486) (lf 1056831) (lf 1056831)) (node (lf 663585) (lf 74774575480840) (lf 663585) (lf 663585)) (node (lf 3342667) (lf 909809595886157846) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40134926016521) (lf 954852740864573456) (lf 909818389697478694) (lf 40134926016521)) (node (lf 163831125229612) (lf 7822131141761518780444) (lf 163831125229612) (lf 163831125229612)) (node (lf 114912724082829) (lf 725157614727577612) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800663) (lf 7231862344203410636812) (lf 8523800663) (lf 8523800663))) (node (node (lf 927837191354310794) (lf 954855490918711336) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1482805) (lf 6641611579735509680158) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 141297310908438) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105599) (lf 7231871352502177021966) (lf 2105599) (lf 2105599))) (node (node (lf 84628054252200188107210760) (lf 1144024267454660680) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325083) (lf 9150404810258172526636) (lf 12819325083) (lf 12819325083)) (node (lf 8389369947) (lf 1157554859760517188) (lf 8389369947) (lf 8389369947)) (node (lf 3260709) (lf 135247849472020) (lf 3260709) (lf 3260709))) (node (node (lf 122606218076303) (lf 7527055287578597376016) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515681) (lf 9371864826031473524794) (lf 1515681) (lf 1515681)) (node (lf 9445732885817342951584) (lf 693629117190586376) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3539287) (lf 7231871359099246788634) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9597722763) (lf 954852741401444376) (lf 1107996566926999602) (lf 9597722763)) (node (lf 130304007577765) (lf 6862972507520915324956) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 1062938032141598732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144050661371592886) (lf 76973598982156) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 7674638256168252850316) (lf 1080958479508570156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12617973941) (lf 8043600158137004769310) (lf 12617973941) (lf 12617973941)) (node (lf 103367511432038939215151126) (lf 88521021472794) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 9076680867865308987406) (lf 3514795) (lf 3514795))) (node (node (lf 102815008792731) (lf 1135024764781297750) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091067) (lf 9150666019036560490540) (lf 16980091067) (lf 16980091067)) (node (lf 14832738461) (lf 141303082811500) (lf 14832738461) (lf 14832738461)) (node (lf 3391789) (lf 6125012669280108625942) (lf 3391789) (lf 3391789))) (node (node (lf 29140078370853) (lf 6346382606463792283672) (lf 29140078370853) (lf 29140078370853)) (node (lf 116561655931012) (lf 9150548943038434689100) (lf 116561655931012) (lf 116561655931012)) (node (lf 62129722466349) (lf 9076545756577952743432) (lf 62129722466349) (lf 62129722466349)) (node (lf 3285391) (lf 9076680874462378754074) (lf 3285391) (lf 3285391)))) (node (node (node (lf 112711552835723) (lf 927831143905607708) (lf 111058459705418) (lf 112711552835723)) (node (lf 3154436111) (lf 7527109337371195686940) (lf 3154436111) (lf 3154436111)) (node (lf 1827023) (lf 1062938032275816462) (lf 1827023) (lf 1827023)) (node (lf 16980336827) (lf 747675606019375118) (lf 16980336827) (lf 16980336827))) (node (node (lf 47830836387863) (lf 918833290969448500) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974287310998) (lf 7822338308443889827870) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973385241) (lf 90170758955044) (lf 5973385241) (lf 5973385241)) (node (lf 3522833) (lf 1062931982679457812) (lf 3522833) (lf 3522833))) (node (node (lf 1286173) (lf 5829873768000938803216) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 9297996781644673400884) (lf 4228243487) (lf 4228243487)) (node (lf 14967070879) (lf 639585917232857096) (lf 14967070879) (lf 14967070879)) (node (lf 3506497) (lf 7453232285785140805654) (lf 3506497) (lf 3506497))) (node (node (lf 2751782919) (lf 9150359763266782461976) (lf 2751782919) (lf 2751782919)) (node (lf 14564270217) (lf 9372081016405773746266) (lf 14564270217) (lf 14564270217)) (node (lf 16174932143) (lf 1062924286098554888) (lf 16174932143) (lf 16174932143)) (node (lf 3277175) (lf 9076545771971115532324) (lf 3277175) (lf 3277175)))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 90167738515492) (lf 1204357)) (node (lf 10846928735012546469894) (lf 7896017195049270280216) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 50033081294923) (lf 88520082333708) (lf 50033081294923) (lf 50033081294923)) (node (lf 17047339182) (lf 639588114242846732) (lf 17047339182) (lf 17047339182))) (node (node (lf 112711552966797) (lf 1116982328255512604) (lf 129750157590610) (lf 112711552966797)) (node (lf 11745419407) (lf 9150422815860589019164) (lf 11745419407) (lf 11745419407)) (node (lf 5436465225) (lf 141297310679060) (lf 5436465225) (lf 5436465225)) (node (lf 139654890143962) (lf 1062927584632930318) (lf 139654890143962) (lf 139654890143962))) (node (node (lf 47832447049751) (lf 1080962877555081268) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655849) (lf 9150512888952648220702) (lf 3825655849) (lf 3825655849)) (node (lf 14564384969) (lf 91262820859937) (lf 14564384969) (lf 14564384969)) (node (lf 3211543) (lf 84665750994964) (lf 3211543) (lf 3211543))) (node (node (lf 85835946946058649289785356) (lf 7379400270195359711248) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12819325087) (lf 7822347327737772490804) (lf 12819325087) (lf 12819325087)) (node (lf 14966972575) (lf 639585921662042120) (lf 14966972575) (lf 14966972575)) (node (lf 3260741) (lf 882787994900512790) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1543626759) (lf 734170311808974864) (lf 882796790993535014) (lf 1543626759)) (node (lf 101716168335497) (lf 9372026936926361485336) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710789) (lf 738678858701897736) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727329169461) (lf 76971317035020) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9961593097067841052678) (lf 1116982328389730334) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16174686383) (lf 9298140883638609985564) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 10805477396) (lf 16174948553) (lf 16174948553)) (node (lf 1720445434923499582) (lf 693632415725469710) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 963870386419859607) (lf 954865386523361338) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622825) (lf 8043618178033072422952) (lf 16711622825) (lf 16711622825)) (node (lf 12765570287955624935450) (lf 10805198898) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3490077) (lf 882796790993436692) (lf 3490077) (lf 3490077))) (node (node (lf 34636696870927) (lf 6641602564839673528336) (lf 34636696870927) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 8043735279319965663286) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105567) (lf 7231799291609604079624) (lf 2105567) (lf 2105567)) (node (lf 3457359) (lf 9076861016248450646038) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740205152083657170950) (lf 1144003925214478352) (lf 1107976775717765158) (lf 9740205152083657170950)) (node (lf 3288703013) (lf 9297870667660967264284) (lf 3288703013) (lf 3288703013)) (node (lf 121509793849485) (lf 1157507577001721868) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905775538391) (lf 747674507313201164) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 26939175854089) (lf 1134999476013858856) (lf 26939175854089) (lf 26939175854089)) (node (lf 29140480991253) (lf 6715425577628246376478) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 1062938032812687382) (lf 64327135043605) (lf 64327135043605)) (node (lf 3195139) (lf 9076545759876487626766) (lf 3195139) (lf 3195139))) (node (node (lf 972878685320454280) (lf 1144026466477916236) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124061) (lf 7527172396562072010796) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 111061479604298) (lf 8389369933) (lf 8389369933)) (node (lf 3424553) (lf 1107993268392067092) (lf 3424553) (lf 3424553))) (node (node (lf 270367) (lf 7527109330774125920272) (lf 270367) (lf 270367)) (node (lf 9445588753034933305504) (lf 9150566947541339553850) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16712081577) (lf 7453223270889304653832) (lf 16712081577) (lf 16712081577)) (node (lf 3318163) (lf 9076545766473557393434) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624369291) (lf 1134996726496591896) (lf 1108015258624950322) (lf 13624369291)) (node (lf 130304812884109) (lf 6862999529118679597084) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322848423588720623630) (lf 88520215658510) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 113643749955258445950812216) (lf 909804096046317580) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139004497941) (lf 819750800632234030) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772698647) (lf 7527109338470707314718) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577716439) (lf 747687708901818404) (lf 16577716439) (lf 16577716439)) (node (lf 3178765) (lf 1062927584633438222) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603019) (lf 1144046257687216240) (lf 120407060603019) (lf 120407060603019)) (node (lf 16980091053) (lf 7527082325669036064814) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 6051162634893771505672) (lf 6376087631) (lf 6376087631)) (node (lf 3309875) (lf 693636813771980822) (lf 3309875) (lf 3309875))) (node (node (lf 95119098552453) (lf 7895909108658213191704) (lf 95119098552453) (lf 95119098552453)) (node (lf 1753294) (lf 9372062994310682837068) (lf 1753294) (lf 1753294)) (node (lf 139104396091597) (lf 74774575726600) (lf 139104396091597) (lf 139104396091597)) (node (lf 3482023) (lf 84670180638746) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 8707745998485074772004) (lf 1335443)) (node (lf 100067236438178) (lf 9297978751853001097240) (lf 100067236438178) (lf 100067236438178)) (node (lf 181425459019851) (lf 141303082745889) (lf 181425459019851) (lf 181425459019851)) (node (lf 1657395039200477232) (lf 7231763265011608305676) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 7527046286980976582794) (lf 774708756708950046) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719401) (lf 8043681221830785957916) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 91270269943828) (lf 7583965261) (lf 7583965261)) (node (lf 139654218858682) (lf 6124994650483552600078) (lf 139654218858682) (lf 139654218858682))) (node (node (lf 10256777044238889312262) (lf 837769597188259894) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8120639541) (lf 8043744273325080887326) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 882796795087323174) (lf 16711885013) (lf 16711885013)) (node (lf 3408153) (lf 1062934181702746132) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736230924) (lf 7895909104260166680592) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819226783) (lf 9298113875234985246772) (lf 12819226783) (lf 12819226783)) (node (lf 778329) (lf 738665108095533064) (lf 778329) (lf 778329)) (node (lf 3490121) (lf 82471157121046) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13745036271623) (lf 774708755769425936) (lf 91267250143270) (lf 13745036271623)) (node (lf 12416524453) (lf 6420178592157042720796) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 1157532865501102088) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 6124994649384040972300) (lf 2023543) (lf 2023543))) (node (node (lf 113810124972175) (lf 783718705078321192) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879653521) (lf 6862945487022662680606) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846528083) (lf 135248588226580) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2089183) (lf 7231862345302922264590) (lf 2089183) (lf 2089183))) (node (node (lf 31337759301653) (lf 1135009371618508858) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094124083) (lf 6862999537914772619308) (lf 4094124083) (lf 4094124083)) (node (lf 14967070923) (lf 17247928370) (lf 14967070923) (lf 14967070923)) (node (lf 3440927) (lf 91267250044948) (lf 3440927) (lf 3440927))) (node (node (lf 86440483642843358226989070) (lf 7527046280379342618640) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564833) (lf 9298122883533751631926) (lf 1564833) (lf 1564833)) (node (lf 2105565) (lf 9076473698983914684424) (lf 2105565) (lf 2105565)) (node (lf 3227987) (lf 7231862351899992031258) (lf 3227987) (lf 3227987)))) (node (node (node (lf 110512261177481) (lf 774708756306296856) (lf 107757643006002) (lf 110512261177481)) (node (lf 3020201997) (lf 6420241642551826022428) (lf 3020201997) (lf 3020201997)) (node (lf 130306960629957) (lf 747686058225090572) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905775308983) (lf 8707610877302113878028) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 79724190736521) (lf 819749701120606252) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538661720085) (lf 7822230222052832739358) (lf 33538661720085) (lf 33538661720085)) (node (lf 14765719765) (lf 1107967979624341526) (lf 14765719765) (lf 14765719765)) (node (lf 3293443) (lf 1062927584633176078) (lf 3293443) (lf 3293443))) (node (node (lf 50031738724379) (lf 1144027565989544014) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107765) (lf 9150503889449974857772) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 129753177489490) (lf 14832853197) (lf 14832853197)) (node (lf 3162411) (lf 129749620506644) (lf 3162411) (lf 3162411))) (node (node (lf 1319071) (lf 7822338300747308433424) (lf 1319071) (lf 1319071)) (node (lf 1459212463857270853) (lf 9372080998813587701818) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16644964520) (lf 9076536749378697986056) (lf 16644964520) (lf 16644964520)) (node (lf 3473761) (lf 1062934181702942746) (lf 3473761) (lf 3473761)))) (node (node (node (lf 42334217707533) (lf 774708756574732316) (lf 9076707919149887209540) (lf 42334217707533)) (node (lf 1062952877965025420) (lf 8043591149838238384156) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712335) (lf 725164211931660302) (lf 1712335) (lf 1712335)) (node (lf 16712130745) (lf 1107962482066604044) (lf 16712130745) (lf 16712130745))) (node (node (lf 1243022086335823893) (lf 1080959579020197934) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 65424633258007) (lf 8043618172535514284062) (lf 65424633258007) (lf 65424633258007)) (node (lf 1777753) (lf 1157532867380150308) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 1107963581578510350) (lf 3211535) (lf 3211535))) (node (node (lf 120409073901723) (lf 5829855753602429288464) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341815) (lf 8043618181331607306286) (lf 4228341815) (lf 4228341815)) (node (lf 6376054815) (lf 630578720125583368) (lf 6376054815) (lf 6376054815)) (node (lf 3359035) (lf 7453223278585886048278) (lf 3359035) (lf 3359035))) (node (node (lf 810740302977712260) (lf 6862900447727854010392) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12101460473106039078920) (lf 9150548947436481200212) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 138554573168844) (lf 8707745983091911983112) (lf 138554573168844) (lf 138554573168844)) (node (lf 3228021) (lf 1107970178648277018) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 13221568645) (lf 3539325) (lf 909817292467552292) (lf 13221568645)) (node (lf 22542605918217) (lf 7822338305145354944536) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860593524939) (lf 630578723279699976) (lf 119860593524939) (lf 119860593524939)) (node (lf 16175177905) (lf 639588120685297676) (lf 16175177905) (lf 16175177905))) (node (node (lf 17043571204103) (lf 837759151492251678) (lf 17043571204103) (lf 17043571204103)) (node (lf 3288702993) (lf 9371864809538799108124) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 107762944606228) (lf 7583965201) (lf 7583965201)) (node (lf 14020102025498824769596) (lf 675618017215954958) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 118208171548823) (lf 954863187500105782) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 9298140884738121613342) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 91268122820646) (lf 16711884953) (lf 16711884953)) (node (lf 3522841) (lf 90163309215764) (lf 3522841) (lf 3522841))) (node (node (lf 990879889489084556) (lf 6862900443329807499280) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516153) (lf 7896044233139708969014) (lf 516153) (lf 516153)) (node (lf 761937) (lf 909801896485748744) (lf 761937) (lf 761937)) (node (lf 3244363) (lf 882787998121885718) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40134925950983) (lf 900809545336029200) (lf 8707745999584586399782) (lf 40134925950983)) (node (lf 6789194545579406164104) (lf 7379409283991684235292) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100344827939109294114897932) (lf 88519813791752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121147479) (lf 8707556834106585333772) (lf 8121147479) (lf 8121147479))) (node (node (lf 927828394321764490) (lf 900812295390167080) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 168228903354419) (lf 7527046288075924013086) (lf 168228903354419) (lf 168228903354419)) (node (lf 1744981) (lf 747686058896179222) (lf 1744981) (lf 1744981)) (node (lf 1056893) (lf 738668411999256590) (lf 1056893) (lf 1056893))) (node (node (lf 84626873552489231146975240) (lf 963880282359513160) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959840795) (lf 9150395803058917769260) (lf 3959840795) (lf 3959840795)) (node (lf 1810525) (lf 107757643005985) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 5503336468) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614550765582) (lf 8043555114444149587984) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548449) (lf 8043681238323460374586) (lf 1548449) (lf 1548449)) (node (lf 1777825) (lf 7231817306008113594376) (lf 1777825) (lf 1777825)) (node (lf 3391829) (lf 738675009069023258) (lf 3391829) (lf 3391829)))) (node (node (node (lf 900812294115631236) (lf 837759151089598488) (lf 111056177938482) (lf 900812294115631236)) (node (lf 59926403915789) (lf 7527046286976412385308) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 909815644810723340) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140204310192311) (lf 909804095509250060) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 97316510998665) (lf 954857689941966892) (lf 97316510998665) (lf 97316510998665)) (node (lf 93091568025198314593222676) (lf 9150395795362336374814) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 88521021210650) (lf 1761367) (lf 1761367)) (node (lf 3416479) (lf 882783597793673230) (lf 3416479) (lf 3416479))) (node (node (lf 1270064576834273307) (lf 1135023665269669972) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685107381) (lf 8855392013067104190508) (lf 12685107381) (lf 12685107381)) (node (lf 16980353237) (lf 17247928402) (lf 16980353237) (lf 16980353237)) (node (lf 3309867) (lf 1108015258624950292) (lf 3309867) (lf 3309867))) (node (node (lf 1351843) (lf 9372026932528314974224) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 8043735291414593568844) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941613) (lf 747672310437429256) (lf 1941613) (lf 1941613)) (node (lf 3178861) (lf 882790194863439898) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1207006484530069517) (lf 837759151358033948) (lf 1062957271984472132) (lf 1207006484530069517)) (node (lf 3288719399) (lf 8043600157037493141532) (lf 3288719399) (lf 3288719399)) (node (lf 13893197967) (lf 882794047180668942) (lf 13893197967) (lf 13893197967)) (node (lf 17114833115) (lf 675618010907705358) (lf 17114833115) (lf 17114833115))) (node (node (lf 1237015) (lf 819754099167117364) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 9371783745845017919518) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401625) (lf 141298250694692) (lf 5973401625) (lf 5973401625)) (node (lf 3440913) (lf 882787994900283412) (lf 3440913) (lf 3440913))) (node (node (lf 8043618172539944263818) (lf 7526956208386795044880) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228309039) (lf 9371765743541136310324) (lf 4228309039) (lf 4228309039)) (node (lf 14967070935) (lf 5534662808028219293704) (lf 14967070935) (lf 14967070935)) (node (lf 3408193) (lf 9076536757075279380502) (lf 3408193) (lf 3408193))) (node (node (lf 3154452519) (lf 9297870665461944008728) (lf 3154452519) (lf 3154452519)) (node (lf 13490495625) (lf 9372026971011221946454) (lf 13490495625) (lf 13490495625)) (node (lf 1135039063399170220) (lf 8707773004689676255240) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3211639) (lf 747687703600218148) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 882795696314450053) (lf 3441023) (lf 1107975676206137380) (lf 882795696314450053)) (node (lf 101716168335525) (lf 9371864807339775852568) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 74775447896072) (lf 1679437) (lf 1679437)) (node (lf 2023667) (lf 747674506507747340) (lf 2023667) (lf 2023667))) (node (node (lf 43433863553039) (lf 954852741804097566) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703057) (lf 9298113862040845713436) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 10805198868) (lf 14027448465) (lf 14027448465)) (node (lf 16980484285) (lf 693632411296284686) (lf 16980484285) (lf 16980484285))) (node (node (lf 118209782210711) (lf 1116992774085738550) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622761) (lf 9372026940224896368670) (lf 12416622761) (lf 12416622761)) (node (lf 51133398212635) (lf 1157560355305472038) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375389) (lf 1062939679260966932) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 9297870661063897497616) (lf 1302559) (lf 1302559)) (node (lf 499769) (lf 7822338321638029361206) (lf 499769) (lf 499769)) (node (lf 106390194915959185433296928) (lf 1107960283042840584) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391821) (lf 9076707893861119770646) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40134926082057) (lf 963859940119330832) (lf 909818391979180070) (lf 40134926082057)) (node (lf 19998818348) (lf 7895918118056491204636) (lf 19998818348) (lf 19998818348)) (node (lf 121509793849541) (lf 88520081440780) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826975031351) (lf 7453223273088327909388) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1187857) (lf 963862690173468712) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 6862972508620426952734) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045651) (lf 882794047717539862) (lf 64327672045651) (lf 64327672045651)) (node (lf 2105597) (lf 7453232281387094294542) (lf 2105597) (lf 2105597))) (node (node (lf 84628054252200188107194376) (lf 954875282128011340) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 104466222637210) (lf 9297978762848117375020) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241869853) (lf 107759924707361) (lf 6241869853) (lf 6241869853)) (node (lf 3309861) (lf 909834881834975252) (lf 3309861) (lf 3309861))) (node (node (lf 8191210140627843104918) (lf 7379508356586416799760) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105529) (lf 8043708259921224646714) (lf 2105529) (lf 2105529)) (node (lf 1990819) (lf 9076491713382424199176) (lf 1990819) (lf 1990819)) (node (lf 3359067) (lf 7453232287984164061210) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10403029131) (lf 963859940656201752) (lf 129749620506674) (lf 10403029131)) (node (lf 130304007577741) (lf 7527055294175667142684) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 1157554856002420748) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144050111280234678) (lf 1107962482066341900) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7674638256168252850312) (lf 1116987276527599660) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12349513892) (lf 8855256897381701435422) (lf 12349513892) (lf 12349513892)) (node (lf 12618104422856315822102) (lf 141297579606042) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3547567) (lf 909805195557945358) (lf 3547567) (lf 3547567))) (node (node (lf 120407194837147) (lf 1144031964036055126) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058221) (lf 9372026947921477763116) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 1157560360003092588) (lf 16980353181) (lf 16980353181)) (node (lf 3457325) (lf 693636809342795798) (lf 3457325) (lf 3457325))) (node (node (lf 160531650773029) (lf 6641530511643681980440) (lf 160531650773029) (lf 160531650773029)) (node (lf 116561924366468) (lf 9371927886321861476428) (lf 116561924366468) (lf 116561924366468)) (node (lf 68726792233005) (lf 882780298319118344) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375473) (lf 909811792627712026) (lf 3375473) (lf 3375473)))) (node (node (node (lf 95117487743109) (lf 954852741669879836) (lf 1107996566927065162) (lf 95117487743109)) (node (lf 4228243471) (lf 7600896313666168111132) (lf 4228243471) (lf 4228243471)) (node (lf 14966972559) (lf 88520216444942) (lf 14966972559) (lf 14966972559)) (node (lf 17114751195) (lf 78068681179150) (lf 17114751195) (lf 17114751195))) (node (node (lf 30238247673863) (lf 927840490224205876) (lf 30238247673863) (lf 30238247673863)) (node (lf 1107986675685179542) (lf 8043699237328807100446) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8120901705) (lf 90168611471396) (lf 8120901705) (lf 8120901705)) (node (lf 3178773) (lf 82471156891668) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 6346382602065745772560) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341871) (lf 7822338320538517733428) (lf 8523341871) (lf 8523341871)) (node (lf 14967038159) (lf 7231763262812585050120) (lf 14967038159) (lf 14967038159)) (node (lf 3522881) (lf 747680007018823702) (lf 3522881) (lf 3522881))) (node (node (lf 30239724199943) (lf 6715425574329711493144) (lf 30239724199943) (lf 30239724199943)) (node (lf 1646729) (lf 9372063014101892137072) (lf 1646729) (lf 1646729)) (node (lf 17114456239) (lf 74774575988744) (lf 17114456239) (lf 17114456239)) (node (lf 3408249) (lf 882795691481907236) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 1335429) (lf 3219847) (lf 1107975676205875236) (lf 1335429)) (node (lf 100617059377319) (lf 8043591147639215128600) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486237360290627659) (lf 88520216551438) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1974385) (lf 5534662810227242549260) (lf 1974385) (lf 1974385))) (node (node (lf 6346382602072256233604) (lf 1134996726765027356) (lf 1108015258624950354) (lf 6346382602072256233604)) (node (lf 855780697969049742) (lf 9297996768450533867548) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965263) (lf 88521021014036) (lf 7583965263) (lf 7583965263)) (node (lf 139654890143930) (lf 78073110364174) (lf 139654890143930) (lf 139654890143930))) (node (node (lf 47832446984199) (lf 1116991674574110772) (lf 47832446984199) (lf 47832446984199)) (node (lf 3825655833) (lf 9298086841542593069086) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 91268122558502) (lf 16711885015) (lf 16711885015)) (node (lf 3277079) (lf 882790193923571732) (lf 3277079) (lf 3277079))) (node (node (lf 85837127537679366701088780) (lf 7526974222785304559632) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 17114325179) (lf 7896161325630509187124) (lf 17114325179) (lf 17114325179)) (node (lf 17114587295) (lf 9076437670186895654920) (lf 17114587295) (lf 17114587295)) (node (lf 3293509) (lf 909809593067388950) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 734172510832263184) (lf 909818389160411174) (lf 2617368583)) (node (lf 12416524455) (lf 9372080980121890029592) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 747686057956655112) (lf 42336231399437) (lf 42336231399437)) (node (lf 1675407239156768852) (lf 1062926485121302540) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 9961593105863934074886) (lf 1134996726899245086) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11879686313) (lf 9371927859933582409756) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 8657993748) (lf 14027399313) (lf 14027399313)) (node (lf 1720445434923302974) (lf 9076491716680959082510) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 963870386419851410) (lf 963872585778118714) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16711622809) (lf 9372026945722454507560) (lf 16711622809) (lf 16711622809)) (node (lf 14832853195) (lf 129753177489458) (lf 14832853195) (lf 14832853195)) (node (lf 3522845) (lf 909818389160312852) (lf 3522845) (lf 3522845))) (node (node (lf 52228882915343) (lf 6715389541134645952528) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564861) (lf 9371900852629469298742) (lf 1564861) (lf 1564861)) (node (lf 1826977) (lf 7453160220494521352200) (lf 1826977) (lf 1826977)) (node (lf 3539279) (lf 1107967979625021462) (lf 3539279) (lf 3539279)))) (node (node (node (lf 110510650499205) (lf 734172511369134104) (lf 1062940779310055462) (lf 110510650499205)) (node (lf 3288702989) (lf 9371657643955939688476) (lf 3288702989) (lf 3288702989)) (node (lf 130305886871693) (lf 725164211797442572) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905775538359) (lf 7231871351402665394188) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 82209907429036952849072140) (lf 1144006675268616232) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987412517) (lf 6862999530218191224862) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400518164) (lf 1157554856673509398) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3227907) (lf 882783596854001678) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 954876381639639118) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 7896125292435443646508) (lf 8389107771) (lf 8389107771)) (node (lf 6241755165) (lf 1157554860163170378) (lf 6241755165) (lf 6241755165)) (node (lf 3457321) (lf 111056177938452) (lf 3457321) (lf 3457321))) (node (node (lf 270365) (lf 8043618164838932889616) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 9298140900131284402234) (lf 1613893) (lf 1613893)) (node (lf 16174882985) (lf 738665111182671880) (lf 16174882985) (lf 16174882985)) (node (lf 3375457) (lf 882790193923768346) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1155085) (lf 1144003925751349272) (lf 135247850012722) (lf 1155085)) (node (lf 846773498580074636) (lf 7379508363183486566428) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12322848423588720623630) (lf 141296773791758) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 13872528070710259286072) (lf 9076707888363561631756) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 46731190542357) (lf 837765199141748782) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307680295) (lf 7600896314765679738910) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967038103) (lf 1157516374705487908) (lf 14967038103) (lf 14967038103)) (node (lf 3244301) (lf 78073110872078) (lf 3244301) (lf 3244301))) (node (node (lf 120409073885339) (lf 1144050655733727352) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091037) (lf 7527091332868290822190) (lf 16980091037) (lf 16980091037)) (node (lf 8523604059) (lf 6124949611188743929864) (lf 8523604059) (lf 8523604059)) (node (lf 3326259) (lf 6125057705276382412822) (lf 3326259) (lf 3326259))) (node (node (lf 99517145063557) (lf 8043483061248158040088) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 9372081008709192351820) (lf 1646665) (lf 1646665)) (node (lf 139104396091565) (lf 1107960283043086344) (lf 139104396091565) (lf 139104396091565)) (node (lf 3506545) (lf 1107970178647998490) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 89070240874628) (lf 3441021) (lf 882795694703280164) (lf 89070240874628)) (node (lf 1384489) (lf 9371765728147973521432) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 10805583988) (lf 120410416455883) (lf 120410416455883)) (node (lf 13577380161132188794928) (lf 7453124193896525578252) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7527046286980775231620) (lf 783715955963707422) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719377) (lf 7822338307344378200092) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 10804936724) (lf 5436448785) (lf 5436448785)) (node (lf 2072701) (lf 7231799294908138962958) (lf 2072701) (lf 2072701))) (node (node (lf 10256777044239291965446) (lf 900819991971561526) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3825541145) (lf 9298122870339612098590) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 909818394999078950) (lf 14564368537) (lf 14564368537)) (node (lf 3424537) (lf 84670180179988) (lf 3424537) (lf 3424537))) (node (node (lf 103914386186381) (lf 8043483056850111528976) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325167) (lf 9372026952319524274228) (lf 17114325167) (lf 17114325167)) (node (lf 778321) (lf 747672307484491784) (lf 778321) (lf 778321)) (node (lf 3539273) (lf 1107967979624480790) (lf 3539273) (lf 3539273)))) (node (node (node (lf 22541129293831) (lf 810737552788455440) (lf 1107976775717503014) (lf 22541129293831)) (node (lf 11342749833) (lf 6641539521041959993372) (lf 11342749833) (lf 11342749833)) (node (lf 51132458639373) (lf 909815644542287880) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523817079) (lf 675616915422625804) (lf 8523817079) (lf 8523817079))) (node (node (lf 113811198713999) (lf 810740302842593320) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686377) (lf 8043537107742221467678) (lf 16174686377) (lf 16174686377)) (node (lf 185823237144659) (lf 141303753916436) (lf 185823237144659) (lf 185823237144659)) (node (lf 2089151) (lf 7453223274187839537166) (lf 2089151) (lf 2089151))) (node (node (lf 48929945346069) (lf 1144016570873266234) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094124059) (lf 7527082324569524437036) (lf 4094124059) (lf 4094124059)) (node (lf 14967070875) (lf 135247849472033) (lf 14967070875) (lf 14967070875)) (node (lf 3473695) (lf 1107976775717404692) (lf 3473695) (lf 3473695))) (node (node (lf 86441664234464075638292494) (lf 7600833256674315042832) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105535) (lf 9372026953419035902006) (lf 2105535) (lf 2105535)) (node (lf 1810593) (lf 6051225685288554807304) (lf 1810593) (lf 1810593)) (node (lf 3277139) (lf 7453223280784909303834) (lf 3277139) (lf 3277139)))) (node (node (node (lf 110512261243017) (lf 783715955561054232) (lf 1062957271447273522) (lf 110512261243017)) (node (lf 7315234853) (lf 6641602571436743295004) (lf 7315234853) (lf 7315234853)) (node (lf 121509793800333) (lf 88520081686540) (lf 121509793800333) (lf 121509793800333)) (node (lf 140204310421719) (lf 747674511742386188) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 97316511015053) (lf 900814494413422636) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325524299813) (lf 7896017198347805163550) (lf 64325524299813) (lf 64325524299813)) (node (lf 14497259716) (lf 1157560354231730198) (lf 14497259716) (lf 14497259716)) (node (lf 3318163) (lf 78073110609934) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 981901277938794580) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094009373) (lf 9298077842039919706156) (lf 4094009373) (lf 4094009373)) (node (lf 16980353243) (lf 141303082745938) (lf 16980353243) (lf 16980353243)) (node (lf 3195179) (lf 7785299988) (lf 3195179) (lf 3195179))) (node (node (lf 1319069) (lf 8043699229632225706000) (lf 1319069) (lf 1319069)) (node (lf 178125984563269) (lf 9372026963314640552008) (lf 178125984563269) (lf 178125984563269)) (node (lf 16107765928) (lf 747672308289945608) (lf 16107765928) (lf 16107765928)) (node (lf 3490145) (lf 84670180376602) (lf 3490145) (lf 3490145)))) (node (node (node (lf 42334217805837) (lf 783715955829489692) (lf 1062957271447388228) (lf 42334217805837)) (node (lf 1062952877763625100) (lf 8855247889082935050268) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027448463) (lf 738678859104550926) (lf 14027448463) (lf 14027448463)) (node (lf 16711884985) (lf 1062926485658894348) (lf 16711884985) (lf 16711884985))) (node (node (lf 1243039678521868309) (lf 1116988376039227438) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 65424633159703) (lf 8855274911780210950174) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 909817295487451172) (lf 5973401685) (lf 5973401685)) (node (lf 3244303) (lf 738672804676943892) (lf 3244303) (lf 3244303))) (node (node (lf 6862900449933387776138) (lf 6346364587667236257808) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341807) (lf 7896125293534955274286) (lf 4228341807) (lf 4228341807)) (node (lf 8523604047) (lf 8707493781512778776584) (lf 8523604047) (lf 8523604047)) (node (lf 3391803) (lf 738672807764066326) (lf 3391803) (lf 3391803))) (node (node (lf 810742502000967812) (lf 7822131139562495524888) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027399365) (lf 9372026969911710318676) (lf 14027399365) (lf 14027399365)) (node (lf 138554573168812) (lf 882780301540491272) (lf 138554573168812) (lf 138554573168812)) (node (lf 3277173) (lf 747687701452734500) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 11074117765) (lf 3359103) (lf 9076707901557701165092) (lf 11074117765)) (node (lf 10920724719606218145800) (lf 8855355973274968883224) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 113263389532298) (lf 1157502079175065608) (lf 113263389532298) (lf 113263389532298)) (node (lf 1974481) (lf 9076437672385918910476) (lf 1974481) (lf 1974481))) (node (node (lf 25839664226311) (lf 900809546275553310) (lf 25839664226311) (lf 25839664226311)) (node (lf 7583703085) (lf 8043708243428550230044) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 141300398063636) (lf 14027448525) (lf 14027448525)) (node (lf 14020102025498287898684) (lf 9076473702282449567758) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 118209782161559) (lf 963870386754863158) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639145) (lf 9371927861033094037534) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 141298384912422) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 882795691481792532) (lf 3244315) (lf 3244315))) (node (node (lf 990895282853224602) (lf 7526983229984559317008) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 516145) (lf 8043618185729653817398) (lf 516145) (lf 516145)) (node (lf 1056857) (lf 74772293779464) (lf 1056857) (lf 1056857)) (node (lf 3260747) (lf 9076680872263355498518) (lf 3260747) (lf 3260747)))) (node (node (node (lf 22541666230281) (lf 918823943845543952) (lf 882796794214907942) (lf 22541666230281)) (node (lf 3959808045) (lf 7526983236581629083676) (lf 3959808045) (lf 3959808045)) (node (lf 114912724082885) (lf 141296371925000) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147447) (lf 6125057699778824273932) (lf 8121147447) (lf 8121147447))) (node (node (lf 927837190414786698) (lf 918826693899681832) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 168229171789875) (lf 7822194193255813709854) (lf 168229171789875) (lf 168229171789875)) (node (lf 48933972369477) (lf 1157516373765963798) (lf 48933972369477) (lf 48933972369477)) (node (lf 1056889) (lf 9076536752677232869390) (lf 1056889) (lf 1056889))) (node (node (lf 84628054144109948558278664) (lf 1117002669690388552) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11584834534455804051482) (lf 9297969755648862617644) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241869909) (lf 107762944720964) (lf 6241869909) (lf 6241869909)) (node (lf 3195173) (lf 129749620244500) (lf 3195173) (lf 3195173))) (node (node (lf 87421577519247) (lf 9150359758868735950864) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105533) (lf 7822338323837052616762) (lf 2105533) (lf 2105533)) (node (lf 2105553) (lf 7453178234893030866952) (lf 2105553) (lf 2105553)) (node (lf 3359063) (lf 9076536759274302636058) (lf 3359063) (lf 3359063)))) (node (node (node (lf 900812294652502148) (lf 900809545872900120) (lf 1062960569982206002) (lf 900812294652502148)) (node (lf 90673421238059478307602444) (lf 8043555121041219354652) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 88520081948684) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144050661371822294) (lf 76971317280780) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 114908697043081) (lf 963864889196724268) (lf 114908697043081) (lf 114908697043081)) (node (lf 103366442524836) (lf 9297969747952281223198) (lf 103366442524836) (lf 103366442524836)) (node (lf 48934106587159) (lf 882794047985975322) (lf 48934106587159) (lf 48934106587159)) (node (lf 3449251) (lf 8707745986390446866446) (lf 3449251) (lf 3449251))) (node (node (lf 1270064576834289691) (lf 1144030864524427348) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107373) (lf 9150539918246993887276) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 135250735710290) (lf 14832803997) (lf 14832803997)) (node (lf 3326251) (lf 135247850012692) (lf 3326251) (lf 3326251))) (node (node (lf 1368227) (lf 9372080975723843518480) (lf 1368227) (lf 1368227)) (node (lf 116561924391109) (lf 9150539935839179931724) (lf 116561924391109) (lf 116561924391109)) (node (lf 68727060930637) (lf 8707610875103090622472) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244397) (lf 8707745992987516633114) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1207006484530167821) (lf 900809546141335580) (lf 9076861041537218084932) (lf 1207006484530167821)) (node (lf 3288719375) (lf 9371765730346996776988) (lf 3288719375) (lf 3288719375)) (node (lf 122609439694991) (lf 909815644944941070) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114833083) (lf 693632409685622798) (lf 17114833083) (lf 17114833083))) (node (node (lf 17044108140551) (lf 837768497676632116) (lf 17044108140551) (lf 17044108140551)) (node (lf 855785096552431766) (lf 8043681222930297585694) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973385289) (lf 1157554857613033508) (lf 5973385289) (lf 5973385289)) (node (lf 3457297) (lf 909809593067159572) (lf 3457297) (lf 3457297))) (node (node (lf 8043618171440365453450) (lf 7822104113566684741648) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228309023) (lf 7822257255745224917044) (lf 4228309023) (lf 4228309023)) (node (lf 14967070927) (lf 6051171642093026263048) (lf 14967070927) (lf 14967070927)) (node (lf 3440961) (lf 747680004871340054) (lf 3440961) (lf 3440961))) (node (node (lf 30239321546759) (lf 6641602569237720039448) (lf 30239321546759) (lf 30239321546759)) (node (lf 1712329) (lf 9298276023513268551766) (lf 1712329) (lf 1712329)) (node (lf 17114734799) (lf 909801899304763400) (lf 17114734799) (lf 17114734799)) (node (lf 3228023) (lf 8707610890496253411364) (lf 3228023) (lf 3228023))))) (node (node (node (node (lf 1006706695) (lf 3473791) (lf 1062939679798427684) (lf 1006706695)) (node (lf 92919941079177) (lf 7896161310237346398232) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921925) (lf 141296371138568) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727597867093) (lf 76969169551372) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43433863536647) (lf 963859941058854942) (lf 43433863536647) (lf 43433863536647)) (node (lf 11879702701) (lf 8043744272225569259548) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 17247649812) (lf 14027432137) (lf 14027432137)) (node (lf 1153060608667254972) (lf 7231817309306648477710) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 819742003801809042) (lf 1135007172595253302) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12416622745) (lf 9372080983420424912926) (lf 12416622745) (lf 12416622745)) (node (lf 52232909905995) (lf 107762944606258) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391773) (lf 90167738400788) (lf 3391773) (lf 3391773))) (node (node (lf 17044242358287) (lf 6346436645261274316816) (lf 17044242358287) (lf 17044242358287)) (node (lf 499761) (lf 7896125297933001785398) (lf 499761) (lf 499761)) (node (lf 1827037) (lf 6051207670890045292552) (lf 1827037) (lf 1827037)) (node (lf 3457357) (lf 1062931982679949334) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740061028098951421958) (lf 981874338628845584) (lf 9076707902657212792870) (lf 9740061028098951421958)) (node (lf 19998916652) (lf 8043492070646436053020) (lf 19998916652) (lf 19998916652)) (node (lf 130305886871749) (lf 76974471151628) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986667575) (lf 738667310205927436) (lf 7986667575) (lf 7986667575))) (node (node (lf 9346855575561) (lf 981877088682983464) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 8043564129339985739806) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158341) (lf 909815645481811990) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105593) (lf 747675608972312590) (lf 2105593) (lf 2105593))) (node (node (lf 972865490711134344) (lf 981896879892283468) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1548349) (lf 9371765739143089799212) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 107762944999492) (lf 6241820749) (lf 6241820749)) (node (lf 3326245) (lf 107757643005972) (lf 3326245) (lf 3326245))) (node (node (lf 8191210140627843104910) (lf 7822230214356251344912) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1450145) (lf 7896161328929044070458) (lf 1450145) (lf 1450145)) (node (lf 1982626) (lf 6125057697579801018376) (lf 1982626) (lf 1982626)) (node (lf 3391835) (lf 747682206042079258) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13624254603) (lf 981874339165716504) (lf 7785300018) (lf 13624254603)) (node (lf 103915460010125) (lf 7600842270470639566876) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 88520082227212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2039929) (lf 882782498282045452) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252833928) (lf 1135001675037114412) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12617949348) (lf 9297978755151535980574) (lf 12617949348) (lf 12617949348)) (node (lf 16577667287) (lf 1062938033081122842) (lf 16577667287) (lf 16577667287)) (node (lf 3383707) (lf 8707773007988211138574) (lf 3383707) (lf 3383707))) (node (node (lf 102814874558611) (lf 1135026963804553306) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685058205) (lf 9298276000423524368428) (lf 12685058205) (lf 12685058205)) (node (lf 9298154428528259072156) (lf 141303753916532) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3162419) (lf 7453178242589612261398) (lf 3162419) (lf 3162419))) (node (node (lf 160532187643941) (lf 6715317487938654404632) (lf 160532187643941) (lf 160532187643941)) (node (lf 14430101705) (lf 9150666036628746534988) (lf 14430101705) (lf 14430101705)) (node (lf 1639378441600868396) (lf 909801896485994504) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3408241) (lf 909811794909413402) (lf 3408241) (lf 3408241)))) (node (node (node (lf 95118293082253) (lf 963859940924637212) (lf 1062960570519355466) (lf 95118293082253)) (node (lf 11879702695) (lf 7822257242551085383708) (lf 11879702695) (lf 11879702695)) (node (lf 1695887) (lf 1107974028549603342) (lf 1695887) (lf 1695887)) (node (lf 17114751163) (lf 882783596853755918) (lf 17114751163) (lf 17114751163))) (node (node (lf 47832447000599) (lf 954862087988478004) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220062870) (lf 9150503881753393463326) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973286937) (lf 141298250973220) (lf 5973286937) (lf 5973286937)) (node (lf 3277077) (lf 1107967979624251412) (lf 3277077) (lf 3277077))) (node (node (lf 51129237069845) (lf 6420169578360718196752) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341855) (lf 8855355988668131672116) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 7453124191697502322696) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 8707610882799672016918) (lf 3547567) (lf 3547567))) (node (node (lf 3691372583) (lf 6862999526919656341528) (lf 3691372583) (lf 3691372583)) (node (lf 13490495625) (lf 9372081028500401651824) (lf 13490495625) (lf 13490495625)) (node (lf 17047617742) (lf 1107960283043348488) (lf 17047617742) (lf 17047617742)) (node (lf 3424633) (lf 909817289648783396) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p34254 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf040f181e7045e2d4406f8b3f13a1459636086bf044217328add14f0d7e1aec5f286bd17ce18846ad83b7229e0f0435d86c117c21af45f385d904da2d425d9c3cf175f455c0ee4ba7a26a2eea5cdc71f101a1c323f1c6d90fc501e603c800e96eb0f041db8268967f05ec12185d900d2024462e4b23802e003a570c1d905c11d2e36e874a810b02143f0c6c10d7e172a042cb9b0d761afc5d886c1175e1af45d980851742175c3f08ba70c3e356a3f0d169078e1aec3608baf010a2e8424686bd1766175c2a286bf17621ac41de83b70fc2019c21a879d0f3e1b5436c87df1022183c1cf829705361a6459f8b230c422dd44e1c1e305c11f8635d808517421f8401585b707860f0406f916f138529de070800e810b02145cd8d5b0d761afc5d886bd176616cc2d6861f22022e9a507c05f001d02163f0802b17361aec3608baf0d7a2ecc2db85b30b5a17648b68b3f22b6270c507845f00ce021453b8ae109a62e9a570c6bd0d762ecc1a985490d822ebc24a829d03961afc5d886b10786187c27c86690ffa1ffc36a86d70e3e1bd43e5818b018e16740a381a7012644dc5704a0f8d761b045d786bd1766176459f916d0fc200ac35f8bb10d6216cc2d683c3077a0edc1e383d5174e187c27c85410cd21ff436a87b5098e051450780e722c945be35d86c1175e1af45d985d717363174035915314ed45ae032800e8fc345b43f0916b22d145b635d86bf176216cc1e183bd062645cc0a28a0e8fc31aec35f8bb1174e1af45d9861f0fc230da8b0c27103c617323f0c6bb0d7e2ec45d384f90d7a2ecc30f86b10cd21ffc36b86f50d822ebc3f085d71742176459f8b9b0b6e16b48b6916107fe117a8b0c0670102270c0e591608fc32e6c35d86bf17621b045d786bd17661ac4619916d22de1f8436b87ff22e645c45d3861f09f219a28b9c31106262c8c0278a0ea2e32e6c61983ff22d145be35d86c1175e1ac4304516d85360a74591804d138545ae5cd86bb0d822ebc35e8bb307aa2e842eb83ff186545a62d985ad09a5458624a80ca97371aec35f8bb10d821af42d985ad0bda458427c84fd174e44045cd5167853a12543075163869a1a628b0c6c10d7a17b42f786bb0b5a0f0c1db916122c6459653b80850335458e2ea86bb0d7e2ec43608baf0d7a2ecc35885b307860ef42a483530d32457c40583a106220c4c36a8b23141e1f7c0a2860f009e12445cd51618d761afc5d886bd176616cc2d6861f099a2e9a8afc3530a9219a434c87fd22bb2034405515b8b6e0f0c1e0808101bd456635f86c10b99455e39e87878f8a1e1a38ac6dd0e29455662e824d19ed454e2d683c3076e066a8a8c06102f1453e36086bd0bd9453625987af80021ebc3ed86caa29706dc0b851498d821aec2ff5147848242443d65145884e093405f89ac8dc32014370514385a207828a0c6bb0b0616ea89fc2a703c608d252cd13f068e0d0c52c513f94a20d44543513d874a199c8888776a2771aec300513984f6391a89bc3af0b4a06fa89ac16302be003a899c1cf032d44362ce910d098d44c62ce86a9102e1f1a897c1cf02c2065a892c1cf0aa24492896c1cf06b20e041e2512b8712444a847c3b90752423a894c29f04d9449e02e800ea24b15dc2dd41758a1613320b9c175001205ca629cc5118a60f12891c3d50aa6115a890c54b0a9a0f72645cc8b19120f1288fc7750749442688483a4a23b07540eb8234a2370ba4797511980ba021a88bc61d0cad445636e87d2a227081c17b51118dae1ffa887c59d0e3e20343e450f5a1ea0612886c7c9101a1ed23e7c6db0f9e1672885c3a50d5244263b988179032205a883c40f0a651c164038704841b075c10647178ff21c5a882c3351c71440e153835d03c631266258c49078944061ea84c8a1ff07440a185b3078943f60c682d50e421dae400876aa1f718742df50f983c60d7416c50f786ba0a9c1e250f58e4a0e9436d877aa1e71abc30050f1866a4092877c38106791e563ca8704a1db1f6c3a950eb883a1022874c409213f427c11f414383a2050a873c40b21cb1e043d646ef8ff21bba3b6c8190ed9438e239841aa1c31aac32e50df8d5617fa354c6b30d514376406871ea1b71ae430690d9874a1f8c3f287788f6f20643db50d78fba1e8640c87a08f6312c4367c7b10c561b3c3f850d58e9a1f5640287d48e0f1f6c38350d387820edc00d801904e143468668240a19f09ec120475780b642da369c6d30ead43363aa86cd80021b3c36650cb881a427c12046ed900e1bb23d5c6c10d7617fc1d786bd0d760edc3d5833d0d114326851840c8d8f1b1c00047ab88e616b42d285328f2b201c3d547818ff21e523a8c781100a1d7a364c75103ba1b2439c473f8da61cfa863c7350e99431684d87a8a12b000484a81e08dfb201437e50c3856e42e425850c18f8a1ec285fc7db0f5d42f61f985caa17712cc15c90b98f621f143b24d5f9abe12fc6a150b78032003a85ac17d01e542ce0748ca8a16316cc2d6801b09a542be1748ccea15b0bac15c50ab8ebe1cd64028734a1530b1c15b46e5900a1b92853c7db0ec5429620590a380021e543fc86c6a14342741e7509f8eaa1e663e28798a13b1e4484dc8050f0142660ef90978002425639a88050d85424e02d800ea1231fe43a84741900e1d02847c1d7050d4236248829b0c19) (ReplayFast.packedGroup 6 0x2ffc35f8bfd06a6031436a880b0a921ac414b85d50d32187c5f7871f0b6616b488042978e3e0a5c00980c50daa1ed435e86bb0d822ffc2a486d712ca1afc5fe85b70b5a0f041db871308be0f1c1ea8bef0c3e13e426380e7144a013c13681ea8e2706ac38981ab0dae0f041db8a7718b91c4e36b86c10d760f041db806f04da2d7236dc7130db6200c3344a7784da28723d5c06114ed1c7e14b822f17050a5e06286d50e3e1af435d86c117fe15240e386d70d7e2ff42db83c30782037c4ea82970c422e3c5938d1d00d22d740f18b830d761b0406286d522d21eac5f74b278d821aec8b48bef0b6e0f041e186d701be27543ce86bd17fe15242d985ad077a45dc0a284d3144a0f1c1ea81ab00d6123c5938434852f1b0435d80c50daa45a45f7880b0e3e1af45ff83530a921ac434c85d5052e1eac8bb4b27943a305c0f18037164d45de35d86c107860ef42d98145144a03945c785b707821b5c06f89d5179e2e0c8bb81e300d22d7214bc6bb0d8216dc1e083c30dae037c4ea86bd17fe15240e385ad1a3a01ac14b845f07aa2f3c35d86c10b6e0f041e186d701be27542d983bd028a307c01c8a24a2d31aec36085b707820f0c36b80df13aa202c3da871f0d7a2ffc1a98549038e1afc5fe86b10b5a187c27c86990baa45a468e84c700d60f1c22f8296a2d31b0435d85b307860ef40739168a2ef1aec36085b707820f0c36b80df13aa16cc1de8c17007245a60a28a248f571aec36085b707820f0c36b80df13aa031436a871f0d7a2ffc1a98549038e45a41ea81ab00d6062c0a387aa818b1aec36080c50eeb2e3c1de83b705b503163ba872b0e1a1af435d86c117fe0d4c0e386d70d7e2ff435885b707860f041869177144a45e42c684f309fa2fd45e790b3022a045c58e808506ee0e940da809301b6275406286c10d7616cc1de83970532030459381b5009e2c7408a8142818b1aec36086bf17fa45e427e8bcf09e62fd42c6870d22ee289418687750e561af45ff8353038e1b5c3588c45022a045c58e808506ee0e940da8299018a2c9c0278c16a2f31aec36086bf17fa0c3435e8bff0c421ff43588668a2ef0c340e3850101ca04e28bac1c90a92039468e51738b5a0f0c1db81968e8f1f943a3517182360f925f0c1c917c145be0709126967f0e9409d87770e1f200438746d78d761b0436b8a250d7a1aec3608bff0d7e2ff42d985ad077a0edc16d84cd167d45b63bb83a482b316b41e183b702b2065a8b1c6650a920d4c3fe86d510161a5259fcbef167e2e3a89dc47f0bfd44de360913aa1fb072409e80cb17971c3c40086f48daf42cc36b80e10f551b5e87e80670d821aec4b283c3076e0ebc007805b00ba1b5c89b8aa9163a458c5e586bd0d761b045ff83530a92071c358818b0e4a1b6c40986949797052419e8bcaa2c71aec36086bd17fe1afc5fe83bd076e456e31082db171d43f62d983c3077a00440a246d78b5a0f0c1db86d6a1670f0c1de85b3028142be0e3814b0ad2443c0c54d4b900634b63e887129a3b0d4c0c64cc78c42458a650c59d018e1b643e64c3397ce1f1a606c59d0def1c3c40087ca8db31b6437b4be790321ca25f0c13d173606323fac8070fe92f7625790b905692e9e35f86bb09d2195a50ec6c10d7a1aec50e8ba717fd07b60ea81ec9777350c2128d4a974f176c5b14a1d8d821aec50e4b838d821afc2e94b519a6242bc68e4a1d8bae17745ae41ab8356453c35d86c117c21af45f38a1d0bb22dd45a84b3f8c4242ca580c621152b33fc69682c5195128768a78d29035633dc35d89d117060b1465049d1877a0edc16b47ff87fe0f623b4c3d30eb7455c0ef47598dba1bea169c62101ca32a214bc3c103561aec8a786bd17ce1b045f083b704e22d442ec91548357456435f86c10b962cfc03381d90d761af45f386c117c20a5c015804d13a2072c14e849501961bcc36a875b03562e0c0f18b510bb20d4412b41ab8d760a5c0278a1d009a274435f8be50d7a2f9c31081aa852f1aec35f8be50d7a2f9c1de83b7052e188416d8b82852f2cfc00b806703b21afc35d8be50d7a2f9c2db85b307860f041de82d313a2037402d8297152a023c2a4835303c62e0c186875901ca456a3acc1c721f90a5e2db83c1078603740498b3f00ce07648a786bb0d7a2f9c3608be10d6216cc2d683bd076e01fc5a882970bb20d446068c3304ae1d643ae86df0db21ca440881451942065c34c8a1d0256051c2c58cc7035e06dc58042d3967e005c2d683c3076e02f416981e30122022c36bc05d032d0b4e35d85b307860ef45c1915b03571afc35d8be5061a1af45f3834d0d822f8414e81cb167e005c0ec89450d6216b41e183bd076e0ebc28081ab01ca2a540cb805d22da1b543b4880b05a62e9c1d287770dae1ffc332862d226a003c5dd80e105660bec0424ba78d761af45f386b1174e2c040ae8bdd0a761a525d3c6bb128a0dc45d3516d8d7e1aec5f2830d0d7a2f9c1a686c117c20a740e589450d621dd41d29135001e2eec0ac8371160106ae35f86bb17ca140418686bd17ce0d343608be1092a0a740e58b3f00ce076435885a507860ebc16a87690daa1bcc3868775018e04e41d2809301ea06ac0e08b00967f1aec35f86c10b5a0f0c1db819b152a2cfc2e6515b828a287259fc6bb22b62e0c8a786bd17ce1b045f085b70786)) (q (ReplayFast.packedGroup 6 0x1b8a3e5c8050fd516763e9859c8f931f342ce47c78f9616723bdc7c90b391de63e3859c874b1dec1d246c38ef20e92000c6c300011b463688000835f07140d741b1838a06c20d9c1c5036506b60e281ac8193072c06441b5838a06d2307c4910c1d289e2c08a26888300642204bf180360f6a263c34d098d1dd60e587748df714f437d4bef8d72459a5f4c31d227d2f4624f9122979f0c7487c40df83a6037a06cc1d301b103760e980dc81b7074c06d4195839e06520ccc1cf033107060e681c0837b07340de4bcd8d7242320a2c1d1028904fe0e8813e828307440a0420983ae082234fc6bd0d3d082e0eb820a8ce31afc33841eb83aa07aa0f4c1d503d107be0ea81ee837f07340df4a7783a629da08bc1d1022d1dde10b83a50eee1d16400874497930ae43b1823e975f181c23086028efb0e942ce91150ef91dce25a84ae8edb0e9419b876d0ee52e6e3b983a497270e943bf877c971f0ae41208763a1da1d8a5c1c1b701692d8e23f83e496bb016c066808a96a31a2434785df0c0e1802594c0e1036e4542593c47f139701844e54b1f85c60ae2365c6cb00012c7605f80a68d8b1b1400043c3878616dc1e080dd0022036a3fdc7db0ff52c5e20e85ec95572aac65b8b5105da342257ac0e1036e049a555cb5105d60bbc65d49cb836e02ea4ddc9bb139602844cb4aa98136027455f4aa7838e039c187813c951300e414a806921f9183e35c829b0c1d29de25482b101b9291e24f854d0b75183635c860c944f074408a81c0944b1af419086708337073c0cd4a1d86a61a5a0b0cbe70e15045e08b831902c1275e282857d093216ea3ffc3c9091610d2394c1c5090602842ce8c3303691bee0e38345029a062237bc1c7069e01a40c644c78d6a15043128698832f0c4c280859d0dee04e20b0c5090281056652386fb098e016c04986bd0d7625a404283c30b5a0edc3ff802b019a003c4eb8a2503960a7424a80c915561bc40cb913502b2058440c8147179a2c7c5fd872906e215a40d947ff877a0edc35d86bd0b6628742d684d317e21afc60087ff0d761af41e183bd0b6605145138a1d0b5a134c5f886fb12d20edc61b8ca901ce04ac5558ccb22de065a37dca1d0022005c37d4a478d7a1aec8a98aab144b287435e86bb0b6616b41de83b709a62fc452380eb1449287650e8a478d7a1aec35f8c01077a0edc6548a77148d28763f083ff143929de2d985ad0999202e36086bf21791e3e5d783d0898f131c3f083fd07e61bee35e86bb078616cc2d683bd076e0b840a2880b09a62e4c5138ca901d22fc2188c3110431131e35e86bb0d7e1b041e185b70782131c4eb80dd07fa172a263c4c707fa131c00980bd045e0152263c6bd0d761afc60085b30b5a0ef41db84c700ce1bec5e8878f19520fcc2698a4797e21ffe3118a248f1f1af435d80670df628745e846fb8d761af41e183bd0b66051451386bf1802021401c86fb186e1ffc60f44c78d761af41e183bd0b66051451381d90b5a0edc0cd878f1556039c0728bf11726134c263806916c6078c8ac44c7878e1af435d86bf180202141de83af182e1bec01b8bd116520f5488184c6944b0b6c5c9478f9882307c05f8c668883110402f80888df7140424a829d039600e406583ed0df61dfc3c74a1d8d7a1aec1e185b30b5a0ef41db8145144e05d416d8bf101d22e4a4eac0e70a862f823ffc6bd0d7616cc2d683c7098a1ffa405c6bd0d761afc60085b30b5a0ef41db82e109a62e4c3118bf08fff134c5f847b58fce1be63e886f88eeb0a7424a80c68e67152468e86df0d31131e36086bd098e06aa392c1d70b7d1c7e00a87fe8db7072418985010db604e2389c54906a61a640c486df90261b763e887248beb17d45538a89029e291a2fac5f515ea052c5e446d787aa117a36ac6dd0e6517d60a68149162d0fd601c8652852f0fcc1ed40858d821aec2d683c3076e1b5c042819b155103161fa8052810b1b5c35d86c10b6e0f0c1e083bd076e0ebc06280f5010a037c87f89d5144a0a5c0d5806b182e04ac62044c78bea287462e42978d761afc3608bfd07820ebc1db83bd018a03d404290ff144a16dc1e186d701be275414b86bd17fe131c30f862117de2e3c8918bcf170600e460b806913862d72263c5b70dae0a5c2d6845b0baa1aec35f86c117fa0f041d783b7077a031407a808521fe289418985010d7a2ffc358915e810b1af435d86c117fe15241a9802b010a131c51286bf17fa1404189865301ca1dd2329c1c70ca5021606280f50d821aec2d983c3077a051c0424653827a2e6c0c44297852e1b0435d86530a622fe2329c6c10d76194c06280f50b4a15945f483af078615a458e84750381194e14b814708061af435d86c117fe0d4c2a486bf17fa1ac41de83b70a4a1ef436f880922b61a52263c0c501ea42ca14bc6bb0d82031407a83c30b660ef4042c08502822892042c6bb0d820ebc2d280c501ea0f0c0de8b1d12ca16cc07d80f917ea021427586530b7d031635e86bb0d822ffc2a486bf17fa1ac41de83b7018a1b544058297098e175466382e1171d131e14b86d70d821aec1e083bd076e0ebc1388b5d098e1c4c1278c488e27131c35d86c10dae0edc1e0829704e2094c5ae44c78d761b0414b80c50daa202c35e8bff0a921afc5fe86b1198e27445c74297852e453c36086bb0d7a) (ReplayFast.packedGroup 6 0x46ee00a83da8597170416551998e620e928cbc6ad09d5339e888881c934f1e943e4473787e60f8a165c9a70596339c672873704a638dc8cc83e107c611b423d9197237300641ed83d90a06154c2dd519987e6465e7f8842521da3c4a39bc9a7059618b439b8ff1084a44fc3c1915f07c20f8c23084090f221f542f086070b9e172c192918b8a0e19c28c0c5170965457e1f391888e6f269c16583f307c211847f78ff923021fc478984c3222a0b2425dc6370c510b2e12782cb0e6e0f84230915f084a12ec874515f849e40dc8af8f248e6f093c1f383fd1676409481b8dd1058e0784846873d0e720bb486086cd21223de440c84b3003e08fc7dd85171d760cac59442cb849e0fcc1f0917908c211fc8c0873d0eaa078411e823f05960acc39b51818f324304892c409083a1dcc1eb4737865611fc1f9824f04e644940f087370e7a1ce43fa87990f9a275435085f70c82197c2e55125a24a0b2e1a0836f1a0e341475c902d066e09dc165876f223d44968958f5b858e3cb25e6cfbb0eaa2d8686088188977093c212913f08122cec39c87830f2207840ee83d30faa0d0425f84bb0bc2178c5e68b3d8d2a45743ef49a789b218b431f86350c76269a59dc425079e44fc3c149fba13a10224d3c4d507ca11fc1f183f307fa0fe41fb83e70baa3d6c12789fb134e1d543a987870f32429c8c09025206e26de16382b4934f08fc11e8273134e26dc30086190b862d8413483a707620be24dbc6af0bee0be418d89b6934f09cc4d38bb11673170c30049a786de17dc3398b3b07720ec418080dd04d22ce459e89a705220d1c8cc4b3b8ce2173459d82a7046900760bb800f032200727adcdbf1fe23aa400f918916b7426c00049fb89aa0f9423d846107c60fcc1fc83f713f61d543a987870f32429c20684092302145c290842b204a391c7bc8fbb05720174070832b16b527ee12784d507ca11fc23d83e30baa08fc4fd8f5b0b7e0034892918b074e0eac357826911c1462e0df82f9226b0c640905125801a0f9423f847b1242462c0934f5b9eee0cd47ad49fb849e08fc195847b07f20fdc2ea85bf001600345ad852b13f6238489a868693f71aec4fd4b5b8d1a1a2c0bb86bb039e15742dd49fb8a5644948a081cd02dd26de1b782f907720ec41808315063203741348b3513f626dc5ad834103920a3c8cb51b7849e07828dac27b047946ce00d90c10f32148420584b1083a12d41ee51b185da0ad28d7c20f041546b600f86d0a35704ac010810d0e0e1b2a8d4c2ed2229469e00f86cca34b1b343b282b4a3471b443cd8408a343429c619519f8fc618328cdc3392335467616482b4a3370cec1e251998396465e24a90daa32b19cc2df51938d5a17fa8c8c32b047d1ff63fe915d0d29086e13f821b0411463e3e5875ea31b113c1ee518b8d5e06fa8c4c425079d461e05f8074a30b109426083d2a3070b8c1065181884a0f4c255840aa2ff20648bec40d22f7135423083e4a2f314841f083e308c2135420690e5103145de127842b227e45da5fdc52117f545de39c81e0a2d31eb43d490910e6a319a8b3c3e10f5a11843c0840ca2c70084366515f8986450c257915ba1821cf28acc2850411454e2128d09227e11843c183e107ce0f3a8a8c47f07c144fe84887810f9a2ebe11e84090bc209cc5d7513586ca1a7a895c2c52119448e12990b6a22b130c1648bdca2270b8c87bc20d041609cc10790f6a20709cc11e50ff8a42206419a87ad21764244171824104e6083287cc3e708c20f8287bc6c9047943d611e85e104e6181c30150ed89822fe23fdc6030bfe09cc350823d0c821fec3a950b7803e02fc36386e700e942ce36690af8e7a1d546334b518f261e443cb879b0fea1f5485f86d30c8212cc11e86a10a2e09cc5a850ab858e423615a8d1da1560782684c24f084a331e2048cb78f221e6c39a86d318cf0774624c23d1883083c1398208986f017485b4c33866a0adc11f82bb048607ba60fc4bf095d1ca61bd8728982f272c594827306560902600c41d085610947238bff80360f7250ec1d514392ff600d81ee97f7439c40c4bf9895e2fd686283d2954f10ac2044a898a420cd420682b90ece1e6a50ec01722dd27565a886050a2e118420648198a4212ca406c7990819201e30587e30f9120160e390f49003124c54447ff8d6a458a0cbc1c9032d1cce0e387328ff314f485747ef862e44aa3f5c4fb13a91c4e0e387128fcb13ec55346db8d6e1b6a3edc53f0ffd1f5e35a8a1c8fa31adc66347c5838e34723c6c31d21ed1dfe18b91128cd31adc33446678d6e199a0c5c1c7031506260e38188830b071c0c24187838e061a0c6c1c703191a9e35986a68d471acc35146a58d661a92332c6b70cc91a4e35a86928197072c06540c78396031a304c6b90c1104f60e4813c826f072409b4139839204e209ac1c9026904ee0e4813a8d2b1ad434a46998d6a1a6234bc6b50d2d182e35c860a8e4f1dfc39347718fa21e32398c7d10e611b463b886d08ecf1dc43b347098ee21c22381c7710e051bae3b886ea8e371f1438d47018f8a1c02374c7c50dd11e963f287a48f3f1f943cf475d8fca1d723dcc8010f711e2e400878a8f7f20343df479d901a1e723b7c80d0edd1ef640c87bc8fa71f6c3f747198fb61c6237fc7db0dfd1f363fc87d68dcf1fe437346e3900e))) (q (q (ReplayFast.packedGroup 6 0x3c04986030c0a171c30c8a770d5a1abc0f681eb06ba09b403d805d037e26ea878c09304e607542128c01002e003c2df805d0cfb3eec290917921e210341fe8461013a180c3028a770cfa19fc4e351f38f221e5c3cd86e521361f5485390bf23e6025e8fd80170da247fc04b920384a601d28fdc1d5001e1b4c901902523f640b2901cc3323fa01748ff82530bc242dc30392011ba2376425f91e4a40308bc1fe85cea3ff393c8fd8e46a3fb3eec7e191fb897e47e61e591f7895e47d61f384d507c547ce3cd86d30f2e429c0ea84251802005c007805d1f7630cc81251f1803a47b48f7c01d0036170440591bf0e6e33d41f984d50afa1e5c5f883d9217e12d42818553092e12bc68985baa3db088410451c1a3821e6a58fcb1f041947ae17691aaa3d30cd45c751bb87fe46ea8f3c40b0f22426c1e951e5884a0f4a8e6c02121f31b1c32f878121f146e63a882b6a2bf0ae4663d0a70d950246048800301190fbe23683ee8fef0cd415c45d38bf6174a2f1c31b0ce10b2e23683f707c1089e17682b8803b0b2c00e8cc7003a089c80584252036178c1298e3f0fee102423083e107fa457c6e3909b22a60a14758801f0001454e10485c70c051fde3c887812136454c1428eb122be46e43fb8dc6a3730f8c11480110416045c02b51538f22426c3c082090452371c8c483e707c211fc75887f7803e1b1a2f1c425227e1e0c3fb85e308123456230915f07c1178e21287910f361f5436985e30bc208f430382730c02083435082e323120f4c1f3861f07c613543204227803a089a67ac3f31a2a0f82113ccf319ea18b439b83f307c21184236847b237238fc129842b08121e443ea85e10c0e173c2e582272315331e66391cd049e454c12790f705c642ac82651cd998e093c8a99070998f473412783f307c21184663824f083a10ac1ec801921ee395c17190aaa3bf0f848ef83e2a39b35546a9873707e613541f0846d08f646e4735842b23990bfe11f8763056d0bf617f83a905f9478e19a90ac975f094c2158bae85971704165801d1fe934465ad83d28923009436842cb803a0b2c2e0842523c2093c11e823f084a34442488b3b0f2243e28f0c75523af1e1c3cc83cf21f343e4204517785d6368a875c5cf0b960c943384773846619c2165c2cb003a1dca68bc0250d99345623090eb07b11dce3b987550f3217048198d131a2e0fcc1f084610afa11b420491b90856392a65bc01907b11dce127823f047a0dbc2e090331a22344c68b8d1507e60f84814857d08da11fc19691b91d7e392c13b842b22ee44fc15e8739216e1ddc0ee42cb849e00741f283e30e6e0ff423f82cb0eaa170475d91a71ba10b2e11e847f206609ec76a401d8ee6007465b82cb21da2c9c8eac4bf1e3d460684d83ce96a312fc593c4af0f5a1ea43c0909b081243e41e54793a1ce12ca32fcb5b079d0b2e32f87730f263dac165801d196e2fec7d6862d201e2c9c71d825316a244fc23083e107fa370c8b4c0210d8d1e4e32f87730596007465b8bfb1f5a18b48078b271c76094c89f87ad0966145c5a8846107c21e4c1fe8ead216e370a5a8d13f0f5a12bc20490e90f221e6c19587d50da6178c11e861f04e6460c5a84d09844e0bc41054cb785961dcc32f8425085638ec00e862d201e2c9c7d690ff1ff92c9e78b84c3095e1ecc85f8b271ed62cf46e1801123a92cf601086ca964f075c8b780110da2370c00f8ead050a2c9a00ec01d0cbe1dcc26a83e508c210243cd879121360f8c1fe83e707ca11fc1e78ead235a370a00ec2cb0ee6197c21284d507c60f9424c846109b23dac6768ceb085638ec111847b07fa0fe42dd8ffd003a3eb431f8a88803b075c02e80e10a56475c00e82f123351e4e03080e1182e06dc0b8875502f61ba403b465f8ee6197c12983f30e6e0f8426a8461167a10243cb90bf07e60f842be84d5101611b43c984af096a130c1ed80191c351e4e67d91b91c85197e8e482cb0ee60fcc1f08461167a102487487930f221e5c3cd832b0fea1f5485f86d3047a09cc10682e30bc2178c303868f0b96197c32086a123021a2259ec3f3083a10ac38f83d907ae11fc00c84b51c1235943fdc4af003e1eba111c27f044608223b9c2cb0ee634241279169196e102c28c824f196e102423090f705c644fc39c81dd03c2083c1048273047a1d343ea85e10bc6181c14d8487069a1fec30686211679477e23d84eaa2d3109416587731a12093c8b484af21ee0b8c8ef84c3225641428efcf4321563cc28eec171039e06442dd51db9fb2130c78351d9898612ba8ebc20b0246089c0a251d584520ff41f083e300ae11ec28484eaa3a743942064d0989aa093c1f284611a1218fc26c84d50c5a0f941f1847f07fa0fe48e98ef522563e128e9d1d30412082c2fd82f10ce217328e9c20f03ba1cf439d86cd214e474c6ee801f1d8d474e15a912b23a30b1c7a1477385961dcc8e491cca39f0bb44db51cd849e44fc39c81dd196e083c20482090416118413982e3047a1d343ea85e10c0e1fec32f85cc8ee70b2c8e4841d0ee5472e3d784ae8ee7093c1f983d722d21dca8e4c4d50e6d471e1e78075238b1bac3c4449186de1cd484d87d503c207741e785e106820c24146849121b5470e1f283e3214311841f390a108114706369823c87df0fbc1f051bf87e60f828dec21503b9) (ReplayFast.packedGroup 6 0x448e0278323028943ce1f385ce9c1b0e2467ac31905f1337605d80b50546037a62cc2732305300611091ed041607b418a8be987120bea5f2c78108112f361f383e29763457488f4ba185c6082a5b8d0cd047d2dbe110820a96d309cc1718b8e96cf0e1419e46a183aa16fa0a9c6cb0e32054a0c7c35d053e0f1204bc5c1031e025c67a801d03aa1a84110822f206637542128b6723c2094c1208e4b2052005c19a8fbf239a482a350c01d16d247b410582850d42004c00b8b6f047a094c6b68e5f1c2210945b24b6f8eaa1ba490f8e5f1bd63b542158b6b817e480a5b4d03323422d9e21291e104792d9600f90f896c3316462b83c496a3337466d83c4964f11a486b860c93ab0a0c87947ada41a08f233ed0cd047908ae25f862a831f170400e809719ea063c1158003000a005c009801d0baa100c16584590f5a19f4110828504161fb44ea8b2723c243b411e82531c3d2c9e3f68ec71ca6448c6ee47ed8856109472947ad8baa100c16584590fda0884142820b05c62d444ea87ad23c22c9c876823d097e094c71447ad8f26145c5c7833506562d84129823d227e1d543b087ad0dd20ad4257807702f603ac0bb8f0696c3398488a8e2093ab18b426a86350c760f941f185fd07f227525a8c42b084a38347308e211ad60b2400f91a48fdb2d445b0919716c240dc7238f2504a6445426182c9227e18dc3f6862896c310ac2128e4696a3175420182cb08b218b426a863f0c6a18ec1f283e30bfa0fe42678c01174227562f18be484570074115867d0feb088410586a183da07ac18a835d05b519f6812902d084a12fc320d2050f061e04204846123f60f92115c22b0442082c1719214845708ac3208425232d190611581d50baa19f41178dd10c82094c21590b717f644fc3638ebb1f7600843d58f788c8340dc0ea8e470d42483c8b7864116a11a8688a8f248cfb07540f681eb242a0d74121920f225208f48b78bcc8c832d847dd422b89aa18fc31a863b07ca0f8c90a847f0bfa1724115828707122ec20c7ccf5003a063c00b8013003a47b404b85d508060b2c33e84590c821a8411e82531c9e275472346a18eaa430436684af003e12d46e88c0123c119068f6862d09aa18fc31a83e307f2133c6008b670bc62dc20c7ccf5031d08b6000909b23c9063e00e91ed012e19f4049818f204a40b421284bf240a1e0c3c0913f23e210220c7c01d059647b43168b69243a08bc116822b01ba190431b82ed0fea0aec5f486a100ce063c5a88787218220648fe4b518eaa1d9461991a91f8627562128b508d431754201845913aa1e1c86084af096a30043508253165527563aa87f1047a094c7278e47097e18a23fac1ef048608f43aa87872182206425784b5243647f40ea85d5080645bc5b7845918020d5c5b282b316d5190600e8b8f066a1904121825303de0aec15a87650f0e430425784b50d4247f40c7d119031e0b6a350cc0123fd19065c7832b047a1d3c3aa874d0ea61fd43cc90c10faa429c25789d5056a1a843208623206e487e21291e0a43b18b40f681eb242a090c1ae863705da08f43aa87872182206425784b524362dbc8fecfbb084a47f290dcf79243312fc7c04b6f83aa1754201916f08b209b46008b6f07722dc4270867096d347b431684d50c7e18d41f19215045a171c2e4860116d2485e35782f8a42b07b40f582bb048647be15a8763047933d600e8097003647bc11081eb048608f43aa879919e9484e2878140a4234444334520fa04a0bb47bc520d848607aa905ce4b22de3df28f8c4610486180c1f085c703d547ae01186d0a353075481b8e47204a005c6198fbb00ba46a40075109a2121a9a8d9c781081546c630182b1016d2d6e5ad9184a1eb13648f54bafa3662cee3aa87651865025e139801d012e47b433ec5c1003a47bc33e90331d7e11fc59d467da3de00742e0862d0cfa2ebc87a8425081211841f284d5232f43b489c8b26a1eb002475d847f01760f841f281190b02305e1fc84ea8cfb19f487a84090816118428b852107c20f941fc919707ca135433e90ed07c20fe430286ad09d6478473d8c171e05465e75d8fbb0c0a272c8cb50f58cfa1e4484d91b10f361b4c3c887d51d7611fc1f083e50c0a43d41fc84d50d5a094c2758bfb1c8e28747dd467d83aa10ac2128e471d76027e00b9092812f09cc00e91ed04e647c42e0801d012e19f481984252086027c3c8909b1e52482626291e48cfb00745d7867d084a027e2048461013e0f84903c3e70cbd19f604985c104e607542df9037204a19f48d4c0e11e4a3de426c91a8975f170400e879121362ebc21291b1a40a130489cc4bf1e592ebe3cb90a7000a170481b9025175e3eec0708f251ef20b248d8409784e6025c8198425205244e4204846116770f8430183e70b8e2cec8d0c24304a607ac00b8e4aa27307543c891391c96005c0078baf00ba3efa89cc7d50dca094c2f080750c0e02fc9008dd4975f1e6c36991a10f2d025e5d784b52272025c204846107c20fe42674097975e12d489c87910f2e1e6c372909b0faa429c85f8096a40b0f2c1f383e323f71354593513983aa10ac2129139002e003c02e90251f76148425891f38f5a1ecc84890f18ece30ca5d7c2730baa47cc878840908c2027c04e83e107ce0ff48fd80170cbe000436691390faa1d545d751fb83aa)) (q (ReplayFast.packedGroup 6 0xde440d89e5141a288c07c8b0e93cb28f407c89e4941b0d4c2a4818b0e3a205c352481b86f215ac08280ff0d5227d44ec881b06a6152491149df952a019c0af808d19ee1af45a7856b13be2dd456f80fb1419277e51880fb13bd2dd61a9854903161c7440b86a2969f2eb45398a0b222a2e1a5a3c2e309aa4452599c8170d4d2ae65488afd02922ee254ac3c1076e44dc136815f0b6e16b422d808d077a2ae454a8c4b165f0b6c0f74ab9a26e16dc2d6845b19e22f8c1ee817507b12a562d983bd01ea050435e85ad0b4a0edc52a8b4f156a27e4189850101f62d1c275862d0ffe187c31084cd05b62cc2537c63b19e210ac534c0971a8e318a50dccf10c76025c6ac4a0194562ae40a68ab282cb1af435d85ad0b4a0edc1d78163867a14cc344415f8b5a16940af816302ca14ca0b1c6bd0d761a240b1917282bf1af435d8a010d12285c0af800e942f1af435d8a098b7a1a120afc5ad076e057c8994a018b5a0edc4f4912f001d27a635e86bb076e0ebc2de868702ce0cf248dc253156a26b43d0c09b01324702046c0f50d7a1aec2d283af037a246c405808c83cf16f4342816d0d0d05a60668052811b1e8404680f50b4a0ebc0de81c100c244dc2db85ad08aa079c0b491370d7a003c5ba81d511be023c62541e78b660ef407a81410b6e16b489b8455011a1b0435f86bd13d2286c5008a0903ce2e02504c6bd0b6616b40728ca909a6188c5ec4a018d7a0f041de83b7075e280464589d1170232441638ca894031af41de83b701ca0b5c5c049e98b660ef407a81410c7633c435e83b7084a2f8c64b8017002233b4616812b1a420b6c1628a088f43023407a85a5075e06f40e080610c7633c489b86bd0b6e16cc2d683bd110e202c22a8a93084a2f8c0b4800f0282325c00889e9025630b2046c08d06a61e82046c08d0f4303d42d283af037a1af435d87a11237056c0ae86888f4303d42d283af0382356c0de806105a6001c5009137077a0edc3d0861f1aaa3504869801900362a5463047a199e21e84580891a940344dc2db85ad08b61d5c22a491b8c7633c436083bd076e1e841708a6f0bae29a23d0c017003642c45f18a8e85a718ec36086bf0d760ef41d7800f16ea075c2de82f70cb22aac46685d91235023607a85b3077a05042a480f50b4a0ebc0de81470c7633c489b86c10d7e16dc2d683c1076e023422d82d30c3e1a5440986dd0312062c07380eb0856285c50085d922c227e2169c0f50b4a0ebc0de81c1011a44dc2db85ad08b633c42d987a116662cbc00d8be309a62df41698a14965f07545974b338f421b0435f81e703aa03d42d283af037a0704597c06102d2003a0f3c1e70b991e8607a85a5075e06f404691370b6e16b422d8549028e18ec1e083bd076e09c43d0869510261b740c58a9585ae33c431d842b19fe095454a8b2e8f431b041de83b70c420b843d08b330bba2dfa3d0c5d70bb22cba046c54902f603d42d283af037a051c67b806703161c7439186dd0f421b6440986950c3e188407a85a5075e06f40e080610c7644dc36085b70b5a0ef41db8d4f011a115400c8087015a0f841ea82db18a62e22046c0930d8216cc2d683bd076e023c0468019002e02b426982e1170a2e242b7848708d1353e07a85a5075e06f40e080610c761b042d985ad077a0edc6a78d5b16ea006400b84d305c22df42eb8b8896eb44dc5ba800e9ab703d42d283af02d706f40b4c6bd0d7605ac0b486889a9f019c04986c10b6616b41de83b70102353c16d84cd0eea2e225bac1d516e9353e2d985ad077a0edc16d84cd137d34ee0c587751a531b643914cf78b6e16b489b863b03562e464058454970f0c4c28087fe8c7744dc31d8d4e963f09cc58f463b8c7644dc9198cf70d821afc2d985ad077a0edc8a48d291ab60b6416385cb10160f7c69d84c9097e2e1a31dd137246633dc6a38d5d0d7e1aec1de83b71ab634a416c82c70c7618d45c85233a2ca44ea0d5c08503552f962308be4a43f1034230921f07c948c613991c099e31b0435d8cf10c01351e30e922499e344dc6a3913b0d821afc2e69165040e33c412790f6970701845c1522f89d20be262ecbc702922a92629c5d916612f8e1e083bd076e0ebc5f1842b18a610945f1d1371a76109c62e4b5d80222d725a6c6bf0d7a2f8c2ec8b4ca45b1484258522b897e0f4284fd0a705691f3684f840a82b31f342f04085810a175c0ac522995d62b6407f89eca44f09a404346918d221df2912c7252275455630e84ea98974554127825318954876009921ca44743740c5522183621b542ce521f89aa12ca90ad2150bdd487610f81eaa26f44dc1f387e0a26f202c89b521b85a2077a8a7c7b323b144de8a7841d0d7e1b042e691372276081c8b286bd243633b490e90f6a4371b0435e921b243b090c2f7521ba26e09cc11e8d39879e327e84d874c990335546a08c9f1a72130c64b4c3998c6320485b8c38a42b107412191c1a382102289dd1370d821aec1e083af22760a1a907c41d07ad48360eb90faa4171b0435d84730bfd4816121823ca3ff109c87646c98d9208fa1e1c5b70782036c1e19126808f011c06f51fda2ba1dea8fdc7e30e45203640687549aab327c6aa84c11951327e25f84c5193d47c6126873503b946a610f8208a3434244120519780be111c20b518380360f6289fc38d037d) (q (ReplayFast.packedGroup 6 0x82c02b85d106321af28cdc3bf076a073c0e99226a31b0f841f2918587ce13546085183a3063c7c260900e93f710944fd9184a30712fc2618f16a2e70ff48bc5165849a07728b0c11d0b0206f28a5c2a901bd4526127823ea2770f8c24c83e4a18f431c0f0513786ca0a7c13351318c3a1a32897c25308561f32896c6cb0dfe429c079814d056d439613588d0a1a70014001914a8f1b1e3407750b1803246326afc4c10961357612690b503c21bfc39d4d5b8022424a6acc3f30b9d355611085ce9a9f074c0e783b50b7216bc1df84550122350c1344d47800a02226a1c1d3039e005c0444a4f839e07444fb80e7149d35061dd81cd075a074408f922f024134c619582b69a4300440294d1d89b242ea67fc4d5024133de174911499e316d42d784cd07ad33b60e981cd0169333e0e981cd08ea02d2665c5c11a25330e10a8bb29977347415b4cb787760ed41df83ad16c213046284caf839a074402e8121196132a610785d0992f1c3c8b64c918ae60dfc0d94c8b86a61a52642d09b0e6a0f4407481de811b039c072808c990302cc61d4bad8dc61b12112c225175a016218ac31d062a082a019c7010f0e1b34078803307a131ae00b826303dd318e2a585750a652ca603081b7165203840b78551033531861fe83e084df173419082da84d709ac1d9826e98a7109c8e34c4b80ae014428284a7075d311614e84950c192f2e189850102762f2c0644c39883e108c3e34c2d8b0e0702285c50b0a060f8a12dc26104b60b7a12cc25904be0b7a608c4af17ef43141e84bf380c611e420b4be385e608325efc12b01d92f6e10f801323da07b490e8bbb84160e2418a8084975b0c641054ba78722161c0df4b9d84420c6c1054b918d3e1a22580c3e107ca15d45804b898b0244fa5c3c55b03352e1638180f29703004c10f8b4e96ff0a141064b758aa60eba5a7c1eb06ba07b222ec4e90245116622e85ab08b12d36024814496970c8c08f4b0f82560112580c50507852bfe20690e509652b7e1ac816722652aae1fe8dc0952b16040e04a6f88c202f405b4a69854e0d5c16f4a53898a0f42523c2210ba128c66598c211447074c0e88013043e014250cca1907a5286e20e83d2943343142584a1783a607340594a0d883a022232bc6ab0cad27a609482e302452796212840893bf17fc057860093af018c20c46478bc6191c2df49d18c9a178a4d5c36d0606447a4c2c5491237457434b481b8a9201bc2ee880b83161b7c34b4113822605023f0c0b9016e160408e838b00c206f23c6c02d00e51d6e28a832702891b06360806b00de26aa360ca5300da261235fc2b101bd1af628a81408d77051438f84ce8d6313a41f246a38e621f3c06181b28c77114465b45bb8c2216dc1c785fe8b6f184430145b3811e022415480dc8b5b114c0c7c6110be10216042818e8b4b02148ee43c5810a466a1e1c085148d0f0604289d6877b02143c643b7810a44b21d7c0850b750b7e04283c485bb0b7c1d882dc810b482c04242d398ba2c520d5c14b150d059686087f082c71d9c15b408d8eb60f42042c085011a44dc2db85ad08b6006422a408d810a023400c85b30b5a132c00b863b19e21b0435e89d11902058c2128c971a8234841648b890bae2e320b1c6bf0d7a2f645eb8b0116f90236537863b011a094c67886c10d76452430084612461023631d8a6919e1021631d8cf1226e0f041db808502c602340ea800b0b7a285c1348ba713d2023c62588d108560b4a046c08d001e06ac0308164835718ec0b1808519e244dc36086bb07820edc8a4860102ca351c89d916f04da06ac169842b04a62d2a169ccf10c76025c63141ab8fc20f7c53783c1076e44dc136863b02c606ac36086bf169a17341fe9165040e312c40d8c3882d7094c11e4163811a16dc2d6913708aa116c91285bd1015021604689df05a60594042863b19e244dc2db85ad0b4a0f041db83af00ba018422d8c4504da07041e18c6b0856246a0afc4cd07b90236046808519760214678863b0d7e1aec6618c85012e333c30e8659077a0b8c26a91151995023635e86bb0b5a16941db83af01c2058a042c08d02be1afc35e80f5010a05ac5fb415f810a18ec0af808d01ea1b0435f85d717e605ae0b59224885315cc1bf9130810b18ec042809719e110861bf86a6810b135404284d7077a3562042c4d513ca18ec0af80850ad633c421484210d621f3c41086a293cb0ef4608415fa26e16dc2d68b9102bd0ef635f86bb222d05ae2d985a522a9057e8a486bf011a03d42d983bd13ca1c7c0a18a1902be460c31d86c117be2d341e083b7226e09b40ea85a5075e202c1ef8bdb01f605ac57f49e593ca33c431d80971a8e350a4f2c0f50b6616944f283e31a8e13aa4f2c3e719e20f3c3c18781081211848a44109967a1c1c084415fa26e16dc2d68b9102bd277e005800d05a5202e61b816482bf023431d91370d821afc1e083b717be09a45a6408d811a057c00390fa811b202c1d783bd01ea0bec0468cf70c7644dc2db85ad08aa277c3178bba93bf16b42d984c901ea1694275881b1ab2357c57d8bd3020a2e7240dc6310c662e7a169c6bf0d7a1aec1de83af05a6003c0eb85bd05ee247c32c8aaa82bf33c431d8165028e025c6a385b3077a03d40a08cf7011a057c54a80670d7a16941d784eb14360bec6988caf13be) (ReplayFast.packedGroup 6 0x28cc29e81d3132a48bc62281ab0fce1f7c1a986f922ba1dd43eb861f0c42175c2ec8ae9158e2b940f18a0084e31ff40e683950352073c3e2865104e2158c2b38aeb0e8e17d23fec1cd072a0ed42d786b50ff919460e683950352278427d84ff15d22b8c36b85c3246e073457787c503a626542e48aad006e032c37c86508daf07340e98995039e28cc2dc85af00ce01ac36b8ae48f8b07340e98995092a124c57785c315c509c60d481cd039e0e54519853d03a626544f081c30f9e1dec2ce88130e9243743ac871504e22bbc2e285c3155a2b8c14c830f248509c60d481cd039e0e54519853d03a626544f083b50b7216bc303829d103e1a7c0d587d70bae17645728a010f8a2ba40f18ac7061645d492180670dae2b8a0f1c1cd03a626541dd83b504e2019c065803705c2078c5564271876a16e42d783bf04e2117c0f183d50b9d1f160e681d3132a073c51983b5077e039c31287c5158e019c13881d903c62ab401b830f0431207e0e681cf14660ed42d78c8b0ffb1a7c57946918d4e467c40f4395872a198e9178688872b0e540e981cf0352052c4c185690b6a0eec0e681c30ffa2a0c2fc85f7245e296c53e80b9150e06ac1478099091231ec35a86ab18fe19c463e89ed0cc2198c34847fd835216d41dd87fd247a27b23fec1d3039e052c4c18495053a1ae42b489e1038614043fe8a87839e0ed42d7853b0d3e2a1a3fec7cf0ca31f9c306439583a6073c0d4814b130627840e6839706fe06940d0837b06ee17d452d8a710bf22e4454189ed092a2f2c01b8a49040e1aac92241a9839a073c1ca8aed03522f0c328874586fe0dec2fa85f916d919460e783951502073457681a9178648bc62e83530a9207445098651178a1404189874503a6271c0e187fd0bea15cc353882110461f3c5c98489051e2ef65de85fb16d91ff60e989c7039a2bb40e185f90bee2db45de828f0ae212243be44218ae610823bac7fd0cd106a60e88395142619445e28745039e2a040e989c7039a2bb40e183b50b5e2abc91f41838352125414e877d074a05fc0c186f91a5a1dd40cf813883530a740d44aaf853a14041898353155e06a60d481a703460e9437c8d2d24692abe1a98549092a0a7428083130efa16740d281a10eb21dd40be81968ca31d141ca81d11426073c54081d3138e073457685b50776070c1da85af0ca20c3c1838b25172e17145c88bc30bea125434f86710b9231743168bb50a9213fc2144745872a073457681cf076a16bc35a923e8ca30e5492592490ca2074450981cf1502074c4e381cd15da070c1da85af077e0e9488f916d0df22a8c8ae8745176a2abc59280370d3e31742e185490fae08645e181d9092a17640658b4300ce09c2557c395249649243288aaea497073457681cf06fe0ddc2fa8b91172d49260e783951502073457683b50b5e0d4c91fc69f18b92abe0e88a13039e2a040e989c703860e9455185c917692a8e69686f909fe490a328c1d3138e0a6414e8b250b8a2f0a1cac1d3039a070c0e79225154605241a28999072a16342cb84f509fe14045868af7162619443a385f5192e488c5c98299053a2abc2e38b10a447073418785c9155d325e2da83bb10462aa6354862d0ce11d1e2da83bb0c9219c2328c1cd039e0db41b98adb172217d21cac1cd154605240e98999068a48941dd81c3039e0ed41ca8aaf006e0a6418786510bea2aa458886b9092a2c0c1b68adb17222c4c3a390fd0196039437a8ad10e8a2b841884747861e0a6401b81cd039e0ed41df806700d205f4500813d04e21c440ec874706212c0e1878299006e0e9455286f9247d2aa60e981cd1332070c2fb85f9160602e455f848915520dbc60392228ca3489418781d3039a05244cc8299006e0d140e186b306e62a945c983a502fa208c37c80cb0b1e1a9a1cac1cd154605240e98999244a070c0e783b50b5e325c3288395060e0c4c56d8b130b8a2c4424a8b910bea491c316864d161a15ac35488210f9e1a7c91352478b6a178a5c8c5b50c96178a328caa3029207340e78b9106de0db41b98abf15b617d41038651248b0eec1d682f88ca3073445086510b7d2e46551814903a607344cc83b50b5e4914147829d157e2c442fc8b90a48b2a8c0a48c9703a607344cc8345244a070c8b683a50e1e1be49218af7248a17245895245954605240e6922503a626640e18c97068a45b438783a50df2490c57b85c716222e4c40a83b50b5e1a7c5518345029207340e79227162a1f5c34a86210bb22b445e78a00a48700e42499241827a48fe0be80ca992f073435c86b7162217145894aa5806e0a6464b813c9547073c551922f154918be31786a8a45f16bc1da869e954707340e78a3f06e2074c4c792250d1e0d1c91f8aa30d1248bc147829d14c617e4550522f8d1e1a2418986b5039e074c4c781cd147e070c5c987a70fd248bc86d8aa10bee2a5c2b8809b08d148fe34786890b6a0eec91ec6ab0ce148ee3e392398f72136a91bc1d3039a265414e8aee93db07340e78af102962a120d5c1cd039e06aa4f0c1cd039e07444f0814b13d948d63ba817d027148ce5518149162548be0e981cf131e31142448aa10bee2a5a913c1490a922c52912c1cd039e07444f8814913cd488e064920b8db21b0a8ccc0f9060e46640da41ab83562bca8eeccd9188e10ac66f51c78452))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc0d481310182090c0e98cdf049e334400b81e3010d03061da83bf072a09a40d481cd039e05cc0608cdf026210746a181e380be116c66c40c18182073c0e981d10cc627144ba89cf03c6261a331c395026201ec871874888b71a5433141e383c60dc42b4813100ce03040d485b50b4e0eec0e983ad0a7a0d140c5871d17ce06c407a80fb01f2198c35584eb05f627021cac13100ce03040d481cf03c616d42d381d303a225bc4d489b512fa0dc42b4853d068a062c38e8be7036203d407d89b30cc61aac2754131818206a40e681cf02e6337c0e983b50b7216bc1df8c4704da094c098845b23ba26b2098c1cd039e05cc0d480c1077e0ed41368cdf188e094c0e989a9136a25f41a2853d03c615a40e8896f0776100c29287c30e4e062407282db134903060d481cd039e05cc66f80c1083a04c466c899b00be0e546238c2308621c7c66b499b883a10621cac05f00c6311c05f8c6c8263107466f8403084a477466b801907e60f62060c1cd039e05cc0d48cdf03c6074c2dc85af0182090c127825319a2311c00b8091010e016c02f8c6d19b2115404d84090f2e42fc1dd83b5077e0eb41f9873717e2135425a84af16a103060d481cd039e05cc0f181d30b7216bc060813119b2116c3d0839518d91946328823c9327074c0e8822f00a11cae69480ca826307340e781730352078c0998130862300b4366413380c6333a098cc6d0132025433e40c3845e07aa060c1a9039a073c0b981e319be30240e183b5077e07444c98c4704da29544fc8b49168214f42b48371068a04c466c89d70a4a31b43e187bf0182030c3938b930ef604cc0c441319812070c3d081b30e561cbc5f390dd0db206244cd848906221de411e81310e9a03243ea829d0bc1266e20491c10f221e6c14787d50da2178401684950191264e0e981cf076a0efc04882691a86016c02f8c6d0f42336240fc30f15491ff618587ea83c748bc0f14749839a073c0b981a90e92198a3e2c27b23811d2666f8cd90d2b1aac04b8ce2872b016c67684610ca24702138c3130a0244f20f1c27103c6198c1ca81cd039e05cc0d48cdf0b6a0eec3558ce30ce233841a2860703a607340e885cd0b961d2434a8b1313e62b544cd853d01ca31148fd81888e930eec1da82d904421704669469583a607340e88695162a26744fa8ad7188a03943f386dd0df51a562da81cd0b5e175c310861f1592440456641e38cc60e5430381cd039e05cc0d48cdf0b6a0eec355922f15e61764559867119c22bc431081e3158d0c4613981d3039a118418843958cc60e540d481cd076a16bc34a8749039a17dc9178b068d2b1aac0e681cf02e616d41dd83b50ce2338434a85f7160a188416d8aca872b06a40e681cf02e60e54331846103a607343e285f9017231b4917899d013a2b0a188c0b906211f162d783b5039a1d2634f8b1a8daf016c67643958d1e1a2423081a9039a073c0b985b50776074c3558ce319aa19c41ca8c6d017217e41428cd3248a0bac56e4395839a073c0b981a919c20eec0e683b5072a1a542fc8ac10c420b6c55d4695877607341da8b190c420b6c56943958776074c0e683b5013a266c31082db132509c60d481cd039e05cc0e9897b04e2290491786890bf217dc1ca465184e602ca138c1cf039a09c49178a44872b28b405c8a390623027463642718c0e07340e781730352337c2da83bb0d1e176451586890d5619c46708a430c4228bc0f1cbcf0b9906a60e981cd039e06a40f1814f029a25ec1388a41053a125418883950bea0dcc34843958622073c0d481e3029e074c0e6814d12f609c452084950d72070c1da85af072e31143f387cf0a760e521cbc1cf039a07444ec84f50a0228f43a38a428623073c0d481e3029a053c0e683b50b5e0c441a383958d3e2912188c1e30352053c0a681cd039e159c2fa8565147217f4516836f03a227642b18a3d0e8e290c18981d312f609c45208495053a070c86d42718352078c0a6814f039a073c13885670aca17d42fb8a3884e306a40f1814f029a0e5413881cd039e48bc52283470a761ad40e9897b03a227642da83bb03861f3c3e388130e921e2c34a8311146a00e41f683c7072e290c33886ab0d110e5e0e681cf0b6a16bc30f84d314750c460e681cf245e29140e9897b03a227641dd83b50b86171c5218a290c4200dc14c831115c228ba1cac1cd03a2073c4ec84ff0a0228d42e18a4284e3078c0e681a9029e05340e7922f148a0d1c35a81d312f607444ec81c30b1e12242498a39146a17dc2fd85c30bea28b45218373051e0c4c88441e38352074c0e681c3039e0ed42d789e1072a28cc4ca87fd04e227b418981e30b1e12542448aef15ce17dc2fd869f0bea2af40d5837d051e0d4c88441e38352278413889ed0a020c4c3fe81cd039e0e54519853d03a626540e186510bea159c3e7859d10421d6438a81e30d4e0e5c921881f15c600dc2e38aac8ca31ff40d489e104e227b428081cd039e0e54519853d03861f142ce87150eb21f3c401831303a626543288ae714b617e49178abd0cd206ac147809d0c3e490c0638ae90dae2b8a52dc1cd072a1ff40d489e104e227b428081cf146614f40e187c50f9e1f9c57792370c19207e38a875924811f161ca81cd0352159457386518bee078e1ca9237039a2bbc0d489e104e227b42808313039e) (ReplayFast.packedGroup 6 0x7341fa8181029226640e187cf092a198c4d641838b6a44c4512408d83a607341fa8181029226641a29225018217540e181cf0d862e4c88f83a50eba1e7c3f1881521ba2a8c0c18b03011a1df491385471572179434a89ac811b0fd40c08345018217542c5860b135a023434b82d2811b074c0e683f5030205244cc8345244a03042ea81cf0bce17945008afd00d2095c37b808d0869060e0e981cd07ea06040a48999068a03042ea81cf091e125455c89ad0bca2614169418183a2284c32387f90a021adc2cb818103a6271c0e68aed12520fd40e181cf0b262f0c5578183178e0dfc367d1950be9164e0e68aed07ea073c3a286470ff21adc2cb85930302074c4e380c10baa070c0e786cf172626a440a8b4300d2317c04885e505a6152434c46cf83a2284c32387f90a021adc2c9818103a6271c0e68aed07ea03042ea81c3039e0a541478b4316da27142f485f905a62ee42fa85490d32123c2b991fc8c8f165c2c9818103a6271c0e88a1307ea03042ea81c32496303c34a8bc30b8a170c5928059006e30d22cbc1d114260c4c3fc83070d9e24a42da86468b27074450989290b6a164c18383130d9e191c3fc45938b5e074450985b50b26039c2668bc08b27074c4e389cf16860a540c081d114260fd40e189d70b2e164c28086f70ff21b7492583a493af16bc0e989c7139e2d0c0e88a1307ea16d40e681cf10022ed44eb85470a862ae48808bc093af074c4e381d11426273c5a18801176a01a414a8181039a2bb41fa81c30dee2f8439086dd006e1c3c59281390b9206843fc86b70749273e0e989c707760ed44e282d313520a6414e8b25178617143fc862113862de24d4c9c505a6074c4e381cd15da03044d48bc30bd22ee4247806b139e1b64063809901362ef24e7c1d3138e03044e282d313522f0c2f48bb900d6074450983bb076a1c8c8ba82db16f126a62a486b50302074c4e381d11426073457683f5018217540e181cf155e12543fc924b17de1f9c3f487e30df22e4c4d48307164a1b3c2e48b91176a17d427f85730f9127160c081d3138e074450980c10bce17ac5e18bb900d6151c4e28723031a27340728b78939b0eec1da82da938b074c4e38495053a03042ea89c18fc6182a0c0c3f503a6271c0e88a1301820e7c1a7818106960d4c5a18b79178e179c5e189c1006e2f3c59249c183a6271c24a80c10baa032c37c87e70c1526ce0e781d3131e2a041fa80c1052a0a7452b85e7135b07340e78aa102922c424d4c037061e032c0c08b928ff30fd43fc8bc485a70fd40e681cf05a526961b986a8933b16d41dd83b50b5e039c07282db099a2dda4c3c14914d91fe60e681cf24651b3e1fa81cd039e2e5c56c814b14e10fd640383f48d470b1c36784ae87eb0eec2da80c10ce207340e7817319c60fd462383b5077e0eb45a886a3133a32c426c89a50ff2116c66b47f9839a073c0b980c107ea311c0988cd919c230242da85af03a20f1c4c384c917a6287c5f68b09177e2fac54c841f0a020d143fc49a5875a0ed40e681cf02e60eec1df8b510d4626746588ce309b203041fa8c4719c210742288cd7130e2fe24cec1cd039e05cc1fa8c47018233840e981d101ea0494171899b133a021c121826319a242ac66a499d801232ba4cdc1cd03a2001409047c380be1062351c3ad076a07340e7817307760efc5a881cd039e05cc0608ce107ea311c22d8cd7130e46141dd85b5018219c4330c6110b95116e1f9863a87eb07340e7817319c216d42d383bb076a16e42d783bf075a074403387c308b61a8c22b899d0c3a33545a8899b134a0fd4275866107b6001408f8c8705c64452330c5b50b5e13321fac1cd039e05cc22d86a30b7216bc03384570b6a26940e883f51962048400284cd07b50fd60e681cf02e6338403387c308b61a8c4ce8cd5075a0ed41dd83bf16a2187467185b50ce2266c4d281d303a203d417682fb222a2eac5ca8a731382282c5d48b99062619841a2853d07e926962dc85af07e6115a4cdc5b90b5e472422b46a38d460fcc67846a3877616d40e681cf02e6116c66c899b0c3a19c41d683b5077e2d446708c0903a6070c2d781d119ae13242138987176e2f544e68a8f15f628541e98bd7068a15a428c806906e214043c183130d4642441d2828f0479266e39287c288b71f0c0e681cf02e6030422d8419082a00244cd868d03ae17f44be499b8b6a169c1dd81d3039a073c1da83bf075a074430e8cd516a2338c4cd811f196213ac17684d9173e29cc03589c093370eb41da83bb077e2d4466a8ce1039a074417182fb0242135488a8c8688b71f0c0e681cf02e60304670841d087e335c4c383d30f0a42fc22d899d1336438a4cec68b0d1a075c8ca499b80120eec0e683b5077e0eb40e8861d041a2d4417d8cff095d116e06081cd039e05cc21f8cd7083a33844c383d30f0a1f4c3c186e70f86075c03383b5077e116c20d806318da266c2fc91950bde090c13391871446308a4cdc6890bca17fa22dc1cd039e05cc6708cd7130e266c347862b08b633524cdc5fd0d11261e2628c8692fb18442df87490ce617b23e1c7c3100f1aac89847c3839a073c0b98cd30b82338a3a4c6110c011a5614e849521b20e52331c6110181116e1648c86872b0a7430541e38dbe062a0d4c29d092a201a098c05f088e1062060c1cd039e)) (q (ReplayFast.packedGroup 6 0x17940d585e914b200dc14c85d503021a5c0d0880f0e1e04ea0cbc1cf0a7614e40d585e514f5060e01b8299034e16743ac80c88303074c0e789830baa070c2ca848f14f617a42f28a5903562e4c40a8696826b07340e9899507ea03040e78135246e0a541478a01157a17a4572848f0bf2060209ac08d039a073c519853d03a6265402c83f513c20c4c35b80c10baa070c09a85f50302123c24a848915ca2bbc57385e90bca17ec50081ab157a0d3c34b837d176106061fa808d039a073c2fa8567146614f402c89e10d6e16d42d383bb075a0744898899d032e03d417d84eb245104d604681cd039e28cc29e81d3132a01641fa89e10a021adc06085d5038604d430881a915dd04d61fa808d018207342c785d5026a182c3088aee826b07340e78a330a7a22542ea87df22ba1f5c8ca81aa80b30fd40468059029a07340a58af1112a16d41dd90fb0ce1016604683f5018217540e981cf034606040c189e1130604d402c849509262a0c2e18a7880b3074c0e78983149200dc14c8059019104d60e981cf1306292401b8299061e073451983bb0baa070c1da819f034a184454186b917de1a543f387e91a5a1d2c09a821903b20b341708a6484af13a41f1405983a6073c4c18a49006e0a640e68a330ad216d40e185af03a21bd437c87590f161f9c3058a830b86016453c8c0309fe0fb42ce83c70a6e134c53f4183811a060c31683f5018207340e7814f04ae28a4169861114810b4e0e681d1039e0fd4046814f13b2074c4bd803705320c3c06085d503861ae424a8bef0fba1f9c3f488170df21d2c06480cb0432085c01386cb0d8e1bfc37382d3072e26942fa42d39a5a0c3c3e7813d0a7214dc85a81db00ed06061fa808d034603042ea81810b920b4c0e981cd0386073c4f0898314662a0c53c85690d720a7424a8bef09fe00e43f386f90ee21f3c06483ed0a7214dc04a8d1085a702341fa80c10baa074c0e681cf03a2053c4bd89d9148228d424a8bef09fe00e43f3877107d5095e04683f5039a073c2b385630bea1d1c51e41a3839a073c4f6814f1485060e2da83bb0ce106060e781810b8a2a120c0c08d07ea07340e7814f0b8a290a046c3f503a6073c0468a81131e060c14c829d149626b40c0808d03060fd40e78a8103a6263c14e89ad03460a64525828f14c60e840e68a3f03a2279c1d6850104ae04ec07a80f90efe29d212bc08d030626cc16981cf03a6263c14a8a5701820fd4540829d135a17a45488545073e175448d870c834f067c0d38c0d0275068e0e781d3131e0a6452581d113ce00e42e38a8c830707340e7808d147e07444f381d3131e2a041fa83bb076a11940d1819f0132026c5318a970bfa095c1ce83430682295c53681830ff21404197813b006e270c525432f839e02340d181cd147e074c4c7809914c6026c54b85fd15020fd42fa81a706e22ccc3854257839a073c1fa808d08ca068c51f81d3131e0264531809b152e17f42fa86b3034e067c540837103a2279c2da83bb0386095c19787f90b1a2e6c40b8aa8865f14041898b3e84af073c04681cd147e074c4c781a307ea069c2328a8106e207444f38881038600dc01c8a4b151a17243fc86b706262e6c40b86a70d9d068e0e7808d15020fd419781d1039e02344f3846503a6263c0d18037149600e454685c90ff20c4c35b8a81039a28fc1b8888103860e943989195039e023454081cd147e0dc40e889e707ea0eec0e183ad0bea44c42b981b5233203d42c941a38b6a0eec0d182570ce21fe212bc1cf03a602344c78257039a28fc0e889e707760eb45e580f501f2164e17d8a748347073c0e9808d131e095c06486f1102e1be454081cd147e0dc40e889e707ea18b42c987f9179603e407d81a314ea2a7c35486550be9164e23281cf011a2a040e68a3f06e222040e1858d0b2e0e941a08a6d0b26060a2cbc1cf011a22041fa81cd0d661b3a2c6c1d1039e02344f38307061629d45368b910305119634481cf039a023451f81d3131e119454b858d013217f4531458d811a073c2328a9705a616340e6858b15020d1c35a8257147e0dc40e889e703a6263c0e1919914ea2e443fc83130d860e9436c8731019206d401c80fb151a0f7c54f4465839e0234169858d0a822a6c0e683f50a8a2ae42c58a81068e1ad412b8a3f06e207444f381d3131e070c04d919914ea2e443fc83130d861b643d280c9018e00e40338a8d17a2100c232458d8b1a0b4a2c9c6430b7d16360e7808d15020d1c35a81cd147e0dc40e889e707ea03042ea85b50776070c34b8809102a205c5c98307062629d43fc8b910bea15cc5544257839e023454081cd147e0dc40e889e703a6263c1fa80c10baa070c2cc8595091e125455c89ad0bd217941698a590d2e20545c9830f0626292c0c0c5c50ff102361fa818104ae1634199808c8b1b074c0e683f5030205244cc80c1039e1ae435a89ad162a17942f38afd012201ac602425783a607341fa818102922664147829d157e26b42fc81d3039a0fd40c0814913320a744d680c1039e0a5450085e70d1102360e683f5030205241a292250386073c046858d09ea140427f8b0d0ff22bdc3a392230bea2e4c64b408d839a0fd40c08149244a03042ea81cf011a0c1c189830b15b61fe45688b910bea060c16992270fae204c12b856b161a1934923425783a6) (ReplayFast.packedGroup 6 0x1d548da4163866a058a521c2c50e89290616291b68ec70cd48548763229128f60668086946b3bcc0708f049467093c517c335047d28b62608d109453082c5b48208944b3bbc0708f0094273bf40708f0e8fd7284c7d54345868a1faa1bec4e306f9287e78680e11df5286e09480f0942703847b446a3897e1a8a505c05300a20f9c1078bb2940b12fc3c74a01859203c24fec6d1225a1ecc25849f5a2b6486a018c03101e127ce262908493db14842ca49e7898a34420acc1590f05278615182de93b31a3c34249d788a60eba4e8c1e1139f475c39e43df98c208a4104820b05a60f7a4e3c1e10e7a27163c390c1138747dc1e849c1884a43e24dbc0230459022e15582b1011526ce00283fd00ad26b60e781d3010d26ae1aa82d8935307ec36849a5a17212ba083c3350ece1b4408382b8933b331c15b4999866a093c4cad0f705c62f22317c3350ca910ee21d862e932708a410549879326261c517814d15a1261e0a78986932729945bc814b158d0fee1fd83e2931f0d648994985866a0ada178c2f11696082a4c1c2b501fe03c248dc5ab0b62134a40fc6ab0d09206e3c483d090332dcc56280fb13f91fe63fc8acf01f22812400c31902811fe608280ff13d504fe09f8a028f5f0a8c06e45d38f5e3a1c1628ece87bf0f7c2e947e787f20f8a3eec1df0e77427c39d425d84ca097416f47338e7e1d9c39947d78a4245e425883e717ed1ebe16382d11cf91dfe16387328ee3463c315475d8a420cd486147598d5619623a3c52108151d1639e87650e671ccc0ef46a3858e12bc35187a90e6a426c0f085dd07a51cce1078ba105691c4e1fc84e107c51be63b389b68deb152c2a984188de31b443d988188d9f18d431444d18f121342361c7350ebe42a235fc425049e1b0c00086cd0e6a1d5435f46c3a3c2080411e46bf849e08f40fa81dc8d7b0ff41f146bb8a424292268cbcd07a1133e26885a9099d1a563e9873a8cc7479421291b30f05195e19a8cc72151195612790c72291191e19a90a88c871d9428b878714361062317c445075d05960b286288c1b11cc8cb460b88e631822fac4bf09823a1a2d2c473082e1676580841a8b3311cc8c64597883a481a2cac7af0961164e0e5869484e30724138458d8396207a29dc50f0d7510a60e284288a3701742d2418386da060a244c013132511961a089aa87eb13fc40043eb86a61cca0d4c49703510f560ea90e487430d4440d4169802205a21cfc6b50e250236280808c872f152464541138632044a1cac61d21c10df630e8656866715243eb432f87164582187c39118590b865118bda85a7141c4e8429189521afa147c3270d7908662899122840f127406d41ab8c2217320d4c49907b1069e1d583b905ed069617a820c83470a7c14341a1802e098c0f54197852218320c1c34106061b0a0c0c2a10712081c143413587720ecc16b40c18cfe0162046c3130ccd01660e681cf018217541fa808d026a05340a781830bea01642c5858f0aca28e40c08a45068e1a5c40887e3039e074c0e6897b0bee0e545204181839a073c1fa81830bea023409a814f029a21a48ca405987ea04d419981cd039e0fd402c808d026a05340e8814f13b214040e9897b0d6e03042ea81970fd206845008343052a06042ca853b0a72291451b85e50c1629020c0c8150baa07340e181cf0b3a1a5c0c08a448343073c0e981cd12f6070c0d0859d091e125451b85e9148106860e681cf0345065e02c83f5011a04d40a681cd03a2073c0a789d90626074c4bd86b70182070c0d08a01032e068e29d8539148a17ac51b419787ea073c0e6808d026a053c0e180590d6e05340e9897b03a2276418981a11402140406085d5032e29142f381a9148106861a182951725065e02c83f5011a04d40a681cd03a2073c0a789d9062614040e9897b0d6e03042ea81c3068e1a5c5c98813053a0a543e78a411402123c2f48a36830701641fa808d026a05340e681d1039e053c4ec83130a02074c4bd86b7018217540e1856706e6060c522853b068e1a5c40988150f9e2e4c2478495052a28dc52085e91401060e09a8373011a159c02c83f5029a07340e881cf029e276418981d312f61adc06081c3030614e451b85e50bd62904500829d068644220c1c0c107ea023409a814d029e06041b9856700b207340e881cf13b2140435b81c30ef2205c3174181839e074c0e6897b091e125451b85e5148104d60e7808d07ea04d40a589e1030614e429b851b14fe068406083f5011a04d40a581cf03a6260c0c08a83092a0a7402c89e1062614042ea8197033e04ec4e087108343073c53d81d3130600e40168a790cbe0f5469b419783a6073c4c18495053a032437c87e717dd060e0e981cf011a0fd409a814b13060604541856900b2278428086b7018217540e181a88303073c04683f5026a052c2b4805913c2140435b80c10386065c0c18a49030216743e787591026069452881a3034229ea0d2c197039e17541dd83b50bce06ac3e889c314c9068e0e981cf13060a5403680cb0072171c53c41a1832e17540e785e90bca296434b81aa830302341fa81350296073c0e9898300b2278418986b701820734247848914f629f42f48a510bee0a542fa837f0301060e06083f5011a01644f083130a021adc0a581cf03a6260c0e189e10ad2065c0c1848f14f6))) (q (q (ReplayFast.packedGroup 6 0x319c070847f17423a82633c47f17423a425f5c11b0e8e2fac0068c6697d72fac26086630b82003487d905a97d713043318b9f0ece00342e08beb233a080c36849c1823600a44e08c8a995f0aec0784c8b801a3164633c5c121f63d2a62cc02915ed2fb61748b9f0ece46725f5c5bf0c3a420a5e3c5c120b52ee62018bec93f727ec2e08bcb1e412e0687d902293f72ee45c0811b09822f1c8c6846113f62aca5e3c02902362f1c5ad8ffe978f046c01482e9001a2d6c87d901709b2445480a4b8197022ee600485a50b2e04cc0138c6e9703046c2608663231a11fc5dc8eae8e2300145c0411b9916046c002871117033ca464e8bba8e23046c78d41a5845e0ff45c089b2823700240d28c8b0e222fac58f84730b4a08841f28cc10236082a388c1a5191617541e38711000a002455d825918b203847be4711828e038c0028c8b0baa00241e38caf178e319c12c8711208532be0a38c8b20263fd45e789c1065e046c758820b003e08a46e34c8b9916002423985a50b2e31840118c30991706946458aa5084a325c5ed847f18c230b45f04c97804e43e2645c5c11916049482a4c8b8b82051c0718c8b040608048f44c8b938241f4358833508fe1b3476e8c7b8eaa433a633cd25177640a20d2c1a518ce00242d285970266009463c4597801211cc1f08597082d319e0028c67178e10942ea800500120f1c12c90f9004a008475f8c0d1ba9319e01485c11382003462ed0fb20f9316666d8bbb1f7d31266188bbb1ba92f1e6a28bbb2075069607a8beb2026109487c81a5178e00843f08dc6988f0ff48e34b81851e174210fcb812352087c90e820b03da0a7c1c4831505bd30b601190f8984717047a54c0f8b82409a606c47f18c1302681f87f785d200a43fb447588ea31825ddd1ed044207b45dd81ea8f5b47b411082730f59021618a8084980b429c3aa8c3297df00840148dd284b3088412c4bed801232242d28f1897d7002467985a4961f00845874be19b7203846d44bdb9d4603847494bd788fe0a14301425983da07ac5a7820b04120c5414f826d0712353c12c4bd5a0762f4e68a89e497a303847f34bc79ede00a47fa41a59ede00947584125978e4182058c125034a02c43588585227d2f3e21291c29797003487d4bc7884a2f1a3fbc6cd0fed2f1e0a391c309d2038a331c5210cc52f16260864095fb1cfc3698afc9787007c6ef40b18d62049405881a4978313a45b1478f84861e3a5dfc24f14892ef639f8b9e948b009c5224bb9804e2b425cac73f14812e1619a852121fe13541f28461151231648654711859213142128b9523ca479c3c4814d17091c061638163159d05fe26282c9056e1d943af87010f0e00cc3e590b501e203cc1e883d30c5205fc27f848b0e21166626085988e230c4c09d84330f3e1c421e5c3cb095d2ede86690ce976b080c3664bb3866a292a092c2f509d2049412b4bab896643141e74ba986560ae258fc009163d0496105821902492e8601386d0973f13045674b9985d246925cbc2e922bd1fde3b287f6972b131416491b923c92e460358a6a96ff00844e049d7a1aa1782225c44b13ad2de65a18a48969304ac5a48b3c96e709ec127823c96db279484e91e48e97093421391d70e7a1d543a54b698e7e1d9c3bf4b4b825603c25a4c6ff01e129fe19a82c5056e28a43af820f14fd2d0e21291d696831b345214b3f89aa2cce23983e488fb11f423783ae964b0f9c8a841318a6204c258fcd130b492c6e1f39178932b090c4ca4b199596290a58ac3ab04d12c4e1219102961b14845864b118a421b44586c7b30f3645fa584c52123a6357a07ec0f101fa0ad2583c17b01e513961d784e508f60f92582c6df06652c0e2988418960312fc5684afd849e319a570c4c115c12bde2608ad095e713045714a8d84a610c40be8a8d07a529163668a4495e3090c8a14aef82b20f4a576c0090b390f2e26a851707c610641f3841d07952bae21286408e8f10943a34ae98fc23b22573c0cd01110f7e1ef86bc95cb0f1c2ea8ac895c712445674ae188fe46323f0cb6308fe0a145bf91590fc201341f04add82ae2b6e08282b895b345e401083fd1bb11d1e3a391790f220f9c8c04983a1da0f4c3c487030ece260a56bc2e323d12b56143860295a70e24143459d82661672568c6d1159f1ecc3c489c2959713044e2432f80122d8c1428b7f08fe0cbc05d4ac9800a002423985a5082e16bc2dc919b08bd2b1e1278ac5804a42ca26fc3f909be0f8a2cecbf308ea1672561c4c309612b062128a9e957f3e1c0708fc8957b0e140de4abb9f6203847b74ab99ed603847d64ab39eda03847d74aaf81c23e4a52dca5b1de12ab61278aa9a22644aa552cfdd01c23e62551c08d1a9604ea550cf0901c23bda54fc52121ce2a6625f922c952f094c03b4a9181c23efa546d1c500ed2a1e7cf80e11fc52a16126909495073e240708fca95033be40708f0a94ff1cd452a4a7d85a2418a53dcf8d01c23f3a53cc4311a211ef63de869694eb1bf43af4a73898212fc7a94a71898212fc7144a6d858e298e19a824d1975296e0708f028e2b1c5440a47e9858a38a23a5cc4922c9085e10b874b0fd11ef640487bd0a49029637680a494b30cd44ce4985859226123a2c6cd0e89295e298841a94ab0b140ef4a518eaa1d94525cb1f0481292612790ae948b) (ReplayFast.packedGroup 6 0x1b3400f8d94942728945098b69897e2da45674ba5848617c25d1c6850d160e1c19e47518ea246725c0c4c1082e106c20e851717452c3e00f8ad093f727ec07a8b0f179600340048c01154127ee4fd85c1161e2f2c0028aed17020f2c36987671866069466880e1195d2e065d28b0e93f72c3c0028c8d13f62bb41e586d30ece30cc544cc8b034a2a245c043cb898200243d987890796357a4fdc9fb161d2e965e58c6697472fd46af4b0f978a2c3c62c8b0f1796308c5878bcb174617043088f57097e190420e84270be2098c7154ba38b82046c7aa4b0f978a325c5e58b0f207e0bb426c8f27222a40f2086c02102560432587ccd90982325c5e58bc501ea0bf45d98cff05da13645d184af08c21ecc3b382b5057631ac5d28b0f084e06946b34cff961e06946ed4cd9978a325c5e58f2f09b206946c780210da21ecc89c84ae974b130420487910f2e426c85f91f8974713041e383e107ca0f9c26a850509d612bc2cf85750f52132c84d8ba3174a10141e64bc599fe325c5e5800517d62e7c3698767178a11fc61981a519b217046c4cfbd01c23dea5e2c46116122f142e081a508fe33625e2c1a508fe2e046458a8981c22f124d9c521066a2a248bd90ba834b069435e822f022304444d94d299e5e34a468ac023163533fe5e58c9719fe3d2c2e08f2699ff325c5e58cff22f22f2c64b8d151a5217041fe8d8e9a530ff46ce4d158a42325c2688b1b00463cb267fcbb90b82296a600c005180133c6299805899c700143d64cdf844207aa66cc7670da6001465780e1186633466de91ad1d4d32be6d691ad1d2d2e660148b98992f09bc64b4c5d85d22fde16282b50ece2e7a09fc0f5005604ac09f4bd5858a0b2475a4bd384c616b2137c0050c2209ba5d9c11b17d62e7c368847f17652c3e260800502562c3c59e820f0dfe32bc0f64b0f80422cf400090bf0dc212bc8fa8b0e97a3109c87c4bb58ece2b3a5d9c029004a3b025cbc029172d2b763b2875517651c5e01091690d96453438b90a715b9165e57685968c9f11fc5b186110c9e17fa5cac4bf159d165e004859696db109c32045978b2e16940128c6496371b448a6879b22f9270e25f89c295fb131483d4af7883a1a3c2f94163858a058a572c7b709b92b261628b9f0e7e1d9c52a82b503ee1b4250fc11b143e0b145cf873f0ece1ccc52a82b503f23dfc0708fc082c7058c5cf4ac783fe0ae23a3c02313d9134658d84d08c5f007c57b44d1897e2fdc54c412581c202c208dcac90236049431784d120aa409c5f58b9f0d7f11fc5d08ec8824b1afc3a3862f20521704092411b8c5e134408d8b9f157e415208dcafd02352afe3c4879b17a518be08d84d1058a18bc35fc11b15ca1afa541cbd11f45260e17482ed20891afe4c18a8320aa046c55f86bf20511cee39d8a5495071344541811b13060034563824f22560bb462e4ac79306134408d8abf172a1e6c3c486bf17a92afe5bc811a93072a0c2688b9f17d611844c1847f09822db4552c4911d91260e26884c102360b145638983083a10c42128b9f058a001400487030e7e1d9c07981e1056a05ec12182e9011e3922541cabf15062a92548ca911ef92a0e54184d102362d0e5208b430e792afe26884c1176a2bac55f4bb5823613445ca8b9e958f046c58c84d189a23cd456384d10e8e2b247994ac789a22b1c79184d10236002412786bf148a2ed2563c4d1146a046c0048b79158e2ed6799859d1cf913462688bb515923d1a5dac4d102361afc5bc8f28938300940cf89c10d95134666885c1176a2b242684cd1979633443a38c671e9533465e58bb919b200a466885971e9533466688cd997962ed47a58bb9001216746698e8895cb07645724cd3804a165a268cf271e9212fc268423b84e608ea564c3c70baa046c0ec8ac8976b046c2128b7922721902519c24f14660cd43aa8bb51791334635f811a89a3046c16386a30e6613542684bab87c20f941f384d5175532ee23f915917ae171c1f04bb99e22038477f49c18e0e043a12ccfb701c23dd208dc2590236166412c89c1177132ae7db8eb701c212447ba49c184b2046c2cc89c104b232364fd8009191a16924fdc00d00120884105847322e227ea602c01f1809322e74d80e11d192f168d68db097033a348d68da084df2eec11083b504de07b212ccb811956046c4e08b811916109412c8cbb178a296a65dc11b13822e043a38c8b995609640028f271ef603847de9027173e2bce36990f084b317540028009078e2bcc6458259084a03d40d291cd1b1d301636586cd1809269626c89a5044d322e2ea800500120f1c12c8af31e4d087e511821e95e7322c5798cab8baa325e0028009078e0962579cbeb08fe2bcc75e4b8182362e0464b8f190e8e289264bc11b09822bac5c089c102362acc7f98fff173e0cd43698a4b8ece292a5c0c11b001a325c2128641097e025c5c04c979e32046c2608aeb17d611fc5798eae9383046c4e0800d0b7e166430e85c118cf002465585a4985b06d436ac6d510452fae260918c954311cc2d283e50b7e0eb41df85a70b6a04cc14384eb0c9e18124fdc4730b4a0f942df85a70b6a45524e0c11b13822fac6338aa1084a27ec07085c11e221ac423f8c971ced27ee4e08beb023627ec6338aa1084a06946168d8898cf319c645c4251789319e2608b9f231a)) (q (ReplayFast.packedGroup 6 0x2e146fc422598c20ff41148209132602bc1c4822505f51f5e321860b0b3a3bb44fd8d868e2f12445678b9f097e3d5a23ac4bf08e9191e84b91bc821f017c2d24107821e12fc32187d7020e11d46044107897e11d425f87f7020e10745f98ae31d8911d619a89a4821f190c38b84750c8e043a23ac4d905da27043d687f71bb211d476146478052191c81e47178fee4122321d20d0c851bc6104820b04e62b5a321c64309a2148432386f109aa1af451283350e2d28963fb8dd88c8f00a456c46438c86191a4fdc4bf00422b42323d20d0c8d1fae13d91e889cb0b2c27246478c8e1fac25f8acf0ece0cd43fb86d1056e3fcc5f782bb136708bc00981ec8c8f48343234701897e1c02323c647159e12fc3f546478ece191c3f5c7f72079190e30e90fb0e4a190c00581d508e616945c08c888c87002c32184c1097e32942d24643959e190c24887f7020e10743f549958afa1972083c3d317f2041c3c44643866a0b1c86186432151260e26a83e48b3b018c2ce47eb97e63b0a3d6c021021d1c463668a4881df071c0e480ee81fb00a417480fc8d7f457434c460d85923c4a2dbc2ed1a390f2e30885ec843f17047d4414f8b823c8a088c11b01c604441e5814f043e18445eb85b717d62e7c2398aa48b6f3ccc6698e7c843f04440a780f501c600340048aa1204e1afc799411181c6053c10f8beb173e11fc3688491005200846bd81111d71087e10f85b71e4600a4308800d0b7e43e42e0841d1e7617c43278243148a39f22dbc21f0c222f5c73e80250d9a43e43aa841d19c617c478a82431589087e08d8f3717d62e7c23f84911d99053e0a780e30b6e087c5f58b9f08e611fc30686bf1d92409c368801f0222377a306cbeb08c22c245cf873f09821844320841d0be22bc453d421f8b6e038c10f860d0d7f2fac5cf84730d7d183610f85b70982038c30687eb13da008c55591788c1b038c2db8beb173e11fc5d081a523d635ea10fc5b701c618340028beb173e11cc23f90271d923ffc10f8bc30da118362db80e3000a2fac5cf846108fe1b4c58487eb0f5a2a222dbc0e3146a289479984d11e71053e071811b029e0f2e0048d270b4a415a0a7c11b1e6e100c5f5846120ae3cdc7c580e116123f3208cc6110b9d03f616291a481c7038c2e08bcb01fa0464071814f005207c44c186cd0eca4674844411981c6053c07e8bcb02320b142e08a83066a0adc3b2875f0d9a1cd40fd8a54865f008c6fd411981c603f45e5811b0b82355c843901d1f462a0c19a81a50e2637fc08c8023176e3ba2071c14f01fa2f2c07182c507960cbc4c1912b056a090c12687651c962c7c81d91630d9a475c6ea8025083a2d7475f432f81fa0f2c0a7811b01c60b145488335056e1d7c39a81e104861d9482083c7065e184481d85f1083a475a1e5c0e30796053c0888a43029e1e1c16280fd1796046c2db86110c1a0bb489582b504861d7c2f88735083a29541e7820f21e518368b18dfe8b6f458c6fd43cb8222038c0a78a4301fa046c53f8a8717c216648d38bda822300140888c46865f076400485a50c1a0efc2d783b5077616d462b826705ae09be265824d03fb293c59840e381fa038c0fe8ff501fa2f2c4c1814f000a069462491630eca467482141fd829e038c07a80fd179600146008c47203a0bb46e391630eca467480d40e381fa07f41378ff5000a03f40d28c49028e038c389811b2082344c08c8c051d7d0466165800908fe2d8c2db84e702320a041d780b517a6037a137c1fd01fa046c1e5814701c6044407e832f04de3ac46e38707a34e2b721e5c0051a9a2eec80c41fd81fa046c5438abb04de2a420a7c14f01fa2f2c2e08f50829f053c07e8f2901fa327408d8f4d03fa00242d285991e8e28a4741414f8796170407e814f1e350fee8b18764879703f45e58f5083fb03f45e58f5103fa170479441fd81fa07f478d800907963d1c64e85a48797046c7a68a81066a096656e91d7083a18444ca85f083fb03f45e58f510b82053e38880fd829e03f44fd8bcb03fa0ba42e08bf703fa2fb481141fd9592170412c81fd202e0f2c5768ba11d6d07f619a84c10a4226cc4f68d5f03fa451a0bfc31705f1053e07e85c101fa053c0148bcb0da22e547ab414f81fa170407e8bcb177207c45128f4b0a4234a48bc410f89b20bb4365914d0e0e429c087814f044d058e27083fa81fb27ec5e5816301ea05fc071814701f9165e17684d917b903f62cb84c114b60b145cf87030ece03f43684a5b9ff60bb426c91151ff1165e58c84c10b2e0bb426c9115095e1ecc3b38491056a046c80f859917a9165e08d8b19204216646558b9e82ff058c4fd8bcb02fe3c4c7978f2d097e2ed48e7417f82c627ec0bf859716d2046c7a48f530b322da47438a29804a2b1450fd0f90486284e20e818e8b3318445eb417f82363c743088bd71cf212448ea8ace822308a408886bc82c7284c2cc8a1313f6287c0bf81631fe613447fc417f943e2c6408d8b85066a05fc80a4a1f9452362452d82c509822e7c39f8641083a287c3088ba503c1296e7b380e11f5128a658c8ab302362c6451484c1173e1b4c320841d0c2217c41219103001a25f2514cf7101c23eca509ca13144b0024239841b082e145c20e8baa9427284c7938a5b09a23cb2509c9fb1426051c1978b85066a28a47408add0452) (q (ReplayFast.packedGroup 6 0x1d7a523c32b22bd1d7e2da83bb1aa619c48ce875f0e6a0fcc52385d119e6083c90d4bdb97b6332c6ab4bdb9a82038c69b8bbb87e6095a4d7c0050006169c0e681cf0b5e01640b78532931310ac8d1497f9a9232644f38d3288eb074c0e68475131225fc03789910142268a4bfc1d3039a073c4bf80a112f526260e681cf00da026c0358a2a88eb262403584749313074c0e789af00de2622208c411178a1c960ea90fa824b07340e8812509d20482208c4110e4a207c0308bba94bf01840b847c5985e04ac64c472583021f1420881cd039e194440f816f0e4a05c23e2cbc508220eec1d68bea83032f1420891ed04e62f6c52f8009048607340e8823d030231a408f812118f20b8c26a8bed18c906063aa8a5f0012000c5e2841117de06043e24bef83b207340e8811f234e28c25f5c2fb16dd2f6e52f8009039a074465c811f17b606042da83bb076a0efc5db826d0ce206aa5edcbc523da104252fc3bb075a03d417d8bc516de104251cc061103d1d06070817088eb07340e78a5f013228e2208c81f178a075487d83bb0b6a2f1433883ad17b6024c0d181d504860ed41df87411a3611d46138beb04da104420e897c97d7343c5e28263012e34625edcbef17b62fac30e8c710b8231fa5f7cbc503aa018463885c10b7e187463f4beda22a31f25f5c1d3039a11fc05a4be180c202ca40fc5a7076a16bc1d6881e97b71a845e246518b4e0ed42d783ad01c2207a041c1d3039e00246a3407b80f60efc1da826703a6073c04186510111020e00383bf076a099c0018082901b203411e4bd7846a173a5eac0330e792f1603d83bf076a099c223c447176f0024328c05d1766169c2d78532888f074c0e78089000a001c041c6830b7d01ee0f283bf076a09a41338451010601ec61581d303a20ff4029407b83ca0efc1da826704d2114403d824303a607345db84471a16008c52286cd18ea1d543284bb783ca090c20e83b5077e09a41338451197a34cc01086d10d9a1e6c3aa8bb6888f075c2d383b50b5e0efc1d6826904ce020c223916f103f0cf46784647804e009465a4489a28613148ab83d28827008c323441198e242dc626423b8c3a207a0f2c3c7048610740e681cf076a16e42d783ad0d22115c24481e5081e104402c8bc300b20cac1dd81d3039a0ed41df83ad0222104c0708cc118622d8401090b70d9a31e43aa823b0165104e02c83b5075a0cf20f2c489076a0efc3488243083a0eec0e981cd075a07940048111016a30c463c90b716c1079620983bf076a1a4413381e504da17a42da83bb0d421734338864507c9104e2d785b9078e1a4422b83bf076a099c0ea83ad001e45ac2098a0a978705c419e44898d220efc1da848904cd285e0e981d100a51a463488a1700f6098c041824303aa2f0c00781111a26291463c4bc3878e333c6a74a178d22020c11087c5939a07b2348c07b01061f1420e83b5077e09a422385e90d211f161e385b90b5e100c22b808300f6285c3e24bbb83a607345dcc28501652ede205823f176b145c19580588d072ecc2d381cd039e16bc299868302dd2ece2da85a7039a0ed42dc83ad00b2146c19e4a1783ae003c08880e31a491f162d785b9078e100c22b808308aa17a41318243083a0eb450b81a30c0611845d98ce50f8a31ba5d9c3bb077e2ecc11a84090f22426c87983ce942f16bc2dc83c70806115c03d81d3039a02d420e85b90b5e0f1c201845700f6090c2309231142d2ece12187be8d23090c67787bf0d22075c00781111a89282e19e80588f7f074c0e88a0a8e4b1a0c3924691985e33bc1dd83bf046a343c8798cc28b3743043cc921e8b2315bc359829d2215116624b845708b215642f745258ef60e8e3df85248733166c1d183990b221a425d5cb7517032e040074ba583ae0bda5c0c84d046e213a5bac855001d2d761b1826693c30e244f0480f8946115a3b5c2a904cd0b56407876b05a9225644a800e96470f642654b1f86b20cf258ed211101d2a962548aa496132c2469a8c9b098a3542584cb091926130c69e4b09897e13046514b03804e1b32578cba70c092bb61bd81b295b72b6c8a64ae3998e478a141c28317c5275e4eb823c9033075435e84750c8a16fa3fcc7f910311a5690d86950c512b6600d81ec95af2b14819903709863c92562cac522723ca2562c4c50982410a559c4eb0a0a0f82555c34106122e6a552c2b101b51b863708215190a0112550c389054a0b7a548c47b23252a262a585030aea0eba543c4c111a92a0e2e88a818b960abc88e4a7f8afe1a3253dc4bf1821296e1ed83d90a062dd252bc1d505b9293e47688c90bb223c2377c6ef1639290e1268a44946b09ec52282050486083c0f4474184862912394c2e900521d02272c5710e51137e26f84e48b271ae42c944298d6610a21f5c6b507d5065e2438196818b00540624a2980ca2c0a512c06514ad27ee25f8fb48e831b145cc874104f608140ed8a44934b145c0bc499386ae0cf23ebc6d3145d1eb60ea8b228e2f11cc35585a50c0a0eb41df828688eb08bc1fe85d0844b0cd415b8761212228ba083c225020e0f7c38b859d0f5a11d45c28df68e2f136417689c10f5a11d46c2464398c21af41fe82290afa174428384ea844b190c38b81070c8603d43eb89a50042264c17082251d6e2da477649a5970a1b445ca90829327) (ReplayFast.packedGroup 6 0x16bc0b080671906134c36087410266115a3a0c1cf03a22df454780e514291b06038802d197a058420e842717e632fa34ac071005a32f42628c8282c301c40168cbd1886016c64181af19660b4409981608ca307944d641af802e10fa0b0c071005a320c2da85af09a632f426281ad00b6074c0e781d11406104421f8091002e004420e8cb3184200dc3b4402d80e233040388c830b6a16bc26184cd02c206b40d784c300e2074c0e780bf1886110400c802d19620c462089118835b074c0e781d1137e262c072897682c301c40b08cb8805b051c03885a703a616bc0e88cbf0a6614844f689d3005a28820b0c0710b5e16d42668c830986074c0e681d105922b344df8a0313fe06b465981610d2a00dc0d7d1bb184106b60388c83098616bc2da84cd03a20b2450189ff03a626fc0e68acd15b22fc42e48b8b02c3140418982c9098606bc3d987670da2467415b802d06da04ec0b081ac835f140418984af0962158c28b81af00b21cb4195870f056e04ec188876487ff0b44566412582223492053c1d3039e00440444071824a01c43a08651014e2ecc62740a78e8219440388059076a0eb4053833d039a073c52f40a7824a31cc1df87b107760ffc0538235075a0a1c4cd87bf0e82104403880590656074c0e886c119ca309413d80bf134225c401e83f313711b060e981cd039e093411f87550dd21b04613827b13462ac4526806b0f411b0612681d303a202fc8c3896f133e107401e83f30d81029e1ff899b0e821ec4208807100b20cac09281d303ae33a4614824d003e02fc11f89b50e9e1d5437686e9230e1074202842b014e349c139897c87ff0ffc3df499b8e82049469143ff802a0ffc50b47bf8b5e16e43a0806708ae1ec4208865100e2016409281d3039a073c1da83ad067a348c68f8ce918e605c48a28427049a000c3df47b18e821044328807100b207340e783b5075a1ec419e81710006337a3d8c7410ca235023a0c07100b207340e783b5075a0cf43af874088eb074c0e681cf08ea26ec3d88b2b00d229723d8c099013a2be2305c51708161034230847480e3049403885310c16347c20889dd00e214c4092860b1a3e348c208851719d21ec400c89af189e0cac33d824d225e1f34693841d0be51ec60928ce90b6a074c0e785af2232313c12687b1083a057a3d8c517024a074c0e6840b0f361b4c11e827317c2145c20587910dca074c0e88c73230e0314614460b824a01c4070860b189e145c0e681d11a46109c2058797217e048426a87b08f7f1efc61447b19a4a323c26084ac8d2316bc2dc860b078e115c6918411189e145c0e681cf02de0cac33d912f0be6349a305c51703a6073c6928531191e104469184c1012210748f340718a2e04940e981cf1a4a207c038805f0882347c21f899b002213546148c8f098212b409987b3235a31ca21fc1d3039e26b4348808880e304940388d1f1a4a044440f8517039a0744099812118e6135425987b30da2007c3058c2880e304946278cd51a4a207c28b81d303a210fc09980c518e630a400f80bf0d8e1b9c038817d191d10fe121824d04a633a4693801b087e07bc5ff85f3057612d434787b11a55277600d83bb076a2cba4e4c41d0cbd1b060e981cf0d822a2c4e480691689260600585be8ebf0ed41d6806506791cee162873a852f085484c41eda29a1b3428b8765175201620c0cc95058a33aa092c75f0b6a16bc2668981194a0494643818103da35045118c1b13ba325425f8acf235a3194099881e83db001408882971929060665283b507760b6c64482c713fe12fc64a8181000a0a5a0c0c1d1194a0b1c0e6811f02420b8c16981ec824b32941da83bb05b607340e880e11a82047c090812505c61354169818119120b1c5b48c9503db1f741f98ca8830307340e781ed095e12cc25f8517192a05c400d8a3900ca06040f741ed839a073c3d9876705720cac110816f000607b24c0c75f039a0ed40e8898101c227ac16282c919f628746a08c5f023e048451182e309aa30d450384af0f661d9c15c832b00b22ca428b8c7d003e4532503c1d503a6073c0e884c101d203ac69f896b003602fc3d58c7c93d703843af81d3039a073c0e889eb023e048417184d5056a1d9486084af0966130428b8d3f02e2031451c8c35234e31f24f5c0e1039a074408f8b47024126061da83bb05b616bc2da84cd0ebe074c0e6898119c20b2426189bf159a0ed41d6881f067a04cc02c8c6d0a2e02542ca49818b5e16d4266875f039a0ed41d681d1130227ac07280eb13de052419e8a1093d70b241628cfb0b5e16d426683b5075a27ac50385171415281e0e781cd1476074c4c585a70b5e2a6c25885330f6604cc368809518f927ae2d785b5099a130469f89dd87e62fc24c0c3b507760b6c2d785b5099a074c0e781d113fe13042618d3f018a30d44f589dd130200e41f98a6693d7169c0e981cd039e16bc0e880e702fa27ac62f814b088214cc50349ff839a073c5358acd02960524861475f8b6a0eec0e683b50b5e07443af82e3023e038464e8d53099a0b6c1648cdb039e0ed41d681d1067a0cd44ff8b7701ce29923afc75f17b528e60998a3897b734dc2da83bb03a6073c1da85af03a2354c2648c9d05b6467416484c50eca29ac4df8a030f0e0f4c1e8806b07ce00e462b8d2118611d7e64e8bdb024a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc14391af007d054e8a68c30824b453464e40838106017c03885b50b4e13ac39b40f788e646fa076cbdf0059020e40f920d21f6002c099871680c718442f7405f810603b4032805f039a073c07b8171081e0f841f380830266017c0e681cf01da01940b8840f18c202e44e4806281ef018c071812481db03b4041805f076a0eb419e83e1081e0162076c08300be04cc031841d07ce0ff405c865e818704ac59e86ff01d9025600980c28107018c07b80950b5e16e402f8457083a00b404184c513ce0f4c01080b90f0630bc5f286d68107020c02f806301ee10746438c99153e3272041c5af0b72017c22b805d02a61a0c041806281ef017c04a8063083a00b46a491cd186902e63a0802c812b16e42d7805f08ae018c5db80948107079404185be80c7018c02f802d0b7216bc0148021004a342c6158c75144604cc5e284570022016c4d6406380c6145c02c832b0d9a1d9464a8d1f056e0b2469f40639a6e16bc2dc805f0172019c22b813318ea02e42d785b900be019c22b8063005a009402c832b03da03dc68f40b98b6a169c0e685b918a202e40c081ed082209bc00281fd0a36335a137c02d03a6073c88c89ad19ae016c37741fd98a200b40c081ed033e31d402d80b91a66017c20e81d3039a004405a8c2b08c200848518406830316bc02f80b91a66314420e85a7039a073c299805d1a3e054c0b7832b0822102c4d68797002e429c0c082b682a7074c0e78005062102e662880b902a607b60e781cd147e07444f885b50b5e325426580e71615054e68f802d026631d401280b900b20cac07bc6cd0eca2b6a05cc05f081e02e436b8c748173017c031c40f005a00944c1914c80bf00b403180b902a6090c0f68c75004a03dc628805f1a86325467586cd0e7a450c69f40f780c607b463a80b9145203dc66b41ed97e602e20a9c063017228a466b802d02a6067c5f98c74835f01bc4b7415183a6073c0e881ad13b601b44b540f782a203da0a9c06303a6073c04886c118a102e620880b882a305f464a40f7805a0094365871902a102e6031844718a202e407b8d3f00c6347c2da85af139a325426982c903f903de03183bb076a09345978cea8173018c2238c511a3e16d41dd83b50b5e104405c8ceb192a0b5c0c0826e8173018c68f802d0776074c1da81d1002630ac64a812b035a34fc16d82c913ee01b44b94063805a0ed41d680b9145203dc03181af067a016428b815302fa00b46478107193906be05c8a29005a018c01283bb076a0efc1d68b510da21ecc59f8c87098212ba031c0b91452018c0998c6c80c702e401681ed00c606bc63c41ed817211cc20b41af820e31ca07bc0b901ee1cfc01683bb076a0efc1d684910f6606bc28b8b611abe30f20d7c0590ebe106207bc0b903a6073c1da83bf0122017c3e1843f035e001c13485bf0cf20f2a05cc0b90b6a0eec0e981cf076a16bc1df83ad0822024462a8c3d16c2132c65b80f718b607b4568442da3ea0f420f6c1d3039e02440168029004a31342cc8c3a81ef00b40e681d1084a2d6c50a80f715f502e63a7802d038602e4213842d085e302c64c84110ca21b043688d490f6613146a284af1abe15b426b852481731d3c0168475082202e40d686c101ee03ec07c86d113ce1e6c67081cd039e01843c9811103da1a440b8479399da11842048d448d831e8436041ad839e07444b689e28173104401681cd039e321c64c8061193a04440b8816f0a2e0cac3c981ad0172040c3d04475805a1ec401286d10f3610444bf84090816118428b847500b209cc19590d08f6331943df802d08221ec4014802118e23064511896d18de03dc12686c092db074c0e889f900d225d23dfc02d039a073c0e88a3713c603dc3d8c9e718f905460cf8151176a054a3d0c1d3039a073c3d08a3700d2265a3d0c1d3039a073c037806d12f51da62138d108ca3074c0e78411012200b4010802903a231546178d0f144633bc12686c101ee19423a7c147103d1d06010802518311cfe5f98c3a8ddf067c63a46518ca225ba05cc1d3039a1b44868879b04e6103423080b88d83074c0e681cf156a28ac03589908d2b028486841ad805a07340e8823f13f22ad40d687548ca3073c0e889db00d627e2323c24316e10ffe0e981cd03a2028404e896c82a700940cf8152835b03dc36641618dde1b1a092c1251a3d00b6038802d1991029e126823c812b004432880a68107002c00389ac80f7006c20881ea805b0ed401683bb05b500b603885b5039a073c2d783bf075a00b434a816118d2025403d8c430106076426981ad00d602fc51d8a3101320a1c53041ad80e216d42d78c8309a606b2041c071196601c403d8c43012a1a5401685b5039e16bc64184d305a22e440d6407b805a025403d841d00e21a5465e81d3039e017c0488c83035e029c1218cb318420b445ea914280f710740388cbd03a6073c65f8427084a310c6628091010631ac03d409580e205846348695005a32f42da81cd0b7216bc1ff8c8309a606b43a083d308aa115c3c48c6b19660b4456680950da10ffe34a8071005a32f42da85af03a2320c26981ad0e820f4c0f287890e7e0ffc621805f135a06bc0088cb318420b4490d803714050ffe0388c830d2a16d42d7802d09a606b40b08c69039a02fc3688647012a0ffc51841618d2a01c401685b50b72) (ReplayFast.packedGroup 6 0x62439086dd0e1e0e943f2836b05ce09e41988865123e23c44968319053e0d5c09282668823051c19a892d06ae0cf48778383123e07cc4784239994e328c1cf83eb06a60cd41268699102a2e4c13c82390eaa1d4c36690a7005242b477e8f57080f0ff412b43c183aa231443583c107d6051c19a8067049a22cc4558357067a0eac13343ff94ae0ffc20382d1121221c421f84b50a9610bc48181471aba053420888f6887f295c0eb88ff0c3e039c48388510eb646ec56b442f94ae16f42a9854b085e1a2c2a98a5710e20d5c145806707421042217c00703ae002c04785f31196093472643a194ae23ec48483530a6a0ce41d083331196204c14586dd00ce062a203c3ff03ae101c21785530a9610fc162902c887f295c29a85bd121221c41a9869910261b740c58067049a232c145843b86ae1a2a217ca5703ae411c81682c511fe105c2268ad6882f001c0eb83dd15ad101e1ff8a5703ae051c20382c5066a21c447b817d082223fc72790b115ad10462de800703ae002c2a9854b0d0a0e1c19e8357011e17cc726440783ae40b21ffc5bd03aa0f141ff840704d6105c14583570822152c345441194ae001c0eb83dd0821105e52b81d70aa61134208cad71e460b1c47f440794ae075c203824d1196237c1638625205623542a985f2880f075c70e43ff80ce075c7918a570a6a0b1c484887106a62c140c643c583ae3cb21e1c35705150f06462839f10d50efe13d8a4e86f7019c129837a877b062c1ddc6df072d0ed6827842720ad0ebe0ea824f1c76109471e43ad8c3e1dd21bdc1d505ea3eca188c955124a2c1437d42fb90fa0f2443c42f5849a093c71a404f809e447216fc4251c410ae6034806b11a10a2e0ea826b0bda0aac133426f8a4209765828188826b075409a425b83ae3bf479682e91e71032614e80c884a30ecc1dc82da848f12ec8ce422787ca44ec2bb8070841b0bd427483e507c6083410585c90bfa196a0fec1ed1b82372c1648d8c83db07b46f282d11b2107b616382c51b3507962be83d9092e06b203cc01103aa025411781a500f201561fe805483a73ef42e08fe083a340742e08ff4839f421c2e09040839b07345ba86db125507360e68b81046e1b6c46e41cd909e1b6c47741c38932129486f4085926216fa016c02d010906be01689e0835b00b452d4181805a2a820afc02d1511054e01684de82a300b42254133805a11f2097c02d0875043e016810e825b00b42d24125805a0972085c02d04b503b60168c4a818b00b453440c1805a0f1205cc02d0785026601683c0810700b48a0407b805a0ef2038c02d075d019601682de80bf01840dd8cdc80b30044893403f836e2bd40908319028900b6041805f039e074c016844100ba00642088086805b020c02c806102160194208809900be00b40e981d1017201c463b80c5185e1f1405f896f0d8a09343718cef007e083c03d407181060164030810b0da21e6c366875500be01c40328411013210740e981cd039e074420584090a2e05cc195823f048209441268247018231bc5fe807b0576083c07680c5183103b6041805900c2042c36286e30d961bfc04c802d025603b4034803e8183159402f802d03a607340e181cf03a2118c13e80a1013a0ffc4bd812d025604bc29e877d018a300a05cc0710106016403280610216002c20e81cd039e326436886cd0f361d5420584090a2e11840b9832b048216fc13980c10c0901660e981cd00b204945dc810a80b3016403880b9010607340e785170d9a1d9402f81730656107401681d303a203142088133044e2e5c15b82bb17fa054416290a919490546681920d19c904ce04181cd039e1b443cd8173065600b40e98d23191e4344614840904e604ac05983ff18e502e6041847314490266041809900c2042c0af8c3a813300b4041805f03a607340e781d100b2145c062817318260cac01090d102be09cc64040718172042c04181cd039e016428b8173065604cc0af90d102a61044360810b005a1b443cd86cd0eaa0264050815101f607340e7808300b2145c0b9832b03a2017c0e980c5005a08fc3e280710b6a169c0e981cf081201bc413898d21f613aa0afc6cd0eaa07340e7808300b2145c0b9832b00e20eec1d690d1219e09cc62681d7041a43ec17d415183a607440d681af02a104ce02c8153017230ec0998c7882a728a4041413382161b343b28755180e07340e780830a2e05cc1958147038631dc208851f0d82434411f828b06f62bb41288c7317ce2e6c15b83030571042e02f81d303a2042a092c02d004200a402f81d303a2031461340b9810601840e681cf024a02e40b841258a2e016205cc00500be16d42d7815e80b301648e4805e80b3016402f81cf03a6110409981d1018a02e4041802d229a054c63c8c57193a02fc095853112f1042e06280b880b3020c0e981cd00b2018408586d10f3602d4230914d081a3512085c08300c2017c01681d3039a074401080b508c203146188aff185d016602c805f03a6074406280b90249016602f81d303a2031405c8059229a31e202cc1d100be074c06280b90822042c195805900322edc4d6410b805a1b1438281530256042c0c0914d1a890606368879b0d2a103202cc02d03a2017c0e980c501721b1437186d10f3610441df83ad00b2054c09591ab05c645346a28c570c16)) (q (ReplayFast.packedGroup 6 0x1c00590591cb6093c37a83d507ba10c482843c1886a01342ea81d51e72093c217862511aa09ac8588f3108823ccc1e084250a9a24f2220c5a90b3e002c0978527083110be79c85d503aa255446f826b216210ba1e0c5bd1e62093c1e044358a96154c00586f5096a01342de81d703aa093c7918f330d160cac11f87550e9a1e1c39a91bd03fa479438f8f3087831a2c195823f193e47920aac089029b0aa4134404d94ae14d4003800b03aa01340bd85570ab615442ae83dd083205342f685f30556090c5ae806700fe06440aa88ff12060f0421a844109823d242908f0e888341ac2908fd8886b417c1128fe4878301342ad8a570a6a05ec2ab85510aba05342f9824303aa17b41558b5d00ce01fc0c8815511f620bc247800707ba075c47f8ad71212187c48385c5115e084410a80cb0de61e743ed85c311f105560058419000e0f740aa82d1058e3cd47988f331e0a148425f894e82ab002c20c83c10786055482f82c51e9d0556290815487873c3c1628fce87833d24162905882ab257c4a7893f107e0d3434c848f10221e7c21a84c11e723c3c51783350eaa1c6c0aa414d842601342ad8557000e0f7452b88ff022f045c1e18a7313e5045e837907509863d02026ca57000e002c0ea811707820534223844b088223fc23e82a704d609a485883b106ae447412e854d11f60224233804d10a223e407383c91e8111f652b8447088223fc1e0814d0896242408b88cb049a11f48428e6f1ea61304858907488fb23fc003861f120e17241ed83c3098a130c837444188960f040a68a57088e24241a98117041e14d4003800b0aa6152c12e832b0742232c047824d088239bc582818d0d86486a225c4470782053422585530a9617cc23e83a18b7a0d5c3428387074111f61e0814d0622112e1e0814d088e045c23e848d08960f2c2a6825c891b295c47f89090b52167c03381510bda119c2e2848c88fb295c22388ff0782053448481170bde232c23e85c5049a1236428890701ce187c1f5444b83aa0a9c225447d94ae111c08b821911f216a41918145009220bc249802b11fe0f040a6890906a614d42f788cb0b8a093412289070196187c35f86f288eb0754225c35704cd111e1e0814d022e111c225821288cf0c8c003800b011e022415380492239112e2d4859f0b7a075422544638bd209aa223c61104250f0608b8a570a6a21c422383c1110e17142e3888510ee13f4231413d81d204f2231c30d0fa2188458e4447822e16a42cf85bd03aa0f04223844b8bda17bc2a68151054e10ec133444794ae084c43843c194ae0f0208bca57022e05341e0c3c110e10ffe1b281d50bce07de1558268829b001c2aa855907ba295c00685bd0a9e16a400583c111fe240c0fb83ab07660ee434d814d067a19dc0b8890b0786039c42881410226045447a89010cba18f4255908687873d045398f4c829b153c52b89030aaa23fc003855907ba0034005814c87831a6c109c213058a29f2109cf37058e3d4a0fbc0070aaa15641ee8a57001a002c2a788ff120607dc0a6c17711ee053434d8fe91fae131478641f794ae155447f80070ab2002c0ea835b0d3609a404788cb049a389c73784c31cd1045e52b83ff022e152c0fb890910e222bc1a981c70422084c52b89090d6a14d42de86850d2e204440a87e3172609e447185f90c1224121d0c33d028e0e820fbc3c1022e152c2a9800b0dea0ffc29a81f70422084c0ed83c30be6237c43688d111b2071c504834d0d6a14d422388db0bf217dc46488d304f609e42b28483080a2e4c3d38466888f0d34246860921b61f7c13c915d11921a642fe82c711a6101482b43c3800e002c0ea83570516022415483cb04d107de2de88c510d60d340fb83c308820d5c3428697070e204c19e86dd028e062a220c007001617cc0478e588787019c12683c311550f0608b83118a9609762de868a83ef0b1416383c083db120c2028466822f0ffc52b8535022e07b40fb895510fa22ec47f81db058e235479b825d0622253c2a683ca84bb0d4c1ab843f028e097221fd0ef067a24541c181f311d107de0f6811703ee3cdc11c842f9e6212fc79a4239800e11341ee41f783da045c52b83ff0b5214d4163890910e222bc35a83530c3e08441098215120e07dc47a82d30bc6192c480862d121613bc2b58239058e1fdc846824d09ba063439387ba8473071c52b85a90a6a062432986dd10a20e94089837f112107de1098211038e0d4c35a82e703ee0e9436e8657031107b608b8a5707fe0b444848871115e23fc30f80e70986131448388510eb646ec826906f03da07e489541ed8b52167c121824d0be6054472f411787fe295c11c8117115e21ac07588ba822f295c108821303da045c48480eb12a9045e0e38a570b5214d40eb86b506a61a644048811102a1edc3f18b9306d610bc16282e711fe23d40738851022e0c64089880112020be444880f50ada13bc31684dc885f418c3088609120a03ac4a841ed842a295c438887d058a07b48dd90510823130482f423994ae001c1ff85a90b3e075c00581d519463d4c79c8ca70782084410982151b3608e4438888710fa076c16084c710da20545c9836b04f20cc4437887503460a7c1ab826702a22b9a11cca57042a366c1098211194e3ce47a98ca30a6a075411c890912aa076c16088df0822) (ReplayFast.packedGroup 6 0x21f44aa90050586075c7fc853512a2064c46a826f0baa175c1358a45127a019c85884450102403c80d90151076198c69d426f809a05544aa8951032623540ea90051e3e044c15f82c319fa33e40eb8ff90a6a407c34c85ed102a1534229825d065611d45e4828905ce2e4a0c9c1d5048617642f7901e82ab044c0ea804d029616f40aa90b1059a25541a6853510fa019c1bd814703161b74409826f0abe097422981930c42254c0e386b50d0a0ce434b83a112a2171445d830903ee235412483a50bf209e447441f783aa07da1d0c06703aa176446a808104d220ec14f8d3b04f623a21bdc04d022609bc0aa825d03aa16f485882cd12aa18844a985a90d0a0e1c19e83b1047619c2137c19303aa01340aa90b1059a044c4aa862112a6153449e826f124a14ac29383a120023ffc7d5837b0bda27b42e281fb11750e8616483351e010dee0ea8fff200610947fe426f800e002c0aa814b0a9a023c0c981d5009a42c4166811312aa18844a98357025e17b42e288bb0a5610fa0c9c113009a075c0ea860d1fdd0556003804d03aa064c2a69121059a0f2c0aa41938296044c026853503aa157c20e819306f6255443e834d02aa1754221844d07423c6c1378f188743044c02681d5059240047ff86411ff905560aa8113009a075413588d5072e094c164900286f7044c02681d50c4a0b34443844d01d609ac1cb88de8327257c312894e8297044c026800703aa156c1ee814b1ffa403c1648f168297001c2ad83dd009a07540a582cd127a109c0c982df82aa390a0c9c5510b7a064c0c88ba282ab044c02681d51c360b2471c414b801615442ad8419022601340ea81419ffe40541648f188227044c0268a57000e07542ac855507ba0b3447f4113809a295c00381d502aa23fc089855b07ba0b32089ca5702aa23fc026800703aa0b7c0aa8a57000e003443888ff1212013400581d51206157c166844d089e0f6c13588cb072e039c428811302e222440a5837b1c61044e0268a570b52075c0ea8113028223d41808327120e187c27c87ff1ff20bac80243979e3a094c70d4141809a295c2d481d50282051408a804b120220bc25580691c7d0b7e89082cda306402c80d84c51e3505562a5825d14ae155c43885530a9624240aa85d5074217ca0aaca570aae21c42a988fb009a001c00581d5025e232c04785dd00de3902097c00700160754135835702a9013652b85bd000e002c0ea804d0baa0b3416f824f119609ac097854b0aa6155c21a412f83aa01342ea82cd14ae0b7c12788cb04d6019c484853503ae23fc858812f11f615342ad808115ae21c4417835304ba0d5c13483ab053e0aac19e88e3120a051c13d8d3a825f075402685d5059a295c16f824f119609ac47f8067121204bc29a841d0bae24141558269067e0d8c1ab887111ee0cd40c587210dba1e2c40983970c3e241c2e285c3115e23e41e484f709160fb410a841685bf0b3402685d514ae001c00581d50ab2153c2aa814d11f610641ee826b119609541d742cd825e0b14163804d0016093c166854d078a0b7c7a4841b148a11e42e942df825e0b141668559058e156c7a783c50a9a1074026824f0582175429a81d505be113c13588df10da236429083bb03110b7e12782c5058e00340058f4314660f0c0bb91e123210b36026824f025e0b141638007059a0b7c1e083dd1e86109421d85170f9a0cd429583c28877013409782c70baa053400383dd058a3d0c212855f127e06447a7852107850f0602685d5059a05342de80070016075421d42df809a0b3409782c5058e075c7a48f2d0f8614a451983c2859b0134127812f058a0b1c2ea800703aa09ac1ea82df11be175c46d83c1059a0f7471484311e850b360ea85d504d6155c436800b0dea0f5471182b9105a0a4438f82cc8783075402685d504d6093c1ea812f058a0b7c46f82c1058e14d421e84250782155c43683bb03190f0600383dd1cc10b7e02680070016153c2aa841907ba0b3421e82de859b388c2188f3c825f01342ea800b03aa0b341e0812f0ab2153c2aa855d029a10641358f33049e10ba1e0c2cd009a175452b81d50782154c47f824f119609ac222844f20963ccc2629058878301342ea8a5703aa0f040a6826b049e232a1e0ca5711f60b3402685d5000e002c0ea89090bae177448288cb055609ac13483b106c60d5c438808904ba152c89088ff0782110479943c183aa01342ea8a57119609ac2d481d701ce21440a280cd009623e41e49025148a3b1a166c2cd009a175452b81d5049e232c1e0841d0a9a156412e832b06ae43a41348461053e0aac30143c183aa17541358a57000e23ec0a684251212175c48282ab04d20d5c12e854b224223fc798905109864132166c04d059a0f0421e8e5b088f0b4470f443d8baa095421583d487830b3402685d50b7a001c00581d5029a0f0421dc54b0aae023c21ac089055210ec134414d800e002c0ea855d011e02241b2814c87830b3400383dd009a0f041689051084a104449e42cd809a175429a81d703aa10742ac855b0aa60f0416682d120be40b41278a45085e09ac0338081089e4144260866315de20ec69d887c885f2354075886c825f0f04168804d0baa16a42cf81d5085e154c82f9059049e10f4097905104d62a1a217c3c1085e0b442209058885f0f04168804d0baa))) (q (q (ReplayFast.packedGroup 6 0x1556157831700c9154637b80690e55152e35082668a6b1aac30041238c46048a10bc0ad061d00ee307803b042d121e191823488d3121c5934197890e065c86b84688a53159c1bc86330d52339c333418b8a920d4c0c5452581ce150c0c3448f8786123c778451d8bda44dc2f8451b85d64692192d0bd1ab20c948c5873689f3260409644df892613fc01c830b01ca43f2064cc450f6a032226bc4f707924432269c3710365113e31886a885eb0bd471882531f650c4627c8310888312ac2b1923a88770ecc06f43278c460f240758f4282870c9c28a814283830e140e0442f8b0e06f21e0d0d30f550ef624f8070875f1454193867085df18f435441eb8c92462a064c495019104f6185813c82470c34334402d803608241058ad903d60e2401640518c2217fa01bc32506420c6c19383bd089e10bc2d185a10b0a160c2be812300a200dc42983c10b860bba01bc5bd0cba00dc07d8849020a217201bc1d5075e110401b885110ce10ec42e444183aa211441e843b105d0ebe015804d077204cc06e42ef80560ee442980371062277c06e4051885e0c6c22785830b7a15f432e832702461614003832506420bbc0288057075e2ce2177c1d703aa110417784170ff23682220c1d510a623d407d84408997144424c8070885f113c02683250cde119c03843cb879610bc412448f85da446a177c2ef22ee36b2219c00d000e002c5d54123801a047c2c0812285df075c21982ef1bcd07ce0f98852889f0b2c026866f089e01c2246c341069a24b2236c8210e623242227d1930b860f82222c6170b9d10fe30b8602882f105c6e7443d836e047a1dec2cb064a10f445c866d088a10fc193884b03920c84457831b11620134006800b03aa0c04038856108da170c46086b9090e11f409188bd077a13d421a813b0c7a1c2c38788c717ce1f1c2bc8587083622fc445844f0a3a0ddc0d8447d8afe17fa236c00703aa015c0fe443d888a0c8419288af06360c9c233843c888b10fc1908325115e001c18d83270a0e144402b844488cf126424d85ce889f3e6c7b682c71f0d112e25485fe888b212c00681d502460ef4220cd9f1b460b1c6d5443f859619bc1908325115e0c9c18d843d07ca19bc192832706360c84457843d009a01c42b0884b116216042bf888b118e03e41bb843f116a170c2ff443f911600ac1f380390b9e20ac53b8093036a1cc44108420887b013403885bd0106265442588b1009a00340ea8071010616142be88c7023e03ec45e843b8c7a10d67c78f75058e3e9a219c2ed05d2376a217c03b10ad106648c8903056624a21f6c1d508320bac1f68dcc8833075c0ea84179b7e0b146c743ed858a0bac6ce43cb806e00f441a43c58afe1a121a2c8af11f221c447f803d06890f0e17482eb1dfd0f06458803d121d0ef645880ff117903ee07d891701f2227a07dc0fb01fe224a074c0e901ca21f21d7c0af211d07ce42581f3109d0d16428834511ed0e1e1988573070d0e960eb8317242d0e8602685090c2e01c20bfc1d702fd0e1e19a837b83621b5435443398ada15cc4ae43118c460c34332414d829a0f8a16fc38119e90b0e23d83e5057e16f400581d50aea16042bf80bb04e60b0c16f900706220cac12086850e9a17fc34787d50c0e1844832824f0bbd0c462de868c85bf16f41748b8f06561a32161c4e7029a0f8215fc5bd03ae0f942ba857f057e17fc152828707061a3215fc6ad0c0909e61fc807084df00340eb812102aa049c3028319242d0996150828684bb01341f183e10afa064e236807082ab00340eb81211c1a049a0a6cfa303ae3e0c0a6802307fa36b20a6c3f31f2e1b445cf8efe8297093433e414181d603a44234113854e4472026c193029615542a9814d02aa17cc089804d03aa050411cd003203e0b2478e4141829a0554005814b0dea154c089804d03aa094c468842b0281064e003800b0296154c2ab814d02aa023c02681d505bd05560a585570aaa154c2a581130a6a16f409783570baa17b4145868500ce0e1c19e814702aa17dc0c9887b110e21e42028565069a1ef20c9c155029615542a981130a6a0d2c0c587230dba1e7c40983331286252c2028483086505560a585570aaa152c089853512be22041a6880a829b052c2aa83108297013400381d5029615641ee82cd02aa235434d814d04d505560a5855903aa013400383dd0aba0b3449e887d0016090c037808f05bd052e089804d03aa052c0aa8f1f0326097421782cd216208e4135425d8326055402681d504ba407c11c82cc84bb075402681550326094c72190b10599064e089804d03aa0554802814b1e3e0b0c29a895510fa09940c9901f04a61774721893d0a9a11144a7901b202a14841de419384ca090c0c981d5001a052c026815510fa40140eb8ff90b56002c2f9854d08a6110c4a7901b1c86405412e852100d20cac7da883b172e05c415880db036e3dca132c193022607540a5804d02aa3c7c43e80e510b6255480282c303ae3fe429a88d504de407c34c82390bd2204c807855f127a1b741328e4302fa109c7da85292029099643e806704ca119c0c588bb028e0cd421f892484df23540c9860702260754003814b009a055478f887d01ca216c0eb8ff90b52002c2ea826b03ee291485883b11d6a403c0a28aef019a28320c9c11303aa052c02681551e3e) (ReplayFast.packedGroup 6 0x13428684cc8173012c0279117006e16f432e862d009a00340758389174a03d40908515030208c405c85770b7201c423581af12ae14cc0a38350835f003409080370a7502e631685bd0cba445c01b804f009603ac0068389174a048428a8181046203d4026868d06b60cf40a38351017106061c48ba501ea01342de848100e215dc346835b067a06bc0c0814706a2259424a8844846316f432e9117006e03ac1c48ba501ea0714027862d04621a341ad833d0302051c1a8895d12c2259427785370d721102118c00d0b7a445c32e803701d60e245d281210a2a03d419c81c50096013c316804d0cf615dc2dc8071093611ac299814706a20d5c4ae892f12ca14fc27783710d724882075c04b222e013c01b85bd0cba01340068231074e0ecc1ad8ba50d1a04842bb851501d601c2118c04f009a14d40e3c6110d3d02e626689568097445c02780370b7a1974025868d06b618140c090de809716f432e804b07121812042c8e3115a071c14d829311da0ffc464404b809e19ec88b80370b7a197431681d7174a03d4025808506720dec05c41c791ce2aac45640b9925e22241b390df07fe0604470823711e502160ea9117009e0b6401b85bd0cba18b400680070016225444f88a910d222441b9856b06ce1aa40328817010a222c2aa90de810b0a2435983731556072c1cc88290562228a025c00d0b7a197488b8037174a048407a804f0cf618b404281d700161d6c0258230810b02144ae88a9125e24ec2b68371029213c40d884dd0f721cb2042c28b038e021449180b9112d071e44f8927017305241a84085801a001c00584f105aa22541b985470d51013e88b80370b7a1974316804d001a1a1c3428381174a03d40908515010a16e4027816701720a2c1f581c71272256c16a88a687d721a443f828b10ee0b5632984f10a8d059e0b38b1e8517162c14541c7809e01342de8685222e003432e80370d0e0e045d281210a2a02142dc862d0a9202e40e3828b8b1e15ac2b7828b1269071e88b85bd0d0e1a1432e8381001a00dc5d281210a2a021402685b9017215240e3804f0d6603d431681d705aa0dee1bf865310421cc40da80930c110b5644f889b06f6225a05cc04d0b72170c86f404f809a16f43429117001a197401b868707022e940908515010a16e407a862d12ba22a44b4894d0ada071435a80b9067a264c1d9833f06aa0d64470890b111215241bd893b009e231c18481db07d60b54880895687d717642e1896486f713c4242837a81731ad4026852f02ce02e40388889127612042a484f106f72b943bc4357913225141a8c33906fe0dea11cc5db0bba258a109c1d5042608e2145c94911362534278842881d7185c1ab4085a22e16f4343865d070200dc5d2868505162f34042800d01d60482118c0b50c1103ae01b85bd0d0e1a141458515009a0d4426b823107660d5c30b85c300e224cc467893911f215dc1ac887701d601bc2ee862507d508c601b80650c3208c226bc1d513550d4602684cc8463145401b804d067a0194297823100e2173c200875a810b00dc2de81d5010a23444a183510b9226ac26b423184621d6a1abc04d03ae14d486f82870aee11c4038428b93260d5c0b3828b024a04ba26bc899128a22dc47d88d1038a0ce41bf8309052619a21f5c1c707d6255449c894b1286135c4b4438f871e0e0c34346c38d863afa36bc57b070a05b40df45798d1615e434346d587020be2352c19d09aa03ec08288528ae715cc61686a48d873a6c75c8e8d020e3aea09cc54d0aee441a046c08d0a02352c09c46c1866a1afe163877121511ab632d82c9058e386a34cc7872182270a18fc31f242507961f981e484ab095421591868d2b0e3454a4691a0360b248004347868e3bf47ca84c11f410d1e1a38ef9098a3e4a2a3c81d0f7213721a3c4c3097e3bd21a1c347166e0d0c5bd434786a20d341a38b2c898f131c5ac83491719131e1a8834d166104f609e8715098d0e7e31280eb073d15062a386910a82150c54946918a8e2a3c2a48bd88a8f14fc2a2854715391a0e0e281c9161227ba33ec0ab171119be0e587ce8cdb156433645df8bbe07f216cc36105b119b62f2845489f7071424544f781ca039c47f44d7890a1acc2b784f6827b13ec09e448b891614fc26b46698d66442227bc53f09ee1f243cf87da8cc73cd479c84bf1e61197e78d8f4f058e3cd232dce430fd2396a16cc32105b1194e1bf86a887770eec0c546518a0a141c330464b882a057c1f24551852a1542307c499094e02d20f2c3e303ca0f82306c01b0fe9064e23d81928c17000c0964583893a160a020cbad0081182686f8605054a2b4a2f3c05d02f1178e76b8edb012e3b4a232cfe71fc6025c7ee40a5803e02fc05286c4866f0d0415984650ede0cda2efcad7042a0b3207fc30701fe04e22e3c383018916e62bb849700e10b5631284c701d60b52288c5110ce116d62be81ac8353005435e91bb0e3e318428185530afa06a403845af897e29ec16383d1159e1e143b387d3056a16ae31c86288b530ad453a8b4a8b4f0e9c1d9828682e305e40b88359170d169628583da8b0702bc3d74567858e0934846456387c20f941f884e700e10bce5f182f3071a047a2afc73d03bd07060b881c102ed157612689d081070f9489d8082885f0e44217444f8ad6113a177c56b05dd)) (q (ReplayFast.packedGroup 6 0x23a214dc85110b6211c1cf88648527218442685d910c90a2e2de857b0b0e1a3213ac90710e224241a188ff0a860eb20a0c037060221f44aa89530a9218843ba40e9828203a442d426f806e174211cc6ad0cb6111c71c40c58b7a0314153868706ca01920cfc1d5074e2c52036c06d033e2342118c1d50369056e2de815d02b61a32046c31301190736006800700160732113c86d11960394426419f80da067c43642119dbe3b5c2138e12835f093c71f406d80da01a40d7406d904e01b443c41b5872e09341278e26836320c4159883282ab16f40ae8154835f067c41b414d847205320cfc2b900de20b20c0c82d007221320aac15b0d15053646d85d711bd04ee14f82a708ce10fa07fc6170b6219c487585cd01fe12641508602824f003400586770cea05da090c36d066d0416173920a820707b429c89a6820311c400580b70952180a069c47100160a0406980b681ff185c0eb81d50b9a172c200823481f7002c059849d017503ae35a890711fe224447c861f09f5021624b849b0bd9020e15182868093012402683e307f2020a025c44907b1012607580490096075c04282fd07c603fc07d80370a2103fe3188639124103ee4b3863d1239021602585bd001a021409340eb8092012c2de800d01d60554093812111d60c640a18687124e08dc05c88d681d7257402681d705fa245c319895907c60f9423d84ca809f0c7426b404980920ce4025800d03ae013c81780eb024e3e3c07d80ff020a0b9442e895d0ca62074888823109da1454333895881ff013c025800d01d6049c7c78049122e1a941f18513046103ae02581d70b7a003417e808582420c640a1868d001a0604090404f8092012c0068085009e06bc0eb82fd122e03fc0818a46809f003402780490096013400381d705c6049c075814d01f20414174885d0202041c0cf90391d8a0f741ed841d093e144c5fd8071207e14b423b85888203012419c804b010a0cac00682e3024e0534082895d0ca6208439881d503ae0ba47fd810106ee071464886cb21a2429c13b813b056d06061f18513044d02162de868d07c60fe4113404f80920ce42de800d009e060434381b1024e248448b86531042208c40b8731121a0e1c352831f11ea0d041bf86b3038a0cd4648809324260c04191908f172609dc04241b18b7a060434685170d0e013c25a8049009600340eb82fd01ea055409083190a1e0be4338836b036206d419a892f11ce09ec2b941b58d1e075c0ea8ffb0d8241220d8c339038a075c0ea835103622574479892f12ce1cb45f386b709e644443dc84db09621ecc3b382b506820c345cd866504ea0b1c7fd4181809600340c081af835e049a0c0c32b009e012402580ff009e012c0eb82fd0092245c352831f11ea07545cb8ffb058a3cba09dc2bd058219a207fc33903ae0bf4490865310421cc41bf8f8306a206d40a3809304f603fc472404f8092012c00682e3024e013c4ae810502760cac25a8fa303aa3dd42de8fa7086a430c35f851713b104ee0ea892f05660b74485404f896a16f40ea813b1eea0d4402786870d1e1b047d3413b83ae075407c810505d221747fd831f05162402027c3390ca62084398837703ae07547c18f7506a206d40a3809304f6013c07f828b11c503fe0eb83830b4e0cf2027c1d506aa0cf41d482d68093012c0eb81d5113e22a4027889d03020bf444983790c7a0bbc40e870f009209bc108884901f613d418380ff02763e0c7ba8215058a222c448831d1355084602588a9009e22740c0804904de227c0eb82fd11260de417788230c7a1acc18f88910526075c17e8893060607546668f831eea0b045c98275048a0844447888d11160c8c2e34293913e075c17e88930c7a07541748ffb05170b14247426f913e075c17e88930c7a3e3c07d88490a1e08c60eb902f009a44ec16180708093227c454804b03ae060417e889306f20bbc411863d009e227435985bd001a001c00581d50d0e225411880fb10920c7c448834106060acc697902f200e2e4c14482450422223444583ff090e0124451829d1051089e0268226846300340058007112a075c17e889303aa3e3c15982dd1121060602585bd001a001c0058155024e0484447831902861a1c44a8237111a02e61ff8600809f22a444f804b0b7a00340eb80b9009e1a3445084ab03020bf40d7d1350285060644f800d03ae049c449863d20c203ae82282e91f4502e6454889f009616f40068687114e02e401b8143024e224c31e80eb0c4a135c448414383ae1b5205cc8a7113e00340eb88a50c3e18c405c80eb05be049a075d06703ae412417e8fa705d2224a05cc00d03ae048442482fd01f63e9a027c00d113e22a4003800b0cf622541b9804f114a18c4227881d22220c4452b8890809f22a4006889f0096075c027863d11260bf41d78120809f075416c8891001a002c003867b112a012c027812711260acc7c780fb10921af40a1404f9152227c2b5800d0016001c33d889506e61aa441084ef0d66012c0eb82fd024214540d7826e809716f40068007001618b432e9117006e013c02580b9113e22a42b586b301d6227427781810cf622541b986a9104219ac0d7c577009a16e403888990902127429f866f1051060627788a90ad616f434688a106b60e0419e853709562e940a3852301ea48e43e040eba22e) (q (ReplayFast.packedGroup 6 0x6b428485070a0602ac08e8195083203a4093842f01ea138c30183ff046e0414175891d10a623d448a86230db5037e01c8049011a14142c080070b6206b402680ad0016039c33a841b0cee142428184ed015604740ea83b90762037c3b5802b01da0c740ca823701d2049c05b842f083203d42718433026e1c3486e810105d604167888f4b0a423d42080c8730df62432073c039015a02ac30240d3909a237c09e88d4816f0cdc33188d4811b00e405580490b020134080807080db0034005806501820ae40bb40398092160402682df0072142403882d700da012401c8509022a04742c085bd061e1964275406d809200e408a828e8097079c02485810b7a10bc55e8686807300e416f80490b0201340258367011a1a7c036865100e10236283825c80db186c2e5404b80720b7c0aa804a80d3140c036404b800e014c024804d0b7a075c0ea9133131e0ecc1d8804a80730b7c003805300921604026800b03aa00e4044808700d20aac2f484a104d201c41d88507058501a603482a70b9d00e60ea82dd007101b663184c9086e0f62034c00700d100ee0eb81d5007500e601c808d000e0b7c034c05303ae07542e5803b806e2f5a01cc00705be01242c0804d0072140c03884a1164500e601d80690486047416f80e7060e001c0748337011a014c02685bd03ae075401c83a707520e141c882350d0e1a7c2f2806d0d5a0d1201cc0e900d201242c0804d007201c43098230807300e4024858109c206f2046c03905be01242c0804d00160eac0df808d055e0a9405b849b00e2031e28385d0811b00e40248581075606fc16f804d0b96141c069807080d7001c0298a8280d30b7c0358069054e0aac2e7406b80760b7c0038053023a2334467882d030213fc52b886d03ae075411388cb1b1e36446c68c1d06960b9c159858d0d9101a616f800700a601242de81d703aa09ac2a5847507621a74025c2350d0e07ac2e8403b80720b7c00380530396047402485810b7a075c0ea885310ae2094423804b109a09ac2ea806910a20c0c1a5803b0a9611d41d8869d10aa08d4432836d10961ad41998299176100ee14482a7053e0aac42581f300762182034c1d506ba04d4133404b90ae20942498847000e014c0e58069009601ac42583cb060a0232035c1d703aa0c7409a8234809720944238069052a090c42b8493000e014c0e5885102420f2c425804b223a0ea41d88037037e2d9c431809310aa1adc06386d90305012e1d982a116ce10ca01cc2df000e014c08e80490b0201340eb81d5028e01ac01b850700e2295c01c8853104a211c428830306960414121829500d204841e5884b0b8a08d415088610766213c35c8375100a164c074804b0525041616f806b14ae041201cc2df00d6295c024811d0072041614581e7006e001c02980e507fe044c2e740e5800e014c0ea88cf119606040fe40cb8a0e00dc33840398b0201342838071090200dc0038053039600e447c88f510e220bc16a830700d2023660a80ca807300dc0a3800700a6023401c887700d220d201cc581009a141c038824300da125c2508349061612040e5831f09fe039401c806906220c4c1f6887b11060b9c17586490b222222072c349028e209c420883901ca1ae419b81b102da20fc29e8565221e0622046c3490616001c02981d703aa041418f8121007a00e44158827046a0394144808c824307541888d65058a358a082c3490616075c4878877106a039414a808d987e0cdc70e82e7100901ae0a382df000e014c08e85bd03ae0bbc17c806b15020abc1d8831d0a960414090893710ae243c43b883511f201a40728337011a3872090c11d05be051c17782f900d6001c0298a81063a16f415783b10a96041409088631086221417b8907052a137a090c11d05be001c029814705de0be40358a8106020c742de82af0762152c082831f03961adc27e81e30672209415e8851052a048442a816d10be14a4433812705b21884432433983ae075401c8827105e039419b808d1c3a0934789433783aa387c1268f14811b0ba4175808c863f214c418887311ea03941fa41e386260c4427e86b70396078c41288470926032a189c1d703aa36fc1268d66862307546e0824d1ad1078e17482eb15450416003805303ae075446688dd119e089c465884d030236346c78d91058e0ba436d406b800e014c0e581d5118622c445a884b105621ac35b83130072124c06588ab00d609aa065c1d7069e0a5403480cb1ace04146b4406b8baa0ffc2f488c5116e15141a9833300d6078a17cc2df19510bde0ea8843110a01ac034894108c62372177c2df0b95065602681950572066a172c1a30c050a2e01b81eb009103a6074828b10e10b7e0248581009a14141fb807085b321941dd8846823b01242c0804d03ae047417e82d90a0a070c03842d9809204740eb82fd07160bdc18b864d0ba1012e02680071236012c34f42d788de0f8216ac02b007a00e4457882f055a4472161c1130ba1012689d804d00920b063f3807081cf21cc466890f122a20c424980e70a8600e42a842bd908e2134034882484b7188c12d41cb83960af215fc5f70b950af60e4882485030a0403242b986ce0552140c00b050246c2145c0e909ee2142024c0490b7a16142bd858705161a141c2835b067a06ec15f423783ae2b5c49288d5046e) (ReplayFast.packedGroup 6 0x3d62de875881af00e4024800d001615d406b40dd8142015e1c18604807700ec06e805700ca012407580c701db0134222807081d702ac1ad80a081bf0d9c0464057806e0ca201dc0df000e015c01d85cc81bf1abc1d380dd009201342de80df0cb2141c30b811900e21a7c05540df875201248c585d081bb012416985d081af2f0c050406982ea01a40af40d183ae001c1ec8ad703aa0b34331865f018a0f0c1638893121e42ec65385690915033e35b8270819b003408f889111ea23fc42880f9068d03160ea82dd11f6244412d8940817314142538070814301242de857514fd021628385090cb2047c559406d80920134042806d0132141425380710afe02e4055408b9126244c05088e480ff123c0a78f3a80db01b4042808b01ae0124026807f0b96141c03880818afa11f203fc06d010a022c06680cf0092035c02683ff015601c428385d10466142403f850314ae03a4040854109da00ac03380390ca2067c0fb812f018a0cfc2fb80d111fa224447d89090ae203aa068c00707b2075406e80d11e2e474479840dd90ae21dc3fe893281a30bec0c6871d0e422f9c88880d1113a23a44a38925014215c40a484d281a30f2407640cf8bf6033a045c08b0226037c1d880370cc207da045c06d010a022c2c180cf01a2012402685cf0ba20ffc28380ab00e1022e04280dd00720124026800b01f602ec2be808b00e103b6091894081bb0aa453b80dd093a180a06fc113006e172a045c5070115021602480850a0a141c003850900a6022e04585d0819f16f40eb81a3071e1abc05cc3ff0bfd022e2828507022619442e583b103ed021601c8049009a075c00581d5010a0ffc1b2808901160a7c0d182690b76026412e408b809201343018535013243aa044c13301690216036804d000e002c0ea80ab00e20214250808b01120d8c3098268810b0134055807100da00e40eb800b00f6067c0428497016a0b92046c5bd0d0a059c34340858016075403680ab00f6001c044836304d2013409d807080f705442f6406d807201342de81d700160754135806d0bd217ac055808d00f601c404280b50c060e3c0d1408d80f60232055c0490b7a15d41e2408d83aa09ac03685eb009a16f415484a308ea15e4038407b83aa09ac03685e900f60122036c1d504d618440ea826b00921474036857d0c0501b6024804d00da01c403dc5070a0a172a036c1d504d616f42f683650276152a025c039001a002c33b867502f100e60258039000e01340248581011a01b403d80b680db00e402580490b020134036807100f7129c1f0406d80ce012c036808d023a01242c0804d0b7a001c00585b109da140c28385090a0a0f6c055814702ba033c07a81b90172023c2d9802b01da01ec07480df024e1504080813710b2218c423885110b60c9c42b41018e1a34b486e8803030e21c4442812310f9037e01c808d0106012c30240b98b7a012408e808d0096141c06780670072020405c40cf8b022acc1878658817301b4055815d0092142428181d5000e14141ed804b144a01342d8845505ba03a42ea81470a0e13b4046803901ea02e453b866d00560a6c09b870d22ba437406740b98072023405581b90106012c30140ab8092012c04680390cfa2bc2025c08d00da1b5c01c80490b0201342de80070016127405b804b0cfa06fc5d383a70d0e44cc09c80b9011d012e003804d0092160401c808d093a02dc04c85b500e201b4005853102ba138410b804b0d2a18041ff866d011d01b6080804d0092160401c806d093a01c405580df02b5040602680490b0200e4046806d093a01c4055800d001613840e040df89c2085a05bc0710a1202da069c14d1279033e52b829b01d2034c06784c7030a21f2067c1d5059a14941258871110e2214311869280db023406780390722012451380ab0b02013400380df14ee0ac4076823300d9039e33184c3098a413206fc0cf011a00e41c880830c05033e01c808d0b7a1a341c280830c0902de06d80d9055a03b2041c1d7010502ae04680490b0216f40df8ba7070a1a32046c049011a02dc284850502d202ac283804d0ba22a041d880ad8ca21a7a055c049011a141c2848505016e05a454181d500920234281850705ba033c28485050b02039c1c880070b6206b42768039015601341d88301015a03d40db9133067a03a413a848d02820b3433182c7039902b602480390b02039c05686ab1565033e024808d007202dc06781d501be194413440df809202342848507016e14140b483b1150502de024808d03aa02dc328826a816f012404685030a0e037c2c080e70a0a001c2d881ad0a1200e4056804d0016075405b82dd032a03a41b486810836203c2f981b507aa233c46a88dd10da0c9c46540b780920234281850701be160428280070b6206b428484ed023a075c0808a57016e041442688cd11be235446e886d11960c1c3108ad705d61ffa082c049011a140c2c0800701ce0e4406f85090202295c0748039009a07540da85ef05620a44032823301d9034e06988ca820301340aa8198816f295c05b40df8092160404680e7072200e40568505000e16c40d685090a06037c080810505020d9c1b080b781d202da082c1d506ca1daa080c0df007202b4073839102020d841404101807202b400580e70cea106c33b80490b02023428280070b62))))) (q (q (q (ReplayFast.packedGroup 6 0xf8a06ac3330dbe062a069c52122ce12b2068cfff1f5e404c0838f6c819b12fc0b28c1e81970094063c4bf09b2472a062c2eb0fd5030626191ca817b001c87d40918122107c61c877b2222457405e8667073a0c3434b862a817b18a4313834d0d2d024635a86b70c4d0106010841d212a2d240618243079205ec02080bd012102ee5de8a548173109c4e79164816f004450740af8e0605f43c686d0815b052c620916481571a742f740a1885605f454b4099803e27f2043c08701322d5c3128b5e8133188c3108b58810f2cdc59a861f1661021604380290109021e0438e8d004635d2043c027004a021a046c029004e3a42045d21b22b64762044c01f0e89021e00f8da0810b00940108d788107007c5a0408185da270203fcf9701c23f6a036c7cb0c5101ae4fa8ac2806f0ba401b40698b82404202fc517100d015e01291a480a7445478b4009801204b2027c6190b9901060108040809b0fc42d2403f81c200fa025c5a300bd012601186e0808304ac020403b849e1cf43aa81dd03c208fc11e8309051a0b1c167836f0ed900e600281e4806f0bb481c400d894e0362005c33521a1001e0248007001615fc355800d077201fa005c00b000e00ec01c804901f218142be80888017001c01d80390542002c00680f900ae0222006c00700720124026800c801700ec150800700720124026800b001b15fc35780dc8017012401d82a1009a002c899800d0196051c003803901f2022456f80c1011615842be80ab0102024c34f85e5018d0036003803b0d5603e40608037062e03d2005c007076203ac02786ab00fd001e00680390092142400386ab00761abc0bf811f0a0a141c2d0806a800f075400582dd0092140c28480e9009a013c00383a9015a0232003c00d0b7a012401c850303aa002c16e850901d2013402791330b42012c042819b0a0a141c01d80071502014c06a85cb00ca03042fd83928097012c01d80490b7a0c5c0a181050d0d012e0ea800b05ba0124281850901d2013c283803b009a16f40eb837d01ea069c18b83b7015a1a1a005c0690016013c01d80390092013402580f9011202ac0e38080809f0e9c06f404b80920134056800b00d201342de868515be1a1a005c069007601b401c8049009a003400381d7001615fc35786ab074a032c027808307720ec4191831d01da047c03880b90a0606b4899804b019a2acc2fb85fd08fe17bc11b8103077e084a041c0490d56032c01d83a50afe00e4006807f0a12020a03fc04d01fe01c2027c6af00d20d6419e86770076013c19586ab074a01242bf806d0072135402685bd001a001c0eb800b00fe0ee419180ed023e01c405c8503035a1a0c0668ab30bee13e42f7845504260344069407f809200ec026800701820a8415682af0c06026454080530a120972034c03b0072012400680a100d215fc355807f074a141c041c505023e01ae15f8ab280d301a401d80390092015c044850700d60e0c0418317016e05fa041c06b009200e4036803b00d2013c05080570112141400385b1035a021c1c18083015e16f4006808480d7181423f806a816f0df45d2406b8c0a012401c806d007601a402780a100ae022428280070b6206b4043850700d601342de800b01b6023c05d83a70ca21a7c05b40bb800e01b4005803b009200e4034805701121414050850700d616c402781ad010e036c047860114ee181402685bd046601941ad8651016f1a142078454810f141428385030b6201342de800d000e002c043805301ca2a0418b8651023e196422f80bb018a24f2044c04d001601c404480fb0117075c045408988e2112c04440a180d200ec01c8049009a075c0058509064601fc5a6808900ae0e84300808b8706099202bc0490afa03ac02b80d680ff00e4024804d0afe1abc355810100e101a6024807f01f2141428485070b7a1a34343800d001600e40b780a1007601b4026800700d201ac05b8105023e022c2998039009216f4006840f01090416026817f074e02b205bc0490a0a142428385b1007601b4026800700160df407a87ef0a660c5c3028479081e447404780b700a503e605080390092013403880f9074e0ecc076408b83ae0bf40ea82dd000e002c04780c501162492062c0070016023c0eb82fd03aa0b7406280bb119a237412d88ca8177075c17e81d505ba0cdc24788f510e601bc356408b91aa23fc48a82b3066d01fe01c80a10092013435786ab020201c428385050b960124050804d007200ec35786ab020201c4006817f0a12047c00581d70bee17e405d810300fe022a081ce890b8239ea035c3b9055a01aa080c0ed077203fa076c5b1009a03760eb800b0172097201dc1d505ba00ea05cc0990a0a02e403880b5094a2b52063c0dd11322514236842080770124026803b0132031c2bf80ab01d6014434f40dd81da03740d9872f0e621e9441086a7129a07b44b040ed9136228429c81ed080a0e8c3d140dd838a0e6c1bf8377129a259c4b089210906040c18c850110cd031e026804900761414038800b013212940e180390c1e180c84780fe8077013401d83b3088a173c30a869f015601c406380488077012401d850901ba03ac07640dd809200ec284804d04de0194357810100e215f406e41018d5e03e41c180fb8c02126c30240f980da01342de86870d3e184c2ff84970be1) (ReplayFast.packedGroup 6 0x41c2096c0bd20a503ee01180271af9031e1638164802b00540074089817a0222062c2d1169102a630883248113022406380a900f203147db8fd102fa3edc0bf8166818b022403c80c501f604e4096815109b20bb488a816c825b01e4062812d011202a40638139030205b2062c089018e01e40c180c502cf06a439b83f3237e135431d91df08c2142c28383d70ba21074107840923461e4439a81670116459470c40c583523d647da8fab1b5e136417680c51e01060e063817f0151060639b8d0907e613548c58ca9011505fe39b8d0907e6462c330417d9fd62ab4788416d803a3c320a8c01d1ec502260638089015103ee07d8fd081133ec40d48fe51b723f2c16380d901123a8a06bc151031d031e05e816d015201e406380d71fb505a622980ec824f0b1c04440d781ae3f647e382c7024e166474f4127824e02246da41679b7600847b240c782d202a403c80c702ce03ec5b48138818f02a40638fed16d23f42063c0a900f205f45b48599024e18441118e9d1b66275400f80c71eba342438980650ce21a7433081ab0bde0f9c1078243140905f62cc81271d4a36ec0bad1a7003e1d5487c816f883a063c589815882db05a47d68fb700f204b405489fb159e1b442cc81271d32007c6d74169817a05a2008c011001d03b60c980ec80af0bb402b41699f6202a403c8fd508ca3f947e582c71fce049c6dc81691ec20fec8e741698c2227541118d090e2619c403281ab0d3a083c2f681df083a273a0b3cfdb16f23faa0b2c023052d03a61268412815302f40544007800e03a2023c007008d057e0038d5a82bb001c1e04059800e016204fc007013d056e003909282b3001c4be4155800e30da0a7c0070f550536003916e8293001c3ab400f800e003a01dd1e50f0e00ea0a1c13b028307ec10187dc827742640fc91a481ff093c20940a9827602a403c83251f8a184407f413d8006079209dc0a90b823edc09d8fd100463c441628296827706a46de4139803a3fa209bc1190ee6198209ac5e1026715940cb40ff803a3f0207dc01d1f9902a607d80ff1f6e3f147ed8fed097e3f4405489a9159d03fe07f807901f604cc10f85c11f823f0c21284bf1f720f4c35187890c7e1be2099c21f0b823ee47e1812f8b5e02a4107812e81f703ec7f3412d803a3eca06bc01d1fad01e609680d70c1a01e2096cfd301ae01e47ee82e1044236dc8ac8ea10c5e3c2206bc0bd1f5e04b403c8fdf1fba1cdc1f984d51e12022c107820b01ae1742096cfaf1fa604b47ef412f87ce0462096cfdd00f21a6439e87650efe3f22093c22907fa0462090c243031d02a625f82c7138a157a03cc079022602a40908f5f1f7a3ebc6db8fc91fbe0b1c087412183a62eec03c40a9835201e67de812103a620647d78fd31fba04447e48f09058a130462e8bf7173e3d7c17187031436117202ac013045e318403c920100aa02a45524123858a13045ee41219fa63ef47ef8db700462c047ee411f8ab2115a08ec0070b7d04563a88a528227006c0f2410f842a0ba43ee40b7800e02da083cd6f1bda109c6fa41058222046c071905c8207098c0c74101960e05da07cc25106ba09b207bc2e90b5103ae0758e69049a4062075c253035d03a600b8a0e81cb37cc05f8edc808f1eac03089cb016a0a8c02340dfa37e1c4c09940c5821a1e548ec40afa2760b0204dc5c11db501de1298076813310c40814077886201da043c5c11dd101de0ac83ce801b1704830400988e628942ce80f701be31840048117001a41bc83a8f411dae3f5c6f68087209d003606f810f01ee002408b8473144a2ccc1f085050596041c2938415083a318426a83e7079a1e0c3c486e717f237ec7f18f4d015e39a2004c59d08e6182c0048a25021e2ccc07b80df01ca0f8428282cb020e149c20a841d0ab615642cf823b09d613e463084d507ce00343fa809900ee0f3c3c186e70b822b5c5fc8e4b1baa2dac75f409981323f548398ed5209a0314819409981322b5c8ed809b0986039c7a280c51cfd026e7308ed904a6291204cc0991d3e1fec6da4099895e1ecc8f986d1204a009c763408785920262006c23b09aa0f841f3800d00ee0f3c3c190910b82021c139823d0226040c17a824f2209021e16e826b0476454c301860515ae170c5d3867f17f20412006c2dd04d608ec1f08c61001a13541f380e900ee026c8a986030c0e170c4eb808701f23f6476c80c5206d026e5c4827301d61d3439a80e905ba275c30385ff01361abc33f82cd06d207840ee81010bbd026e074809b13ae0a744d84113a3421e0a083c07108be15d420a4077820e045408f8113023a3d1483c91d904a601dc37587b2823f38ac8768e62823b044c0be8f44822b3c448768fda82270f3c3c290bf21da307c7ab41079cda41cc7a88fe7211213145464105820a417c8218fe5211203147734105810e0bd44c3865f05a21a42081cd3902d5040613f82f100c903fe2e08fba81f717047df40f99d8e09ec81240f59c8612fc71d409b956e26c45aa8b530ae2026c23440ed87c20f9427383bc81d708f4074c253049e38ea072c47301ee037c165864b0aa6117a06fc47300a2184406f84f90ce617b421c844304f20f8206fc473232503768f8874c81b70b1454240c98eaa1d3437487d500ea03242f040ada12e02b206cc3f322a1035e169831b0a22)) (q (ReplayFast.packedGroup 6 0x17040d6804f0102051c20380d08363303475741ad809e405a0d2c189010206920cfc18901020f7c0cf4189835a0cd40c4820304022e3a0d6c19b035a1c0404083df207906b604083df206106960279008833f013c7f9419b81020f7c81d800d009e404a040c1a9010106563cc8aa681033034027808082d304940b485f2810f19143304081817a45cc04083df03a102061fe80810e26021c1ef9045026e007482040818c861af426a9173028e07440438f7d208a1b0c0409028830740cc006900a827305c47f940dd81ba0b1409c4041808243e208fc11f0bdd060628885cc82e30b1479341679eda00347bd41418b82405a09cc2c91ff103767ad8f12813b009c51a4093954e10ac0b5809d2405023600e8eb280ab06ac894404f834a004c02a800e80930f1c027404782ce2aea006c1d9001900563078046802300e40718f3e801b005401c801500120124044800d0022038c5578f3f00520b140c14011802a00240248089001a004408880bd181a024c063818080d717047d2404980220054035800d007201240a080e320e1012601c81110092008c0a091731bdd0126290914d09aa2d8a006c00d002a00e4024406b801201ac2e081ac80d7005400481110119013e33180e70821010e05e8dac802b04e4021806b0022005407480c702ca0b140aa8e28802b018400a80dd0b820664027415982aa0fcc03081b701be14ac0b8815d0aae0f5a09cc04300220524008806b00c2005409c816501d208e209cc0dd1ad1034e4e18e5a808f06dc023404381a6010c0ac813902fb05f410a80230cbe426209cc1391b2d056602180d31bc23cd410a802321320b4482f404381a6010c024806b012605f42e08143817a3d12049c0111b260b145cc8da50e2600fc26a84e91be20bac88a8dee8093034c0218ddd0046085479886cd0e7a486c828404381a6010c0ca4045883a0562021c0110126012406e8139028607f4011821508261b443628b1b21f209142e08acf0dc6147c28c841f096e0f2402280430392328405e8cac809300440cd819f004600045928048833f17040c2419b9b22008c36887b30f12270c79c417d804605f20cac009032a2b2405e8c22827306cc0be40dd81ba1b3439e81b080d7004406c80d300120224035819b1bd6008c09c904c8337004403580090112066c011915107ce00040b280490cbd066e6f08197828237f20c4c33500171b340058765158d01ae03580d9002101ae0c4806b001202240cb80108283195c1638140832f0cd42908b63161a13543688203217506260358009011200443fb80d316c6454426a83e70312195c53d80231bd106266fb8f9b00462f04571908281a73034008406b8012022400880d9031214840698f3108fe3184828806b1bb9034e29081971432170421380d30e8e0612069c15f01a5065e260866281a7387c26080d283133ccc570904a8277008c09d40d387fa1af426a80d2827700a46d3412380462c4204dc023160101ae10a806a8023026c00480870112004407081231d963a0c07e8e928247026c00480870112004407080050222048c0f28e7f01fa3a3a091c111000a0794763409b8022026c0cd81888137002404380890022048c08880e10b82026c3948bcb1f2d048e088800503ca1704096404f817a35c2008c011033e013c2e081a9017a361c0638eec813709ec0138a430d9a1d0c3aa85c116e608f4867819702ca06a41f980bd1c0618ec6b84011833e026c00480870112067c00881230046360402c80dd1c21048e008804f033e05f474140118012021c044804f033e048c02e813b004606cc0088d728367080c0fd873a8277174c09d41238366008c01480dd1ac2381c35e84d509d2381470b82eb024506ce09d86cd058e1cf470a81b1829607d48b240dd840207ec06e80a6835f008c6c041ad817a41f20d3c19d1349067e027819b84f6009c5818a4521a21d0c09d819783b60acc1024185817a379a027c04f032a0614766801d017a3b420c2c04f177e170405e90648123108c048404f809e02f40c2400d817a0032027c0bd0012021c04481950c2207c408e832504f6013c30185bb032d013e230819b0b4e065c027833b071a067c1218267101a01744d2419f8c22063c2f784590cf2179a0cdc6110e9205643399214832f0a1c027c2a10772013c2888118832b002405e8bc683132f2c006408d800a079405e808c830b1704768417f8d56187440386870a9e1a7a046c5c120d9021e0bf808d010d05fe0468027017a09ec005800c811b06240c28009011a062c0bf8ec71dae1d8c76c417f82fe008c01481951582025c5e78e9509d23bb20cad1731b0505fe36886bb0f66109454c8eea811b3b7c12784131afe1af404686cd0eaa28bc764408d811a13a40bf4189830a00240c480bd03160654011917907ce0ff46be8d7b1b0e16bc6c241958a4207c4368879b0816103420e8461031e05642dd81a2830b06540c28196833300640f241978012009c366875516e6415c32b907e832b00240c380bd030a009c36590bf0002426c3668765032a478c32b9082832b412c0c6c9c320b1021e05e808683170fcc8bc4189817a05fa0c3c0bd015106160138b108307469417580bd20e5026e05e809a8303170483c417f8b823b8a0bec2c5027505b605e8e6c82cf044455c415196060cd463d41398cae) (q (ReplayFast.packedGroup 6 0x2ee20180531be2025c6f682cb0c2216646f789d5152235f416380571b4a1c4c68480710d3605a42f78d6b0486033205cc2cb001641e483a86110b3227545488ed9008a39847a190f51f2a1c4c68480710d3605a2022c01f049a052c85b8273008902ce16284c101762e7c38180310da1029e308811f031d010609c82568017010405c80410806014c6e3800b014e00e4059801f00423ac40ac8f6e816701047fa80a7237e11840598e3f234610ac80c920d0151029e0208ff5008202cc71f900b084e100c0298dc721f2007c7588599014d02ce02080b31fea02e62e080bd203902ce0cc80412016038c20180531b8e029c0598f6f1a121c4c0a282f3024a04dc00f819a8167100c02980411b8e3c6c16686911691029e020900b0806014c6e39019084a43e400f8cbb1d61010606f800b0806014c02080a7018e0632053ce4b049a100c0298dd50172007c0108ebf1efa01840db8f29058a078439c9091014e08fc139832b139602cc594846f087502e606d8f288083010422d840300a6037c0c680b90046000439a821514aa03aa05cc04108b6100c02980df0082002c00c814d031a3df48b1873d20822904075404181be067c02080b9018f031c0748e6a817340cc7258427049a02e487c8035005e314a020c00b01be03fc0cf817d00823ca4162903303c2065c39e4041a0663ca416280411efa100c0298243143e007c75f8713007e139c06b4137942643e207fc0df033e03ac162816520662d0c82040eb9e5203fc7a640df81be002c09b80eb0292054406c8e1082a3093406680d91dcd052600f80ad02a103ae075801908a205341ee84b5029206541628b4901b23a4a0cac0d91d05052604181a481d707948df801908c203ac5548f4d1c4a0654524413781be04dc0a44151824e39aa076c0ed031d04de09b8151058a020c554873304861e242cc8ee7098a284c1e9415182a206960938f4e826f3cfc0418136829305245bc824f15523cfa0c4ccbb1da90106010804082a31664741414981be3d34041818881bf100c02980df1bd607946cb80191ada093455440df8806014c5bc8dfb1b2e0b145548733048637f43c487f3098a0f4c57b862a814b1d946984081803e02940d390c88017100c044808100163fd420180531b8e008c0a887f715c63ac47b78bc12039002e20180890102052406f819f066a002c1f9863b1c9609340d2822481bf06b4519815101be073a0d6c335208219540d2c2c51e51067e2018053031b00346ea4149880602240408149066a0634005c02300150636201808901020cd40a4818d1e520b1415b8765032f2b5c019418da066031c83841498806014c0cb8dd481bf410477287f717823e7a040c08101be100c04480531b8e1c1c06c8eb081bf020420180890292063438386f1041e0cd43648add048609343cc916307e646fc31d84611c2238bc20480df083a1a6c2f9418d8de2083c19a840300a61b2412681991ad9052601c86f1041e0cd42018053031a26643838ee5029203ac364418d9bf6093c5548d968103100c04480530102371c805818d20321c1c0cdc5991d61063619a8425157e4784525408188060224029808116f22b740c6840301120cd412c8080831b37ec8d3818999763b92040c403011226648378081026f166476a40818806014c6f5812720e101662138b64809f013c09b808720aa066c0c48137010e3ffc040807900b2063472a419b822206a4825418d826e021c1268c0d148a3b220c4c137010e0f7c81340878352013c0434139a1421ac2043c02b026e04e404381110319021e09b81390056413408286bd07fa17048308087023904e60408137011200ac02c8139031a066c00686bd09aa06220cdc00d1c7106360068ffc831347fc78a413980b241348008e57084e09348eb8755236a3034765402b8352013c09c8137005604441ef902480570204044813700b200ac3f090251fde3914791824d084e1224816402b8102022402c813700560f7c8128d071a0a3ae47f78e45049a02e421391d70e7a1d540f080a7047e0c2413b827d06821dda09cc13707be40a209bc04f01a306a402980d1026e04e480481b11742058e3d987891386405209cc00d01a104de8098f470b8241f435e84e901fa3e62068c0d10102014c03c83df20623fcc07180591c92093479381390982271a068c05307be40ea029c1a900a50336889856680a7013c04080cd00a604dc0688163084e1af463084d508c210243cb90bf095e0034166418389822db20b1c00d02c630347044163801a386c5d08b9e81a3038c0684137809e014c07180cd026e003471f8c61084e1184204879b1742303475841378102034602c808880a7033402780bd0d7a13540f88183001a40441758053201d03361ef80d1026e02f40b180e300b203342138ac50c81033672886bd009e135471b8e4f097e0b1c066416381c601647258427009e3fd482182c70ab904de040804f0111034605e83df01a23c9416290392066025c81a8ad70b2e3de41fe8163026d051e295880681a3013c7f840b5804a124468b80010f361d543728092816301845c183e5016a06ec55940818352034404080b1204e00340278ffe816303440408189028e02c47c3819b20962ba424887b30f1206320c4c08101a2416c1ef8c0e819b2f7431b80cc81a302040c4819f034a) (ReplayFast.packedGroup 6 0x6475485c101d501a60348009014901a600c806900123c4c7fc84c31fde013c1648dbf0156007c3d991a5095e0b8c26a80d7072a3fea055d1ad1b7d01a60048069202a02ac80480ad804e2c02034c0ab004e0b3458187f1017a01a405686d10f1247943d984b10a3e12bc91583d309e217046808090815b170481140ab8156002405e81408157009c02940a9898602ca053d1eb0f662b0a051c009014e022e2d6871301d9020e4038eda80e702f4733403d8596029a01ac517003e000437286c50dda02fc04180a3080a0674039817b02e500be28b8100803300f400c8eab200200d47fe8009009e370400f80a90116400c80280bd200e032c0178f6881173ffc212808a8153013c6e0801f1ffe3ff471c8427011743e47ff4035803200f48008eab01d2370400481091ffd00be30889d51a12088c03281250155006601e80af01523b3c00c8ec716f23b3476584bf0d32033432040198806013c6bd8ecb1d9e079439b83f3237e088c73e85d305ba006426a8461040e022c0178034815302bc201803d015202b406d8b7920ba100c02781751bc102b60f280bd00320c94063861120b902a605e80af007a02a4201804f015a419c82981451bcd02b6056801d01a2007c8d386d10fe21ecc3c480b1009210b48e540b1a0a23cc416880b081a3100c0278de31bba379425f80cb0c82368c20e8d09050604940c740ad81a2007c36880ad0f661e240698e5281a3100c0278ddd0e9635a2054c0af007a02a406840df8326158a068c403009e079439b83f3237e006426a8461018e037c6f140c78806013c00e8a491bce39743748254815f00f4057800920a902be01e80091d924834004804f1bbe007c388905720b2416c30882cb015e2a4482584bf01963e1c3898d090ce201c40d586610d36083c1f3878f0bdd02be39b811f1e65023600f8a84807b023400480d1007a031c0578eaf1aee2e1474c80e11cf23a2c87a80eb817a3ada057c009007203aa01ec08d00120344071803d014a02bc8048dc3170a02f4023901121ea3c5a057c039011900f6004803901c603440f880af179600f2057cde9024e41aa046c0af00120234063c00b1db90236063808d1d5a3ad425f86990eca1fc473c920d0592467425d8eb6811b3abc05e80a90119031e06380eb83e204dc07f40c7833207c409b8ee1018e383a057c009015e002c068813e815f04bc07580090292007c07a814b170a022402e82cd16361b34368851714a21ecc19584af02f205dc26a819107ca1614057414b8da2052a07ac01f0d9a1b440a580010f361b943aa80f51c76024c11182cb201a029c308824304ce0d9458b918681eb1b4487c8acf084e03d20a5c163201105260688dc31b8a372c25f8699170a2bac5b68acf0fe21c0c6c681fd01e6035411540eb825e002406880eb003e049c5a081f102923d22075c1f1026e03aa0a4d20d0079051625f8b0e825f03a4097800b001204fe0528df3024e41ea097c0e9001204bc09f801f00a603a4097813f003e405439b811f1e3104fe6e2813f030e372209fc01d027302f46e6412f825e007c0298127003e2d047a4412f83e204bc09bc0bd007904be0748df7058e1cdc6ca84d50e66453a095cde10222377208fc4d50181042600f805281ff3b847698b691db903ae6f48df316d237da074c009009d036e834800b209902960529000817700840958108817306042e7408d811a3ada059c2c91691029600590128107007c0b04081866a1484865406da19a05aa02bc00d0079014e36880b8807b01b4201805300ae376c01e813d0072002c8df81e503163cbc230801901120b14728808101b23b12040d1a7014a020202bc03d00da015c04181e50032036470b80c71dd9020e09380831ead01b6036803d0016100c02980db058a02ec1f98737237e07940c584d508c20064044832505ba00d40598291005e022a05dc0db058a00f405d800a81b701b401e800b01b60fcc39b91bf09aa118423f8e7b01bf007c01a40db80da00f40058403003a2e1404483f300721cdc8df815509aa118401a801f064a036c06380d91c09036e3088f52816700e41f990f5006a007c7c081591d8500d636891cb0f3602ca017c035005e26f206bc01f234e46948e587f10b5501b601e800b0806014c02b87371b1e13546ec84170986476488a87a90c6e01b202bc03d0016015c16280bb8e6602e63d9879b07e61cdc8df84d508c24492059c409096a483a058c4c30d9e476202bc03d0806014c0f280191ac6031c6cd403d801a00f2022c4bf16d900f605c804500ae002c01e80b31e5d00c63818030807b100c029800b099e2b5c06e82dd138a1cf43b281df056a18dc31f8b8b18221d6c01e8a0280af002c20180531bb6007405d4045817240e4165840300a6374400e9037206a015c72380a714da01148a580891d7601ee23f80b080af1844548811d206e0b1c02b8ebb08fe2d8c02886510ce601ea02bc01f00ae42547bc82430e2616b403840bb9bb637640978dd6817302e405d8cbb00162da458c8b791ea605d474340cd8eaa05ba05dc00b16d22c6420180531b3502e605c80ba818f093406640b98016100c02980b9058e1ccc3d987f3161a022426782dd018e130c8ec862909aa18d41f183f9027e049c7cb803f1db5031e7a2801d024e3d042cc8e7e81733d0c554824f0171)))) (q (q (ReplayFast.packedGroup 6 0x410c0048029013640dc06c8109004d026e5628aea811b015c81640798fae2c3202fcb0d005340ec02f9031005206647244029814e3fcc813808d005201e2046d027014e3fcc81e809b011a3dea02fc05f1e4d029e0ec80a6805300a453140a79e4e3fcc02f8113206102360708f27011a055402f9030811b409c0278dd31c92023404ec015004d0236163808c8137013c6e980a91e4d017e813805f059240f202fd03b009e374c81384c1169200cc7bd8765056e0ad4567833505c61c0c368807901e2007c094805f004d021636586ff234a27a40784081a06640c40409024805305c48134025804a00a401340438132381200cc0350031009e013809b1d72021c0218d791d76021473d82c9013a2eec5a48e8c813b015c0898068810b3afc2618e7a8087009c75f84bf00863afc5b68e0a80873ae405e805700d2009c75f84bf15d6010c7604053810a014a04dc0091d79009e013809b00d200640068ec28137006c00187f51d85009e04880271d85024604d80911c29026e00c8095802e1fd2048ced91dce17d45b680091dc1009e0018026811f087418a81e881070b2406b407f80ba1eb2039c4c115f901b62fb868880bf038421e40358d42187411081ab173a03aa015c05f00da01cc7bc8f7d080600ac03f8da11f0212fc5b68e2d0e4a31ac00b80351f060aec06b8e8c80ff3dec7bc8f7f1efa486457540739ece00247bd806f817a015a02fc05f00db00247bd405f81b206a404280531ef9016e005903a8093003400180692002454460680d907ce37047fe8f15098247ac40d403f80060364034402f80d203648054027801a01a2009c6cd0da21b1c3aa879b0dce049a001c009000617040098113004e040409f8133002e00fc1648a5900f205345cc802e807f41648258ec9015a4152013c113002617040018087007e012401380170d9a047c3a18b3b065602540a6813705d22e6415d8c6b03de027412f817f1d11012601f80870b82016c02f80490e4a02fc081841d14590126260804909822d6c51680010d96165437e909b0f9642fc28f80ef07a212bc2788091017a422a02fc5c1002e019c07d80ff0592130c3ae80010d9a047c8d286fd0f961d54198832d03fe2804079862b0c52033c06a82490479016e00b806701a2034c00086cd0dfa426c3e58b3b00b60b2426292090c560354079405b817a4222024caeb018d00fe04385c1025a04d40248185004647ac0008d11045a1e243f986fd07a203bc1f4803f0b2a147c048872520cd00fe39290608027000c00b803f0026013c0ad805b006a41ac79e9069019637a416484c3178203dc7c8405ba096044482a4013807e17040018017002600d407f80d1019a050c01a815b0b822d8c05e84d519ee01fa021cc6b0342098c18e82db06c2018a009c05b0b82005c0218c6b0342098c18e82db06be004c047841d02b604ac01190f90259010e2e0801702b60414096403f8006005c0f2403581c6056a009c05b1479000e01f80030026170401a805f0e4a04cc09f80730086044c836405f804604ec0598bc11bf1010e00086fd0d9a1d943aa82c9098a279c8ce80f303fe01bc11e40359caa3ccc82c905b20aa377c08e81130986008c327904b02323b22001c0870b821c94021811300da000c6ce8f451eae03d47a840038e4a1704043809b0306170407f8df10592029c011805f00062e644ce91a50a2e3e5c19581ff029e00d4041409b810e37fc06880f9211101b673681451ae2026c73940438b82397483090670226039c5b6812c807f1704021811300e601b401f813e80db02f4840403f84a61704099804f01620b24112807900da008c09d80b3007e37e2036c06d03fe4692058c0ed025a008c0248a788087021c08980c9025e010c7a08f4d022e2db2021c253010e170452280b1004600a40138d9d1782010a058c2530856000436391a30faa42443c085e1016205aa09ac7251e7504be7128d631c42389c0118a710459032604385c1029205040648117025e109c6888b6d065d04be05e9076819310ac1298135148a03240b5820103fe4694164812f1bf905060438141025a01245b64149829202f4738414982da05145388aea828b02f47314135804647ac3cd87d900021b94215825300da26245b581350815050682f905d1bc2413407389b6825f38045ad8dee804f009c0118d72802b018400a40f9884e008c4f34095817a3c42009c013045e02544d98b4f01f20b6c19081aa8007008c164812f133a0cac001413f817a3d2a09bc0bd1dfd04ce05e9082805f02f47ce4003800a000c01180010dfa029c261802e80bf008c3668765059226144ce851b1faa0cac7ed805f014d04be36687650592261428d80bd1fb5012e001847f22a22d8c00a804b182d049e001816b08562a9c1398a6f240500fe274803f04ad00560db915108fe005201fc3f9007d049612182bb03d104863c483cc823f267415d864703dd04666888a79148a107409083b48203013c05940ff817a41e207ac4bf00461da2076c04f1bbd03ae08c85110355037e004904a81a7009c0d740d18e4a41ca05bc0b7009d0336290859b1675032e2e0800920d9031e01380231b0502fe01380231b0d02ce01380231afd02c6099840a815f0e24085404d87de013406f405783b2015a015c4030055021e2018086815732ec00c406980d2) (ReplayFast.packedGroup 6 0x469c36880010eaa1e6c3728093002a3d02011ccbb00460094010801f003239d4742820d012e3a22012cd63008a366a011cbd1160238a2006cf071c3239dc02c8d8a801700140018025001a021c0058027005236340118b011e3d00a60018069001a2b84005400d801a00a4004804f0b82000c6e280691e32405c5b18bc1173e13547b6870905d20432014c009078e1704001901320fa013c7a3805f1be6085408787dd1f320b8c12b8047099e0b7403982191641009e0068004804b001400680030b8200fc0454005801200a40198031000a009400a804d09a23c0a002c009005200cc020803116da013c02d8aeb00c6375c7268017006e009c00f89ed0b2a3f0428b8a1d00ba0012031c0090052013c019804100622db402d8725002a0134268806b010238ca02dc03100660024041802900822bac0378ff6806301040198053001200a4792805b1fe20b14038875d006240d202dc05300b602f481c405b80a63c9402080330012013c014804d059201b43ae80631f7501060298ad68067014c8198ac5001200a402080330e4a4112019cf290012013c6ea80532066013416480330eca1fc4123405382260024014804f00b6036403480571776014a002c02b000a047a042c0950155020e014801501121344026406d823a187403640818072009a03fc755047901f6024902480f701247f74079850a47b2012c0251e5501ae2618db11f72020c7e2401b8036003a002c00500f1012e002807e808f001422e4039800a027a01bc00502b5003e002800e800f0014003402f800600a2008c4c30189001601c802f00fa00440888047017a001426c9038800b0044088807d005e3c940028047017a00dc88a804c805f00e40178003002204440068f16805f000c002804705d200e400680110222011c03480e916c6370c26a91aa800b00e4002804900f6012a008c07d002200bc8148003200100be017801180fa0044794806b20510046024801100d7038c035402f810a038c03e802f0101021603e8f2900063c6a017c06b000600ba035c06b00724132035c1d90156020407e8047808e00e40358003010a01ac0018047011a038c800408d801a01aa042c00901b501ae03e80470072012c071903280bf41541628f46808f00140f2804700be0024001804f01c20444044800d2012048c6e1405f80fa04440428ff1008e012c0708fbb00d6017a042c07d008e012c0888f2501c23eec1628335056e1d9c02f406b800a2bca023c00500d6011c001808d0fea3de2023c08500d6002402380e31f21011e0358009008e023406d804f015614846d28d15005502360718084808f01ac02380ab001a00aa042c00500f60212035cbcb011a061c035808d0012000c0f8800d02ce00747ba408d800a01ec015408580923dda015c02b1eed020601c903280fb001403dc7f50155014602b84030d561d24028827308c2020202fc00900bd01b6004800300da0aec81c9033002e3434014807d206a01ec7dd833516760adc290875d0e361e643b08157081a16dc20584b9097a4244272824080fb000c0148097207101b6001903918d601b481a4041801640a2018c089002b02340428187002a0104812804b009a12fc04e807d014a391405b8f231b9e0b44019873d16022e54018921a814b021400a818700824094026808d00120114014409d810a00540c38041204a0134046804b00fe39140048045014d023604e803501190276055808d810a0054814407d815601f4042c003001a0024052800d0006002404285c1009e04e2042c085030e003400185c1011702f4808408580461b443d98001213617040068003138602f4811407d802a3fba025d0290222409200ac0bd00f601040c3804d15ae0024027804b20663c946e882c916923de40708015004e007c06084d50109018e79282c91ba22d247bc903301ae0272025c07b030e0024027804101c6018c030804b001d018e026802900ae2b5c01380690d42184403e842707a61e0c3c0840908c216ec02886030ce6068c031407d9c96394470e80831acd01ee0208131005202f402b808d030e2b5c03f805b00fa01ec015407d9ff603742cb407b943a0534034807b00fa022a046c131009e01040c380e301c240cc7928dd11ef243d45e59038808300d4055402580823bc41e38025011a3872012c425023600945bf8d8e804b057c01290f88083010405480971e5d010678984251e46010402b40a9800610941e380a900823bc40128ad71a2102a60018f2902220f1c04f8e1d000602367928f2915ae2db203cc32b02ee05e40bd819d01860acc05d4071849e0764038832b01ba0bfa038c057049e01c428b859b0e7a1d545208a2f1e06051c0a94071900e015a026c08d1ff2013481b80ad010e3764821902d1e5a026c8238611017a412487a8a911f021c4c165807101462f4c34d824304c2393c2f68079084e42dc2a68b871f860574013404d809a02a2036c009012e00a2026c08d1ff2006c00481a9208600a46ec804d003e00840138f81029e3f0c5d7902c809b06a46ec808d1ff2047400d806d009a3e040588f2c80db02347fc801b089a448434d8bff0bda17cc25a82432086472c5b884d5065601b41f240b1a086187481690f520910236056811d0c3a0232056c009005102a68238009208600a404d9037015206a46ec40a9a08e)) (q (ReplayFast.packedGroup 5 0xf3c3c186e70f0201d4004860308c22794072400d8012003c00c82e304421fd401291ed002e0f9c139800d0982010c742400d80423b34108800d0241008604c8020802700248f68029015e00f2007c035012a002417191ed04e600941f382e1002613040078099004e378c1da91ad0241009e8f6827304420b8400a800d003e1e2408383cc801f00846b7800f1cb10086575802d1ca9004e8f682730026026470f800f1ac5004e6cc8f37001f007c00a400b803a2dbc0014005800601e400e4001803a000c00280010312002c83780871bd6413400f91a70da21b1c3aa879b15ba1b9c7ea80930096397a000c00f00023cc2007c003000a004c00740158442009c5b74013805a413c005820d012e414a007c01d000a002c015802d209e3e1401086c70dce004c00780151d8e018401c8fc70142394a00ac021016a394c0258b111f8d004e8278017002a394c5b580131d8d00ae0058403009e00b46ee40158fda413a005c02d01bd001600e80350007000c005807c80070074017801d005600c400180150066000c260808716da00147dc8dcf1c8a27b400f80808057007401880030136000c015402f801200ba019c0011e4500c60018030803b02ac03d80ab00150046008802b002a00c405681d9080602240c58011003a00ae002902a803b0074028807c803b0764201808280230044019800500f9004601b8009009e0074015804d0016004200ecbbb0039004679180111b9d00de0299028803b02b40ec8057003a40ba019c0051a0e3414018804d015a12fc560803a80630014814402784120b8c1398026805b02f400580ab04424564000800916de00b410482cb05c60e240148be9006200941f380330bc604540484033801602ac110802d04122dbc13982e305c2000401b82c9006601046f740338066090c00580ab044208245b7802507ce00243fa801704e60b8c170803f0083007c013403f80fe00043c38acb079e35b42138df2806f00cc121800b015608841048b6f04e60b8c8f74033801602ac110802d04122dbc1c48029004a0f9c10d806505c60b8400081e905760d841aa80b9234a0ad42fd85f9003e1d941f28787218213543448517096637ac5298dfc8063042c051402981561fd400b822104120ec40478b9d00a9009e8d286cd05761d5490281e8804b02ac011c22104120f842fd8d54801b1b4c3b3823d024a0ad2000c00b0156044c074800b001232ec0008f471b2a3cf4740801f16023d22000c00b197603a405580011b2e3a0c0068e2500961c1c785400d81d200046cb800b19763a0c00f8bd11e7d00060058cbb01d22e14042800d0046364c73f8e21003e) (q (ReplayFast.packedGroup 2 0x1e003800d05c200240078ee5003e005482e400f80ce004a004c2e31b2e00246f081151bf900261f38022800f001c1f38024800f0034170800f000e002400c400785c200340078007084a2d9404a8d6c800f3b2c708800700963b7475191890f0e2b7200cc00d012a3992007c09900ee094c21882730c0e) (ReplayFast.packedGroup 1 0x5a012400180110001000e05581d900030074000801b027a0006001800b000a007400082e1001a001c3fa80171ada384400f80151cad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34254 : (runProg 6 (evenMask 217) (s34254,get4 s34254 0) p34254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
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
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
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
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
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
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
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
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h67 h74 h85 h89 h99 h105 h114 h116 h119 h122 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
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
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u55 := (R u119 Z2787 119)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s34254 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3861,(R (R Z7515 u89 89) u105 105),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u51 Z955 51),Z4982,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u116 Z1863 116),Z5872,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z6875 u122 122),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z289,Z4170,Z7810,Z289⟩,⟨(R u119 Z1184 119),Z5143,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2030,Z6164,Z2030,Z2030⟩,⟨(R u125 Z3147 125),(R Z7045 u74 74),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z529,Z4446,Z529,Z529⟩,⟨Z1413,Z5284,Z1413,Z1413⟩,⟨(R u48 Z2261 48),Z6393,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3418,(R Z7188 u74 74),Z3418,Z3418⟩⟩,⟨⟨Z679,Z4755,Z679,Z679⟩,⟨(R u96 Z1599 96),Z5623,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2434 112),(R Z6741 u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3632,(R Z7329 u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,Z7559,(R u1 Z90 1)⟩,⟨(R u116 Z1019 116),Z5037,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1927,Z5966,Z1927,Z1927⟩,⟨Z2959,(R Z6907 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z320,Z4234,Z320,Z320⟩,⟨(R u96 Z1232 96),Z5183,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),(R Z6216 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3211,Z7074,Z3211,Z3211⟩⟩,⟨⟨(R Z560 u67 67),Z4510,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1452 96),Z5345,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2313,(R Z6496 u89 89),Z2313,Z2313⟩,⟨Z3454,(R Z7213 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z736,Z4785,Z736,Z736⟩,⟨(R u32 Z1636 32),Z5679,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2473 112),Z6766,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3680,(R (R Z7380 u105 105) u122 122),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4034,(R Z7613 u105 105),(R Z163 u2 2)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5069,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1957,(R Z6036 u74 74),Z1957,Z1957⟩,⟨(R Z3022 u57 57),Z6954,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z356,Z4298,Z356,Z356⟩,⟨Z1312,Z5232,Z1312,Z1312⟩,⟨Z2145,(R Z6266 u105 105),Z2145,Z2145⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7102,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z614 u74 74),Z4610,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1520 32),Z5455,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2360 48),(R Z6560 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3500,(R Z7252 u74 74),Z3500,Z3500⟩⟩,⟨⟨Z775,Z4843,Z775,Z775⟩,⟨(R u96 Z1656 96),Z5733,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6795 u89 89),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3737,Z7418,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4106,(R (R Z7716 u89 89) u105 105),(R u65 Z231 65)⟩,⟨Z1139,Z5108,Z1139,Z1139⟩,⟨Z1977,(R Z6092 u122 122),Z1977,Z1977⟩,⟨Z3055,(R Z6998 u122 122),Z3055,Z3055⟩⟩,⟨⟨(R u65 Z443 65),Z4366,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1359 u74 74) u122 122),Z5257,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u99 Z2224 99),(R Z6338 u122 122),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3351,(R Z7149 u122 122),Z3351,Z3351⟩⟩,⟨⟨Z651,Z4706,Z651,Z651⟩,⟨(R u96 Z1558 96),Z5507,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3557,(R Z7300 u105 105),Z3557,Z3557⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4910,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5813,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6832 u89 89) u105 105),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3828,Z7466,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,Z7523,(R u65 Z28 65)⟩,⟨(R (R Z985 u67 67) u115 115),Z4989,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5895,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2862 u52 52) u55 55),Z6887,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z295,Z4186,(R (R Z7830 u105 105) u122 122),Z295⟩,⟨Z1201,Z5147,Z1201,Z1201⟩,⟨(R u48 Z2039 48),(R Z6178 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u125 (R Z3155 u117 117) 125),(R Z7051 u74 74),(R u125 (R Z3155 u117 117) 125),(R u125 (R Z3155 u117 117) 125)⟩⟩,⟨⟨(R Z533 u9 9),Z4462,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1424 32),Z5292,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2275 112),(R Z6408 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3430,(R Z7194 u74 74),Z3430,Z3430⟩⟩,⟨⟨Z694,Z4760,Z694,Z694⟩,⟨(R u96 Z1603 96),Z5634,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2453,(R Z6748 u74 74),Z2453,Z2453⟩,⟨Z3641,(R (R Z7346 u89 89) u105 105),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3982,(R (R Z7581 u89 89) u105 105),(R u1 Z102 1)⟩,⟨(R u116 Z1025 116),Z5057,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1932,(R Z5986 u89 89),Z1932,Z1932⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6914 u74 74) u122 122),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z330,Z4250,Z330,Z330⟩,⟨(R u96 Z1241 96),Z5189,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),(R (R Z6224 u74 74) u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3236 u55 55),Z7082,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z565,Z4534,Z565,Z565⟩,⟨Z1463,Z5417,Z1463,Z1463⟩,⟨Z2330,(R Z6516 u89 89),Z2330,Z2330⟩,⟨Z3460,(R (R Z7220 u74 74) u105 105),Z3460,Z3460⟩⟩,⟨⟨Z740,Z4802,Z740,Z740⟩,⟨(R u96 Z1644 96),Z5693,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2477 112),(R Z6772 u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3697,Z7398,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z184,Z4054,(R Z7630 u122 122),Z184⟩,⟨(R u21 Z1099 21),Z5077,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1962,Z6046,Z1962,Z1962⟩,⟨Z3031,Z6963,Z3031,Z3031⟩⟩,⟨⟨Z378,Z4314,Z378,Z378⟩,⟨Z1317,Z5238,Z1317,Z1317⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z6282 u122 122),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3322,(R Z7120 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z621,Z4626,Z621,Z621⟩,⟨(R u32 Z1530 32),Z5476,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2364 48),(R Z6618 u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3514,(R (R Z7269 u74 74) u122 122),Z3514,Z3514⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4859,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1723,Z5746,Z1723,Z1723⟩,⟨(R u116 Z2674 116),Z6801,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3759,(R Z7436 u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z261,Z4122,(R Z7741 u105 105),Z261⟩,⟨(R Z1143 u85 85),Z5118,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2002 u35 35) u55 55),Z6106,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R Z3078 u52 52),(R Z7017 u105 105),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z475,Z4394,Z475,Z475⟩,⟨Z1374,Z5261,Z1374,Z1374⟩,⟨(R u99 Z2235 99),(R Z6358 u89 89),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3378,(R Z7156 u105 105),Z3378,Z3378⟩⟩,⟨⟨Z656,Z4730,Z656,Z656⟩,⟨Z1570,Z5529,Z1570,Z1570⟩,⟨(R u48 Z2405 48),(R Z6720 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3564,(R Z7309 u89 89),Z3564,Z3564⟩⟩,⟨⟨(R Z931 u114 114),Z4919,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1833,Z5834,Z1833,Z1833⟩,⟨Z2776,Z6840,Z2776,Z2776⟩,⟨Z3832,(R Z7480 u122 122),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3877,Z7529,(R u65 Z62 65)⟩,⟨Z990,Z5005,Z990,Z990⟩,⟨Z1901,Z5946,Z1901,Z1901⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z6894 u105 105),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z299,Z4202,Z299,Z299⟩,⟨(R u32 Z1210 32),Z5160,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),(R (R Z6192 u74 74) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3176,Z7060,Z3176,Z3176⟩⟩,⟨⟨Z542,Z4478,Z542,Z542⟩,⟨(R u32 Z1431 32),Z5303,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2285 112),(R Z6421 u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3436,(R Z7200 u74 74),Z3436,Z3436⟩⟩,⟨⟨Z706,Z4769,Z706,Z706⟩,⟨(R u96 Z1608 96),Z5651,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2460 48),(R (R Z6753 u74 74) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3661,Z7354,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z149,Z4002,Z7589,Z149⟩,⟨(R u116 Z1034 116),Z5061,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1943,(R Z6002 u105 105),Z1943,Z1943⟩,⟨Z3005,Z6932,Z3005,Z3005⟩⟩,⟨⟨Z346,Z4266,Z346,Z346⟩,⟨(R u96 Z1247 96),Z5208,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6234,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3264,(R Z7088 u105 105),Z3264,Z3264⟩⟩,⟨⟨Z580,Z4554,Z580,Z580⟩,⟨(R u21 Z1477 21),Z5436,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u125 Z2341 125),(R Z6528 u89 89),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3465,(R (R Z7238 u74 74) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z747,Z4806,Z747,Z747⟩,⟨(R u96 Z1648 96),Z5706,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2481 112),Z6780,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3704,(R Z7404 u105 105),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4070,(R (R Z7694 u89 89) u122 122),(R Z188 u67 67)⟩,⟨(R u21 Z1103 21),Z5091,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1969,Z6062,Z1969,Z1969⟩,⟨Z3038,Z6969,Z3038,Z3038⟩⟩,⟨⟨Z383,Z4334,Z383,Z383⟩,⟨Z1327,Z5242,Z1327,Z1327⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),Z6294,(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,⟨Z3327,(R Z7126 u89 89),Z3327,Z3327⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4658,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5480,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2378 112),(R (R Z6641 u105 105) u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3521,(R (R Z7276 u74 74) u105 105),Z3521,Z3521⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4875,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5788,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6808,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3763,(R Z7442 u89 89),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4138,(R (R Z7751 u105 105) u122 122),(R (R Z268 u2 2) u5 5)⟩,⟨Z1147,Z5127,Z1147,Z1147⟩,⟨(R u119 Z2013 119),Z6118,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z3101 u122 122),Z7029,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4414,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1394,Z5265,Z1394,Z1394⟩,⟨(R u48 Z2247 48),Z6372,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3392,(R Z7175 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z666,Z4737,Z666,Z666⟩,⟨(R u32 Z1575 32),Z5556,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2410 48),Z6729,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3613,Z7315,Z3613,Z3613⟩⟩,⟨⟨Z936,Z4932,Z936,Z936⟩,⟨(R u99 Z1846 99),Z5852,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R Z2783 u114 114) u117 117),Z6846,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3848,Z7491,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3881,(R Z7547 u105 105),(R u65 Z68 65)⟩,⟨(R Z1015 u52 52),Z5026,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5958,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z6902 u74 74),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z308,Z4218,Z308,Z308⟩,⟨(R u32 Z1218 32),Z5172,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),(R Z6202 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3184,Z7068,Z3184,Z3184⟩⟩,⟨⟨Z551,Z4494,Z551,Z551⟩,⟨(R u96 Z1445 96),Z5307,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2300,Z6430,Z2300,Z2300⟩,⟨Z3446,(R Z7207 u74 74),Z3446,Z3446⟩⟩,⟨⟨Z721,Z4779,Z721,Z721⟩,⟨(R u32 Z1630 32),Z5666,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2468 48),(R Z6759 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3668,(R Z7370 u105 105),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z159,Z4018,Z7595,Z159⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5065,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1953,Z6024,Z1953,Z1953⟩,⟨Z3009,(R Z6948 u89 89),Z3009,Z3009⟩⟩,⟨⟨(R Z351 u67 67),Z4282,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5217,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2139,(R Z6250 u89 89),Z2139,Z2139⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7096 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z588,Z4582,Z588,Z588⟩,⟨(R u125 Z1502 125),Z5450,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u48 Z2350 48),(R Z6544 u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3491,(R (R (R Z7245 u74 74) u89 89) u122 122),Z3491,Z3491⟩⟩,⟨⟨Z762,Z4816,Z762,Z762⟩,⟨(R u96 Z1652 96),Z5720,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2485 112),(R Z6786 u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3719,(R Z7412 u89 89),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4086,(R (R Z7709 u89 89) u122 122),(R Z192 u67 67)⟩,⟨Z1133,Z5100,Z1133,Z1133⟩,⟨Z1973,(R Z6076 u105 105),Z1973,Z1973⟩,⟨(R Z3047 u115 115),(R Z6987 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z401,Z4350,Z401,Z401⟩,⟨(R (R Z1355 u89 89) u122 122),Z5247,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2205,Z6318,Z2205,Z2205⟩,⟨Z3335,(R Z7134 u122 122),Z3335,Z3335⟩⟩,⟨⟨Z645,Z4682,Z645,Z645⟩,⟨(R u96 Z1548 96),Z5492,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2388 112),(R Z6648 u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3527,Z7293,Z3527,Z3527⟩⟩,⟨⟨Z883,Z4904,Z883,Z883⟩,⟨(R (R Z1761 u97 97) u114 114),Z5800,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2749,(R Z6815 u122 122),Z2749,Z2749⟩,⟨Z3817,(R Z7450 u122 122),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z276,Z4154,(R Z7766 u122 122),Z276⟩,⟨(R u21 Z1159 21),Z5138,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u119 Z2019 119),(R Z6142 u105 105),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u125 Z3137 125),(R Z7039 u74 74),(R u125 Z3137 125),(R u125 Z3137 125)⟩⟩,⟨⟨Z518,Z4430,Z518,Z518⟩,⟨(R Z1408 u89 89),Z5277,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2254 48),(R Z6389 u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3397,(R (R Z7181 u74 74) u105 105),Z3397,Z3397⟩⟩,⟨⟨Z670,Z4746,Z670,Z670⟩,⟨(R u32 Z1579 32),Z5603,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2430 112),Z6735,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3617,Z7322,Z3617,Z3617⟩⟩,⟨⟨(R u51 Z945 51),Z4957,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5865,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u119 Z2822 119),Z6861,(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3854,(R Z7498 u122 122),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R Z7517 u89 89),(R u65 Z20 65)⟩,⟨(R u51 Z956 51),Z4984,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1871,Z5875,Z1871,Z1871⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6876,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z292,Z4174,(R Z7815 u122 122),Z292⟩,⟨(R u119 Z1192 119),Z5144,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2032 48),(R Z6170 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u125 Z3150 125),(R (R Z7046 u74 74) u105 105),(R u125 Z3150 125),(R u125 Z3150 125)⟩⟩,⟨⟨Z530,Z4450,Z530,Z530⟩,⟨(R u32 Z1414 32),Z5287,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2269 112),Z6394,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3420,(R Z7189 u74 74),Z3420,Z3420⟩⟩,⟨⟨Z680,Z4757,Z680,Z680⟩,⟨(R u96 Z1600 96),Z5624,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2435 112),Z6743,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3635,Z7330,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R Z7564 u122 122),(R u1 Z91 1)⟩,⟨(R u116 Z1022 116),Z5045,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1929,Z5970,Z1929,Z1929⟩,⟨Z2962,(R Z6909 u74 74),Z2962,Z2962⟩⟩,⟨⟨(R Z321 u5 5),Z4238,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u96 Z1235 96),Z5184,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),(R (R Z6221 u74 74) u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3232 u55 55) u61 61),(R Z7075 u105 105),(R (R Z3232 u55 55) u61 61),(R (R Z3232 u55 55) u61 61)⟩⟩,⟨⟨(R Z562 u67 67),Z4514,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1456 96),Z5362,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2318 u61 61),(R Z6502 u89 89),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3455,(R (R Z7216 u74 74) u89 89),Z3455,Z3455⟩⟩,⟨⟨Z737,Z4799,Z737,Z737⟩,⟨(R u32 Z1639 32),Z5680,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2474 112),(R Z6768 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3682,(R Z7381 u105 105),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4038,(R (R Z7615 u105 105) u122 122),(R Z164 u2 2)⟩,⟨Z1095,Z5070,Z1095,Z1095⟩,⟨Z1958,Z6038,Z1958,Z1958⟩,⟨Z3026,(R Z6956 u122 122),Z3026,Z3026⟩⟩,⟨⟨Z357,Z4302,Z357,Z357⟩,⟨Z1313,Z5233,Z1313,Z1313⟩,⟨Z2146,(R Z6268 u105 105),Z2146,Z2146⟩,⟨Z3317,(R Z7104 u122 122),Z3317,Z3317⟩⟩,⟨⟨Z616,Z4614,Z616,Z616⟩,⟨(R u32 Z1521 32),Z5459,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2361 48),Z6564,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3505,(R (R Z7254 u74 74) u122 122),Z3505,Z3505⟩⟩,⟨⟨Z777,Z4848,Z777,Z777⟩,⟨(R u96 Z1657 96),Z5743,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 Z2671 116),Z6796,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3741,(R Z7420 u122 122),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4110,(R (R Z7724 u89 89) u122 122),(R u65 Z233 65)⟩,⟨Z1140,Z5110,Z1140,Z1140⟩,⟨Z1981,Z6096,Z1981,Z1981⟩,⟨Z3056,Z6999,Z3056,Z3056⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4370,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨Z1360,Z5258,Z1360,Z1360⟩,⟨Z2225,Z6342,Z2225,Z2225⟩,⟨Z3352,Z7150,Z3352,Z3352⟩⟩,⟨⟨Z652,Z4714,Z652,Z652⟩,⟨(R u96 Z1559 96),Z5508,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2402 48),(R Z6714 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3559,Z7302,Z3559,Z3559⟩⟩,⟨⟨Z920,Z4912,Z920,Z920⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5814,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6834 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3829,(R Z7469 u105 105),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R Z7524 u105 105),(R u65 Z29 65)⟩,⟨(R (R Z986 u67 67) u115 115),Z4996,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5923,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2864 u55 55),Z6888,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z296,Z4190,(R Z7846 u122 122),Z296⟩,⟨(R u32 Z1203 32),Z5148,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2041 48),(R Z6180 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u125 (R Z3156 u117 117) 125),Z7054,(R u125 (R Z3156 u117 117) 125),(R u125 (R Z3156 u117 117) 125)⟩⟩,⟨⟨(R Z534 u9 9),Z4466,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1425 32),Z5293,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),Z6410,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3432,(R (R Z7195 u74 74) u105 105),Z3432,Z3432⟩⟩,⟨⟨Z695,Z4761,Z695,Z695⟩,⟨(R u96 Z1604 96),Z5635,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),(R Z6749 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3654,(R Z7348 u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z141,Z3986,(R Z7583 u89 89),Z141⟩,⟨(R u116 Z1028 116),Z5058,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1934,Z5990,Z1934,Z1934⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6915 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z334,Z4254,Z334,Z334⟩,⟨(R u96 Z1242 96),Z5192,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,(R Z6226 u74 74),Z2084,Z2084⟩,⟨(R u125 (R u119 Z3248 119) 125),(R Z7084 u89 89),(R u125 (R u119 Z3248 119) 125),(R u125 (R u119 Z3248 119) 125)⟩⟩,⟨⟨Z567,Z4542,Z567,Z567⟩,⟨Z1466,Z5422,Z1466,Z1466⟩,⟨(R u125 Z2331 125),(R (R Z6522 u89 89) u122 122),(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨Z3462,(R Z7222 u74 74),Z3462,Z3462⟩⟩,⟨⟨Z741,Z4803,Z741,Z741⟩,⟨(R u96 Z1645 96),Z5695,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2478 112),(R Z6776 u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3699,(R Z7400 u89 89),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z185,Z4058,(R Z7689 u89 89),Z185⟩,⟨(R u21 Z1100 21),Z5083,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1966,Z6048,Z1966,Z1966⟩,⟨Z3032,(R Z6964 u105 105),Z3032,Z3032⟩⟩,⟨⟨Z379,Z4318,Z379,Z379⟩,⟨Z1322,Z5239,Z1322,Z1322⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z6284 u122 122),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3323,(R (R Z7121 u89 89) u105 105),Z3323,Z3323⟩⟩,⟨⟨Z622,Z4642,Z622,Z622⟩,⟨(R u32 Z1531 32),Z5477,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2375 112),Z6624,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3515,(R Z7270 u74 74),Z3515,Z3515⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4868,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5749,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z6803 u122 122),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3760,(R (R Z7437 u89 89) u105 105),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z262,Z4126,(R Z7745 u122 122),Z262⟩,⟨(R Z1144 u85 85),Z5120,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u119 Z2006 119),Z6108,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u116 Z3086 116),(R (R Z7019 u105 105) u122 122),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z478,Z4398,Z478,Z478⟩,⟨Z1375,Z5262,Z1375,Z1375⟩,⟨(R Z2238 u105 105),Z6362,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3380,(R Z7164 u122 122),Z3380,Z3380⟩⟩,⟨⟨Z657,Z4733,Z657,Z657⟩,⟨Z1572,Z5533,Z1572,Z1572⟩,⟨(R u48 Z2407 48),Z6721,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3566,Z7310,Z3566,Z3566⟩⟩,⟨⟨(R Z932 u114 114),Z4924,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R Z1843 u35 35) u52 52),Z5838,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨Z2780,(R Z6841 u105 105),Z2780,Z2780⟩,⟨Z3842,Z7481,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3878,(R Z7539 u105 105),(R u65 Z64 65)⟩,⟨Z991,Z5007,Z991,Z991⟩,⟨Z1906,Z5954,Z1906,Z1906⟩,⟨(R u119 Z2869 119),Z6896,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z300,Z4206,Z300,Z300⟩,⟨(R u32 Z1212 32),Z5163,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),(R Z6193 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3180 u61 61),(R Z7061 u105 105),(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨Z544,Z4482,Z544,Z544⟩,⟨(R u32 Z1432 32),Z5304,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2286 112),(R Z6422 u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3437,(R Z7202 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z717,Z4771,Z717,Z717⟩,⟨Z1624,Z5652,Z1624,Z1624⟩,⟨(R u48 Z2461 48),(R Z6754 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3663,(R Z7355 u105 105),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z150,Z4006,(R Z7590 u105 105),Z150⟩,⟨(R u116 Z1035 116),Z5062,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1948,Z6012,Z1948,Z1948⟩,⟨Z3006,Z6933,Z3006,Z3006⟩⟩,⟨⟨(R Z347 u67 67),Z4270,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1255,Z5211,Z1255,Z1255⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6238,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7090,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z581,Z4562,Z581,Z581⟩,⟨(R u21 Z1480 21),Z5439,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R Z2343 u105 105),Z6538,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3467,(R (R Z7240 u74 74) u89 89),Z3467,Z3467⟩⟩,⟨⟨Z748,Z4807,Z748,Z748⟩,⟨(R u96 Z1649 96),Z5707,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2482 112),(R Z6782 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3706,Z7406,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4074,(R Z7695 u89 89),(R Z189 u67 67)⟩,⟨(R u21 Z1105 21),Z5092,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1970,Z6064,Z1970,Z1970⟩,⟨Z3041,(R Z6982 u89 89),Z3041,Z3041⟩⟩,⟨⟨Z389,Z4338,Z389,Z389⟩,⟨Z1329,Z5243,Z1329,Z1329⟩,⟨(R (R Z2188 u74 74) u122 122),Z6298,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3328,Z7129,Z3328,Z3328⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4662,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5481,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2385 112),(R (R Z6642 u105 105) u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3522,(R (R Z7284 u74 74) u122 122),Z3522,Z3522⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4884,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5796,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6810,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3764,Z7445,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4142,(R Z7752 u105 105),(R (R Z269 u2 2) u5 5)⟩,⟨Z1148,Z5132,Z1148,Z1148⟩,⟨(R u119 (R u99 Z2015 99) 119),(R Z6126 u89 89),(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,⟨(R u125 Z3132 125),(R Z7034 u122 122),(R u125 Z3132 125),(R u125 Z3132 125)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4418,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1403,Z5266,Z1403,Z1403⟩,⟨(R u48 Z2248 48),(R Z6374 u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3393,(R (R Z7177 u74 74) u89 89),Z3393,Z3393⟩⟩,⟨⟨Z667,Z4738,Z667,Z667⟩,⟨(R u32 Z1576 32),Z5592,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),(R Z6731 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3614,(R Z7317 u122 122),Z3614,Z3614⟩⟩,⟨⟨Z941,Z4934,Z941,Z941⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5857,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z6856 u105 105),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3849,Z7493,Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3882,(R (R Z7549 u105 105) u122 122),(R u65 Z71 65)⟩,⟨Z1016,Z5027,Z1016,Z1016⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z5962 u74 74),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u116 Z2878 116),(R Z6903 u74 74),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z309,Z4222,Z309,Z309⟩,⟨(R u32 Z1219 32),Z5173,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),(R (R Z6205 u74 74) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u125 Z3192 125),Z7069,(R u125 Z3192 125),(R u125 Z3192 125)⟩⟩,⟨⟨Z554,Z4498,Z554,Z554⟩,⟨(R u96 Z1446 96),Z5308,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2302,Z6442,Z2302,Z2302⟩,⟨Z3447,(R (R Z7208 u74 74) u105 105),Z3447,Z3447⟩⟩,⟨⟨(R Z723 u74 74),Z4781,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1631 32),Z5671,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2469 48),(R (R Z6761 u74 74) u122 122),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3670,(R Z7374 u122 122),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z160,Z4022,(R Z7605 u105 105),Z160⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5066,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1954,Z6030,Z1954,Z1954⟩,⟨(R u51 Z3016 51),Z6949,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R Z352 u67 67),Z4286,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1307,Z5222,Z1307,Z1307⟩,⟨Z2141,(R Z6252 u89 89),Z2141,Z2141⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7097,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z590,Z4586,Z590,Z590⟩,⟨(R u125 Z1508 125),Z5451,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u48 Z2351 48),Z6552,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3493,(R (R Z7246 u74 74) u89 89),Z3493,Z3493⟩⟩,⟨⟨Z765,Z4817,Z765,Z765⟩,⟨(R u96 Z1653 96),Z5724,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2487 112),(R Z6790 u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3724,Z7413,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4094,(R Z7710 u89 89),(R u65 Z221 65)⟩,⟨Z1134,Z5104,Z1134,Z1134⟩,⟨Z1974,Z6082,Z1974,Z1974⟩,⟨(R Z3050 u115 115),(R (R Z6989 u89 89) u122 122),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z403,Z4354,Z403,Z403⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5253,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨Z2212,(R Z6322 u105 105),Z2212,Z2212⟩,⟨Z3337,Z7135,Z3337,Z3337⟩⟩,⟨⟨Z647,Z4686,Z647,Z647⟩,⟨(R u96 Z1549 96),Z5503,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2389 112),(R Z6680 u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3528,Z7294,Z3528,Z3528⟩⟩,⟨⟨Z894,Z4906,Z894,Z894⟩,⟨(R (R Z1762 u97 97) u114 114),Z5804,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2750,Z6816,Z2750,Z2750⟩,⟨Z3823,Z7451,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z283,Z4158,(R (R Z7800 u105 105) u122 122),Z283⟩,⟨(R u21 Z1160 21),Z5139,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u119 (R u99 Z2020 99) 119),Z6150,(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,⟨(R u125 Z3141 125),(R Z7040 u74 74),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z519,Z4434,Z519,Z519⟩,⟨(R Z1409 u89 89),Z5278,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2255 48),(R Z6390 u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3399,(R Z7183 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z671,Z4751,Z671,Z671⟩,⟨(R u32 Z1580 32),Z5606,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2431 112),(R Z6737 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3618,Z7324,Z3618,Z3618⟩⟩,⟨⟨(R u51 Z946 51),Z4963,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u99 Z1853 99),Z5868,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u119 Z2823 119),(R Z6864 u105 105),(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3855,Z7499,Z3855,Z3855⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R (R Z7519 u89 89) u122 122),(R u65 Z21 65)⟩,⟨(R Z957 u17 17),Z4985,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1873,Z5879,Z1873,Z1873⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z6884 u74 74),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z293,Z4178,(R (R Z7824 u105 105) u122 122),Z293⟩,⟨(R u119 Z1193 119),Z5145,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2035 48),(R Z6172 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u125 (R Z3152 u117 117) 125),(R Z7048 u74 74),(R u125 (R Z3152 u117 117) 125),(R u125 (R Z3152 u117 117) 125)⟩⟩,⟨⟨Z531,Z4454,Z531,Z531⟩,⟨(R u32 Z1418 32),Z5289,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2273 112),(R Z6405 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3424,(R (R Z7191 u74 74) u89 89),Z3424,Z3424⟩⟩,⟨⟨Z692,Z4758,Z692,Z692⟩,⟨(R u96 Z1601 96),Z5625,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2436 112),(R Z6745 u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3637,(R Z7343 u89 89),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3974,(R Z7578 u89 89),(R u1 Z99 1)⟩,⟨Z1023,Z5053,Z1023,Z1023⟩,⟨Z1930,Z5974,Z1930,Z1930⟩,⟨Z2965,(R (R Z6910 u74 74) u105 105),Z2965,Z2965⟩⟩,⟨⟨(R Z322 u5 5),Z4242,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1236 96),Z5185,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),(R (R Z6222 u74 74) u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3233 u55 55) u61 61),(R Z7079 u122 122),(R (R Z3233 u55 55) u61 61),(R (R Z3233 u55 55) u61 61)⟩⟩,⟨⟨(R Z563 u67 67),Z4526,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1457 96),Z5368,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2319 u61 61),(R (R Z6506 u89 89) u105 105),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3456,(R Z7217 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z738,Z4800,Z738,Z738⟩,⟨(R u32 Z1642 32),Z5688,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2475 112),Z6769,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3684,Z7390,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4046,(R Z7616 u105 105),(R Z165 u2 2)⟩,⟨(R u21 Z1096 21),Z5071,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1959,Z6040,Z1959,Z1959⟩,⟨Z3028,(R Z6960 u89 89),Z3028,Z3028⟩⟩,⟨⟨Z359,Z4306,Z359,Z359⟩,⟨Z1315,Z5235,Z1315,Z1315⟩,⟨Z2156,Z6274,Z2156,Z2156⟩,⟨Z3319,Z7105,Z3319,Z3319⟩⟩,⟨⟨(R Z617 u74 74),Z4618,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1522 32),Z5464,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2362 48),(R Z6602 u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3510,(R Z7255 u74 74),Z3510,Z3510⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4850,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),Z5744,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 Z2672 116),Z6798,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3756,Z7421,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4114,(R Z7725 u89 89),(R u65 Z238 65)⟩,⟨Z1141,Z5116,Z1141,Z1141⟩,⟨(R Z1999 u35 35),(R Z6102 u74 74),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z3075,(R Z7009 u105 105),Z3075,Z3075⟩⟩,⟨⟨Z471,Z4374,Z471,Z471⟩,⟨Z1368,Z5259,Z1368,Z1368⟩,⟨(R u99 Z2232 99),Z6350,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3372,(R Z7153 u105 105),Z3372,Z3372⟩⟩,⟨⟨Z653,Z4718,Z653,Z653⟩,⟨(R u96 Z1560 96),Z5512,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2403 48),Z6717,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3560,(R Z7304 u122 122),Z3560,Z3560⟩⟩,⟨⟨Z921,Z4915,Z921,Z921⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5815,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨Z2774,(R (R Z6836 u89 89) u122 122),Z2774,Z2774⟩,⟨Z3830,(R (R Z7471 u105 105) u122 122),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,Z7526,(R u65 Z31 65)⟩,⟨(R (R Z988 u67 67) u115 115),Z5000,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5934,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2865 u52 52) u55 55),Z6891,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z297,Z4194,Z297,Z297⟩,⟨(R u32 Z1206 32),Z5152,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),(R Z6182 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u125 (R Z3157 u117 117) 125),Z7055,(R u125 (R Z3157 u117 117) 125),(R u125 (R Z3157 u117 117) 125)⟩⟩,⟨⟨(R Z536 u9 9),Z4470,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1426 32),Z5298,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),Z6411,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3433,(R Z7197 u74 74),Z3433,Z3433⟩⟩,⟨⟨Z697,Z4762,Z697,Z697⟩,⟨(R u96 Z1606 96),Z5636,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2457 48),(R Z6750 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3658,(R (R Z7350 u89 89) u122 122),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z146,Z3990,(R (R Z7585 u89 89) u122 122),Z146⟩,⟨(R u116 Z1030 116),Z5059,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1937,Z5992,Z1937,Z1937⟩,⟨Z2999,Z6919,Z2999,Z2999⟩⟩,⟨⟨Z335,Z4258,Z335,Z335⟩,⟨(R u96 Z1244 96),Z5197,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6227 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u125 (R u119 Z3251 119) 125),Z7085,(R u125 (R u119 Z3251 119) 125),(R u125 (R u119 Z3251 119) 125)⟩⟩,⟨⟨Z568,Z4546,Z568,Z568⟩,⟨(R u21 Z1471 21),Z5432,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u125 Z2335 125),(R (R Z6524 u89 89) u122 122),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3463,(R (R Z7224 u74 74) u122 122),Z3463,Z3463⟩⟩,⟨⟨Z745,Z4804,Z745,Z745⟩,⟨(R u96 Z1646 96),Z5696,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2479 112),Z6777,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3701,Z7401,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z186,Z4062,(R (R Z7690 u89 89) u105 105),Z186⟩,⟨(R u21 Z1101 21),Z5088,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1967,Z6050,Z1967,Z1967⟩,⟨Z3035,Z6966,Z3035,Z3035⟩⟩,⟨⟨Z380,Z4322,Z380,Z380⟩,⟨Z1324,Z5240,Z1324,Z1324⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),Z6285,(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,⟨Z3325,(R Z7123 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z628,Z4646,Z628,Z628⟩,⟨(R u32 Z1532 32),Z5478,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),(R Z6634 u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3517,(R (R Z7273 u74 74) u105 105),Z3517,Z3517⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4869,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5752,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6804,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3761,(R Z7439 u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z263,Z4130,Z7746,Z263⟩,⟨(R Z1145 u85 85),Z5122,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u119 (R u99 Z2009 99) 119),Z6110,(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨(R u116 Z3087 116),(R Z7020 u105 105),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4406,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1376,Z5263,Z1376,Z1376⟩,⟨Z2242,Z6364,Z2242,Z2242⟩,⟨Z3384,(R Z7170 u122 122),Z3384,Z3384⟩⟩,⟨⟨Z660,Z4734,Z660,Z660⟩,⟨(R u32 Z1573 32),Z5537,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2408 48),(R Z6724 u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3589,Z7312,Z3589,Z3589⟩⟩,⟨⟨(R Z933 u114 114),Z4926,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R Z1844 u52 52),Z5840,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2781 u114 114) u117 117),Z6843,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3845,(R Z7486 u122 122),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3879,(R Z7543 u122 122),(R u65 Z65 65)⟩,⟨Z992,Z5022,Z992,Z992⟩,⟨(R (R Z1918 u97 97) u117 117),Z5955,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u119 Z2870 119),(R Z6898 u122 122),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z305,Z4210,Z305,Z305⟩,⟨(R u32 Z1215 32),Z5164,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),(R Z6194 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3181 u61 61),(R Z7065 u122 122),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z545,Z4486,Z545,Z545⟩,⟨(R u96 Z1440 96),Z5305,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),(R Z6423 u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3439,(R (R Z7204 u74 74) u89 89),Z3439,Z3439⟩⟩,⟨⟨(R Z719 u74 74),Z4773,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1628 32),Z5657,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2462 48),(R Z6756 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3665,(R Z7359 u122 122),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z151,Z4010,Z7592,Z151⟩,⟨Z1036,Z5063,Z1036,Z1036⟩,⟨Z1950,(R Z6018 u122 122),Z1950,Z1950⟩,⟨(R u51 Z3007 51),Z6941,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R Z348 u67 67),Z4274,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5213,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z6242,Z2136,Z2136⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7092 u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z586,Z4566,Z586,Z586⟩,⟨(R u21 Z1483 21),Z5440,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2348,(R Z6541 u105 105),Z2348,Z2348⟩,⟨Z3488,(R (R (R Z7241 u74 74) u89 89) u105 105),Z3488,Z3488⟩⟩,⟨⟨Z749,Z4808,Z749,Z749⟩,⟨(R u96 Z1650 96),Z5712,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2483 112),Z6783,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3708,(R Z7408 u122 122),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4078,(R (R Z7705 u89 89) u105 105),(R Z190 u67 67)⟩,⟨Z1114,Z5093,Z1114,Z1114⟩,⟨Z1971,Z6070,Z1971,Z1971⟩,⟨Z3044,(R Z6984 u89 89),Z3044,Z3044⟩⟩,⟨⟨Z391,Z4342,Z391,Z391⟩,⟨Z1333,Z5244,Z1333,Z1333⟩,⟨Z2189,(R Z6306 u89 89),Z2189,Z2189⟩,⟨Z3331,(R Z7130 u105 105),Z3331,Z3331⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4666,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z5490,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2386 112),(R (R Z6644 u105 105) u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3524,(R Z7285 u74 74),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4900,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,Z5797,Z1749,Z1749⟩,⟨Z2734,(R Z6811 u105 105),Z2734,Z2734⟩,⟨Z3810,(R Z7446 u105 105),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4146,(R Z7760 u122 122),(R (R Z270 u2 2) u5 5)⟩,⟨(R u21 Z1149 21),Z5133,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u99 Z2016 99),Z6130,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u125 Z3134 125),(R Z7037 u74 74),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z512,Z4422,Z512,Z512⟩,⟨Z1406,Z5267,Z1406,Z1406⟩,⟨(R u48 Z2249 48),(R Z6376 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3394,(R Z7178 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z668,Z4742,Z668,Z668⟩,⟨(R u32 Z1577 32),Z5597,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2428 112),Z6732,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3615,Z7318,Z3615,Z3615⟩⟩,⟨⟨(R u51 Z943 51),Z4935,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u99 Z1848 99),Z5859,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2786 u114 114),Z6858,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3852,(R Z7494 u105 105),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3883,(R Z7550 u105 105),(R Z87 u74 74)⟩,⟨Z1017,Z5028,Z1017,Z1017⟩,⟨Z1924,(R Z5963 u74 74),Z1924,Z1924⟩,⟨(R u125 (R u113 Z2930 113) 125),(R Z6904 u74 74),(R u125 (R u113 Z2930 113) 125),(R u125 (R u113 Z2930 113) 125)⟩⟩,⟨⟨Z310,Z4226,Z310,Z310⟩,⟨(R u32 Z1221 32),Z5176,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),(R (R Z6206 u74 74) u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u125 Z3193 125),(R Z7071 u89 89),(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨Z557,Z4502,Z557,Z557⟩,⟨(R u96 Z1450 96),Z5309,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2304,Z6444,Z2304,Z2304⟩,⟨Z3451,(R Z7210 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z724,Z4782,Z724,Z724⟩,⟨(R u32 Z1632 32),Z5673,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2471 48),(R Z6762 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3672,Z7375,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z161,Z4026,(R Z7609 u122 122),Z161⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5067,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1955,(R Z6034 u74 74),Z1955,Z1955⟩,⟨Z3018,Z6951,Z3018,Z3018⟩⟩,⟨⟨Z353,Z4290,Z353,Z353⟩,⟨Z1309,Z5224,Z1309,Z1309⟩,⟨Z2142,Z6254,Z2142,Z2142⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7099,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z591,Z4594,Z591,Z591⟩,⟨(R (R Z1513 u85 85) u89 89),Z5452,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2352 48),(R Z6557 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3495,(R Z7249 u74 74),Z3495,Z3495⟩⟩,⟨⟨Z773,Z4828,Z773,Z773⟩,⟨(R u96 Z1654 96),Z5727,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2519 113),Z6791,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3733,Z7415,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4098,(R (R Z7713 u89 89) u105 105),(R u65 Z225 65)⟩,⟨Z1137,Z5106,Z1137,Z1137⟩,⟨Z1975,Z6084,Z1975,Z1975⟩,⟨(R Z3051 u115 115),(R Z6990 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z404,Z4358,Z404,Z404⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5254,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R Z2214 u35 35),(R Z6324 u105 105),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3339,(R Z7145 u105 105),Z3339,Z3339⟩⟩,⟨⟨Z648,Z4690,Z648,Z648⟩,⟨(R u96 Z1556 96),Z5505,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2390 112),Z6684,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3531,(R Z7296 u89 89),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4908,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1763 u97 97) u114 114),Z5810,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2754,(R Z6829 u89 89),Z2754,Z2754⟩,⟨Z3826,(R Z7461 u105 105),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z285,Z4162,(R Z7801 u105 105),Z285⟩,⟨(R u21 Z1162 21),Z5140,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u99 Z2021 99),(R Z6158 u122 122),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R u125 Z3143 125),(R (R Z7042 u74 74) u89 89),(R u125 Z3143 125),(R u125 Z3143 125)⟩⟩,⟨⟨Z520,Z4438,Z520,Z520⟩,⟨(R Z1410 u89 89),Z5280,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2259 48),(R Z6391 u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3412,(R (R Z7185 u74 74) u122 122),Z3412,Z3412⟩⟩,⟨⟨Z676,Z4753,Z676,Z676⟩,⟨(R u32 Z1581 32),Z5618,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2432 112),Z6738,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3619,(R Z7325 u105 105),Z3619,Z3619⟩⟩,⟨⟨Z953,Z4979,Z953,Z953⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5870,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u119 Z2833 119),(R (R Z6866 u105 105) u122 122),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3859,(R Z7512 u89 89),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7520 u89 89),(R u65 Z22 65)⟩,⟨Z967,Z4986,Z967,Z967⟩,⟨(R (R Z1893 u5 5) u33 33),Z5883,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2840,Z6885,Z2840,Z2840⟩⟩,⟨⟨Z294,Z4182,(R Z7825 u105 105),Z294⟩,⟨(R Z1195 u85 85),Z5146,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2038 48),(R Z6174 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u125 (R Z3153 u117 117) 125),(R (R Z7050 u74 74) u122 122),(R u125 (R Z3153 u117 117) 125),(R u125 (R Z3153 u117 117) 125)⟩⟩,⟨⟨Z532,Z4458,Z532,Z532⟩,⟨(R u32 Z1419 32),Z5290,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),(R Z6407 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3427,(R Z7192 u74 74),Z3427,Z3427⟩⟩,⟨⟨Z693,Z4759,Z693,Z693⟩,⟨(R u96 Z1602 96),Z5632,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2437 112),Z6746,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3639,(R Z7345 u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3978,(R Z7580 u89 89),(R u1 Z100 1)⟩,⟨(R u116 Z1024 116),Z5056,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1931,Z5978,Z1931,Z1931⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6912 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z323 u5 5),Z4246,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1238 96),Z5186,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),(R (R Z6223 u74 74) u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3235 u55 55) u61 61),Z7080,(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨(R Z564 u67 67),Z4530,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1458 96),Z5414,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u125 Z2329 125),(R Z6514 u89 89),(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3458,(R Z7219 u74 74),Z3458,Z3458⟩⟩,⟨⟨Z739,Z4801,Z739,Z739⟩,⟨(R u96 Z1643 96),Z5692,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2476 112),Z6771,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3688,(R Z7395 u122 122),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z180,Z4050,(R Z7624 u122 122),Z180⟩,⟨(R u21 Z1098 21),Z5072,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1960,Z6042,Z1960,Z1960⟩,⟨Z3029,Z6961,Z3029,Z3029⟩⟩,⟨⟨Z377,Z4310,Z377,Z377⟩,⟨Z1316,Z5236,Z1316,Z1316⟩,⟨Z2162,Z6276,Z2162,Z2162⟩,⟨Z3321,(R Z7118 u89 89),Z3321,Z3321⟩⟩,⟨⟨Z618,Z4622,Z618,Z618⟩,⟨(R u32 Z1523 32),Z5475,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2363 48),Z6612,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3512,(R (R Z7265 u74 74) u105 105),Z3512,Z3512⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4854,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨(R u116 Z2673 116),(R Z6799 u105 105),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3758,(R Z7434 u89 89),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z247,Z4118,(R (R Z7730 u89 89) u122 122),Z247⟩,⟨(R Z1142 u85 85),Z5117,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2001 u55 55),(R Z6104 u74 74),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z3077 u52 52),Z7014,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z472,Z4378,Z472,Z472⟩,⟨Z1371,Z5260,Z1371,Z1371⟩,⟨(R u99 Z2233 99),Z6352,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3375,(R (R Z7155 u105 105) u122 122),Z3375,Z3375⟩⟩,⟨⟨Z654,Z4726,Z654,Z654⟩,⟨(R u96 Z1561 96),Z5523,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2404 48),Z6718,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3561,Z7307,Z3561,Z3561⟩⟩,⟨⟨Z923,Z4916,Z923,Z923⟩,⟨Z1818,Z5816,Z1818,Z1818⟩,⟨Z2775,(R Z6837 u89 89),Z2775,Z2775⟩,⟨Z3831,(R Z7472 u105 105),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3876,(R Z7528 u122 122),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨Z989,Z5001,Z989,Z989⟩,⟨Z1899,(R Z5943 u122 122),Z1899,Z1899⟩,⟨(R Z2866 u52 52),Z6893,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z298,Z4198,Z298,Z298⟩,⟨(R u32 Z1209 32),Z5158,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),(R (R Z6190 u74 74) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3158,Z7058,Z3158,Z3158⟩⟩,⟨⟨(R Z538 u9 9),Z4474,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1430 32),Z5301,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2281 112),Z6418,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3434,(R (R Z7199 u74 74) u122 122),Z3434,Z3434⟩⟩,⟨⟨Z705,Z4763,Z705,Z705⟩,⟨(R u96 Z1607 96),Z5649,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2458 48),(R Z6751 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3660,(R Z7351 u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z147,Z3998,(R Z7586 u89 89),Z147⟩,⟨(R u116 Z1031 116),Z5060,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1942,Z5998,Z1942,Z1942⟩,⟨(R u51 Z3004 51),(R Z6925 u105 105),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z336,Z4262,Z336,Z336⟩,⟨(R u96 Z1245 96),Z5203,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6228 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u125 (R u119 Z3252 119) 125),Z7087,(R u125 (R u119 Z3252 119) 125),(R u125 (R u119 Z3252 119) 125)⟩⟩,⟨⟨Z569,Z4550,Z569,Z569⟩,⟨(R u21 Z1474 21),Z5434,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u125 Z2337 125),(R Z6525 u89 89),(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3464,(R Z7225 u74 74),Z3464,Z3464⟩⟩,⟨⟨Z746,Z4805,Z746,Z746⟩,⟨(R u96 Z1647 96),Z5704,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2480 112),Z6779,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3703,Z7403,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z187,Z4066,(R Z7692 u89 89),Z187⟩,⟨(R u21 Z1102 21),Z5089,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1968,(R Z6058 u89 89),Z1968,Z1968⟩,⟨Z3037,(R Z6968 u122 122),Z3037,Z3037⟩⟩,⟨⟨Z382,Z4330,Z382,Z382⟩,⟨Z1325,Z5241,Z1325,Z1325⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),Z6288,(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,⟨Z3326,(R (R Z7125 u89 89) u122 122),Z3326,Z3326⟩⟩,⟨⟨Z634,Z4654,Z634,Z634⟩,⟨(R u32 Z1533 32),Z5479,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2377 112),(R Z6636 u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3519,(R (R (R Z7275 u74 74) u105 105) u122 122),Z3519,Z3519⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4871,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5785,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6807 u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3762,(R (R Z7441 u89 89) u122 122),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z267,Z4134,(R Z7749 u105 105),Z267⟩,⟨(R Z1146 u85 85),Z5123,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u99 Z2010 99),Z6114,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u116 Z3098 116),(R Z7028 u122 122),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4410,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1380,Z5264,Z1380,Z1380⟩,⟨(R u48 Z2243 48),Z6370,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3385,(R Z7174 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z665,Z4736,Z665,Z665⟩,⟨(R u32 Z1574 32),Z5553,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2409 48),Z6726,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3591,(R Z7313 u105 105),Z3591,Z3591⟩⟩,⟨⟨(R Z934 u114 114),Z4930,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R u99 Z1845 99),Z5849,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6845 u122 122),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3847,(R Z7490 u89 89),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3880,Z7544,(R u65 Z67 65)⟩,⟨(R Z1014 u52 52),Z5025,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5956,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z6899,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z306,Z4214,Z306,Z306⟩,⟨(R u32 Z1216 32),Z5167,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),(R Z6196 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3182 u61 61),Z7066,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z548,Z4490,Z548,Z548⟩,⟨(R u96 Z1444 96),Z5306,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,(R Z6424 u105 105),Z2295,Z2295⟩,⟨Z3445,(R Z7205 u74 74),Z3445,Z3445⟩⟩,⟨⟨(R Z720 u74 74),Z4775,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1629 32),Z5658,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2466 48),(R (R Z6757 u74 74) u105 105),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3666,Z7360,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z158,Z4014,(R Z7594 u122 122),Z158⟩,⟨(R u21 Z1044 21),Z5064,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1951,(R Z6020 u122 122),Z1951,Z1951⟩,⟨(R u51 Z3008 51),Z6946,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z349 u67 67),Z4278,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5215,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2138,Z6244,Z2138,Z2138⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7093,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z587,Z4578,Z587,Z587⟩,⟨(R Z1489 u61 61),Z5441,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2349 48),(R Z6542 u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3489,(R (R Z7243 u74 74) u89 89),Z3489,Z3489⟩⟩,⟨⟨Z761,Z4810,Z761,Z761⟩,⟨(R u96 Z1651 96),Z5718,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2484 112),Z6785,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3716,Z7409,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4082,(R Z7707 u89 89),(R Z191 u67 67)⟩,⟨Z1121,Z5097,Z1121,Z1121⟩,⟨Z1972,(R Z6074 u105 105),Z1972,Z1972⟩,⟨(R Z3046 u115 115),(R (R Z6985 u89 89) u105 105),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z392,Z4346,Z392,Z392⟩,⟨(R (R Z1354 u74 74) u89 89),Z5245,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2193,Z6310,Z2193,Z2193⟩,⟨Z3333,Z7132,Z3333,Z3333⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4670,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5491,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2387 112),(R Z6646 u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3525,(R (R Z7290 u74 74) u122 122),Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4903,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5799,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2748,Z6813,Z2748,Z2748⟩,⟨Z3813,Z7448,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4150,Z7761,(R (R Z272 u2 2) u5 5)⟩,⟨(R u21 Z1151 21),Z5137,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2018,Z6138,Z2018,Z2018⟩,⟨(R u125 Z3135 125),(R Z7038 u74 74),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z517,Z4426,Z517,Z517⟩,⟨(R Z1407 u89 89),Z5272,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2253 48),Z6384,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3395,(R Z7180 u74 74),Z3395,Z3395⟩⟩,⟨⟨Z669,Z4744,Z669,Z669⟩,⟨(R u32 Z1578 32),Z5601,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2429 112),Z6734,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3616,(R Z7321 u89 89),Z3616,Z3616⟩⟩,⟨⟨Z944,Z4953,Z944,Z944⟩,⟨(R u116 (R u99 Z1850 99) 116),Z5860,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u119 Z2821 119),(R Z6860 u122 122),(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3853,Z7496,Z3853,Z3853⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3884,(R Z7558 u122 122),(R u1 Z89 1)⟩,⟨Z1018,Z5036,Z1018,Z1018⟩,⟨Z1925,(R Z5964 u74 74),Z1925,Z1925⟩,⟨Z2958,(R (R Z6906 u74 74) u89 89),Z2958,Z2958⟩⟩,⟨⟨Z319,Z4230,Z319,Z319⟩,⟨(R u96 Z1229 96),Z5178,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),(R (R Z6208 u74 74) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3210 u122 122),Z7072,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R Z559 u67 67),Z4506,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1451 96),Z5312,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2306,(R Z6494 u89 89),Z2306,Z2306⟩,⟨Z3452,(R (R Z7212 u74 74) u122 122),Z3452,Z3452⟩⟩,⟨⟨Z735,Z4784,Z735,Z735⟩,⟨(R u32 Z1633 32),Z5674,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2472 112),Z6765,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3675,(R Z7378 u105 105),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4030,Z7610,(R Z162 u2 2)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5068,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1956,(R Z6035 u74 74),Z1956,Z1956⟩,⟨(R u51 Z3019 51),(R Z6952 u105 105),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z354,Z4294,Z354,Z354⟩,⟨Z1310,Z5230,Z1310,Z1310⟩,⟨Z2144,Z6262,Z2144,Z2144⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7100 u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z613 u74 74),Z4602,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1519,Z5453,Z1519,Z1519⟩,⟨(R u48 Z2359 48),(R Z6558 u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3496,(R (R Z7250 u74 74) u105 105),Z3496,Z3496⟩⟩,⟨⟨Z774,Z4831,Z774,Z774⟩,⟨(R u96 Z1655 96),Z5732,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),Z6793,(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,⟨Z3735,(R Z7416 u105 105),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4102,(R (R (R Z7715 u89 89) u105 105) u122 122),(R u65 Z227 65)⟩,⟨Z1138,Z5107,Z1138,Z1138⟩,⟨Z1976,(R Z6090 u122 122),Z1976,Z1976⟩,⟨Z3052,(R Z6994 u105 105),Z3052,Z3052⟩⟩,⟨⟨Z405,Z4362,Z405,Z405⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5256,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R u99 Z2223 99),Z6330,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3341,Z7147,Z3341,Z3341⟩⟩,⟨⟨Z650,Z4702,Z650,Z650⟩,⟨(R u96 Z1557 96),Z5506,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2399,(R Z6704 u122 122),Z2399,Z2399⟩,⟨Z3553,Z7299,Z3553,Z3553⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4909,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1796 99),Z5811,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6831 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3827,(R Z7465 u122 122),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z287,Z4166,(R Z7809 u122 122),Z287⟩,⟨(R u119 Z1181 119),Z5141,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 (R u99 Z2022 99) 119),Z6162,(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,⟨(R u125 Z3144 125),(R Z7043 u74 74),(R u125 Z3144 125),(R u125 Z3144 125)⟩⟩,⟨⟨Z522,Z4442,Z522,Z522⟩,⟨(R Z1412 u89 89),Z5282,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2260 48),(R Z6392 u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3417,(R Z7186 u74 74),Z3417,Z3417⟩⟩,⟨⟨Z678,Z4754,Z678,Z678⟩,⟨(R u32 Z1582 32),Z5621,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2433 112),Z6740,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3620,Z7327,Z3620,Z3620⟩⟩,⟨⟨(R u51 Z954 51),Z4980,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u116 Z1860 116),Z5871,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z6867 u105 105),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,⟨Z3860,(R Z7514 u89 89),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34254 ok34254)
