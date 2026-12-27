import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s16542 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 9372081013107238862932) (lf 2113602) (lf 2113602)) (node (lf 4228309031) (lf 738675005982015514) (lf 4228309031) (lf 4228309031)) (lf 6241820701) (lf 3539321)) (node (node (lf 783713206245908614) (lf 111061479538708) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12819325111) (lf 966694) (lf 12819325111) (lf 12819325111)) (lf 16174932143) (lf 6715425574329711493144)) (node (node (lf 1270064576834289691) (lf 111061479538758) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 118761216090248) (lf 3285391) (lf 7527046288075924013086)) (node (node (lf 1324087980348211239) (lf 9529769998) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 119860996235410) (lf 3522871) (lf 9298275998224501112872))) (node (node (node (lf 22541666230281) (lf 725156514947497992) (lf 22541666230281) (lf 22541666230281)) (node (lf 8120639513) (lf 909811795043631130) (lf 8120639513) (lf 8120639513)) (lf 8523604047) (lf 837748700024881168)) (node (node (lf 7674638256168252850316) (lf 10805755926) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564833) (lf 1126010965704917062) (lf 1564833) (lf 1564833)) (lf 1684415537855774774) (lf 7526983236581629083676)) (node (node (lf 33537051025421) (lf 141300801126474) (lf 33537051025421) (lf 33537051025421)) (lf 12249052440094493458500) (lf 3244303) (lf 8855274911780210950174)) (node (node (lf 12550791341) (lf 90167872618516) (lf 12550791341) (lf 12550791341)) (lf 103367511432038939215052822) (lf 3162439) (lf 8043618185729653817398))) (node (node (node (lf 110512261243017) (lf 88520081440780) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685107355) (lf 7748542328248197529636) (lf 12685107355) (lf 12685107355)) (lf 106390194915959185433296928) (lf 810743594935025710)) (node (node (lf 47832447049751) (lf 88521021767706) (lf 47832447049751) (lf 47832447049751)) (lf 1613893) (lf 13946297033705294348346) (lf 8043564128240474112028)) (node (node (lf 52231030431771) (lf 74771488473096) (lf 52231030431771) (lf 52231030431771)) (lf 114912858300559) (lf 3277083) (lf 7379481348182792060968)) (node (node (lf 1417357) (lf 6979895316) (lf 1417357) (lf 1417357)) (lf 14564384921) (lf 3342675) (lf 8855337977568157040698))) (node (node (node (lf 112710479093893) (lf 738678859104550926) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685107373) (lf 115454224416806) (lf 12685107373) (lf 12685107373)) (lf 62129453998121) (lf 8043618164838932889616)) (node (node (lf 84628054252200188107210760) (lf 17247830054) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1468220762757849154) (lf 2105473) (lf 9297996768450533867548)) (node (node (lf 270361) (lf 76970511876108) (lf 270361) (lf 270361)) (lf 14027432137) (lf 3211559) (lf 9150422822457658785832)) (node (node (lf 11879702673) (lf 738672806958759958) (lf 11879702673) (lf 11879702673)) (lf 122610245066955) (lf 3342691) (lf 9372080998813587701818)))) (node (node (node (node (lf 9798992004) (lf 9372026971011221946454) (lf 9798992004) (lf 9798992004)) (node (lf 65424633159703) (lf 909811792090546202) (lf 65424633159703) (lf 65424633159703)) (lf 14832853205) (lf 3391869)) (node (node (lf 927837191354310790) (lf 137449758998548) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819292335) (lf 13153910852) (lf 12819292335) (lf 12819292335)) (lf 17114456239) (lf 7379535382582227583000)) (node (node (lf 120409073885339) (lf 141301337702470) (lf 120409073885339) (lf 120409073885339)) (lf 58829979623499) (lf 3350935) (lf 6715425577628246376478)) (node (node (lf 1384489) (lf 82465922400276) (lf 1384489) (lf 1384489)) (lf 46734814781461) (lf 3408193) (lf 9372026947921477763116))) (node (node (node (lf 1188989886728962057) (lf 1157509775756574728) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12416622761) (lf 90164651409444) (lf 12416622761) (lf 12416622761)) (lf 17114587355) (lf 900803493190197272)) (node (node (lf 14161207443) (lf 88521021112346) (lf 14161207443) (lf 14161207443)) (node (lf 2105533) (lf 7919697990) (lf 2105533) (lf 2105533)) (lf 140754200232120) (lf 8855148809891132719132)) (node (node (lf 85837127663781805736280084) (lf 141301337997394) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 13758980293) (lf 3457297) (lf 8043681222930297585694)) (node (node (lf 1417261) (lf 111055640772628) (lf 1417261) (lf 1417261)) (lf 999917878962176150) (lf 3424585) (lf 9150485880549023481910))) (node (node (node (lf 7379454317793767399556) (lf 738678858970333196) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16845856923) (lf 115459727441956) (lf 16845856923) (lf 16845856923)) (lf 1810641) (lf 5829873768000938803216)) (node (node (lf 118207768879251) (lf 90170758578212) (lf 118207768879251) (lf 118207768879251)) (lf 1459212463857246274) (lf 139654890217658) (lf 9150395794262824747036)) (node (node (lf 86441664369572614550798350) (lf 882780298319020040) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1712209) (lf 3440925) (lf 9297942731852075089960)) (node (node (lf 1360121175547961358) (lf 111057654333460) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 16711884953) (lf 3375457) (lf 9150512904345811009594))) (node (node (node (lf 918828892453732493) (lf 945844441963970574) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12684992669) (lf 137447141326886) (lf 12684992669) (lf 12684992669)) (lf 16980517069) (lf 9372080975723843518480)) (node (node (lf 119309428007063) (lf 137449758998566) (lf 119309428007063) (lf 119309428007063)) (lf 57729796874311) (lf 1056881) (lf 8043708243428550230044)) (node (node (lf 1319065) (lf 1125976880844161036) (lf 1319065) (lf 1319065)) (lf 1728595) (lf 3424553) (lf 9298059825442386935848)) (node (node (lf 20535787574) (lf 945838390623125526) (lf 20535787574) (lf 20535787574)) (lf 138003407855771) (lf 3408241) (lf 8855401035659521736776)))) (node (node (node (node (lf 11074117765) (lf 9372063002007264231514) (lf 11074117765) (lf 11074117765)) (node (lf 104465954168982) (lf 84670314496026) (lf 104465954168982) (lf 104465954168982)) (lf 14832804045) (lf 3506557)) (node (node (lf 26939175854089) (lf 88520752676886) (lf 26939175854089) (lf 26939175854089)) (node (lf 516153) (lf 9224281871739832057924) (lf 516153) (lf 516153)) (lf 13577380161131920359472) (lf 9298059816646293913624)) (node (node (lf 837756402579759250) (lf 2105414) (lf 837756402579759250) (lf 837756402579759250)) (lf 12175328519692063694914) (lf 3514795) (lf 7896026205547059920926)) (node (node (lf 57727112224777) (lf 84669374873620) (lf 57727112224777) (lf 57727112224777)) (lf 990910679573217476) (lf 3522881) (lf 8855337970971087274030))) (node (node (node (lf 110511187370119) (lf 945844441561317384) (lf 110511187370119) (lf 110511187370119)) (node (lf 16711622825) (lf 1125990074983694372) (lf 16711622825) (lf 16711622825)) (lf 14966972575) (lf 900805692213452828)) (node (node (lf 46731190542357) (lf 88521021374490) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450145) (lf 13556957258) (lf 1450145) (lf 1450145)) (lf 69827377979451) (lf 6862945485923151052828)) (node (node (lf 8117414157133615939724) (lf 141304022384744) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 14027432133) (lf 3293461) (lf 8043744273325080887326)) (node (node (lf 1351112876781576204) (lf 7919157268) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 8120901719) (lf 3244363) (lf 8043744286519220420662))) (node (node (node (lf 42334217707533) (lf 1157540562351046668) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094124061) (lf 137449960325156) (lf 4094124061) (lf 4094124061)) (lf 2105561) (lf 6346391609265000529936)) (node (node (lf 6715326495144419672198) (lf 17248321572) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 954875284611965060) (lf 14020102025499227422780) (lf 8043600157037493141532)) (node (node (lf 7010483411371519295630) (lf 1125974681820905480) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 5436448785) (lf 3408159) (lf 7896026211044618059816)) (node (node (lf 12819226767) (lf 14093533204) (lf 12819226767) (lf 12819226767)) (lf 52232909905947) (lf 3490145) (lf 9298122885732774887482))) (node (node (node (lf 43432789811215) (lf 1125988427059118094) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228341807) (lf 111058593857574) (lf 4228341807) (lf 4228341807)) (lf 16913400012) (lf 7895909108658213191704)) (node (node (lf 1269787) (lf 107760797139012) (lf 1269787) (lf 1269787)) (lf 99135754527527676485877768) (lf 2105585) (lf 9298140883638609985564)) (node (node (lf 160532187643941) (lf 909805195020632078) (lf 160532187643941) (lf 160532187643941)) (lf 1522266157846519874) (lf 3457327) (lf 9298086847040151207976)) (node (node (lf 103366442524836) (lf 1125982378402299926) (lf 103366442524836) (lf 103366442524836)) (lf 9224371956933029675162) (lf 3539313) (lf 9372026963314640552008)))) (node (node (node (node (lf 9597689991) (lf 9372081028500401651824) (lf 9597689991) (lf 9597689991)) (node (lf 8120639543) (lf 945840589646643226) (lf 8120639543) (lf 8120639543)) (lf 6376087631) (lf 3473791)) (node (node (lf 82209907429036952849072136) (lf 141297311072278) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 466993) (lf 945866977925742662) (lf 466993) (lf 466993)) (lf 69827109511223) (lf 6346391615862070296604)) (node (node (lf 981886983952621714) (lf 141304022384710) (lf 981886983952621714) (lf 981886983952621714)) (lf 14631403723) (lf 3293449) (lf 7527109338470707314718)) (node (node (lf 101166882300068) (lf 90162503909396) (lf 101166882300068) (lf 101166882300068)) (lf 65426781003847) (lf 3227973) (lf 9371765743541136310324))) (node (node (node (lf 92919001325701) (lf 10805641224) (lf 92919001325701) (lf 92919001325701)) (node (lf 8254890043) (lf 909817289648947236) (lf 8254890043) (lf 8254890043)) (lf 778321) (lf 981870486714081308)) (node (node (lf 1237015) (lf 88521021653018) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 966760) (lf 565315) (lf 565315)) (lf 69827243630683) (lf 8043555121041219354652)) (node (node (lf 34636696870935) (lf 9224002615577585745928) (lf 34636696870935) (lf 34636696870935)) (lf 1695823) (lf 3473689) (lf 9298140884738121613342)) (node (node (lf 12684992677) (lf 107759119400980) (lf 12684992677) (lf 12684992677)) (lf 5973286937) (lf 3162451) (lf 9298140897932261146678))) (node (node (node (lf 1207006484530069517) (lf 1125988426924900364) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 4094009373) (lf 107759119400998) (lf 4094009373) (lf 4094009373)) (lf 9445732885817342951584) (lf 7379454313390888255504)) (node (node (lf 7896026205551489900678) (lf 111061479538726) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 47834058006599) (lf 2089087) (lf 7822257242551085383708)) (node (node (lf 8191210140627843072142) (lf 882782497342128140) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14027448525) (lf 3260709) (lf 7379535391378320605224)) (node (node (lf 3288670225) (lf 137447141605396) (lf 3288670225) (lf 3288670225)) (lf 67626072629275) (lf 3195235) (lf 9298140900131284402234))) (node (node (node (lf 96216999387271) (lf 10804838420) (lf 96216999387271) (lf 96216999387271)) (node (lf 8523341879) (lf 115456640434214) (lf 8523341879) (lf 8523341879)) (lf 16913105068) (lf 7379409281792660979736)) (node (node (lf 50031738740763) (lf 13154656324) (lf 50031738740763) (lf 50031738740763)) (lf 118761216090308) (lf 3219847) (lf 6420223629252828135454)) (node (node (lf 98967590600869) (lf 78070023503886) (lf 98967590600869) (lf 98967590600869)) (lf 120410953375891) (lf 3227955) (lf 9150566937645734903848)) (node (node (lf 12617949348) (lf 909809595080851478) (lf 12617949348) (lf 12617949348)) (lf 8389369947) (lf 3309943) (lf 9150666037728258162766))))) (node (node (node (node (node (lf 1106053) (lf 9298140915524447191126) (lf 1106053) (lf 1106053)) (node (lf 3691307031) (lf 7453223280784909303834) (lf 3691307031) (lf 3691307031)) (lf 8389369933) (lf 3187075)) (node (node (lf 927828394321764486) (lf 10805379092) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12819325103) (lf 16778215462) (lf 12819325103) (lf 12819325103)) (lf 2089167) (lf 7379508360984463310872)) (node (node (lf 87421711769747) (lf 111059332055110) (lf 87421711769747) (lf 87421711769747)) (lf 972891882211803272) (lf 3293443) (lf 8043555122140730982430)) (node (node (lf 161631296618535) (lf 78073244729358) (lf 161631296618535) (lf 161631296618535)) (lf 119861130453138) (lf 3359035) (lf 9372062974519473537064))) (node (node (node (lf 40133852274697) (lf 1157502079175065608) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639145) (lf 9224281848650087874586) (lf 12416639145) (lf 12416639145)) (lf 8523603999) (lf 900799095143686160)) (node (node (lf 7674638256168252850312) (lf 17248206870) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 2105535) (lf 14093533254) (lf 2105535) (lf 2105535)) (lf 13872528070710259286072) (lf 7600770212876601507868)) (node (node (lf 51129237069837) (lf 115459526295634) (lf 51129237069837) (lf 51129237069837)) (lf 12249052440094493458444) (lf 3375377) (lf 9150422816960100646942)) (node (node (lf 1425580) (lf 1125990074983677972) (lf 1425580) (lf 1425580)) (lf 119311441748119) (lf 3211591) (lf 9297996782744185028662))) (node (node (node (lf 6198790635083801870468) (lf 141296639574028) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16845873339) (lf 111061680865316) (lf 16845873339) (lf 16845873339)) (lf 2105567) (lf 900818886352986164)) (node (node (lf 1252047979033116695) (lf 141297579900954) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 46734412161093) (lf 139105067032763) (lf 6715425576528734748700)) (node (node (lf 34636696838159) (lf 74773770174472) (lf 34636696838159) (lf 34636696838159)) (lf 14966972619) (lf 3293467) (lf 8043564134837543878696)) (node (node (lf 11611185293) (lf 573460) (lf 11611185293) (lf 11611185293)) (lf 14564368585) (lf 3424597) (lf 9150485882748046737466))) (node (node (node (lf 774704907479523460) (lf 88520215805966) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12685107357) (lf 6979895334) (lf 12685107357) (lf 12685107357)) (lf 66527500509225) (lf 7822320286348798918672)) (node (node (lf 84628054252200188107194376) (lf 2105382) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1646665) (lf 1056895) (lf 9371783744745506291740)) (node (node (lf 270353) (lf 909804095509151756) (lf 270353) (lf 270353)) (lf 14027432081) (lf 3260711) (lf 7600959370658021179432)) (node (node (lf 11879686289) (lf 7453223278585886048278) (lf 11879686289) (lf 11879686289)) (lf 138003676356819) (lf 3178857) (lf 8855365006862502707272)))) (node (node (node (node (lf 9463472261) (lf 9372081014206750490710) (lf 9463472261) (lf 9463472261)) (node (lf 93696104730989123407757334) (lf 945840589646381082) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14832853197) (lf 3416479)) (node (node (lf 1187857) (lf 725164212468531222) (lf 1187857) (lf 1187857)) (node (lf 12819292319) (lf 107760058941508) (lf 12819292319) (lf 12819292319)) (lf 139654084542638) (lf 8043618169236979400728)) (node (node (lf 102815008776339) (lf 10805379142) (lf 102815008776339) (lf 102815008776339)) (lf 58829979639883) (lf 3416479) (lf 7896017198347805163550)) (node (node (lf 22542605918217) (lf 10066509844) (lf 22542605918217) (lf 22542605918217)) (lf 12544200349672429731860) (lf 3440961) (lf 9372080991117006307372))) (node (node (node (lf 92918464454791) (lf 738678858701897736) (lf 92918464454791) (lf 92918464454791)) (node (lf 12416622745) (lf 909817289648685092) (lf 12416622745) (lf 12416622745)) (lf 14967070879) (lf 711654507528044572)) (node (node (lf 14161240211) (lf 141297579245594) (lf 14161240211) (lf 14161240211)) (node (lf 1515697) (lf 966726) (lf 1515697) (lf 1515697)) (lf 2056315) (lf 9150296715071022415900)) (node (node (lf 85837127663781805736230924) (lf 1157562557281550418) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 112713566560397) (lf 3490065) (lf 8043699237328807100446)) (node (node (lf 26941055082509) (lf 115454224154644) (lf 26941055082509) (lf 26941055082509)) (lf 999917878962176150) (lf 3457353) (lf 7896134305132256542774))) (node (node (node (lf 1155085) (lf 1157515273583230988) (lf 1155085) (lf 1155085)) (node (lf 1126004373065261210) (lf 9224317882944665042980) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 2105565) (lf 6862891436130552741904)) (node (node (lf 118208171548823) (lf 909817295487451172) (lf 118208171548823) (lf 118208171548823)) (lf 117111747322053) (lf 1144052860663316666) (lf 9371756723147742019612)) (node (node (lf 86441664369572614550765582) (lf 74771488620552) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 5436465169) (lf 3473693) (lf 9371729708147047514152)) (node (node (lf 1450159) (lf 13556596756) (lf 1450159) (lf 1450159)) (lf 1794139) (lf 3408225) (lf 9298086856935755857978))) (node (node (node (lf 7527046286980976582788) (lf 10805690382) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16980091053) (lf 945866977925742630) (lf 16980091053) (lf 16980091053)) (lf 16980517037) (lf 5829873772398985314328)) (node (node (lf 972878685320454294) (lf 141304022384678) (lf 972878685320454294) (lf 972878685320454294)) (lf 57729259986953) (lf 2105599) (lf 8043735265026314502172)) (node (node (lf 1319057) (lf 882782497476739084) (lf 1319057) (lf 1319057)) (lf 50033618231379) (lf 3391789) (lf 9371846801737359360040)) (node (node (lf 1482805) (lf 82470351716374) (lf 1482805) (lf 1482805)) (lf 138003407790235) (lf 3457393) (lf 9150548940839411433544)))) (node (node (node (node (lf 13221601413) (lf 9372081016405773746266) (lf 13221601413) (lf 13221601413)) (node (lf 12349530262) (lf 1125984577425555482) (lf 12349530262) (lf 12349530262)) (lf 16980353237) (lf 3539325)) (node (node (lf 44531361882121) (lf 141297310810134) (lf 44531361882121) (lf 44531361882121)) (node (lf 516145) (lf 13154189380) (lf 516145) (lf 516145)) (lf 1974481) (lf 8043744270026546003992)) (node (node (lf 981871590655615122) (lf 10805493830) (lf 981871590655615122) (lf 981871590655615122)) (lf 120410416455883) (lf 3547567) (lf 8043600158137004769310)) (node (node (lf 89464347826477860678582280) (lf 10334978068) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 120960776315090) (lf 3547567) (lf 9150485876150976970798))) (node (node (node (lf 110512261111943) (lf 1157540562082611208) (lf 110512261111943) (lf 110512261111943)) (node (lf 16711622809) (lf 882795693897973796) (lf 16711622809) (lf 16711622809)) (lf 17114587295) (lf 918820090991370268)) (node (node (lf 46732801155093) (lf 909815645750247450) (lf 46732801155093) (lf 46732801155093)) (node (lf 2105521) (lf 14093713490) (lf 2105521) (lf 2105521)) (lf 68727732002907) (lf 7379454319987958022172)) (node (node (lf 990895282853224588) (lf 137449758998646) (lf 990895282853224588) (lf 990895282853224588)) (lf 14832738501) (lf 3277079) (lf 9150548917749667250206)) (node (node (lf 11068316686594672459788) (lf 137447141064724) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 5973385289) (lf 3342667) (lf 8855401025763917086774))) (node (node (node (lf 42334217805837) (lf 10805673996) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107771) (lf 107756837699622) (lf 8389107771) (lf 8389107771)) (lf 1777825) (lf 6862900443329807499280)) (node (node (lf 7895918115861830975622) (lf 107762944606246) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 112163609419908) (lf 14020102025499227422780) (lf 7379535384781250838556)) (node (node (lf 8191075032088930599054) (lf 882780300735184904) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 7583965257) (lf 3490079) (lf 8855256902879259574312)) (node (node (lf 3288719377) (lf 115456640434196) (lf 3288719377) (lf 3288719377)) (lf 67626072694859) (lf 3514795) (lf 9371909862027747311674))) (node (node (node (lf 43433863553039) (lf 88521021014036) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228341791) (lf 1126010965704917030) (lf 4228341791) (lf 4228341791)) (lf 16913399980) (lf 8043483061248158040088)) (node (node (lf 32437673631771) (lf 909834887673495620) (lf 32437673631771) (lf 32437673631771)) (lf 99135754527527676485861384) (lf 3162371) (lf 9371927859933582409756)) (node (node (lf 160532187676709) (lf 9529622542) (lf 160532187676709) (lf 160532187676709)) (lf 120410953392339) (lf 3506479) (lf 8855401018067335692328)) (node (node (lf 103366442524836) (lf 882787995034877974) (lf 103366442524836) (lf 103366442524836)) (lf 9224371956933029609626) (lf 3211639) (lf 9372062992111659581512)))) (node (node (node (node (lf 10134560903) (lf 9372081032898448162936) (lf 10134560903) (lf 10134560903)) (node (lf 8120639541) (lf 1125984577425817626) (lf 8120639541) (lf 8120639541)) (lf 8523604059) (lf 3506559)) (node (node (lf 82209907429036952849055752) (lf 909815645481811990) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 96718788214909369626001440) (lf 111057654333510) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 66528440148023) (lf 6420178592157042720796)) (node (node (lf 15944730714125) (lf 945866983227408458) (lf 15944730714125) (lf 15944730714125)) (lf 14631420107) (lf 3178765) (lf 7600896314765679738910)) (node (node (lf 96768365985928) (lf 909817289648668692) (lf 96768365985928) (lf 96768365985928)) (lf 47834326425623) (lf 3260741) (lf 8043618184630142189620))) (node (node (node (lf 110511187370117) (lf 17248092168) (lf 110511187370117) (lf 110511187370117)) (node (lf 67624193450011) (lf 11006427172) (lf 67624193450011) (lf 67624193450011)) (lf 761937) (lf 1116978477548462108)) (node (node (lf 30238650343447) (lf 141297579786266) (lf 30238650343447) (lf 30238650343447)) (lf 581699) (lf 69827243630651) (lf 9297933718055750565916)) (node (node (lf 52228882915351) (lf 738665108095533064) (lf 52228882915351) (lf 52228882915351)) (lf 43435743043599) (lf 3490073) (lf 9371927861033094037534)) (node (node (lf 11611185293) (lf 13153894420) (lf 11611185293) (lf 11611185293)) (lf 8120901657) (lf 3195219) (lf 9150666024534118629430))) (node (node (node (lf 1207006484530167821) (lf 88520215658510) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8389107757) (lf 13153894438) (lf 8389107757) (lf 8389107757)) (lf 23757406274) (lf 7379508356586416799760)) (node (node (lf 7896026205551422750854) (lf 141300800765990) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12027664488512367419458) (lf 14093889002893577273406) (lf 8043618171436002656284)) (node (node (lf 1318945) (lf 909804095509004300) (lf 1318945) (lf 1318945)) (lf 14027448521) (lf 3309861) (lf 7600896320263237877800)) (node (node (lf 7583703081) (lf 966676) (lf 7583703081) (lf 7583703081)) (lf 121510733439179) (lf 3228003) (lf 9371927876426256826426))) (node (node (node (lf 113809185431687) (lf 17247289364) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228243487) (lf 1126015363751493670) (lf 4228243487) (lf 4228243487)) (lf 1974447) (lf 8043492068447412797464)) (node (node (lf 1270046982769180699) (lf 141300398473284) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 972891882211803272) (lf 3227907) (lf 7379454321087469649950)) (node (node (lf 94569275629700) (lf 909805195020779534) (lf 94569275629700) (lf 94569275629700)) (lf 119861130461395) (lf 3277107) (lf 9371927866530652176424)) (node (node (lf 103366442524836) (lf 909809596020375574) (lf 103366442524836) (lf 103366442524836)) (lf 6241869853) (lf 3375481) (lf 9372026966613175435342))))) (node (node (node (node (node (lf 1204357) (lf 9371927891819419615318) (lf 1204357) (lf 1204357)) (node (lf 7986405415) (lf 90170288537626) (lf 7986405415) (lf 7986405415)) (lf 6241755165) (lf 3219847)) (node (node (lf 927837190414786694) (lf 2105364) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12819325087) (lf 137447141720102) (lf 12819325087) (lf 12819325087)) (lf 2089135) (lf 7896017195049270280216)) (node (node (lf 102814874558611) (lf 141300800766022) (lf 102814874558611) (lf 102814874558611)) (lf 1663051) (lf 3318163) (lf 6862972508620426952734)) (node (node (lf 161631833489447) (lf 1125977980355788814) (lf 161631833489447) (lf 161631833489447)) (lf 1744981) (lf 3350935) (lf 9372080988917983051816))) (node (node (node (lf 40134926082057) (lf 88519813005320) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639129) (lf 84670315036698) (lf 12416639129) (lf 12416639129)) (lf 14967070935) (lf 918813493921603600)) (node (node (lf 7674638256168252833928) (lf 88520753332246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1548473) (lf 1126015363751493702) (lf 1548473) (lf 1548473)) (lf 13872528070709319761976) (lf 7895918118056491204636)) (node (node (lf 51131384569877) (lf 141301337882706) (lf 51131384569877) (lf 51131384569877)) (lf 12249052440094493409292) (lf 3408145) (lf 9297996769550045495326)) (node (node (lf 1523884) (lf 107756703236116) (lf 1523884) (lf 1523884)) (lf 122609976631447) (lf 3293511) (lf 7600959378354602573878))) (node (node (node (lf 7379382255801213173892) (lf 1157507577001721868) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819325083) (lf 909817292601770020) (lf 12819325083) (lf 12819325083)) (lf 1826977) (lf 918836583665786938)) (node (node (lf 87421443301523) (lf 90170758316068) (lf 87421443301523) (lf 87421443301523)) (lf 1459208065542299714) (lf 140204578660539) (lf 6862999529118679597084)) (node (node (lf 52228882882575) (lf 9126969352) (lf 52228882882575) (lf 52228882882575)) (lf 13893197967) (lf 3375389) (lf 8855220874082240544808)) (node (node (lf 1433647) (lf 7919419412) (lf 1433647) (lf 1433647)) (lf 14564368537) (lf 3359063) (lf 8043699252721969889338))) (node (node (node (lf 918820095555379332) (lf 88520216068110) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16980091067) (lf 573478) (lf 16980091067) (lf 16980091067)) (lf 1621357445551554600) (lf 9150548910053085855760)) (node (node (lf 101715094462601) (lf 10805493798) (lf 101715094462601) (lf 101715094462601)) (lf 57729259987013) (lf 1056893) (lf 8043681221830785957916)) (node (node (lf 1319071) (lf 76972793577484) (lf 1319071) (lf 1319071)) (lf 16174948553) (lf 3309863) (lf 7896107275837910876200)) (node (node (lf 20535754804) (lf 90170020102166) (lf 20535754804) (lf 20535754804)) (lf 138003407855819) (lf 3285391) (lf 9150512912042392404040)))) (node (node (node (node (lf 11074084997) (lf 9150666044325327929434) (lf 11074084997) (lf 11074084997)) (node (lf 104465954168982) (lf 84669374971930) (lf 104465954168982) (lf 104465954168982)) (lf 16980353243) (lf 3441021)) (node (node (lf 9346855575561) (lf 1157509776696098838) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819226783) (lf 1126007667170000964) (lf 12819226783) (lf 12819226783)) (lf 1657395039200477232) (lf 7600959361861928157208)) (node (node (lf 120409073901723) (lf 17247830086) (lf 120409073901723) (lf 120409073901723)) (lf 12175256455500821782594) (lf 3449251) (lf 6863008537417445982238)) (node (node (lf 57727112241189) (lf 1125982378402168852) (lf 57727112241189) (lf 57727112241189)) (lf 119311307530437) (lf 3473729) (lf 7896026214343152943150))) (node (node (node (lf 110510650499207) (lf 882794046778015752) (lf 110510650499207) (lf 110510650499207)) (node (lf 16711622837) (lf 11006165028) (lf 16711622837) (lf 16711622837)) (lf 14967038159) (lf 783712101566103580)) (node (node (lf 115459056910483) (lf 882794047985975322) (lf 115459056910483) (lf 115459056910483)) (node (lf 1515681) (lf 137447141720134) (lf 1515681) (lf 1515681)) (lf 69827377979499) (lf 9297870667660967264284)) (node (node (lf 990879889489084556) (lf 2105448) (lf 990879889489084556) (lf 990879889489084556)) (lf 14832738507) (lf 3522833) (lf 8043708244528061857822)) (node (node (lf 33538124849165) (lf 6979633172) (lf 33538124849165) (lf 33538124849165)) (lf 122060287959190) (lf 3539273) (lf 8855364996966898057270))) (node (node (node (lf 24740957921293) (lf 88520081850380) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124085) (lf 11006705700) (lf 4094124085) (lf 4094124085)) (lf 1810593) (lf 7379400270195359711248)) (node (node (lf 118209782161559) (lf 945846092506480676) (lf 118209782161559) (lf 118209782161559)) (lf 117111478853765) (lf 139654822838458) (lf 6863008536317934354460)) (node (node (lf 87421577519247) (lf 945830694041731080) (lf 87421577519247) (lf 87421577519247)) (lf 5436448841) (lf 3490077) (lf 7379508369780556333096)) (node (node (lf 1564847) (lf 111058593857556) (lf 1564847) (lf 1564847)) (lf 67626206978131) (lf 3440993) (lf 9371873833230728282170))) (node (node (node (lf 1171471) (lf 17248141326) (lf 1171471) (lf 1171471)) (node (lf 16980091037) (lf 111057654333478) (lf 16980091037) (lf 16980091037)) (lf 16174915757) (lf 6862891440528599253016)) (node (node (lf 7969822190145161576584) (lf 107756837699617) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 57729259970569) (lf 2105597) (lf 8855419025868775440412)) (node (node (lf 1351717) (lf 78067875872782) (lf 1351717) (lf 1351717)) (lf 1522263958689046594) (lf 3457325) (lf 8855364989270316662824)) (node (node (lf 4094074917) (lf 10066640918) (lf 4094074917) (lf 4094074917)) (lf 9224371956933029675210) (lf 3482023) (lf 8855419050058031251528)))) (node (node (node (node (lf 13221798021) (lf 9298276037806919712880) (lf 13221798021) (lf 13221798021)) (node (lf 12752183446) (lf 882790194058133530) (lf 12752183446) (lf 12752183446)) (lf 14832803997) (lf 3359103)) (node (node (lf 82208726765350394861289480) (lf 882794047717539862) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 499769) (lf 107760059220036) (lf 499769) (lf 499769)) (lf 1974449) (lf 9372026936926361485336)) (node (node (lf 981886983952629915) (lf 17247944774) (lf 981886983952629915) (lf 981886983952629915)) (lf 119860593524939) (lf 3178761) (lf 9150404802561591132190)) (node (node (lf 101716168319113) (lf 84670314397716) (lf 101716168319113) (lf 101716168319113)) (lf 120960776315076) (lf 3178821) (lf 9150666020136072118318))) (node (node (node (lf 84122371432581) (lf 88519813693448) (lf 84122371432581) (lf 84122371432581)) (node (lf 1531963) (lf 107763145932836) (lf 1531963) (lf 1531963)) (lf 778333) (lf 954848888547205148)) (node (node (lf 46732801187861) (lf 945844442769276954) (lf 46732801187861) (lf 46732801187861)) (node (lf 2105505) (lf 115456640614482) (lf 2105505) (lf 2105505)) (lf 68727732002875) (lf 8043537106642709839900)) (node (node (lf 1302559) (lf 141304022384758) (lf 1302559) (lf 1302559)) (lf 13758931085) (lf 3408153) (lf 8855419026968287068190)) (node (node (lf 11879686309) (lf 107756837699604) (lf 11879686309) (lf 11879686309)) (lf 8120901717) (lf 3457357) (lf 9150548930943806783542))) (node (node (node (lf 1206988891270283277) (lf 17248124940) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 4094074909) (lf 909834881834975270) (lf 4094074909) (lf 4094074909)) (lf 2105553) (lf 7526983229984559317008)) (node (node (lf 7896026205551489900690) (lf 10805100582) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 116561655931012) (lf 1711438235534327868) (lf 7527109337371195686940)) (node (node (lf 8191210140627843104918) (lf 74773770584072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5436416017) (lf 3178789) (lf 9150404808059149271080)) (node (node (lf 7583703087) (lf 851988) (lf 7583703087) (lf 7583703087)) (lf 50033349713947) (lf 3539297) (lf 8855419042361449857082))) (node (node (node (lf 1216014783430656015) (lf 90170758299668) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8523341883) (lf 115455700910118) (lf 8523341883) (lf 8523341883)) (lf 16107798700) (lf 6641539518842936737816)) (node (node (lf 50029859676187) (lf 945863684692525124) (lf 50029859676187) (lf 50029859676187)) (lf 114912455598217) (lf 3187075) (lf 9372026939125384740892)) (node (node (lf 99517413531813) (lf 675618011981463566) (lf 99517413531813) (lf 99517413531813)) (lf 118211795902611) (lf 3162419) (lf 9150548923247225389096)) (node (node (lf 12617973941) (lf 909809593067552790) (lf 12617973941) (lf 12617973941)) (lf 6241869909) (lf 3252619) (lf 9372081006510169096264)))) (node (node (node (node (lf 10134610055) (lf 88520082333708) (lf 10134610055) (lf 10134610055)) (node (lf 3825541145) (lf 909811794104107034) (lf 3825541145) (lf 3825541145)) (lf 6376087583) (lf 702640711203520528)) (node (node (lf 79724190736521) (lf 1157540563022135318) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564857) (lf 13556596806) (lf 1564857) (lf 1564857)) (lf 69826975031351) (lf 6641539521041959993372)) (node (node (lf 33537051025429) (lf 141300801011786) (lf 33537051025429) (lf 33537051025429)) (lf 1679437) (lf 3244301) (lf 7896044219945569435678)) (node (node (lf 101166412497032) (lf 90166933094420) (lf 101166412497032) (lf 101166412497032)) (lf 65426781003799) (lf 3293509) (lf 9372026952319524274228))) (node (node (node (lf 110512261111941) (lf 141296371941384) (lf 110512261111941) (lf 110512261111941)) (node (lf 8254873627) (lf 90167872897060) (lf 8254873627) (lf 8254873627)) (lf 729169) (lf 1144000075715338268)) (node (node (lf 47830836387863) (lf 10805788698) (lf 47830836387863) (lf 47830836387863)) (lf 614467) (lf 69827243499579) (lf 6641611578635998052380)) (node (node (lf 34636696870927) (lf 74769340989448) (lf 34636696870927) (lf 34636696870927)) (lf 52232104534031) (lf 3522841) (lf 9372026940224896368670)) (node (node (lf 1417381) (lf 1126007667169984532) (lf 1417381) (lf 1417381)) (lf 14564384981) (lf 3277139) (lf 9372026953419035902006))) (node (node (node (lf 112711552868493) (lf 141296773791758) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107741) (lf 1126007667169984550) (lf 8389107741) (lf 8389107741)) (lf 66528037642313) (lf 7896026197850478526480)) (node (node (lf 13745439023113) (lf 115459526115366) (lf 13745439023113) (lf 13745439023113)) (lf 1468216364308684866) (lf 14093889002893308837950) (lf 8855274910680699322396)) (node (node (lf 270367) (lf 7453223273088327909388) (lf 270367) (lf 270367)) (lf 16174948559) (lf 3326245) (lf 8043618178033072422952)) (node (node (lf 7583703057) (lf 16778215444) (lf 7583703057) (lf 7583703057)) (lf 138003542139091) (lf 3260771) (lf 9150666026733141884986))) (node (node (node (lf 113811198713999) (lf 107762944606228) (lf 113811198713999) (lf 113811198713999)) (node (lf 8523341871) (lf 852006) (lf 8523341871) (lf 8523341871)) (lf 17114734799) (lf 7379454317788934766616)) (node (node (lf 1270064574955225115) (lf 1126007669787672644) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 114362699776136) (lf 3252619) (lf 8043537107742221467678)) (node (node (lf 98967590576260) (lf 945833992576614414) (lf 98967590576260) (lf 98967590576260)) (lf 981902380739747986) (lf 3309875) (lf 9298239969427482083368)) (node (node (lf 1499191) (lf 9224281846451064619030) (lf 1499191) (lf 1499191)) (lf 6241820749) (lf 3408249) (lf 9372062995410194464846))))) (node (node (node (node (node (lf 1204359) (lf 9150666042126304673878) (lf 1204359) (lf 1204359)) (node (lf 7986405399) (lf 882790193923670042) (lf 7986405399) (lf 7986405399)) (lf 8389369885) (lf 3309947)) (node (node (lf 927837191354318991) (lf 10805493780) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 17114325179) (lf 945863679390826564) (lf 17114325179) (lf 17114325179)) (lf 1695919) (lf 7600878297068635340824)) (node (node (lf 120407060603027) (lf 115459526115398) (lf 120407060603027) (lf 120407060603027)) (lf 58829174317131) (lf 3326211) (lf 8043564129339985739806)) (node (node (lf 161631833538599) (lf 882783596988366862) (lf 161631833538599) (lf 161631833538599)) (lf 48933972369477) (lf 3375425) (lf 8043618180232095678508))) (node (node (node (lf 1188989886728896521) (lf 141296371138568) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16711622839) (lf 882795691481808932) (lf 16711622839) (lf 16711622839)) (lf 14967070927) (lf 954842291477438480)) (node (node (lf 10403111059) (lf 141297311465494) (lf 10403111059) (lf 10403111059)) (node (lf 1548449) (lf 852038) (lf 1548449) (lf 1548449)) (lf 17181909208) (lf 8043492070646436053020)) (node (node (lf 85837127537679366701088780) (lf 14094180434) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 14027432139) (lf 3440913) (lf 9371783745845017919518)) (node (node (lf 1523886) (lf 4697931796) (lf 1523886) (lf 1523886)) (lf 122060287959250) (lf 3342663) (lf 8855337975369133785142))) (node (node (node (lf 7379454317793767399558) (lf 725164211797442572) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16845889723) (lf 9224281854147646013476) (lf 16845889723) (lf 16845889723)) (lf 1810649) (lf 7379382255796850196496)) (node (node (lf 100615582834835) (lf 882795697723179044) (lf 100615582834835) (lf 100615582834835)) (lf 1459212463588810818) (lf 139654890217690) (lf 8855247889082935050268)) (node (node (lf 86441664369572614550798358) (lf 7231862342004387381256) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 999913480378728590) (lf 3391773) (lf 9150368779262130241576)) (node (node (lf 1360121175547961382) (lf 137447141326868) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 16711885001) (lf 3318163) (lf 8043708259921224646714))) (node (node (node (lf 918828891648401540) (lf 909815644944941070) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12685058221) (lf 7919419430) (lf 12685058221) (lf 12685058221)) (lf 8255266891) (lf 9372026932528314974224)) (node (node (lf 119307280507017) (lf 17247944742) (lf 119307280507017) (lf 119307280507017)) (lf 40136939708425) (lf 1056889) (lf 8043699236229295472668)) (node (node (lf 1319069) (lf 9395552268) (lf 1319069) (lf 1319069)) (lf 14027399313) (lf 3326247) (lf 8043681228427855724584)) (node (node (lf 20535787572) (lf 82468070014998) (lf 20535787572) (lf 20535787572)) (lf 120410684874907) (lf 3375473) (lf 9298086864632337252424)))) (node (node (node (node (lf 13221568645) (lf 9372026973210245202010) (lf 13221568645) (lf 13221568645)) (node (lf 12752191671) (lf 10335076378) (lf 12752191671) (lf 12752191671)) (lf 14832853149) (lf 3473789)) (node (node (lf 26939175854093) (lf 738678859641421846) (lf 26939175854093) (lf 26939175854093)) (node (lf 17114325151) (lf 111063828348996) (lf 17114325151) (lf 17114325151)) (lf 13577380161131920359472) (lf 7822320290746845429784)) (node (node (lf 120409073868947) (lf 1318982) (lf 120409073868947) (lf 120409073868947)) (lf 12175328519691929477186) (lf 3482023) (lf 7600878300367170224158)) (node (node (lf 57727112241161) (lf 84664945688596) (lf 57727112241161) (lf 57727112241161)) (lf 121510330785989) (lf 3506497) (lf 8043618181331607306286))) (node (node (node (lf 92919001325703) (lf 88519813414920) (lf 92919001325703) (lf 92919001325703)) (node (lf 12416524441) (lf 90167872634916) (lf 12416524441) (lf 12416524441)) (lf 14967038111) (lf 837755297094647836)) (node (node (lf 29139004497941) (lf 1157532866709061658) (lf 29139004497941) (lf 29139004497941)) (node (lf 2105529) (lf 13556842570) (lf 2105529) (lf 2105529)) (lf 69827377979483) (lf 9371657643955939688476)) (node (node (lf 990895282853224602) (lf 17247944808) (lf 990895282853224602) (lf 990895282853224602)) (lf 13758980237) (lf 3277077) (lf 8043735266125826129950)) (node (node (lf 11068316686594672459788) (lf 311316) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 5973401673) (lf 3195211) (lf 9150512902146787754038))) (node (node (node (lf 42333143965709) (lf 945844441829752844) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094124077) (lf 11006820388) (lf 4094124077) (lf 4094124077)) (lf 1777873) (lf 8043483056850111528976)) (node (node (lf 118208171532423) (lf 11007172644) (lf 118208171532423) (lf 118208171532423)) (lf 116561924391109) (lf 2072701) (lf 7896026204447548293148)) (node (node (lf 105014031999119) (lf 9127116808) (lf 105014031999119) (lf 105014031999119)) (lf 7583965261) (lf 3359007) (lf 7379517376979811090472)) (node (node (lf 1433743) (lf 1126010965704917012) (lf 1433743) (lf 1433743)) (lf 51133398278171) (lf 3473761) (lf 8043744288718243676218))) (node (node (node (lf 25840603766799) (lf 88520216461326) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228341815) (lf 13556596774) (lf 4228341815) (lf 4228341815)) (lf 16980222125) (lf 7379400274593406222360)) (node (node (lf 972878685320454280) (lf 107762944622660) (lf 972878685320454280) (lf 972878685320454280)) (lf 99135164195684672269221896) (lf 2105593) (lf 9150566931048665137180)) (node (node (lf 160531650773029) (lf 882783596853755918) (lf 160531650773029) (lf 160531650773029)) (lf 1522266157712302146) (lf 3506477) (lf 9150512894450206359592)) (node (node (lf 3557072917) (lf 82471291240470) (lf 3557072917) (lf 3557072917)) (lf 8191345281055680184474) (lf 3506545) (lf 9298239987019668127816)))) (node (node (node (node (lf 882795696314450053) (lf 9372063014101892137072) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 3825655833) (lf 909811792090808346) (lf 3825655833) (lf 3825655833)) (lf 6376087639) (lf 3383707)) (node (node (lf 82209907429036952849072140) (lf 88520752939030) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 499761) (lf 13154304068) (lf 499761) (lf 499761)) (lf 69827109511255) (lf 9372080980121890029592)) (node (node (lf 981886983818403986) (lf 137449758998598) (lf 981886983818403986) (lf 981886983818403986)) (lf 13826097355) (lf 3211529) (lf 7379535385880762466334)) (node (node (lf 828759099802157192) (lf 1125984577425457172) (lf 828759099802157192) (lf 828759099802157192)) (lf 1761367) (lf 3195205) (lf 7896026217641687826484))) (node (node (node (lf 110510650499205) (lf 141296371826696) (lf 110510650499205) (lf 110510650499205)) (node (lf 4094124059) (lf 9224254832549881741348) (lf 4094124059) (lf 4094124059)) (lf 778329) (lf 963856087936163868)) (node (node (lf 1243039680132513813) (lf 1157540563290570778) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 9445588753034933305504) (lf 14093828178) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 68727731871803) (lf 6862963500321660567580)) (node (node (lf 17044242358287) (lf 7453115184498247565320) (lf 17044242358287) (lf 17044242358287)) (lf 8117504253868195217548) (lf 3424537) (lf 9150566932148176764958)) (node (node (lf 1450157) (lf 909834881834975252) (lf 1450157) (lf 1450157)) (lf 8120901705) (lf 3490125) (lf 9298122883533751631926))) (node (node (node (lf 1207006483456327693) (lf 88520082243596) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 8389107765) (lf 945863679390810150) (lf 8389107765) (lf 8389107765)) (lf 1712289) (lf 8043492064049366286352)) (node (node (lf 7896026202252887867526) (lf 17247551526) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 116561924366468) (lf 1153060609606779068) (lf 7600896313666168111132)) (node (node (lf 8191210140627843104910) (lf 76968364245004) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 7583965201) (lf 3195173) (lf 9371765736944066543656)) (node (node (lf 3288702993) (lf 7919697940) (lf 3288702993) (lf 3288702993)) (lf 67626072694811) (lf 3162467) (lf 9150566947541339553850))) (node (node (node (lf 1216014783430770703) (lf 141298250317844) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4228309023) (lf 14093533222) (lf 4228309023) (lf 4228309023)) (lf 138554572898476) (lf 6862900447727854010392)) (node (node (lf 50031738724379) (lf 107762944901188) (lf 50031738724379) (lf 50031738724379)) (lf 119310502109321) (lf 3195139) (lf 9372080982320913285148)) (node (node (lf 95119098552453) (lf 882783596853903374) (lf 95119098552453) (lf 95119098552453)) (lf 120410819158163) (lf 3195187) (lf 8855419032465845207080)) (node (node (lf 12349513892) (lf 1125982378402562070) (lf 12349513892) (lf 12349513892)) (lf 6241869901) (lf 3277175) (lf 9372081008709192351820)))) (node (node (node (node (lf 1122313) (lf 17247944737) (lf 1122313) (lf 1122313)) (node (lf 8120639529) (lf 111061009776666) (lf 8120639529) (lf 8120639529)) (lf 8523604055) (lf 711647910458277904)) (node (node (lf 6493974569610265067656) (lf 141297311350806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1564849) (lf 111058593857606) (lf 1564849) (lf 1564849)) (lf 1684412239320891446) (lf 6862900449926877265948)) (node (node (lf 51129237069845) (lf 13557309514) (lf 51129237069845) (lf 51129237069845)) (lf 42336231399437) (lf 3211535) (lf 8043618172535514284062)) (node (node (lf 101166882300040) (lf 11006148628) (lf 101166882300040) (lf 101166882300040)) (lf 65426780905495) (lf 3342661) (lf 9372080995515052818484))) (node (node (node (lf 110512261177481) (lf 1157503178955145228) (lf 110512261177481) (lf 110512261177481)) (node (lf 11585104751533025091610) (lf 1125990074983956516) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1056849) (lf 981871586225709086)) (node (node (lf 47832447000599) (lf 17248239642) (lf 47832447000599) (lf 47832447000599)) (lf 680003) (lf 67627146502203) (lf 6862972507520915324956)) (node (node (lf 52228882915343) (lf 882780298318872584) (lf 52228882915343) (lf 52228882915343)) (lf 14027448523) (lf 3244315) (lf 9372080983420424912926)) (node (node (lf 1548461) (lf 111055641034772) (lf 1548461) (lf 1548461)) (lf 14564384969) (lf 3293523) (lf 9372062982216054931510))) (node (node (node (lf 95118293049477) (lf 725164211931660302) (lf 95118293049477) (lf 95118293049477)) (node (lf 12685107381) (lf 111055641034790) (lf 12685107381) (lf 12685107381)) (lf 66528037642281) (lf 9150404794865009737744)) (node (node (lf 84628054252200188107210772) (lf 141301337702438) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1468220762355195970) (lf 1153061709118423230) (lf 9150422815860589019164)) (node (node (lf 270365) (lf 882782497342275596) (lf 270365) (lf 270365)) (lf 14027448465) (lf 3162407) (lf 8855274917277769089064)) (node (node (lf 11879702697) (lf 137447141720084) (lf 11879702697) (lf 11879702697)) (lf 121510733373595) (lf 3309923) (lf 9372026955618059157562))) (node (node (node (lf 96217938911367) (lf 10805100564) (lf 96217938911367) (lf 96217938911367)) (node (lf 8523341855) (lf 137447141605414) (lf 8523341855) (lf 8523341855)) (lf 17114734767) (lf 7379481339386699038744)) (node (node (lf 1270064576834273307) (lf 111055641034785) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 118760746287240) (lf 3260675) (lf 6862963501421172195358)) (node (node (lf 30239724216359) (lf 78072305205262) (lf 30239724216359) (lf 30239724216359)) (lf 117661972979858) (lf 3326259) (lf 9372026945722454507560)) (node (node (lf 3825655847) (lf 82471291781142) (lf 3825655847) (lf 3825655847)) (lf 8389369941) (lf 3449251) (lf 9372026969911710318676))))))
set_option maxRecDepth 524288 in
private def p16542 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ffc365888484b713ac27880c50d2a114422582af05520044009839503f606be3ff8aed0f3901e60fa817c805b07d43ce402589d613c40628695004a01e427584ef09e2205c22a8443056a0acc15782a30146006c016802b02b201ec39e8601113d009627584f10cce009429380330fe20d5400f82b3055e06640b684eb09e2031434a8161009613b440c81bb0f12096c0eb81af013615ac30585248a4f009415982af033d00960628527004a160622a84510601149e27584f10cce1dfc0ec80c50d2a008400184ef102e08841dd81610096110c15a82af0546006400d804902b21cf42c0809b0a4e143429b80e10c0302ec10687568b0313ac278845508a2110c1a58b290ff60d1c19582f88a270584071809b041714dc2ff8526818b2ce45a68b51017213c427584ef102e13840628b4f0192031c053873d0dea20243ab83b10936086413b88c301e61f7c2518b350c02082c289858096a3002422882b5055e002c0774b4f88960ad41548b4d014e04ba5a6c2b5055e1144075453b8ba614ea5a2c25d02551dae47182af0546228c1068b4480f713c4275807b08ba1daa03dc4f109d601ec3f84b4b88822d2629b85ff0b99143e2878528968f185c2a745f38c0a17ca41bc0a50ccd1dae231877e80f7117c3b5407980f201ec245402589e213bc27588170d2a1dfc3f88463004a20da573cae711cd1e663cc8170968b080c3ab45fb8a2614b22c1c5830bf52b06560845a8bd317a42b54b4389da13ac102893509922d0612484f8967f1e640b74b3d8a8e182c29a4b338a1e17aa2d5c5ed0b551b2e05980b10d952b2615982af0332067c0068ac895fb029c00448d195a61682248c1dd06ae124212bc25709a91efe30586088f7b167c2ae81728f33156c2cec5c70b391d5e49684eb09de1efc27684f10f7a117c3ab82af08e607cc57e84eb0f322ccc468453d8a2614f259dc17503e1175e30185d69673114415a82af01d6006c0774b3788960ad41548132966b0aa415184f904952cce0f788848b7b0dc427fc0010b7a179427f4b3189da13ac2644b2f804e157c28ac6030a2922be27684eb098e0fa427c45678ace22bc16f4b2d840616c2595c0ab00112ca627884ed08e11aee5948253049e1aea594c6b704b61b82593c4e70762105c2204b2586c22bc2591c2a30886055a082c10500112c860b3812e962f0d6c2138b1d162e11641898b1f87860b5a58ec40908160b5a43bc87710ea0ada58dc313068d2c662c4829a962f0d6c1a34b1396260a6a58ac5130ba91746305856a8a2314442e884408b6f174c2db4b138b0e212e30b86148a7f17d429f40ad86d202b2424c84b10920ada57dc16915de114415b41f382ea099c0f94af185960c0a43dc87910f60ada577c16901d905460b2828502a1160e30b85828843138c21084dc8ec3182c2a345e98c1617a22e2c6170b891d7e57d81828eb3176422d45338bca14ca25ac455056a0acc02e80a0895b13b427584ad096a12ec25f8812896713c427787610eb211743af44ad89da13ac25687db09661f82256c4b9095a1f6227ec4fd05b916962e385a492232b7c2af490589f614fa403c4f109de201a284c5090acd23ee2b382e1115f14242d3488d8b460b8241ec2bf161d147e302851e89f313c427684eb09f2122c414c561099116c6578818689f313b427584f9098d15860d0847289fb16942e3856489f30ce415182af041e13f41f2831312220aec2b084f709f2168c16e892f0b5f0b8c17282eb11f620f42bdc00f05a5158627684eb040a158427c857703d208d42644561857615842d1818505c20b741cc87bb124914062bd85010af313fc00044fd87960ce415182af041e13c427684eb08aa110c2648235068e2aec2d78915120a2b942bc84fd0b622c5a2d7c44b08860fbc2d788c31176081457782e105ba0e7c17282eb111a22bc589882895e7003c0044aef95de168a2d7c3cb09e213b458a8921125e2bcc16e85a309f216bc58bc30d063a11c2579c2e305ca0bac47d883d001e006457982d4962b2b9410285770af213e427e85610b4614fc0c282e105ba0e5c1cf87bb113e02a400e8101026a036a3ddc4f109de118423187ba96230afc588480788c2118c4034b13801e0064054800896230e64587c2e106e22c362d186050b752c2e2fa85b08b2b0b2427ac59509ea13ce27980008abb14242ae4b0989e213b457c436f857e0dba583cad30b712c1615782a903e92bf627884ed15f92b2e0008acb02e52c0e1028af787322bda580c01b001116fe2e385be8bbb116c1b785dd15ff17942de4afd837a11ca57dc45b0ac218142ec4af9865211c257bc2bf06e207a457ac5bf0b8e15f256ec45b15ba07a2579c37700112bc62b08aef89f215dc0f44aed81662212575c11b016d2ba627c856103092b9e10188a695cb08140f44ae38bba116a570c57515bf180c2aa451b8c06146a56ec5dd15b717942bd44fb8bea13ea56cc02d01451ff624d87fc8bb7176c1884ad7861e16c427e8ad589f600022edc5db0b612b4e301859495a3061c561cac30ac1141622d85df0a0714142818000959f00740044acd80022b2e2aa860309e5016e08d805a959300640044ac785c22b162d18ac389f213de27b80009583176455fc6050b45176e27e85db08b52af6302856095770aec15e890486a70d4c0ed8461091d) (q (ReplayFast.packedGroup 6 0x23c01e803100da13b42758025056a112c154803f003e006404e80090cd201ac0b181dd06ae026437b8523025e041406281070c2e03c43f0873f1026153c139841d029100fe27584ed056a0abc22880ef0d2e00fc2258395100200f401882a91076221405880dd0dee228c09780c9803a2bf201ec03f0016004401e408f966e1bdc035c03f09da13ac228844b055e0aa41ca8801110a02d406440418ace061201fc03100da13b427584ef1036009422a8451055e0aa40358801076a24b422e845f0fea1e14180803f0082007c04786690d2e058c1ab8099044214a42f6853901c602cc064406b925a00c403684ed09d613bc40d802508aa1144225845d08be1fd43c2830105960b34019803f003e023c3fb80090cd20d3c0b180990a5a164c2ea839306ea0ddc405881307ee2c9a01ec4ed09d60ad4228844b055e0aa40fd80ef072a1e7c34b888501662002018c4ed09d60ad422a845108960acc15782a9007a028c334803101de04cc34b86f700d602bc064c1f50f3d01ae4218827011a2172030c32b00c900c627684eb00621bdc025845505660ad401e80a30cd213bc40d802508a20abc077869700c20b0403583010fe901ae1dd835703ba058c22e802301360bcc29685930b59018627584ed056a0abc22880ef0d2e115422582fb072a1fd440080230162209a018c03109da13ac035800900c2017c064878a80d713b4275806b0fea115415982b5007a028c3348031000a13b427582b508a2112c22182af055203bc097869715fa02ac083802307260ea4409883310020dac405406b8b0200f601884ed09d613bc40d8025056a1154228844b08860aa4151801f125a117422f87f50f0a023c17c8041007e00f434b866902c208841dd83570196026c289852b0a5a14a42e985930bda163c2ea853901c202e40ac873f017a202c1d480cd00d62cac097406b89da13ac15782a90dee02c405788010f3e0b2c0fd817500d5033627684eb08860a8c15a80b902b21cfc270844b055220fc0998143028a1bdc14d81250881032e27584ed004a13bc40d892d08ba1fd422f8785007e19a40208697056a112c154804b0196221409986f7009a02bc3c581750f3d032e025802509d613b4277881b125a11743fa845f0f0a010434b888509da13ac15a844b055e0aa409981fb0dee02bc3cf40c989da13c40d48476811f009427684eb03b607743c2803f0cd100c627684eb09de206c01280310fea1174496403188aa1144180802509d613b4049866906ae07740b184ef1036138415a845108860a8c00f801b006600c40ac87850d2e1cfc22f821f0776123c2f585ed0a72023c07040c78ba614aa049c2b508aa0acc56c409183ba0d5c04b408f817a0eb4405403b8ba6153201cc0390de61b8c07c86ae807300e439380f50fb500e607b80f30e7500b64708205125d009627884eb08960ad41548025005a04cc37a402d89d613c415982a305520abc01c80b9005a2bec0818694805b13b427584f11032101c12e801f005a1ffc04780c90d2a13bc40b83bb04420244057803a8123057c065408f807202e427884eb08a2110c15a82af054603c40aa873d01ea0244407402d805a00e405c84ed09d613c440c825d080e13bc40b84e108a2112c22182b5055e0a8c1da808f01e2055439e80f5101e0fcc1f784ab06d21344306850d0b860e2c05880c6811f13ac27784f1102e13b440c8039017209742038451056a0abc066402d807202e427684eb09e2206412e840709de205c22882b5055e023c0788093003e00b43ff80cd818e0ed40af82210162032e0718b3d025100b604784f109d600b440783e708a2112c1c94093811e13c4275802d101e0f9c01c80b905660abc15482a315f606bc34a402d89e213ac0168417101200e405c845108860eb2016c08f01e200b401c80b9004a13c42758451056a0abc075884301261a52016c039017213c42758451056a0abc15480eb0d2a02bc016409389d613bc278881704420eec276881904ba101c0af802509c2115415a82b30252151c28585350b96038c220801f012620da064c03901722d32048c091018f03ac34a409189d613c41518443007202e415a81550e7a114405e880906e60eaa047c4eb09e20a8c221803901720ad40aa873d08a20abc07586010d2900e627884eb0072142c30484ed1032097420384e109a900e627584f1007200ee582879c807316242a8853509da13ac278881904ba057c01284ef102e138422a82b50566086c2b58695007210dc1d883b710121fc45a680cb019a1cf43ab82770536052c03680a10cce00ec27884eb08a20abc14981d9011e1dfc0a580410e7a032c577403b89d613c4277881700720edc3f883b1101210dc29a856b0d2a086c2c4855109da206412e815f004a138442280cb019a1cf43ab82770536052c0ec80910efe0104411403989d613bc2788817043613842fe84a3094a14d42b5869508a20ad415780ef01d600e430580c9018e202424d8756807300ec01c807a8c172ce4004456b8436057c1dd80af01bd14de0b08407015e2d12293c29b01c2162c292c5ff0a6d06be27584f108a2112c15782a903ea0e4c0d7425b8b160a6a081c83b01ba2212062c44b056a0aa4081812e804b13ac278876b04b6009400480c50d2a13ac278845108960ad415782a90152029c0fa8393025e) (ReplayFast.packedGroup 6 0x69425a8b28825313c4094817f08c6117c3f1417f89e213bc3fc84610fc9051e0ed88e702fe076c0d38025166a02ac01a806d09e213ac22a84510886122c4978347028e07fc29483ac82ff076c47381db034e009459a80ab006a22bc03684f109d611542288443055e0a8c245892f122a24d41078339068e0aec0ff83e7072e0eb417085290b4601ec1b0860502fe176424783b484f30f9c18d4239892e1eba0edc1a7006a01b427884eb08aa110c2458339068e076c471421f804a13b427583e5098d07fe01282a905460e0c1d883e50495076e15182af041e08d4012845108862cd405583b1072e0eb42948177121a0aec17085a30c0a15dc57241d58bca17da0e4c2b508860a8c0ab80a702b105de1028360828f13bc296412989e213bc17f410789e213bc1a7402585460abc10784ed09d6138408381c902ee0ba40ea8147034e13242438129004a029c294852b00f60d840ba849d083e09e440f891509ba07fc30a86170b0e087c16c810f047212c414d81db0ed1043e277810f0965087e0ba84ef09da13ec258875b08be1f22012c4eb09da1324094803503aa0ba415182af041e112c22183f106362aec01884ad004a06243af412992320bf449a402589fa009424e89151186248411e833b0251051e0bb81d51682051a0eac50d11cd051e0bb82e9039202e408382a3055e083c27884ed09c20aa412580f1014e14a4295807b06c2127420f8279103e24d426e861b0ba6154c0a3856109de07541db83ef021a1be20bbc1c908a2110c1d3844b09f22cc40bb88e111d6087c1f880a70a5214ac166417788a2110c1d382a3055e083c08381c909f22cc42768177014e14a4295807b059a105c498802d065505de15182af041e00d403682b50896110c1f88b23043e2d0c0bb44f989f208d415482a30496029c29484170a570acc1578199033e0034580452988aa114417c83010a47003c58041c9820e0a8c157820f08a2110c1d3803500da0ad41bb8159039205de01a806d056a1154159878d0e22121c3d580710cba02840bb83cd838206920bbc78d09da13c42b0410785460abc107803500da13c4275845508860aa40e2848b0346069c19c83470a4602e4295824b0a8e029c294817700f60ba41b08107093a239a174c90d125e0e644924107883e09f4078803500da1384221836102fe127440f89151252137449a86150c36185c2e985c90aa6051c17483b5020e04342d786fa876b13bc1da42e989de13b425783cd0ed21e041748b268a5713b427584c704920f2c59a88d70a56239a2a3c23505520a8c12580a70a52105c0bbc2b3055e06640cf81771601105e15182af041e114422183a709da01ec1668931005a105c25787b68a5311542288b0905f1148e0e4803500da110c15a82a302b20ddc0e281a7046a068c157820f08a20e9c27884ef08aa0acc29487b30f6a12d4050831903760f2c0cc8523082d14b60ea83ef0e8e11743a043b5876a1de422e87668a1b235c1cc88de859b13bc166850c8a572c4446f45298cba01bc388452388be1d4217ec39912550b3627782fd100e0b32290c2bb05b9143617e87eb08be1d92285c45b0bae1552012c4ef09d60094408845f0ef504ce05583ec806304cc01884ed0eae04cc25887b889fb00c4099820511860f644904035806a13ac27684c909f3092427c88e289f71dc423087e6876f13bc1db83ef03a9134615d88fb030d12e615d84fd030d087e27684eb043e00c43e984af0fa1126e08d86ce891f12e422d421f89da13ac10f87ce88270ce418d43b589e213bc3f6880d08c61dda0eac4f109de0ed20a2c23d1175043e22f87c2821724d447388c3047a16c201ac2a3055e083c43684f109d6114422182a9039e122c0d38339068a08d41258abb01e200d4053810f021602ac1d683770eae05140e4c1c9093624520e4c48f082505163c687b30e221ec413e81d502ba10740a481c90aa6174c2b9403585460abc1078ac9028a00d41bb836111c224bc44f8ae50aee1814486839f1119128e0e285b0893724241ce8898891f0e641cf889c85fb13c417e437786ee224c1038ae6882f2434497802d15ee249203dc07b05dd05d603d84f109de05d425884b30fba118c3e0417589e213bc2768174882724a41cd88a685fb1dcc40387e880f713bc275802500f60bf423087f287df117c2308792876f13b4275874b0e9212bc3a143b58f2a1d14231879087630f9c1c14035829a007401a80c487570aec563436189e213bc1b087bb0f4e117c3d44377840a2b9a1bac8e1005a16c21b0c4f109de1d4c3aa845d0e9d00d600482b508a20abc068803501dd0d3e3d9875108be1ed2195c4b10f6d0bfe3b6876f08ba1d8a17ec4ef09d601ec3c142f3803a053404442ef855e0a8c107802d0ead0b3622e8774843f200c2588804835f178422d4175902a1df423187ee828b115422882f90602050e00c8af2826713b43ab87a1095e1e8a018c4bd096e00c2094c4ed09d61f1c3e684af0f9501de03880730e0d012609b8077000213ec29040478092000c02340cd84d20332076c1e3014100be01780ec824b0bf422782fe820f0d6458d410586c2102c22c41038826135a066c1670265032e12e84d2818b0074040408f87660b0c177406b82be0964026812a807f000448280fa807b08841dd84411692037a018c4eb09da))) (q (ReplayFast.packedGroup 6 0x12922abc2b9035d147e3ec80f30de101d628f80748aab2b6c0f24553838a068a2a8c2bb0a09153e1f383188a9b12bc3934547837600440bd454384fe0d3a2a0c18d0305147628e81e68a6324440c1452f857a2b5a283c50705fd14b6231814a8933126418d452b8382068a0e4c7bf039114a61e981748a3b2bd41b7451982de145e57485568a1b070419b45079666186210ac2e5042913f6197831689f7148425685a089f3005416944f1851a043a277c3e901560e02276c3c101dd13ae3df8b1889c308140c244df870a0dfa1bdc397070a0dea26ec3e901560e0a218c431021d136e10381e881fb15e415480fc89b3214442782b689af22dc45a82b6830308140c044d5840a0792269c39905bd1346589834e86eb0dd44d3429d87960dba113c2270289085659f82c48427085414e821289930b9416244b9838a061a259c4b307010f8e1ee83e308b112d61bf84b3800a0b5a256cad3058912a627a82c4894f0b8c16744a5831605ba24ec2bd0a050bf617e819282c307540b0449b863a0e1416b4499879605d2248c20f044a034a247c2e3070a0b52246c2e505bd0fbe1f7834e87630ec41004463961a05da230c5030afa079222dc14d01890166046805888ab0cec1d54451832205ba225c18902dd110e0f7842086eb0e241ba4441811a2b5414d80588843079420fcae102e5105e59982fe87df144430d43b7802a0b5a1dac2bf00010ec62df817686ef13dc55f82de86eb05dc58382c886e30f540ba436d8676052a1b0c2ff166607ca0b0c4a102ea13641e584cc807b058401e408f869a023a065c4e50195095e273825686a7088c10642c985720b220afc4e70949049e0af81268257057c095434f89c6136a04ac16301290b1e15c82c6858b0ae416242db85760b6a16fc2bb05bd026e0b1809a812f058c04b40e382c2038a06fc16101bd03860b080e0868f139426a432b89ca134a187c2bd061d0c3615e830c86230af418842ff89d2123217ec5d30aa500062c2800085df16142bf42e98b8e150a170c5c70a610b762e3851885b317b42da42cd8bda15c215ac5ed0ad90ace2ff85c2855f17fc2d442a98bca1502151c5e50a5d0a6e2fa851c8473181428b421f8c06178a100c5df08b507fe2ea844083e7173c22041db8b9a11020e4c5cb088106662e484408327163c14d417f8b1a0a6a000c507000105de15f836c82eb0afc1b8414982ba052204cc1630131052e15d82e0819b05740a5405f80be0332081c4ed020503b60b580ec80c3004c030409182c602420acc4e90921055e1e18b2482ab08a40f940a582d6029204fc16b013d028e0b580a2814305ac050412d82ce04b2098c1670261054e0b28158828f05940aa40ef82d203ba0a2c4ef095104be27784a6825305940a9410f82ca055a085c4eb09bd041e27684d681d7064c14d858b0bfe15a2049c29b08822c542c8407b8b0e0a6a036c29b0b26164201ac2bb073200d2020c2bb0081010e11a81a9034900d61e98b0e80670c6c08680888063003c180402f8492069a016cac505b900ae1cf82e0804b00b4012803509de114422182b3055e0a8c0cc819f041e00340498033005e00c405582790a5600241bb83ad00561d5c0bf8043092e051448a40438e2201c432e4031812600cc01784f109d6122c0e282b3005a0abc0cc819f001a0a8c1078025006a114422180310a5600241bb83ad00560e0c036821f03fe06940dd8043021501b601280350896110c07588af07e500c60498033005e13c4275848b038a0a8c157820f056600b40cc8025006a01b42288443055202a41bb83ad00620c5c10f824b034a06ec25a8107008701ec3ab40318886114401280a9075a0ddc0498033005e0a8c157820f056600b40cc8035089603ac4578b3507e606940188043126903ae46b833b11b5010e3ab803500da0ad422a82b30376028403d4033805a00d403682b508860a8c0ac81c90a5500be159802d055e06640cf800d0546083c27884ef056a114422180430a5600241bb83ad005e00cc3d787ad0e1e1a1c3d587a5017a117444f404385460abc1078025056a114422180a906ee0eb4075870f0d0e1eac05e8043114d024e0168025006a01b422a845108860aa41518347090e087c0d3824b01560ec429583ac80f70aa415a844b025e13bc03d817f092e221445f849b10a901ee24c849d0e6601c4332404389de13ac02187fd0ead010e24b849d0f5d00b6012803505520a8c0a38487005a235c470804302520cec46d821f04f223ac12588ab02ea08f42598461021d010e0a3802d11ce238427884ed09d620a4021402d806a0a8c0a38487038a009427082af115e00b44978915126a083c0bb807b0252024c1b0833b034208044908175084209e430a88c30c2e08f42f384b306a6043a0bbc025115e2454083803505c614a41bb810b097209e40a2c33b1241041e01280a901560ddc085409389e213b4239402d804a22bc01a82a3028e121c0e284ef055e083c049890d12620bbc01681070676247413c814506e9041e11c84d081270a8c157820f004a22bc0bb8043806a01b41518147055e083c24384ef056a1154228844305f20c0400780430a5200241d6837702b2024c0838757092e1ebc0bfc71500e2197a021c451006a01b4151845505f20c0400782af004a0ad41548007015202ac075824b0086) (q (ReplayFast.packedGroup 6 0x5940b3851e8b2f05940b385968c0b150c0b281670f421c3407a86cc8c0306f40fd459b868a0c6a2a6c1dd05fd0d860ee835706c10bee197831880530bec0144215831a085225bc54d096e12c439d454d8a9a1c7a2a1c16502ce045445e41418a7a17ec300413b84fe09ec01c847f0f1d048e3e384810f1d037e2118542812304ec1ab81dd0126064c08f8123018e14ec048813701bd04ee0ee813a807b07741dd822104ba00f409dc141027e04ec0c980c70a76166a01ec25d080e0d5c0ee83bb0442024c0ff813d027217ec048811b00790ee629d80c707720d522ffc453055a051210ec16504de180c38940b3843a076401081930166031c2ff460388a6089a1aac02306aa180607185ff8236026a059c02103b202cc07145fd803e0c022fbc16502ce03e407b84b70d5917d60b581650ca6077439045dd82ca059c39180f50dbd104e0b281670825176e0b581650ca60d5c1a5872108fa1c6a2d7c16502ce05a433680f50ced166e048811b01bd165e37780f30e6d162607984070e710bf60b2816702d219ec0798672819b02ec10b82fd0199159e0b28167095e104e2c48724881f165c2cd8abf15fe1484209836e84d3103c134454989fe0dba116c22d028902960f180a48a8b0ca418c435986320d6418d4515864e153a151c00f05a102de2bc82a315b602dc07b81e689eb07bc021c1730086079a21ec23503490f8e1ac83e3070616bc1c04437858a0c1c290441f87120dba1c8c2bf0bb90e2e00280648567159c16942938712220a12dc18703d208e60e2858c8293052448341f182d605940e78345010d065e12581a482930f9c4584127883e079a06ec1cf010102c610181868077073c0d3402988a605ac0b3844d02d208e4014864d0c8e00ec05883950cc502ce292825a80770ab442982a705420ac400888770016209411c887d01ba062c43d402990a6002c01488250076008415382ad00220ac41508877047202cc43e40dd854e0ab415882a110ee02ce15c816b02ce13cc2548adf063a065c0b7403b90a600a411c887d02d2059c33781650cf200ec0798689000602cc15c816b034201a418e84a8816705a40b2867902d6020433f806f10b500ee0b481670cde00a411c80b3080200ea059c87d057213d201dc02902d2059c33781270a96143c2a482b30a8a2d1c01d836910e6059433c823910fa0ae4002838b086e10f405981490526025a059c16502ce044c1f4888907ce220423383cb02d219e403885da807700140b3816510a600a44398111022605a433c866f0472114c222816b089a0e443478401024e00ec30880dd07da02cc03780710cfe1a340d0831300d1037625584c301961a42059c1650052000c0b5885b068a020a014c853047202cc008800b005205a40b3866f0c52037405a84f481bb0ab4153816901b9065e0d48068805305a4314882d118e13cc28a80290316234a06ec1f10d0502ce429800b002208e40028003032e02cc41680dd112a07bc0b4816501a207f415682a703e2190c23040b390a600440058197057205ac0b3800109e612a42cf8adf063a0b1c03480b3035205ca0cbc2ad02ce0ac44158021032e20ac01082ad056202bc2fb82ad054e07c2280c50103d1161e05880af0b0d08e6156816b02ce0ac40b48015001e004c41082390c9a19bc0108197832e1aca11cc00f0026208411c81890be908e600780131082005415682a7056208e405781f10bef065c3a64239801e004c41081690c5200a411c84f68beb004c00a85f50bee210415082b1055a0a9c424816903e207bc34145f790820ab40b582a7015e00840f8865a8beb210415682a702d219f405781f10e9917b617682e5105d17ae197847709860c6203ec35f00f9179e15c8502838700440e1817c841708841dd80e1041602620edc35107fa076a219c22303be067a0a9c43302a517960a88285021e0e9421583828bc70f5c1b745d5868a0c5a2e7c515004d171e1cd817689f70b9c27d41e1837607822a3c481037a068a262c1bd08e907862a381a280fb078403e80a0885310a4262810a85130a242e344f9850e042a278c317002a13e2082c425020911e60de8478885f10bc2784547839a069400881bb0a8e173c2ea817c8bc3092424484ca8bbf000c2ebc1a5034605ec0be85d304be175a2ecc4810345175612f85d48baf0a0c2eac1df03f1174e0be822902f5174617682c48b9f06ec0088547045205f227cc4f9068a116418c45cd811a009a0dcc1b90349172e12f81a484c7069c13081a2820b0efc082410983820f34034826302122c822e4c42f02a5171e14081a68b870b24583836e8b6b0b8c02345b1873620f22d7c3bd0b5b10b415b4147850a10ac086814684d309a459045a9814a168e0f081a2846308c40a243c98ba206c2119c329062d03661e4823301dd035606a800701b1102e1f2831887c7102c2088380804b00941f14105804a041222cc025162d0ade012845883f3009415b41f783f20a940fb459387320b6a0dbc1b7034513d627a82c688270f2c2094591863a163e19c83168b1b08d40d3458b87960c6a28fc51f0e71162607a86e08b0f1e64163458585721412297c3d50a5d160635280bb0ce115fe373872b01e61f122b9c0ab07d2044a2b8c6990e0603dc37f456d849206922b5c2bd0a0915a615e85da8acf0b8c2904561959a) (ReplayFast.packedGroup 6 0x106c34f83fb00de16bc1dd84e702b60a9c22685110c22032c20984cd020d01ee153844d0956041c2b34071807a05940b3869f07f601bc2a185af04420eec273807b02ca059c34f816b0ca6114c0ad84570bb607fc2fd853d02820d54038409182b60d8203dc1650a8600f42d7806f0872106438d847d0e4205940b3869f02d6194c11083bb08a6115c2a685ef0be20ee40a080718bfa1c5a037c543007a01bc07b816501ea17fc391406f807a150c22982ad028a05940b385dd01f21aaa01ec453055a048401e806f02ce05ac327807103b21ad414c81650d4e05a433982a1077601ec07080b901760d4c368407b807a01bc305851f02ce05ac32781d70d72150c36d81dd0c1211b43738403052e14d43df8097065501de09b813f16960382038c16702d6193c0ec86b5055a0ac400f819e80df059c01e86db0a8608dc0b281670a8600f403b86a702d6193c03786c100e21ba4244803909c604dc36d827302d219cc22982ad02b601ec09083bb0442149a03dc09102ce00f40b286a702d6193c03b806f0d82150c09f86db04e605a4339815b00421ad404a859709ce088403d884b069e121401c409181220a9c22684ab020d01de0b48167007a19cc0b5864f00ee008c372801f0167114c22b8300812b114c118407788a60ab4090816702d600f4327807702ca1a9c0b48673055a0a8410580b901760844368409180ee059c01e854302ca05ac327851f012a100c1ff857f0dd6025c05984cb019a037c048809881bf05a40b3867302d6193c31c80230dca12a416588fc8123059c01e86db0a3e094c27281650d4e09cc0b4867308a60ab40ad80c70122064a066c03d02ce0594353816b0c9e01c4374806f0d82150c0598039012e01dc36d848101be141c30440b382ce059401e86a702d6193c06686e9016601bc24486c0816700f40b3851f012a0ffc37581650a86100c2bf84350db6094c27280770d4e09cc0b4867302d6193c0ad80b2819b059c01e851f012a0ffc37581650a86100c2bf84350db6094c27280770d4e09cc0b4867302d6193c0ad80710167033436886030b2e08840bf850f0132007c01181570dc902be0e78086812b147c04a809789561114150816502ce150c28f803d0db612c40858038812b059c01e86db04a613940b286a704e605a43398453055a056c195861300da0246110812080ef059c01e86db02ca1a9c13981690ce605ac327854308a6056c21f843b06a20d5c1a5857f0c121ba423684690a3e1aec03b832b0c2601b410b82210da2089c2cb40778a8605940b384b100d711f401c403d8a8605ac0b2803d05fa03cc32b863f00ee02440358291047609c410e85970776025c28f85890196183430786130a4a143c05780e30282038408d834b00920252057c543007a03cc0b2816b0cae0bf403b809100d609c4383826f015e1c4a04bc543007a0bf40798077012201ac10e8597077605940b38275007209c4383826f0e2605ac32b825102b611fc3048357016615c4237872b009e101408f85ef018e16dc288809706460cf4244872c823f05ac0b28657023b0d5c2a640b386ae01340d8856f018e026c057c01f004210cc37e409182d605942a1803d01e6195c0b384e909ca182439c846908d61cac034804f103901de0b581650a8600f4079865703a60774383860908fe05ac0b28543007a03cc32b81dd0c12059c0eb857108da1cac027846b0a3e132c25b83cd10b101ae2a1803d05fa01ac1dd807680d7150c01e82fd00d6088403bc5ff0b2d01ae0b581650a8600f4079865704a20bf4229815b02ce115c0bf806d1632064c15a82d91666184c3b0853b07721ca404880b3015e01ac0498405023e10042bf80e30e5e007c578406b8a8600f4079816502d6195c128843505fe1824035851f065612dc23e847f00ee1cb2035c16b02ca150c01e80f30cae094417e816708d611a42b8872b009a06cc0358587064902be0ad803d04a22c64048817f1666143c0b581650a8603cc32b8167012e013402785710afe11b42a68608812305ac0b28543007a03cc32b825102ce0d441ab857f0c1211b42b8804d079100f60b4868b0bfe165c1dd84e7024604740b5866102ca1c7c2a1815b007a1f540ee8357012204f409c827b04ee082c3c78605003e0084219875c807b059438f854302ce04ec2ff859709ce048c08e816b0cc2056c0b380af00da00f43098787009a214c03484690a3e101c1a340af82d21a2c2ff85970776139c08e816b0cc2059438f854302b6059c0eb81d30f0e1e3c057846d08fe147c3e28039080e0d1c1a884230391048e0b4868b0442165c10b86030c0900f6057851f02d619840b2871f007a1f5423687c506a2013c095850f012e01bc0388122825705ac33080af0a3e00f43ea846d0f8a013c0b4868b055a0a9c2a585370c021e6a01ec4e502d619840b4868b02ca1c7c2a18453055a056c01e8121828a165a057c11d02d619840b4868b08d611bc3ea87c5009e1014090854b02560554057879a82ab0ab41538600824305ac330835703ba105a08ec54302d619840b4868b052a0a5c12c812104aa047412e87870f361f6423587d5045a00840aa875c845b05ac330835702d21a2c2298513077608b42cb460b82ce05ac32786db0a86075c0ee86b908d618260b281670dda03cc39a45978a86165c3eb451f8a86)))) (q (q (ReplayFast.packedGroup 6 0x66c0a8807b0999074e17281d285971694132425b8a120bbc12d42b5846a00ea138c27104c9085e15d8216806700ec0e7834500650a8e101829d8aca15f412d42998b2a000418e85c1053a0c6214bc10105d215f214ac3e5063509c617285a50b3a09c2148c51704fd0a3e137855a850f0fac18d427f83de05c213ec2e5013509ee17280970136169c18e858f0a4109ce17285a70b3e09c62908591099107660f781d884df0aec28142678a060962132c18d0ab6159412ec16f0256150212cc57d0ab613d20a0c39b0b4a16fc0a0822c84af0e2415d80010b2a170418e8153083d095615d82538002170420f4251814e2812079c98b014e264a05cc38901e502b605c80ac849f00040a2c5a70b820512021c55d05de010a11dc38902c6107c1e58319063a0b242cf815b8aba056a11bc2f7054502de00080b70b820dba113c31d044d08c61ea8548845b0e6c0a5422785c60b42110c1a9043b073c0d141b387360b9410581b30b420c7425640e18712038210bc4ff0b8d082e1cd82de80c7059c0b5806283ff0b742ad41dd862e109c1f841db84ce172a0ecc1e5084215dc0d48abd0972068a0ebc7bd0591074e15c80010b4e167c21b81ae83930b9c04d41b386320c5c1e5833902ea2c3416d41b189860994083419d86360d642d640bd8f2e1c2405e8680833710ac09440bf817e1c2c05d8684817f030405f8674832705c42aa8558830f120423b40cd859203341b741638b72170456f815b85de13d20acc2e7058d055e20484110631055611a84a282a70f2c18c41458296050619c8498827b0b9416388d109a504ee0d181c5030504e60c584a5030604ae0d4855282470f9420583e3063504861848548823f0f4c2338390821706bc101850915ba03de11c818681eb0f3427e852b038212042f540f3881e0b1a071c23d07ae1472070c31706360c741e585c281bf17042f140cd87960c7418c40cb873605dc2dd85b9157e2b4c16485910295031e15f83b081370ae4254406d83ae01b204cc16303b5025e15d8000812b02942d4402b857600aa049c19d0556066a048c1bd0bbd01ee147815280e30a1c214405f882a017a037c4d30732118a01ec1ef12e500e6206810680470d6c18b402182ca059c2a18071007200f401080f901ee01bc011841909061a8a037c2a7089a12ac08385f68047150c01e802101ee03e40b28167004601c401c8271090a1a6a036c0510361008e0b281670a8601bc01e802101ee05a407c866b077605ac32484e700da17c403d8571049e075c011843b07f20fdc35686a108d20bfc35440238c2605940ad816703fe0cac01186ac80f7059c0b581650c92056c03d81ff06a20d5c350846d0d5101ee0b28167012101b60378543007a008407b816502d2059c07c866b044205ac32484e702b601b42b8807b01230fe41fb86ad08de1a8203dc54302ce059401e802101f2056c03784e701ee05ac32481690cd608840368571077601ec356846b06c21aa2036c24f03ae01b203dc06f0a8600f401080f702ca05a40b380f90cd608841dd816b0c92139c0ad8253065601b430881dd03ae1444354857106a211b4350407180de150c01e802101ee05940b4816701f219ac11083bb02d61924273815b097a106c13a80710d5a0fe4129832b0c22184c288806d06a20d5c0eb86a10d5211b42b84071804209d401e841b097a01bc2a180f702ca05a40b380f90cd608840b5864909ce056c03883f70d4211a423786a90ae2077412784d080e3150c01e802101ee03e40118275083612f4037816502d2059c33583bb09ce056c1f7402382ce05ac0b2864906a20d5c35084690d5100860b3803d0a8601c407a85af00f60fdc1fa86d90046150c01e807b00e203d40b383f70daa0fd436c816b0c96008436e835703ba01bc2d782210776024409b80e1082e14e2011c16700461b52048c16b02ce192c1ab81dd08a6113404c80c70bde056422e839505961b4a011c16b02ce192c2298457003e008c57886d280f705ac0b3803d0a8601c407a864b00421b7420e806f0b5e0eec273809080ef140c035c57d03cd00860b58167007a150c03880f50c96107403785af04420eec273816502b6025c01086b100d607fc0f985110bf60b6430880950d6e075c03d86d508d201dc20986bb095e024c01c827b08fe1afa04ac09702ce0ab4153846b0826095c59d86c480f705ac0b3864b08a6115c0eb805101360c9400f802305820c0c3694077812e059c23684690d760cac209406b807a150c03880f502ce05ac325806f0b5e0884273816506a20d2c36a86d708da1adc23e81d7007209fc03d80948043150c01e80f5012e05ac0b3864b083a01bc2d782210776139c0b2815b00ee0d441a586d50dae11a42098021095e01aa010c0f502ce05ac325815b0b5e107404b807706a21b54234841308da1aec01081d9012a0cac09c860d0a4a038204bc16707f20fdc20984690da901de01081d900ee07fc2fd8098812b05ac0b3864b02b610ec1a886d508da11a435d841300da184c195407182ca05ac329854302ce01c42fa81d703a615c4382846d0e320d4423f809480e300f40b281670d3e0fec0b5865300de150c2d7822109ce056c038803900f602541a8835706961c64390871b08da11a4240857108261c1412c832b04fa13aa04ac543007a05940b3803900f6) (q (ReplayFast.packedGroup 6 0xab40b282a102d20a72151c03d054607bc1b688ca85470db4440429d8006083c06841f5855a0a9c00a81f4852f058c28183cb0afa0c0c010428b88a611141568165054205a41d38275841e0352133c2ad0542083a12dc23500420f2c0b1425785720af4479425584aa07cc477425583e623dc175882c84a3006c022424d82d6059c1c5423f888a05940b3844d0226044412483ec84770ab415382b105421364434891b057a110210dc2bb057a2402041c08303520c7410d822d857205ac0b4809b09e60b8c56f844b008d086e0de88ce810708b40de81a904360c4c0e0883905720c7404182b9159608ec0f7887881070ab40b58165054e0ac4150884908822184041801d010e231407c888e84770ae42b042318736058a116c2c108ae1134286421b90720c7410d831a807b00f4430421b867213ec48741f38bda20d4173890a83cb0f2c11a802082530a2c06b81288377006c06841b38366285c1ef8a98836706cc55283d9143106ce1ea83d31435030615f8502817f03040b140bd817e02f20b8c18b0a6205c2095c1cd025506be0d78a7b14160f6453541af835e0f5c1e98a08835f0d4c509419782ae065a0cdca5b135e0e2453b4199878e04ba081c47508e209ac0814197877a06720c0c409077a109415b4105820a0b520bbc36508e1041616b81050701058e15f85bc82bf0aec016414186860c6a095c1cb03f103e60e2832481e7056c4d440e385da06442e640c385fe0ae406182991361004600881ba8197164416240b783de272a03bc13704060a5a021c0e3016e03cc05b838901c6032c0218077067a04f40c040f3812e06ba070c39902560382065c079008601dc128823b016f010c03b80f2808701e40658043071202dc1cc83fb02ed02de05b8a4e8087010c05b8a2880870ae40658389008608c414e8141148a02de0658389057202da021c0cb07120ae4118814101960e2403b890311fe28e40f780430b82167c20f817705920b1c1e883cf069a0ebc0cc81f30b8a16ac1d080f90772062c17841418532032e0a089c313b60e6406589cb06e216142dd85b9157e2b4c4d682e509920c1c2c9414193b608144e183990196096c2e08371139504ae19c852c8197270c4ed83990572093a056c399040a096c0a2407781c6058c15c80e30b0a047c4e580e3073602b403b84ab019606cc0a083870afa17e44ed820709b6128424f81e504ea086c0af824d0255047e1cd83ab061616f2085c25b0b4d038e1b08267138501de07180770216047c1a582b90002095c0d789fd014e288a08fca1b014e27da085c11f0216058e1c482168257160c11f404185ca0634020411f80ee047c51f891706b1047e12a807782c601dc095810b0712038c11680a7023e065c0cd422d8256042c1c480e3023e066c44d835880ef042c0f782b9008617042ab841f097e01da0b1c16304ae042a0b1c12b0216038c0b182a3047608b20b1c3d3083e058c11642a393ea029c50b422d87e2029c4f0889706b104ae085812b05720e6c1c485c715fe16ec2f985c105de0ed4116815b05450ed610384db094212ec57142a3945e23941ac422d82160e2409585c70b7e0a8a095c10b02560fbc0f7804307121704066841f02ee0f4c1ce8a9e8257042c1c482b9025608b41f1436180f228ea116c20305720ed2085c0e301e626bc4e1810b04060e6c12d85a70b8208b40ba83390b160d821a7c39902ed0a761cc82050539038e1a783f501c603c419183f9035e065c52343f981c603c40cb89a287eb038c14c89dc869f038c1a783f5071227721fac2b90462273c05bc1ef016d0d3e07183f50b3e17041a789dc819b167c2e080cc87eb0bbc2ae84f513b909564e381ef008617042cf81af069e2a82071c3f501c60f5c078825507f10fee04b85c087f3065c4cf40e3847a0fd41eb80e3135e2c0c4ed43f587ea270a1fbc28104950fd61eb841f15fe03c415c819705320fd42338ae287eb038c51c419786b206f40cb43f191620d6450043ef91aa0d6451443e392260d6451e43df87ae2a820d7c389057217042cf81af083e0c241644241837e09040d243c9835205560aa81a48777119c0d743b9831a03e21dac1ef08c106064fd80a7144103de07b8ae482570e7427f817681f303e45728235034a069c0d481c502de24440c040f98aee15d455e8adf02560602061c39d040e15e42de853315b6030c07c84da86970d2c4c64121857204842ca43b19422029c4f743958b7e14a20cbc2a1054e065a03cc00506b206f415382ad00f10e46520846714950d864ee84671395038e0f7838901c50d6600281bd0bad0d5e1b783b50b8107d60fa81bd02f90d5619683df06310d4e1ea8a7286a326cc23389a884bb14242ae825c869f0e240664347826e0d1c2bc434b814e265a080c137020215e214ec1770b7e0a721a3c53301850cf64fc80a7143907861258020837707840dd80628657081414e432584062b42128c25113c90c8e15c8000860708d40f442ff85720b4217ec2030a010bde176809a85d307bc4e142df832209fa14bc29703d1042e15c810a84cf0ae413342db87d60c6212ec18d04b904ae095816e830b15940c242398472012214cc38905720a6216cc2b90b29030606081e882030aa4080415582aa068a168c2030a060a720cdc9e3014e280a0a8c2d903e502b607880ac80f7) (ReplayFast.packedGroup 6 0x12410b829703ce160405a888107a62222010c1e902ca008438e83cb017d001e003800b121e0c7415d80010b66140c2be8045005208d41248927123e011405582ef079607a418784db00a100a6022816502ce008408883cb015603dc48d886906760c32005c0070652002a003c90f005200ac0f482bb000e0f2c01e82d111b9001e022800705dd00f611881e8805300ac0f4802910d200f4022816502ce0f2c08a83190492219c1e98870805300ac014890f008a0af400085a7060a08fc002800b06760aca014c04503d200a412482db0042246c1e5803d82c60e6c4874029921e011400581e902ca059c15d80010b8200f41e581130632001448d802905ad00f601e831706720eac0f4839b124d00f60f4891b07360122015c045040600ac01e891f03d2011405582ef0796243c15d85030afa05940b38111046a15cc00085b309b60cec029402b82ca07a402280ab121e0aec0b38111046a080c00085a700560bf446c402b808a02ac17783cb121e0aec56a8b0b02ca059c2b981e9009a00ac029c31100a3119c499404d82ca05ac057403d808a02ac17783cb121e05940b38111046a15cc101886710e209bc233857d0c0e079c260803d099e11e2003c00701b901260598453088a0ea4222844d07da07a405982ad02ca0a840b486930e6202ec10687b0808b1114153844d0542011402483f303c10126005816702d6018402488c112260aec07b80508093243c0f4839f00160eac19c8232808b011402488b104ea01341458294809b011402488b104ea0aec12788b4809303dc005816702d6011403081e902ca013409b805300c601240dd862a80930114005816702d6018402680530092018e0f482bb073e081c1a340538016059c0b5804500c2244c15d8050809b07a4022886510de0aec1cf800107560ce414a814510d10116005804500260cd4026404583d2014c46088b111660e7c1d5833b0089014e005821b01ee014c028c85710de221c08d805080a707d402981e9073e03dc10d80b309ee2afc2298445075a0ab40b282a7054205a40fd8211054602f2029c21b01ee0126458825100a22192022c0f710bd00a61c285c680170114005802911f2010c1018926808b002c0148203124e05940b3802902260f2c12988f88053018c0058049065e014c01488f9063a011441782f71215011647c82b908a605ac22b8169001a0be4022801910ca06ec028406380a6232447c8049063a05ac0b4891300c6062446a809b031616d4417406391f207a446a85e704120612029c04911f20ae418e80010b3e132404d88f90572012418e81f30b2a0e1402982931245014e22b845305f2014c0598445075a0dfa029c16b02d200140038044805323e4024831d116209f445c400b8016012447c8083089a115c19b806303e600a2005c457089a012419b800b11f1012602488f880a307a42bc82a900a501360b5816700c90126024804d05b607a418c831701ee0f2c1f2833900a221a4061885e80a307a415c80510002170415082a7055a0ac426b841f10e501a61cd83aa80a308e4080404d82d6059c0268051016201a442340b180a20124156816502ce0a9c15882a1016215cc12682b4816305940b38573047d0146026804900a20c7c459816502ce15cc178823e80a303dc024804d117a012c0b281670ada09242b981a90222010c0de8132809b0ae412b8ad50a7e03dc058831f00a221ac0f48137009a06f407c40b183d22204433811b00a704dc07d81e50161014643581e9057205940b38137009a1a84220811b104a08b443a404d82d605940b380510d42013432a405182d605940b3805300a21922099c8cd047608b441840af867202ba07ec39d02c503e60b5816502ce1c0434c804f0ca103c6173815e816304dc07e404983d205940b3804901e203e40f882350042044409980ab0086069c0e2814904de159405888dc83e301240f882ff0406247a17fc04901f207c417f83cb124e094e12981e902c60e6c43f42538572094a17fc16502ce0c6408980ab05e3010c48d42b5808613620f8c1f104af05ac0b3885300d3070403441f1809203e415c831f03d20bf4474846715ae05940b383cb07a6044c05588dc81f301240f480f904ae234c099823505f904ce222816502ce11340108133022103e618c83cb062e01241f381e911ea0ce415a404983d20a9c150824b034e071402488ad11fa08f459688d280930a84153824b088a113401083f3034e0ae40e28317067207c407c81e910c6012445440f981f207a215ac5b111dd0a761b78521070a129a12ac48108e9002e00582550106018a101c0ab07ce0bba0f4c0b3114105ee0de817a81ef243c13785650afa03dc0f48203040e2392145c339075507a615a81e881ef02cc452889101ee02cc4528205112109d6059888b073e230206ec16b02ca0372014c04b08a6115c009802884cf0aec561818284ab05ac0b3800b00c9094645881bb90fe046c42640b3921e0ab40b282a102d202cc1cb82748167115c22980b305f20a740dd8255058106ee0b5816904a102ce14580a9055a059415081690166083c0dd40b38166099a177c16502ce044a160c2bb06ed099e14580a902ca05a4160826701aa034400e886b123e0e5c22a42c986520b4a160c29d05160ab40b282a102d2083c06a854506e60b5214ec28b0152))) (q (q (ReplayFast.packedGroup 6 0xb6c2b6846f018502161a280850ba907ce0f981e9149d032e17380ca82d702340b5415f85ce07242c8815e83f70ca42a2823307960ce414e40e1871203820f9c1fb03e60764103820d1565084619585a50b7e082a0a2c09702890836194840a83e707cc063826503d22a52105c34f091e134a0f9c1fb041609c410381f284170f94205831b063a0ce4104c2d906f60eaa103c1d9012e031c0a2855b0afa080e27a89d68403031c12c406581ce01920fdc1d9154d07e60f489c480e301c424541f58652005a0f9cab503d3031c19541e588160f9418d84870906131c23781a283bf02a402841d9818e09920b0caff02c1029650781d9140a06340528169132907665068a05144a08140ec8990804b02a4012419d85d606c2033c39b00cd06661038150832f031c2ad419383de048a0c2c1a9024501ae063806a8303031c2b2402380460eea0b4c023032d054e011818482a3008c230413180460b4208fc023023d048e0118aca8243008c27b4111804613ca07bc0230af103be0118ae281db008c3ac40018046000201fc023007d03661cc816280cf0e5403340d5822214a2069c389017d031e0118502817f04842c240a5840a02940c940af81a210bc06b40a3873202fa005c42b0015023e011819880fb048c0d24077884a03b2032c0af01a5013e282802383ca008c0474039867e0672011c1510046031c15d8317009e012401c81f702d21204320404f818e0c64027817d08e2031c18b85d9018e013c2a782b90576285418c83db004606fc0e081a112d604c407b862c809f031c2a782b9057628540a88a8d06320f6c18b81a7034a0f3403e81bf12d604c411e804e80bb08f40f3403995f2151423a826b0071008e0c0805d0302031c0a982b9057e0aec5438151018e153c0e2858d004628542ea898714a601dc4f981a704c604fc1258281022d008e01182bf05720aec0638a870a9e28540a885d5130e07142c683170632109c19f83cb07b6069c131810d04960a7c14080a314a601dc4f980a901aa036c06c800300ca03ba0c0c0c703ca060404780230969060606382bf05762a8c1c6813e82a3031c2054147827e0e3411b413f862e0c6419f8180825f005406e40c7818e0792091c10d063504260a3831a81df0ae415d89b515162a344b58a15025a046c11e80ef09f218ba063c329018d03be31b863d092e18ea047c2bf05762a8a030c18d01dd017615c82bd151d008e15d82bf15460af415c82bb03ca008c47688f100ba11241a48515064e28540918987062e0c64205835b06ba0d7c1bc8373151a04244b581df047a013c2f280610c4a187c31386230c3a101409f83b302a204ba030c2bb057223c404680610c6618d43158631027e023a030c2bb057203da027c6450c42013c317405d83ca07a40c0805d00c103de08d89b480c307940f481810631008e0f483290046060418a842d01ee00f2011c32900460dcc030402380460b3a0f8c33105ea15ea0f4c3bf077a031c167832903cb0af415d8a9c818f0aec15c8a88817f031c24780be82cb0ccc1c783dd0965009601e8025074a0e0a095c165025607940c88a5883030f840c04133865a0c9c01e4091826602420f2c18b0255046619481190a8a0b5c58e839283c3082c24785c683bf04c413681bf08ed06ee0ab83c3007900de01b8094836f00ac03181b683630cec0af4035867600d20a2c399028904e61b5830c8113156c2b28138810f007404440298b3617541a2803b039e051c0d18029010d06761a1803c8333119c2824197831a065a02ec32d00b9065e566827e830b142c13f40f981f206920c0c3db007901fe1f4807e822f006c08b405f800a017a04dc0a7013505f620681b082d72cbc0c1408f8766023a058c0b102d6299c1cd8a7882d70e741cf8a6082d30ba451d4167857e03041004137804a0e0a086c42b050a043408740bb80320222059c0b3026e02ea0b2c12b12a606344a4414980c6069a016c2b9005904661948b1f059102160e781a30052021203fc05f049200bc004811900fe0a342e44137831606444d6413383220282097c3fd069a0b0c190412b928e28cc0c78a268167250c059893a82530664097838d05a9019e15d820080cb0194134806682030b94080848c82470d0418b411781520e8c07380d68107119c19d8082822b0b94269411387aa0d5a088c2bd09fd03760de817b034a068c0be85d303be0372082c063034504061cb84df058d033e067811880bf13bc1f4856d0492017c08b40cb8b4a1674065852081f7097c1fb40f984960a0c0d140f7871e12ca077c205052100c616b8031059d03b61df803c8133091c015408f81320abc047402986c600a206ec25f050600aa022c2330a8a011416440c3850e00bc1f585e0817f0aec56084d2817b053406840bb9332063c4ce40b3831a24f2058c9e713de0e644f440af8252043a052c1ef132502860f789d48017034c06d83c50015026e00e814d01a502460f7894481070f4c2b4400786fe001c0824063800e04aa030c007032d0176003819c80a7001c0c04051800e048a026c0070121012600384f0804b001c0124045800e116201ec007056d00ae00381f8805301740524021814203b42d1400b844a03ba003c1e9121e002c003839b04b6111402283690166114c1d481e907360aec281857d02ca059c0b480210492) (ReplayFast.packedGroup 6 0x80c01f895c811f022c00c808f08ce080c515408f800e022c1018a3081170064003835100c227240ec899a8033001c01480190076073c1a282630172092c0a781088103001c04084670a5624e2040c52b126d01564e789b3134626f44e389d9063e085201fc11b022200fc28d813500aa022c040400f828229da003c00700d2003a041c26f14c901ee0c989aa80d304840f9400f800e003c4a781e501ea017c06180fd019a29da02fc1470229003e06e800d129d001e007800700be00340ca817a80bf001c090894e801f001c00781b90291003e0038243001e06d4082400f84860262003c06914ca253c02f80a50106003c0038247145a07c45378a77012e2602003c94f00be0294041800f02d2001c0b2812912ce091c096807b136206644c4407b848e07dc08d86c9145a084c08d86c30432139c0f8807b051e1a740b9827f02ba09dc0d681ab02fe03ac166845f038e1b1c23d86bc8107020c04781a9043a296c1238a6514de260419d806b03a6040411a80aa811f03f412381228107091c04181a5030a03f2041c23502d9017e01781cf00be020c04782070162299422a897d023e25d2047c02f039e017c53280a3011e25f2051c05f03360d5c02f856d035200bc0e7808301fa29940cd8309011e091c0eb8976811f017c53b805f0106023c10380b108a9023e0678a5a810703f452f826f04b226a203fc13706fd01be030856a80d3028407e406180c2019e05080e080c30184233812104022942030c46713b9008e011820100d1008e011803500c202ec056803500d207644eb402380de02ec01a80610242019c4eb89a1139a028401189de80cf048403380b3001e0842033c205073213842b285630b7e2b6c0ea817515ca128411a84bd02c22772030c06103f200d2030c03500ce01a40508061153e2aa4556818d08ce054a030c1ef00c2135411d8a9a80d3038401a406780de045401a812101fa054401ac0bb006a299403780f714dd00d654080bb14ca0e6408c803500fe058a01aca65017601bc07b80bb00de00d4007806714e2023c542406780ce0e64537806901aa2542034c39900d9019e1cc8a6d01aa29fa01ac0bb00de038c0348083014629fc233821700ce00d2051c399014601b44a84083950a119c0b3406981c602ec0378069150a119c041821701da260c1d88142806b29fc4f58a0d006a03244bf40698176038c08c806f00d2028c51840698732028c22a8069130a27c406481af02ea16fc12c89b28147119c05140e3823202ec0378a2b14e203cc0714119825e01ba05dc0bb14ed04560078118817702ec070c12101f902ee112822c81730d1405d406f82b6062409f811500de292455b8061156501be1c4806f1476293c09e8a4c80df0e240378ab9154e02fc0708aae80df01bc0308aaa80df0e2417280bf017201bc558411593aa270c4ed89d1133e0b2c08a4189937604fc54b8a3500c22a4a09fca5b135e299453e8a81027e29da0b6c19b14ca091c52d81e70afa167416382e514f9056e0908a650242066c52d812114fa2a0409e8a7681ff269c07f89ac828b077418c41419502051453240cd82da091c0cd89af04b2056c17080cd12be2bac50340c583a20a1406240ef936a25644dc896f01de24fa083c495033d03e60a6808680a308bc0bc403380f201440de813b026603e422382790482041c2a384728033006401940f9837a03740d180f9001a072c15281db049d016e118805a82770f840a0412182422af40de818f03d605e40c4813a831f06f421e806a80930ca4024409580c6063a043c087012a03120c7c1fb0345040618f8323041216cc080416b829a007406840ef831e0bac0b540ed81da03bc57f8abf03c107ee0d381b5048a00aa0dbc1cd037e06da05ac389016901fe1e583d5014a092403f802e830f0cec03a410187960c3207eca4f03d228b2034c55101fa0c2c03440f782422afc0fd80f681ff167c2d3810081c7169c0c340df81c607fc228402d860e00b204bc33b012e16cc08983d5070a0c3411381b0812305bc048817281830ccc16740b58002037a02ec23d07ae000406080f70b8215f415485e301fe02d402e420b829e092a04ac35f012903661ea80d880eb023403a8120800b001408c41fb95fe07ea09bc38d026d047608e83cc830f1704105413f85ca0e240374133826604fa0a3c329028d00c60ab8030823b13f4197852b05f607040be818680db0bac160402783220bb422885d1004e119403685e90239093e0cf8178849b031c2ad8450804709740114247935e07bc516423f83de017211dc49d0af908e618f85d0846f119c54142318a360442003c0a9000d00de1b38036814305b405040ab879a259202fc0ab00bd08860f7806a842f14bc24d8112840707bc0f8c221024504e60638088824f02dc09340cf867602fc00081b108aa16cc161813880ff1214266405f87d2137402f824900fe033c0044169866a14ac0e0847b08e902860f9821703b212742be855b0142080a003c00f03e20594003838d004905460a8818b046205a44e14231818e156c13f89c082a325540b489408143048455e820509c205440c680a0845b2ad40b489d2844b048455e84e1031a2aca10dc2591395085e0638565155e2ac40c684e080330064014420d8b9e0442042c18b0a3100a6014801d0109081e05385228187)) (q (ReplayFast.packedGroup 6 0x3600980070242005407e818b000a00641c489bf001a25c200cc0050036001c00083570b3e05640d940158036001c00f821d0076073c0e081bf0416021a009c003000a006c50f8a5514e602d44d440098032001a001c00306660cc400480150036004c00e8021131e269c4d580d91361008600e8013000a26a200ec12f0026000c19a831d0036029400389670222146c08d805b00ae06a4046821d130100560548025074601fa009c06700130024005c121006203f2004c003066a0c74002800906a2002c002801b143e119c509400b800e016c08d81110352146c10e8057011a00ca004c96308ce25a2001c009000a002c0508a6f0006002416b800b0142004c0038015034a069c01d81a9004d0056004800b0142000c16780350966059425a817d02ee01da005c003076e03f2004c003076e001407e8031007e001400d8003076e029416b8013059e00dc00480fd006200cc1a880c70afa0b8c0d8823f14e5002601d821d04c20022001c003000a29bc233800b00062a0a005c3850006002c00e8015003602940898a76802b001c00f8015037a13140bd85d3020d0076002800314dd002e1c68165004a000c24984750352002c003801f0122020c2ad400b837a03f2001c0050242000c050806f1485000e0118103071a0e3c0548007003e124c180803d05a60e94001800b0705003e01883908013031412540058036001c00f8029000a00741448009027604cc08783a3001e000c248400f803a001c00f8029008a07f401680fd001e06a40aa802114b5003e003801f032e0242004c005005a001c00f811d001e006c017801700560022017c007003e0ca41198145067e111c0ab8301018100ae00e81fd005a03f401583c900bd007601680fd0062001400e802b800e007c014811d005a044456f8003008a03f401781a908a200ac52c402f805a044456f8007003e00a408e81a30396027c0018045007203f2002c007003e00a408e802d01fa003c00d80a9000a00c4017811103522b7c0d181cb013e00e60928a7d05be0152018c139000d00be03d80c7008615f450389a5047e297200ec02d000e007c014811d0036002401781a7003a02bc0748017065208cc19f8031007100be0178009000e007c014811d005a010419f80470632043406880db0782014c18082cf002d011e003801f03e901060d08317063611b4038402f801200b4003801f023a068c0248016805b001c00f8029001e006c03c804d037a068c0d281cd005e00b4218807c805b034406d802d09d900be0de8007003e03ec2198178801f01a40ef800e805b08ac028402b800e01044b08a6301be25e200dc01b035200bc015819702dd00ae00d81c1008e001c017802b005a06a40c8818b000e007c4bf8a6312ca01642a78a75008203dc0954059800e007c18e832900b204ac14d82e70b320b1202fc085000d00ae0158007027200be01680fc805700b407e802f0055011e00d81c1000e007c0e780f8805f29bc00d80070352070401781cf004f0714013824d14c5009e063855b08a225fc0c389648037011c016801b004e068c02481cf0556001c00f811d013e03f4092820100ab007c049896d12ae269405989ad011a0bb432c40278346006c02481cf023a00b407e81c5000e05c404481ef03da001c0c581830abe087c56f801f004e03ba024c32904aa08ca013c59d05ba001c06580271381006e01681a30036119c0e28049000e03f405b81708093069411a802d0036119c07e82211351006e07e8007034607142b68a830316006a023c1a30482018a020c15f000d00b60168241012900b60208223045e01240238121014e01340de80d70ada0e5c019802d007d012e53d846714d5012602082290386088c1178049008e04840538007009a06f41aa80d101ae068c0d2807d072e0714086833900720c641d1831d0096257c03a89768097001c27d837514c1011e053816a808306f40d28179046a07ac035403f94d2119c52f403392f6119c4c2402d8242001c22a806d14d90066173802d0391003617380f1041a01cc1334007801a01840038237001b003400c8a6e805708041a8401d834a06dc0d34019824203f400680c7043500360158019001a253402f8a5714c209ec53a400d8032003449e800d0032007400089a704e629f200ec01900be2692006c00d0032252c07b829912910036006801c80570064015893d040200cc07e402b8032017c52d80190043000453e827314c9003600680dc803706040c14019824203f40ec80230242006408e802b027604cc2278021007e02a408b83a30036039c144820f04460f9c02381bb06f900fe0f4813113fd00ae09080fd0402251200dc0a900360e8c032401d840203f200cc01900560074047803f0262278a01fc019007608740d4802b046a049a015c03b046a0064003846700c228c41108350803b08740d481cf04c600ec00c8007003a00fc122845b05e6029c0a681e3067200ac0258087040e039404d80bd072e07f4040804108ce018402a84431461010602089a9088628aa020c0411472042c0a54041888627244df8041136d020600c80070102119c03089688103256c221895c8097012c04e8080807f073c131803b0032001c125814f007e02040258086807f00ec00381cf04c6092c062801d043a06a411a8019013a022c0478061143e) (ReplayFast.packedGroup 3 0x9e000c005800113da001c0058005073e01b453e400580162a02001c00b14c90006005800514de000400680a90006001c00f821d159e06f40e080168003003400180a90012269400080fe8013000c00380010b3e003c0048a5312ee067452c4009800e0024531823912c1003e1e68011046a088407e400d801a019c53b8003000a066c53780030036044c05f8a06801b000c007800d08ce004c4d980d314b9004e00184670036048405281130062268c1c48a36801f00140258061000a0034090800e801b000c002801b143e0034548805d136d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16542 : (runProg 6 (evenMask 217) (s16542,get4 s16542 0) p16542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h25 h50 h51 h57 h58 h69 h74 h85 h89 h115 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have good : Claims4 f s16542 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z5852,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R u25 Z1371 25),(R Z7402 u99 99),(R u25 Z1371 25),(R u25 Z1371 25)⟩,(R u48 Z2361 48),Z3864⟩,⟨⟨(R Z347 u69 69),(R Z6202 u74 74),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1599 96),(R (R (R (R Z7630 u58 58) u83 83) u122 122) u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u119 Z2823 119),Z4979⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6570 u99 99),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R (R Z1869 u99 99) u116 116),Z3324,Z5213⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R (R Z7104 u58 58) u83 83) u122 122),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R (R Z2134 u97 97) u121 121),Z3579,Z5415⟩⟩,⟨⟨⟨Z158,Z5954,Z158,Z158⟩,⟨(R u32 Z1432 32),(R Z7466 u123 123),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2409 48),Z4007⟩,⟨⟨Z403,(R (R Z6282 u58 58) u122 122),Z403,Z403⟩,⟨(R u96 Z1646 96),(R Z7775 u99 99),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z3025 u51 51) u57 57),Z5064⟩,⟨⟨Z679,(R Z6624 u123 123),Z679,Z679⟩,(R Z1945 u54 54),Z3385,Z5264⟩,⟨⟨(R u85 Z1070 85),(R (R Z7213 u74 74) u123 123),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2214,Z3642,Z5658⟩⟩,⟨⟨⟨Z187,(R Z6034 u74 74),Z187,Z187⟩,⟨(R u85 Z1500 85),Z7539,(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u48 Z2471 48),Z4371⟩,⟨⟨Z531,(R Z6342 u123 123),Z531,Z531⟩,Z1712,(R Z3130 u57 57),Z5110⟩,⟨⟨Z740,(R (R Z6755 u74 74) u99 99),Z740,Z740⟩,Z2007,Z3446,Z5330⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),(R (R (R Z7259 u74 74) u99 99) u116 116),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,(R u112 Z2275 112),Z3706,Z5713⟩⟩,⟨⟨⟨Z291,Z6114,Z291,Z291⟩,⟨(R u96 Z1547 96),(R (R Z7598 u83 83) u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2647,Z4854⟩,⟨⟨Z590,(R (R Z6428 u83 83) u116 116),Z590,Z590⟩,(R (R Z1791 u3 3) u51 51),Z3264,Z5146⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6962 u83 83) u99 99),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2067 112),Z3500,Z5370⟩,⟨⟨(R u96 Z1235 96),(R Z7311 u99 99),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2332,Z3774,Z5752⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z5859,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1380,(R Z7415 u83 83),Z1380,Z1380⟩,(R u112 Z2375 112),Z3874⟩,⟨⟨(R Z352 u69 69),(R Z6230 u74 74),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1603 96),(R (R (R Z7738 u58 58) u99 99) u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u119 Z2833 119),Z5002⟩,⟨⟨Z654,(R Z6576 u99 99),Z654,Z654⟩,Z1879,Z3328,Z5235⟩,⟨⟨Z989,(R (R Z7175 u74 74) u83 83),Z989,Z989⟩,Z2145,Z3615,Z5505⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5972,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1450 96),(R (R Z7492 u83 83) u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2430 112),Z4083⟩,⟨⟨(R u65 Z447 65),(R Z6298 u83 83),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1651 96),(R (R (R Z7785 u99 99) u116 116) u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z3101 u122 122) u123 123),Z5069⟩,⟨⟨Z694,(R Z6648 u123 123),Z694,Z694⟩,(R u118 Z1956 118),Z3395,Z5272⟩,⟨⟨Z1095,(R (R Z7219 u74 74) u83 83),Z1095,Z1095⟩,(R Z2237 u99 99),Z3654,Z5669⟩⟩,⟨⟨⟨Z193,Z6046,Z193,Z193⟩,⟨(R u85 Z1512 85),(R (R Z7549 u58 58) u122 122),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u112 Z2478 112),Z4751⟩,⟨⟨Z542,(R Z6366 u99 99),Z542,Z542⟩,(R (R Z1737 u2 2) u50 50),(R (R Z3153 u117 117) u121 121),Z5124⟩,⟨⟨Z748,(R Z6808 u83 83),Z748,Z748⟩,Z2030,Z3454,Z5338⟩,⟨⟨(R (R Z1172 u21 21) u55 55),(R (R Z7266 u74 74) u116 116),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,(R u112 Z2287 112),Z3758,Z5729⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6142,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1559 96),(R (R Z7604 u83 83) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u118 Z2774 118),Z4903⟩,⟨⟨Z601,(R Z6446 u83 83),Z601,Z601⟩,Z1824,(R u48 (R u32 Z3284 32) 48),Z5167⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6970 u83 83),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2083,Z3510,Z5380⟩,⟨⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R Z7325 u83 83),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,Z2340,Z3827,Z5775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5867,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1409 u89 89) u123 123),(R (R Z7421 u83 83) u123 123),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,(R u112 Z2385 112),Z3878⟩,⟨⟨Z359,(R Z6242 u83 83),Z359,Z359⟩,⟨(R u32 Z1628 32),Z7747,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R Z2866 u54 54),Z5019⟩,⟨⟨(R Z665 u69 69),(R (R (R Z6592 u58 58) u99 99) u122 122),(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1897 u5 5),Z3337,Z5252⟩,⟨⟨Z1005,(R (R Z7196 u74 74) u116 116),Z1005,Z1005⟩,(R Z2184 u74 74),Z3619,Z5547⟩⟩,⟨⟨⟨Z176,Z6002,Z176,Z176⟩,⟨(R u96 Z1457 96),(R Z7500 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2436 112),Z4151⟩,⟨⟨Z472,(R Z6314 u99 99),Z472,Z472⟩,⟨(R u96 Z1655 96),(R (R (R Z7815 u58 58) u122 122) u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3109,Z5077⟩,⟨⟨Z721,(R Z6672 u116 116),Z721,Z721⟩,(R u118 Z1962 118),Z3418,Z5298⟩,⟨⟨(R (R Z1119 u21 21) u54 54),(R (R (R Z7225 u74 74) u83 83) u123 123),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,(R u48 Z2248 48),Z3665,Z5693⟩⟩,⟨⟨⟨Z263,Z6076,Z263,Z263⟩,⟨(R u32 Z1522 32),(R (R Z7565 u58 58) u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2482 112),Z4769⟩,⟨⟨Z559,(R (R Z6392 u58 58) u122 122),Z559,Z559⟩,(R Z1760 u97 97),(R Z3181 u58 58),Z5133⟩,⟨⟨Z771,(R Z6817 u83 83),Z771,Z771⟩,(R u48 Z2045 48),Z3462,Z5357⟩,⟨⟨(R u119 Z1194 119),(R (R (R Z7275 u58 58) u74 74) u122 122),(R u119 Z1194 119),(R u119 Z1194 119)⟩,Z2308,Z3762,Z5741⟩⟩,⟨⟨⟨Z309,Z6166,Z309,Z309⟩,⟨(R u32 Z1574 32),(R (R Z7610 u83 83) u123 123),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4915⟩,⟨⟨Z618,(R Z6535 u99 99),Z618,Z618⟩,Z1843,(R u112 (R u96 Z3310 96) 112),Z5185⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7045 u74 74),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R (R Z2109 u9 9) u57 57),Z3540,Z5395⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R Z7331 u83 83),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,Z2344,Z3832,Z5785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5871,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1420 32),(R Z7454 u99 99),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2403 48),Z3884⟩,⟨⟨Z378,(R Z6260 u99 99),Z378,Z378⟩,⟨(R u32 Z1636 32),(R Z7769 u99 99),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z3006,Z5058⟩,⟨⟨(R Z670 u69 69),(R Z6600 u99 99),(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3357,Z5259⟩,⟨⟨(R (R Z1037 u83 83) u116 116),(R (R Z7202 u74 74) u83 83),(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,Z2203,Z3635,Z5597⟩⟩,⟨⟨⟨Z181,(R (R Z6018 u58 58) u122 122),Z181,Z181⟩,⟨(R u25 Z1473 25),(R Z7531 u99 99),(R u25 Z1473 25),(R u25 Z1473 25)⟩,(R u48 Z2458 48),Z4171⟩,⟨⟨Z512,(R Z6326 u116 116),Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z7840 u58 58) u116 116) u122 122) u123 123),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3119,Z5097⟩,⟨⟨Z736,Z6730,Z736,Z736⟩,Z1977,Z3436,Z5305⟩,⟨⟨(R u85 Z1126 85),(R (R Z7251 u74 74) u116 116),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u48 Z2260 48),Z3697,Z5700⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6098,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1533 32),(R (R Z7591 u83 83) u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2487 112),Z4789⟩,⟨⟨Z563,(R Z6418 u83 83),Z563,Z563⟩,Z1770,Z3211,Z5141⟩,⟨⟨Z775,(R Z6907 u74 74),Z775,Z775⟩,(R u112 Z2058 112),Z3493,Z5363⟩,⟨⟨(R u32 Z1218 32),(R (R Z7282 u74 74) u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2315,Z3767,Z5745⟩⟩,⟨⟨⟨Z332,(R (R Z6182 u74 74) u83 83),Z332,Z332⟩,⟨(R u32 Z1579 32),(R (R Z7616 u83 83) u123 123),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4927⟩,⟨⟨Z634,(R (R Z6558 u58 58) u122 122),Z634,Z634⟩,(R (R Z1865 u99 99) u116 116),Z3320,Z5194⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z7098 u83 83) u99 99),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z2122,Z3557,Z5409⟩,⟨⟨(R (R (R Z1358 u74 74) u89 89) u122 122),(R Z7371 u116 116),(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,(R u48 Z2351 48),Z3856,Z5832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5855,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u25 Z1374 25),Z7403,(R u25 Z1374 25),(R u25 Z1374 25)⟩,(R u48 Z2362 48),Z3866⟩,⟨⟨(R Z348 u69 69),(R (R Z6210 u74 74) u116 116),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1600 96),(R (R (R Z7631 u58 58) u83 83) u122 122),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u119 (R u115 Z2830 115) 119),Z4981⟩,⟨⟨Z645,(R Z6571 u99 99),Z645,Z645⟩,(R Z1870 u116 116),Z3325,Z5217⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7105 u83 83) u123 123),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R (R Z2135 u97 97) u121 121),Z3589,Z5416⟩⟩,⟨⟨⟨Z159,Z5956,Z159,Z159⟩,⟨(R u96 Z1444 96),Z7467,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2411 48),Z4011⟩,⟨⟨Z404,(R (R Z6284 u58 58) u122 122),Z404,Z404⟩,⟨(R u96 Z1647 96),(R (R (R Z7779 u58 58) u99 99) u122 122),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R Z3075 u58 58),Z5065⟩,⟨⟨Z680,(R Z6630 u116 116),Z680,Z680⟩,(R Z1948 u54 54),Z3392,Z5265⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z7214 u74 74),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,Z2219,Z3644,Z5661⟩⟩,⟨⟨⟨Z188,(R Z6036 u74 74),Z188,Z188⟩,⟨(R u85 Z1501 85),(R (R Z7543 u58 58) u122 122),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u112 Z2475 112),Z4431⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6344 u123 123),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1723,Z3141,Z5115⟩,⟨⟨Z741,(R (R Z6758 u74 74) u116 116),Z741,Z741⟩,(R u119 Z2017 119),Z3447,Z5335⟩,⟨⟨(R u118 Z1140 118),(R (R (R (R Z7262 u58 58) u74 74) u99 99) u122 122),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u112 Z2279 112),Z3710,Z5714⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6118 u83 83),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1548 96),(R (R (R Z7599 u83 83) u99 99) u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2648,Z4861⟩,⟨⟨Z591,(R (R (R Z6440 u58 58) u83 83) u122 122),Z591,Z591⟩,Z1818,(R u48 (R u32 Z3274 32) 48),Z5147⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6963 u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2071 112),Z3503,Z5374⟩,⟨⟨(R u96 Z1241 96),Z7312,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2333,Z3793,Z5764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1385,(R Z7416 u83 83),Z1385,Z1385⟩,(R u112 Z2376 112),Z3875⟩,⟨⟨Z353,Z6234,Z353,Z353⟩,⟨(R u96 Z1604 96),(R (R Z7739 u99 99) u123 123),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u119 (R Z2837 u117 117) 119),Z5007⟩,⟨⟨Z656,(R (R Z6578 u99 99) u116 116),Z656,Z656⟩,Z1885,Z3331,Z5241⟩,⟨⟨Z992,(R (R (R Z7185 u58 58) u74 74) u122 122),Z992,Z992⟩,(R Z2159 u58 58),Z3616,Z5508⟩⟩,⟨⟨⟨Z173,Z5974,Z173,Z173⟩,⟨(R u96 Z1451 96),(R Z7493 u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2431 112),Z4123⟩,⟨⟨(R u65 Z450 65),(R Z6300 u83 83),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1652 96),(R (R (R (R Z7794 u58 58) u99 99) u122 122) u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3105,Z5070⟩,⟨⟨Z697,Z6652,Z697,Z697⟩,Z1957,Z3397,Z5280⟩,⟨⟨Z1107,(R (R Z7220 u74 74) u83 83),Z1107,Z1107⟩,(R Z2238 u123 123),Z3656,Z5681⟩⟩,⟨⟨⟨Z247,Z6048,Z247,Z247⟩,⟨(R Z1515 u89 89),Z7551,(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2479 112),Z4757⟩,⟨⟨Z545,Z6370,Z545,Z545⟩,Z1749,(R Z3155 u117 117),Z5126⟩,⟨⟨Z749,(R (R Z6809 u83 83) u99 99),Z749,Z749⟩,(R u48 Z2039 48),Z3455,Z5339⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),(R (R (R Z7269 u58 58) u74 74) u122 122),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,Z2295,Z3759,Z5730⟩⟩,⟨⟨⟨Z299,(R (R Z6158 u58 58) u122 122),Z299,Z299⟩,⟨(R u96 Z1560 96),(R Z7605 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u118 Z2775 118),Z4904⟩,⟨⟨(R Z614 u74 74),(R Z6448 u83 83),(R Z614 u74 74),(R Z614 u74 74)⟩,Z1828,(R u112 (R u96 Z3300 96) 112),Z5173⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6992 u99 99),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2084,Z3528,Z5381⟩,⟨⟨Z1307,(R (R Z7326 u83 83) u116 116),Z1307,Z1307⟩,Z2341,Z3829,Z5776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),(R Z7422 u83 83),(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,(R u112 Z2386 112),Z3879⟩,⟨⟨Z366,(R Z6244 u83 83),Z366,Z366⟩,⟨(R u32 Z1629 32),(R (R (R Z7756 u58 58) u116 116) u122 122),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u119 (R u118 Z2869 118) 119),Z5042⟩,⟨⟨(R Z666 u69 69),(R (R Z6594 u99 99) u123 123),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1899,Z3339,Z5253⟩,⟨⟨Z1014,(R (R (R Z7199 u58 58) u74 74) u122 122),Z1014,Z1014⟩,(R (R Z2185 u74 74) u122 122),Z3620,Z5548⟩⟩,⟨⟨⟨Z177,Z6004,Z177,Z177⟩,⟨(R u96 Z1458 96),(R Z7525 u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2437 112),Z4155⟩,⟨⟨Z475,Z6318,Z475,Z475⟩,⟨(R u96 Z1656 96),(R (R (R Z7820 u58 58) u116 116) u122 122),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z3113,Z5078⟩,⟨⟨(R Z723 u74 74),(R Z6710 u123 123),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u118 Z1967 118),Z3427,Z5300⟩,⟨⟨(R Z1121 u54 54),(R (R Z7226 u74 74) u83 83),(R Z1121 u54 54),(R Z1121 u54 54)⟩,(R u48 Z2253 48),Z3670,Z5694⟩⟩,⟨⟨⟨Z267,(R (R Z6090 u58 58) u122 122),Z267,Z267⟩,⟨(R u32 Z1523 32),(R (R Z7588 u83 83) u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2483 112),Z4773⟩,⟨⟨Z560,(R Z6410 u83 83),Z560,Z560⟩,(R (R Z1761 u97 97) u114 114),(R Z3182 u54 54),Z5138⟩,⟨⟨Z772,(R Z6842 u116 116),Z772,Z772⟩,(R u48 Z2047 48),Z3465,Z5359⟩,⟨⟨(R u32 Z1209 32),(R (R Z7276 u74 74) u123 123),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2312,Z3763,Z5742⟩⟩,⟨⟨⟨Z310,(R Z6174 u74 74),Z310,Z310⟩,⟨(R u32 Z1575 32),(R Z7611 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4916⟩,⟨⟨Z621,Z6538,Z621,Z621⟩,Z1844,Z3317,Z5186⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z7050 u58 58) u74 74) u122 122),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2110,Z3542,Z5404⟩,⟨⟨(R (R Z1355 u89 89) u122 122),(R Z7353 u99 99),(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,Z2345,Z3852,Z5787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5872,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 Z1426 32),(R Z7460 u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2404 48),Z3885⟩,⟨⟨Z379,Z6262,Z379,Z379⟩,⟨(R u32 Z1642 32),(R (R Z7770 u99 99) u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3009,Z5059⟩,⟨⟨Z676,Z6602,Z676,Z676⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3372,Z5260⟩,⟨⟨(R (R Z1038 u83 83) u116 116),(R Z7207 u74 74),(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,Z2204,Z3637,Z5603⟩⟩,⟨⟨⟨Z182,(R (R Z6020 u58 58) u122 122),Z182,Z182⟩,⟨Z1482,(R (R (R Z7536 u58 58) u99 99) u122 122),Z1482,Z1482⟩,(R u48 Z2462 48),Z4179⟩,⟨⟨Z518,(R Z6328 u116 116),Z518,Z518⟩,(R u49 (R u1 Z1675 1) 49),Z3120,Z5100⟩,⟨⟨Z737,(R Z6750 u74 74),Z737,Z737⟩,Z1990,Z3437,Z5306⟩,⟨⟨(R u85 Z1127 85),(R (R (R Z7254 u58 58) u74 74) u122 122),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u48 Z2261 48),Z3699,Z5702⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6102 u74 74),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1534 32),(R (R (R Z7594 u58 58) u83 83) u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z4828⟩,⟨⟨Z564,(R Z6420 u83 83),Z564,Z564⟩,(R Z1787 u3 3),(R Z3235 u55 55),Z5143⟩,⟨⟨Z777,(R Z6909 u74 74),Z777,Z777⟩,(R u112 Z2061 112),Z3495,Z5365⟩,⟨⟨(R u32 Z1219 32),(R (R (R (R Z7290 u58 58) u74 74) u122 122) u123 123),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2326,Z3769,Z5746⟩⟩,⟨⟨⟨Z333,(R (R Z6184 u74 74) u83 83),Z333,Z333⟩,⟨(R u32 Z1580 32),(R Z7617 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u119 (R u115 Z2820 115) 119),Z4932⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6564 u123 123),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,(R Z1866 u99 99),Z3321,Z5198⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z7099 u83 83),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R (R Z2130 u97 97) u121 121),Z3559,Z5411⟩,⟨⟨(R (R Z1359 u74 74) u122 122),(R Z7375 u123 123),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,(R u48 Z2352 48),Z3858,Z5834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5856,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u25 Z1375 25),(R (R Z7408 u58 58) u122 122),(R u25 Z1375 25),(R u25 Z1375 25)⟩,(R u48 Z2363 48),Z3868⟩,⟨⟨(R Z349 u69 69),(R (R (R Z6224 u58 58) u74 74) u122 122),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1601 96),(R (R Z7632 u83 83) u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u119 (R u115 Z2831 115) 119),Z4985⟩,⟨⟨Z650,(R Z6572 u99 99),Z650,Z650⟩,Z1871,Z3326,Z5224⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7106 u83 83),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2136,Z3613,Z5417⟩⟩,⟨⟨⟨Z161,(R Z5962 u74 74),Z161,Z161⟩,⟨(R u96 Z1445 96),(R (R Z7477 u116 116) u123 123),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2428 112),Z4015⟩,⟨⟨Z405,(R Z6286 u123 123),Z405,Z405⟩,⟨(R u96 Z1648 96),(R Z7781 u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z3078 u58 58),Z5067⟩,⟨⟨Z690,(R Z6632 u116 116),Z690,Z690⟩,(R Z1950 u54 54),Z3393,Z5266⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z7217 u74 74) u83 83),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,Z2228,Z3649,Z5664⟩⟩,⟨⟨⟨Z189,Z6040,Z189,Z189⟩,⟨(R u85 Z1506 85),(R Z7544 u123 123),(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u112 Z2476 112),Z4519⟩,⟨⟨Z539,(R Z6350 u83 83),Z539,Z539⟩,(R (R Z1735 u2 2) u50 50),Z3147,Z5116⟩,⟨⟨Z742,(R (R (R Z6761 u58 58) u74 74) u122 122),Z742,Z742⟩,(R u119 Z2019 119),Z3451,Z5336⟩,⟨⟨Z1148,(R (R (R Z7263 u74 74) u99 99) u123 123),Z1148,Z1148⟩,(R u112 Z2281 112),Z3716,Z5720⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6134 u99 99),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1549 96),(R (R (R (R Z7602 u58 58) u83 83) u99 99) u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R (R Z2651 u50 50) u51 51),Z4891⟩,⟨⟨Z599,(R (R Z6442 u83 83) u123 123),Z599,Z599⟩,Z1821,(R u48 (R u32 Z3280 32) 48),Z5152⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6965 u83 83) u116 116),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2073 112),Z3505,Z5376⟩,⟨⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R Z7317 u58 58) u122 122),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,Z2338,Z3823,Z5765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z7417 u83 83) u116 116),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u112 Z2377 112),Z3876⟩,⟨⟨Z354,Z6236,Z354,Z354⟩,⟨(R u96 Z1606 96),(R Z7740 u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2864 u54 54) u55 55),Z5013⟩,⟨⟨Z660,(R (R Z6580 u99 99) u116 116),Z660,Z660⟩,(R Z1893 u5 5),Z3333,Z5247⟩,⟨⟨Z993,(R Z7187 u74 74),Z993,Z993⟩,Z2164,Z3617,Z5526⟩⟩,⟨⟨⟨Z174,Z5990,Z174,Z174⟩,⟨(R u96 Z1452 96),(R (R (R Z7498 u58 58) u83 83) u122 122),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2432 112),Z4135⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6310,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1653 96),(R (R Z7796 u99 99) u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3107,Z5071⟩,⟨⟨(R Z719 u74 74),(R (R (R Z6664 u58 58) u116 116) u122 122),(R Z719 u74 74),(R Z719 u74 74)⟩,(R u118 Z1958 118),Z3399,Z5287⟩,⟨⟨Z1112,(R (R (R Z7221 u74 74) u83 83) u116 116),Z1112,Z1112⟩,(R (R Z2240 u99 99) u123 123),Z3660,Z5683⟩⟩,⟨⟨⟨Z261,(R Z6066 u99 99),Z261,Z261⟩,⟨(R u32 Z1520 32),(R (R (R Z7554 u58 58) u116 116) u122 122),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2480 112),Z4758⟩,⟨⟨Z548,Z6374,Z548,Z548⟩,Z1753,(R (R Z3157 u117 117) u121 121),Z5127⟩,⟨⟨Z761,(R Z6811 u83 83),Z761,Z761⟩,(R u48 Z2041 48),Z3456,Z5342⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),(R (R Z7270 u74 74) u123 123),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,Z2301,Z3760,Z5731⟩⟩,⟨⟨⟨Z300,(R (R Z6160 u58 58) u122 122),Z300,Z300⟩,⟨(R u96 Z1561 96),(R (R Z7606 u83 83) u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u118 Z2776 118),Z4910⟩,⟨⟨Z616,(R Z6533 u99 99),Z616,Z616⟩,Z1834,(R u112 (R u96 Z3306 96) 112),Z5183⟩,⟨⟨Z883,(R (R Z7040 u74 74) u83 83),Z883,Z883⟩,(R (R Z2107 u9 9) u57 57),Z3531,Z5393⟩,⟨⟨(R u25 Z1312 25),(R (R (R Z7329 u58 58) u83 83) u122 122),(R u25 Z1312 25),(R u25 Z1312 25)⟩,Z2342,Z3830,Z5779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5869,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),(R Z7444 u99 99),(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,(R u112 Z2387 112),Z3880⟩,⟨⟨Z374,Z6254,Z374,Z374⟩,⟨(R u32 Z1632 32),(R (R Z7757 u116 116) u123 123),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u119 (R u118 Z2870 118) 119),Z5053⟩,⟨⟨(R Z668 u69 69),(R (R Z6596 u99 99) u123 123),(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1919 u69 69) u97 97),Z3351,Z5255⟩,⟨⟨Z1029,(R (R Z7200 u74 74) u123 123),Z1029,Z1029⟩,(R (R Z2188 u74 74) u122 122),Z3632,Z5581⟩⟩,⟨⟨⟨Z178,(R Z6006 u116 116),Z178,Z178⟩,⟨Z1466,(R (R Z7528 u58 58) u122 122),Z1466,Z1466⟩,(R u48 Z2456 48),Z4163⟩,⟨⟨Z478,Z6322,Z478,Z478⟩,⟨(R u96 Z1657 96),(R (R Z7821 u116 116) u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z3114,Z5083⟩,⟨⟨Z724,(R Z6712 u123 123),Z724,Z724⟩,(R u118 Z1969 118),Z3433,Z5303⟩,⟨⟨(R u85 Z1122 85),(R (R Z7248 u74 74) u99 99),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u48 Z2254 48),Z3675,Z5695⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R (R Z6092 u58 58) u122 122),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1531 32),(R Z7589 u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2484 112),Z4775⟩,⟨⟨Z561,(R (R Z6414 u83 83) u99 99),Z561,Z561⟩,(R (R Z1762 u97 97) u114 114),(R (R Z3184 u54 54) u58 58),Z5139⟩,⟨⟨Z773,(R (R Z6850 u99 99) u116 116),Z773,Z773⟩,(R u48 Z2048 48),Z3488,Z5360⟩,⟨⟨(R u32 Z1210 32),(R (R (R (R Z7280 u58 58) u74 74) u116 116) u122 122),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2313,Z3764,Z5743⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z6178 u74 74),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1576 32),(R (R Z7612 u83 83) u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4924⟩,⟨⟨Z622,Z6542,Z622,Z622⟩,Z1857,Z3318,Z5189⟩,⟨⟨Z920,(R Z7055 u83 83),Z920,Z920⟩,Z2113,Z3553,Z5405⟩,⟨⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R Z7362 u99 99),(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,(R u48 Z2349 48),Z3854,Z5788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1430 32),(R Z7462 u116 116),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2405 48),Z3979⟩,⟨⟨Z380,Z6268,Z380,Z380⟩,⟨(R u96 Z1644 96),(R (R (R Z7773 u58 58) u99 99) u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3018,Z5060⟩,⟨⟨Z677,(R Z6608 u116 116),Z677,Z677⟩,Z1924,Z3375,Z5262⟩,⟨⟨(R (R Z1039 u83 83) u116 116),(R (R Z7209 u74 74) u116 116),(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,Z2205,Z3639,Z5649⟩⟩,⟨⟨⟨Z183,(R Z6024 u123 123),Z183,Z183⟩,⟨(R u25 Z1485 25),(R (R Z7537 u99 99) u123 123),(R u25 Z1485 25),(R u25 Z1485 25)⟩,(R u48 Z2465 48),Z4187⟩,⟨⟨Z519,(R (R Z6338 u58 58) u122 122),Z519,Z519⟩,(R u49 (R u1 Z1678 1) 49),Z3121,Z5102⟩,⟨⟨Z738,(R (R Z6751 u74 74) u83 83),Z738,Z738⟩,Z1992,Z3439,Z5309⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),(R Z7256 u74 74),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,(R u112 Z2269 112),Z3703,Z5704⟩⟩,⟨⟨⟨Z289,(R Z6104 u74 74),Z289,Z289⟩,⟨(R u32 Z1535 32),(R Z7596 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2645,Z4843⟩,⟨⟨Z567,(R Z6422 u83 83),Z567,Z567⟩,(R (R Z1788 u3 3) u51 51),(R Z3236 u55 55),Z5144⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6951,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 Z2064 112),Z3496,Z5368⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7291 u58 58) u74 74) u122 122),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2327,Z3771,Z5747⟩⟩,⟨⟨⟨Z336,(R Z6194 u74 74),Z336,Z336⟩,⟨(R u32 Z1581 32),(R (R (R (R Z7620 u58 58) u83 83) u116 116) u122 122),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u119 Z2821 119),Z4942⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6566,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R (R Z1867 u99 99) u116 116),Z3322,Z5203⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z7100 u83 83),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R Z2131 u97 97),Z3560,Z5413⟩,⟨⟨Z1360,Z7376,Z1360,Z1360⟩,(R u48 Z2359 48),Z3859,Z5836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5857,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u25 Z1376 25),(R Z7413 u83 83),(R u25 Z1376 25),(R u25 Z1376 25)⟩,(R u48 Z2364 48),Z3871⟩,⟨⟨(R Z350 u69 69),(R (R Z6226 u74 74) u123 123),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1602 96),(R Z7734 u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u119 (R u115 Z2832 115) 119),Z4994⟩,⟨⟨Z651,(R Z6574 u99 99),Z651,Z651⟩,Z1874,Z3327,Z5230⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7128 u99 99),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2138,Z3614,Z5459⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z5964 u74 74),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1446 96),(R Z7491 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2429 112),Z4023⟩,⟨⟨(R u65 Z443 65),(R Z6288 u123 123),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1650 96),(R (R (R (R Z7784 u58 58) u99 99) u116 116) u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R (R Z3099 u116 116) u122 122) u123 123),Z5068⟩,⟨⟨Z693,(R (R Z6642 u58 58) u122 122),Z693,Z693⟩,(R u118 Z1953 118),Z3394,Z5267⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R (R Z7218 u74 74) u83 83) u99 99),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R (R Z2236 u99 99) u123 123),Z3651,Z5668⟩⟩,⟨⟨⟨Z192,Z6042,Z192,Z192⟩,⟨(R u85 Z1507 85),Z7545,(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u112 Z2477 112),Z4741⟩,⟨⟨Z541,Z6362,Z541,Z541⟩,(R (R Z1736 u2 2) u50 50),(R (R Z3152 u117 117) u121 121),Z5123⟩,⟨⟨Z747,Z6796,Z747,Z747⟩,(R Z2025 u99 99),Z3452,Z5337⟩,⟨⟨(R (R Z1170 u21 21) u55 55),(R (R Z7264 u74 74) u99 99),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,(R u112 Z2285 112),Z3756,Z5727⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6138,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1556 96),(R (R (R Z7603 u83 83) u99 99) u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u49 Z2698 49),Z4900⟩,⟨⟨Z600,(R (R Z6444 u83 83) u123 123),Z600,Z600⟩,Z1822,(R u48 (R u32 Z3283 32) 48),Z5160⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z6968 u58 58) u83 83) u122 122),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2074 112),Z3506,Z5377⟩,⟨⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R Z7323 u83 83) u99 99),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,Z2339,Z3826,Z5766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5865,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z7420 u58 58) u83 83) u122 122),(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,(R u112 Z2378 112),Z3877⟩,⟨⟨Z356,Z6238,Z356,Z356⟩,⟨(R u96 Z1608 96),(R (R Z7745 u58 58) u122 122),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z2865 u55 55),Z5014⟩,⟨⟨Z663,(R (R (R Z6590 u58 58) u99 99) u122 122),Z663,Z663⟩,(R Z1896 u5 5),Z3335,Z5250⟩,⟨⟨Z999,(R (R Z7189 u74 74) u83 83),Z999,Z999⟩,Z2167,Z3618,Z5537⟩⟩,⟨⟨⟨Z175,(R Z5994 u99 99),Z175,Z175⟩,⟨(R u96 Z1456 96),(R (R Z7499 u83 83) u123 123),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2434 112),Z4147⟩,⟨⟨Z471,Z6312,Z471,Z471⟩,⟨(R u96 Z1654 96),(R (R (R Z7805 u58 58) u116 116) u122 122),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3108,Z5072⟩,⟨⟨(R Z720 u74 74),(R (R Z6668 u116 116) u123 123),(R Z720 u74 74),(R Z720 u74 74)⟩,(R u118 Z1960 118),Z3417,Z5293⟩,⟨⟨(R Z1116 u21 21),(R (R (R (R Z7224 u58 58) u74 74) u83 83) u122 122),(R Z1116 u21 21),(R Z1116 u21 21)⟩,(R u48 Z2247 48),Z3663,Z5684⟩⟩,⟨⟨⟨Z262,Z6074,Z262,Z262⟩,⟨(R u32 Z1521 32),(R (R (R Z7564 u58 58) u122 122) u123 123),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2481 112),Z4763⟩,⟨⟨Z556,(R (R Z6390 u58 58) u122 122),Z556,Z556⟩,(R (R Z1759 u97 97) u114 114),Z3158,Z5132⟩,⟨⟨Z767,(R (R (R Z6815 u58 58) u83 83) u122 122),Z767,Z767⟩,(R u48 Z2044 48),Z3460,Z5353⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),(R Z7271 u74 74),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,Z2302,Z3761,Z5738⟩⟩,⟨⟨⟨Z308,(R Z6162 u123 123),Z308,Z308⟩,⟨(R u32 Z1573 32),(R (R (R Z7609 u58 58) u83 83) u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u118 Z2780 118),Z4911⟩,⟨⟨(R Z617 u74 74),(R Z6534 u99 99),(R Z617 u74 74),(R Z617 u74 74)⟩,Z1840,(R u112 (R u96 Z3309 96) 112),Z5184⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7043 u74 74),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R (R Z2108 u9 9) u57 57),Z3533,Z5394⟩,⟨⟨(R u25 Z1315 25),(R (R Z7330 u83 83) u123 123),(R u25 Z1315 25),(R u25 Z1315 25)⟩,Z2343,Z3831,Z5784⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5870,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u32 Z1419 32),(R Z7453 u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2402 48),Z3881⟩,⟨⟨Z377,(R Z6258 u99 99),Z377,Z377⟩,⟨(R u32 Z1633 32),(R (R (R Z7766 u58 58) u122 122) u123 123),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z3005,Z5056⟩,⟨⟨(R Z669 u69 69),(R Z6598 u99 99),(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3352,Z5258⟩,⟨⟨(R Z1036 u83 83),(R Z7201 u74 74),(R Z1036 u83 83),(R Z1036 u83 83)⟩,Z2189,Z3633,Z5592⟩⟩,⟨⟨⟨Z180,(R Z6008 u116 116),Z180,Z180⟩,⟨(R u25 Z1472 25),Z7530,(R u25 Z1472 25),(R u25 Z1472 25)⟩,(R u48 Z2457 48),Z4167⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6324,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1658 96),(R (R (R Z7830 u58 58) u122 122) u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3115,Z5091⟩,⟨⟨Z735,Z6723,Z735,Z735⟩,Z1972,Z3434,Z5304⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),(R Z7249 u74 74),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,(R u48 Z2259 48),Z3677,Z5696⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R Z6094 u123 123),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1532 32),(R Z7590 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2485 112),Z4779⟩,⟨⟨Z562,(R (R Z6416 u83 83) u99 99),Z562,Z562⟩,(R (R Z1763 u97 97) u114 114),(R Z3207 u122 122),Z5140⟩,⟨⟨Z774,(R (R Z6904 u74 74) u83 83),Z774,Z774⟩,(R u48 Z2050 48),Z3489,Z5362⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7281 u74 74) u116 116) u123 123),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2314,Z3765,Z5744⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6180 u74 74),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1578 32),(R (R (R Z7615 u58 58) u83 83) u122 122),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u118 (R Z2784 u117 117) 118),Z4926⟩,⟨⟨Z628,(R Z6546 u116 116),Z628,Z628⟩,Z1859,Z3319,Z5192⟩,⟨⟨Z921,(R Z7097 u83 83),Z921,Z921⟩,Z2116,Z3555,Z5408⟩,⟨⟨(R (R (R Z1357 u74 74) u89 89) u122 122),(R Z7369 u99 99),(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,(R u48 Z2350 48),Z3855,Z5816⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z5946 u123 123),Z141,Z141⟩,⟨(R u32 Z1431 32),(R (R Z7465 u58 58) u122 122),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2407 48),Z3983⟩,⟨⟨Z400,(R Z6272 u116 116),Z400,Z400⟩,⟨(R u96 Z1645 96),(R (R Z7774 u99 99) u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z3023 u51 51) u57 57),Z5062⟩,⟨⟨Z678,(R (R Z6618 u58 58) u122 122),Z678,Z678⟩,Z1931,Z3384,Z5263⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R (R (R Z7212 u58 58) u74 74) u122 122),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,Z2209,Z3641,Z5652⟩⟩,⟨⟨⟨Z186,Z6032,Z186,Z186⟩,⟨(R Z1490 u21 21),(R Z7538 u99 99),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u48 Z2468 48),Z4235⟩,⟨⟨Z522,(R (R Z6340 u58 58) u122 122),Z522,Z522⟩,(R u49 (R u1 Z1679 1) 49),Z3125,Z5104⟩,⟨⟨Z739,(R Z6754 u74 74),Z739,Z739⟩,(R u119 Z2006 119),Z3445,Z5312⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),(R (R Z7257 u74 74) u99 99),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,(R u112 Z2273 112),Z3704,Z5706⟩⟩,⟨⟨⟨Z290,Z6110,Z290,Z290⟩,⟨(R u96 Z1546 96),(R (R Z7597 u83 83) u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2646,Z4846⟩,⟨⟨Z588,(R Z6424 u83 83),Z588,Z588⟩,(R (R Z1789 u3 3) u51 51),(R Z3260 u123 123),Z5145⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6961 u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u112 Z2065 112),Z3498,Z5369⟩,⟨⟨(R u96 Z1232 96),(R (R Z7292 u74 74) u123 123),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2330,Z3773,Z5749⟩⟩,⟨⟨⟨Z343,(R (R Z6198 u74 74) u99 99),Z343,Z343⟩,⟨(R u32 Z1582 32),(R (R Z7622 u83 83) u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u119 Z2822 119),Z4969⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6569 u99 99),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R (R Z1868 u99 99) u116 116),Z3323,Z5211⟩,⟨⟨Z941,(R (R Z7101 u83 83) u116 116),Z941,Z941⟩,(R (R Z2133 u97 97) u121 121),Z3561,Z5414⟩,⟨⟨(R u25 Z1362 25),(R (R Z7386 u116 116) u123 123),(R u25 Z1362 25),(R u25 Z1362 25)⟩,(R u48 Z2360 48),Z3861,Z5849⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16542 ok16542)
