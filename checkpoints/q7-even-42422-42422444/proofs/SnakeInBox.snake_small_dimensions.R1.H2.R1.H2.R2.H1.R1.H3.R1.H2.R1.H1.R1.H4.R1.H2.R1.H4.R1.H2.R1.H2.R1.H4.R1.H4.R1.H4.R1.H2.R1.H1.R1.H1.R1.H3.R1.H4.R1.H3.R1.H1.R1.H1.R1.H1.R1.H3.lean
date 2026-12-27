import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s24661 : Store4 := (node (node (node (node (node (node (lf 319503) (lf 6641602571436743295004) (lf 319503) (lf 319503)) (node (lf 138001394393243) (lf 10805100586) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853205) (lf 91262015537172) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 115454224400426) (lf 3490073) (lf 3490073))) (node (node (lf 1261038684137005076) (lf 7379481348182792060968) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1548473) (lf 945833992576417804) (lf 1548473) (lf 1548473)) (node (lf 1908841) (lf 1126035154961088532) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 1126035154961088562) (lf 3342661) (lf 3342661))) (node (node (lf 3691372583) (lf 8855419042361449857082) (lf 3691372583) (lf 3691372583)) (node (lf 114912858300559) (lf 135247849472012) (lf 114912858300559) (lf 114912858300559)) (node (lf 9445818464106941382832) (lf 1044919783730774042) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3342709)) (node (node (lf 11879653521) (lf 4697890836) (lf 11879653521) (lf 11879653521)) (node (lf 16577716439) (lf 747675606287958030) (lf 16577716439) (lf 16577716439)) (node (lf 1144052310303523002) (lf 1126015363751493668) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 9372026932528314974224))) (node (node (node (lf 42333143965709) (lf 8855274910680699322396) (lf 42333143965709) (lf 42333143965709)) (node (lf 8389107741) (lf 8657600562) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 945847186716147732) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 1107996566926999594) (lf 3490079) (lf 3490079))) (node (node (lf 102815008792731) (lf 6862999537914772619308) (lf 102815008792731) (lf 102815008792731)) (node (lf 5302198343) (lf 135247849226252) (lf 5302198343) (lf 5302198343)) (node (lf 1117024664621449384) (lf 747682205236772890) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3539277) (lf 1126035154961088580) (lf 3539277) (lf 3539277))) (node (node (lf 11879653543) (lf 9150539935839179931724) (lf 11879653543) (lf 11879653543)) (node (lf 5436416017) (lf 945866977925742604) (lf 5436416017) (lf 5436416017)) (node (lf 66528440148023) (lf 1071947978161569828) (lf 66528440148023) (lf 66528440148023)) (lf 3309947)) (node (node (lf 12617973941) (lf 909815645750247450) (lf 12617973941) (lf 12617973941)) (node (lf 14564384921) (lf 1107963581577904142) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711701987074490430) (lf 1107976775717437478) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 6641539518842936737816))) (node (node (node (lf 113811198713999) (lf 6420241643651337650206) (lf 113811198713999) (lf 113811198713999)) (node (lf 8523341879) (lf 141302814277702) (lf 8523341879) (lf 8523341879)) (node (lf 778329) (lf 111055640870932) (lf 778329) (lf 778329)) (node (lf 3309867) (lf 1126035154961088554) (lf 3309867) (lf 3309867))) (node (node (lf 85837127663781805736230924) (lf 8855364991469339918380) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 50033081294923) (lf 111055640756236) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980418733) (lf 1125984577425588250) (lf 16980418733) (lf 16980418733)) (node (lf 3318163) (lf 1108016358136594502) (lf 3318163) (lf 3318163))) (node (node (lf 24741897609229) (lf 91268122460172) (lf 24741897609229) (lf 24741897609229)) (node (lf 185823505596499) (lf 78067741655054) (lf 185823505596499) (lf 185823505596499)) (node (lf 1144050661371822262) (lf 111055640870948) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 6198790635077291409424)) (node (node (lf 135802505322663) (lf 10804936740) (lf 135802505322663) (lf 135802505322663)) (node (lf 67626072694859) (lf 78073110757390) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105597) (lf 1107976775717650470) (lf 2105597) (lf 2105597)) (lf 7600833261072361553944))) (node (node (node (lf 46731190542357) (lf 8043618172535514284062) (lf 46731190542357) (lf 46731190542357)) (node (lf 516145) (lf 1157555961688080488) (lf 516145) (lf 516145)) (node (lf 2105567) (lf 135247849635860) (lf 2105567) (lf 2105567)) (node (lf 3506491) (lf 1071967769371164722) (lf 3506491) (lf 3506491))) (node (node (lf 1318945) (lf 8043618185729653817398) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 1125991174495322124) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538449985582) (lf 1125984577425801242) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3260777) (lf 9224480033421971603530) (lf 3260777) (lf 3260777))) (node (node (lf 1071961176731410598) (lf 88520215658510) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 102762089264516544363790356) (lf 8559982882616152113166) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69827377979451) (lf 115454224416804) (lf 69827377979451) (lf 69827377979451)) (lf 6641539514444890226704)) (node (node (lf 16711622837) (lf 141298384584742) (lf 16711622837) (lf 16711622837)) (node (lf 8191345281055680184474) (lf 9224317870850037137422) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293453) (lf 1044926380800540710) (lf 3293453) (lf 3293453)) (lf 6198817663272125448220)))) (node (node (node (node (lf 1253521) (lf 9297933718055750565916) (lf 1253521) (lf 1253521)) (node (lf 1126004373065261210) (lf 115454224187425) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832804045) (lf 4697915412) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 137447141310506) (lf 3277083) (lf 3277083))) (node (node (lf 10330573028833030774804) (lf 8043618178033072422952) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1515697) (lf 1125977980355592204) (lf 1515697) (lf 1515697)) (node (lf 66527500509225) (lf 84666959036442) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457353) (lf 130849266253892) (lf 3457353) (lf 3457353))) (node (node (lf 11678318759) (lf 7896134315027861192776) (lf 11678318759) (lf 11678318759)) (node (lf 1071978771065200842) (lf 127550328700940) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 137455464243410) (lf 9076870025646728658970) (lf 137455464243410) (lf 137455464243410)) (lf 3309943)) (node (node (lf 1378133375436881971) (lf 115454224113684) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5973401673) (lf 7453232281387094294542) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025498824769596) (lf 130849669234724) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 6420169582758764707864))) (node (node (node (lf 1207006483456327693) (lf 7822338307344378200092) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12685058221) (lf 17247928370) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 1125991174495322132) (lf 8523603999) (lf 8523603999)) (node (lf 3227941) (lf 115456506216490) (lf 3227941) (lf 3227941))) (node (node (lf 981886983952629915) (lf 7822230229749414133804) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1646665) (lf 84665750994956) (lf 1646665) (lf 1646665)) (node (lf 7449960523) (lf 8781397861293667696666) (lf 7449960523) (lf 7449960523)) (node (lf 3195219) (lf 111058459639878) (lf 3195219) (lf 3195219))) (node (node (lf 15637749927) (lf 9372081013107238862932) (lf 15637749927) (lf 15637749927)) (node (lf 16174948559) (lf 1107996566926999564) (lf 16174948559) (lf 16174948559)) (node (lf 1684412239320891446) (lf 3355787300) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3441021)) (node (node (lf 1540277) (lf 945840592800858138) (lf 1540277) (lf 1540277)) (node (lf 16711885001) (lf 909805195020877838) (lf 16711885001) (lf 16711885001)) (node (lf 140204310388927) (lf 909818389160411174) (lf 140204310388927) (lf 140204310388927)) (lf 7600770210677578252312))) (node (node (node (lf 113261375783055) (lf 7600833264370896437278) (lf 113261375783055) (lf 113261375783055)) (node (lf 96114251522628260181950494) (lf 17247928390) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 761945) (lf 7785037844) (lf 761945) (lf 761945)) (node (lf 3506477) (lf 130849266237490) (lf 3506477) (lf 3506477))) (node (node (lf 990895282853224602) (lf 7600959373956556062766) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1486237360290627659) (lf 7784923148) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 131956697825452) (lf 945840589646479386) (lf 131956697825452) (lf 131956697825452)) (node (lf 3473761) (lf 1126035154961088582) (lf 3473761) (lf 3473761))) (node (node (lf 12617908397) (lf 10805084172) (lf 12617908397) (lf 12617908397)) (node (lf 119861130461395) (lf 78069889138702) (lf 119861130461395) (lf 119861130461395)) (node (lf 66528440393833) (lf 7785037860) (lf 66528440393833) (lf 66528440393833)) (lf 6862873421732043227152)) (node (node (lf 3825655849) (lf 4697915425) (lf 3825655849) (lf 3825655849)) (node (lf 104576584825608357357961290) (lf 945833992576876558) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3252619) (lf 91267250307110) (lf 3252619) (lf 3252619)) (lf 6862972505321892069400))) (node (node (node (lf 1243039680132481045) (lf 9371783745845017919518) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 499745) (lf 141303217029230) (lf 499745) (lf 499745)) (node (lf 2105565) (lf 1107996566926999572) (lf 2105565) (lf 2105565)) (node (lf 3375425) (lf 1044950569250865202) (lf 3375425) (lf 3375425))) (node (node (lf 270353) (lf 9371900852629469298742) (lf 270353) (lf 270353)) (node (lf 14027432139) (lf 111055640805388) (lf 14027432139) (lf 14027432139)) (node (lf 140203773255855) (lf 1071941381092065306) (lf 140203773255855) (lf 140203773255855)) (node (lf 3211631) (lf 9224480037820018114642) (lf 3211631) (lf 3211631))) (node (node (lf 7583703087) (lf 909805198712061966) (lf 7583703087) (lf 7583703087)) (node (lf 120960776315090) (lf 9224065669270903930894) (lf 120960776315090) (lf 120960776315090)) (node (lf 69827243499579) (lf 135247849635876) (lf 69827243499579) (lf 69827243499579)) (lf 7822131135164449013776)) (node (node (lf 1531963) (lf 91268122722342) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 1107963581578510350) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440913) (lf 1125991174495961126) (lf 3440913) (lf 3440913)) (lf 6715326497336932417564)))) (node (node (node (node (lf 1646745) (lf 8043591149838238384156) (lf 1646745) (lf 1646745)) (node (lf 4094124085) (lf 141303216980010) (lf 4094124085) (lf 4094124085)) (node (lf 14832738461) (lf 7784923156) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 130849266253866) (lf 3440925) (lf 3440925))) (node (node (lf 32437673631771) (lf 9150539916047970631720) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105521) (lf 2818736140) (lf 2105521) (lf 2105521)) (node (lf 1621361843598065704) (lf 1044919782924910618) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3244363) (lf 1071967769371164740) (lf 3244363) (lf 3244363))) (node (node (lf 26940786663461) (lf 8855392028460266979400) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465229) (lf 137447141310476) (lf 5436465229) (lf 5436465229)) (node (lf 68727329169461) (lf 9224480007033692536858) (lf 68727329169461) (lf 68727329169461)) (lf 3449251)) (node (node (lf 33538661834789) (lf 88521021095962) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120901717) (lf 78068681359374) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606779068) (lf 91262820892710) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 7600761203478323494936))) (node (node (node (lf 2080514063) (lf 8855419025868775440412) (lf 2080514063) (lf 2080514063)) (node (lf 16980091053) (lf 7785185313) (lf 16980091053) (lf 16980091053)) (node (lf 14967070879) (lf 111055640805396) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 127551134302250) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 9150395803058917769260) (lf 15944730714125) (lf 15944730714125)) (node (lf 57730333745221) (lf 1071941381091704844) (lf 57730333745221) (lf 57730333745221)) (node (lf 7181262891) (lf 84665751126042) (lf 7181262891) (lf 7181262891)) (node (lf 3342675) (lf 1071972167417741382) (lf 3342675) (lf 3342675))) (node (node (lf 58827831877675) (lf 9372081032898448162936) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027432081) (lf 115456506216460) (lf 14027432081) (lf 14027432081)) (node (lf 136905775538359) (lf 115454224187428) (lf 136905775538359) (lf 136905775538359)) (lf 3359103)) (node (node (lf 34638307680295) (lf 88521021751322) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794139) (lf 78073110609934) (lf 1794139) (lf 1794139)) (node (lf 9445881521099197104318) (lf 91267250143270) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 8855148807692109463576))) (node (node (node (lf 10035244966473436872716) (lf 6862999530218191224862) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12819292335) (lf 1044946171204288545) (lf 12819292335) (lf 12819292335)) (node (lf 1056857) (lf 130849266237460) (lf 1056857) (lf 1056857)) (node (lf 3227955) (lf 111055641034802) (lf 3227955) (lf 3227955))) (node (node (lf 52228882915343) (lf 9150666020136072118318) (lf 52228882915343) (lf 52228882915343)) (node (lf 120410416455883) (lf 91262820859916) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574827) (lf 1107970178647736346) (lf 69826572574827) (lf 69826572574827)) (node (lf 3162467) (lf 8781695125257353756746) (lf 3162467) (lf 3162467))) (node (node (lf 61027123585067) (lf 10805100556) (lf 61027123585067) (lf 61027123585067)) (node (lf 1744981) (lf 78073110364174) (lf 1744981) (lf 1744981)) (node (lf 136905775456473) (lf 111055641018404) (lf 136905775456473) (lf 136905775456473)) (lf 8043465042451602014224)) (node (node (lf 8120639541) (lf 115454224138273) (lf 8120639541) (lf 8120639541)) (node (lf 121510733373595) (lf 1107963581578133518) (lf 121510733373595) (lf 121510733373595)) (node (lf 3482023) (lf 8781559997477323096102) (lf 3482023) (lf 3482023)) (lf 6862999526919656341528))) (node (node (node (lf 14429905049) (lf 8043708244528061857822) (lf 14429905049) (lf 14429905049)) (node (lf 401441) (lf 693632409685573644) (lf 401441) (lf 401441)) (node (lf 1777825) (lf 1108000964973576212) (lf 1777825) (lf 1777825)) (node (lf 3506497) (lf 1126015363751493682) (lf 3506497) (lf 3506497))) (node (node (lf 1319057) (lf 8043681238323460374586) (lf 1319057) (lf 1319057)) (node (lf 44535523139655) (lf 7784972300) (lf 44535523139655) (lf 44535523139655)) (node (lf 139654017433774) (lf 7748542322750639390746) (lf 139654017433774) (lf 139654017433774)) (lf 3441009)) (node (node (lf 3288670225) (lf 78073983565838) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003847) (lf 78069889269774) (lf 65426781003847) (lf 65426781003847)) (node (lf 13946306040904549089338) (lf 1071967769371164708) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 6641602564839673528336)) (node (node (lf 34638576050203) (lf 1157555957258895398) (lf 34638576050203) (lf 34638576050203)) (node (lf 8389369947) (lf 84665214124052) (lf 8389369947) (lf 8389369947)) (node (lf 3178773) (lf 115454224252970) (lf 3178773) (lf 3178773)) (lf 7600770212876601507868)))) (node (node (node (node (lf 13490266257) (lf 7527109337371195686940) (lf 13490266257) (lf 13490266257)) (node (lf 4094074909) (lf 137449758998570) (lf 4094074909) (lf 4094074909)) (node (lf 6376087631) (lf 91262820859924) (lf 6376087631) (lf 6376087631)) (node (lf 3359007) (lf 945866977925742634) (lf 3359007) (lf 3359007))) (node (node (lf 1270046982769180699) (lf 7600842279266732589100) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 178125984563269) (lf 111055640625164) (lf 178125984563269) (lf 178125984563269)) (node (lf 136905372803241) (lf 1125984577425539098) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375437) (lf 115456506216516) (lf 3375437) (lf 3375437))) (node (node (lf 57728185999397) (lf 9298276015816687157320) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436448841) (lf 130849266253836) (lf 5436448841) (lf 5436448841)) (node (lf 1675407238955171892) (lf 91264163037220) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3187075)) (node (node (lf 64324987412517) (lf 88521021210650) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901657) (lf 945833992576647182) (lf 8120901657) (lf 8120901657)) (node (lf 69827243663455) (lf 945847186716180518) (lf 69827243663455) (lf 69827243663455)) (lf 9297861658262689251352))) (node (node (node (lf 43433863553039) (lf 9372026939125384740892) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228341791) (lf 111061479538758) (lf 4228341791) (lf 4228341791)) (node (lf 17114587343) (lf 135247849406484) (lf 17114587343) (lf 17114587343)) (node (lf 3162411) (lf 1108016358136594474) (lf 3162411) (lf 3162411))) (node (node (lf 51129237069837) (lf 8855274919476792344620) (lf 51129237069837) (lf 51129237069837)) (node (lf 12101532535098593321028) (lf 91262015537164) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16980517069) (lf 1044919782924959770) (lf 16980517069) (lf 16980517069)) (node (lf 3424599) (lf 1071984262045827142) (lf 3424599) (lf 3424599))) (node (node (lf 1342130966965370923) (lf 137449759055994) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1728595) (lf 1126027458379579404) (lf 1728595) (lf 1728595)) (node (lf 140204310421719) (lf 135247849406500) (lf 140204310421719) (lf 140204310421719)) (lf 3506559)) (node (node (lf 12416639143) (lf 91268122460196) (lf 12416639143) (lf 12416639143)) (node (lf 67626341195859) (lf 909805195021025294) (lf 67626341195859) (lf 67626341195859)) (node (lf 1056893) (lf 909818389160558630) (lf 1056893) (lf 1056893)) (lf 6862945483724127797272))) (node (node (node (lf 10035389090458612408332) (lf 7379535385880762466334) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 17114325167) (lf 1107996567665557578) (lf 17114325167) (lf 17114325167)) (node (lf 106390194915959185433296928) (lf 111055641034772) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359031) (lf 7785201714) (lf 3359031) (lf 3359031))) (node (node (lf 10551960982613844549646) (lf 9371783757939645825076) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 14631420107) (lf 945847186716147724) (lf 14631420107) (lf 14631420107)) (node (lf 62129856700463) (lf 945840589646626842) (lf 62129856700463) (lf 62129856700463)) (node (lf 3309923) (lf 9076870052035007725642) (lf 3309923) (lf 3309923))) (node (node (lf 105015105872015) (lf 141302814277644) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135158293) (lf 693632411296284686) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058409375531192) (lf 7785185316) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 8043483056850111528976)) (node (node (lf 12416639145) (lf 17247928356) (lf 12416639145) (lf 12416639145)) (node (lf 120410684874907) (lf 909805197839646734) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424519) (lf 8560235097389424853030) (lf 3424519) (lf 3424519)) (lf 7896044216647034552344))) (node (node (node (lf 14362787992) (lf 9298140884738121613342) (lf 14362787992) (lf 14362787992)) (node (lf 1564857) (lf 78068681129996) (lf 1564857) (lf 1564857)) (node (lf 2900074) (lf 130849669234708) (lf 2900074) (lf 2900074)) (node (lf 3195205) (lf 130849669234738) (lf 3195205) (lf 3195205))) (node (node (lf 160532187676709) (lf 8043699252721969889338) (lf 160532187676709) (lf 160532187676709)) (node (lf 61028197556239) (lf 115454224252940) (lf 61028197556239) (lf 61028197556239)) (node (lf 111225898279995991730552880) (lf 8560235090792355086362) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3539313)) (node (node (lf 11879702697) (lf 91270269943828) (lf 11879702697) (lf 11879702697)) (node (lf 14564384979) (lf 1044913185855143950) (lf 14564384979) (lf 14564384979)) (node (lf 1144052860663513306) (lf 1044950569250865188) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 7600959357463881646096)) (node (node (lf 67623924949019) (lf 17247387690) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241820701) (lf 945840589646282772) (lf 6241820701) (lf 6241820701)) (node (lf 3375385) (lf 135247849472042) (lf 3375385) (lf 3375385)) (lf 9297870667660967264284))))) (node (node (node (node (node (lf 581647) (lf 6862963500321660567580) (lf 581647) (lf 581647)) (node (lf 138001528610971) (lf 8657616938) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832853197) (lf 2818867220) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 130849266237482) (lf 3522841) (lf 3522841))) (node (node (lf 1261056276323049492) (lf 8855220874082240544808) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 1548465) (lf 1044913185854963724) (lf 1548465) (lf 1548465)) (node (lf 66528037642313) (lf 747682203089272858) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 111055641034820) (lf 3211591) (lf 3211591))) (node (node (lf 1324087980348211239) (lf 9150566947541339553850) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 131406606491851) (lf 137447141163020) (lf 131406606491851) (lf 131406606491851)) (node (lf 16846348531) (lf 9076843004048964386842) (lf 16846348531) (lf 16846348531)) (lf 3211639)) (node (node (lf 16174686377) (lf 10805100564) (lf 16174686377) (lf 16174686377)) (node (lf 1108007568621101266) (lf 747675606824828942) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2072701) (lf 1071984262045827108) (lf 2072701) (lf 2072701)) (lf 5829873772398985314328))) (node (node (node (lf 42334217707533) (lf 9150422815860589019164) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685107373) (lf 17247535154) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 1044926379994693652) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 1126010965704917034) (lf 3522847) (lf 3522847))) (node (node (lf 120407194837147) (lf 7379508371979579588652) (lf 120407194837147) (lf 120407194837147)) (node (lf 5839069255) (lf 137447140917260) (lf 5839069255) (lf 5839069255)) (node (lf 1080992018976014504) (lf 7453232287984164061210) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3359055) (lf 945866977925742662) (lf 3359055) (lf 3359055))) (node (node (lf 128104984289447) (lf 9150548947436481200212) (lf 128104984289447) (lf 128104984289447)) (node (lf 7583965201) (lf 1044946171204288524) (lf 7583965201) (lf 7583965201)) (node (lf 69826975031351) (lf 91267250044964) (lf 69826975031351) (lf 69826975031351)) (lf 3375485)) (node (node (lf 12617973941) (lf 909811795781828634) (lf 12617973941) (lf 12617973941)) (node (lf 14564368585) (lf 1125977980355821582) (lf 14564368585) (lf 14564368585)) (node (lf 140204578889967) (lf 1125991174495354918) (lf 140204578889967) (lf 140204578889967)) (lf 6862900447727854010392))) (node (node (node (lf 113811198828687) (lf 6641602572536254922782) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228243487) (lf 141303216980038) (lf 4228243487) (lf 4228243487)) (node (lf 778321) (lf 115454224252948) (lf 778321) (lf 778321)) (node (lf 3326251) (lf 4698177586) (lf 3326251) (lf 3326251))) (node (node (lf 121508719730843) (lf 9371873825534146887724) (lf 121508719730843) (lf 121508719730843)) (node (lf 58829174317131) (lf 115454224138252) (lf 58829174317131) (lf 58829174317131)) (node (lf 16980222125) (lf 84666959151130) (lf 16980222125) (lf 16980222125)) (node (lf 3375457) (lf 1126030756914511942) (lf 3375457) (lf 3375457))) (node (node (lf 33538124898317) (lf 10804871180) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410953392339) (lf 747675606019375118) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117028513516011702) (lf 115454224252964) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 6346364587667236257808)) (node (node (lf 16577454263) (lf 4563697697) (lf 16577454263) (lf 16577454263)) (node (lf 50033349713947) (lf 1107963581578117134) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105593) (lf 1125991174495567910) (lf 2105593) (lf 2105593)) (lf 7822194189957278826520))) (node (node (node (lf 46732801187861) (lf 8855274911780210950174) (lf 46732801187861) (lf 46732801187861)) (node (lf 516129) (lf 141302814376040) (lf 516129) (lf 516129)) (node (lf 1826977) (lf 137447141326868) (lf 1826977) (lf 1826977)) (node (lf 3522875) (lf 111058459639858) (lf 3522875) (lf 3522875))) (node (node (lf 270367) (lf 7822320307239519846454) (lf 270367) (lf 270367)) (node (lf 12249052440094493458500) (lf 3355787276) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 140203907735759) (lf 909811792090808346) (lf 140203907735759) (lf 140203907735759)) (node (lf 3309929) (lf 1044950570056351826) (lf 3309929) (lf 3309929))) (node (node (lf 1071961176731410574) (lf 88520215789582) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 102762974726248130400632852) (lf 8781343811501069385742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727732002875) (lf 127550328717348) (lf 68727732002875) (lf 68727732002875)) (lf 6862900443329807499280)) (node (node (lf 12416524441) (lf 91270270042150) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 1044913186661007374) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 9224416963235979001894) (lf 3326221) (lf 3326221)) (lf 6346391615862070296604)))) (node (node (node (node (lf 1384593) (lf 6862972507520915324956) (lf 1384593) (lf 1384593)) (node (lf 137451571470490) (lf 141301337702442) (lf 137451571470490) (lf 137451571470490)) (node (lf 16980353237) (lf 111055640756244) (lf 16980353237) (lf 16980353237)) (node (lf 3293467) (lf 111055641034794) (lf 3293467) (lf 3293467))) (node (node (lf 1515673) (lf 7822320299542938452008) (lf 1515673) (lf 1515673)) (node (lf 1515681) (lf 84664140333068) (lf 1515681) (lf 1515681)) (node (lf 1621361844068098120) (lf 84667093254170) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3490121) (lf 7785201732) (lf 3490121) (lf 3490121))) (node (node (lf 12215189671) (lf 8855365006862502707272) (lf 12215189671) (lf 12215189671)) (node (lf 8781650092566125297806) (lf 130849266237452) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867093) (lf 9224443978236673507354) (lf 68727597867093) (lf 68727597867093)) (lf 3375481)) (node (node (lf 168228903354419) (lf 7784898580) (lf 168228903354419) (lf 168228903354419)) (node (lf 8120901719) (lf 7748380186566983991310) (lf 8120901719) (lf 8120901719)) (node (lf 16980598973) (lf 1108016358136594468) (lf 16980598973) (lf 16980598973)) (lf 6641530511643681980440))) (node (node (node (lf 1207006484530069517) (lf 8043699236229295472668) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12685058205) (lf 137449758998578) (lf 12685058205) (lf 12685058205)) (node (lf 14967070935) (lf 3355787284) (lf 14967070935) (lf 14967070935)) (node (lf 3260709) (lf 1108000964973576234) (lf 3260709) (lf 3260709))) (node (node (lf 119859250954395) (lf 7896017206044386557996) (lf 119859250954395) (lf 119859250954395)) (node (lf 48933166964805) (lf 84667093172236) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960491) (lf 747682208323780634) (lf 7449960491) (lf 7449960491)) (node (lf 3227987) (lf 1107996566926999622) (lf 3227987) (lf 3227987))) (node (node (lf 15637881001) (lf 9372026971011221946454) (lf 15637881001) (lf 15637881001)) (node (lf 14027448465) (lf 1126010965704917004) (lf 14027448465) (lf 14027448465)) (node (lf 1684415537855774774) (lf 4563746852) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3473789)) (node (node (lf 12617973941) (lf 1157540563290570778) (lf 12617973941) (lf 12617973941)) (node (lf 14564270233) (lf 945833992576712718) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099734106334) (lf 945847186716246054) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 7822131139562495524888))) (node (node (node (lf 113261375897743) (lf 8043555122140730982430) (lf 113261375897743) (lf 113261375897743)) (node (lf 12819325111) (lf 141303753916486) (lf 12819325111) (lf 12819325111)) (node (lf 761937) (lf 137447141163028) (lf 761937) (lf 761937)) (node (lf 3522861) (lf 7785185330) (lf 3522861) (lf 3522861))) (node (node (lf 120958896832669) (lf 8855337970971087274030) (lf 120958896832669) (lf 120958896832669)) (node (lf 1486246156383649867) (lf 135247849357324) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 138554572898476) (lf 1044919782925025306) (lf 138554572898476) (lf 138554572898476)) (node (lf 3490145) (lf 8781596046065551425610) (lf 3490145) (lf 3490145))) (node (node (lf 1433647) (lf 8657600524) (lf 1433647) (lf 1433647)) (node (lf 133055269994707) (lf 78070023356430) (lf 133055269994707) (lf 133055269994707)) (node (lf 66528306077753) (lf 135247849472036) (lf 66528306077753) (lf 66528306077753)) (lf 7379382255796850196496)) (node (node (lf 3825655833) (lf 10805100580) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357961242) (lf 1044913185855422478) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 1125991174495584294) (lf 3350935) (lf 3350935)) (lf 7379481339386699038744))) (node (node (node (lf 1243039680132513813) (lf 8043681222930297585694) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 466993) (lf 1157560360137310318) (lf 466993) (lf 466993)) (node (lf 1810593) (lf 1126010965704917012) (lf 1810593) (lf 1810593)) (node (lf 3408193) (lf 1071972167417741362) (lf 3408193) (lf 3408193))) (node (node (lf 1319071) (lf 9372026953419035902006) (lf 1319071) (lf 1319071)) (node (lf 14832738507) (lf 115454224187404) (lf 14832738507) (lf 14832738507)) (node (lf 139654084813006) (lf 84670180540442) (lf 139654084813006) (lf 139654084813006)) (node (lf 3244399) (lf 9224444021117626990696) (lf 3244399) (lf 3244399))) (node (node (lf 3288703017) (lf 1157540562485264398) (lf 3288703017) (lf 3288703017)) (node (lf 14765719765) (lf 747675606019506190) (lf 14765719765) (lf 14765719765)) (node (lf 13946306041455445884986) (lf 137447141326884) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 7895918111459421437968)) (node (node (lf 33539064487963) (lf 141298384814118) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810525) (lf 1125977980356427790) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 4563812394) (lf 3457297) (lf 3457297)) (lf 6862900449926877265948)))) (node (node (node (node (lf 1646761) (lf 6863008536317934354460) (lf 1646761) (lf 1646761)) (node (lf 4094124077) (lf 10805477418) (lf 4094124077) (lf 4094124077)) (node (lf 16980353181) (lf 135247849357332) (lf 16980353181) (lf 16980353181)) (node (lf 3473693) (lf 7785201706) (lf 3473693) (lf 3473693))) (node (node (lf 50029859676187) (lf 9372026945722454507560) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105505) (lf 3355607052) (lf 2105505) (lf 2105505)) (node (lf 136905372803301) (lf 1071941381091786778) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260747) (lf 111058459639876) (lf 3260747) (lf 3260747))) (node (node (lf 31338833174565) (lf 9150539933640156676168) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436465225) (lf 111055641034764) (lf 5436465225) (lf 5436465225)) (node (lf 1675407239156768852) (lf 91262283989028) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3473785)) (node (node (lf 33538661834773) (lf 747682203089248282) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973385241) (lf 78069889318926) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 91264028852262) (lf 2089087) (lf 2089087)) (lf 7895909108658213191704))) (node (node (node (lf 5301739535) (lf 9150566931048665137180) (lf 5301739535) (lf 5301739535)) (node (lf 16980091037) (lf 17247928388) (lf 16980091037) (lf 16980091037)) (node (lf 14967038159) (lf 115454224187412) (lf 14967038159) (lf 14967038159)) (node (lf 3408169) (lf 1108013059601661994) (lf 3408169) (lf 3408169))) (node (node (lf 33537051025429) (lf 9371756731943835041836) (lf 33537051025429) (lf 33537051025429)) (node (lf 99135754527527676485877828) (lf 84670180179980) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13355992209000575352874) (lf 84666959085594) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3424597) (lf 115456506216518) (lf 3424597) (lf 3424597))) (node (node (lf 1342104577880981547) (lf 10805583884) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 16174948553) (lf 1108000964973576204) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672215) (lf 127550328487972) (lf 140204444672215) (lf 140204444672215)) (lf 3383707)) (node (node (lf 65425170161715) (lf 1107974029354909722) (lf 65425170161715) (lf 65425170161715)) (node (lf 51133398278219) (lf 1107963581577969678) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445881518900173848766) (lf 1107976775717503014) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 9150296712871999160344))) (node (node (node (lf 10035389081661512728588) (lf 8043591150937750011934) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12819292319) (lf 1044946172882255946) (lf 12819292319) (lf 12819292319)) (node (lf 729121) (lf 7785185300) (lf 729121) (lf 729121)) (node (lf 3277107) (lf 115454224416818) (lf 3277107) (lf 3277107))) (node (node (lf 52231030431771) (lf 9371765743541136310324) (lf 52231030431771) (lf 52231030431771)) (node (lf 119860593524939) (lf 91264028819468) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129856929871) (lf 1125984577425653786) (lf 62129856929871) (lf 62129856929871)) (node (lf 3195235) (lf 1044946172009840714) (lf 3195235) (lf 3195235))) (node (node (lf 61026049810447) (lf 8657616908) (lf 61026049810447) (lf 61026049810447)) (node (lf 48933972369477) (lf 1125977980355641358) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410315186360) (lf 115454224400420) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 9297843639466133225488)) (node (node (lf 3825541145) (lf 141302814277668) (lf 3825541145) (lf 3825541145)) (node (lf 122610245066955) (lf 1125977980356050958) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 909818391979180070) (lf 3514795) (lf 3514795)) (lf 7379508360984463310872))) (node (node (node (lf 14429905055) (lf 8043744273325080887326) (lf 14429905055) (lf 14429905055)) (node (lf 1056817) (lf 78067741605900) (lf 1056817) (lf 1056817)) (node (lf 2105553) (lf 1126015363751493652) (lf 2105553) (lf 2105553)) (node (lf 3522881) (lf 1071984262045827122) (lf 3522881) (lf 3522881))) (node (node (lf 29140078370853) (lf 9298059835337991585850) (lf 29140078370853) (lf 29140078370853)) (node (lf 52232104534087) (lf 4563812364) (lf 52232104534087) (lf 52232104534087)) (node (lf 1974385) (lf 8560199061995336056858) (lf 1974385) (lf 1974385)) (lf 3457393)) (node (node (lf 7583703081) (lf 141296774578190) (lf 7583703081) (lf 7583703081)) (node (lf 12617996333166656897094) (lf 78070023487502) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 140204713140467) (lf 111058459639844) (lf 140204713140467) (lf 140204713140467)) (lf 8043555114444149587984)) (node (node (lf 67624193450011) (lf 91270270582822) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241869853) (lf 84665750994964) (lf 6241869853) (lf 6241869853)) (node (lf 3277077) (lf 127550328553514) (lf 3277077) (lf 3277077)) (lf 8043492070646436053020)))) (node (node (node (node (lf 13490266265) (lf 7600896313666168111132) (lf 13490266265) (lf 13490266265)) (node (lf 8389107765) (lf 141304022384682) (lf 8389107765) (lf 8389107765)) (node (lf 8523604059) (lf 91264028819476) (lf 8523604059) (lf 8523604059)) (node (lf 3408159) (lf 1044946171204288554) (lf 3408159) (lf 3408159))) (node (node (lf 1270064574955225115) (lf 8855220876281263800364) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 178126521434181) (lf 115454224007180) (lf 178126521434181) (lf 178126521434181)) (node (lf 132506789159081) (lf 747682203357724698) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391821) (lf 127551134302276) (lf 3391821) (lf 3391821))) (node (node (lf 10920724719606218145828) (lf 9372062992111659581512) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7583965261) (lf 7785201676) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 909818389160312868) (lf 2023543) (lf 2023543)) (lf 3219847)) (node (node (lf 64324987412501) (lf 88521021358106) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564384981) (lf 1044913185855193102) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634747998) (lf 1044926379994726438) (lf 115457138711704186634747998) (lf 115457138711704186634747998)) (lf 6198817661073102192664))) (node (node (node (lf 43433863667727) (lf 9372080982320913285148) (lf 43433863667727) (lf 43433863667727)) (node (lf 8523341883) (lf 111059332055110) (lf 8523341883) (lf 8523341883)) (node (lf 14966972575) (lf 137447141097492) (lf 14966972575) (lf 14966972575)) (node (lf 3195179) (lf 1126030756914511914) (lf 3195179) (lf 3195179))) (node (node (lf 85835946946058649289785356) (lf 8043681230626878980140) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15638143177) (lf 2818867212) (lf 15638143177) (lf 15638143177)) (node (lf 16980517037) (lf 1071941381091835930) (lf 16980517037) (lf 16980517037)) (node (lf 3359067) (lf 127551134302278) (lf 3359067) (lf 3359067))) (node (node (lf 1417261) (lf 8657207308) (lf 1417261) (lf 1417261)) (node (lf 50033618231379) (lf 130849669234700) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204310421687) (lf 137447141097508) (lf 140204310421687) (lf 140204310421687)) (lf 3539327)) (node (node (lf 135802102669479) (lf 2818867233) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626341195851) (lf 945833992576860174) (lf 67626341195851) (lf 67626341195851)) (node (lf 1056889) (lf 945847186716393510) (lf 1056889) (lf 1056889)) (lf 6641602569237720039448))) (node (node (node (lf 11879456911) (lf 7527109338470707314718) (lf 11879456911) (lf 11879456911)) (node (lf 17114325151) (lf 1157552661676752978) (lf 17114325151) (lf 17114325151)) (node (lf 1827037) (lf 115454224416788) (lf 1827037) (lf 1827037)) (node (lf 3424567) (lf 137447141326898) (lf 3424567) (lf 3424567))) (node (node (lf 10671579279) (lf 7896161325630509187124) (lf 10671579279) (lf 10671579279)) (node (lf 1679437) (lf 1044926379994693644) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 1071941381092048922) (lf 69826438324303) (lf 69826438324303)) (node (lf 3342691) (lf 9224444004624952574026) (lf 3342691) (lf 3342691))) (node (node (lf 131404458746023) (lf 141303216979980) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610181) (lf 693632412504244238) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056315) (lf 135247849619492) (lf 2056315) (lf 2056315)) (lf 6198817656675055681552)) (node (node (lf 12416639129) (lf 137447141048353) (lf 12416639129) (lf 12416639129)) (node (lf 138003407855771) (lf 9224281842053018107918) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178765) (lf 8781596026274342125606) (lf 3178765) (lf 3178765)) (lf 8043618169236979400728))) (node (node (node (lf 117659959279768) (lf 9371927861033094037534) (lf 117659959279768) (lf 117659959279768)) (node (lf 1564849) (lf 78069889089548) (lf 1564849) (lf 1564849)) (node (lf 1990885) (lf 1108016358136594452) (lf 1990885) (lf 1990885)) (node (lf 3227973) (lf 1108016358136594482) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 8043708259921224646714) (lf 1368103) (lf 1368103)) (node (lf 61029271330887) (lf 127550328553484) (lf 61029271330887) (lf 61029271330887)) (node (lf 13577380161131920359472) (lf 8781596019677272358938) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3178869)) (node (node (lf 11879702673) (lf 141298384551956) (lf 11879702673) (lf 11879702673)) (node (lf 16577667287) (lf 78073110495246) (lf 16577667287) (lf 16577667287)) (node (lf 1144052860663513274) (lf 1071972167417741348) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 7896107262643771342864)) (node (node (lf 67623924883483) (lf 4563746849) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389369933) (lf 1071941381091704852) (lf 8389369933) (lf 8389369933)) (node (lf 3408153) (lf 137447141163050) (lf 3408153) (lf 3408153)) (lf 9371657643955939688476))))) (node (node (node (node (node (lf 581671) (lf 7527046286976412385308) (lf 581671) (lf 581671)) (node (lf 104466222637210) (lf 17247551530) (lf 104466222637210) (lf 104466222637210)) (node (lf 16980353243) (lf 3355738132) (lf 16980353243) (lf 16980353243)) (node (lf 3162395) (lf 7785185322) (lf 3162395) (lf 3162395))) (node (node (lf 10330573028833030774804) (lf 9150368779262130241576) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1548449) (lf 1071934784021839884) (lf 1548449) (lf 1548449)) (node (lf 66528037642281) (lf 84665214205978) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293511) (lf 115454224416836) (lf 3293511) (lf 3293511))) (node (node (lf 100617059377319) (lf 9298140900131284402234) (lf 100617059377319) (lf 100617059377319)) (node (lf 122609439694991) (lf 4698177548) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577880275) (lf 9224416956638909235226) (lf 16577880275) (lf 16577880275)) (lf 3252619)) (node (node (lf 16174686353) (lf 8657616916) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 747675608032788494) (lf 1777753) (lf 1777753)) (node (lf 68727732084829) (lf 127551134302244) (lf 68727732084829) (lf 68727732084829)) (lf 6198808653873847435288))) (node (node (node (lf 42334217805837) (lf 9297996768450533867548) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685107357) (lf 10805100594) (lf 12685107357) (lf 12685107357)) (node (lf 8523604047) (lf 1071947978161569812) (lf 8523604047) (lf 8523604047)) (node (lf 3178789) (lf 1044950569250865194) (lf 3178789) (lf 3178789))) (node (node (lf 102265185861787) (lf 7527082324569524437036) (lf 102265185861787) (lf 102265185861787)) (node (lf 5839118407) (lf 84664811470860) (lf 5839118407) (lf 5839118407)) (node (lf 1117020815994978472) (lf 7748380193164053757978) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3457359) (lf 1044946171204288582) (lf 3457359) (lf 3457359))) (node (node (lf 12416524455) (lf 9150666041026793046100) (lf 12416524455) (lf 12416524455)) (node (lf 14027448525) (lf 1071967769371164684) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537923154006) (lf 1107976775717404708) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3391869)) (node (node (lf 12617973941) (lf 945840589646340122) (lf 12617973941) (lf 12617973941)) (node (lf 16711885013) (lf 78069889384462) (lf 16711885013) (lf 16711885013)) (node (lf 140204578889919) (lf 91264028917798) (lf 140204578889919) (lf 140204578889919)) (lf 7379409281792660979736))) (node (node (node (lf 95668115996815) (lf 6862963501421172195358) (lf 95668115996815) (lf 95668115996815)) (node (lf 8523341871) (lf 10805477446) (lf 8523341871) (lf 8523341871)) (node (lf 1056863) (lf 127550328553492) (lf 1056863) (lf 1056863)) (node (lf 3391789) (lf 111055641018418) (lf 3391789) (lf 3391789))) (node (node (lf 103364831715482) (lf 8855419034664868462636) (lf 103364831715482) (lf 103364831715482)) (node (lf 58829979623499) (lf 127550328438796) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554573095116) (lf 84667093368858) (lf 138554573095116) (lf 138554573095116)) (node (lf 3408225) (lf 135247850012742) (lf 3408225) (lf 3408225))) (node (node (lf 11068316686594672508940) (lf 10804936716) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 133605361361107) (lf 78068144308238) (lf 133605361361107) (lf 133605361361107)) (node (lf 1144050111280234678) (lf 127550328553508) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 6420151563962208682000)) (node (node (lf 16577388711) (lf 10805084196) (lf 16577388711) (lf 16577388711)) (node (lf 67626072694811) (lf 1125977980356034574) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105585) (lf 909818389160575014) (lf 2105585) (lf 2105585)) (lf 7895981166252251250712))) (node (node (node (lf 1243022086335823893) (lf 9150422816960100646942) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 499769) (lf 1157560359734657128) (lf 499769) (lf 499769)) (node (lf 1810649) (lf 945866977925742612) (lf 1810649) (lf 1810649)) (node (lf 3211583) (lf 1107996566926999602) (lf 3211583) (lf 3211583))) (node (node (lf 270365) (lf 9371846809433940754486) (lf 270365) (lf 270365)) (node (lf 12249052440094493458444) (lf 4563746828) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 140203907735727) (lf 945840589646643226) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342697) (lf 1071972167820623954) (lf 3342697) (lf 3342697))) (node (node (lf 3288719401) (lf 78068144414734) (lf 3288719401) (lf 3288719401)) (node (lf 120960776315090) (lf 693632415725469710) (lf 120960776315090) (lf 120960776315090)) (node (lf 68727731871803) (lf 130849266253860) (lf 68727731871803) (lf 68727731871803)) (lf 7379409277394614468624)) (node (node (lf 16711622825) (lf 141298384797734) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029609626) (lf 1071934784425279502) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375377) (lf 1071947978564812838) (lf 3375377) (lf 3375377)) (lf 6420178592157042720796)))) (node (node (node (node (lf 1646737) (lf 8043564128240474112028) (lf 1646737) (lf 1646737)) (node (lf 137451705688218) (lf 127550328487969) (lf 137451705688218) (lf 137451705688218)) (node (lf 14832803997) (lf 115454224138260) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 115454224416810) (lf 3375389) (lf 3375389))) (node (node (lf 1777817) (lf 8855337967672552390696) (lf 1777817) (lf 1777817)) (node (lf 2105529) (lf 2416082956) (lf 2105529) (lf 2105529)) (node (lf 1621361844068098088) (lf 909811792090529818) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3162443) (lf 135247849635908) (lf 3162443) (lf 3162443))) (node (node (lf 12215238823) (lf 9371873840927309676616) (lf 12215238823) (lf 12215238823)) (node (lf 1071978771065200782) (lf 7785185292) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 68727597867061) (lf 1107970178648277018) (lf 68727597867061) (lf 68727597867061)) (lf 3408249)) (node (node (lf 168229171789875) (lf 17247928340) (lf 168229171789875) (lf 168229171789875)) (node (lf 5973401625) (lf 747675611254013966) (lf 5973401625) (lf 5973401625)) (node (lf 139105067049149) (lf 1126030756914511908) (lf 139105067049149) (lf 139105067049149)) (lf 6862891440528599253016))) (node (node (node (lf 1207006484530167821) (lf 9150503880653881835548) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16980091061) (lf 115454224400417) (lf 16980091061) (lf 16980091061)) (node (lf 14967070927) (lf 4563746836) (lf 14967070927) (lf 14967070927)) (node (lf 3309861) (lf 1126015363751493674) (lf 3309861) (lf 3309861))) (node (node (lf 119859250970779) (lf 8043591158634331406380) (lf 119859250970779) (lf 119859250970779)) (node (lf 57729259987013) (lf 945840589646282764) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255266891) (lf 9076545766473557393434) (lf 8255266891) (lf 8255266891)) (node (lf 3277139) (lf 1126010965704917062) (lf 3277139) (lf 3277139))) (node (node (lf 1044936280432255142) (lf 9372063014101892137072) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14027432137) (lf 1044950569250865164) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672243) (lf 4697964580) (lf 140204444672243) (lf 140204444672243)) (lf 3506557)) (node (node (lf 1499191) (lf 1044923634571608090) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 1044913185855258638) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099734106302) (lf 1044926379994791974) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 7895918115857467949080))) (node (node (node (lf 1187857) (lf 6862972508620426952734) (lf 1187857) (lf 1187857)) (node (lf 12819325103) (lf 137449758998598) (lf 12819325103) (lf 12819325103)) (node (lf 1056861) (lf 4698177556) (lf 1056861) (lf 1056861)) (node (lf 3162419) (lf 135247849619506) (lf 3162419) (lf 3162419))) (node (node (lf 1302559) (lf 9150485876150976970798) (lf 1302559) (lf 1302559)) (node (lf 1486246157188956235) (lf 137447141048332) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 138553767592108) (lf 1071941381091901466) (lf 138553767592108) (lf 138553767592108)) (node (lf 3514795) (lf 945866980207509578) (lf 3514795) (lf 3514795))) (node (node (lf 61026184060971) (lf 17247535116) (lf 61026184060971) (lf 61026184060971)) (node (lf 133055538430163) (lf 909805195020632078) (lf 133055538430163) (lf 133055538430163)) (node (lf 113643749955258445145505848) (lf 137447141163044) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 7822104113566684741648)) (node (node (lf 8120639543) (lf 8657616932) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608357357895706) (lf 1071934784022298638) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3416479) (lf 7748542329347709157414) (lf 3416479) (lf 3416479)) (lf 7527055291976643887128))) (node (node (node (lf 12282224793) (lf 7822338308443889827870) (lf 12282224793) (lf 12282224793)) (node (lf 466977) (lf 1157562559160598638) (lf 466977) (lf 466977)) (node (lf 1777873) (lf 1071972167417741332) (lf 1777873) (lf 1777873)) (node (lf 3440961) (lf 115456506216498) (lf 3440961) (lf 3440961))) (node (node (lf 1319069) (lf 9372062982216054931510) (lf 1319069) (lf 1319069)) (node (lf 120960239378634) (lf 127550328487948) (lf 120960239378634) (lf 120960239378634)) (node (lf 139654084812974) (lf 1107970178647900186) (lf 139654084812974) (lf 139654084812974)) (node (lf 3285391) (lf 1126030756914561134) (lf 3285391) (lf 3285391))) (node (node (lf 3288702993) (lf 1157552657113350158) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 78068144439310) (lf 1761367) (lf 1761367)) (node (lf 13946306041455445753914) (lf 945866977925742628) (lf 13946306041455445753914) (lf 13946306041455445753914)) (lf 8043492064049366286352)) (node (node (lf 67624059232283) (lf 945847192018108454) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869909) (lf 84664811470868) (lf 6241869909) (lf 6241869909)) (node (lf 3490065) (lf 4698030122) (lf 3490065) (lf 3490065)) (lf 7379409283991684235292)))) (node (node (node (node (lf 11342651537) (lf 8043600157037493141532) (lf 11342651537) (lf 11342651537)) (node (lf 4094124061) (lf 17247928362) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 137447141048340) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 135247849635882) (lf 3490077) (lf 3490077))) (node (node (lf 50031738724379) (lf 9372062974519473537064) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445588753034933305504) (lf 4563566604) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 136904835899561) (lf 84670180261914) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293515) (lf 1107996566926999620) (lf 3293515) (lf 3293515))) (node (node (lf 57727112241189) (lf 9371900862525073948744) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965263) (lf 115454224416780) (lf 7583965263) (lf 7583965263)) (node (lf 1675407239156768820) (lf 91262820859940) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3506553)) (node (node (lf 64325524299827) (lf 747682209196195866) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120901705) (lf 78070023536654) (lf 8120901705) (lf 8120901705)) (node (lf 69827243729007) (lf 91264163069990) (lf 69827243729007) (lf 69827243729007)) (lf 8043483061248158040088))) (node (node (node (lf 25840603766799) (lf 9298140883638609985564) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228341815) (lf 141304022384708) (lf 4228341815) (lf 4228341815)) (node (lf 17114587351) (lf 130849266024468) (lf 17114587351) (lf 17114587351)) (node (lf 3424553) (lf 1126027458379579434) (lf 3424553) (lf 3424553))) (node (node (lf 51129237069845) (lf 7527109346167288709164) (lf 51129237069845) (lf 51129237069845)) (node (lf 12101460473106039095364) (lf 1107970178647539724) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16980517093) (lf 84667093303322) (lf 16980517093) (lf 16980517093)) (node (lf 3539285) (lf 1108000964973576262) (lf 3539285) (lf 3539285))) (node (node (lf 1342130966160048171) (lf 88521021857818) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 14027399313) (lf 1126015363751493644) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672183) (lf 130849266024484) (lf 140204444672183) (lf 140204444672183)) (lf 3441023)) (node (node (lf 65424633258023) (lf 1125988427864424474) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978123) (lf 1125977980355887118) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105473) (lf 1125991174495420454) (lf 2105473) (lf 2105473)) (lf 9297870665461944008728))) (node (node (node (lf 82209907429036952849072140) (lf 6863008537417445982238) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 17114325175) (lf 111058459639841) (lf 17114325175) (lf 17114325175)) (node (lf 1056849) (lf 135247849619476) (lf 1056849) (lf 1056849)) (node (lf 3309875) (lf 127550328717362) (lf 3309875) (lf 3309875))) (node (node (lf 10551960982613844549658) (lf 7822257255745224917044) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 13826097355) (lf 91264163037196) (lf 13826097355) (lf 13826097355)) (node (lf 69826572574799) (lf 84667093516314) (lf 69826572574799) (lf 69826572574799)) (node (lf 3228003) (lf 9224416983027188301898) (lf 3228003) (lf 3228003))) (node (node (lf 97318524477583) (lf 17247551500) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135158341) (lf 6125012664882062114830) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315055288) (lf 127550328700964) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 5829873768000938803216)) (node (node (lf 8120639513) (lf 141303216980004) (lf 8120639513) (lf 8120639513)) (node (lf 122610245001371) (lf 7748542316153569624078) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 9076707902657212792870) (lf 3547567) (lf 3547567)) (lf 7379535382582227583000))) (node (node (node (lf 12215107736) (lf 8855419026968287068190) (lf 12215107736) (lf 12215107736)) (node (lf 96718788214909369626001440) (lf 747675606019325964) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1712289) (lf 127551134302228) (lf 1712289) (lf 1712289)) (node (lf 3547567) (lf 127551134302258) (lf 3547567) (lf 3547567))) (node (node (lf 160531650773029) (lf 9371846811632964010042) (lf 160531650773029) (lf 160531650773029)) (node (lf 61028197556295) (lf 4698030092) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323209296) (lf 909811794909413402) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3482023)) (node (node (lf 7583703057) (lf 1157562552718147598) (lf 7583703057) (lf 7583703057)) (node (lf 12618104422856315822162) (lf 909805195020763150) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204713140443) (lf 1107996566926999588) (lf 140204713140443) (lf 140204713140443)) (lf 7379508356586416799760)) (node (node (lf 32439015923739) (lf 3355787297) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 84667093172244) (lf 6241820749) (lf 6241820749)) (node (lf 3293461) (lf 130849266090026) (lf 3293461) (lf 3293461)) (lf 8855148809891132719132)))) (node (node (node (node (lf 109962438312080) (lf 7822257242551085383708) (lf 109962438312080) (lf 109962438312080)) (node (lf 4094009373) (lf 4563812385) (lf 4094009373) (lf 4094009373)) (node (lf 6376087583) (lf 91264163037204) (lf 6376087583) (lf 6376087583)) (node (lf 3440927) (lf 1071967769371164714) (lf 3440927) (lf 3440927))) (node (node (lf 1270064576834273307) (lf 9371729710346070769708) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 178126521466949) (lf 130849265844236) (lf 178126521466949) (lf 178126521466949)) (node (lf 136904835670185) (lf 747682203894595610) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457357) (lf 130849669234756) (lf 3457357) (lf 3457357))) (node (node (lf 10920940896786848227366) (lf 9371873843126332932172) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5436448785) (lf 135247849635852) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511255) (lf 945847186716147748) (lf 69827109511255) (lf 69827109511255)) (lf 3244411)) (node (node (lf 33538661720085) (lf 88521021374490) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384969) (lf 1071934784022069262) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634616894) (lf 1071947978161602598) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 6346391613663047041048))) (node (node (node (lf 96217938927759) (lf 6862945487022662680606) (lf 96217938927759) (lf 96217938927759)) (node (lf 4228309039) (lf 115459526115398) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 4563812372) (lf 17114587295) (lf 17114587295)) (node (lf 3244331) (lf 135247850012714) (lf 3244331) (lf 3244331))) (node (node (lf 85837127663781805736280084) (lf 9150503889449974857772) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127557846040777) (lf 4563697676) (lf 127557846040777) (lf 127557846040777)) (node (lf 16174915757) (lf 84670180311066) (lf 16174915757) (lf 16174915757)) (node (lf 3391835) (lf 1126027458379579462) (lf 3391835) (lf 3391835))) (node (node (lf 26941055131685) (lf 88521021014028) (lf 26941055131685) (lf 26941055131685)) (node (lf 185823237144659) (lf 1126030756914511884) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204310192311) (lf 4563812388) (lf 140204310192311) (lf 140204310192311)) (lf 5756068777307456864272)) (node (node (lf 16577405111) (lf 17247322148) (lf 16577405111) (lf 16577405111)) (node (lf 52232909840411) (lf 1044913185855406094) (lf 52232909840411) (lf 52232909840411)) (node (lf 1056881) (lf 1071947978161815590) (lf 1056881) (lf 1056881)) (lf 7379472332187444281368))) (node (node (node (lf 936845490254913678) (lf 7600896314765679738910) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 516157) (lf 1157555960211685458) (lf 516157) (lf 516157)) (node (lf 1827033) (lf 130849266253844) (lf 1827033) (lf 1827033)) (node (lf 3506487) (lf 945866977925742642) (lf 3506487) (lf 3506487))) (node (node (lf 12819095695) (lf 9372026952319524274228) (lf 12819095695) (lf 12819095695)) (node (lf 44535388921925) (lf 1071947978161569804) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438094895) (lf 84670180524058) (lf 69826438094895) (lf 69826438094895)) (node (lf 3178857) (lf 1107996566927343690) (lf 3178857) (lf 3178857))) (node (node (lf 131403384938639) (lf 10805477388) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045637) (lf 693632412638461966) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827377979499) (lf 137447141310500) (lf 69827377979499) (lf 69827377979499)) (lf 6346391609265000529936)) (node (node (lf 16711622839) (lf 91262283989025) (lf 16711622839) (lf 16711622839)) (node (lf 138003407790235) (lf 8781596013080202592270) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244301) (lf 945847188998209574) (lf 3244301) (lf 3244301)) (lf 7822338305145354944536))) (node (node (node (lf 14362787998) (lf 9372026940224896368670) (lf 14362787998) (lf 14362787998)) (node (lf 1564833) (lf 78070023307276) (lf 1564833) (lf 1564833)) (node (lf 1982692) (lf 1126030756914511892) (lf 1982692) (lf 1982692)) (node (lf 3260741) (lf 1126030756914511922) (lf 3260741) (lf 3260741))) (node (node (lf 3154452519) (lf 9371873833230728282170) (lf 3154452519) (lf 3154452519)) (node (lf 61029271330831) (lf 130849266089996) (lf 61029271330831) (lf 61029271330831)) (node (lf 16175194345) (lf 945840591928442906) (lf 16175194345) (lf 16175194345)) (lf 3277173)) (node (node (lf 16174686383) (lf 2818842644) (lf 16174686383) (lf 16174686383)) (node (lf 14967038163) (lf 1107963581577854990) (lf 14967038163) (lf 14967038163)) (node (lf 1144052860663316666) (lf 115456506216484) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 7822338300747308433424)) (node (node (lf 94905178124558541550665754) (lf 17247535146) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241755165) (lf 84670180179988) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 4698177578) (lf 3424537) (lf 3424537)) (lf 6862945485923151052828))))) (node (node (node (node (node (lf 144040721170446) (lf 8043555121041219354652) (lf 144040721170446) (lf 144040721170446)) (node (lf 137451705696443) (lf 111059332055082) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832853149) (lf 4563697684) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 135247849619498) (lf 3244315) (lf 3244315))) (node (node (lf 1261056277933719577) (lf 9371765736944066543656) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 2105533) (lf 78073110315020) (lf 2105533) (lf 2105533)) (node (lf 62129453998121) (lf 84665751076890) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424585) (lf 127550328717380) (lf 3424585) (lf 3424585))) (node (node (lf 100067236446375) (lf 9371927876426256826426) (lf 100067236446375) (lf 100067236446375)) (node (lf 131405532717199) (lf 115454224400396) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315731) (lf 1071941381495046170) (lf 16846315731) (lf 16846315731)) (lf 3277175)) (node (node (lf 32439284441139) (lf 111055640731668) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973401685) (lf 747675608167006222) (lf 5973401685) (lf 5973401685)) (node (lf 14020102025499227422780) (lf 1126027458379579428) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 6346382606463792283672))) (node (node (node (lf 1206988891270283277) (lf 9371783744745506291740) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16980091067) (lf 111061479538738) (lf 16980091067) (lf 16980091067)) (node (lf 6375989279) (lf 91267250044948) (lf 6375989279) (lf 6375989279)) (node (lf 3195173) (lf 1071972167417741354) (lf 3195173) (lf 3195173))) (node (node (lf 119857371906203) (lf 7600869300864496861228) (lf 119857371906203) (lf 119857371906203)) (node (lf 1468220762757857351) (lf 747682203089190924) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8255299691) (lf 8560036932408750424090) (lf 8255299691) (lf 8255299691)) (node (lf 3162451) (lf 1071967769371164742) (lf 3162451) (lf 3162451))) (node (node (lf 128105521160359) (lf 9372062998708729348180) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027448521) (lf 111058459639820) (lf 14027448521) (lf 14027448521)) (node (lf 1684415537923153974) (lf 1125991174495322148) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3416479)) (node (node (lf 1507509) (lf 945844442769276954) (lf 1507509) (lf 1507509)) (node (lf 14564368537) (lf 78070023602190) (lf 14564368537) (lf 14564368537)) (node (lf 140204578824383) (lf 91264163135526) (lf 140204578824383) (lf 140204578824383)) (lf 7526983234382605828120))) (node (node (node (lf 113260302041231) (lf 7527046288075924013086) (lf 113260302041231) (lf 113260302041231)) (node (lf 8523341855) (lf 8657993798) (lf 8523341855) (lf 8523341855)) (node (lf 778273) (lf 130849266090004) (lf 778273) (lf 778273)) (node (lf 3457325) (lf 115454224400434) (lf 3457325) (lf 3457325))) (node (node (lf 120957017759898) (lf 8043618181331607306286) (lf 120957017759898) (lf 120957017759898)) (node (lf 58829979639883) (lf 130849265975308) (lf 58829979639883) (lf 58829979639883)) (node (lf 138554573095084) (lf 909811792090644506) (lf 138554573095084) (lf 138554573095084)) (node (lf 3440993) (lf 137447141703750) (lf 3440993) (lf 3440993))) (node (node (lf 11068316686594672459788) (lf 4563673100) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 133605361377491) (lf 78068681179150) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 130849266090020) (lf 2039929) (lf 2039929)) (lf 6641512492847125954576)) (node (node (lf 1107989974287311014) (lf 17247535140) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626072629275) (lf 909805195021041678) (lf 67626072629275) (lf 67626072629275)) (node (lf 3187075) (lf 945847186716409894) (lf 3187075) (lf 3187075)) (lf 8043555118842196099096))) (node (node (node (lf 1243039678521868309) (lf 9297996769550045495326) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 499761) (lf 1157562558757945448) (lf 499761) (lf 499761)) (node (lf 1810641) (lf 111058459639828) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 1126010965704917042) (lf 3350935) (lf 3350935))) (node (node (lf 270361) (lf 9150539923744552026166) (lf 270361) (lf 270361)) (node (lf 12249052440094493409292) (lf 4697964556) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132507191861423) (lf 1044919782925189146) (lf 132507191861423) (lf 132507191861423)) (node (lf 3506539) (lf 9224444009022999085138) (lf 3506539) (lf 3506539))) (node (node (lf 3288719377) (lf 909805195020738574) (lf 3288719377) (lf 3288719377)) (node (lf 120960776315090) (lf 9076491716680959082510) (lf 120960776315090) (lf 120960776315090)) (node (lf 69827243630651) (lf 7785201700) (lf 69827243630651) (lf 69827243630651)) (lf 7526983229984559317008)) (node (node (lf 16711622809) (lf 91264163037217) (lf 16711622809) (lf 16711622809)) (node (lf 9224362949183415074970) (lf 9224443971639603740686) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408145) (lf 9224443984833743274022) (lf 3408145) (lf 3408145)) (lf 6641539521041959993372)))) (node (node (node (node (lf 1384601) (lf 6862999529118679597084) (lf 1384601) (lf 1384601)) (node (lf 1548349) (lf 141302814277674) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 127550328438804) (lf 16980353229) (lf 16980353229)) (node (lf 3391773) (lf 127550328717354) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 9371846801737359360040) (lf 1269787) (lf 1269787)) (node (lf 1450145) (lf 91262015406092) (lf 1450145) (lf 1450145)) (node (lf 1621357445551554600) (lf 945840589646364698) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3195211) (lf 137447141326916) (lf 3195211) (lf 3195211))) (node (node (lf 1384489) (lf 7896161336625625464904) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 135247849619468) (lf 1712209) (lf 1712209)) (node (lf 66528305913909) (lf 1125984577426194458) (lf 66528305913909) (lf 66528305913909)) (lf 3424633)) (node (node (lf 168229171806259) (lf 84664811528218) (lf 168229171806259) (lf 168229171806259)) (node (lf 5973385289) (lf 9224119712466432475150) (lf 5973385289) (lf 5973385289)) (node (lf 16980353213) (lf 1126035154961088548) (lf 16980353213) (lf 16980353213)) (lf 7379400274593406222360))) (node (node (node (lf 1171471) (lf 8043708243428550230044) (lf 1171471) (lf 1171471)) (node (lf 12684992669) (lf 141303216980036) (lf 12684992669) (lf 12684992669)) (node (lf 17114587355) (lf 4697964564) (lf 17114587355) (lf 17114587355)) (node (lf 3326245) (lf 1071984262045827114) (lf 3326245) (lf 3326245))) (node (node (lf 1286173) (lf 8855247897879028072492) (lf 1286173) (lf 1286173)) (node (lf 57729796874309) (lf 1044919782924828684) (lf 57729796874309) (lf 57729796874309)) (node (lf 8255266859) (lf 9224119719063502241818) (lf 8255266859) (lf 8255266859)) (node (lf 3293523) (lf 1044950569250865222) (lf 3293523) (lf 3293523))) (node (node (lf 32438747504683) (lf 9372081028500401651824) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174948557) (lf 1071972167417741324) (lf 16174948557) (lf 16174948557)) (node (lf 136905775538391) (lf 111055640805412) (lf 136905775538391) (lf 136905775538391)) (lf 3539325)) (node (node (lf 65424767508531) (lf 1071945232335880218) (lf 65424767508531) (lf 65424767508531)) (node (lf 9150562459341049888920) (lf 1071934784022134798) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445881521099733975230) (lf 1071947978161668134) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 8043492068447412797464))) (node (node (node (lf 44531361898509) (lf 8043564129339985739806) (lf 44531361898509) (lf 44531361898509)) (node (lf 17114325179) (lf 141304022384710) (lf 17114325179) (lf 17114325179)) (node (lf 761889) (lf 111055641018388) (lf 761889) (lf 761889)) (node (lf 3195187) (lf 137447141310514) (lf 3195187) (lf 3195187))) (node (node (lf 34636696870927) (lf 9371846805035894243374) (lf 34636696870927) (lf 34636696870927)) (node (lf 1486246157188972619) (lf 91262283989004) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1957999) (lf 84670180376602) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 9224317903835385970762) (lf 3539297) (lf 3539297))) (node (node (lf 61026049810471) (lf 4697890828) (lf 61026049810471) (lf 61026049810471)) (node (lf 133055538446547) (lf 945833992576466958) (lf 133055538446547) (lf 133055538446547)) (node (lf 113643749955257345633878072) (lf 4698177572) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 7895891089861657165840)) (node (node (lf 3825639449) (lf 17247551524) (lf 3825639449) (lf 3825639449)) (node (lf 121510733439179) (lf 78073110773774) (lf 121510733439179) (lf 121510733439179)) (node (lf 3449251) (lf 8560199068592405823526) (lf 3449251) (lf 3449251)) (lf 7822203197156533583896))) (node (node (node (lf 14429708441) (lf 8043699237328807100446) (lf 14429708441) (lf 14429708441)) (node (lf 1056825) (lf 78066667864076) (lf 1056825) (lf 1056825)) (node (lf 2105561) (lf 115456506216468) (lf 2105561) (lf 2105561)) (node (lf 3473729) (lf 1108000964973576242) (lf 3473729) (lf 3473729))) (node (node (lf 1319065) (lf 9372080996614564446262) (lf 1319065) (lf 1319065)) (node (lf 1695823) (lf 130849266024460) (lf 1695823) (lf 1695823)) (node (lf 131957436039342) (lf 1125984577425817626) (lf 131957436039342) (lf 131957436039342)) (node (lf 3408241) (lf 9224480053213180903534) (lf 3408241) (lf 3408241))) (node (node (lf 7583703085) (lf 78073110470670) (lf 7583703085) (lf 7583703085)) (node (lf 65426915254355) (lf 78068681310222) (lf 65426915254355) (lf 65426915254355)) (node (lf 13946297033705294348346) (lf 1044946171204288548) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 9297870661063897497616)) (node (node (lf 34638576115755) (lf 1157552658723962918) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241869901) (lf 747682203089190932) (lf 6241869901) (lf 6241869901)) (node (lf 3522833) (lf 111055640870954) (lf 3522833) (lf 3522833)) (lf 7526983236581629083676)))) (node (node (node (node (lf 13490135185) (lf 7379535384781250838556) (lf 13490135185) (lf 13490135185)) (node (lf 8389107771) (lf 141303753916458) (lf 8389107771) (lf 8389107771)) (node (lf 6376087639) (lf 91262283989012) (lf 6376087639) (lf 6376087639)) (node (lf 3522845) (lf 137447141326890) (lf 3522845) (lf 3522845))) (node (node (lf 50031738740763) (lf 6641611587432091074604) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412161093) (lf 4697784332) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803273) (lf 1107970178647621658) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342667) (lf 1126010965704917060) (lf 3342667) (lf 3342667))) (node (node (lf 57727649128485) (lf 9372026963314640552008) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465169) (lf 127550328717324) (lf 5436465169) (lf 5436465169)) (node (lf 1675405039931916340) (lf 91264028819492) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3539321)) (node (node (lf 29140480991253) (lf 88521021145114) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973286937) (lf 909805195020812302) (lf 5973286937) (lf 5973286937)) (node (lf 69827243728991) (lf 909818389160345638) (lf 69827243728991) (lf 69827243728991)) (lf 8855139800492854706200))) (node (node (node (lf 43432789811215) (lf 9371927859933582409756) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228341807) (lf 111055641034785) (lf 4228341807) (lf 4228341807)) (node (lf 14967038111) (lf 7784972308) (lf 14967038111) (lf 14967038111)) (node (lf 3522857) (lf 130849669234730) (lf 3522857) (lf 3522857))) (node (node (lf 33537051025421) (lf 8043618180232095678508) (lf 33537051025421) (lf 33537051025421)) (node (lf 12101532535098593321030) (lf 1125984577425457164) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16175112397) (lf 945840589646413850) (lf 16175112397) (lf 16175112397)) (node (lf 3359063) (lf 1126015363751493702) (lf 3359063) (lf 3359063))) (node (node (lf 1342130966965354539) (lf 10805583988) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 16174948497) (lf 127551134302220) (lf 16174948497) (lf 16174948497)) (node (lf 136905775308983) (lf 7784972324) (lf 136905775308983) (lf 136905775308983)) (lf 3473791)) (node (node (lf 11437512784544570728486) (lf 91262015537185) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 52232909905995) (lf 78070023749646) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056895) (lf 91264163282982) (lf 1056895) (lf 1056895)) (lf 9371657641756916432920))) (node (node (node (lf 10035389090458612408334) (lf 8043600158137004769310) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12819226783) (lf 1107996566926999585) (lf 12819226783) (lf 12819226783)) (node (lf 663585) (lf 137447141310484) (lf 663585) (lf 663585)) (node (lf 3326259) (lf 130849266253874) (lf 3326259) (lf 3326259))) (node (node (lf 86441664369572614550798350) (lf 8043618184630142189620) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14631403723) (lf 909818389160312844) (lf 14631403723) (lf 14631403723)) (node (lf 69826572574767) (lf 909811792090791962) (lf 69826572574767) (lf 69826572574767)) (node (lf 3260771) (lf 1071967769774112842) (lf 3260771) (lf 3260771))) (node (node (lf 131403519221927) (lf 127550328414220) (lf 131403519221927) (lf 131403519221927)) (node (lf 46734814781461) (lf 693632410759413774) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302006923448) (lf 130849266237476) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 6862891436130552741904)) (node (node (lf 12416639157) (lf 7784923169) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855819) (lf 8560199055398266290190) (lf 138003407855819) (lf 138003407855819)) (node (lf 3358983) (lf 9224281855247157641254) (lf 3358983) (lf 3358983)) (lf 7600896311467144855576))) (node (node (node (lf 14362591384) (lf 9150566932148176764958) (lf 14362591384) (lf 14362591384)) (node (lf 1564861) (lf 78068144259084) (lf 1564861) (lf 1564861)) (node (lf 9445732885817342951584) (lf 1126027458379579412) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178821) (lf 1126027458379579442) (lf 3178821) (lf 3178821))) (node (node (lf 160532187643941) (lf 7822338323837052616762) (lf 160532187643941) (lf 160532187643941)) (node (lf 52232104534031) (lf 111055640870924) (lf 52232104534031) (lf 52232104534031)) (node (lf 13577380161132323012656) (lf 9076707896060143026202) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3506545)) (node (node (lf 11879702701) (lf 2416189460) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856315822150) (lf 945833992576598030) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 140204578857179) (lf 1126010965704917028) (lf 140204578857179) (lf 140204578857179)) (lf 8043618164838932889616)) (node (node (lf 67623924949035) (lf 10804936746) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369941) (lf 909811792090447892) (lf 8389369941) (lf 8389369941)) (node (lf 3326229) (lf 7785037866) (lf 3326229) (lf 3326229)) (lf 9150296715071022415900)))) (node (node (node (node (lf 24740957921293) (lf 8043618171436002656284) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107757) (lf 10805084210) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 909818389160312852) (lf 6376054863) (lf 6376054863)) (node (lf 3473695) (lf 111058459639850) (lf 3473695) (lf 3473695))) (node (node (lf 1270064576834289691) (lf 6715425585324827770924) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 47834058006599) (lf 7784792076) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621449416) (lf 747682205102555162) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3490125) (lf 1126030756914511940) (lf 3490125) (lf 3490125))) (node (node (lf 10920940896786848227364) (lf 8043735291414593568844) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 7583965257) (lf 137447141326860) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511223) (lf 1044926379994693668) (lf 69827109511223) (lf 69827109511223)) (lf 3277179)) (node (node (lf 64324987297813) (lf 84671052955674) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711885015) (lf 78073110544398) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186097745982) (lf 91267250077734) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 6420178589958019465240))) (node (node (node (lf 113810124972175) (lf 8043537107742221467678) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228309023) (lf 141301337702470) (lf 4228309023) (lf 4228309023)) (node (lf 778333) (lf 4698030100) (lf 778333) (lf 778333)) (node (lf 3260715) (lf 137447141703722) (lf 3260715) (lf 3260715))) (node (node (lf 85837127663781805736280076) (lf 8043708252224643252268) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663051) (lf 4697915404) (lf 1663051) (lf 1663051)) (node (lf 16980418765) (lf 1107970178647670810) (lf 16980418765) (lf 16980418765)) (node (lf 3539291) (lf 130849669234758) (lf 3539291) (lf 3539291))) (node (node (lf 33538124898341) (lf 91262015512588) (lf 33538124898341) (lf 33538124898341)) (node (lf 185823505580115) (lf 137447141703692) (lf 185823505580115) (lf 185823505580115)) (node (lf 1144050661371822294) (lf 4698030116) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 5829855753602429288464)) (node (node (lf 12819292327) (lf 3355738145) (lf 12819292327) (lf 12819292327)) (node (lf 67626341195803) (lf 1071934784022282254) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105599) (lf 91267250290726) (lf 2105599) (lf 2105599)) (lf 7527046284777389129752))) (node (node (node (lf 29139004497941) (lf 7896044219945569435678) (lf 29139004497941) (lf 29139004497941)) (node (lf 516153) (lf 115456506216481) (lf 516153) (lf 516153)) (node (lf 1827025) (lf 7785201684) (lf 1827025) (lf 1827025)) (node (lf 3359035) (lf 1044946171204288562) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627843104910) (lf 9372080995515052818484) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 51132458688581) (lf 91267250044940) (lf 51132458688581) (lf 51132458688581)) (node (lf 13503521126143666798638) (lf 1107970178647883802) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3211625) (lf 1126010965705261130) (lf 3211625) (lf 3211625))) (node (node (lf 855780697969049742) (lf 137449758998540) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327135043605) (lf 7748326143371455447054) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827377979483) (lf 111055641034788) (lf 69827377979483) (lf 69827377979483)) (lf 6420178585559972954128)) (node (node (lf 12416622761) (lf 91270269976614) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675210) (lf 945833994858676238) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260685) (lf 9224317884044176670758) (lf 3260685) (lf 3260685)) (lf 9372026936926361485336))) (node (node (node (lf 1253401) (lf 6641602578033813061672) (lf 1253401) (lf 1253401)) (node (lf 2105535) (lf 909805195020582924) (lf 2105535) (lf 2105535)) (node (lf 1908965) (lf 137447141703700) (lf 1908965) (lf 1908965)) (node (lf 3293509) (lf 137447141703730) (lf 3293509) (lf 3293509))) (node (node (lf 3691323431) (lf 8043735281518988918842) (lf 3691323431) (lf 3691323431)) (node (lf 100949364644900102929465358) (lf 7785037836) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194289) (lf 9076743924857162055706) (lf 16175194289) (lf 16175194289)) (lf 3309941)) (node (node (lf 11879686289) (lf 4563673108) (lf 11879686289) (lf 11879686289)) (node (lf 16577650899) (lf 1125977980355772430) (lf 16577650899) (lf 16577650899)) (node (lf 1135045111048782010) (lf 1108000964973576228) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 9150503874056812068880)) (node (node (lf 94905178124558541550600218) (lf 4697964577) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369885) (lf 1125984577425457172) (lf 8389369885) (lf 8389369885)) (node (lf 3473689) (lf 111055641018410) (lf 3473689) (lf 3473689)) (lf 8043537106642709839900))))))
set_option maxRecDepth 524288 in
private def p24661 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c9244dc89b09aa2262496c1fb1e392436156829889b3137426c81a2921700dc01c884e9193232448684d712150226072806103a60222495c22f019505ce2de8173090e13ea494c17f00b9245e196840308ed13e62de84f8920f0cd402e48e98b8207842aa40cb81da032a46fc2210b0d23761ce8433064e11da449c29706320b9a443c0e3062200ec43ec4591f66036241dc0e5042a025405e483981d200841fe80c0906f039410e801f0181209e2dc83f70a2216222f5c199033e30fa287c1d50732021622c85eb01090a4e143828d08d211bc14985bf0b820dac2878929019620ec03181ab11bd143e287898c8ff7140c2bd47df82920bb4265450f8b8216fc2e1893108de11a4146828703560dac46f850f125117b636685ec8e4b05d419180548c2b1b3430a46238c4620dc41380970ff5188e39288690126241a2eac5d50c451e067b884fa8e4b0254048887a8cd707ec09b41a3850e11a414985bf0b8a068c06588388b9b03947ce45b5872203940ea80611f39068e2e085bf0b8a24bc1ff81a30b9a0a342da85c3125a1c947cf888711b9068e2df85c5034623a446e41a38c3617ec2df85c501ca170c496847305260a447df87df1f8211041c5892b00de01c443e81a3047e0364017805d0f0216fc2e285c3125a3f041ca8917071624ac2fd8fbf0fbe074433585c1125e088407285b500de01c443e81a3047e09d40b8801b11253f062df85c50b8624b42fd8fbf0fbe07442e0892f0a1a1c342da854f0022003c4474fbf83a203941cc805f01093ea607383ff00be3ea27d7c0e71f5d3ef613a80870cda17f638885fc9f7719b413a4fb981ce022402c85e98bfa1c442f446598e6619627dbc7150c031b343004fb582d213ea77acfb51f6e0ab477a89ee9f6f27ac502814f14853ed64fe8a2f029e27927d4c22101813e7e2868f9e911f17142df888f09063ea2447c5c50b7e223c48b4fb38c321b0a7d8c4590bd717f438886c68ba317442f546198e6618627d7c0890c1e0302381c71b0e053eb619e8f419e82062a7d5c2a30535234e469829a9f531224449488f890a223a7d3c29d1e0f234c07b45ef8baa17ba2e4c5c91e0d3e9633b829c8da31b4423c4f2588f23c9416548ef8532234c07a460f8c1e1c9c2fd48ed8ba21bca474c28d110f0a1c0d546898dea1a2231bc5d50c6d068e2df85c311da1704477846f08d2221c0d1847f14c6142c1b588e89f47039c0444fa182ea0c8c27d4f9f843616227b5c22107fe153c2c489d98e1a25e639387248b9f1bc42e78635023d23ae475829c8b8f11e42e386d091d71a047af80f891cb00144bc48d38c5a19fe360867e8c5f18bc7b5829c834717142e084c70b7e170c47688ef051a068c469850d13b1221e2df85c511d6170c476848311ca121400988868c0717543014f9d817a183c2e685fb01113e6e14c867788f219dc514c7190da127662df828d050e26344ec81ab11a6065c5144f9981b6029a7cbc19f01f13e562df843908ed3e4e24c855890133e4c10b821310113e4e401821f104914861c585bb039a08f42908f9184ea1534365866c9f1b16dc1f6856908b23e342ce4f8f88b23ddc7c6c7310d853e2e076822504960a524bdc97b07c125264a4894d05293e2620482ec9f0f19ac13a4efd88f23bf409a497b86920d2c28383e48e1f175436746cb8b9e1c3a05dc97b0175191639386448ba7174c36584588d3f1b3434f4f858c8e1bd439547318e661cc27c1cd81078635da303c7050c0d27164e389c505293e060fc8dea893b12742ac47b38f6a14343d94f7f8a0611f20d1c229034527e623f847c92f7185413a85d30ce125e64bc897b052927864fc89f70529169e2d384ec93bf277c4f082949efb092c102463f8dda18fa78bcf17026d3dee34886aa8e431b043904f798b46151232fc7330cbd16862db84250b413dde2db85a09eeb1c9c3074f738b7a13e47b8c2750de61bd43374f6f8d563db6382871c8da7116435d87330d851ade39986b68d471ccc35146858da611e2321c6c10d09172e2e586429ed7172c3404f6989620b3c78b81389ecf17142df84ea8d231c143484f658cee1c643264f63833203e231ec63d01ea17243144f6186aa3d227afc5cb0c5d3d762558f049eb713147acc2db0539171e2e3862501f118e679686389eaf0d547aac33f1ea70a747a8cf0d0d4d3d3e058809d00d618142f8c7190be13d36058809c9e9706347a0833e8d5f1b0435746d78dae11e27a4c479067e1b5e36b86ad8dda1ab27a3c14f02693d160fa8f209e870d040c78f418d5e1b0432a4f3f83323cf608a80f69e7706d4790c4791e42063a79cc0b100d53cde0da818e9e6b1b5c23c4f3383323cc67938f2f81f21934796c7190c493cae7938f299e4211e2793c1990319176e38c85da9e4b3bec3484f2388f20634790c6d71e3f1bb43294f1d9dfe04da78dcf0f059d3c6623c82f50db23c541674f178c823c5636086949e273c3c1664ef789563bda788c13b05b6132a787cf010d211a36166829d0d1a3c3638c86769e1707d40c74f09816200b2341c71b0d053c1e31e81369e0b11e477e81389e071c1431e4f018b921b5636a84789def3bdc77fc4791dfb18f477dc7050da918c638d86309df3053c25581389def053c09c4ef5941e053c5304ef3863e05cc24384f89de30a4414681050259) (q (ReplayFast.packedGroup 6 0x27144f7c2ad0b8616fc14c86790d061b24153849106da14fc4f78549111a28524f7c88d142d27ae2e185bf145e290c5308a69055a0a6433c86830d920a9c248836d0a9214fc53549e58b8a1704148828713bf0524263488f83ee1c3a446c4ab1f352206838810913ca3dc44ef8f9d08de11cc15e85c51102223c77a84d71119279608490711ee2277c7ce846f08e60af407e888093bf04248378291051a0a1c13f89e513be27bc4f584ab20e70ab47cd50718b8a16fc276506f8b8a170416d84cb05220a1c0a4506d89d216ca835c25701bd41a628383db069912362a4848ca0cf0bd4165502383ea408a832c9791f0d418e1a883b1069941860d6810aa0bf052c0d686529f873f0c086505d86da0d441a5505b87b640da4d5c0051609269e4d589a70529169e0ad85a6a0b315242484103836a040a82bc3550a3141560da818aa0a7152428a5051870601da827c355184d413603a83a10705412e0028ce8a09319fc14c5047815e00b2822c67f0539410e0018b70a08307742aa45c98b9218a281fc137207b18fc0c64f3783ea3cda81dc0051ac140e60018b6a825704ac2aa50378a0e0d3a81ac1270372042a7bdc2cf1ef60cfa819c15d206304a4084412382ae048c084502f86b20cf2816c1971e3e06327fcc3c31ff140ae2f18680a0530754339502782a604d2812c2f5054d408e0da8652a043188413a501f85de0334025501d80022dca352c6a50d85406e1cf8554a03306640c5501799d6000c5b25015835a404e087810aa023152428b500f81de03ac03b47198e3211e2804c201201140360cd818aa017052c77e500984060a52803c57308f9401620982330195400e28b90018d8e19327ffc65703153ff60d6810c9ff71b54781813502961b447968109021e03d27fcc2cf1ef61bb27fbc6af0c593fd60ae81089fe7065c7c64ff186b2066c7d64fef835a18f6086810b0296043c31e4fed87861bb40fa86ab1e863fae7818fb5835a04e40a5810c8c7b18f409a4f9f86ae1c127c9c1991f1b3cbc0c54f6b81ea04d4494c10f0296042246fc5490a531a14381852891270d5419e48878486221a399c5d30e711c9e0d685288e3715241ac85168e331abc19e47118dae1bb2382cf5306791bf61e181f5059e063c32b86968df7164c29246f587860b3a376c3c306811b9e27b88ed0d8502ee07280ba8dbf08ec7c6450f81ce143a36ec5b91ed516d61fc85b481130e4c04446d987ea224a366c5b911bd1b062dd8f9e8d1716f47da46758b863e4a24ec5c30939153e2dd854e8a9b16ec2a640bf81ca02fa05ec0e50179030607280c08b3b16dc2ce459f8b6e167a2cdc5b70b350146074805080a703a4029405981d2016202ac0e900a913d62de84f489f716f427d408381ce020a040c0e70101021e07380868b1316e42c445878b72161a27bc5bd09ed198e33a86628c9719d432546178cea185a333c6cd0d15188636686208caf199c32b45f78cce17da2f1c6670bc5182e360860a8beb1b042fa45e18d821782352c6f50d491a7637a869c8c8f1bd432345d98e22176235cc7110d711ace38886b28d0f1c44343465b8e22196a35ec7270d791a6e393869a800f1ccc00346bb8e661aea367c6ed0df9182637686088be71bb42f945dd8e0a1772124c71b04911b2638d86de8d8f1c6437d46c58e321b72259c6e7096511e636c847888b31b3c22c46c38d921162338c6c708b119be36284588ccb1b0c22c42758ce209d22ebc66f04e909263328248800f175c00345d98bb2001a06ac0e301a9035e07180d680af03a402b40d981c603620b9c31f02e5241e0788928904f03c4483421b8436209a392c0e90e4920ee1f9883a9f4316f47d04f89865a3e2202ec0f100b9031e07680c6818b03b406240c981da0322280c5c50a013fa625882cc9de716f477945598b8615622d9c5bf0b65155e2e185568aab170c2aa45538b86154a06fc0eb01bd16c62df85b08b5f16fc2d745ad8b7e16b22d5c5bf0b5516462e085908cdb047413a866d0c6b1c4431a470f831e18fc09b467384ea116438786728cd319a413a4fe784ea19d43394653831e04e431fc63f0ca53f9606d80469fc70ec47e24fe1826a03f407a4fdf86e23f761e08efb859e3dec1a046eb88f23bec3754fdb8a0e27e24c6c4a713191bce19184590d921bd43798fa089b7189407a41a389b6134c0d14fd9800625d24b6c3b11e351c86001896c8d2b15c439086949faf002c02247fb8b8216fc3fd4fd58b8216fc1ee85030af13f4e5028a0f055a27f27e8c00f00e93f3e2a485289e330f6416c4a658b8216fc1eb85788e0f1bb4383471f8dda1c7a466cf1914d522062e18880910b3f3c50b4883948229941b88a5a9103220c4668885090622027e7ca0b06e2281278cca4306e22972514c4a91e31189623c8a290c493f361d88340919317142df88c89f97129c2ca871c9f930f1c78d4f01895a0f1c167471d8ae23c0438e4f6f878a3efa441c5c50b86220a44ac141026d223e2e185bf0346223c44a8487123523462b88f6f0681233624284871199220e46888830912232a7e3c0db00f93f1606d80ac9f8706b479042938ac6159c1494fc186e23efe36b83409f6712bc7824f9d800a29027b8ca43000a27c244ac5c30b7e223c44a498d8b2a1382498c0db00951ba638d86e88db71b6c23c492f8962) (ReplayFast.packedGroup 6 0x17a402b4a6388ce0af216fc2dd05be19c2530c3c5067d297619e8f510535293e33f86e2949725e43194a49860e0b52521c1bf021929062fb8680947f076c0854a3582f6010402e4a2f8872095612a85ae873b10ac1ce4a2385c20a6250dc43720d5285e1e08f7a94230f0419f4a0f8822032a505c15d021915162a08545073e15624fec43920d927ae0f1807493cb0ab414d439d873a239a4f0c1dd0ab1277e1af829a93a70cfc2fb86b0938f1ac419e49bd840e02924bac40f0b2125ce19484e702fa14024b5c39b12b310cc14a494d895e274a493c5a30a7d24961b6807f035a01e2491c3d705ad246e0ee90410ab214c44fc49198a6e410248bc37f0a0a0d2a24ec1e5093924561ff89791eea19142c380bf03f605120b7c16f09ed14f621a82550a7a16ba307c60f1f45013e31085d3009e035a489c3ad0ab124461eb890f8a0e0d32484c4fd09dd23ce2018409069923be27e84c8824f049c0ddc1bb0215068e0d1900891cf068c48b48dd8346237223bc1a31f150a560d18476841b068c14a420b83ee07ec5f941a9841609dc10641a783520a040d348e386e20a9a28ac4690a291fee3fd8878904b024c41248d183ee3eca375c14b1f85138637584e08dff19fc37f48cd8a320cfc460c6af0dfd22d60fb8f22913b195c0c648919e0e0a6a446c2470b3d222e1aa8704910b066c4aa484b86be3e9a423c1ad06da3fc2422c82b10de024447c4805916a201404888468fc71f8c42580951089220e39285d10c2522060ea83990a9a13e4389c8ed0e2521a60fd81388ff7241404888348fbf07dc32947219e5a03da312c50d0c4a03da32dc3c3067d171636586708b870d5414d446f92b211ba2e0cf1f031516fe2ca88d08b37054c782455d87b20b5a292c55f10d113661b8871889af172c09c44d18a361672239c0d50baa1162237c5950a4911a636386d088c307dc09c42d18ba2187a149c19f01ed0a360a08f96850f12c4329427f8cae3c9a120c6eb1319068e3ef85c30b8216fc239846f12e6277c15e827f0346156c1468287095e283c50b85491232157448d41a384fe0b44237847313be0af4234846109b2068c5338a4906ca0e0c44188ef121d068e4b989df05a209fc26c8721051a068c1208a4905260c1c7ec4291913a13da120c4d9051a09fc26b829101f611bc23989df057a25cc2e285c30b7e11a4230836507061fec48789151226244421085490a961344242859b11161cd4082865b11c609040db47fb84fe25cc4ef82d109b21c8414681a306aa282c2558a5d060e000c4b5472188de11cc15e85c308d2293c5208a4b149215241b288c1147d136613f84d705a2277c4b985c50b8616fc237846908c222045248365070613645208a3f14960d542a48925124e248c243852311223bc447344d992e6277c168827f051a068c7e984ab09b20c1c1568720834711bc23982bd1ece068c7e984ab09b329841568a4283473d9c237846908c20a4c52483650706068c52e88cd0ff5068e230846f070612ac0d1888512110a4e50d84ab14d909fe4ef84d9051a0a1c13f8f6711190a1e7e984af110109fe143827f09b2081c146846f08e6277c15e85c10b7e253414988f50aba23ca4a6c88d060e13644ba488d851a13644ef894d110222324a6c4a7095e2842446c4d905a2286c4468a6c852317142df829104fe05840af830709d523061aa891289b30a1c13f84d88ff70d5448744d98ff63f54102428d85a2277c26b814b0b8a170414684cb05b625343688f0d05321364460814113d525367e98f9a851b25cc26b8291051a0a1c13f813b129a26f42e3819913c1253609d900a85a317142e08291050e0b440a484ca85a3279423d89c713be27f426b814b0b8216fc16d894d0282298c51a857905a2288c7b384ab145d298e4fe84af13d529262838a64944725cc4e385c10b7e3cd43688f1f1e5a292423d857b03d23c9c5114a4992e6271c2e285c1098e04ec7b18a22942b129c23c4a05867a06647a0497592ea000c52749738b8a16fc50a8a0514d213ac183897300062922519c2db0531281651989df1492298c156888d8956135c0a585c50b821b544468f03140929ae1aa871894b70b847924a059e2204d24f8c9790cdd27be1a889d58cee0a6a4e9c1f71e41273e1e08340938b0f047df495b8a4e25663838f3492ab3ca40c5494983320622477ca5b06aa298a467c1f7095e3cea465c6850d921242464c14f1df9230e0a08ffa913b23b439b489b8cce0ae2440ca4f146a0ab453344d789ae1f7e2e285c108e611a414882870fbd135e83885c50b820a4414389df1102052426582db09ae29844ea88cb022a043c08489f089af0a1c148814908de11cc15e85c50b7e23247e984d91182050426b889b11392306148828d050e09fc4e989c5055a273a26cc291051a0a1c13f895912aa0ab44a444d789b217142df88c109ae230a465ca11145e290c53089d512b6050415688ee919317142df88c909b2232c26a88ce93d71b5423c8f030cfe04d44fe8fd30531277e2e285c105220a1c23f89de910341c417785c50b8216fc148828720de220408789e508f627ac0a484cb05a215e44f78955139e3bd450249ef93de299c507895913a6129c26d49ef85220a34143827f14d63dc44f789489ee327bc4fe8ef58956136e0a084da94d70a44146828704fe))) (q (ReplayFast.packedGroup 6 0x19841cc85bb034a02cc078877701d6218402780e101da05b40b388b7118e02dc25e84e50fba23e431183ff0b120c7421489f084cb16ec36e854f120a1c5c25d8fe702da22da11fc219034a02cc078877701de013c238828b01c208fc49b855909021e044808675210d086607787db03aa19840e5836508e2246a0d2c0ef0fb611c40d281cb03aa0d9448d8660834b11ac07787db08e20694030836b11fd0786283847c834b03c43bb81a5116e05b405980ef0fb6013c07081e108a211241cc88370cc2185411f827483c303c43bb81a5116e007c0b680ef0fb607842258fb883c303c43bb80ef0fb6069445b860f106d0696078877708e20a2c14280b70fba03040b881751112240433a86610a1a0692060c0b70fba0ffc078877701d6218423184750182240425e88f9063a00840f085d10d3a0154172802f006a00dc15f88c711f6139c18541e181e21ddc05b87dd0182240425e88f9004203bc3ed828b050a184c7d481a5834a235a060c3ff0b7202cc078877701de1f6c0758861009e11c414580e101da20cc19186610ab208fc2408fa10dee1be447685ed1fce204c0e5888906ca127484a88f10c460e5c21486c2816f02cc078877701de1f6c25d84c3120223e401083fd016e184c06081e100be235a0f0c28b050a069205bc0f10eee0c8c0ba846308ea174434e88ed0e4a0b9427b802f05f20afc267830b11f502ce027826504ce087405b82190166088445b88d7120a12ec48080f10eee0c8c07787db08e201647dc85ed07321bdc33084fb090207823c0c17506461e02416c0ed01e21d6440f804f02da05d440384bb105303ac0768831012221d2409c1d300b202dc7f347fb88e20a2c2ab80f101de12648434661809e198448147dd809e03ac07687fa8eff11c4145828508d6018402f81a506d223523bec0911021198607580ed10ed0d9602780eb01da238442a80931025013e07580ed015224f423a846b216e0bb41458471132203ac07680a9216e26843bf85030aaa09f4142828f0a0e269c4d8855b126a03c4070846b01de266c1b282e1121e23dc48f877d105221b43ee829d1242085420e83b3003e08e41cc867b03aa013c3308f0304ea12c40b381348eff26442bf80eb01da02a485b89a1136211c414580f1135e26cc2aa89f908fa26b4260854913360b8445e877f003e20b24d7c9910b0203ac07680a9216e26844d885a3135e12a44cd82e1121e3e9285bd0b705ad42e60a085c6a0a311c423180eb01de414285bc0eb01da02a44c889b105b6266c487829d0cfa1ab485b857f216a160285bc28b01d60a14147827d01de141c4d38f51067942d625f9006a16715fc2be850313f9243e1458285051e09f41a88355121e269a464c4ab1191265e23f84fd13f242c42b984c4932303ac07680a91322265a120c4a7048126d6282837f069d264607580ed015226d407580ed015212bc79a8f1f133207dc4c850b189fa13b2857c30705b126464d889991e4e2642856c17509ed1b9e0ba83230dcd40a61cc9028a157165429550a98d7e175406a46618472013c33081fe9f230f04789487b83aa0e647c845258a4a15942b0887a8a4b149443050a792f2161a845c6030bde422a852c46308ea0c22851c4590bde015a446c429111942860678a6481a7034c19181750ce609d405a86011f45034e0ba80d2906705d41cc81d504424284069c0d301a209d42f686011065428611083ff064605d41cc81d50ce6116406785ef0e4a02c4287423f81d621840768247047e188c84a88e0a11b18042f683972119427e23880eb03a6127441f509d88e20a2c39d909b8b3a146c2aa509988e20a2c2998554a11303ac07682350476215c84a86229e0f074c0b882751e0e17b4844509788e2410284ac4710a6a4102849c46304fa42462d985b1211f140c2bf508d8642422e7d1908981620162783c1711e0d421e24b801c86eb19c435c8374a10b03ac0768097012a15943fc508381e203ac3b1817510c5420607580ed10ca024c411482581d603b4412483581e203ac3b18323062e218c271885c8f1b03ac07680ef0f1a024c3d148338e4a02c47d141ed81e2038407680ef103e20d441987590f2a20c40f681f30b7207540ba83231fce1be427b48779066024443b507f81220ffc43c507d81d603b407787af01221e522e2c5bb03aa0e642e2854ca0f7015c2e885d6a0f319640db5077839641d681080d8a0e303ac07685690ac21fea433c0eb01da157c412c82510cd408e0a79022a0df12a40fc83c71e02165434a4c1186da2972603cc0718220d5c6ac4c0786aa0d64603506d828203d2013c0e501d2009a833c0a32017101c06450098712107c22c41e183c215627fdc1c514153fc61188fd982ee05227eac5030b013f4e16b832505b13f0e36486269f7f01ac7d9c09503193e761ab829b0cfa1ab47c5496b895611e2479c3250a0e23cc283903712d60d327c5c357067d3dee0a08f3901f23dc62f9862a9ecf168c2754f6383d206327a8c36d00ed16fe25385be9e8303ac07781c500e93cbe23880f108ea03bc15e801c9e533cbc0c64f23832e3c8a78bc19703193c467f484b11e2d3c1e7d185fd1f753bf6214824701ad3bd6030805f112128d61958a3483bf077c0eb810a9de30f141a04a6d880e032a534c4a920cd299e0ba832309f129960ea8399010e) (q (ReplayFast.packedGroup 6 0x47441085bd1f421e0437b86f90c0218dc040811f033a07b60d5880e823b118c23a84fd0619034e07880ed0eae1ff40b8828b08e2156424080ef0bda1bdc27d9087104101561458471006a1564240804f01e203ac07680ef012e1f8402a90870fe9015607580ef01da013c01a80970f0603c43aa817103a60c8c7d086f70df217b431b805700020472018c04f006a02d414584710ab2120402a849d01a603c407580ed0eae1fac410817506463e8437b85ed0062015a069c28b08e200d42ac8481009e03c407580ed01de025c3aa87830fea1fb40ba83231f420e5c37b85ed0cce015c00182b6816b03ac0769081012e1fda02ac471051603b402a86751045015601a804f08e20a2c07580ed012e19d43fb4035809e11c414580f101da015440f8759006a05c40ba87ff105202d433a8660816b015401a80ed04d603bc3ca8399010e015401a882d0fba03b4078875902da201c027881f02ea20a425e882b07f60c74133827301d61fcc07085fb0bfa25e43388587084e02d441740d181a23ec404340b9873207547de40b7a16a0b5a01ac0ed01e201543ac80eb0fe600c401a828508d602dc2ad8590816f11c414580b7043203b407880550eb202e40778a650f2902de07680f100aa1d6405c80570bda03bc3ca80b714ca198205bc03501da015440f80eb0fe608e407080d303da09d41098211100e204426080b70a5a11f20f6c0ed00aa207c02780eb0b7a16dc49c88290c4615cc25a847c81a703bc07680550f2a072c0e788151022425405b4035817203b402a881f009e03ac3f9823901e21d64069843f03da07cc311803500ae179411f873109a108fe0768055103e1f7410b85b901d61fcc11c80ef0f2a11c414580e10bda09d40ea82198aaa198201ac0eb01da01543f980f10eb2118c23a802f006e20bc186805501da03ac3f980f10eb200dc4178035101a013c0f9862301a607b405c881f099e139c4468291105107ce07680eb00aa1fcc078875903e620bc10c8035101a13a4849421980aa03b43ee80d301d610fc40f82170b721fcc11c80ef0f2a038483b8815212a19840ea907483e703b402a87dd01a603ac21f881f042e16e405c87f3047203bc3ca80f10eb2038401b9077102a425433081d520f507b63ee80ed00aa207c02781fb0b0a284a069c0ed00aa207c3ee82170b7202e407587f3047203bc3ca80f10eb2013c07080d30ac2188c05a882f006e109c83b9029102a425433040b58ab6118c13e80eb01da013c3ee8055103e158431185af0b62133c238828b016a07b42ac852d13f1034e0768055103e085c2dc80eb0fe608e40778795009e11c414580e10b0e1c8c39787311fce072c0ea88150cc242543118429213502e60768055103e03ac3f9823901de1e540788759009e11c4070845508960c741918317108a20a441784bd09721f7440480b50b0e1cbc7f381d3039607543ff88150cc212644f040b5809e118c07580ed04fa156c2b080b38c46138c2d84055809e03ac059907d012202e406980b504be07cc8448661073201543ee907f0d9a085639481478bfa021a02ac04f016641f404880b901a602d48448661073203ac076823b0c4608dc427823510ae07c4078876d042a118c0708475028e20a419182190fc6130c437802107fa08fc37b85ed0d3e174c02a82e505ee00bc15f887109d20c2a11fc0f101d61db4191828f04fa13ec8568485099e20fc0b0c10502c10866191801f028a19242f68058828f03ac078876d097221bc010894281a703c4075804f016602443b685bd0b7220a443c84b910de008449940b981e203ac02780b301221db423180ed04fa05b40b381750fc6213c41484bb0172139484840b981e203ac02780b301221db40ba882901da05b43f184bb0fba15f42928a1903ea28aa05ac0eb009e02cc048821520fa0384076828508d602d4220838d07320e5c439866110d6426484f86231fce42742ad859120e102d6075804f0166024483e80ed016a072c0ea81cf10ae198442990950c4602dc3ee907f20e21b3439687230e6202e421088730a6e425a05cc0f101d6013c05980910eda03842e983230b3a20a428d87fa816f11c4142846b11d23f542c840b581e203ac02780b301221db410a907d01c2175c7f38f8704ea191c34e88ed0e5e3dd4300908d01723c1c05b80d30ce602d47d140d3809e02cc04880eb107e21ac078876d042a11d4147843f01a613dc414849b0a02051c3ee85870a4a138c272890b10e1051e07880eb009e02cc048876d042a41f407684bb09721f8c437801f028e20dc77a82e681a700bc075804f016602442318475099e0bf41868870816f038405982151f0e02e47f3872f0bae23b42e880f101d6013c048876d08c603b413e80b700aa10fc00f80210fc6211426184bd0fba20a42c390ad0ab6149426785b0817303c4075804f016602443b6821501da0c741918845105212e425e87dd0fc6007c48a40b78bae19cc2e880b900a902ce07787db047e19841cc85bb043202cc078877701d6218402780e1016e24040ba83232142034a05bc0eb10c2013c23180ed08ea0a3c13e80b7048e090c31188c709ca14040d2c5b10b66030628189f8816f03bc3ed823f0cc20e6410c81a5016603c43bb80e108ea0a3c13284810a0202dc06088b7003e25721b2c3ff0b1102de07787db047e) (ReplayFast.packedGroup 6 0x7e23180eb01da09f40278035003e025404b80b30c46020402a843f088610643f880230ff2085c2c3872b11da424407680f101d61d5426784e3215a1fd2011c0eb01da013c0598623006a007c04b8095010201541de8443087e00c4077878303aa03c43aa85bb01c202d42b990b508fa1fbc26087e300460b94350894303e202da05ac28508d61642040c28508d6156c2c8908480ab03ac076804f0166188c0188035003e025407780970f060e6407887550b76118c070827d016a097411b87e5023a01543fc85870e5a174c19183170fea1fc427290b30b61015601885bb009e00d400f8095012e03ac07780ed0f060e6405a825d0166188c11a87e9046e1f9408e80d10c9607c413080f10eaa0384147827d00aa1b0c47680d30fde047c3f184bb0fea1b9c04080ce823f008c0a240d380aa03ac07684b901a61fd208ec0eb01da0a1423583f107de1fe43f790b50b21034e07680f101d61d54147827d010213dc067c7e1099e058205ac0eb01da013c0598623006200d400f809501de025c3c1839901e21d542dd846304fa02d437c80cf0fc6084c0b680d108960fc41f787f90fde12e43fa84f7099e42d42d840d18e5e03ac07080ed08b2161c02a87f8819f03b407880eb0eaa03840678459063a0c8c3f784bd0fe9033e07580ed019d02d6018804f006a007c04a80eb01de03b404b878303aa03c43aa85bb01c202dc3f180b5019f0fc41f787f909861fba05ac04f01da03ac01a801f012e038401885bb012a03c43aa80ef0f06075405b87e30166188c1cc846304fa02d43fc84bb09821fd437384cf200e16c205bc21302da3f9a05ac031009e00d400f809501d603bc07680970f0607541cc80f10eaa16ec07082170b0e3f9c396817502da174c3fa87e3063a12f43f740b38062013c01a801f012a03ac07780ed012e1e0c0ea839901e21d542dd80e10ad2106c11d80b30ff20fc410b85870e5a1cbc2e98fe7063a0c8c0b687ef0fea12f43f140b3803e08ec01a8031009e025407580ef01da025c3c181d501e21d542dd847101c211d405983ef0fde12e426187f50fc6084c3c0848109060af43f640b3809e00d400f8095012e015420d803101d603bc076878303aa0e642dd80e108b2180c07580ef01da021c3c1405581da03c40758755063a0c8c3f784b90fe9007e027803500aa007c04980ed07da207403dc47108d60daa02ac0f101da00d4027801f01261d5c02a8821064605d420e80310f1a07541cc85bb01c202d202ac0f101da00d4027801f01261d5c20e80310f1a07541cc85bb08c603ac070827d01a2015422c85d30bde1cb405b880302da02cc40c84b900f62094404855b0abe19cc31182430b62139440540b781a203b414582850976209436081ec816703c4076875702da008c02c407b81a203b425e84b91012161c4124055806a013c00f809301da02cc3fe80f10eae00c43c681d50b7603ac18e83170642206440d8817097a126c401807b02da188c12380cf00a902ce02780350126034407880ed0eae1074018878d03aa0e642dd846301d6038413e80b7063a0c5c40c881b09722094069855b0abe02ca069c09301da03c43ab80e10f1a107406880b7063a206425c8825097a202410a858681a303b41f883ef104a12e440c40b782e202d606890a280ab03c4076875701c2112c18e8819097a12e440488251fce1cbc2c3401f809e00d407880eb01da1d8c3f580550c46034c067831d0646216c43184bd09721f8c2be801f12bd01560758055107a03c43b18031006a013c231827d016a0c74191883510b6218c2d985b10972423a05ac78d01d603c43b1817101da1fac1f981d5073216ec070828508d6422c39786f908b20efc20c86cd10ba20942c885730102218c4fc807a810312147d0405581d603c43b1804f01da11d41478055210605b40b387e3109a12f442d831d01a602dc272850080ab00d407580ed0fd60fcc07887630062013c3c681d5073216ec07080550c46106c0408859016a033c069831d06460c5c42d886310ba12f425c89730fc62094426821d0b0e091483240d3809e00d407580ed0c46033c20d87eb07e600c43c683990b760384142846b0ba61cb436688250b221604283877f0a1d033e142846b0ab6164443340b581d603c43b180e10902126c06740818642020202ac03501d603b43f583f301e21d8c018804f0f1a07541cc85bb01c2015405a8481016e033e3798862816f118c13e84fd034902d607580ed0fd603c43b180e108ea0a3c05a88630a0220d404040b581c20c8c040d08b08b10156075804f006a1e34018846304fa110c20c841710ba217c02a807b10c602042d985b1214a14e405b857e810303ac07687eb01e21d8c0ea8399099e42b484586f880f711d414784e30a010156075841710be110c231827d0902015427d886309fa16cc29c89f880ab1204075841910ba0efc07687eb07e61e340ea839908c60a14235827d0dde1bc44bc86cb0d9a1534412851b0b2242d44fe89970b6500c602780350062025407780eb01262194238828b0aaa15644fc85310a5e01ea018c035009e11c414580f101da02d42ac803100aa1e343ab8081019e0c8c1908821092e205a067c0f101da1d5c3fe817101a6015a040c0f101da1d5c3fe817103a603ac3f5828b08e2156424080e1050a00bc01b80cf1036)))) (q (q (ReplayFast.packedGroup 6 0x3e3432a813b0cfe248a122c6b10d0209125e9c4af02712e9e1b8895989520bd423c87190c86409414b8f24921f243c4ac4b6b89fa127a5a6c4ab21712cde0028d14938f0014689481190223e2a431c35510c6271a532c4a9102928ce1568a1986e22972509c2d90aee13aa4fec6b10d0227c61aa82448cbf197c0ff49eb8552151c252406781ca019a4f2c3571321019e073806685ef0d5c17b49b380062d520acc1c102b204324d8c8630d6126be0018b7e935b0dc419e49a7860e26860018b8e91ef13cc47b497980022f4a2dfc3710b7d162630d89790b11266e183891293231b4438c8f0d1f5525ce4b98ead0962385a4b9c4af095a382a4afc95f1d8612ac70b495f895e129c708495d878a3ab236bc3711de212b436b495986ae1ac434086db1f160b1414e4943886a16aa49ec4b1095237d249cc4fd094524de25686da926b0d4479c493386be4042495c84d1a6116ce25484b11c4d096e12d85b2924f12ac26b49239eb2133243cc4a710f1248678f84ab1e69247e7b2900c92270d5c16a82d905b60ec4489491b8956408a48cce2109563b6248ac3551db9244e7a98f8a921f065c287490b83ee1b547f5894c8fcf1f9c0c54903920638b42538e26920712bc2558ee69203240470c84ad1c59240625784b11d9d23fe71184a71c391b3609486cc91f70b840a08f1091f313742b848f785b61322478c3c103ee3da2474c199111923860fb8f2291ab1adc1bb48c781fe062a13ac27d08d60a1410482749183066c13246618cc203da45ec357048914de29b86fc911b143c36d4889878a21ee0fd8fca90f33cd438390aa90ef3ddc06c85d50e750b361e382cc849f093c2d94875855228ca439c1f503f234ea438c00116b921be0008ba690db11fc752486b8336359a433c001179d06e60dc8584897f12fc2bf44d783ea3c8436d810109ad219625886da90c73d7c32b84f690c3043c390485f86be3ce242ec4a90db5216e1af8c3290b311fc7184857896217e235ac6170d69215623f8eba8ff7065c3fd47778eee063a429c4a908f121461ee82d6909f067c79c484d895617e2422c1f7031d1c263578708907f07d477c483d84a2057a122c29d048a0cfa41bc153027120d60fc8e168ff71b6c4aa8f5f0ff51cb639686da9067160c28c45e589621792418c14b203d20be177804a8c7f07d436e863f1e4d20b683c872290571b44414cf0d0efd209623f8d8490470ab41ab89d480cb039407380649043008c7db8086903f11fc6f0481d85420a6240cc0f90262063240bc4b1102b0f0c23c8f1b0d5e204e15286ec90231abc25e480f88fe3b8a406c47f18e9202e23f8cf2901311fc769480786aa196a401c2ad1c351ffe0018b748ffb001468d47fba02a1bf23fcc00519451fde0018b768feb001468e47f386be12223f8d02b00591fbe23f8e748fdb11fc59b47eb88fe34023f4c11520d91f9e2f8864c8fcb41144b5477d86ae1df23f0c35706aa2a7a3eec1990fb707d43cac1411e511e360cb8a9e8f0306640cb8c368eff0d544f2477d86aa30da3bbc09f0c1619523acc35f13a91d5e23f8cb88e5f065c07c472d9ebe1bf2394c3dd05b11c5e0028d208dfb065c07b46f9800600145c246f3800a345a377c47f1d351b9e7048ce103ea393a36fc10d03b20422311c62305ad1b760fa81368d9b042c82f81088ceb0714085467386ae065c7d3466d832e2552330cf7100d119660cd80688613116c23383088c930d7c7d24647821e3fd231bc35506ae317a311c2db121918561cd8366877b0ef45ed84af172d183e15684af13a918061cd836a8bf712ac36d424d8382056c086409784960932049c093012e1f9c04a8852812f025c3be4093901e235c04988508bf307d42f6c6db1e42172c7da45e583ea3caa2ebc1f50319171616c8fd312b117060dc89eb02150936126810c8b73119c236836a8b23168c2bc4585824a042a2b9c34b0ae60d3a0a3c1470c391606094810a89f713ec5a88197176115ce200836a8ac31a0414e455f835a041a2a0c0f70a6f170431545258d02143e7af8657097513ee0cc819f168d13de0cc84ba89cf2ea42588b9089133cb478686c701ee0a6c244851689a3400428c44c3878607d47a544c187860b3225ec62d0caa12ee07b810f20c2062a250d01301ed127611a866c893711ec0e285a303da042c2a0837b092a07942ac4485800a2f1a15ec3b105791026200840905ad11c60cc889088df12c4167445583324152228cb4d09622d12221c2ad20b10c2e1858b72883b0f5c49188f305b10ffe07b8f2d0c9a3c9a1f8c19901ed0fa61a8891687cf06b40c443bd895a12c45d1430b800a2daa17ec2ad13a90bde1e084ad1e910b9e1b681ad0a8e150a15ecf5905ad0a460fc83c51e8509d61f1801e84cf230428b426583f20f147a5426185aa0b6416d83b11ea9097e7a4825d9f4a09161d882db05ad08fe253846e843b16f437940b981ce02e210cc0e710f5085625886fc8423106c36f41f381ce17120f8c3132011008e1cc802283db140c7bc41a58a06249a0cec4b1059505861ff86cc823f079c489411d873e2462069c40d125503461d8836d069d033e195805c816f13f425040b587ea0b92059c3e908b60f9a040c1c5021901561ca84830a99013e0b484f8806b05e4128810502bd00c604381b70cb217e2011c1d50a99) (q (ReplayFast.packedGroup 6 0x12ac81341ab9f2e0d7c31741858a0616420bfc28f050a05220bdc6ff202105de363905682e7034c08682570419046e170868c81e70ea482040e1874a0d2a069c10b02f20432067c12102aa0422064c3a1074e0d2a062c1fb03ee321a051c39b08160a52050c0a119c6257475140a181423adc1e38ce481430f0c1e08cee80e30b041f780658cde1af41e64027804e01b4038821e804f0194038802701ca039c071878300e61e4c07280e701d21cf422b8453001600344c587850f1e1e5c24380a10f0e132c0a0895708fe128a050c98b0f2e121c0bf80cf0f2205cc14f86f70cce0ada013c0e501ce01c4074873d01c61e0c032802f007a00fc3c4879100e61e4c005800d0f0a1e3c14f894f130227240a08787004e05ec2ef8231045217cc3cc878b00ce03f40038723043501c6038822b03ae06aa038c51100e2113c138826d04d2039c07480a1018a03ec07082250466034c06487470e861d243a0875301e6028c08d87510c66159485340c982ee0384112807100e6036c06440d381c2089406280a10a22019407380e9020a034a0bbc0e10466089414180a1018a03ec288806501ce03a40bb803501a7002c069417780e21444227827104da09a407380e9014606143a387430e921d443a0875301e6159431a40c580e205dc06281770a2201c4112807301b6032405180c7081a0d2414440c9814214440388065007a00fc00580c7001a103420880c901460b4c0ed40c981ce032411787c882ef0284288806501ce03a40708283044a08cc41e818501a50386038807304c60284288825301c2419c10680cb141e1034209834902ee0a2607380e912fd098e288807101ce03a4144828120ce031403980cb08ce103402e89d2818b036c062422f81ce098c09787cd0f960a5c3e740d38e8a1d0c09787488143038403882530a2208bc2e7906701ce03a4106817f0ea2113c13480d3019603143a68413011e02843a987490aca161c03987230e9e1aec20345cf85120522288c06d00e1076e07387c70f821f143df87bd05820a7c51b40c981ce04bc3ea87b90fa21f643eb80f30de101c603280c900e2038c07385cf0a22076c3ce4511845e05220edc0e301ce03a439f800b0f3600343d280e104c61444061822504561e8c05687a1025e03cc3cf8977099628d43d887a9066e076c3d58e9b0f5a1bc614f89c883b703a407180e70e7e0a5c1ab87a713a20f640ed451181ce038c074873f001a1e940658a0f0a21173e07480e301ce01c439f8065050605fc3ce800d0196098c50787a50a2310343d382970f55132e138826d090e173c0b941db86620bb2038c00900e1061602e898b0662132a0bdc17f029105de0c284ca80e301c40ed80c900ca03a4071817b0ebe05dc061822f044a08cc115875d0ec61d8428883a7001e0d9c3ad905b01e6276c0fb89be8c6b046c52585868a23038c07487610ede1da4288800f0eb603cc4eb4407889e111c2b283c986760f2a0bbc25101c2032c507817d041a104c0bb84ca82f701c403280e901c60f240bd80110ec90f2611782250eba04bc3b1417b81c603a43b580cb14da10343b483490ecd0326064817b01d2038c062822f00121d720bdc0c901ce038c3ce822f01890326064822b01890326063840d019203a40718071131200243b4876b00221d9c3b240c982f6019407380e901c61cfc3d0805b0c6a1e8c097879f04a228d406480c7081a10443d587a701c6039c11987b504361c8c39586bb0d3a031c16d80e301ce08cc3da87a908ae113c223840705a61ebc1608565130e0f241ab82e28193038c07387a901c23b8c80580c9041a1e9c16987af08260774160875514a918d611280c484c7251c0a089c282f705ec004817b01d2038c03880c5018e1dac119822b081a101c3b787610ed226243b685110676297a0bdc0e701d2038c39f817b045e241c23380c882f703a407180e70e7e019422b827104da098c22380e10f3a1ecc3d1812f0f3e00d4128817b02c6057c3cd84cf01f62764106822b0f4203cc08d8635131e1cd437881fb0b3e05bc3db84e50f61276607180e70f3a01940eb87a101e6263c0fa89be8147028c20380c693a70d244bfc97f0e99153e4ec854e93170cdc76e476781d2038c20884070ece1db414b833b1459262603880c7080e0d224bfc97f145a26241af8a5e92ff262c4bf83591461262e1aa8357131526ee20680c68fcf036c7a847b3844a3df2032c06513ea25f40cb89ba80cb06b44fa897d0fce01923aac0e701c61ecc3d0421f81ce039407480e30f0600243aa416b86b2274c79c416186b20a4c7cb8f3900d614640b5821f028a3e140b048c186b223027a1c15b14853c8e200842f05293c467d9833e8b8b171464c8c8f078232322e2cf83078e0f146b6440988121712783c6e913193be677c8dbb1b7e0d6460d4ef99df2413c6104ef986be0d5c6ee4ef588060b52771c41101913b760c2805c82fb09440be820c96d711fc5b545c587361712769c11701ed3a6e200839b08560a5273ac08d00f138760018d9489d713f42754de180062e0242dc35510b5221e2138886843b03a410e488f895e223a335c4af0cd521a62578868816f11fc05b4223844608126c2c3070016012236ec4ab0bf6172c36e4d0189623fb2143c1f5050d27ae09489ea85cf0d540cc8517067a0b9c0c549238316) (ReplayFast.packedGroup 6 0x5c3dd801b04662004113820f050608bc413802f003221fc0e9837702e2017a1bbc8a110020c742e680bd071a1834455861901250c760488095108610c4456417180360daa06ac23901a9024e20a88a1086e10ac4218093011308e406b401b846608c41168801044e2284107840f0b1a102c20288a5115a02541b486110c263dd42fe85d10036005c40088a90f760064044887e803720044528377114222b404a88a901ca1dc4010831d00361eec5458aa312760e4c33783b907762a6c2ae8a988037006c02c817110fd0dde02f801b002e21fc3b88021063a05c402c4369817e02f4010805f002e1dc2138c3a30756017a0a3c231045a09c418a88a7044e228411c8233100202441f5844907f20fcc45488ad085a08bc1d387bb03aa051c06a42718462089c11688a1047208cc400809104ee117c236836907fa0fcc45288ad04e20cc4197832511461dc445788a7090600dc06b861f11da299c26784d5116615d42d84369861e08c4113822d114208cc40080910b7603941b3854f0c3219941ca88a3065a0da445243678b76039445483910bbd0c561188227045a228411c8233100202442dd80e5041e0c54455837706ce18347ba87310c321aec06b80370ee20e6c45483910b6a19bc3dd8313002e228a1cdc231044e08b44508239046620040488289003e22b421a88b306fb15a42cf82f907990dde1168231062a22ac119880107f216841cd88a886cf08b41188227114208e41198801012216ec10780bd06ce22a41c885cf0a6e1dc21b3c22d04620c54455840b0736007c1be8366862b08c4113822d114208e41198801012216ec072838b01aa18641bb8665062a0c442c84603897222921bbc22d046208cc40082271142024411c80d50c3a1ae41c5827707f20fcc45488ad0b4211741d188a3053e0ddc28d851d116615d42d745a1846208b4119880107e622b41f5822f0462089c11688a1047208cc4008091085610bc45588b30716147430185a10e72188406a46038462089c1168233100216ec07284d5115e12e445283fd0622177e33286190a9d0da61188227045a228411c80d50c363dd42ea861908da0c3c23382331002039410783fd017e00843b88337066a0cac45788a3114e16f40f8866511560e541cb88b10f76079c1bf836881bf024404a8843115a10c406f45cf846208b41a8800900bd1726118822d06320c7c2c8c8a50acb12e4457454f914208e404880d480c70c643378f75017e008402e877080bf017c3dd80611151017e031805f0f8514de0718317006e14da1bac33b082e0dd229bc42710f9079e1d681e70aa9148e291859c8a670a7c1bb439d8a66406a191c3230739144617a814f1ed1132e23f8938894715c409c8593029613c224ac3c1096207dc50b833f0d563c0c7b688f9027111d61cf807883bb07740e3446b91a603e2231c1f517d9115e0028d3e88a7301c6a98d7d06be3032227c85b1c020d64616441d8efa3812209cc67032e398a208c6410c1602720e8c1d10d8214342a744099896066463f427b86220b0417f414984f60522203c921031909be20c831100e10106137803f00822102137c849007a22620e7c38501ce073c02f8061115a22a44578417074a16f422c88b10c06075404341cf870a039c2038417039e11642de826f117202542e641cf8c2e180c41d8fa3039e2282203c38508ba039c45b88ad117623140e785bd0b9a3e8c04780910bfe180c3f185d103e2037c45f802f007e1dcc1cec17500ad0bb606d807682430484092820c856f0f0478d4295800a028e0008b94803f007c051417d803e05f2147c01f08110a2e00f8f228513007c74d4173803e05ca142c01f083909f600f839c84eb007c47941a3803e068a138c01f11cd098e00f88dc84a7007c7ca422f803e0a52106c01f041908ae0018b6c837b0e9408f8559037a01e20f2c1c50216150c24a81e5074a1562114c2f51e0108260a085c920d90816177814b1ed1076e1708fe882ff12b47ee40f1828218fa077c60b1e9903b634b819c81d706642a040a586ae297203dc3570e31007e03d801f01d603b4142827d014e081203dc07b01de03c40528a1e81e30f641ee8228814b01ec0778a27128a27dc1d880eb01da02940f488fb138103be077807b144a41447a0800513c503be142827d040a01ec4cc89f7128a03bc0bf8a27128a03ac076847508d6287c17682e1100a05044e040ef80f603bc4cc83d7145601ec4e08141125903be25884af144e0f5c515407b81d603bc0ed80f100ea06b44e58a01045e01ec51c84b104120f6c4ce81f5045501ee142827d07ae01ea117c0f11402272c07780eb00ea06b452681f7095e08ae387814112a103c613180f101d603bc11780750456094c022422b81d603bc03a81ad04c63cbc087822a84c708240ed900f068e27e2104c1db04fa0a1403dc01f04c60824283807b069908ae001822a84db065c29b422b92c2258c115853684c703ac07680a6845f076c14580eb04fa03bc807807506fe071a115c961032e258a0edc22f045641447a081da8457098c828822f01d603bc1158075038a0a2c142828f04fa2392131c22f20a23d0400289f284a70414797422f930628f4522822b81d603bc03a884700ed08a611480eb01da0a1413e89bc8453118c13a421f87623bea10dc4b10269076e00289ec83af))) (q (ReplayFast.packedGroup 6 0x20040728277003e22ac20f858b0ce216bc35c851b0a65018e13b858b0b610186118822d0c06006c2c7822f00c208c411680371162005c45182331002018c2148421108622ac00f83a11152017c14b8073113e147c62a4063846208b400b88a30632006c11388a1047600dc4588395012608cc40080e50cca1cc403184cf1eee147428f88ab113e007c1b380731085018e0318233046208b440080e50036024c00b88a3006e22c41ca83190cca1cc42c7822f044e228411d82830a0212040428f770a3a01c2042c231044e08b445085670ab608cc40080e50036024c00b88a3072a0c64361869d0ce21a1c141820f007e0b6c2ca81f301aa1eec45583a711520a5c15982e3053e3c6a031c233046208b440080e50036024c00b88a3006e22c41ca83190cca1cc42c7822f044e228411d859d0a3a22ac00f83a10b1622a402f829718ad00fe18c80e5012a15a4137841b00c6229c22c802f0c2e175404480bf1086008401f877080c308c41168017114600dc4588395003608cc40080e5044e228428d8061045e103c20584050151018601b801700c22dac030848108ca146c1188227045a228411d8017114600dc45883950036024c119880101ca162c25c84b5114a11f418c8505010a035445584210cca1b0c0f987310d3a1eec2ce83a70ad222a4456829707be0afc17140d5846208b400b88a3114a0c6400d82331002007c1d088a90f76017c14b81f30b32315a042c231045a005c45188a50632089c450823b0036024c119880101ca3e3c21080719156007c1d088a900be0a5c62840618a3608c4113822d114208ec00b88a3006e22c41ca801b012608cc40080e50506140426784b9114a0c647c7842106f622aa01bc01b012608c41168017114608cc40080e5050212d401b8061097222cc2ac811f0aa622941c283a5073e1eec02f847d0a620c64455889f0842072c0424037896a11f4118822d003600dc459849910fe024c00b88a3046620040728227114201c428d85510a5e08bc455840f081610141c480a9914a22a44568319042101c6118822d046620040728281203615540f388ab070a0e943dd805f0842074c7d185fd0b9219c201bc4b504ee01c401b4093845a08c413b85bd0b6e16ec45788b3116200dc25a806100e3154480385ae80c312d4140847d0a5a154a01bc28104ee08bc2c685af0ab214b4249847c803708c41168017114608cc40082271142083c141845b08ba0c7400d88a500c200dc2db88b3087a094c21788a7115a02a416082d31345018622e8231045a0a041ca8389116222ac1c08554806f0c6418e841501ca018c22c802f0baa02244218431087a10ec45688b3114e15a4038401b845a08c411388a10466200418e8415002e228c072820f05b6006c3b88037108608e4030873b0126035422c831f0ac903561168231044e22841198801063a117422d88a30b6e22cc129842f086a229c05488ab053e267a049c45d082a08c4113822d11420a041ca8389116222ac2aa842b086a146c45688b30ad21672030c2830baa0224017805c806f0c7420a80e5086210f421d8437115a22cc45388ab0ad216dc11d831303e20e242e986630c2e1ce40fe80bf0a46062c01585db0c99006e16d822d0462089c450823310020c7420a8017114603941078321003602f404987bb072e018401b8843086210f421d8437115a22cc45388ab0ad216dc11d829f03e219c433286630d0e1aec0ff82b5079a12c47d2403788ba105422d823901aa00dc4538253116616dc23940d581ae187c30c85d10cca09cc02b4093846608c41168801044e228400b88a30642105407280d51086153c049816481ab1054218843d086e01b445688b31156227c2b485b704760e24399852281270c8422e841508b6039401b854f114e18641298433116622ac2db83890cc9006e19088a110020c7422e841508b60394306861701261cc435d8237108600dc4538253086622cc45585b70712116200bc20f045a08c411388a10466200400d80170ee205c4117831d01aa02fc01088a504c6105406f88b3087a210c11c80d702cb059430f40df841e08b41188227114208cc40080e50036005c3b88171045e0c7406a80bf0042229413184150b6e037c218842d04fa210c45388ab1dfa0c5418b861f0c3222c433285d1071a0c8c3dd88af092e047a06fc20f045a08c411388a10466200400d80170ee205c4117831d01aa02f405f8021114a098c20a88ad0ad2037c1e583cd04e20afc4558f89086e162c45480a906b2343a06fc231045a1afc2f780de84c708bc1318843087600cc4534263845e105411c8037114e098c129842d115622cc4568569215209c61e583cd06760afc7c488a881ab2284400822f063a105430687310c321aec049823701aa210a11bc415086210f421d88ad1166229c11d837c8127183435d86190e62185c4508801063a10540728093115602244218431087a10ec45688b3114e16dc11d85690b3a0c5c1e5836f08b105c61168231002e1dc41198801044e22841078277070a0ea41d5827111621eec0ea80b9005e3ebc7d180210bfe22940b2c5d101bf0c8c2b240b98b9a006604780de802f08cc118822d1002089c450820f04ee005c3dd8171070a0ea413888b103aa16ec2e6808f0122037c421803d0032225c43f823702ca02e20b8c22d0462) (q (ReplayFast.packedGroup 6 0xdc011880111520fe40208019017a184430986cb0d3a014c4578059114e0c940274059802e117c1168231050209dc212841f0832109c45988ab115a210c2ba839d00e616bc458889f0a36073402a4053841e08cc118822d1002006c45483f9044e005c01b82771142010400c80bd0c261a74197804f914a008436c404184ee083c1408233045a08c411388a1002e006c01b8023088a117c1878467100203940178041114e109420f8419116622ac4568575073a14f42d888b1113e133c0e68235009e22bc19784e5114a292444b802107ca059c04780ba809f05d42418f7280830c9419488a5115e008444188388047200401f880111520fe418780e5008222bc2de86c308b2174430b8323004602f2020c8a910020ccc19788a3114a0a5c0108a94806f09dc10782811142200401f88a907f20c3c072805f008222bc1998329065e228c45388a5052e007c010894b006e1162020c05f050209dc10788a1007e22a41fc830f01ca16f40208021114a0cb419288a3114e007c33286c30c321adc344854f108601bc455829f056a0d5c1b9401f883e109c00f88aa808305d42de88a907f2117c187846701ca00dc02c84590bce3dd405f808f0122025400c8843115a01bc455897b083e0c04453403f91520fe42368441071e0e441c98387114622c43dd88ab065a0c9c19a8333073a22944538771115e22cc11d84d5007e0da4048801e807f1834309873111da3ddc533851b0902155a01bc6170bde02fc0298023805e006200fc06f1085006e2dc8017845a08c41198801044e2284140801707d610fc22583f907fa0fcc45488a5115a007c459823b004622c41d2822f0aaa1564216851b0902229c25c88af09aa3ddc00d8736804708c4113822d003e22cc1198801002e0fcc45683f911520a241fe88a5089a10fc1f5820f050609dc0a38843086208bc1d183a70f7615940ea88a311561474450823b0906015410c870b02ea05a43988771112e3ddc01e84cf02c5007e118822d0466200400b83f3115a0ff445283f911520a2c1d183a5074e228c45887bb0aca075413b8231045a08cc40083f3115a10bc2ba85b10b5e146c267844b0906020c02a401b91da13d200bc233046208b4400822711420a0413b80171146006c0498037115e017401f88b3003e08bc2c6840b080a16c42ac88ad099e22c4241804f00c2229a00fc231045a00fc459805d002e228c01b88af063e006c1198801044e2284140820f050609dc1c2801f00460e7c1d688ab0f76017c0e785750b6216bc2678535113e072c7d180b90bfe282c476812d1de621fa011c231045a007c4548385007e22cc02e8017114600dc457831f0036024c119880101ca09dc45884830082174c22c86650e2a1bdc30b86bb004622ac03185b10b5e133c28d84f904d61532031c233046208b440082271142156c2ba88ad012a0f22011c233046208b440082271142083c13b83a10f76017c41d80230aea22b2020c231045a005c4518037115e22c4241801f007e22cc02e801b0466200411388a1041e09dc02088ab07421eec02f80230aea0212011c5af18ee146c011870d188a3dd40fc80bc808308c411688a31162120c119880101ca083c13b836d082e107c21183af115a229c42185750b6213a444b81690a4201b444f401f846208b401f88b3002e228c01b88af063e006c13b801f074a01c41d388ab116215d43dd84830b6216bc267851b110207cc0b4841f112e13a4453403f846208b401b88af0036005c451803f045e01041d288b109060222020c01b007e08bc1c2805d046208b400b88a3006e22bc18f80930466200411380631162120c2c58041084222ac1d087bb00be31dc2cb85990046020e38984f48083039414182770ba60d9c10e86f70ee213d434584cf09aa225c020816280c70e14072839f075a22ac3dd805f084219c42fe808280bb08c41168017114600dc457831f0036024c1198801044e2284107828304ee1204031858b08fe163c2d8822f1166127c1d2838501ca0e7c1d688ab00be10842e98459043a1bdc30b877109ea1a2c05e805d09aa0244020403f8036024c118822d002e228c1198801044e22841078283081e102c20288a5115222b41c7803e811308c41168017114600dc457831f0036102c00f822f11560e9c210851d03e61eea031c231045a005c01b88af0036024c0318405045e0e142678481046208b4451831f0466200407282770b162dac27a8551073e1bdc2d788ab0ba61084459406380c6120401b8017046208b41138233041e09dc456804f00e202141d68b6a809f133c118822d002e228c01b88af063e006c04982331002089c450820f050608bc207840b114a22a414b838f007e22cc2748897009e226c37b40859152228440088ad012a228c457831f0f76073c455839f0b6a22c2038c231045a005c4518037115e0c7c00d82331002089c1078277003e01c2031c0170036018a038c8ab074e073c3dd406384ee162c27589f916d614b42d7406191520e3c18f80e50832174c22c86f70c2e3bcc533883b10fe1dc400a805e806f006c118822d002e0184459806309c600dc118822d1152229c4518227114209dc2c584b9096a16bc452847d052e14e4455829f1c863a3c0fb8dfc806f08c4116801711460184459801b00c6138c4538313006e22c41ca80930466) (ReplayFast.packedGroup 6 0x6d458e40b588fe00fc19180df016a001454740b5863e11fc01f82ad06460a6c1ae83510556243406f85c3033211ec0db85411f2625540878117023202d41b6834b153502d680c86511eda193c3648683054e000c1618311021202d40a586990d421a7c34d86a30dee051424584d302dd0516325831b0b76142c0a28269027e19bc212841905f615b425941458c960c6c0a284ab05fe111c212842704923f9a18dc213026205120dbc0fb063e11fc01f82ad06460a6c1a8890d0b8606640d6901301ee189c3158f2d0d061b2478f86d10922123c2a3854b0a920c6c193836d054e0b0c05a869f1e4e197411a81b6864f11ec2a1834b16650c8e18f819908fe00fc340867f1ebe195c23c80f701f23b4c7939019022a046410982350262051432284bd128224fc7c3431f88fe00fc55e8abf063e001455c431f9592000c539831f0cfe037c546431f88f22aec4b584b1158e2b0418ecff502ba36120cec3711edd00fe18f819d0646066401f818d03d211ec0fb81f516722abc18e8b2310a20f7425f403f8cae2bb401f8865164500fe5768b09064606740cc864d1e5a03dc08786511e06195c58b89fd165a00fc1428aaf167221a4002814b02122b6a18ec31d162d0c961ee80ac864711fc562431d800a11fc18e432186aa264218fc47f15d90c760ce8adb158a2bb40cc84b111190c4e23f8afa85570d6c155829a861f11fc653419d8626207c42c830f1012209437787ed05c2215418b867f1e2a0a64150819c862f18b4320906d125201b2187c30f10b10c4e0028854861f0c4c3f587ef03ea2094187880d205a18aa189c3130dde00fc407880d062b0d5c12243138fde3d7c187c859104a1fb440681410e5d073e1cf8331039d0b8e1a88f588527242416982ef05250b4e23f88ee85830484084415385f2054c7b442b98a92256a15bcfd305ae0bac11742b5860a08ba159c00519150a5e0028d2485270b6c0ce428b85263fdc81741e383c628fa144c3c3078a399a141c1b504d90a060fc889c84fb12bc2588e9684f7392c0cf8b4c84ef06d408a80ea84e73c44035427187ba1ca400b90b284df106c2cf426b950205045bb4263838a01f2108c387042100c60e5803084b712b47c84247895a3f7a11dc2470475095e21e825a80cf019c50441d78bf6172c0eb42538962375a127c0051c1d090e0a088c8847710a406c4237802a01d2119c0e906b20d7c723422786ae1362110c1b5104107fe20c81fe843b07c472c85eb1a7d08662c5857a84230fb41ba420f860e1ca20ffc27b07de1a920fec0051a5907ce32f866883e307c40cb819918bd07c64358c0883cb235433241d9886a093a0eac00519a9074e0028ce4839f100c215822e838307d40cc84d11e4d060e072819b03322a320bac4a7106e054c783863a82e314141a741698cd607ec208416785c2207479241658a0a11f20afc49b1efd051e100857a8047090c011412d87ea0e3c361869d0db1047e6988d3706aa34aa08ec1990a29041e227841d1c5103a66218c4906aa30f2073cc0d18de066462140e595921e3457f40e387821c72070c5f70e01037e15689de814b0ab405240c7834a11f40f6847f08f6047407089e080df11a4808403d832e3efa013c06b015e3d8c055401193fe27ec0338a0901d2001400189dd12ca009c2c08a0d055a00f406f80db002201d201ec02701ae160407480df002201d4037803d0016041a037c0e701ca03a439e874b14c6031a008c0e901c6004403780090ec9037e03e80790022003c004877b020e0a94021877881af0de473a40cb9f323f1411280ca81ab12b415b406793f625f44ff835700ce17cc33e802705360ab45068581000a2772033c35700cd02fe1aa8a32817716a40e08544817312bc45a40a986da256204ac431012a0f8c05980431de90256218906a812703341b6807c812316ac2178435069102260cb84ba810b09dc141815e810702b40538225141d01ce0cc81411f1901c62a488ca80db050410d4063948606fc12b807480c30ec4346405f895a38fa02ecee5033235ea02ccd6103323aca01fc47b07b200fc1a74055a0ba3f3a029c47b06fe079448b404f88d2145a020c37f1d5500fe23d83d9051e0d3201dc18303b2083201bc5a309d9008e214803b09ba21da010c2770506058a00fc2590b5d006e2628ff1099100661108364802f08c4116822704660a0410788a11002039400b830f003622a41fc803f00421dc419b833506560cc445788a3114e22942de82970032017c00f80150d8621fc344848705710066118822d002e00843b883351146006c4548331114a0a5c19b88af0b7a0cac1078281044e22841198801007e0fe422f830f08ce039400c84590ce2185c35980bd10760d8404788ad06720b541f04019846208b400b80210ee20cac453833511460cdc45782331002006c45483f908be0c3c072822711420a041078277084a107c20c8427116622ac45688430aea0e7429e85b10b5e22c444f84cf0a360734241823500aa3dcc38681691eea225c05e803d0031008600d8017045a08c41198801044e2284140820f04ee00dc01184450082228c19683270666229445388af004220e4212841f083205d430988b3115622b42e88575073a1c9429e88b1005e227c0e68019046a02ea020c277041e0a04119822d0462089c45080170036))))) (q (q (q (ReplayFast.packedGroup 6 0x324c6438c85095a03141c642b385ea09a41204177895a1a5423740b5865e05dc1598caf095a02d464f82e7061e329464f8caf19420cbc25683e905f90b9e0bb8c9f065e0acc65784ad05ce0c3e1e08f6119550b9e0bb8ca5016a14140bb830f08f90ace194817719060acc05a8503193e32ac650877f0d0219f432b86ad0d9e0b9c64e432982ee32940bb8c83056602d464f832f1956326c2588c9d03321b441f48488856705dc6538c9f065e0acc655835519420e4c4c842b39fb632920eac2f501a905de0ea82b306520df419783c1095a05da1a1c19906aa3d2a0bbcf6102ed0ca619481d48667065c0c54329856602d41948333065e0ddc1a14333816a11fc0b281d286530cbc647833319220ca464543338a0a27e2159c2b303a90c0625484b119750ace05a833305660cbc1cc84b106010e6628184790db63cd435786570d9e001466282e719d50e5e1aa8cbc872b0d5464a433383a602d419982b30a060e541bf80c6872b0cbc82584a9068501861708060872712c464d422187320882123c2f5048d04ae265812b16d50da631c8f46816b02d41b44117895a045a1c8c909145e42c208bc371138902d605a811685ff0dd455a411985ea053c2568f051e3615a408c42e5899621d416940b5816a0cbc1bb82e505fe329c650907305c22a9a17fc30105fe06d44a6837c87030b8448642e5816a0cbc1728c9b195e0ddc65084790db63c542e58381195232740fb838d88c204dc0a5813b05250e0617a8a5b154d0b96197837705661b6c32b8301070200141728ceb129233121c0c1b505fd0df60028cee86ef12b42588cc086eb0b8478990631f490dbe156805486d3075464f4177800a33aa05ac0b5022f33b40028cac816b0cbc0bb8c83193e328408b8ca1193e329c64e8cab033202d45f7411799063f6c6528371193a25646548371195606640a281170552151c5b5417786d20dbc159817703a90cae177832a82ef11fc002817686e70d54502417799d633141aa817686df0ccc1b4c2b3000a339c675827719890d0e36d8f5f000a339c6758f3f19890cd6156833686673f6c0e94177836a066422a89230c9a160c0bb4255a1620954484432f86660d0c19781c506690cbe66b832f19ea0d54646834319c60ccc67982ad0cea043c2388cc686cf01d450d807886cb0d5426c40f3899603cc05b4361832e0d5c7d6435d949e41621adc50506910cbe67883430a0a0cbc651834980a611f21a1ccd719ee331c1998c8d19c60d0c67982ad19ea066419b810f021606b45fb891f01bd0d0e6468cc709020ccc2c081ad19ea2fdc0cc835f201a202c32689230d8e20ca19bd0591f8603da19ac58106671fe4671433183ee2f4a197c00519c50cb60e2858086572dac27585470df50ca664c84ad20e60b845524327832e1982191c3430c2909fe13f86b0863f0bd452d424b8496081a18dc4390b550c5630c823a862733b476483c51d690c060028cb485ff0014662428f9b6a001472d41718a0a0d34147817084ab10e412a404f86aa013a17dc58309890ba60fc818c856b0c0415a42c5858a37b441a8cb4858b0b9416281fb1cb50b9666281f719dd05a60588168858b07e40fa8e1683b315fc0ec857885871b1c28942ab822a0a0a134c14b2061099e53a800315a9018648b837f06a201840b842558a760952117c2eb05d208ba124c6e7042f085c0fd81f71985085e7c08cb283cf12dc7b341cb8fe20a620dbc5fb030705047af85cb1ed505be0f38474823312a4270411786aa099c44940e58866011a043c58320ad01562a48055092100fe08c8117007e2bfc0c1816f01ca021c01f8af9055a11ec1aa877f0cf21b245808675038a043c24885471822150a0c1c03f15e905be01f8af5022e039401f82ad15fe2be40a2c3551431039601f8aff01ca00fc5808117010e00fc08c854915ea0ab40018a7915c6051433f80df15250516371896b0922191c57e4119807e0c4a08bc03f15e50396029808680ab11ec37186e10cfe1c1c02a829a810f00fc0438ad0816b037c37f8932810f00fc028c00515e900fe028847f007e2c3418f8199010e150408a8ad32032195c0878b0515ca17ec58580031fea29ea043c051010e26ac5694087835a0144586831f160a021c7af800314f6282c57285fb1615021e0cc84a080a302d458d80b5022e0c7c08c8adf028a06b4085810f00062a1c5058af10026002c0078b3b01ca069c3e984ab11221dd40e58393010e18f40b685e900a1051623f803f055a2c6a08cc0051635045e05a811702322c9c57884b10306255208cc28515e2253459f4117816a2cc458d8af1022e2c9c25887e11321045e54f80e51ffe0c5205ac31f08fe00fc0cc80b5022e406432687f3152d045e0d680b508fe00fc18f8117022a043c0858ad4822f02d418f819908fe00fc23d854101ee06b431586cf022e0d4480885170232151c0a28543163905161bf8b1c822f11fc01f831f016a06642a080f70c563c7c79382350d9e18b433f81450672045c07d816f053a404428b85190a96085c312856307f620b42c3416f86be2a5a0a2c145023311fc01f831f016a0464157819901ee18ac78f8f270d9e18b4357867f053a145c28c82170c4a158c1fd85870e561a7417282c5067e2c520a2c35f06aa2a6a08cc19901ee18b433f89df152d045e58a891715aa) (q (ReplayFast.packedGroup 6 0xa6c19e8065067d02d60c5818d036202d2032c41707de0e2418c8064805b050417081db01f200b414e829907da06640c880bd071e1ad41b14035806a03ca09cc4b1027106f61bf8917037a0692049c1ad012504b618c812c83e70d5c1aa8c66823b065c13940a3850a0474051903a823b082c08e83dd0e52214413a81f3041e028c0028b1504863ac2105c11d07ba1ca442882750146074e0028e0c823b0a1408e80a303a507ce00280a303e60f74394885104ea082a0f9c11d10e1079e14c829d05520d441d740a3800a028c10881e68147028c80e41e783ce322c051c0a303e608461ee885101b6020a0f9c1e703e6001455541f3800a028c0f381f302823354464822319d507ce0f38cb4814700140f9886f0422214405182db000229f40a0800116960d5c0cb88ea842321c40f3c005023a353c6048357048a17dc55f80b1043a01aa091c30703cd0476002821102460474141821305fe045416e819903ea0ffa16ecaf50282232416e42ff962e1f7472a42e7833207d4798421386722b9c7078ded022a066407b862d0bea084a141cb1b1cb23aec70981f50fd218ac78f824d843a0632108c867024608447bf803f10de066405181f502823cc20f3c35504c1048e06081e70245088e4fe83551ebe098407c83070332395a091c9f90246088c58c8ebf1c223b0472b81b500e5088e27e83071425048e08e8123049a0b6c0f9886f10ce0d541118560849b13f423f801b132d088e32b800108aa2f420f3c0c1023a0a0c111821d029e12ac0f3824d1e090b7616e8e891bfa3a1c52481410fd20b6c31685e11e12313216ec2dd1c223ae43f48f5f048a0d5c62e42dd860e18dc1304211842221ba141ce43124e37f213bcf5f048909360fa8af484470ce46f68e15185e041c0da81971ffe0912109cc2f020e3ce2108c00117962f4413b8bce841700045e441f380022eda08ec11d041607cc7bf8eb51ca6246c70641f388fe07ca105cfdb03e70a147578b151ca604547428c5b032e1bf431685f51e720d7c75941e7895605041b480f8823b04740f38eb100022f24857830708fe11f42bb84ea83cf3f6c08ec11d050a3ac4706811503ce3dfc75a8e530506316a0f3c1f31d6a00045e48a49060e079a0f9cb150fd218ac78f8f371ca5048e0008bcc823b3ae475783d7215e00045e541058296157a05ac21303e502260448c89042202d2044c32f02460ddc0448105023a02d44f2808102962ffc5f8820b1e09078e25481d08247041408e8089016a140c16e81230b46088c0e2808106ce078c2a242238b46140c23f90b109fa09340ab8127041a162c2bd8223098d0b767fd8123865e0c040e883211a0d047605a8089020a04740918211861e0cba091c32f016a048c1088d11065e0f0425684791e361abc11fc2a5139d08461b8811719a625640018d0b16d2282c0d6836117fd048e05a832f02460ca410b8d03065e07441088d08842f20ac686421182523fd417341d185ea25644c8833b1e35048e1b881d109620c041cb8f43146632e43ab8705206a048c27e82db041a162c26241d186e21b6c26c8a6b066e0e5a08ec10501120cbc6448c97190a12c41ca84d8820b322c05a8cb5198a0cbc258888d033233aa044c089020a336405a832d19f20cbc65b84b119ca146c0e282ad1352269417e90730d0a0b74341800316be282c67d82f5204a084478d410581120d6c05a4089816a0cbc0448c8f020a12c465b4105999222340cc8cfc811304140e8808919be340c1978ced1a2212b483982e1156902260e880b5065e0bfc0448ce119860cbc25686db0b963d7c10b8cb30272052c084810f01ee066466e4089865e02d408281d105fe0cbc05a83771e6a3c7c36d8f5f0b960e2c1c6823f08f602242a48199023a171c07b85830276043c266810b05b606b483982c503110cde0c18ab2847f0cbc1bb86db0b960e2c1cc823f11d2405a11fc37508f23c5419b8351069a0d2c1d8836d047e282c0d6894d056508fe1cd8549047e2ac21cdcceb197a341c17a846e87330dd455b438d8db632c40c18aa887170ddc6658d05197207dc09b8141155d0cde1ba82fd15550bfe64c8c85095a321c49b85cb018a1bac23041d1865e074466f850705fe0ca62588cbe83a302d419781d119120c3e66e8cb309623cd436d8f1f1ebe13dc66141d1820a02d419781d109620c046428cb9196a32f465882ad0332000c19b864716ad074628386db1ebe3cd478f81d106ea022427b8aa881131b6c7af8f351e3e333c0448bfc85671b6c7af8f351e3e32f427b8cb083a311e433f8c91192a322c06f8bec820b0c3c15980b5020a02d41978d11095a32fc66881f704d23c12082c32f06520ddc1c681d10b0206b41c5810513f10e2e4a68ccc83a312042ca85fb0d0a3cd47af87030e3e0e640a5810d021206b408788790a4e03dc07a838b025e3f2c2b583b503a10e662fd85cb08c2090417a8cc4871b32d449b86851ebe1ba4658838d197632f40cc80f7021e0e4e079810a871b0bd41bec26913190ca61bb8cc10db609560c18ab6820b03cc0828254861f0acc7ed8cd919ca33f405a832f196e11fc25884790d0a1b6c33f8f150dd23d7c664819901f203dc09d810f02120b940a58cfb05ea29a447b84de85cf000c5b342b3816a0cbc64b8c8f1fb632642568c8b08f21b6c78a85cb0566) (ReplayFast.packedGroup 6 0x3c031842080f70014001807b081a349420c80db0d52092c3818d27080607dc0d685bf08360ec422d80ca80f712ac03d89e5182501ee2558371037e01ec5a041bf81b6092c2118c1503ee16fc1d88fc501963e6422d8225083606fc103442389562792210c0db02c5030e6a88003000a2dc468b80db0496030c20fc1c51fa219d2125c85107ba020a061cd5b1a7a35740fb85bf07623f140658f9908b6030c125841a83ff07fc1a0441d86da098c20b441b81b641347e34419980234941ab89ac882f354c1b88d5a882b0ec44da441183f605da207c1f70b2a05da206c005207110267a68c00880b07d41e18f6888070dc4855440180062dba1ffc0051a4d0fee1fd8d8d095634ea1fdc4af094e34d212ecf350d5a0d5c12e8f8a87eb0ec47a68abe87e734ac4118c0287db0ad411782d48797050481f4257a00a095c2be42b182820ac216fc3b7053a176416f42b19fde01ca157c2e109623e9423c8f13125e19fc1f6841914460f2c15782b10da5096e170825a83af05040eb43ef91d22f02019c03300550fae0d58c6c87d3400c0c642519c3e12bc76f410191a204044a6417b82f60a720e3c14f0fbd022e06d82ed1f8e022c00481c704a201121f2cf051e36052c4174253895e094a1c7c2e1125d007e484801f09d50626293850d03110e361c68197071d0f8e25884af1ccd017e02f8e1e87c336c45688c19051a34521e6c2b91bed0f260fa84b11e410eee25883968773006c4ba84c6872f0e5c47f84ab1db50ed61368c68875b1e0444643a9894e0ea2120c2ef04810eae0cb82e8875307dc2cd43a3832e314a1d0c4af11850e7e257890a873712bc1cd439d895606da1cdc1410c7a06b44474399832e307a1cbc4af11fd0e56253890a871f066c691438d98020664613438b896212a42568e3a86ef12c42568d3a858308340ab82c086d306640374367896212b46d1436386ea29e21a7c2ef04410d2e25884ad1bf50d0e2c38ed320c90cee1778f0083ff0c440ff4323833e1fca166c401064509e625682cc844312bc25140bb84f202ea0e6c1cd0441031e28280c6866f067c1af806a8653050401f41759aae05d46ad4327832e102218cc1411e650bfe2588fc885bb0b848394205808240ea03fc7090dd9019e002901d0083019c020824f000a019c05180411d4a0014020820500ce0c62020c00500fe01040518c5880ff001403f42238332384a03fc07f008204541028c61036a07c42a0407f80fe0104033850706fe0d3c1d8891706a22a5c0de8c5d189a12a408d4103822a040a097c1f5011101fe002804100fe316a081cf3b0d0a1b6c318820b025e040a02dc05b0089010608a82050146065c37e82ab0c5a17d411182dd05fe0014020905b0652022217fc22300fe028c17f42dd840a045437e862b1e3e0aac0cb807f01460bfc002804120b60b72111c2050556045405183270446001419b808920b60dfc70a43378dfa18b42fa81970653385448b893515cd088e1118204864f081403f822303a50bfe0028ea285bb175c0444205800a0b746f68af50962019c17f41e585c241220d8cae7040a37f2089c3c303ea0a1c10a88310eed04461c381e480ff00140d8807f02260c9c088819916350c9e03f8ae6863304440cc8eba836301fc00280a3162501fe002807f01fa37f4089807f036203f408a82e10ce630ba0d8c0fd00ce383a03fc0050632044c0518e0b02821fa431686290c563c0c78f832903ea3a0c0d880a301121abc08a811318b20d5c193833d00fe1f9a194c18f020204ca18cc067014600147524113800a044c721430f86b23a4a089cc3f014637b4728835715ea12c4170814102250c067a483c301110bfe72a82fb822a136a16ec0a31ca10a5625884a91c0503a6074823306ae39b2141c21d0b8d02f60a082e111d5019e0d880bd00ce09d683483db04e73e6420680ca848700146fe40b583d23f8a033c00500ce02d47068c5b1ca6088e0cb81118962044205ac067016a2b9c57a84b103e2044205ac0fd0169044e14e820b0d0102d66fe82e1185e0d5c14e86810cae37b40cb88c70ce5019e05e80a3000a156c047806718b239440cb8ea31d06023c62c83571476394451b80ff00ca044a033c0671bfe37bc70c8a07016a30c210dc4a9063d070682380aa817b001405e821b014602240e08fdb1c1a1794759421b83823f6c729420b9ebe172c7f04205840a12c41ba42059c222b9c2548374817b028c05e81c1800a070410580a30112086c11182050bca3a2a102c4b103ea0f0c1a18f3b1d8a13f47b38205006d088e0fa83c304463bdc744422386863bdc75f421b8382082c0518089043637f41e18e1303320d547ab847f09fa233416d82fa843737f41e18e1109523d8470941c1800a028c74180a30112082c10d81f50902088c43684fd1d520d5479381c10caa160c33f8f5a84473bdc753421b8146382a105c0050146394410584b1014602241e18e431ec23962109c3710e21082e0028dec83b70ec451441b1800a06c2016c4b10db611e42f18f5f0cfe3c5401641b1852a028c00081b10909044636d811112a903fe0cb872d01fe25520d8ca7d01fb050425886db09b6172c07e821a822718b432a881882233d7c07f80f681e7019431640bd9fb63a8a05ac19706ae019431686550dfa03e408981110169019633f86af053a))) (q (ReplayFast.packedGroup 6 0x58e00980cb02e634640518d5f181234fc254816282e702d400980cb181234fc6a780fb005e27344e48d2d02e6322c0ba835b1ad105d60fa84ab1e6a3c847ae8f1f035e06cc0a685d9031a064c7dd41739a5a0a146af906906a22afc17087e4816b004c0b984a9181235846a783571a7e34b40ba8d190002135c77b8f4916e602d46454175802634b40ba8b7305f224bc1708abe82eb03ec2548357002627344e4802f12d627547a487190cfe0e2416f41739ac2353c6968d5f095630241ab896b1e9219fc15e414f93fa359a065c01302a634fc6b580cb191634b40fc8c09109a346448d883f1ad219044da860b07e9032e009814f019505c60008d18829f054c0098d6b1a7e053c69641639ad206d40b1414f894e07dc1ca8d19029e194c0d681b51f8e0dfc6b44163910a359a0a9c0131ad6004c6b08c0902a6357c17b8d4e82a7004c6b08c091a9e129c12e40cb9a7e35ac69683a916e5030e1d2853e812302c417081ca803b023400e408b87b205c2027c08d06f60bb2021c42b07be11941c14013809e004c69a80431aae0a146b88ac709620b848398fdb1b05013e0098d351b1a351c1fd800512163482009c0130086013c1428d2f095234ac7ed8abb05ba34ca027c013009e0fec02189c701160d6c69c408b9a5e0bd469d8d2b15760b8453490730d1e030c699404f802608ac00989c70086004c69d8d29009e32140d481f906b634e42ca8abb180602c40458091063634dc0d3819b11b1024647e881b13760242045c01318060fec69582a10eb234da027c3d90131004e02180130116032c82184ab0006141c7ed8b79055a28a41d8804e82330afc1d883db025e054a065c08b081a010c045801305ea12ac065800316fe2dbc0fb86cd16f20ab44b581e514e5032e69e8d5d16e207dc0ba841502a5030e374837c8117030c00980430116032c59b82bf04ea022417a81f502320a5c4da83b108de14443498ab90c12102208cc2f512360e3c55c40cb86b60492045c0430186004c04580cb057e022417a82ff07fd032e15f808905ea0d6c0658d4d018a352a065c2f501960bfc6c740cb83ea0bd425580c5159a1b3417090731b0d022e02180c30026058c0458d4d02323452045c08b052e14141bf891705da0e9c2b9408b81b60bd415f851b0116250c0028d271572165420782e10762032c04183091239058e009813983b60262092c1db00fb141c81b807d069903162ca83c70821030e00982bf0956010c69e80c304ea022400281f51a2e0d6c36681db1aaa356c2839037069a07641a88d590b06152416186d0818734f417a82bf1aba030c68b80c51a7a35740fb80db083e356c2ca817707620262062c08906b641bc6ad40c383ee12ac0e38511036a0ec44da8d5a81333f147cc8097844a025c103404f93de0d32009c0130ffe004c0278d40810309cc1a6404f802612ac027808903ea00142f68d1a809f004c02182751aee0e543fe40138026013c021407d83b2102c300404f850a26bc20684ab0006242c5b74013809e010c03a8285005e06a40098b3707fe01f40fb8917136a0d441d880051572320c600838d1e9d01f61ff829703ee12ac00288d1142a25342fd8fcb136e26e455c8c83180205440a6860b035e172c1df80b1013204dc06c81432041004e1ad8075050a12ac03e8d4d1a9616541428d4d00ea0314782814b206204245218d45002616b415688f480fb12ac485884d193101d61ec80db01061572027cd510de6010c1428d3d072a3572021c04f1af634d402184b100f9010e0278d71009e1c5c0278d7b1a8e355c69a80c307f601d40928d8b038a020419685030b0a034c2a285a5008504961b88a33067a1c146c186b105b6160432b8851035a3c2c64940c3809e35ec03ecd57132201d61aa8d88809f013c6a180750fea24ac6474075809e01d46b68d3105ea354c49782e1158501d60278d430fea013c69880630fee036c03a824b035a25346c0404f80fa013c25480c2815312a426c40938126027a03ec04f00fa1bcc2548005037d01f603e804f09520bd415f8081029604e40548089078610147b08d48815304e403e80810cea04940e2804f02c600840b980a904c5058e0e280a91f8d04e603e80810cea05e4092814b009e12a417a8d3d11e235742028c892086068c06d8fc5083a087a03ec04f00fa1bcc5d3829680fb013c17a84a903c634f420b8ff91df632241d8845302fe357419e86ab0d62000c781865716e23f140f48201040604e40c78121020901ee06d8074809f01ec6958d2f1a52013c642807d1a72030c1fd80a30a06344c0e28081065a1614069811f0a8a0964021c16304c2010c20f40c39a56047c4c8407d957634ac601837106ae0cf435385f11e72066c69b404f80f634bc6948d2b18060d5c03e80631a26028c1fd8d2f1a56300c1ab83f31a6e22140cd89fd009e17dc0e6865880fb34e41b8833d0d521c0c0018b6d01b601d412581ad080634ea03dc07b095601f406189e51809030e03e84ab000a030c0df84ab0102052c78289e508c5030e03e8005095606fc4f28bed18263d140d68581181e114c519407d9a7a322442686f280eb01d403e808d001203941c1407b818612ac03d89e5181501ee00284ab00f6301468a835700c613646a5407b800a12ac03d8063037f27946004063838a020433a841f01a6) (q (ReplayFast.packedGroup 6 0x2402180a50112058c50581ad02f2055461c8e41095a1fec6fc41799c42388c1b882911bdd058e0b1838b042638e40ea8e4082c738847118397033905561b886ed0d62195c0d686d718760ccc6fd40a58086002c0098c851a7234ec5058371035a0a4469440438012002c02180a514163fd404481ad021e205c0aa83e31cca0674733415583ea063c32a86af076a0dc4778826d18d502961dd80a5022f205404440a5865e02941448e651cc2399c0fd85be814b07d423c86cd0d5e029476c8ee118d2065c14085fa814b0dc477880a48087002c0048013141606b4044804306ee045c6a5819d1a99045e10a82a51a01010e6a08d771aea0dc4148400b801600567fd80628017002c0b18009002a02641d880431f8e06b408b8903186619b46f8411782aa045c61a8c3b048e30e208bc11702f20ccc32a86af139e3e2c1b88e0682f337d41238df8822f39046fd81171c1105567108c311bde37fc08bc37106c103961cb8c310ff637ba005c00b1ff6002c054c0090029025e63287fb1cb9002e00580090776058c06d80a9022e02641d88a2907ca025c0fb80e4822f02a406d805b206a40c42c0814b00fa0ec407288d1145239aa072ca291dcd02a67658ecf18ca39740cb81f7080d002e03180db00120eec0b1800b00b7055402d400b81b61704005814b0152106c7e3810b046e0392005c0db0b820424005810c814b3b547708e9718d60dc405240a9835a01f41d88179015225340bf81d5022e279463d417f9cca089c62040a982fe1fec1ab8e7d1cce02a4740417f98d6074463e417982f21f7c7228e4d048e39220bcce971d423a7c17a83711df5058e00980091ff600560ae86df1fea282c067800b81b601f40228043002a0bb2004c31d0016257c0a980091ca623a47594009863a002c0a9895f0012058c61787fb1bd9058e162831d12be17b461f8e5b198a0f147a483571c85002e0058179063a240c00980cb82c6032a0bcc00900160c740098903038d002e18e80130012002c0bc8df5186a05dc701417982f2129c79a82b30d5a041c5304179987637ec0bb8e088017002c18e801302f205fc257890b012d05fe73e8c7d02ee3a7a0bcc00b00120c74009802f095605e44b586d50c161abc7818f6d121605fc1e281fb14c219ac38e809d013e15bc119813f04760fe42c4417f99962fcc4118cc282f312ac0bc8c4b13ca393a0bcc4ab0ff621345ff400b865a002a0b4ce7d0ff631f203dc26910d100360a081688017002418e800b02a6003475b8e0d19ca3ac42fd85cb0cd6050458a400d863a257c0068ec318ba33a41e28f4906ae3a22006c31d12be003470b8cb51c2a16541e282c50e39003618e895f001a0c4c6308f4906ae3a32006c31d12be1b4479a8f0d0d5a00344448bf5117a3352006cc63117a3a3a005c009063a004c0058903001a33ec7138ee70daa3c0c335804782822cba006c31d0016240c0098009001a33fc7158ee90daa3c0c33581411665003618e800b120600340048047196e38947008e2d20e60b6c16b83b11f9607e46f84047863a003400589030026002402386d11e1a1b54781807b03f619ac7e5814107622cb43118b0680f7230c556404798e62cd473881971699002e18e8013001a0024005807b1c723bbc257804680f70dc40e780b502fe02940c9400b863a004c00680090016011c25384ab1c81011e0e680470daa3c0c0bc899106ae2a8403d8c8082f32c3c750807b828219aa023cd03042e337a005c37102f20dc4004800b008e067403d404786e232e45f880a51965002e004831d00260dc479a86ad0daa177436d800b04aa0d0426c83b105ae0b6c023889306ae41cc63a404798ae2c440a08f08801721e40d6810b021a002c0a58241008d073e0e784d906ae3a7c0ce8cda839f31f40ce8bfa839b30e471988231c0d071e36a8f030db605cc81887fb02962fe46398869186506fe2578df4803b0b5c16c82eb003906ce3fd8df082a7054c6b24193986a12bc63e417f9c5e12bc7754179894e12ac03dcc3b1c6a02947044009863a002403d8d651cae3b0c7088c5d03ee065c0c6864d1e5a03e40a08b1880f7018c03d40b59d3e12bc701407b801202d403d80979cd639f46238df51c9239cc1ab860e80f7004c004807b18da240c3fd407b81b6004c004809700f60ec41ea83d1035a0fb404682ed06da0d0435886570a1e40640cb8c7882ef065c1ab81758a1e091205ac32d0019025647487fb18f1003623f850908f90026006809500c2036c04b83b107a2002415a808d05da0db410e80b502ea0d0458a400981b6133c031800d00c2025404b83b11fca0024176836d043a142423e803f02eb02d45a683411c19003606d800d012d05ce57c81831be1058e3fd80e7111904663fd8c73129a30ca04ac061099e036c04b83b107aa0f44031807b035a00341f6808d05da0db405a834112060254065ce691c8e03a417e40b58d4e1ab43578f3512d6129c0838dfb0f02382471a84891c7d00361e89031025200747f282d5001a002423f82ed039e129200ec2b5146a0aec00e409592aa3c8419381f70f01011e023809505b1025e0568097014d01f60568477014d0186267801300c22dcc0b880131a5a02d4009806116e634fc06582851abe04641ad807c80c3004c05a80cb02e634640518d5f0952353c0b18061157d) (ReplayFast.packedGroup 6 0x22403f8ffb102e0f0c5148e031c6e26c4403407f8112205c1e1809502ba282c7fa81ad021e01fc083833f0d62195c80c8e3d1c0a28cc718407fa162164c03f80e6812b022440b83c3145238e47018e3706e2218a01dc009012a140c0ac80ab02ba282c7fa80370b461b7c27f803b03460862055c063012b049c05680c5012a02ac08380cf052a12a471c8a331c5d033e26c8e0705fa38ca055c581035a041c3c083ad0a1e3eb414a86811f55025605680c5001212c42f681e9012a076c05540ad818a011c05680cf01123fd40878a0b035a047c0758e1e823f3fd40878a0b035a07d40c7864d1e5a03dc0cc841281a7162c0a340cf824e02b60628047015a033c6ff80d30cea043c70f819911220cb440140d386aa387a067c0ad018a011c0678089109a3a4433a832d021e3b441568ed703320d5444840cf801202b4023832d019e023c2ad80d3023e12ac76882ad14ba0db406d8262823f11e417e8a5114a60192069ce9101a625aa056c0c5008e02b471083711bfe387c0cc83551f5a28cc0d685811c3502b602380c5015a02240fa85f9123212ac1b88e911dae09fc44941118db63cac2e58895164d02b60628047015a0022067c1f3061e313a056c0ad123212ac1b88e9110c63b5a056c08f0ab6044405689151d2902b60678fc1076202b2088c4d914ae296474a8ed900ca25aa03fc37100fe14aa073c0eb1c79034e35781c501b6098c069836d1f9a02b202dc3b101b6016c056c0db02223f12055c0ab04ae02b2062c04700263fec00980c501ce34e46998d2b023e28ca073cffb141606b4093808903ea063c32a8f150c16193c3818153078634042588fe9013a0dc4073870e82a735d46b78d7306e23f3a093c15d1fea036c7eb40e98bf20222073c025159503168198012808f0c7406280a1008e37c418e8e6b095605cc36d4047818a011c7068059063a3ac405080cb969a2c52023c31d018a0284004804718663804083819701963894156829b0d0217dc5758f3900d632dc05783dd1f31032e23f8e290a1e1a04380829b13d6145a023c009063a011c10880cb09562cbc77287dd19f5011e2c081ad01ce1fec7f984ab008d039e6368a9b01ce2d32072c19706ae09dc07c40c581ca0c7406280e91bda395c7218af50956060c4fe8e588233087431b817481d30c7407481551c262c6c1ce8ebe81d30c746fe8e89160a12ac1588e8a818b046406280e5063a054c09380e9048a17dc7af816318562b8c4278df682c712ac6238afd051a39e20a9c11901ca0c740a98107132237aa0a9c1531c9230f413d8af282a703a44c84119818a039418e8153023105560cc850f13f9054e0a981070f02143c1228c2d15ca3ce42fa84bc82a712ac0fa815302ee31e418c8a9c82a73a7418c8b0a823317e41d640c5818a046400441279c9212ac6f54119863a08446588ccd1986108c5f940c580120314072411383d22252088c5c103450316108831d018a04442558cb302ee2fc2088ccdb02ee2fea072c31d00260392077c1270419039618e80e380c23592062c7fb11d22ff2059c33b044102a60a086dc814b07dc44a40a18026358204bc0191c462cac0db8eda80870d2c1f18dee8047129c2558dfa80330e2c1cb401591d21b6c70981831635002e7638b1b0736384a004c00b0012358475b8e0d18b6394c006c19703ee025c0c6814b0c9a2184084400980160024011800d1c2e30bc7058ded078237f40cb8810801b002400580430046146c4b98015011202cc05081a9058a02940068c63187e26144c084791a02182c78a86af013a027c780827914220ff4213831102210036054800d00322bd2054ce5b032e130c1ab8e8e814b3ab462c80191ca1005600a8042812f065c0fb903d0661008e4b98d6b004634b2021c00b0086358475b8e0d18b6394c0cb81f7031a193432b8f2d01ee17ec0878ff51d61010e021800b0012382c6178e1705ee37f2021c00b001202940448097141606b40218c3f02263162052c0a9012f00240058973012e010c62e8c61187e31642ca81f701c5010e04b8009001625cc02188e11ca20bdc7214019805e065c23c88c10756235c305865103be0684116809d013e3db448280190ae20c5439140978012002c4b9804318c61fec72d40439ad6008e0a98d5f0782282c0d68d3f03ee211432a86511e2a3c0c7b6834f059d002e004800b0086022406280231a6238646198e2d1be20eac32a8f1504523fec7134023801203140058043011202947fd89010a3603940118c6518da3c3c11440239202025c1e3800d15f20f1c0fd83ab08f219443058f151e063db404f8f0110d2008c2b840e598e61fec73840c580160024021808901de03147fd8119078a03940aa8a29186905560aa86550756214c6fa41559e2a1abc4098f008233388c5328e3a81df010c7fd80090016010c0628089077603bc40a81191216310208cc3c5001a1fec57b40ef902a399c3fd8c6a818b3fec00940438012010c48080c51a6206cc61940c58012002c02180891202029404b80c514163fd408780ef0232136c54d4119878e06b4006894d15f103be0d681191ce1031607783c702aa0314638800d16650556636800d165d03be7738c731ce207d40cb8406818b0bd406240a58012002c00985c5181a282c0d68c8f1b0207ec6a188450caa03bc56140438016)))) (q (q (ReplayFast.packedGroup 6 0x8a473b8e4f07022c0a02fce7315fa0e04724405b808e006415f800d008635346a58d450026282c7fa8127035a043c04483c71a923c6c46f829f00e1011e00c800d008e34fc81982bf1bda010c72b85fb03062bd2023d03300320afc0068043008e012c04483c70db628a42e5807b1be9012e04c83b10026003400c82bf00863c6c36d8a2905de172c6fa8931029601b457e4047801a006415f80431cfa2c0c18f8e4e801b016c0068ff5021e282c0d6804700320afc0938089009603ac02f404b9e4207e4025405b803212c400682bf024e03a2006c0190716011c02d80ab00b600641c5804700fa3b0c0068c5c80fb011c48585fb03062c7a02dc019008e016c1c587fb186a018e616831f1521016e00c838b057e03a400c838b008e018c02d81f71e6a1fec4688f1f18f2052c0cc83e70219018e09c801880b70e2c0b482f50ff624bc62b82e11545012e4748e3e808f006415f8377003a282c0d68127011221cc0c786570bf224dc69d403b878e02ca00ec0610026359200cc01d003200ec73280091a823f6c72f8e511cc602745058ff503c206b4087836f1c8900ee00e800900b6022400c8fdb008e00ec5058ff503c206b4087804b1c16388470d8e1f06de37fa025c1f5031e1934796906d007d00ee004801d00323f6c023805b0112012c01d8e0b1c36387c0cc8ae91bfe30c406f8a4110bd00ee25581f500763b5a02dc00904ea0062025c6db0cae1b443638f2d0ab6012c7108a070022386c70f819920320da47959053046a06bc1fb81eb0685012e0fa8110808f00640048fdb003a357c6ba80471ade282c7fa8d2f035a043c6a88d73055a4164372865704ea04bc0c74019803a00646a0804b1fea010c6f7810f09b62bda025c01d003235047308def1cce129c04a85fa8033007400c815d14163fd41c881ad021e012c02d897304a206640318e211bfe0cd470d4063895e09f477083351da9016e13689550332319a025cd731aee34bc25788851815006600e8047003223a400e8e1f003a0064023804b07620264074404b812e0e840fb8b251f962ca200ec009050a0072011c35f02f5007602d804b001201d400e831d00c601f401181be80fb1b442f8807d1bd632c4050cae31856027e058833680fb0c7403186db0b961b44796807d033e2fcc0fd8895152501f607c80f70282043c084814b10d22aa2031cdfb1cfa12ac2fd818316050076025805b001201d400e8199063a223403e80631c810076025805b001201d400e807d83320c7444684a7095e02d465d82e90caa17d4577885f186900760cc831d111a257c0cc888d063a018c704850f0e02007471a893318750076004847f08fa066428786811c1240c409481a7187600741af8347068a3eac46d40638956342c0fa8f3302822cf202dc04b063a002403a805b199e017473f8df70daa07ec781889515fd016e025800900ea0c7402d805d80ba38fc2538e3680bb12ac2578eec80b71b6c32b805b1c7e32f41d58c3680b717e43fd8bfc80970c74004801300fe35946b482851ad6012c69684a70d0a1c0c36d86570daa3db42ca81f711a215ac0a58ffd0311012e0098d66808f004c6af403b9e6605045924009808e00ec004804b1ca6016c6f88e5d0962350c7fa810f02ba39bc7238e6d08f21b6c3428f151ebe1b2407a813b0526110c734404b801200ec0258d311fea043c50581ad01d638a202dcffb0011012e02580091fea043c50581ad0076016c25880eb09b62cc202dc04b008e00ec0048ff5021e282c0d680eb1d99012e004803b008e35847fd8d6d096235fc6a986d11e1a1a143818ac305c2288c8398f2505520a7c1958d78808b060c17080ec801300ec02380091ca6397473584a91c8e0c7c57c4009807602840048eb11c1a016406540098076011c0048e271c3212a4700831f15d5002601d80a1008e002402285b30db63d7c02580e9165e016c514404b828203e40cc805d063e3a62022cecb1d9a06645a68b208077011c01d80631ff6012c7288ded1cb212c47218355008a0c02025c15d009637ac6fb8df9028a0ab48188df28097057404f84b1022e12c4022c15d0dbe3fd450580db008a012c0c082ef12da01f204fce451cca398c0a282ad2062397a031c03b013e24f40318e591c860d547d282e115e9018e01d809f127a01fc02380631bea07446f54063927a02b4031808914ca39241908e78815b045c0568e7b1c920d9473c40ad85ea28a423c86d5125e0ec41db86431e0607445108a1d1c9a02b44718fc5022604b2056c4d91c99027e01d807f008e02766f78e6109561b6c04ac18315ed01fe0098d3e8077011c004803b00fe022404a815d14163fd40d6810f013a027c05680c581d6384a056ca0b035a0f2204fcd2d1ace07d410a818f05de193c278890909de1b242d18d6309e612346b4409d9fea043c50581ad0112357c70581f5031e193479683f11d510256023807f011202541e1803b01c6027470884a91c263d846fe409d878612c40fa84790c163c54357809d09821bd4376833f07f20e1c0fa809f096217947828a47110d0256023807f011200ec6af8e0b1d4e07d42558f2b1d5101fe093803b008e002403f80e3012a384425480ab91d2384a04ac0e3002b12c400a407f9c163a9c2558a371476023c2ad8e8308f201941aa8ea88077011c06280ad0076) (q (ReplayFast.packedGroup 6 0x2d940548a86807700ec5cd406389562d8c5f287dd150900ee5cf81990a4a1dfa018c00f174a01bc5c98031073e2f12018c06d177600c45dc8b9309620fba018cb9301f61ca41ee8b490606065c15b8a7b178201540318385028201cc794850f06b22ef42fa81ef0e0201a401d803080df003c5df8ba51692065c5c98b4d14f501b65ad8b9303ea2f04799814114f5018e32a862d097a13dc1d14055865a015202fc8e916ca016e47485f9173d010e1328a89169a2e8a010c4af004100de25780a4801f000c005c00b001e34fc6b58d2d095e07dc2f68d2c8017002c6f68af5001e396c0a084af050500463048f1f0021002e01b800b001e25cc485800b001e25cc0554037801e002c4b988e91d8d00860fb83ca8017010c01b8581035a40c40a5802100162b9a010c4af0fbd002e01b8043073616040d690310252003c0058dfd03323e4c287813b0d0211fc1729035004205f41dc4043806e003c58f8581035a385c0a08ff318c500de01b800f00863af402c8b168087003c01b839f00850166257804b9dfe0292021cb1f00863adc747814118c6065c07c862b0d9e0d6c76489331d8d010e58f81411d1e03946314037806e38347078043001e37f461781970a1e1c0400583231266193470a83ab011632d2021c00f1c2d00f649980e110bd00de6fe8177185d005e1d08a7880231ab40fc83c51de2024c0c7400f801e34fc0078e430022005c72c8e5115ea050417081ab187d005e0078017050a394a00bc00f1c8639641aa801115ea050401b82db10a2005c6624037843a23aa00bcc3f043a3dea00ac63d038a2eca007c0150022003c6af80171ac23f6c6b18d4f007a27244e6855b055e2afa00bc0150022003c6af80171916012c6a7804309fa169c02a85030b4600dc069815701dd015609483928087359c267855b1ac601546b48503008501561aa84b100de3cd42a481951ec21b3c28983b30b0e1c8c2f6873103de061c13782b880970054071401790ae357a00ac00f0022005c00a8bc6808b151c05b40438b4602ec069812103760b0200bc043002e2c54019c03f03c1005e00881410086003c00b84b105623a2c0198316802f05047518507008a3aa40cc80731e6606b40f481f5021a042c044815b02420f6c00b857e808b075c75340438022003c021403385c201142f080328087156c0218b1316362c14258819906aa012c01f85810a1e06b438080871245012e0cc80550da1010e0a08015146e28ec7418ea903320d5479980f903ea03ca007c011001e2dcc5e78a7d0332050407c862d0bc23ccc0f481f516ba0f7442882db0381003e008800f00860a146b040439a9e010c6b18581035a053c32b81f10315010e6b38d4f06aa010c645885105b627f4604888b0bee195c0f8900d124a01a2021cd671a9e0d540fa884d1aca057c6b4854907d2066c604400f801e00441428eb300b22c54742814103ae01cc7998043035a07a40fa8585021a33947a182710581003e008804b0332143c00789fd1609003e0258073035a042c0878119001e313403c836d0515015658b8b0506aa1222025c1191d15011e0a0862d0c8219548368133031e043c08240438086214416d83ea80870b9c67d403b83361c6a008cded1a5a00446178e0b1bfa00ec4878fdb1c1900ee0088c2f1c16065c70780430076143c42e81bd1c2100ee6fe8c2f00763852021ce0d185e243c6fe4011850a30bc6fe8ae7032e280c00882bf0ab638341ab84bd0bea3ce4032403b832e143c7098701126500662838348801b00241ad800780320024003803b1bda12c4006850715ea0dd4721403b800e0024006803b1bf2010c0ae8a0b1fea078481881ad021e37ac6f982ad00aa37da021c019000e00ec571893d1bea0c7c6f5403b8012001c0068019096200ec0ae8ff503c240c4087804309b600fa021c4b10da21b146a58d451a92110c69e403b80320024003800d09623f6c23c867f024a017a003c03b001a006415f8009000e282c7fa81e1035a043c0938089007a03142588042807b215c696400780760024006850700320afc0178275011200f40d8802f01f612c40fa8f350db63c147908f1f0b9608f40c68137112a064409e8953129e2c740d780070cd100f607d8d2d1ad227344e48d65157e12c40fa8f051e421b740038151029a06bc0a18668807700240068019007605745058ff5035a043c093803d008e12c43c08540808f078401e82bf0112010c4aa81990a0e38141ba8af0808707d4194870e807b40c401e84b11a7234cc55d8d371a560ab41ae8a22807b40c415f80890bf234cc55d82dd1a5500ee00680190012004c13a803b007a12c47ed8e2f1c722bbc14a83810cfa1b3c61a8197126638da01ec2bf0112004c01e86db08f2172c33f80431c5e2bbc1c08e02808717940fa8895167500f628390310b02052c0d6828715de0dd4701403b857e002413a80890026141c2548a291e6a0ec42f98f1f069a0d4401d803d00c500ee25485f8801b006415f800d008600ec69f8ded15ea136c08780471fea395a023cd3f043a2d3201dc04700320afc006804300b6012c0ae8a0b1fea049c0d6810f011211e478a803b1bf637e46f98f0105de13c42c983cc807701b40fd8f350db611e438f85cb1e2a00ea036c4db1605012e0238019057e0034021804b011211e433f8f1500be) (ReplayFast.packedGroup 6 0x66c6d2401f802e00a4257801f1b7636dc6e183d7215e017a00fc029002e00bc00f8ddd00da292416d8c2115b2011c00c401f805212bc00b8285009e059402b8a49215e0c1c16d83d318522b8400f80b11a4e378c0a082ad0395015e25789a0809f12bc23f8de3009e243416d8a491341013e6f48d270d023d7c614828d15c100be25780691b9500a600b80291b2a37846c98307005e366485783d919362b3c60b80b107a6016c1eb83b114920b6c6ca8379011a01dc066809b0c0a3c3448681e71b361544022402f9226305a014c0171b26365c1b380291b32018456782e1053a19f4356865b193638745c080db1b2a364c14e867d0d5a3d544d683b11b42029c8028184805336546f08d971b2a364c1b3850713f2366c1568acf144619ec34886790d060b8401782751936015c60b8a230cf6181c2ee82e1012202c4014816d009d015e15380d10591013e05882c705e20bcc7a6809b00ae08e416880d8802f013c00b406186aa367a00bcd9d00c2005c6ca404f895612c46e8804f1bb636f40388add184a34841228f5f051a3792027c4ab0962374425782851bcd005e00284a9094e12ac6cb8da3050a001425584a91b2e305c2538da31b32013c6c981070e0a0cf412282db0d4e17dc7af88510d8e326c00b8d9e809f12ac0028d990952365c0018b81182e0a8c1b88da11b26041c7ce8913048a0a6c1d883050bee195c33e82b70d5a013c64d811d1b210276002855b010d026601d85af2161025e5c580031b8d02566a780411d1d024e25884af1abe028c6b5408f9ac6010475e40879a5a010470b4085800a30240208c6281070404257805080fb0d546e4407b88f219fc0b3407380062e22038c3551bc901be0018b4280db000c5c54069850a371a031cdb700bf000c5c2405d80063722028c45700a21b6c0a0820a80b70fb41e782b6804f066c1af829d1eae1a041d885f70cae009a02ac00512f1014e16680c306d5012e0028e12808b0c1c00f4043800a3a3a01fc2e1007d00ee4848439216100d60428fd9077100c6002895e805b00144b94023800a3b1a00cc0091a390036006800a800f001c00540098012002a00bc19f02c1005600a800b06150056005800302e1003e01a83908017002c00a8401002a003c00c8b7516da12c40118015001e2db40058015005a003c00c8b750962005c7ed8b7920e60b84539402d802a003c5bb8015001e00645ba8b6d0962005c005832116f5008e4858b7e803300540078b6d0032003c00a8023050a2dda011c017001e002c00a801300aa2dec0af8b7906aa28cc5be4019873e2dfa00bc00f16e2005600780150032005a00ac00b001e005400c8023006200ec04783bd06721b443fd80431e1a011402a802d14ee0e045cd402d805a242c544404397b62e5c1d08a7e80770ef402d808880630ef45e280311725008e00a835b001e005400c803b008a015403780430aba13ec16d8023095e2a245f58b53008f05040d5402397422e6c5cf80231689010e00c800f008612bc5b48a890fba2faa021c019001e2d5c5d08a7717362e7c0cc803d0085011600c800f00c601ba01dc019001e2f145c984af07dd00c60258a7a8033003c00c8ba5002a141c00580311752139c1b14031974a2e44283891106a229e40a089f9175a0ab427d846a8033005400c8031002a0784283800f00160a144fc803f007641a41a880450282230c2588bd917ae06640234045972e2e845cd8b9f05c206640bd403b801e022402f84fb08a212f42fa885f173e12c45ec4031802a0784029800f002a0a145dc8bc3172612c42fc803111d23372018d06906a23f6c5de836917810056007805d002a005e5da801717210056007805d17560054018800b00762e4403484e700da04a42c081ad065a2ecc1b880450a5101b6007805d002a002c0188bab00762e4403484e7037201b42d18503038a1512036cbb306ca2ec2034c851168e0b6c53c814103562ec201dcbaf0076078c5d4405d8062003c034805d00da0ef43fd83bd168a242c5a9406d82ee010a034c00f00620054034806d17aa2e6425887fb169d01b6036806f8ff623a45a8406d811e156c228819706ae243c25e896912ce0192034c06d17322d3c3fd885105b601a409881ab17bd01b60bb815516a1010e5a98b4500b229ba01dc72910a20f747e9830d0876020a00ac031001e002c01d8bab16b2010c0368bb5172229e42578141033a0052036cbab176201545d682ad028a057c5d9404397562e445d784ab06422ec201dc031001e002c01d804300bb2f841cf8b98808701740cc83550a1e1ac43408fab112500ee005800f0062010c01d8b5f173207d4034cbdf04d63cca01dc03b16ae29c40a0805516ca2d840cc8355008f0ab4235403b80aa00ec0fa804703320d547998f27028219342448a82808f133c4b8896f150e2f8c0af8047055a2fa4321867f0d5e0a6c14c837111c60d4c0ff40438062003c005806900862f745af8be103f2129c036406380c62e742578be680c712ac2538ba2808701740cc804316c62d5c5a68a708087010c190405d973e2fac02c8a8680870174031819906aa010c5ce40698062003c005806917ba2d7c5cc81f5095601b67958bde80d301a42c0847f00be06b47bf806317422e7c1b8837280d300ec03184790cfe01a45b08be301e22a0a034c77f17ca))) (q (q (ReplayFast.packedGroup 6 0x184614805106be067c01785f500d60094011406180c20a74614835f00a1019e170867f1e2a288c150806880c7029c0074057801e0f82027c0a9001d01260048d18807f009c64f40358e4200d201cc19700ed00c656d82ad00a2277c5474027804e012401f8039006211fc7bf805100ae37041b883391df201c201cc027009200e201fc027006211fc05f8063007e0a14428804f05b63be40424063806211fc05f802703c236aa013c041004e00c423f81e12075009e02080270146001403140278ab6009a018c04900620a140338039007e36946d6906906a20242033c03107b6141c0408066806301242ad80310072028c0208095040a018e6af804d806a3c3455f82e1053a0d546b340398072369a018c005009200c46d28dad00c601540268ad080c7369415680bd07ba214416d8ad11b22000c0a08b83039602bc7cc4031800a012401f885105b602f401a802f00a23c340cc8063121a00c46ec406380c62b4a05ec013002a3454107803e809b0b84043403f809a00fc56980bd01622b6205ec00304ea002a01fc055009a00fc05e8050818336f45a68d92807f015401f804d1a2e030402840c5810e347a060c05703c2006201fc04d08fe014405e8d171a3e00fc04340bd833201ec031c0230282364a026c0390093002400383db136900e605e8d1880570bbc0158063009a00e40a58048817b36dc0608dc7050a41a402a83511b2a02f4061c19900a103066db80c100aa01f603e802c818336546e48db703320d5405ec0bd15a902fe7bf80068093012400540bb832e1e5205bcc1d032e369a05ac00f1b4d02c602b805080bb017c32b82851b460eac68940519a4601446f28d9f00ba01546e480b1005e1784001800b215e292456f83d905b6309c0a08f09195502c66df805d00aa37746e4804500a237941838913184d01766df8dc900f62b7a028cadf1b3e014469181411b6207d40594051995601446d88de900ba002c05880751b9201546df821b15bd02c66918dbf1bba367c0fb8c271df23c5c24a8657048a015202ecde90752367a028c05d1b7e37246918cab01b6367c56f806d1e0601ec058805503d20c92007c00f00a101ee007807a8167003c78e40b1801e2252056c00f05f502ae007811a8153003c26b40a7801e040a052c00f0415026e00789e48133003c4ea4097801e0dd2049c00f0411024600782fc810f003c8394085801e3e9203bc00f12a901ce0078f2a80e3003c38c406f801e3cd2036c00f0da901a600782ca80c7003c09a405d80ba002a02acd1b15ae015400785c70282365a030c00f0ced017e00786da80af003c1904055873236a2025c1f718c5011e0078814808b000c005403d801e3e6a005c00b170900ee7968035801e1b42018c6af0cfe27c2017c00f08f1002e5c3800f00162e2c4f28b42805b003c12f4029801e03fa011c00f0b8d002e00a800f0052002c5c78b83171a066436d865705d22d542ae82db00462e12014cb85001e2e345c48a7505c2008e3248b428017019c0058b870df2002c0338023050a2e22011c00f0016019c5c3807b04cd007e0438d9480370de448b81dd075d005e1bc8076801f00ec00b800f014601046af803b002e003c02084b11a59003e00b802d002e00c400b8029003e03ec011847f006a0594007847f02ca13f406b822f05a6006c262809904620522011c01f008600a200fc01f002e07f400b801f049e008c0178029002e007c01880051c2600f433f8001172a245c1718a48807b18b479e81991bd900be00f8017000a34b47078e151bda0aac6174029803e005c0e9801f002e012c0148023003e00bc00b403b800a005a017c00512be00040918b948047007c1218016803f005c00f84af0045007e014801f002e00bc01d8005012500ee01884af007a010c02a4035808613f423f80350075010e23f8165215e0f4c022403d895e001402a8ebd1492045404282db033e212a017c017095e010a014c02d002d007e00b802d002e12bc00f8027800a025200fc4af000a257c00280551d6e266c0424017801a005c01484b1003e009c01784b11b9a094c02b84b11ba636e4023803d067a1a9c4148dc480af03046e7404786aa374a01ec4b104a60db40f681ad1b5206942a38dd31a3606647c9813107d100be6e68dd5005e0dc46e2402f9baa37340178dcf1b72374c05f8dc4805f374c6ea8dcd1b72224c35486a70e063c3401782a90b8500be5b5812b0a8e1c9c0b74027896236e42588253007a009c0638dd4804f12c412980270a0e27e4017832e807b009c197837f1baa141c4fc802f95ae374c6e78c1f007a066c6d440279b8a09d4039401f805212bc00b801f004e011c017404f850a36ea023c047194232941eb90af1365011e142820f012d00be6ef8dcb195e269c78c4027803e00a42578017004e370c0148017003e009c6db80170052007c0138c9f041e1be2013c4af004e372c0018b8f133630a2013c02f1942372442882db1b4e009c60e402f805e048c1078caa805f000c5c68b5510a20b6c5c180271685007e00f802f002e00a40238c1d184e048c0374047808e37244fe8f5f15aa0a3468c404786ae000c027829b0d0219f47af86ad1f160ec48578046809f000c1ab82a31f3e0cf416d86a714923cb4023ca75171a0a3400a402f802e007c03190af07622b4c6df8c1b02d6) (ReplayFast.packedGroup 5 0xa4000401d90de005e00680610006003400b80551b8e004c6db4017803a005c696401d8006008405180251ac2353c00e81231acd00960128b1f152e065c05c4025828202cc014804a80432c4c6af804100b23ab2009c003001201f2005c02d185d001e0cb80208007000c0068061000e3654696800b08fe004c0b28e14802700e4617400b9c1e04541118034800f000c006800700163a3c0418db68017002c001800d00c2001c01d80250026020c7648063011d00ee0058003001a001c01d8d19010635aa01dc003001a018448b8351136a0ec4003803b015600f402c808f1d5a045404582c5012500f60a080611b9607dc79980508077001c001800d0065002e23f8165001500ce56a803181062c7a005c003001a0184003800b004b34646b588cf1ad1002e0038003001a018400580139b96016456a400b80060034030800700162c7c4678b1c80170504052805e8007003401280030016001401780551a2e019c55c400b802a002c00990ae804b000c22b800d1a29000e002800d0006009402f8f5f001a015a012c00700ee008a00dc07300a1000e0068d910006364a00bc029185d001e00380170076006c01382850112013c04e401b8066005c00385070ab6346403589f905c2031200bc0170082001c013850713f2006c6508089194e02441a889108037010400380510a0e27e400b8033005e025c2fa8055013e24441a88099183a0ab46114017808200cc00380510082364c0a080251835001e1ad800680270a1402d8013002e292418e804305b601840028da5010e36b200bc3b100b6004c03a8017050a01fc003828f050a006c0078df71bf232c46fa802f1f9617d405082488037364464e8daf10f636ca00bc3cf07a6016c1bc82850a0a245c0648079038616c402940138026292416d831d01ae06b41428075005e017c33f8657031e092414e803d06a20aa4046801b01ba005a009c075050a002c162805f0cae0932005c013000a003400582bf01020112005c00d000a01440068005005e19fc02a819900ba002c002800d00622b4a02ec00d00f60302022c00d000a0172005c005008a003404280038006015403d8ace8007000c005805d80ea326c02e8c16810b004c0068045090200bc0408067128224fc0618070810301ac03bc1f7017202cc0cb8141151d01c602f86571ebe03e401a8077031a04fc09e81c9093901160068071000a0112038c005001a364c009800d15a6306c0cb87950fb607dc64f82750045016e1e9805a80d70154142802280d3003c6d24061816a37b201dc6f31a9d00e60da8038805b0d5c016400180022d2a012c03b1f2d008e6938ae11b86)) (q (ReplayFast.packedGroup 4 0x345c0018009002a0062000c001000600240028006801700140004007800e003c0068027004600440058054802301bc35680d5139e0a94000400b8016305a007c003001d0036001800d001f001c6cc400d801a003c008800719350046008806e801b003c00680131b2600560588000802707d400d400d801a327c4ca8993005e01941aa8050801b0afc0068088801f001c6c8400d808e0002005c02d1b25001e0008007001602c40078023001a07d401f400f83ee003660d80bb15a5002e034800b000e01540168c18800f000c6d5800315b230840cb80070fb6008c0138ca480170004005800315b201ec6dd400b8002002c569809b151d002e00082bf001600340118047004e0222006c3c1006e190478a86af047e11ba005c07b1b4900060018009001a003c0058d95028236dc00082e1125e01b42ee8f030055003e0078d4f0006003c000804d1ac1003e000800f01fa0032007c00300120034706801f0002096c6fe400d8006002456a8ae7157e0104018400b80060122000c00300020034009800f1c1a002c6fe400f8146003c00a80251ac50056051808301f635ac0568032802700347058d5f0082020c756400d8026003402a4013801a36dc00180131b8d0006000800d00c200342408d1913d2279c6ca80b700e1000600b801d002a) (ReplayFast.packedGroup 0 0x400180090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24661 : (runProg 6 (evenMask 217) (s24661,get4 s24661 0) p24661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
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
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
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
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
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
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h66 h68 h69 h73 h75 h85 h89 h99 h115 h117 h118 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s24661 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5089,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1502,(R (R Z6458 u85 85) u99 99),Z1502,Z1502⟩,⟨(R u112 Z2375 112),(R (R Z7202 u74 74) u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3437,(R (R Z7645 u85 85) u98 98),Z3437,Z3437⟩⟩,⟨⟨(R (R Z586 u4 4) u11 11),Z5330,(R (R Z586 u4 4) u11 11),(R (R Z586 u4 4) u11 11)⟩,⟨(R u96 Z1648 96),(R Z6894 u70 70),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2628,(R Z7292 u74 74),Z2628,Z2628⟩,⟨Z3641,(R Z7732 u89 89),Z3641,Z3641⟩⟩,⟨⟨(R u3 Z953 3),Z5743,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z2007,(R (R Z6990 u70 70) u89 89),Z2007,Z2007⟩,⟨Z2891,(R Z7476 u122 122),Z2891,Z2891⟩,Z3849⟩,⟨⟨(R u96 Z1244 96),(R (R Z6197 u74 74) u99 99),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u75 Z2234 75),(R Z7095 u85 85),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R Z3157 u117 117),(R Z7551 u82 82),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4900⟩⟩,⟨⟨⟨Z262,Z5144,Z262,Z262⟩,⟨(R u32 Z1535 32),(R (R Z6495 u89 89) u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2407 48),(R Z7220 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3465,(R Z7665 u85 85),Z3465,Z3465⟩⟩,⟨⟨Z647,Z5432,Z647,Z647⟩,⟨(R u3 Z1772 3),(R (R Z6915 u70 70) u74 74),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R Z2676 u115 115),(R Z7414 u99 99),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3679,(R Z7768 u98 98),Z3679,Z3679⟩⟩,⟨⟨(R u68 Z1021 68),Z5799,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u48 Z2048 48),(R Z7009 u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3009,(R Z7497 u82 82),Z3009,Z3009⟩,Z3871⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z6318,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2275 112),(R Z7116 u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3236,(R Z7576 u85 85),Z3236,Z3236⟩,Z4924⟩⟩,⟨⟨⟨Z336,Z5208,Z336,Z336⟩,⟨(R u32 Z1579 32),(R Z6580 u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2457 48),(R (R Z7240 u74 74) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3524,(R Z7687 u85 85),Z3524,Z3524⟩⟩,⟨⟨Z697,Z5484,Z697,Z697⟩,⟨Z1873,(R (R Z6951 u70 70) u82 82),Z1873,Z1873⟩,⟨(R u118 Z2778 118),(R Z7433 u85 85),(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3756,(R Z7792 u99 99),Z3756,Z3756⟩⟩,⟨⟨Z1101,(R Z6051 u70 70),Z1101,Z1101⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7039 u74 74) u82 82),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3047 u115 115),(R (R Z7514 u82 82) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4735⟩,⟨⟨Z1404,(R (R Z6358 u82 82) u89 89),Z1404,Z1404⟩,⟨Z2312,(R (R Z7134 u98 98) u122 122),Z2312,Z2312⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7595 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4958⟩⟩,⟨⟨⟨Z472,Z5263,Z472,Z472⟩,⟨(R u32 Z1629 32),Z6660,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2475 112),(R (R Z7263 u74 74) u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3595,(R Z7708 u89 89),Z3595,Z3595⟩⟩,⟨⟨Z777,Z5658,Z777,Z777⟩,⟨Z1931,(R Z6970 u70 70),Z1931,Z1931⟩,⟨(R Z2813 u51 51),(R Z7452 u98 98),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3797,Z7817,Z3797,Z3797⟩⟩,⟨⟨(R Z1196 u85 85),(R Z6102 u74 74),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2158,Z7076,Z2158,Z2158⟩,⟨Z3109,(R (R Z7532 u82 82) u99 99),Z3109,Z3109⟩,Z4771⟩,⟨⟨(R u96 Z1452 96),(R Z6404 u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2343,Z7157,Z2343,Z2343⟩,⟨Z3378,(R Z7620 u122 122),Z3378,Z3378⟩,Z5057⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z178 66) 68),Z5100,(R u68 (R u66 Z178 66) 68),(R u68 (R u66 Z178 66) 68)⟩,⟨(R Z1515 u89 89),(R Z6465 u85 85),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2385 112),(R (R (R Z7206 u74 74) u82 82) u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3446,(R (R Z7651 u85 85) u98 98),Z3446,Z3446⟩⟩,⟨⟨(R Z591 u4 4),Z5368,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1652 96),(R Z6900 u70 70),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2648,(R (R Z7401 u82 82) u98 98),Z2648,Z2648⟩,⟨Z3656,(R (R Z7737 u98 98) u99 99),Z3656,Z3656⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5762,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z2024 u99 99),(R (R Z6995 u70 70) u98 98),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z2942 u89 89) u122 122),Z7484,(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩,Z3856⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z6205 u74 74),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2247 48),Z7099,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3184 u54 54),(R (R Z7561 u82 82) u122 122),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z4907⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5158,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1556 96),(R (R Z6524 u89 89) u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2411 48),(R Z7226 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3491,(R (R Z7670 u85 85) u122 122),Z3491,Z3491⟩⟩,⟨⟨(R Z667 u73 73),Z5436,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1818,(R (R Z6935 u70 70) u89 89),Z1818,Z1818⟩,⟨(R u49 Z2693 49),Z7419,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3699,(R (R Z7773 u99 99) u122 122),Z3699,Z3699⟩⟩,⟨⟨(R u68 Z1025 68),Z5852,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u112 Z2064 112),(R Z7014 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7501 u82 82) u85 85) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3876⟩,⟨⟨(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),Z6323,(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2285 112),(R Z7120 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3255,(R Z7580 u89 89),Z3255,Z3255⟩,Z4929⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5214,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1598,(R (R Z6592 u99 99) u122 122),Z1598,Z1598⟩,⟨(R u48 Z2461 48),(R (R (R Z7245 u74 74) u89 89) u122 122),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3533,(R (R Z7693 u89 89) u98 98),Z3533,Z3533⟩⟩,⟨⟨(R Z721 u70 70),Z5543,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R (R Z6956 u70 70) u82 82) u122 122),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z7437 u89 89),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,⟨Z3761,(R Z7796 u99 99),Z3761,Z3761⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R Z6062 u70 70) u98 98),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7043 u74 74) u98 98),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3054,(R (R (R Z7519 u82 82) u89 89) u122 122),Z3054,Z3054⟩,Z4740⟩,⟨⟨(R u32 Z1418 32),(R (R Z6365 u82 82) u99 99),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2316,(R Z7138 u99 99),Z2316,Z2316⟩,⟨Z3322,(R (R Z7602 u99 99) u122 122),Z3322,Z3322⟩,Z4968⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5267,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1634 32),(R Z6692 u122 122),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2479 112),(R Z7270 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3614,(R Z7712 u89 89),Z3614,Z3614⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5692,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u118 Z1953 118),(R (R Z6974 u70 70) u85 85),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2833,(R Z7457 u99 99),Z2833,Z2833⟩,⟨Z3820,Z7832,Z3820,Z3820⟩⟩,⟨⟨(R u32 Z1210 32),Z6139,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2185 u74 74) u122 122),Z7081,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3121,(R (R Z7537 u82 82) u99 99),Z3121,Z3121⟩,Z4777⟩,⟨⟨Z1466,(R Z6415 u99 99),Z1466,Z1466⟩,⟨Z2347,(R Z7170 u122 122),Z2347,Z2347⟩,⟨Z3394,(R Z7631 u122 122),Z3394,Z3394⟩,Z5061⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z182 66) 68),Z5122,(R u68 (R u66 Z182 66) 68),(R u68 (R u66 Z182 66) 68)⟩,⟨(R u32 Z1520 32),(R Z6480 u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2389 112),(R (R (R Z7212 u74 74) u82 82) u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3454,(R (R Z7656 u85 85) u99 99),Z3454,Z3454⟩⟩,⟨⟨Z621,Z5400,Z621,Z621⟩,⟨(R u96 Z1656 96),(R (R (R Z6905 u70 70) u74 74) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7405 u82 82),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3665,(R Z7744 u98 98),Z3665,Z3665⟩⟩,⟨⟨Z990,Z5770,Z990,Z990⟩,⟨(R u48 Z2032 48),(R (R Z7000 u70 70) u98 98),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2965,Z7488,Z2965,Z2965⟩,Z3861⟩,⟨⟨Z1312,(R Z6294 u82 82),Z1312,Z1312⟩,⟨(R u48 Z2254 48),(R (R Z7107 u85 85) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3207 u122 122),(R (R Z7567 u85 85) u89 89),(R Z3207 u122 122),(R Z3207 u122 122)⟩,Z4913⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5183,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1560 96),(R (R Z6557 u98 98) u122 122),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2431 112),(R (R Z7230 u74 74) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3500,(R (R Z7675 u85 85) u122 122),Z3500,Z3500⟩⟩,⟨⟨Z676,Z5440,Z676,Z676⟩,⟨Z1832,(R Z6942 u70 70),Z1832,Z1832⟩,⟨(R u49 Z2700 49),(R (R Z7423 u85 85) u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3706,(R Z7778 u99 99),Z3706,Z3706⟩⟩,⟨⟨Z1051,Z5872,Z1051,Z1051⟩,⟨(R u112 Z2071 112),(R (R Z7019 u70 70) u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3029,(R (R Z7505 u82 82) u85 85),Z3029,Z3029⟩,Z3880⟩,⟨⟨Z1371,(R Z6338 u122 122),Z1371,Z1371⟩,⟨Z2295,(R (R Z7125 u89 89) u122 122),Z2295,Z2295⟩,⟨Z3261,(R (R Z7585 u89 89) u122 122),Z3261,Z3261⟩,Z4933⟩⟩,⟨⟨⟨(R Z374 u4 4),Z5236,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u96 Z1603 96),Z6605,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2466 48),(R (R Z7253 u74 74) u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3557,(R (R Z7697 u89 89) u99 99),Z3557,Z3557⟩⟩,⟨⟨Z739,Z5581,Z739,Z739⟩,⟨Z1899,(R (R Z6960 u70 70) u89 89),Z1899,Z1899⟩,⟨Z2789,(R Z7442 u89 89),Z2789,Z2789⟩,⟨Z3765,Z7804,Z3765,Z3765⟩⟩,⟨⟨Z1163,(R (R Z6066 u70 70) u99 99),Z1163,Z1163⟩,⟨Z2136,(R (R Z7050 u74 74) u122 122),Z2136,Z2136⟩,⟨Z3086,(R (R Z7523 u82 82) u98 98),Z3086,Z3086⟩,Z4746⟩,⟨⟨(R u32 Z1426 32),(R Z6373 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2330,(R Z7143 u99 99),Z2330,Z2330⟩,⟨Z3335,Z7608,Z3335,Z3335⟩,Z4980⟩⟩,⟨⟨⟨(R u75 Z548 75),Z5287,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1639 32),(R Z6886 u70 70),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2483 112),(R Z7276 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3618,(R Z7717 u89 89),Z3618,Z3618⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5712,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1978,(R (R (R Z6979 u70 70) u85 85) u122 122),Z1978,Z1978⟩,⟨(R (R Z2839 u115 115) u117 117),Z7461,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3828⟩,⟨⟨(R u32 Z1218 32),(R Z6159 u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2203,(R (R Z7085 u82 82) u98 98),Z2203,Z2203⟩,⟨(R Z3131 u57 57),(R Z7542 u82 82),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4800⟩,⟨⟨Z1480,Z6436,Z1480,Z1480⟩,⟨(R u48 Z2351 48),(R (R Z7190 u74 74) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3412,(R (R Z7636 u85 85) u89 89),Z3412,Z3412⟩,Z5065⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5139,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1531 32),(R Z6490 u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2403 48),(R (R Z7216 u74 74) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3460,(R Z7660 u85 85),Z3460,Z3460⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5423,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6909 u70 70) u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2672,(R Z7410 u82 82),Z2672,Z2672⟩,⟨Z3671,(R (R Z7751 u98 98) u122 122),Z3671,Z3671⟩⟩,⟨⟨Z1004,Z5786,Z1004,Z1004⟩,⟨(R u48 Z2041 48),(R (R Z7005 u70 70) u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7492 u82 82) u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3866⟩,⟨⟨Z1316,(R Z6306 u89 89),Z1316,Z1316⟩,⟨(R u48 Z2261 48),(R Z7111 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3225,(R Z7571 u85 85),Z3225,Z3225⟩,Z4919⟩⟩,⟨⟨⟨Z310,Z5189,Z310,Z310⟩,⟨(R u32 Z1575 32),(R Z6570 u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2435 112),(R (R Z7236 u74 74) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3517,(R Z7683 u85 85),Z3517,Z3517⟩⟩,⟨⟨Z680,Z5460,Z680,Z680⟩,⟨(R Z1844 u4 4),(R (R Z6946 u70 70) u82 82),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u118 Z2774 118),(R Z7428 u85 85),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3719,(R Z7783 u99 99),Z3719,Z3719⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5951,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2083,(R Z7026 u70 70),Z2083,Z2083⟩,⟨Z3037,(R (R Z7510 u82 82) u85 85),Z3037,Z3037⟩,Z3885⟩,⟨⟨(R u75 Z1394 75),(R Z6351 u82 82),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2307,(R Z7129 u98 98),Z2307,Z2307⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7589 u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4941⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5258,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1607 96),Z6623,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2471 48),(R (R Z7257 u74 74) u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3572,(R (R (R Z7702 u89 89) u99 99) u122 122),Z3572,Z3572⟩⟩,⟨⟨(R Z749 u11 11),Z5607,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6964 u70 70),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2797,(R Z7446 u98 98),Z2797,Z2797⟩,⟨Z3773,Z7813,Z3773,Z3773⟩⟩,⟨⟨Z1191,(R Z6080 u70 70),Z1191,Z1191⟩,⟨Z2146,(R Z7071 u89 89),Z2146,Z2146⟩,⟨(R Z3104 u122 122),(R (R (R Z7528 u82 82) u98 98) u122 122),(R Z3104 u122 122),(R Z3104 u122 122)⟩,Z4763⟩,⟨⟨(R u96 Z1444 96),(R (R Z6392 u82 82) u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2339,(R Z7149 u122 122),Z2339,Z2339⟩,⟨Z3343,Z7612,Z3343,Z3343⟩,Z5006⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5305,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1644 96),(R (R Z6890 u70 70) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7287 u74 74) u122 122),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3633,(R (R Z7727 u89 89) u122 122),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5720,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1993,(R (R Z6985 u70 70) u89 89),Z1993,Z1993⟩,⟨Z2865,Z7468,Z2865,Z2865⟩,Z3832⟩,⟨⟨(R u96 Z1232 96),(R Z6182 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u75 Z2219 75),(R Z7089 u82 82),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3152 u117 117),(R Z7546 u82 82),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4860⟩,⟨⟨Z1485,(R (R Z6452 u85 85) u89 89),Z1485,Z1485⟩,⟨(R u48 Z2361 48),(R Z7195 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3432,(R (R Z7641 u85 85) u89 89),Z3432,Z3432⟩,Z5071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5091,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1508,(R (R Z6459 u85 85) u99 99),Z1508,Z1508⟩,⟨(R u112 Z2376 112),(R (R (R Z7203 u74 74) u82 82) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3439,(R (R Z7648 u85 85) u98 98),Z3439,Z3439⟩⟩,⟨⟨(R (R Z587 u4 4) u11 11),Z5336,(R (R Z587 u4 4) u11 11),(R (R Z587 u4 4) u11 11)⟩,⟨(R u96 Z1649 96),(R Z6895 u70 70),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2645,(R Z7398 u82 82),Z2645,Z2645⟩,⟨Z3644,(R (R Z7733 u98 98) u99 99),Z3644,Z3644⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5744,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2017,(R (R Z6991 u70 70) u89 89),Z2017,Z2017⟩,⟨(R u113 Z2930 113),Z7477,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3852⟩,⟨⟨(R u96 Z1245 96),(R (R Z6198 u74 74) u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2236 u99 99),(R Z7096 u89 89),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3158,(R Z7553 u82 82),Z3158,Z3158⟩,Z4904⟩⟩,⟨⟨⟨Z263,Z5145,Z263,Z263⟩,⟨(R u96 Z1547 96),(R (R Z6496 u89 89) u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2408 48),(R Z7221 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3467,(R Z7666 u85 85),Z3467,Z3467⟩⟩,⟨⟨Z648,Z5433,Z648,Z648⟩,⟨(R u3 Z1774 3),(R (R Z6916 u70 70) u74 74),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R Z2677 u115 115),Z7415,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3680,(R Z7769 u99 99),Z3680,Z3680⟩⟩,⟨⟨Z1022,Z5840,Z1022,Z1022⟩,⟨(R u48 Z2050 48),(R Z7010 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3018,(R (R Z7498 u82 82) u122 122),Z3018,Z3018⟩,Z3873⟩,⟨⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z6319,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2279 112),(R Z7117 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3248,(R Z7577 u85 85),Z3248,Z3248⟩,Z4926⟩⟩,⟨⟨⟨Z346,Z5209,Z346,Z346⟩,⟨(R u32 Z1580 32),(R Z6588 u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2458 48),(R (R Z7241 u74 74) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3525,(R (R (R Z7688 u89 89) u98 98) u99 99),Z3525,Z3525⟩⟩,⟨⟨Z707,Z5487,Z707,Z707⟩,⟨Z1874,(R (R Z6952 u70 70) u82 82),Z1874,Z1874⟩,⟨(R u118 Z2780 118),(R (R Z7434 u89 89) u98 98),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3758,(R Z7793 u99 99),Z3758,Z3758⟩⟩,⟨⟨Z1103,(R (R Z6054 u70 70) u85 85),Z1103,Z1103⟩,⟨Z2110,(R Z7040 u74 74),Z2110,Z2110⟩,⟨(R Z3049 u115 115),(R (R Z7515 u82 82) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4736⟩,⟨⟨(R u75 Z1405 75),(R (R Z6361 u82 82) u98 98),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2313,(R Z7135 u98 98),Z2313,Z2313⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7596 u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z4959⟩⟩,⟨⟨⟨Z478,Z5264,Z478,Z478⟩,⟨(R u32 Z1630 32),(R Z6664 u122 122),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2476 112),(R (R Z7264 u74 74) u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3596,(R (R Z7709 u89 89) u122 122),Z3596,Z3596⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5665,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1945 u54 54),(R (R (R Z6971 u70 70) u85 85) u89 89),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2821,(R Z7453 u99 99),Z2821,Z2821⟩,⟨Z3799,(R Z7820 u122 122),Z3799,Z3799⟩⟩,⟨⟨(R Z1198 u85 85),(R Z6114 u82 82),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2159,Z7078,Z2159,Z2159⟩,⟨Z3114,(R (R Z7533 u82 82) u99 99),Z3114,Z3114⟩,Z4773⟩,⟨⟨(R u96 Z1456 96),(R Z6406 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2344,(R Z7160 u122 122),Z2344,Z2344⟩,⟨Z3380,Z7622,Z3380,Z3380⟩,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z179 66) 68),Z5104,(R u68 (R u66 Z179 66) 68),(R u68 (R u66 Z179 66) 68)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6468 u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2386 112),(R (R Z7207 u74 74) u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3447,(R (R Z7652 u85 85) u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z5375,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u96 Z1653 96),(R (R Z6902 u70 70) u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7402 u82 82) u99 99),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3658,(R (R (R Z7738 u98 98) u99 99) u122 122),Z3658,Z3658⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5764,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2027,(R (R Z6997 u70 70) u98 98),Z2027,Z2027⟩,⟨Z2958,Z7485,Z2958,Z2958⟩,Z3858⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6221 u74 74) u122 122),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2248 48),Z7100,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u118 Z3193 118),(R Z7562 u82 82),(R u118 Z3193 118),(R u118 Z3193 118)⟩,Z4908⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5160,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1557 96),(R Z6530 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3493,(R Z7671 u85 85),Z3493,Z3493⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5437,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1820,(R (R Z6937 u70 70) u99 99),Z1820,Z1820⟩,⟨(R u49 Z2694 49),(R Z7420 u122 122),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3701,(R Z7774 u99 99),Z3701,Z3701⟩⟩,⟨⟨(R u68 Z1035 68),Z5859,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u112 Z2065 112),(R Z7015 u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7502 u82 82) u85 85) u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3877⟩,⟨⟨(R (R (R Z1359 u74 74) u82 82) u122 122),Z6324,(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,⟨(R u112 Z2286 112),(R Z7121 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3258,(R Z7581 u89 89),Z3258,Z3258⟩,Z4930⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5217,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1599 96),(R Z6596 u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2462 48),(R (R Z7247 u74 74) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3534,(R (R (R Z7694 u89 89) u98 98) u122 122),Z3534,Z3534⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5547,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6957 u70 70) u82 82),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7438 u89 89),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3762,Z7799,Z3762,Z3762⟩⟩,⟨⟨Z1148,(R (R Z6063 u70 70) u98 98),Z1148,Z1148⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z7044 u74 74) u99 99),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3067,(R (R Z7520 u82 82) u89 89),Z3067,Z3067⟩,Z4741⟩,⟨⟨(R u32 Z1419 32),(R (R Z6366 u82 82) u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2318,(R Z7139 u99 99),Z2318,Z2318⟩,⟨Z3328,(R Z7604 u99 99),Z3328,Z3328⟩,Z4969⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5272,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1636 32),Z6696,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2480 112),(R Z7271 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3615,(R Z7714 u89 89),Z3615,Z3615⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5704,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u118 Z1958 118),(R (R Z6975 u70 70) u85 85),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7458 u99 99) u122 122),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3821,Z7839,Z3821,Z3821⟩⟩,⟨⟨(R u32 Z1212 32),Z6144,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u122 122),(R Z7082 u82 82),(R (R (R Z2188 u74 74) u98 98) u122 122),(R (R (R Z2188 u74 74) u98 98) u122 122)⟩,⟨(R Z3127 u57 57),(R (R Z7538 u82 82) u99 99),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4778⟩,⟨⟨Z1472,(R Z6416 u99 99),Z1472,Z1472⟩,⟨Z2348,(R Z7171 u122 122),Z2348,Z2348⟩,⟨Z3395,(R (R (R Z7633 u85 85) u89 89) u98 98),Z3395,Z3395⟩,Z5062⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z183 66) 68),Z5127,(R u68 (R u66 Z183 66) 68),(R u68 (R u66 Z183 66) 68)⟩,⟨(R u32 Z1521 32),(R (R Z6482 u85 85) u122 122),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2390 112),(R (R Z7213 u74 74) u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3455,(R (R (R Z7657 u85 85) u99 99) u122 122),Z3455,Z3455⟩⟩,⟨⟨Z622,Z5414,Z622,Z622⟩,⟨(R u96 Z1657 96),(R (R (R Z6906 u70 70) u74 74) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2665,(R Z7407 u82 82),Z2665,Z2665⟩,⟨Z3666,(R (R Z7745 u98 98) u122 122),Z3666,Z3666⟩⟩,⟨⟨Z991,Z5771,Z991,Z991⟩,⟨(R u48 Z2035 48),(R (R Z7001 u70 70) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7489 u82 82) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3862⟩,⟨⟨Z1313,Z6297,Z1313,Z1313⟩,⟨(R u48 Z2255 48),(R (R Z7108 u85 85) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3211,(R (R Z7568 u85 85) u98 98),Z3211,Z3211⟩,Z4915⟩⟩,⟨⟨⟨(R u3 Z307 3),Z5184,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨(R u96 Z1561 96),(R (R Z6560 u98 98) u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2432 112),(R (R Z7231 u74 74) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3509,(R Z7676 u85 85),Z3509,Z3509⟩⟩,⟨⟨Z677,Z5442,Z677,Z677⟩,⟨Z1839,(R (R Z6943 u70 70) u122 122),Z1839,Z1839⟩,⟨(R Z2705 u54 54),(R (R Z7424 u85 85) u98 98),(R Z2705 u54 54),(R Z2705 u54 54)⟩,⟨Z3710,(R (R Z7779 u99 99) u122 122),Z3710,Z3710⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z5879 u70 70),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u112 Z2073 112),(R Z7020 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3031,(R (R Z7506 u82 82) u85 85),Z3031,Z3031⟩,Z3881⟩,⟨⟨Z1373,Z6342,Z1373,Z1373⟩,⟨Z2300,(R Z7126 u89 89),Z2300,Z2300⟩,⟨Z3262,(R Z7586 u89 89),Z3262,Z3262⟩,Z4934⟩⟩,⟨⟨⟨(R Z375 u4 4),Z5242,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u96 Z1604 96),Z6607,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2467 48),(R (R (R Z7254 u74 74) u98 98) u122 122),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3559,(R (R Z7698 u89 89) u99 99),Z3559,Z3559⟩⟩,⟨⟨Z740,Z5597,Z740,Z740⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6961 u70 70) u98 98),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2790,(R Z7443 u89 89),Z2790,Z2790⟩,⟨Z3767,(R Z7805 u122 122),Z3767,Z3767⟩⟩,⟨⟨Z1164,(R (R Z6067 u70 70) u99 99),Z1164,Z1164⟩,⟨Z2138,(R Z7052 u74 74),Z2138,Z2138⟩,⟨(R Z3100 u122 122),(R (R Z7524 u82 82) u98 98),(R Z3100 u122 122),(R Z3100 u122 122)⟩,Z4749⟩,⟨⟨(R u32 Z1430 32),(R Z6380 u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2332,(R Z7144 u99 99),Z2332,Z2332⟩,⟨Z3337,(R Z7609 u122 122),Z3337,Z3337⟩,Z4981⟩⟩,⟨⟨⟨(R u75 Z557 75),Z5298,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1640 32),(R (R Z6887 u70 70) u82 82),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2484 112),(R Z7277 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3619,(R Z7719 u89 89),Z3619,Z3619⟩⟩,⟨⟨Z894,Z5715,Z894,Z894⟩,⟨Z1988,(R (R (R Z6982 u70 70) u89 89) u98 98),Z1988,Z1988⟩,⟨Z2840,Z7462,Z2840,Z2840⟩,Z3829⟩,⟨⟨(R u32 Z1219 32),(R Z6160 u122 122),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2211 u11 11),(R (R Z7086 u82 82) u99 99),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3132,(R (R Z7543 u82 82) u122 122),Z3132,Z3132⟩,Z4808⟩,⟨⟨Z1482,(R Z6438 u122 122),Z1482,Z1482⟩,⟨(R u48 Z2352 48),(R (R Z7191 u74 74) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3417,(R (R Z7637 u85 85) u89 89),Z3417,Z3417⟩,Z5068⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5140,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1532 32),(R Z6492 u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2404 48),(R (R Z7217 u74 74) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3462,(R Z7661 u85 85),Z3462,Z3462⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5427,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6910 u70 70) u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2673,(R Z7411 u85 85),Z2673,Z2673⟩,⟨Z3672,(R (R Z7756 u98 98) u122 122),Z3672,Z3672⟩⟩,⟨⟨(R Z1010 u4 4),Z5787,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u48 Z2044 48),(R (R (R Z7006 u70 70) u99 99) u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2999,(R Z7493 u82 82),Z2999,Z2999⟩,Z3868⟩,⟨⟨Z1317,(R Z6310 u98 98),Z1317,Z1317⟩,⟨(R u112 Z2269 112),(R Z7112 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3232,(R Z7572 u85 85),Z3232,Z3232⟩,Z4921⟩⟩,⟨⟨⟨Z320,Z5192,Z320,Z320⟩,⟨(R u32 Z1576 32),(R Z6571 u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2436 112),(R (R Z7237 u74 74) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3519,(R Z7684 u85 85),Z3519,Z3519⟩⟩,⟨⟨Z692,Z5468,Z692,Z692⟩,⟨(R u68 Z1864 68),(R (R (R Z6947 u70 70) u82 82) u85 85),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u118 Z2775 118),(R Z7430 u85 85),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3733,(R (R Z7784 u99 99) u122 122),Z3733,Z3733⟩⟩,⟨⟨Z1095,(R (R Z6035 u70 70) u74 74),Z1095,Z1095⟩,⟨Z2084,(R (R Z7031 u70 70) u122 122),Z2084,Z2084⟩,⟨Z3038,(R (R Z7511 u82 82) u85 85),Z3038,Z3038⟩,Z3886⟩,⟨⟨Z1395,(R (R Z6353 u82 82) u85 85),Z1395,Z1395⟩,⟨Z2309,(R Z7130 u98 98),Z2309,Z2309⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7590 u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4953⟩⟩,⟨⟨⟨(R u68 Z385 68),Z5259,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1608 96),Z6632,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2472 112),(R (R Z7258 u74 74) u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3575,(R (R Z7704 u89 89) u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u75 Z761 75),Z5632,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1924,(R Z6965 u70 70),Z1924,Z1924⟩,⟨Z2801,(R Z7449 u98 98),Z2801,Z2801⟩,⟨Z3774,Z7814,Z3774,Z3774⟩⟩,⟨⟨Z1192,(R Z6088 u70 70),Z1192,Z1192⟩,⟨Z2150,(R Z7072 u98 98),Z2150,Z2150⟩,⟨Z3105,(R (R Z7529 u82 82) u98 98),Z3105,Z3105⟩,Z4768⟩,⟨⟨(R u96 Z1445 96),(R Z6397 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2340,Z7151,Z2340,Z2340⟩,⟨Z3372,Z7614,Z3372,Z3372⟩,Z5007⟩⟩,⟨⟨⟨(R u75 (R Z563 u67 67) 75),Z5306,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1645 96),(R (R Z6891 u70 70) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2508 113),(R Z7288 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3635,(R Z7728 u89 89),Z3635,Z3635⟩⟩,⟨⟨Z936,Z5727,Z936,Z936⟩,⟨Z1994,(R (R Z6986 u70 70) u89 89),Z1994,Z1994⟩,⟨(R Z2866 u54 54),Z7470,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3842⟩,⟨⟨(R u96 Z1235 96),(R Z6184 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u75 Z2225 75),(R (R Z7092 u82 82) u122 122),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3153 u117 117),(R Z7548 u82 82),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4862⟩,⟨⟨Z1486,(R (R Z6453 u85 85) u98 98),Z1486,Z1486⟩,⟨(R u48 Z2362 48),(R Z7198 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3433,(R (R Z7642 u85 85) u89 89),Z3433,Z3433⟩,Z5072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5093,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6460 u85 85) u99 99),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2377 112),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3441,(R (R (R Z7649 u85 85) u98 98) u122 122),Z3441,Z3441⟩⟩,⟨⟨(R Z588 u11 11),Z5337,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1650 96),(R Z6897 u70 70),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2646,(R (R Z7399 u82 82) u85 85),Z2646,Z2646⟩,⟨Z3649,(R (R Z7734 u98 98) u99 99),Z3649,Z3649⟩⟩,⟨⟨Z967,Z5745,Z967,Z967⟩,⟨Z2018,(R (R (R Z6992 u70 70) u98 98) u99 99),Z2018,Z2018⟩,⟨(R u113 Z2933 113),Z7478,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3854⟩,⟨⟨(R u96 Z1247 96),(R (R Z6199 u74 74) u99 99),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2242,(R Z7097 u98 98),Z2242,Z2242⟩,⟨Z3164,(R (R Z7554 u82 82) u122 122),Z3164,Z3164⟩,Z4905⟩⟩,⟨⟨⟨Z267,Z5146,Z267,Z267⟩,⟨(R u96 Z1548 96),(R (R Z6498 u89 89) u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2409 48),(R Z7223 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3488,(R Z7667 u85 85),Z3488,Z3488⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5434,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u3 Z1783 3),(R (R Z6932 u70 70) u82 82),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R Z2678 u115 115),Z7416,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3684,(R Z7770 u99 99),Z3684,Z3684⟩⟩,⟨⟨(R u68 Z1023 68),Z5847,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u112 Z2058 112),(R Z7012 u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7499 u82 82),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3874⟩,⟨⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z6321,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u112 Z2280 112),(R (R Z7118 u89 89) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3250,(R (R Z7578 u89 89) u98 98),Z3250,Z3250⟩,Z4927⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5211,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1581 32),(R (R Z6590 u99 99) u122 122),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2459 48),(R (R Z7242 u74 74) u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3528,(R (R Z7689 u89 89) u98 98),Z3528,Z3528⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5499,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1879,(R (R Z6953 u70 70) u82 82),Z1879,Z1879⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z7435 u89 89) u99 99),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,⟨Z3759,(R (R Z7794 u99 99) u122 122),Z3759,Z3759⟩⟩,⟨⟨(R Z1119 u54 54),(R (R Z6058 u70 70) u89 89),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2115,(R (R Z7041 u74 74) u85 85),Z2115,Z2115⟩,⟨(R Z3051 u115 115),(R (R Z7516 u82 82) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4737⟩,⟨⟨(R u75 Z1406 75),(R (R Z6362 u82 82) u98 98),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2314,(R Z7136 u98 98),Z2314,Z2314⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7597 u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z4960⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z5265,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1632 32),Z6668,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2477 112),(R Z7265 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3608,(R Z7710 u89 89),Z3608,Z3608⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5671,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1948 u54 54),(R (R (R Z6972 u70 70) u85 85) u98 98),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2822,(R Z7454 u99 99),Z2822,Z2822⟩,⟨Z3800,(R Z7827 u122 122),Z3800,Z3800⟩⟩,⟨⟨(R u32 Z1206 32),(R Z6121 u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z7079 u122 122),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨Z3115,(R (R Z7535 u82 82) u99 99),Z3115,Z3115⟩,Z4774⟩,⟨⟨(R u96 Z1457 96),(R Z6412 u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2345,(R Z7167 u122 122),Z2345,Z2345⟩,⟨Z3392,(R Z7627 u122 122),Z3392,Z3392⟩,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z180 66) 68),Z5110,(R u68 (R u66 Z180 66) 68),(R u68 (R u66 Z180 66) 68)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6469 u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2387 112),(R (R Z7208 u74 74) u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3451,(R (R Z7653 u85 85) u99 99),Z3451,Z3451⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z5378,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1654 96),(R (R (R Z6903 u70 70) u74 74) u82 82),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7403 u82 82),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3661,(R (R Z7739 u98 98) u99 99),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5767,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z2028 u99 99),(R (R (R Z6998 u70 70) u98 98) u122 122),(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2959,(R Z7486 u122 122),Z2959,Z2959⟩,Z3859⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6224 u74 74) u122 122),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2249 48),(R Z7104 u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3194,(R Z7563 u82 82),Z3194,Z3194⟩,Z4910⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5162,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1558 96),(R Z6541 u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z7228 u74 74) u85 85) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3495,(R Z7672 u85 85),Z3495,Z3495⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5438,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1821,(R Z6939 u70 70),Z1821,Z1821⟩,⟨(R u49 Z2698 49),Z7421,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3703,(R Z7775 u99 99),Z3703,Z3703⟩⟩,⟨⟨(R Z1037 u82 82),Z5870,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u112 Z2067 112),(R Z7016 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3026,(R (R (R Z7503 u82 82) u85 85) u99 99),Z3026,Z3026⟩,Z3878⟩,⟨⟨Z1360,Z6326,Z1360,Z1360⟩,⟨(R u112 Z2287 112),(R Z7122 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3259,(R Z7582 u89 89),Z3259,Z3259⟩,Z4931⟩⟩,⟨⟨⟨Z353,Z5224,Z353,Z353⟩,⟨(R u96 Z1600 96),(R Z6598 u99 99),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2463 48),(R (R (R Z7248 u74 74) u98 98) u99 99),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3553,(R (R Z7695 u89 89) u98 98),Z3553,Z3553⟩⟩,⟨⟨Z724,Z5548,Z724,Z724⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6958 u70 70) u82 82),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z7440 u89 89),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,⟨Z3763,(R Z7800 u122 122),Z3763,Z3763⟩⟩,⟨⟨Z1152,(R (R Z6064 u70 70) u98 98),Z1152,Z1152⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7045 u74 74),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3077,(R (R Z7521 u82 82) u89 89),Z3077,Z3077⟩,Z4744⟩,⟨⟨(R u32 Z1420 32),(R (R Z6367 u82 82) u99 99),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2319,(R Z7141 u99 99),Z2319,Z2319⟩,⟨Z3331,Z7605,Z3331,Z3331⟩,Z4970⟩⟩,⟨⟨⟨(R u75 Z544 75),Z5278,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1637 32),Z6700,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2481 112),(R Z7274 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3616,(R (R Z7715 u89 89) u122 122),Z3616,Z3616⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5706,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R Z6976 u70 70) u85 85),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7459 u99 99),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3823,(R Z7850 u122 122),Z3823,Z3823⟩⟩,⟨⟨(R u32 Z1215 32),Z6148,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2189,(R (R Z7083 u82 82) u85 85),Z2189,Z2189⟩,⟨(R Z3128 u57 57),(R Z7539 u82 82),(R Z3128 u57 57),(R Z3128 u57 57)⟩,Z4779⟩,⟨⟨Z1476,Z6422,Z1476,Z1476⟩,⟨(R u48 Z2349 48),(R (R Z7188 u74 74) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3397,(R (R (R Z7634 u85 85) u89 89) u99 99),Z3397,Z3397⟩,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z5133,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1522 32),(R (R Z6484 u85 85) u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2401,(R (R Z7214 u74 74) u82 82),Z2401,Z2401⟩,⟨Z3456,(R (R Z7658 u85 85) u99 99),Z3456,Z3456⟩⟩,⟨⟨Z628,Z5416,Z628,Z628⟩,⟨(R u96 Z1658 96),(R (R (R Z6907 u70 70) u74 74) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2669,(R (R Z7408 u82 82) u122 122),Z2669,Z2669⟩,⟨Z3668,(R Z7746 u98 98),Z3668,Z3668⟩⟩,⟨⟨Z993,Z5773,Z993,Z993⟩,⟨(R u48 Z2038 48),(R (R Z7002 u70 70) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7490 u82 82) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3863⟩,⟨⟨Z1314,Z6299,Z1314,Z1314⟩,⟨(R u48 Z2259 48),(R (R Z7109 u85 85) u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3222,(R (R Z7569 u85 85) u99 99),Z3222,Z3222⟩,Z4916⟩⟩,⟨⟨⟨Z308,Z5185,Z308,Z308⟩,⟨(R u32 Z1573 32),(R Z6568 u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2433 112),(R (R Z7234 u74 74) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3510,(R Z7677 u85 85),Z3510,Z3510⟩⟩,⟨⟨Z678,Z5455,Z678,Z678⟩,⟨(R Z1840 u4 4),(R Z6944 u70 70),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u118 Z2771 118),(R (R Z7425 u85 85) u99 99),(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3715,(R Z7780 u99 99),Z3715,Z3715⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5895,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u112 Z2074 112),(R Z7021 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3032,(R (R Z7508 u82 82) u85 85),Z3032,Z3032⟩,Z3883⟩,⟨⟨Z1375,Z6346,Z1375,Z1375⟩,⟨Z2303,(R Z7127 u89 89),Z2303,Z2303⟩,⟨Z3264,(R Z7587 u89 89),Z3264,Z3264⟩,Z4935⟩⟩,⟨⟨⟨Z377,Z5247,Z377,Z377⟩,⟨(R u96 Z1605 96),(R Z6617 u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2468 48),(R (R Z7255 u74 74) u98 98),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3560,(R (R Z7699 u89 89) u99 99),Z3560,Z3560⟩⟩,⟨⟨(R Z747 u11 11),Z5601,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z6962 u70 70) u99 99),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2795,(R (R Z7444 u98 98) u99 99),Z2795,Z2795⟩,⟨Z3769,Z7807,Z3769,Z3769⟩⟩,⟨⟨Z1180,(R (R Z6068 u70 70) u99 99),Z1180,Z1180⟩,⟨Z2144,Z7069,Z2144,Z2144⟩,⟨(R Z3101 u122 122),(R (R Z7525 u82 82) u98 98),(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z4751⟩,⟨⟨(R u32 Z1432 32),(R Z6388 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2336,Z7145,Z2336,Z2336⟩,⟨Z3339,Z7610,Z3339,Z3339⟩,Z5002⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5303,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1642 32),(R Z6888 u70 70),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2485 112),(R (R Z7280 u74 74) u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3620,(R (R Z7720 u89 89) u122 122),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5716,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1989,(R (R (R Z6983 u70 70) u89 89) u99 99),Z1989,Z1989⟩,⟨(R Z2861 u54 54),(R Z7465 u122 122),(R Z2861 u54 54),(R Z2861 u54 54)⟩,Z3830⟩,⟨⟨(R u32 Z1221 32),Z6168,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2212 u11 11),(R Z7087 u82 82),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3134,(R Z7544 u82 82),Z3134,Z3134⟩,Z4828⟩,⟨⟨Z1483,(R (R Z6449 u85 85) u89 89),Z1483,Z1483⟩,⟨(R u48 Z2359 48),(R (R Z7193 u74 74) u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3418,(R (R Z7639 u85 85) u89 89),Z3418,Z3418⟩,Z5069⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5141,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u32 Z1533 32),(R (R Z6493 u89 89) u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2405 48),(R (R Z7218 u74 74) u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3463,(R Z7663 u85 85),Z3463,Z3463⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5430,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6913 u70 70) u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2674,(R Z7412 u89 89),Z2674,Z2674⟩,⟨Z3675,(R (R Z7763 u98 98) u122 122),Z3675,Z3675⟩⟩,⟨⟨(R Z1014 u4 4),Z5795,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u48 Z2045 48),(R (R Z7007 u70 70) u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3005,(R Z7494 u82 82),Z3005,Z3005⟩,Z3869⟩,⟨⟨Z1324,(R Z6314 u99 99),Z1324,Z1324⟩,⟨(R u112 Z2273 112),(R Z7114 u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3234,(R Z7574 u85 85),Z3234,Z3234⟩,Z4922⟩⟩,⟨⟨⟨Z334,Z5197,Z334,Z334⟩,⟨(R u32 Z1577 32),(R Z6574 u99 99),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2437 112),(R (R (R Z7238 u74 74) u89 89) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3521,(R (R Z7685 u85 85) u122 122),Z3521,Z3521⟩⟩,⟨⟨Z694,Z5478,Z694,Z694⟩,⟨(R (R Z1865 u98 98) u99 99),(R (R (R Z6949 u70 70) u82 82) u98 98),(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨(R u118 Z2776 118),(R (R Z7431 u85 85) u122 122),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3735,(R Z7786 u99 99),Z3735,Z3735⟩⟩,⟨⟨Z1096,(R Z6042 u70 70),Z1096,Z1096⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7033 u70 70),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3044,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3044,Z3044⟩,Z4733⟩,⟨⟨(R u75 Z1396 75),(R (R Z6356 u82 82) u85 85),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2310,(R Z7131 u98 98),Z2310,Z2310⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7593 u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4956⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5260,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1627 32),Z6640,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2473 112),(R (R Z7261 u74 74) u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3578,(R Z7705 u89 89),Z3578,Z3578⟩⟩,⟨⟨(R u75 Z767 75),Z5649,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1925,(R Z6967 u70 70),Z1925,Z1925⟩,⟨Z2807,(R (R Z7450 u98 98) u122 122),Z2807,Z2807⟩,⟨Z3793,(R Z7815 u122 122),Z3793,Z3793⟩⟩,⟨⟨Z1193,(R (R Z6090 u70 70) u122 122),Z1193,Z1193⟩,⟨Z2153,(R Z7073 u99 99),Z2153,Z2153⟩,⟨Z3107,(R (R Z7530 u82 82) u98 98),Z3107,Z3107⟩,Z4769⟩,⟨⟨(R u96 Z1446 96),(R Z6401 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2341,Z7154,Z2341,Z2341⟩,⟨Z3375,(R Z7615 u122 122),Z3375,Z3375⟩,Z5022⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5309,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1646 96),(R (R Z6892 u70 70) u99 99),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z7289 u74 74),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3637,(R Z7729 u89 89),Z3637,Z3637⟩⟩,⟨⟨(R u3 Z942 3),Z5731,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1997,(R (R Z6988 u70 70) u89 89),Z1997,Z1997⟩,⟨(R u118 Z2867 118),(R Z7471 u122 122),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3847⟩,⟨⟨(R u96 Z1236 96),(R (R Z6185 u74 74) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u75 Z2228 75),(R Z7093 u82 82),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3155 u117 117),(R (R Z7549 u82 82) u122 122),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4869⟩,⟨⟨Z1489,(R (R Z6456 u85 85) u98 98),Z1489,Z1489⟩,⟨(R u48 Z2363 48),(R (R Z7199 u74 74) u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3434,(R (R (R Z7643 u85 85) u98 98) u99 99),Z3434,Z3434⟩,Z5077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u3 Z113 3) u4 4) u11 11),Z5097,(R (R (R u3 Z113 3) u4 4) u11 11),(R (R (R u3 Z113 3) u4 4) u11 11)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6463 u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2378 112),(R (R (R Z7205 u74 74) u82 82) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3445,(R (R Z7650 u85 85) u98 98),Z3445,Z3445⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5362,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1651 96),(R (R Z6898 u70 70) u122 122),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2647,(R (R Z7400 u82 82) u89 89),Z2647,Z2647⟩,⟨Z3654,(R (R Z7735 u98 98) u99 99),Z3654,Z3654⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5746,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2019,(R (R Z6994 u70 70) u98 98),Z2019,Z2019⟩,⟨(R u113 Z2936 113),(R Z7483 u122 122),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3855⟩,⟨⟨Z1255,(R Z6201 u74 74),Z1255,Z1255⟩,⟨(R u48 Z2243 48),(R Z7098 u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3182 u54 54),(R Z7556 u82 82),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z4906⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5147,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1549 96),(R Z6502 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2410 48),(R (R Z7224 u74 74) u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3489,(R Z7669 u85 85),Z3489,Z3489⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5435,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6933 u70 70),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u49 Z2692 49),Z7417,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3697,(R Z7772 u99 99),Z3697,Z3697⟩⟩,⟨⟨Z1024,Z5851,Z1024,Z1024⟩,⟨(R u112 Z2061 112),(R (R Z7013 u70 70) u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7500 u82 82),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3875⟩,⟨⟨(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),Z6322,(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2281 112),(R (R Z7119 u89 89) u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3252,(R (R Z7579 u89 89) u99 99),Z3252,Z3252⟩,Z4928⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5213,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1582 32),(R (R Z6591 u99 99) u122 122),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2460 48),(R (R Z7244 u74 74) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3531,(R (R Z7690 u89 89) u98 98),Z3531,Z3531⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z5537,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1885,(R (R Z6955 u70 70) u82 82),Z1885,Z1885⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z7436 u89 89),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,⟨Z3760,(R (R Z7795 u99 99) u122 122),Z3760,Z3760⟩⟩,⟨⟨(R Z1121 u54 54),(R (R Z6061 u70 70) u98 98),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2121,(R (R Z7042 u74 74) u89 89),Z2121,Z2121⟩,⟨Z3052,(R (R Z7518 u82 82) u89 89),Z3052,Z3052⟩,Z4738⟩,⟨⟨(R Z1408 u89 89),(R (R Z6364 u82 82) u98 98),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2315,(R Z7137 u99 99),Z2315,Z2315⟩,⟨Z3318,(R Z7598 u99 99),Z3318,Z3318⟩,Z4961⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z5266,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1633 32),Z6672,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2478 112),(R (R Z7269 u74 74) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3613,(R Z7711 u89 89),Z3613,Z3613⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5690,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1950 u54 54),(R (R (R Z6973 u70 70) u85 85) u99 99),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2823,(R Z7455 u99 99),Z2823,Z2823⟩,⟨Z3808,Z7829,Z3808,Z3808⟩⟩,⟨⟨(R u32 Z1209 32),Z6137,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2184 u74 74) u98 98),Z7080,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3120,(R (R (R Z7536 u82 82) u99 99) u122 122),Z3120,Z3120⟩,Z4775⟩,⟨⟨(R u96 Z1458 96),(R Z6413 u99 99),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2346,Z7169,Z2346,Z2346⟩,⟨Z3393,Z7629,Z3393,Z3393⟩,Z5060⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z181 66) 68),Z5116,(R u68 (R u66 Z181 66) 68),(R u68 (R u66 Z181 66) 68)⟩,⟨Z1519,(R Z6472 u85 85),Z1519,Z1519⟩,⟨(R u112 Z2388 112),(R (R Z7209 u74 74) u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3452,(R (R Z7654 u85 85) u99 99),Z3452,Z3452⟩⟩,⟨⟨Z618,Z5381,Z618,Z618⟩,⟨(R u96 Z1655 96),(R (R Z6904 u70 70) u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7404 u82 82),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3663,(R (R Z7740 u98 98) u99 99),Z3663,Z3663⟩⟩,⟨⟨Z989,Z5768,Z989,Z989⟩,⟨Z2030,(R (R Z6999 u70 70) u98 98),Z2030,Z2030⟩,⟨Z2962,(R Z7487 u122 122),Z2962,Z2962⟩,Z3860⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6293 u82 82),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2253 48),Z7106,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u118 Z3204 118),(R Z7566 u82 82),(R u118 Z3204 118),(R u118 Z3204 118)⟩,Z4911⟩⟩,⟨⟨⟨Z300,Z5167,Z300,Z300⟩,⟨(R u96 Z1559 96),(R Z6556 u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z7229 u74 74) u85 85) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3496,(R Z7674 u85 85),Z3496,Z3496⟩⟩,⟨⟨Z671,Z5439,Z671,Z671⟩,⟨Z1830,(R Z6940 u70 70),Z1830,Z1830⟩,⟨(R u49 Z2699 49),Z7422,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3704,(R Z7776 u99 99),Z3704,Z3704⟩⟩,⟨⟨Z1044,Z5871,Z1044,Z1044⟩,⟨(R u112 Z2070 112),(R Z7018 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3028,(R (R Z7504 u82 82) u85 85),Z3028,Z3028⟩,Z3879⟩,⟨⟨Z1364,Z6334,Z1364,Z1364⟩,⟨Z2292,(R Z7124 u89 89),Z2292,Z2292⟩,⟨Z3260,(R Z7584 u89 89),Z3260,Z3260⟩,Z4932⟩⟩,⟨⟨⟨Z357,Z5230,Z357,Z357⟩,⟨(R u96 Z1602 96),(R Z6600 u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2464 48),(R (R Z7249 u74 74) u98 98),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3555,(R (R Z7696 u89 89) u98 98),Z3555,Z3555⟩⟩,⟨⟨Z738,Z5550,Z738,Z738⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6959 u70 70) u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2787,(R (R Z7441 u89 89) u122 122),Z2787,Z2787⟩,⟨Z3764,Z7802,Z3764,Z3764⟩⟩,⟨⟨Z1161,(R (R Z6065 u70 70) u99 99),Z1161,Z1161⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7046 u74 74),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3078,(R (R (R Z7522 u82 82) u98 98) u99 99),Z3078,Z3078⟩,Z4745⟩,⟨⟨(R u32 Z1425 32),(R (R Z6368 u82 82) u99 99),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2326,(R (R Z7142 u99 99) u122 122),Z2326,Z2326⟩,⟨Z3333,Z7606,Z3333,Z3333⟩,Z4972⟩⟩,⟨⟨⟨(R u75 Z545 75),Z5280,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1638 32),(R (R Z6884 u70 70) u74 74),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2482 112),(R (R Z7275 u74 74) u122 122),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3617,(R Z7716 u89 89),Z3617,Z3617⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5707,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1977,(R (R Z6978 u70 70) u85 85),Z1977,Z1977⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7460 u99 99),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3827,Z7851,Z3827,Z3827⟩⟩,⟨⟨(R u32 Z1216 32),(R Z6157 u122 122),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2192,(R (R Z7084 u82 82) u89 89),Z2192,Z2192⟩,⟨(R Z3130 u57 57),(R Z7540 u82 82),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4782⟩,⟨⟨Z1477,Z6428,Z1477,Z1477⟩,⟨(R u48 Z2350 48),(R Z7189 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3399,(R (R Z7635 u85 85) u89 89),Z3399,Z3399⟩,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5138,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1523 32),(R Z6488 u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2402 48),(R (R Z7215 u74 74) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3458,(R (R Z7659 u85 85) u99 99),Z3458,Z3458⟩⟩,⟨⟨Z634,Z5418,Z634,Z634⟩,⟨Z1723,(R (R (R Z6908 u70 70) u74 74) u99 99),Z1723,Z1723⟩,⟨Z2671,(R Z7409 u82 82),Z2671,Z2671⟩,⟨Z3670,(R Z7747 u98 98),Z3670,Z3670⟩⟩,⟨⟨Z1002,Z5785,Z1002,Z1002⟩,⟨(R u48 Z2039 48),(R (R Z7003 u70 70) u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7491 u82 82) u98 98),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3864⟩,⟨⟨Z1315,(R Z6302 u85 85),Z1315,Z1315⟩,⟨(R u48 Z2260 48),(R Z7110 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3223,(R Z7570 u85 85),Z3223,Z3223⟩,Z4917⟩⟩,⟨⟨⟨Z309,Z5186,Z309,Z309⟩,⟨(R u32 Z1574 32),(R Z6569 u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2434 112),(R (R (R Z7235 u74 74) u85 85) u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3515,(R (R Z7682 u85 85) u122 122),Z3515,Z3515⟩⟩,⟨⟨Z679,Z5459,Z679,Z679⟩,⟨(R Z1843 u4 4),(R Z6945 u70 70),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u118 Z2772 118),(R Z7427 u85 85),(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3716,(R Z7781 u99 99),Z3716,Z3716⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z5943 u122 122),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u112 Z2076 112),(R (R Z7024 u70 70) u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3035,(R (R (R Z7509 u82 82) u85 85) u122 122),Z3035,Z3035⟩,Z3884⟩,⟨⟨(R Z1385 u11 11),(R Z6349 u82 82),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2306,(R (R Z7128 u98 98) u99 99),Z2306,Z2306⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7588 u98 98) u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4936⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5253,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1606 96),Z6621,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2469 48),(R (R Z7256 u74 74) u98 98),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3561,(R (R Z7701 u89 89) u99 99),Z3561,Z3561⟩⟩,⟨⟨Z748,Z5603,Z748,Z748⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6963 u70 70),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2796,(R Z7445 u98 98),Z2796,Z2796⟩,⟨Z3771,(R Z7812 u122 122),Z3771,Z3771⟩⟩,⟨⟨Z1181,(R Z6077 u70 70),Z1181,Z1181⟩,⟨Z2145,(R Z7070 u85 85),Z2145,Z2145⟩,⟨Z3103,(R (R Z7527 u82 82) u98 98),Z3103,Z3103⟩,Z4757⟩,⟨⟨(R u96 Z1440 96),(R (R Z6389 u82 82) u122 122),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2338,Z7146,Z2338,Z2338⟩,⟨Z3340,Z7611,Z3340,Z3340⟩,Z5004⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5304,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1643 96),(R (R Z6889 u70 70) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2487 112),(R Z7282 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3632,(R Z7722 u89 89),Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5718,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1992,(R (R Z6984 u70 70) u89 89),Z1992,Z1992⟩,⟨(R Z2864 u54 54),Z7466,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3831⟩,⟨⟨(R u96 Z1229 96),(R (R Z6177 u74 74) u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2214 u11 11),(R Z7088 u82 82),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3143,(R Z7545 u82 82),Z3143,Z3143⟩,Z4854⟩,⟨⟨Z1484,(R (R Z6450 u85 85) u89 89),Z1484,Z1484⟩,⟨(R u48 Z2360 48),(R Z7194 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3420,(R (R (R Z7640 u85 85) u89 89) u122 122),Z3420,Z3420⟩,Z5070⟩⟩⟩,⟨⟨⟨⟨Z261,Z5143,Z261,Z261⟩,⟨(R u32 Z1534 32),(R (R Z6494 u89 89) u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2406 48),(R Z7219 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3464,(R (R Z7664 u85 85) u122 122),Z3464,Z3464⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5431,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1770,(R (R (R Z6914 u70 70) u74 74) u122 122),Z1770,Z1770⟩,⟨(R Z2675 u115 115),(R Z7413 u98 98),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3677,(R Z7765 u98 98),Z3677,Z3677⟩⟩,⟨⟨(R Z1015 u4 4),Z5797,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u48 Z2047 48),(R (R Z7008 u70 70) u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3006,(R Z7495 u82 82),Z3006,Z3006⟩,Z3870⟩,⟨⟨Z1327,(R Z6315 u99 99),Z1327,Z1327⟩,⟨(R u112 Z2274 112),(R (R Z7115 u85 85) u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3235,(R (R Z7575 u85 85) u122 122),Z3235,Z3235⟩,Z4923⟩⟩,⟨⟨⟨Z335,Z5203,Z335,Z335⟩,⟨(R u32 Z1578 32),(R Z6576 u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2456 48),(R (R (R Z7239 u74 74) u89 89) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3522,(R (R Z7686 u85 85) u122 122),Z3522,Z3522⟩⟩,⟨⟨Z695,Z5483,Z695,Z695⟩,⟨Z1871,(R (R (R Z6950 u70 70) u82 82) u99 99),Z1871,Z1871⟩,⟨(R u118 Z2777 118),(R Z7432 u85 85),(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3741,(R (R Z7791 u99 99) u122 122),Z3741,Z3741⟩⟩,⟨⟨Z1100,(R Z6049 u70 70),Z1100,Z1100⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7035 u70 70) u122 122),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3046 u115 115),(R (R (R Z7513 u82 82) u89 89) u99 99),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4734⟩,⟨⟨(R u75 Z1403 75),(R (R Z6357 u82 82) u89 89),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2311,(R Z7133 u98 98),Z2311,Z2311⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7594 u98 98) u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4957⟩⟩,⟨⟨⟨Z471,Z5262,Z471,Z471⟩,⟨(R u32 Z1628 32),(R Z6641 u122 122),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2474 112),(R (R (R Z7262 u74 74) u99 99) u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3589,(R Z7706 u89 89),Z3589,Z3589⟩⟩,⟨⟨Z774,Z5652,Z774,Z774⟩,⟨Z1929,(R (R Z6968 u70 70) u122 122),Z1929,Z1929⟩,⟨(R Z2810 u51 51),(R Z7451 u98 98),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3794,(R Z7816 u122 122),Z3794,Z3794⟩⟩,⟨⟨(R Z1195 u85 85),(R Z6098 u70 70),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2156,Z7075,Z2156,Z2156⟩,⟨Z3108,(R (R Z7531 u82 82) u99 99),Z3108,Z3108⟩,Z4770⟩,⟨⟨(R u96 Z1450 96),(R Z6402 u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2342,(R Z7155 u122 122),Z2342,Z2342⟩,⟨Z3376,Z7617,Z3376,Z3376⟩,Z5053⟩⟩,⟨⟨⟨Z565,Z5314,Z565,Z565⟩,⟨(R u96 Z1647 96),(R Z6893 u70 70),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z7291 u74 74) u122 122),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3639,(R (R Z7731 u89 89) u122 122),Z3639,Z3639⟩⟩,⟨⟨(R u3 Z944 3),Z5733,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z2001,(R (R (R Z6989 u70 70) u89 89) u122 122),Z2001,Z2001⟩,⟨(R u118 Z2870 118),Z7472,(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3848⟩,⟨⟨(R u96 Z1241 96),(R (R Z6193 u74 74) u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u75 Z2231 75),(R Z7094 u82 82),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3156 u117 117),(R Z7550 u82 82),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4873⟩,⟨⟨Z1490,(R (R Z6457 u85 85) u99 99),Z1490,Z1490⟩,⟨(R u48 Z2364 48),(R Z7201 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3436,(R (R Z7644 u85 85) u98 98),Z3436,Z3436⟩,Z5083⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24661 ok24661)
