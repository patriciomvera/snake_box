import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s24453 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1080976068271767619) (lf 548869) (lf 548869)) (node (lf 9002857885867424759972) (lf 9298239996915272777818) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577716439) (lf 9224263840848648126502) (lf 16577716439) (lf 16577716439)) (lf 139105067245805)) (node (node (lf 44531361898505) (lf 837769596718465052) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091037) (lf 1157555957258895398) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 8781695123058330501190) (lf 14832804045) (lf 14832804045)) (lf 3375385)) (node (node (lf 1351717) (lf 9297969755648862617644) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 8707601867903835865096) (lf 128107132035271) (lf 128107132035271)) (lf 1621361844068098088) (lf 3490121)) (node (node (lf 1062952877965025444) (lf 1080973874214862920) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8191291231262545068174) (lf 7305712371992677990414) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1675405039931916340) (lf 3473785))) (node (node (node (lf 110512261177481) (lf 1144050653250650179) (lf 110512261177481) (lf 110512261177481)) (node (lf 135802505322675) (lf 1157559253780561928) (lf 135802505322675) (lf 135802505322675)) (node (lf 16711885015) (lf 7748542335944778924082) (lf 16711885015) (lf 16711885015)) (lf 140204578889967)) (node (node (lf 14295670941) (lf 6641602572536254922782) (lf 14295670941) (lf 14295670941)) (node (lf 17114325167) (lf 14093533217) (lf 17114325167) (lf 17114325167)) (lf 8523603999) (lf 3490079)) (node (node (lf 1324087980348211239) (lf 9298276000423524368428) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1486237360290619458) (lf 8707809033486695284744) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 62129722466349) (lf 3277139)) (node (node (lf 131403519221903) (lf 1080981570796257366) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948559) (lf 91270471270436) (lf 16174948559) (lf 16174948559)) (lf 1684415537923153974) (lf 3359103))) (node (node (node (lf 42334217805837) (lf 7822230214356251344912) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639145) (lf 1157516373229092878) (lf 12416639145) (lf 12416639145)) (node (lf 6107586635) (lf 137452242026566) (lf 6107586635) (lf 6107586635)) (lf 2105597)) (node (node (lf 1261056277933719577) (lf 1080966175754420254) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1548473) (lf 1157552661139882058) (lf 1548473) (lf 1548473)) (lf 729169) (lf 3260715)) (node (node (lf 89464347826477860678565896) (lf 9371927869829187059758) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 121509793849485) (lf 8781451896792614846476) (lf 121509793849485) (lf 121509793849485)) (lf 1648386740367253582) (lf 3539297)) (node (node (lf 7583703081) (lf 9298239987019668127816) (lf 7583703081) (lf 7583703081)) (node (lf 14631469267) (lf 130852890460196) (lf 14631469267) (lf 14631469267)) (lf 66528306077785) (lf 102265185132574))) (node (node (node (lf 1216014783430656015) (lf 9371765728147973521432) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 137451705688242) (lf 11007172644) (lf 137451705688242) (lf 137451705688242)) (node (lf 1126021967331868874) (lf 134155988795496) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3449251)) (node (node (lf 1302559) (lf 9298077839840896450600) (lf 1302559) (lf 1302559)) (node (lf 12027664488512367419458) (lf 1126027460996972648) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 1712289) (lf 3506485)) (node (node (lf 2441260) (lf 8855392017465150701620) (lf 2441260) (lf 2441260)) (node (lf 100949364644900102929432590) (lf 9224263826554996965388) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 111225898279995991730552880) (lf 3285391)) (node (node (lf 20535754803) (lf 8855392031758801862734) (lf 20535754803) (lf 20535754803)) (node (lf 65426781003847) (lf 9224434976534976888868) (lf 65426781003847) (lf 65426781003847)) (lf 139105067032763) (lf 963865983540813870)))) (node (node (node (node (lf 2483134469) (lf 1080977167783411779) (lf 2483134469) (lf 2483134469)) (node (lf 34638307680295) (lf 9372063014101892137072) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401685) (lf 115460666966066) (lf 5973401685) (lf 5973401685)) (lf 9445872513900345000124)) (node (node (lf 79724190736521) (lf 927843788289327132) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341879) (lf 11945787425) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 9224434997425697816650) (lf 14832738461) (lf 14832738461)) (lf 3490073)) (node (node (lf 29140078338053) (lf 1080966176693944364) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107132035209) (lf 7305712368694143107080) (lf 128107132035209) (lf 128107132035209)) (lf 16175145129) (lf 3260747)) (node (node (lf 8707709976289488437388) (lf 1135019268766662732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465229) (lf 127552879132686) (lf 5436465229) (lf 5436465229)) (lf 16712114357) (lf 3219847))) (node (node (node (lf 109962438312073) (lf 837755302261784592) (lf 109962438312073) (lf 109962438312073)) (node (lf 12819292327) (lf 747686058225090572) (lf 12819292327) (lf 12819292327)) (node (lf 14564368537) (lf 8707809056576439468082) (lf 14564368537) (lf 14564368537)) (lf 140204310388927)) (node (node (lf 14228553884) (lf 7527082316872943042590) (lf 14228553884) (lf 14228553884)) (node (lf 1056831) (lf 17248878696) (lf 1056831) (lf 1056831)) (lf 14967070879) (lf 3326245)) (node (node (lf 100617059377319) (lf 981886985025830958) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698537163) (lf 90169349013516) (lf 14698537163) (lf 14698537163)) (lf 1639378441399271468) (lf 3424597)) (node (node (lf 1071961176731410598) (lf 1144034164602814554) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432081) (lf 7453286336677250744356) (lf 14027432081) (lf 14027432081)) (lf 140204444672183) (lf 3473791))) (node (node (node (lf 13758505101) (lf 918836588229263376) (lf 13758505101) (lf 13758505101)) (node (lf 12416622745) (lf 1157533965415399438) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439179) (lf 130855440597066) (lf 121510733439179) (lf 121510733439179)) (lf 3187075)) (node (node (lf 1515673) (lf 7600977379558972555294) (lf 1515673) (lf 1515673)) (node (lf 1515697) (lf 1157560357721391178) (lf 1515697) (lf 1515697)) (lf 1827037) (lf 3457325)) (node (node (lf 128104447402149) (lf 9371765743541136310324) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132620) (lf 111060070252556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140203907735759) (lf 3260771)) (node (node (lf 11879702673) (lf 9298086866831360507980) (lf 11879702673) (lf 11879702673)) (node (lf 64327672045651) (lf 7453376408669798318116) (lf 64327672045651) (lf 64327672045651)) (lf 113643749955257345633878072) (lf 783720897659125804))) (node (node (node (lf 13892722831) (lf 9372026936926361485336) (lf 13892722831) (lf 13892722831)) (node (lf 4094009373) (lf 1157536165915082788) (lf 4094009373) (lf 4094009373)) (node (lf 8389369947) (lf 135255768875116) (lf 8389369947) (lf 8389369947)) (lf 3383707)) (node (node (lf 10551960982613844549646) (lf 8855419032465845207080) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 118211393167559) (lf 1126029657402867745) (lf 118211393167559) (lf 118211393167559)) (lf 2007273) (lf 3375425)) (node (node (lf 7315267629) (lf 9372080995515052818484) (lf 7315267629) (lf 7315267629)) (node (lf 131405666967751) (lf 9224281840953506480140) (lf 131405666967751) (lf 131405666967751)) (lf 132507192107185) (lf 3441009)) (node (node (lf 12483739827) (lf 9150666037728258162766) (lf 12483739827) (lf 12483739827)) (node (lf 135804250415315) (lf 108862791794726) (lf 135804250415315) (lf 135804250415315)) (lf 1144052860663316666) (lf 1135002771931029550)))) (node (node (node (node (lf 40133852274697) (lf 1080980466318344259) (lf 40133852274697) (lf 40133852274697)) (node (lf 11437512784544570728486) (lf 141303082745889) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5973385289) (lf 134152364916786) (lf 5973385289) (lf 5973385289)) (lf 69827243729007)) (node (node (lf 114910844559497) (lf 1080966175620202524) (lf 114910844559497) (lf 114910844559497)) (node (lf 12819325111) (lf 1157540564901183538) (lf 12819325111) (lf 12819325111)) (lf 6376087631) (lf 3293467)) (node (node (lf 1315079681447600132) (lf 8043699245025388494892) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1044953874296258696) (lf 111059801817096) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 136905372803273) (lf 3391821)) (node (node (lf 3154436111) (lf 1117005969768775758) (lf 3154436111) (lf 3154436111)) (node (lf 5436448841) (lf 135249460641806) (lf 5436448841) (lf 5436448841)) (lf 16443416757) (lf 3342715))) (node (node (node (lf 1663119) (lf 6641539514444890226704) (lf 1663119) (lf 1663119)) (node (lf 8120639543) (lf 17248124940) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 9224480020227832070194) (lf 1794139) (lf 1794139)) (lf 9445881521099197104318)) (node (node (lf 14429905055) (lf 9297969747952281223198) (lf 14429905055) (lf 14429905055)) (node (lf 1056825) (lf 17248977012) (lf 1056825) (lf 1056825)) (lf 17114587343) (lf 3326247)) (node (node (lf 12215238823) (lf 7600959373956556062766) (lf 12215238823) (lf 12215238823)) (node (lf 59929625469003) (lf 91268860657676) (lf 59929625469003) (lf 59929625469003)) (lf 132507057627309) (lf 3359067)) (node (node (lf 1071961176664227982) (lf 1135043458022473848) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 9002812838871671652388) (lf 1728595) (lf 1728595)) (lf 139654621749430) (lf 102264245608464))) (node (node (node (lf 112710479126669) (lf 1080966174814896144) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622809) (lf 1062938032275816462) (lf 16711622809) (lf 16711622809)) (node (lf 138003676356819) (lf 127557442535506) (lf 138003676356819) (lf 138003676356819)) (lf 3252619)) (node (node (lf 18925436956) (lf 7379481348182792060968) (lf 18925436956) (lf 18925436956)) (node (lf 2105521) (lf 1157555960211685458) (lf 2105521) (lf 2105521)) (lf 1826977) (lf 3227955)) (node (node (lf 101716168319113) (lf 7822338320538517733428) (lf 101716168319113) (lf 101716168319113)) (node (lf 52232104534087) (lf 130851279847436) (lf 52232104534087) (lf 52232104534087)) (lf 139654084813006) (lf 3211625)) (node (node (lf 16174686381) (lf 8855419052257054507084) (lf 16174686381) (lf 16174686381)) (node (lf 1531287651155116117) (lf 9076689887159191650340) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 9445854497302006923448) (lf 981879282807103532))) (node (node (node (lf 11745353871) (lf 7600770212876601507868) (lf 11745353871) (lf 11745353871)) (node (lf 12685107373) (lf 1157559255659610148) (lf 12685107373) (lf 12685107373)) (node (lf 6241820701) (lf 7748542346939895201862) (lf 6241820701) (lf 6241820701)) (lf 3211535)) (node (node (lf 270367) (lf 7527055302971760164908) (lf 270367) (lf 270367)) (node (lf 14362984647) (lf 1157562559160598638) (lf 14362984647) (lf 14362984647)) (lf 2007205) (lf 3506497)) (node (node (lf 7315365933) (lf 9371864823832450269238) (lf 7315365933) (lf 7315365933)) (node (lf 131405532717255) (lf 9224317869750525509644) (lf 131405532717255) (lf 131405532717255)) (lf 9445818464106941382832) (lf 3539313)) (node (node (lf 12416622771) (lf 9372081009808703979598) (lf 12416622771) (lf 12416622771)) (node (lf 16577667287) (lf 129753513033766) (lf 16577667287) (lf 16577667287)) (lf 68727732084797) (lf 116560715481155)))) (node (node (node (node (lf 9740205143287027277828) (lf 1117012562409111619) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12416639143) (lf 17248092168) (lf 12416639143) (lf 12416639143)) (node (lf 5973286937) (lf 8707755013380910923826) (lf 5973286937) (lf 5973286937)) (lf 69826975227967)) (node (node (lf 7674638256168252833928) (lf 9371864809538799108124) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292335) (lf 13288128545) (lf 12819292335) (lf 12819292335)) (lf 8523604055) (lf 3490077)) (node (node (lf 12148121765) (lf 9371873825534146887724) (lf 12148121765) (lf 12148121765)) (node (lf 50033081294923) (lf 130851011411976) (lf 50033081294923) (lf 50033081294923)) (lf 1117024664621220008) (lf 3359055)) (node (node (lf 61026049777679) (lf 1080980471284629588) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416017) (lf 9076689875064563744782) (lf 5436416017) (lf 5436416017)) (lf 69827109511223) (lf 3441021))) (node (node (node (lf 24740957921293) (lf 6420241635954756255760) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825541145) (lf 1157555955514064908) (lf 3825541145) (lf 3825541145)) (node (lf 6376087635) (lf 129755660517446) (lf 6376087635) (lf 6376087635)) (lf 1056893)) (node (node (lf 117659959279768) (lf 927843788423544862) (lf 117659959279768) (lf 117659959279768)) (node (lf 1564857) (lf 1157554859894734918) (lf 1564857) (lf 1564857)) (lf 778321) (lf 3522857)) (node (node (lf 57727112241161) (lf 8855355985369596788782) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285802504204) (lf 7453286323483111211020) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 69826572574799) (lf 3440993)) (node (node (lf 3288703017) (lf 8855365006862502707272) (lf 3288703017) (lf 3288703017)) (node (lf 1522266157846519874) (lf 111061680865316) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 66528440393833) (lf 783712101566103580))) (node (node (node (lf 25840603766799) (lf 9372026932528314974224) (lf 25840603766799) (lf 25840603766799)) (node (lf 1126004373065261234) (lf 1157559254183215118) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 999920078253867210) (lf 135254024044626) (lf 999920078253867210) (lf 999920078253867210)) (lf 3318163)) (node (node (lf 10478164998020239958028) (lf 981886984623177768) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 614467) (lf 1157554862176436328) (lf 614467) (lf 614467)) (lf 1777873) (lf 3375413)) (node (node (lf 8560118009301034123400) (lf 7822347327737772490804) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 61028197556239) (lf 7748524300655548481548) (lf 61028197556239) (lf 61028197556239)) (lf 139654017433774) (lf 3244397)) (node (node (lf 8855234388183685070992) (lf 9372026965513663807564) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1098999269854716114) (lf 9224281854147646013476) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 207816154382459) (lf 102266258874414))) (node (node (node (lf 9346855575561) (lf 837765198671888412) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058205) (lf 1157536166049300518) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 8781596043866528170054) (lf 14832853205) (lf 14832853205)) (lf 3440913)) (node (node (lf 1319071) (lf 7527082324569524437036) (lf 1319071) (lf 1319071)) (node (lf 12101532535098593321030) (lf 76974940848136) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 66528037642281) (lf 3227975)) (node (node (lf 97318390243469) (lf 9372026953419035902006) (lf 97318390243469) (lf 97318390243469)) (node (lf 131406606491847) (lf 90169483231246) (lf 131406606491847) (lf 131406606491847)) (lf 68727597867061) (lf 3252619)) (node (node (lf 16443154611) (lf 9298239994716249522262) (lf 16443154611) (lf 16443154611)) (node (lf 135804116164807) (lf 137450094542886) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792889672658419772) (lf 138550948364355))))) (node (node (node (node (node (lf 17314627588) (lf 1117004865827602499) (lf 17314627588) (lf 17314627588)) (node (lf 1499191) (lf 9372026973210245202010) (lf 1499191) (lf 1499191)) (node (lf 16577650887) (lf 8707809049979369701414) (lf 16577650887) (lf 16577650887)) (lf 139105067180253)) (node (node (lf 82209907429036952849072140) (lf 9371765730346996776988) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9298010295745849426076) (lf 1157559255793827878) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16980353237) (lf 8781713137456840015942) (lf 16980353237) (lf 16980353237)) (lf 3408153)) (node (node (lf 29140078370853) (lf 7600878308063751618604) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614601) (lf 9076536749378697986056) (lf 114912455614601) (lf 114912455614601)) (lf 1621357445551554600) (lf 3539273)) (node (node (lf 1062946280693858444) (lf 981896881435787340) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092566125297806) (lf 108861181181966) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104933028053) (lf 3506553))) (node (node (node (lf 110512261243017) (lf 1144052852273938499) (lf 110512261243017) (lf 110512261243017)) (node (lf 12282388647) (lf 1157560353292206088) (lf 12282388647) (lf 12282388647)) (node (lf 14564384921) (lf 8781560004074392862770) (lf 14564384921) (lf 14564384921)) (lf 140204578889951)) (node (node (lf 12080873624) (lf 837764099294461982) (lf 12080873624) (lf 12080873624)) (node (lf 17114325151) (lf 14094180434) (lf 17114325151) (lf 17114325151)) (lf 14967070935) (lf 3178789)) (node (node (lf 161631296618535) (lf 9372080991117006307372) (lf 161631296618535) (lf 161631296618535)) (node (lf 120410416455883) (lf 9002956938666584981512) (lf 120410416455883) (lf 120410416455883)) (lf 68726792233005) (lf 3293523)) (node (node (lf 131404458746023) (lf 1080983769819512922) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448465) (lf 7305658340891777351716) (lf 14027448465) (lf 14027448465)) (lf 1684412239320891446) (lf 3383707))) (node (node (node (lf 9887797121270329483268) (lf 9150395787665754980368) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12416639129) (lf 10805690382) (lf 12416639129) (lf 12416639129)) (node (lf 8255135827) (lf 115462277578826) (lf 8255135827) (lf 8255135827)) (lf 2105593)) (node (node (lf 10330573028833030774792) (lf 1116994972773449758) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548465) (lf 1157554860163170378) (lf 1548465) (lf 1548465)) (lf 1056857) (lf 3309867)) (node (node (lf 97318121824421) (lf 9150666020136072118318) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886871693) (lf 9076599801972504543244) (lf 130305886871693) (lf 130305886871693)) (lf 1648386740367253550) (lf 3162467)) (node (node (lf 7583703057) (lf 9372026963314640552008) (lf 7583703057) (lf 7583703057)) (node (lf 14631485651) (lf 134151425392676) (lf 14631485651) (lf 14631485651)) (lf 66528306077753) (lf 1116979577060089886))) (node (node (node (lf 1216014783430770703) (lf 981886983549435928) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1548349) (lf 11006910500) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 135255500439656) (lf 1810525) (lf 1810525)) (lf 3482023)) (node (node (lf 4228112399) (lf 9371864816135868874792) (lf 4228112399) (lf 4228112399)) (node (lf 1468216364308684866) (lf 1157555961956515948) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 9445732885817342951584) (lf 3359031)) (node (node (lf 2441262) (lf 9150666023434607001652) (lf 2441262) (lf 2441262)) (node (lf 114912858300615) (lf 7748542315054057996300) (lf 114912858300615) (lf 114912858300615)) (lf 111225898279994892218925104) (lf 3342703)) (node (node (lf 102816619602099) (lf 9150539936938691559502) (lf 102816619602099) (lf 102816619602099)) (node (lf 12617996333166656897094) (lf 9224480012531250675748) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 140204578660539) (lf 981880382318731310)))) (node (node (node (node (lf 1122313) (lf 1117005965339246659) (lf 1122313) (lf 1122313)) (node (lf 65425170161715) (lf 9372081028500401651824) (lf 65425170161715) (lf 65425170161715)) (node (lf 5973401673) (lf 127555295051826) (lf 5973401673) (lf 5973401673)) (lf 9445872513899808129212)) (node (node (lf 97316511015049) (lf 954865386053599260) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228243487) (lf 11946696754) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 8781695129655400267858) (lf 16980353181) (lf 16980353181)) (lf 3522841)) (node (node (lf 1315079681447624741) (lf 1116994973712973868) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1044953874766045382) (lf 7453286321284087955464) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 16712016073) (lf 3293515)) (node (node (lf 1433647) (lf 1144026468021420108) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 129751902421006) (lf 5436465225) (lf 5436465225)) (lf 136905641074869) (lf 3244411))) (node (node (node (lf 900812294652559497) (lf 7600761199080276983824) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16577388711) (lf 9395511308) (lf 16577388711) (lf 16577388711)) (node (lf 16711885001) (lf 9002956961756329164850) (lf 16711885001) (lf 16711885001)) (lf 9445881521099734106334)) (node (node (lf 12282224793) (lf 7822230222052832739358) (lf 12282224793) (lf 12282224793)) (node (lf 499769) (lf 17248911468) (lf 499769) (lf 499769)) (lf 14967038159) (lf 3211559)) (node (node (lf 100067236446375) (lf 1080966176828162094) (lf 100067236446375) (lf 100067236446375)) (node (lf 119860593524939) (lf 7305649320498383061004) (lf 119860593524939) (lf 119860593524939)) (lf 16175177933) (lf 3473749)) (node (node (lf 1071953480082833550) (lf 1117024661466447984) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16174948553) (lf 7748434241857140441124) (lf 16174948553) (lf 16174948553)) (lf 136905775308983) (lf 3506559))) (node (node (node (lf 11611119757) (lf 927843787484020752) (lf 11611119757) (lf 11611119757)) (node (lf 16711622837) (lf 1157536164438687758) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139091) (lf 134153975529546) (lf 138003542139091) (lf 138003542139091)) (lf 3195139)) (node (node (lf 1777817) (lf 9371864810638310735902) (lf 1777817) (lf 1777817)) (node (lf 1515681) (lf 1157562556744679498) (lf 1515681) (lf 1515681)) (lf 1827033) (lf 3506477)) (node (node (lf 101716168335497) (lf 981886985428484148) (lf 101716168335497) (lf 101716168335497)) (node (lf 1062970472298815628) (lf 115458116829196) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 140203907735727) (lf 3309923)) (node (node (lf 16174686383) (lf 8855392030659290234956) (lf 16174686383) (lf 16174686383)) (node (lf 12544308438262711230546) (lf 7748524313849688014884) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 136905775554793) (lf 102266124656684))) (node (node (node (lf 96217938927759) (lf 9372080980121890029592) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107757) (lf 1157552658589745188) (lf 8389107757) (lf 8389107757)) (node (lf 6241869853) (lf 137454792163436) (lf 6241869853) (lf 6241869853)) (lf 3178761)) (node (node (lf 12819095695) (lf 9298239969427482083368) (lf 12819095695) (lf 12819095695)) (node (lf 117661570236615) (lf 1126029660020228204) (lf 117661570236615) (lf 117661570236615)) (lf 1908901) (lf 3408193)) (node (node (lf 4094009381) (lf 981886985562701878) (lf 4094009381) (lf 4094009381)) (node (lf 114912858267791) (lf 8707809035685718540300) (lf 114912858267791) (lf 114912858267791)) (lf 132507192074417) (lf 3457393)) (node (node (lf 1482805) (lf 9298239990318203011150) (lf 1482805) (lf 1482805)) (node (lf 14564384979) (lf 111061815083046) (lf 14564384979) (lf 14564384979)) (lf 138555311210682) (lf 1144009971319988270)))) (node (node (node (node (lf 40134926016521) (lf 1117009263874179139) (lf 40134926016521) (lf 40134926016521)) (node (lf 101717107957927) (lf 141303619682337) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901717) (lf 135251876560946) (lf 8120901717) (lf 8120901717)) (lf 69827243728959)) (node (node (lf 6493974569610265067656) (lf 1116994972639232028) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12819325103) (lf 1157552659529269298) (lf 12819325103) (lf 12819325103)) (lf 8523604059) (lf 3391773)) (node (node (lf 99517413531813) (lf 8855355984270085161004) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769480) (lf 115457848393736) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 136905372803241) (lf 3457357)) (node (node (lf 7449468967) (lf 1135020368278290510) (lf 7449468967) (lf 7449468967)) (node (lf 7583965261) (lf 137448483930126) (lf 7583965261) (lf 7583965261)) (lf 1135043461982617780) (lf 3375485))) (node (node (node (lf 13557153932) (lf 837756401773428752) (lf 13557153932) (lf 13557153932)) (node (lf 3825639465) (lf 945844441829752844) (lf 3825639465) (lf 3825639465)) (node (lf 8255152219) (lf 111063962566726) (lf 8255152219) (lf 8255152219)) (lf 9445881518900173848766)) (node (node (lf 12215107736) (lf 837769596852682782) (lf 12215107736) (lf 12215107736)) (node (lf 401441) (lf 17248993398) (lf 401441) (lf 401441)) (lf 14966972575) (lf 3424553)) (node (node (lf 1384489) (lf 8855337970971087274030) (lf 1384489) (lf 1384489)) (node (lf 59928551710733) (lf 7305658327697637818380) (lf 59928551710733) (lf 59928551710733)) (lf 139104127393965) (lf 3318163)) (node (node (lf 3288719405) (lf 1144052856300486780) (lf 3288719405) (lf 3288719405)) (node (lf 50033618231379) (lf 9076599815166644076580) (lf 50033618231379) (lf 50033618231379)) (lf 136356019486902) (lf 1116971880478695440))) (node (node (node (lf 112711552868493) (lf 1116994971833925648) (lf 112711552868493) (lf 112711552868493)) (node (lf 138001394393267) (lf 1071945231530573838) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003676356811) (lf 129756465823826) (lf 138003676356811) (lf 138003676356811)) (lf 3260675)) (node (node (lf 18925436958) (lf 8855220874082240544808) (lf 18925436958) (lf 18925436958)) (node (lf 2105505) (lf 1108000967859552338) (lf 2105505) (lf 2105505)) (lf 1810641) (lf 3277107)) (node (node (lf 128104984289417) (lf 8855355988668131672116) (lf 128104984289417) (lf 128104984289417)) (node (lf 61028197556295) (lf 134149814779916) (lf 61028197556295) (lf 61028197556295)) (lf 139654084812974) (lf 3228009)) (node (node (lf 11879653521) (lf 9298140910026889052236) (lf 11879653521) (lf 11879653521)) (node (lf 14564368595) (lf 9224263839749136498724) (lf 14564368595) (lf 14564368595)) (lf 9445854496202495295672) (lf 1080958476085649452))) (node (node (node (lf 13892837519) (lf 837761900136955932) (lf 13892837519) (lf 13892837519)) (node (lf 12685107357) (lf 1157560355171254308) (lf 12685107357) (lf 12685107357)) (node (lf 8389369933) (lf 9076707920249398837318) (lf 8389369933) (lf 8389369933)) (lf 3244303)) (node (node (lf 270365) (lf 7600842279266732589100) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 1157560360539963508) (lf 1646665) (lf 1646665)) (lf 134156258181284) (lf 3522881)) (node (node (lf 7315234829) (lf 8855364996966898057270) (lf 7315234829) (lf 7315234829)) (node (lf 113813078204559) (lf 9076842996352382992396) (lf 113813078204559) (lf 113813078204559)) (lf 9445818463007429755056) (lf 3178869)) (node (node (lf 103915996995749) (lf 9298239993616737894484) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976631495) (lf 130853024677926) (lf 122609976631495) (lf 122609976631495)) (lf 68727732019293) (lf 117660227125315)))) (node (node (node (node (lf 9740205152083120300036) (lf 1117024657037197379) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16577405111) (lf 1157552656710696968) (lf 16577405111) (lf 16577405111)) (node (lf 8120901657) (lf 8781541989675883348018) (lf 8120901657) (lf 8120901657)) (lf 115457138711704186634616894)) (node (node (lf 12147990681) (lf 9372026939125384740892) (lf 12147990681) (lf 12147990681)) (node (lf 12819292319) (lf 13288611910) (lf 12819292319) (lf 12819292319)) (lf 6376054815) (lf 3522845)) (node (node (lf 98967590600869) (lf 9150539918246993887276) (lf 98967590600869) (lf 98967590600869)) (node (lf 12175256455500821782594) (lf 134149546344456) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 1941613) (lf 3457359)) (node (node (lf 91277957943850287122137102) (lf 1117009268303659092) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965201) (lf 7748542316153569624078) (lf 7583965201) (lf 7583965201)) (lf 66528440148023) (lf 3473789))) (node (node (node (lf 42333143965709) (lf 7600833256674315042832) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639529) (lf 1098966829160628236) (lf 8120639529) (lf 8120639529)) (node (lf 6376087627) (lf 130855172161606) (lf 6376087627) (lf 6376087627)) (lf 1056889)) (node (node (lf 14362787998) (lf 954865386187816990) (lf 14362787998) (lf 14362787998)) (node (lf 1564849) (lf 945866983227408458) (lf 1564849) (lf 1564849)) (lf 778273) (lf 3162411)) (node (node (lf 57727112224777) (lf 8855364992568851546158) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323595) (lf 7748434228663000907788) (lf 130306155323595) (lf 130306155323595)) (lf 69826572574767) (lf 3473761)) (node (node (lf 3288702993) (lf 9150512912042392404040) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 115459727441956) (lf 120410953392339) (lf 120410953392339)) (lf 66528440393817) (lf 102265050914844))) (node (node (node (lf 43432789811215) (lf 9372080975723843518480) (lf 43432789811215) (lf 43432789811215)) (node (lf 1126004373065261234) (lf 1107974028549603342) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1126021967399051474) (lf 137453047332946) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3326211)) (node (node (lf 12684861581) (lf 1080966176425508904) (lf 12684861581) (lf 12684861581)) (node (lf 680003) (lf 1157555961688080488) (lf 680003) (lf 680003)) (lf 2105561) (lf 3391797)) (node (node (lf 8560118009301034107016) (lf 8855364995867386429492) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 61028197523471) (lf 8707754992490189996044) (lf 61028197523471) (lf 61028197523471)) (lf 1974385) (lf 3342701)) (node (node (lf 1466419) (lf 9298276018015710412876) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 8707809048879858073636) (lf 1761367) (lf 1761367)) (lf 207816020156506) (lf 918829986596020270))) (node (node (node (lf 26939175854093) (lf 7527055294175667142684) (lf 26939175854093) (lf 26939175854093)) (node (lf 16980091061) (lf 1157540564095877158) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 9076743949046417866822) (lf 14832853197) (lf 14832853197)) (lf 3457297)) (node (node (lf 1319069) (lf 7600869300864496861228) (lf 1319069) (lf 1319069)) (node (lf 12101460473106039095304) (lf 78074452492296) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 62129453998121) (lf 3293511)) (node (node (lf 103915460010125) (lf 9372062982216054931510) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439662223) (lf 7305649321597894688782) (lf 122609439662223) (lf 122609439662223)) (lf 66528305913909) (lf 3408249)) (node (node (lf 12685058213) (lf 9372026971011221946454) (lf 12685058213) (lf 12685058213)) (node (lf 14430134471) (lf 8707755006783841157158) (lf 14430134471) (lf 14430134471)) (lf 114852675792889672658288700) (lf 139650460008515))))) (node (node (node (node (node (lf 872488965) (lf 1135019264605519939) (lf 872488965) (lf 872488965)) (node (lf 31339772796967) (lf 9372081016405773746266) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 108863597101106) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139105067180221)) (node (node (lf 82209907429036952849072136) (lf 900822190525055004) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228309039) (lf 1107976778603741222) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 9003083073541012045894) (lf 14832803997) (lf 14832803997)) (lf 3424537)) (node (node (lf 24741763391493) (lf 918836590108311596) (lf 24741763391493) (lf 24741763391493)) (node (lf 128107668906183) (lf 91268592222216) (lf 128107668906183) (lf 128107668906183)) (lf 1621361843598065704) (lf 3195211)) (node (node (lf 1062952877965025420) (lf 1080976073238118476) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8781650092566125265038) (lf 111060204470286) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139104933028021) (lf 3539321))) (node (node (node (lf 92369178460297) (lf 5829873768000938803216) (lf 92369178460297) (lf 92369178460297)) (node (lf 135801968418983) (lf 1125988426656464904) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368585) (lf 9076707909254282559538) (lf 14564368585) (lf 14564368585)) (lf 140204578824415)) (node (node (lf 14228357272) (lf 837765198806106142) (lf 14228357272) (lf 14228357272)) (node (lf 516153) (lf 14093918290) (lf 516153) (lf 516153)) (lf 14967070927) (lf 3227941)) (node (node (lf 161631833489447) (lf 927843789497286702) (lf 161631833489447) (lf 161631833489447)) (node (lf 13893214411) (lf 78074720927756) (lf 13893214411) (lf 13893214411)) (lf 1639378441600868396) (lf 3342675)) (node (node (lf 131403384938639) (lf 1117012566838542426) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 97867541135396) (lf 14027432137) (lf 14027432137)) (lf 1684415537855774774) (lf 3408255))) (node (node (node (lf 10537279629) (lf 9371765723749927010320) (lf 10537279629) (lf 10537279629)) (node (lf 16711622839) (lf 9530515470) (lf 16711622839) (lf 16711622839)) (node (lf 8255135819) (lf 127556905664586) (lf 8255135819) (lf 8255135819)) (lf 2105585)) (node (node (lf 10330573028833030774792) (lf 1135009371282964510) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548449) (lf 1157555959674814538) (lf 1548449) (lf 1548449)) (lf 729121) (lf 3326251)) (node (node (lf 101716168335525) (lf 9372062977818008420398) (lf 101716168335525) (lf 101716168335525)) (node (lf 1062970472298815690) (lf 9224173754562449391628) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1648379043718479918) (lf 3195235)) (node (node (lf 11879702701) (lf 9372081006510169096264) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 135250937036836) (lf 1744981) (lf 1744981)) (lf 113643749955258445950812216) (lf 1144001175226966046))) (node (node (node (lf 10671497359) (lf 1080966175351767064) (lf 10671497359) (lf 10671497359)) (node (lf 4094074909) (lf 17248321572) (lf 4094074909) (lf 4094074909)) (node (lf 6241869909) (lf 137454523727976) (lf 6241869909) (lf 6241869909)) (lf 3514795)) (node (node (lf 6375596047) (lf 8855364989270316662824) (lf 6375596047) (lf 6375596047)) (node (lf 1468220762355195970) (lf 1157559260491448428) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 2900034) (lf 3506487)) (node (node (lf 1417261) (lf 9298239976024551850036) (lf 1417261) (lf 1417261)) (node (lf 131405666967755) (lf 8560199054298754662412) (lf 131405666967755) (lf 131405666967755)) (lf 132507192107241) (lf 3375473)) (node (node (lf 12215287987) (lf 9298113889528636407886) (lf 12215287987) (lf 12215287987)) (node (lf 12618104422856315822150) (lf 97867675353126) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 139654890217690) (lf 1080959575597277230)))) (node (node (node (node (lf 13745036271621) (lf 1135020364117164099) (lf 13745036271621) (lf 13745036271621)) (node (lf 65424633258023) (lf 9372081032898448162936) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901719) (lf 129754318340146) (lf 8120901719) (lf 8120901719)) (lf 9445872510601273245884)) (node (node (lf 97316510998665) (lf 963872585308356636) (lf 97316510998665) (lf 97316510998665)) (node (lf 8523341871) (lf 11946434610) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 8781713144053909782610) (lf 1826911) (lf 1826911)) (lf 3244315)) (node (node (lf 1315075283132653572) (lf 1135009372222488620) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 972891882211819656) (lf 7748434226463977652232) (lf 972891882211819656) (lf 972891882211819656)) (lf 16712016041) (lf 3342667)) (node (node (lf 3288719399) (lf 981897980947415118) (lf 3288719399) (lf 3288719399)) (node (lf 7583965263) (lf 130851414065166) (lf 7583965263) (lf 7583965263)) (lf 16980549845) (lf 3277179))) (node (node (node (lf 1171597) (lf 9371648630159615164432) (lf 1171597) (lf 1171597)) (node (lf 9076653869361651925158) (lf 10805673996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564270233) (lf 9224317890641246437426) (lf 14564270233) (lf 14564270233)) (lf 9445881521099734106302)) (node (node (lf 14429708441) (lf 8855247890182446678046) (lf 14429708441) (lf 14429708441)) (node (lf 499761) (lf 15973228654) (lf 499761) (lf 499761)) (lf 17114587351) (lf 3227943)) (node (node (lf 11678318759) (lf 1135009372356706350) (lf 11678318759) (lf 11678318759)) (node (lf 1679437) (lf 7748371178268217606156) (lf 1679437) (lf 1679437)) (lf 139104396091597) (lf 3359063)) (node (node (lf 1071961176731410574) (lf 1135039059975962736) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027399313) (lf 8560090981101837107236) (lf 14027399313) (lf 14027399313)) (lf 140204310192311) (lf 3539327))) (node (node (node (lf 13758603405) (lf 963872584503050256) (lf 13758603405) (lf 13758603405)) (node (lf 12416524441) (lf 945844441963970574) (lf 12416524441) (lf 12416524441)) (node (lf 138003542139083) (lf 135253487173706) (lf 138003542139083) (lf 138003542139083)) (lf 3219847)) (node (node (lf 14563877001) (lf 9372026940224896368670) (lf 14563877001) (lf 14563877001)) (node (lf 2105529) (lf 1157552661676752978) (lf 2105529) (lf 2105529)) (lf 1827025) (lf 3457327)) (node (node (lf 128104447402121) (lf 1080966177230815284) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 127552744914956) (lf 1695823) (lf 1695823)) (lf 132507191861423) (lf 3342691)) (node (node (lf 11879686313) (lf 9371900864724097204300) (lf 11879686313) (lf 11879686313)) (node (lf 1531274456747122770) (lf 8707755005684329529380) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 9445854497302812360920) (lf 918828887084392492))) (node (node (node (lf 113810124972175) (lf 6346391615862070296604) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107741) (lf 1062939679260966945) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 135255903092846) (lf 6241820749) (lf 6241820749)) (lf 3211529)) (node (node (lf 999903581619609742) (lf 9372026945722454507560) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 13826064583) (lf 1157562559026380908) (lf 13826064583) (lf 13826064583)) (lf 2007277) (lf 3440961)) (node (node (lf 3020201997) (lf 1080966177365033014) (lf 3020201997) (lf 3020201997)) (node (lf 131405666967695) (lf 8781596011980690964492) (lf 131405666967695) (lf 131405666967695)) (lf 9445818464107210014928) (lf 3482023)) (node (node (lf 64324987412517) (lf 9298276019115222040654) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415303) (lf 115459861659686) (lf 135804250415303) (lf 135804250415303)) (lf 139654822838458) (lf 112162668904515)))) (node (node (node (node (lf 40134926082057) (lf 1144030862041055299) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639155) (lf 134151224172660) (lf 12416639155) (lf 12416639155)) (node (lf 5973385241) (lf 137450899849266) (lf 5973385241) (lf 5973385241)) (lf 69827243663455)) (node (node (lf 7674638256168252850316) (lf 1135009371148746780) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819325087) (lf 1157554858552557618) (lf 12819325087) (lf 12819325087)) (lf 6376087583) (lf 3440925)) (node (node (lf 11611218085) (lf 9371864818334892130348) (lf 11611218085) (lf 11611218085)) (node (lf 1044953874766045320) (lf 127552476479496) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 132506789159081) (lf 3490125)) (node (node (lf 7449600047) (lf 1144027567533047886) (lf 7449600047) (lf 7449600047)) (node (lf 5436448785) (lf 7748524301755060109326) (lf 5436448785) (lf 5436448785)) (lf 2023543) (lf 3391869))) (node (node (node (lf 1155085) (lf 7526983229984559317008) (lf 1155085) (lf 1155085)) (node (lf 3825639449) (lf 1157552656979132428) (lf 3825639449) (lf 3825639449)) (node (lf 52232909905995) (lf 115462009143366) (lf 52232909905995) (lf 52232909905995)) (lf 2105473)) (node (node (lf 14362591384) (lf 900822190659272734) (lf 14362591384) (lf 14362591384)) (node (lf 96718788214909369626001440) (lf 17249026170) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 17114587295) (lf 3457321)) (node (node (lf 22542605918217) (lf 9150485876150976970798) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285802504266) (lf 97865930522636) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 1135039063399170220) (lf 3375457)) (node (node (lf 3288719377) (lf 8855355999663247949896) (lf 3288719377) (lf 3288719377)) (node (lf 1522263958689046594) (lf 9224173767756588924964) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 1144050661371592886) (lf 1143993478645571600))) (node (node (node (lf 918828892453732493) (lf 7600977371862391160848) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 138001528610995) (lf 1157555955648282638) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003407855819) (lf 130855977467986) (lf 138003407855819) (lf 138003407855819)) (lf 3285391)) (node (node (lf 1286173) (lf 9150368779262130241576) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 1157560358258262098) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 2105565) (lf 3309875)) (node (node (lf 6789194545579406164104) (lf 9150503893848021368884) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 43435743043599) (lf 135249326424076) (lf 43435743043599) (lf 43435743043599)) (lf 131957436039342) (lf 3342697)) (node (node (lf 16174686377) (lf 9150666036628746534988) (lf 16174686377) (lf 16174686377)) (node (lf 14832804051) (lf 7748542328248197529636) (lf 14832804051) (lf 14832804051)) (lf 2056315) (lf 1135001672419401772))) (node (node (node (lf 13892968591) (lf 837764099160244252) (lf 13892968591) (lf 13892968591)) (node (lf 16980091067) (lf 11140382753) (lf 16980091067) (lf 16980091067)) (node (lf 6241755165) (lf 9224281872839343685702) (lf 6241755165) (lf 6241755165)) (lf 3293455)) (node (node (lf 270361) (lf 8855220876281263800364) (lf 270361) (lf 270361)) (node (lf 57730333745223) (lf 1157562559697469558) (lf 57730333745223) (lf 57730333745223)) (lf 1908841) (lf 3547567)) (node (node (lf 59926403915789) (lf 9298086854736732602422) (lf 59926403915789) (lf 59926403915789)) (node (lf 131406606491851) (lf 9224434963340837355532) (lf 131406606491851) (lf 131406606491851)) (lf 2007157) (lf 3211639)) (node (node (lf 12685058227) (lf 9372026969911710318676) (lf 12685058227) (lf 12685058227)) (node (lf 135804653068499) (lf 134151559610406) (lf 135804653068499) (lf 135804653068499)) (lf 68727731888189) (lf 119859250413635)))) (node (node (node (node (lf 92919001391241) (lf 1135039055815114819) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015642841255) (lf 1157554855733985288) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564384981) (lf 9076689894855773044786) (lf 14564384981) (lf 14564384981)) (lf 115457138711704186097745982)) (node (node (lf 14295474329) (lf 9372080982320913285148) (lf 14295474329) (lf 14295474329)) (node (lf 17114325175) (lf 17248600134) (lf 17114325175) (lf 17114325175)) (lf 8523604047) (lf 3359007)) (node (node (lf 1368103) (lf 9298113870836938735660) (lf 1368103) (lf 1368103)) (node (lf 1486230763086635074) (lf 135249057988616) (lf 1486230763086635074) (lf 1486230763086635074)) (lf 68727060930637) (lf 3195219)) (node (node (lf 97318524477583) (lf 1135023666813173844) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448525) (lf 8707809036785230168078) (lf 14027448525) (lf 14027448525)) (lf 69826975031351) (lf 3506557))) (node (node (node (lf 42334217707533) (lf 9371720687753653223440) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639513) (lf 1157562552583929868) (lf 8120639513) (lf 8120639513)) (node (lf 8255168603) (lf 134153707094086) (lf 8255168603) (lf 8255168603)) (lf 1056881)) (node (node (lf 1253401) (lf 963872585442574366) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 1157540566511796298) (lf 1564833) (lf 1564833)) (lf 761945) (lf 3195179)) (node (node (lf 57728185999369) (lf 9150512897748741242926) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724082829) (lf 8560090967907697573900) (lf 114912724082829) (lf 114912724082829)) (lf 62129856700463) (lf 3490145)) (node (node (lf 7583703085) (lf 9371873840927309676616) (lf 7583703085) (lf 7583703085)) (node (lf 119861130461395) (lf 127554355527716) (lf 119861130461395) (lf 119861130461395)) (lf 66528440393785) (lf 918820090991370268))) (node (node (node (lf 43433863553039) (lf 837755302798655512) (lf 43433863553039) (lf 43433863553039)) (node (lf 137451705696443) (lf 1125988427059118094) (lf 137451705696443) (lf 137451705696443)) (node (lf 1126021967399051466) (lf 129757942218856) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3350935)) (node (node (lf 14832607389) (lf 7600959370658021179432) (lf 14832607389) (lf 14832607389)) (node (lf 1630279) (lf 1157559260223012968) (lf 1630279) (lf 1630279)) (lf 1777825) (lf 3424565)) (node (node (lf 19998818348) (lf 9150512901047276126260) (lf 19998818348) (lf 19998818348)) (node (lf 100949364644900102929465414) (lf 9002902897670079692812) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856946281) (lf 3211631)) (node (node (lf 168228903354419) (lf 9372062994310682837068) (lf 168228903354419) (lf 168228903354419)) (node (lf 65426915254355) (lf 9224317882944665042980) (lf 65426915254355) (lf 65426915254355)) (lf 207816154374234) (lf 927837185984978990))) (node (node (node (lf 44531361898509) (lf 7600842270470639566876) (lf 44531361898509) (lf 44531361898509)) (node (lf 12684992669) (lf 1157552658723962918) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 9224317901636362715206) (lf 16980353243) (lf 16980353243)) (lf 3490065)) (node (node (lf 1319065) (lf 7822230229749414133804) (lf 1319065) (lf 1319065)) (node (lf 12101532530700077023240) (lf 6567779555349635563528) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 66527500509225) (lf 3342663)) (node (node (lf 130303739076749) (lf 9372080996614564446262) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 91268994875406) (lf 131405532684431) (lf 131405532684431)) (lf 68727329169461) (lf 3424633)) (node (node (lf 16443220149) (lf 9372081014206750490710) (lf 16443220149) (lf 16443220149)) (node (lf 16577650899) (lf 8781541983078813581350) (lf 16577650899) (lf 16577650899)) (lf 114852675792889672121417788) (lf 1080973869248479299))))) (node (node (node (node (node (lf 2483101701) (lf 981897974504865859) (lf 2483101701) (lf 2483101701)) (node (lf 65424767508519) (lf 9298276037806919712880) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 111062620389426) (lf 1777753) (lf 1777753)) (lf 9445872513900345131228)) (node (node (lf 82209907429036952849055752) (lf 918836589034569756) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309023) (lf 1125991177113255974) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 9224317903835385970762) (lf 16980353229) (lf 16980353229)) (lf 3473689)) (node (node (lf 29139809902597) (lf 981886984891613228) (lf 29139809902597) (lf 29139809902597)) (node (lf 128106595147913) (lf 97865662087176) (lf 128106595147913) (lf 128106595147913)) (lf 16175145161) (lf 3244363)) (node (node (lf 1062952877763625100) (lf 1117004870257147980) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 115458251046926) (lf 1712209) (lf 1712209)) (lf 16712114389) (lf 3187075))) (node (node (node (lf 109961364504713) (lf 6420169578360718196752) (lf 109961364504713) (lf 109961364504713)) (node (lf 16577388723) (lf 1157515273583230988) (lf 16577388723) (lf 16577388723)) (node (lf 16711885013) (lf 9224281861844227407922) (lf 16711885013) (lf 16711885013)) (lf 140204578824383)) (node (node (lf 14228553880) (lf 837768497341038622) (lf 14228553880) (lf 14228553880)) (node (lf 516145) (lf 17248698450) (lf 516145) (lf 516145)) (lf 17114587355) (lf 3309861)) (node (node (lf 161631833538599) (lf 963872586516316206) (lf 161631833538599) (lf 161631833538599)) (node (lf 14698520779) (lf 6567779557548658819084) (lf 14698520779) (lf 14698520779)) (lf 1639371844329504812) (lf 3391829)) (node (node (lf 855780697969049742) (lf 1135026965348057178) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948557) (lf 7305712384087305895972) (lf 16174948557) (lf 16174948557)) (lf 140204444672215) (lf 3441023))) (node (node (node (lf 11611021453) (lf 900822189719748624) (lf 11611021453) (lf 11611021453)) (node (lf 12416622761) (lf 17248141326) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961290) (lf 129755928952906) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162371)) (node (node (lf 1253513) (lf 1144016570537721886) (lf 1253513) (lf 1253513)) (node (lf 2105533) (lf 1157559258209747018) (lf 2105533) (lf 2105533)) (lf 106390194915959185433296928) (lf 3391789)) (node (node (lf 92919941079177) (lf 9372080992216517935150) (lf 92919941079177) (lf 92919941079177)) (node (lf 990906280989769868) (lf 108861046964236) (lf 990906280989769868) (lf 990906280989769868)) (lf 1648386740299874350) (lf 3228003)) (node (node (lf 11879702697) (lf 8855365009061525962828) (lf 11879702697) (lf 11879702697)) (node (lf 64327403610195) (lf 137449960325156) (lf 64327403610195) (lf 64327403610195)) (lf 113643749955258445145505848) (lf 1144006672785104936))) (node (node (node (lf 11745239183) (lf 9371864807339775852568) (lf 11745239183) (lf 11745239183)) (node (lf 8389107765) (lf 1157533966891794468) (lf 8389107765) (lf 8389107765)) (node (lf 6241869901) (lf 130857722298476) (lf 6241869901) (lf 6241869901)) (lf 3547567)) (node (node (lf 6375858207) (lf 9150512894450206359592) (lf 6375858207) (lf 6375858207)) (node (lf 1468220762757849154) (lf 1157560360003092588) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1941737) (lf 3350935)) (node (node (lf 3288703013) (lf 9372026952319524274228) (lf 3288703013) (lf 3288703013)) (node (lf 114912858300559) (lf 8707773006888699510796) (lf 114912858300559) (lf 114912858300559)) (lf 132507192107217) (lf 3408241)) (node (node (lf 12483723443) (lf 8855419053356566134862) (lf 12483723443) (lf 12483723443)) (node (lf 119311441748167) (lf 7305712385186817523750) (lf 119311441748167) (lf 119311441748167)) (lf 139654890217658) (lf 1116988373153112110)))) (node (node (node (node (lf 22541666230281) (lf 1144027563506122819) (lf 22541666230281) (lf 22541666230281)) (node (lf 11437260579666835947558) (lf 141302814277665) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 5973401625) (lf 130853829984306) (lf 5973401625) (lf 5973401625)) (lf 2089087)) (node (node (lf 114908697043081) (lf 981886983817871388) (lf 114908697043081) (lf 114908697043081)) (node (lf 8523341855) (lf 17248436274) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 9076861049233799479378) (lf 6376087639) (lf 6376087639)) (lf 3277083)) (node (node (lf 1315079681179164676) (lf 7600977387255553949740) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1044949476249747592) (lf 108860778528776) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15638012073) (lf 3375437)) (node (node (lf 4228243495) (lf 1080977172749746254) (lf 4228243495) (lf 4228243495)) (node (lf 5436465169) (lf 134149948997646) (lf 5436465169) (lf 5436465169)) (lf 16980549813) (lf 3309947))) (node (node (node (lf 1663117) (lf 6346391609265000529936) (lf 1663117) (lf 1663117)) (node (lf 3825655833) (lf 9396297740) (lf 3825655833) (lf 3825655833)) (node (lf 16711884953) (lf 9224443991430813040690) (lf 16711884953) (lf 16711884953)) (lf 9445881521099733975230)) (node (node (lf 14429905049) (lf 9150395795362336374814) (lf 14429905049) (lf 14429905049)) (node (lf 466993) (lf 17248927854) (lf 466993) (lf 466993)) (lf 14967038111) (lf 3309863)) (node (node (lf 12215189671) (lf 1144016571611463726) (lf 12215189671) (lf 12215189671)) (node (lf 59928820162635) (lf 9076536751577721241612) (lf 59928820162635) (lf 59928820162635)) (lf 139104396091565) (lf 3424599)) (node (node (lf 8781505959783715618958) (lf 1144046259230720112) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855378520966094717072) (lf 8707664933691781955620) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 139654621749462) (lf 774698305241579536))) (node (node (node (lf 13758734477) (lf 981886983012565008) (lf 13758734477) (lf 13758734477)) (node (lf 16711622825) (lf 1157552657113350158) (lf 16711622825) (lf 16711622825)) (node (lf 122610245066955) (lf 137452510462026) (lf 122610245066955) (lf 122610245066955)) (lf 3227907)) (node (node (lf 6107160605) (lf 9372080983420424912926) (lf 6107160605) (lf 6107160605)) (node (lf 1450145) (lf 1157554860700041298) (lf 1450145) (lf 1450145)) (lf 2105567) (lf 3195187)) (node (node (lf 97318121808009) (lf 1135009372759359540) (lf 97318121808009) (lf 97318121808009)) (node (lf 61028331806735) (lf 129751768203276) (lf 61028331806735) (lf 61028331806735)) (lf 140203773255855) (lf 3178857)) (node (node (lf 11879686289) (lf 8855401037858544992332) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262711230546) (lf 8781541981979301953572) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 9445854497302812229816) (lf 927836086473351212))) (node (node (node (lf 113811198713999) (lf 837756402578735132) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107381) (lf 1157554857613033508) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 137454926381166) (lf 8389369941) (lf 8389369941)) (lf 3293453)) (node (node (lf 1318945) (lf 9372080988917983051816) (lf 1318945) (lf 1318945)) (node (lf 14362935495) (lf 1126030759531855982) (lf 14362935495) (lf 14362935495)) (lf 1941669) (lf 3473729)) (node (node (lf 7315234853) (lf 9371846809433940754486) (lf 7315234853) (lf 7315234853)) (node (lf 122609439695047) (lf 9076743917160580661260) (lf 122609439695047) (lf 122609439695047)) (lf 9445818464107209818288) (lf 3506545)) (node (node (lf 11363716799950966136868) (lf 9372062995410194464846) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564384967) (lf 127554489745446) (lf 14564384967) (lf 14564384967)) (lf 68727732084845) (lf 113262180548675)))) (node (node (node (node (lf 9740061028098951421956) (lf 1080983764853276739) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 135802102669491) (lf 1157502079175065608) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901705) (lf 7453376416366379712562) (lf 8120901705) (lf 8120901705)) (lf 69826975227999)) (node (node (lf 7674638256168252850312) (lf 1144016570403504156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 17114325179) (lf 1157555958064201778) (lf 17114325179) (lf 17114325179)) (lf 6376054863) (lf 3473693)) (node (node (lf 12148088997) (lf 8855364991469339918380) (lf 12148088997) (lf 12148088997)) (node (lf 1663051) (lf 129751499767816) (lf 1663051) (lf 1663051)) (lf 136904835670185) (lf 3539277)) (node (node (lf 7449468943) (lf 981901279482298452) (lf 7449468943) (lf 7449468943)) (node (lf 7583965257) (lf 8781541969884674048014) (lf 7583965257) (lf 7583965257)) (lf 69827109511255) (lf 3416479))) (node (node (node (lf 24740152582149) (lf 7600770206279531741200) (lf 24740152582149) (lf 24740152582149)) (node (lf 8120639541) (lf 1157554856002420748) (lf 8120639541) (lf 8120639541)) (node (lf 67626341195859) (lf 127556637229126) (lf 67626341195859) (lf 67626341195859)) (lf 1056895)) (node (node (lf 14362787992) (lf 918836589168787486) (lf 14362787992) (lf 14362787992)) (node (lf 1564861) (lf 1062958374515998790) (lf 1564861) (lf 1564861)) (lf 778329) (lf 3506473)) (node (node (lf 57727112241189) (lf 9371846805035894243374) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 7305712370893166362636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1957999) (lf 3408225)) (node (node (lf 7583703087) (lf 9371864833728054919240) (lf 7583703087) (lf 7583703087)) (node (lf 1522266157712302146) (lf 108862657576996) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 139654554370230) (lf 774704902311346204))) (node (node (node (lf 1171471) (lf 9371864802941729341456) (lf 1171471) (lf 1171471)) (node (lf 104466222637234) (lf 1098966829294845966) (lf 104466222637234) (lf 104466222637234)) (node (lf 9224371956933029675210) (lf 134154512400466) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293443)) (node (node (lf 4093878285) (lf 9371765736944066543656) (lf 4093878285) (lf 4093878285)) (node (lf 581699) (lf 1157562557281550418) (lf 581699) (lf 581699)) (lf 1810593) (lf 3326259)) (node (node (lf 8560118009301034123428) (lf 9371864822732938641460) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61029271330891) (lf 137448349712396) (lf 61029271330891) (lf 61029271330891)) (lf 1144046262788145326) (lf 3178861)) (node (node (lf 16174686353) (lf 9298239989218691383372) (lf 16174686353) (lf 16174686353)) (node (lf 16443416787) (lf 9076707901557701165092) (lf 16443416787) (lf 16443416787)) (lf 69827377979483) (lf 1144008871808360492))) (node (node (node (lf 927837191354318991) (lf 9371720694350722990108) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685058221) (lf 17248337958) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 8560235114981610897478) (lf 8389369885) (lf 8389369885)) (lf 3408145)) (node (node (lf 270353) (lf 9371729710346070769708) (lf 270353) (lf 270353)) (node (lf 57729259986953) (lf 6567671468958578475016) (lf 57729259986953) (lf 57729259986953)) (lf 66528037642313) (lf 3211591)) (node (node (lf 90673421238059478307602444) (lf 9371900852629469298742) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405532717199) (lf 9224443970540092112908) (lf 131405532717199) (lf 131405532717199)) (lf 68727597867093) (lf 3228023)) (node (node (lf 12148170917) (lf 9372081013107238862932) (lf 12148170917) (lf 12148170917)) (node (lf 14967038163) (lf 135251071254566) (lf 14967038163) (lf 14967038163)) (lf 68727329366077) (lf 131953878499395)))) (node (node (node (node (lf 110511187435657) (lf 1144046255204073539) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819292339) (lf 1098966828892192776) (lf 12819292339) (lf 12819292339)) (node (lf 14564384969) (lf 9224263847445717893170) (lf 14564384969) (lf 14564384969)) (lf 115457138711701987074490430)) (node (node (lf 14295670937) (lf 837761900271173662) (lf 14295670937) (lf 14295670937)) (node (lf 12819226783) (lf 17248632906) (lf 12819226783) (lf 12819226783)) (lf 6375989279) (lf 3408159)) (node (node (lf 30239724216359) (lf 9372026947921477763116) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486237360156401730) (lf 7748542312855034740744) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 68727060930605) (lf 3227987)) (node (node (lf 131403519221927) (lf 981902378993926230) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 9224317870850037137422) (lf 14027448521) (lf 14027448521)) (lf 1684415537923154006) (lf 3539325))) (node (node (node (lf 42334217674757) (lf 7527055287578597376016) (lf 42334217674757) (lf 42334217674757)) (node (lf 12416639157) (lf 747686058359308302) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694859) (lf 135253218738246) (lf 67626072694859) (lf 67626072694859)) (lf 2105599)) (node (node (lf 1261038684137005064) (lf 981886983952089118) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 2105535) (lf 1044946175029739594) (lf 2105535) (lf 2105535)) (lf 761937) (lf 3244331)) (node (node (lf 89464347826477860678582280) (lf 8855419035764380090414) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130306960629963) (lf 8707664920497642422284) (lf 130306960629963) (lf 130306960629963)) (lf 69826438094895) (lf 3514795)) (node (node (lf 3288670225) (lf 8855419050058031251528) (lf 3288670225) (lf 3288670225)) (node (lf 14363033811) (lf 129753378816036) (lf 14363033811) (lf 14363033811)) (lf 66528440295481) (lf 774706001822973982))) (node (node (node (lf 43433863667727) (lf 837756402310299672) (lf 43433863667727) (lf 43433863667727)) (node (lf 137451571470514) (lf 1157522971775352868) (lf 137451571470514) (lf 137451571470514)) (node (lf 1126020867820241098) (lf 130857453863016) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3416479)) (node (node (lf 990895282853224588) (lf 8855355982071061905448) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 47834058006599) (lf 1157560359734657128) (lf 47834058006599) (lf 47834058006599)) (lf 2105553) (lf 3473717)) (node (node (lf 19998818348) (lf 9298086853637220974644) (lf 19998818348) (lf 19998818348)) (node (lf 100948774286038799349235726) (lf 9076689873965052117004) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 111225898279995991998988336) (lf 3244399)) (node (node (lf 20535738419) (lf 9372081008709192351820) (lf 20535738419) (lf 20535738419)) (node (lf 65427317907539) (lf 9003074047650059616292) (lf 65427317907539) (lf 65427317907539)) (lf 140204713140443) (lf 954858784151855150))) (node (node (node (lf 26939175854089) (lf 837768497206820892) (lf 26939175854089) (lf 26939175854089)) (node (lf 16980091053) (lf 1157554857747251238) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 8707908146763358076998) (lf 14832853149) (lf 14832853149)) (lf 3522833)) (node (node (lf 1319057) (lf 9150395803058917769260) (lf 1319057) (lf 1319057)) (node (lf 12101532535098593320968) (lf 90169080578056) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1621361844068098120) (lf 3457353)) (node (node (lf 846773498580074636) (lf 981894682412531784) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8781650092566125297862) (lf 97866064740366) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1675407239156768820) (lf 3449251)) (node (node (lf 16443154597) (lf 9150666044325327929434) (lf 16443154597) (lf 16443154597)) (node (lf 14967038151) (lf 9076689888258703278118) (lf 14967038151) (lf 14967038151)) (lf 114852675792886373586534460) (lf 1144024264971190339))))))
set_option maxRecDepth 524288 in
private def p24453 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x277c2bc857712ae27340898915129222626c3c4df05a60b4401080989b0713ac6c14d858af2255a6c1c2c702fa0b4431f864513b219044ef8ad90a3e061448a47438e8613920bec17d142713bc320864512f725ec29a417d89da05f244cc0a1113105f601a86410c8a14d40be800b1b02139c31f864313ba277c4ec82d315ba284c27b84f9136e238c010802310ae219c016804b038608f46b38a5911323464465c0e311953606321863f13ba19044ef85790aee255c4e680a1013e226443380f308ee09b406c841b047a03144c5c6930f2e1a0a0bec6430c7e277432089df02fa15e44c5895682fb1904322853502fa190c31f89dd13b20b4416684e702b6238c27c84ed15b9283e331876a931719043228535006a18fc32189dd13be15dc4e680a1013e226443380f308ee09b406c841b047a1a4c32f8683018a262c471800f008e215a4c5c641059a191429a817d05a2139c0ad497d8baa18fc16382bf04ba262a4bdc2d1058e05fa4bcc2d112e30b1c0c0494981aa059428f803900aa28da37fc76d0dfd0056320863f12fa19144bc801509be13544bd894912e125ee28e8aaa92ef13a45724949868a220e017834a90c3021c3b4c6790cc21a1406240158c7e190c4bd864112fa18d416682c7057e146c3b484ef09ce13b42d88a0f15be2b742de85770af216ec4bb89490142080404f888303d2218423b826d002a0314341865f0f2a17f42ea825c802b18fc320897d0c8625ec273876909da2b742bb89770af2252426d809f10c213bc26f82d1059a002c00a4abd888a2af26bfc1c30736158a6bec2670bfd35ee13684770b9217fc6a5c77b12df1e5c3ca48d78aee104c23785c9108b0f3c393877a8ed318fc32289790c8625ec27b896f09f2235c27a851b0c6a137c26d82d1059a0afc277831502ae002c01080230262211443080f703860e6c11e841b018a1a1433086790ed202142af80571a9535e6333868a802b0c540ad896f002a235a6bbca3702da29ba6bac4d505a60b1c06f472187721bf600187210ec2194a335c7870cd51ac635886fd05c935ce1fd82f09ae318fc25884e29adf11fc06f4d6d852a03b26b5c5130ba535a643a826b112935266a480d89a9f133c31f8d4e9acf0afc26780ec9a8b131c6a283d09acb131c30d87a10e69356607d847f1ab1358e32f86db03dd357e14c8d5e9ac318fc32285529abf071c09481a69abb07140c24d5b8a360d126acc4a509c515ce32283ab0ae528b65168a3105a9355e32285729aab1bac15a4c9d89ca32740af4d538aba1512374c6e905693546089815a9a9f154c1c24d4d8cce1d026a5c53703591df6330877c9a93131c34987970e6d351e3cb86c6879b131c1e68d458e6e1c9e3cb87268e7b199439e84c68d9709ac3654d4389960e0238ac1130a1e056a365c4730a4605dc19c86cb0e7e1c52374c6e90f431e8c3d04bdd97ba11045ec4d418f2e1b6a69fc1ef056a1b6c3cb86ea9a7b0a4414981309a77034c38f868d8ef21a3269cca6514c20b5269bc255043a07a269ac5170ba507360e68277022605fa699c50f062934c606c81ef0d2a1b763bf86dc9a5f13bc1a24d2d874a0c52695c4870c1934a614882569a4f1d843604d258ad61552691c1f703cd34860fb80a2997f0c7465f81609a3f087416a4d1d82ca057268dc7070e3d1be6399878e8ce7018c33986f89a3309b468946738ef219ca68bc1f703c9345631085b68c3f18dc30f4d138c7211dc15a80d90dd634463cb86929a1f0ad43b5876d0ddd343631c863d0a49342e3cb87669a131c7c683c7790f151cb63d1872c8e331e8c38c4d058d761d5e3c387569a0732fc6614d018d56048a3a2c74509c933fe32286410c7e27c429d89ea8d7f110c6754075823a191431f82d1057e1afc2a8855300ea069a37dc7330df5331666283208c9f193c001465d8d620ee432e872499fb06440b14cfb82c633e632e86c499ef1b0c32cc0030caf196432b4cf5864232fc0b14cf38cba1ac237ec65d0df919c63c4867099e30b5c1aa8cc08c9b19340934cd5841a33546694cef8df61ccc3574ceb85b633aa676c6450c7e1542675c3e119730b9c1dc86f70f121c72383c7790e0d1afe320863f0bca32e46758aae8ca31afc08686510d491aa632e86a899d72a9c16d8ca0876f0b6c1db4ce999a21aea673c20d07c23372391c7330e4533963b0872099c7064c0af46ab89ca1aac3c4874499c30edc32ac7210caa1d2266fc6410c7e0b1c15f82570bcd337616d83b903c2336e39187330da932e622a8cb899b304dc0924cd7841a33262728cc903c11936355864d0d9e078266ac127192e1b3a669c20d03c11d263a484e499a31e1c3514ccf999a33242724ccd83da077a65dc2d91975332e27281df19931d24663c7610da50c7e18f8cc580061c1c3bc864e993f327c0b04cc385b20c7a660ccb5064132e665c8aae997f1b0c65ec7330e1532ee65a831e99732a7c65bc2d9194132d66538706996732b438249418c8618fc1fc85ae927f0b64322863f127e250429c83209963043c323c0030d461e1c3234caf8e8a32b63c486f69957139464e816299531de435f4ca78ca232963a384e499470fec1e14ca1992a327e2728c9d8d7e1de43a34c9b832632540938c998d7a325e3c486aa992b064c0b14c9385a20b3409481569923137c26d82e90615) (q (ReplayFast.packedGroup 6 0x103431a82c7057e19a42e2859b002a26bc0f1825680f718fc322804d12ce1dec3758641141609b407980450c86282431a84df05a60b4405680af119a00541188287056a19a4063809f013227d442c8413037e06ec2e488ed123e13d44ee404d8dd61a7c34186410c7e1914505826d01e601143218a090c6a137c16982d1046e0134434809b096e10344fd80ad015e233400a8287056a03a402b809510b201fc322863f054e01ec07480ad119901fe31f86450c86282404d8417138610344fd84b70d06013443482370dd61a7c3208a0b04da03cc0228635015a02bc4668015050e0ad407481bf00fe23b40118a16813718fc3218645141208dc3208a0b0af218d43bd85c90d060134434809b0c7e191402284df05a60b44063809910b200ec6b18856813713d431f86430c8a282411b8641141615e41368477008a0b4416686db018e040450b815b027623b2026c23701e6106c06040458c8218fc3228a0b0c86282401a809b10d203d420d823d10c2190431f86451416190c504804512ce15e4025804d123e14d40be88e315c90286321863f044a16c2022c0a11ab618fc32186451412026c434823d083603d401a8641141607dc6be802d1196031434186850cbe198434986791572226c0258045009a247c42c817d03760e5404348cb8c8a18fc26f82d305a20b34005815b012e23b40078858814318fc32186451412026c434823d083600d43208a0b09be135427a84eb1b0235f401788d713ea028444d84e704da25e41a289cd0016232a46bc6410c7e19145058643141218d426a84cf0aee235c56383b1088211645014d8183f2356a371c7390dc51ad6343876d0d69273607a89cc9afb190431f8645141611dc237889b014227d26adc63f0c8a0b1c15f8257135d262e3bf868490c3226c23b8ab913160302376c6ed0569096e12d89ae8d8f1b1c3cb86768dc711cc263466581ea2182107c4df09aa238c2768344813700d4322863f0c82282c31a84df09aa00b4017809b113603cc23b826d15721a64332879d0cd2083c2ff8d5b11c519a6320863f0c8a282c3218a090aee15e44fa809f12cd083e320863f0c8a282c136847705a6359c4668643141218d426a84cf058e0afc52c80cf01c6280c4d7845d04ae175403a81db0bf62a0c3c982230cd200543718231041d026e320863f0c8a282c3218a09013a026c026804b13ea05f429a891f0aee2b962918ae49ac7191431f84df09aa0b4c1638347064e00c450180df1ace226c06788cc9aa31e0c698c73f0d11342e55983e1154d32be557819314ed004e27d801295b308ac2d84ab984da0362537c5791af9287650c8a9d05ee2aa24eec2d1059a35424ecc4c70106198c39d46a38d3a1cd233dc6850efe1ce2331c6630cf51a763d1869c8c93192435149cd818a262c06c47758f121dd24dbc2d305e202d40398d6692fb336c0ee46498c921d0a034c4df05a60b441768027008a01a404a49578c8618fc4ab46538ca6000a4bbc6430c7e16c24abc4030b5d245606380b691c713c40be84ed11c609ac55548e389da25e233fcab9159e0f84573426b8c8a190431f826b0cfe282a44cc44319b9219e4bc89228137190c320809d0136164a009c013143519fe29089228b6b190431f86451416137c16982d1058e02640c4885b124600f42908a3684d7191431f851d0a46247a0ffc22b0b6905f631f864113be07fc0be864513b209ac28f8979122909ae0ff817d0c8618fc4ee864113be0b34163867f04d608046c28ae484d713a4135467f82fa215c01a826b10ce215c0ff817d05a619fc1118979005a232c6b380b30136079233fc17d143a07fc537863f05a20b3433f4867801636044bb467f82aa29fc09a88e28ccf199c33f485785a207fc31f817d0c82277c32289d9058e062448a851f1aed09ae0ff826b02fa25e2135c1ff02fa18fc32189dd0c82277c32289d905a20b3448a851f15b213dc27c89b711c6056c00580211aee191431f89d910ae0e6c0be864113be245428f8a1104d606f431a80351b02021c33b897d0cbe1e542fc41ff82fa18fc32189dd0c82277c32289d903fe238c27c8867122a147c2758ad885c30b8465784e490cf0464321863f13ba19144ec81ff11c613e432089df12ae15e427884eb15b907fe44c8035020218fc32189dd0c82277c32289d90c6a07fc4db8417072e13dc43389150226255c2bc8267046e17246b1877a90cf06f428f826b02ee158c68586c683ff226401a81010c7e19044ef864513b207fc005802110ae03dc0e1839b010e19dc32f86c710ce255c08989150a3e09ac0bb48678c7e07fc01188670042215c32189dd0c82277c2bc8d8683ff226431f864313ba19044ef81ff0af215dc4ab89cd02260284465c4df05a60b44465805483ff226431f84df05a60b440ff8857119700b404b46db81e634c20ffc17d0c7e19044ef864513b21b6c08989150a3e07fc57246db8c8a18fc4ec839b038603dc44c80350202190c4ee864113be18d44ab8267046e07bc36d865f0cee1bac04182b500ae18fc1698d671195361e321863f13ba106c11b864113be099c07b810103de1b6c32f8683018122660be82d1058e061444c4d838836031244cc8990c7e19144ec817d0c82277c48a851f09e22b9244cc63f0c86277432289d91b0613dc4db84f911c6361c42b817d0c82) (ReplayFast.packedGroup 6 0xd1c29a401385a6133c15f80ed00260124034830705a618fc32084df05a2025c42d82bf119e01644a381a70c8218fc46780490026137c16882d300d20c1c04b885b00b627c417489fd0936190c506840d008e0b3426d807f017601644a38015073603dc107863509aa0b1c1118129040223bc4b484e702aa02741ec8979113a0f0c4918265065200e46a4834508ea277a0aac0470c7e19041078643141a27dc2bd8a710206219a03fc047059a0b44009804900d20c1c31f864110d6137c169809710b606bc50c800f11de055410782c709aa136c1ec807f0402133c15f822301da02ca0d7c01305a6133c15f83fb01da02d203fc63f0c8225a4435806909ea190c506863513ee15ec37540698092190431f8643141a005455484f911de005402382d1059a056c009863f0c82008442d883d11c6002c3218a0d004621ac20d823d0cca1a2c31a80f7018a1a2439f876f0abe14dc0ab82bf00d2324c44b82e9136d01a60d681308093012400982ef041e136c26a83fb14320f64063806901490126320863f00260b4c26f82d10016025c42d807905de0fec51886410c7e135426782c7057e00bc22c85e504ba26ca023c6410c7e190c506801505a6137c26a84cf05a2012404b885b035e01fc4e284eb09ee293c03c8a35008e00bc42c8acc80ff137c024807e835f012400984eb035d0c36355812483ff1d3427241af841e2884320863f0c86283400a82d1059a286c27c85b911de288c0ac840303fd012608086410c7e190c50680150016012441e81af0042007c477886b09f208ec33e80f508361ad406241af8092238c41e800b041e190431f8643141a005431a82d1057e216c07b830d09f223bc011814710d606bc541823d083603143328a590d121a2c39f876f0b6a157a0d7c63f0c8201243218a0d002a0c3427c88ef004621ac0a3885b01ee238c41e800b0c6a0b4415f85c30b82031433286890d0a1cfc3bf876f0cf20214345855f0a6e06bc0cb89468d1700d4320863f09be135428d8d750696227401d89de861b18fc320885b01ee0124471883d001604043218a0d002a18d418685370ac21dac3b8876d0dea1a1c35c867d11de008c435823d1b0519f611d8140861b004c024830705a20afc1868147035a04b2186cadb149e190431f82d1057e0c3453e45b58a6e0c360cc889a809313ac320863f00922712023c013008e0bba024c0150c8218fc3218a0d09ee2aa2023c3fb0027012431f864109be0b441698047012e216c26d830d002627142758a1c8027137c320863f09aa004c273834b0b6a277a024c6410c7e0b4c26782bf0e0600bc320863f09be0b441698047012e216c32284cf070227c402d8a4b14920d4c2a88a54808f18fc32080150c86283402384f7138a137c26d84f50615011e320863f0c86283434588570d1620f446b88e30c7e1904023885b01ee002c024873f0cfa021404388cb0ee21bd435c86890c86283446388ef0046360c43548cb802a18d42b088cb1539231e01a86410c7e137c26a82d1058e050408084e7069606244ef803d1245012631f8641008e216c34588d711c620f40058643141a005431a86b70ede158429b88c7023a0534477823b027d011e320863f05a6137c1688095009223b4023892291db18fc32089df002a19140b285210a6a2aaa471c00b0c8218fc3218a0d002a0b4c26f82d1098212fc1cd839310b6277c04a8021003e014c028803511de21ac491889d047609a44e648d78d16233626f84db061520f600a86410c7e07040e188ef0042216a345c6410c7e1a2c41e48cb8c8218fc26f84cf0a6e0d6c1c289f0918f137c26782d1057e231a381c0ed119d1a2e00a86410c7e27141cb800b0c86283420b80f5047a030c34586f50e060bfa463c385035e225a44dc1af128d225e320863f13e200544a3853d0c8218fc4f88645128e155c02e8a5490ef1dbc434c73f0cf921860e1839b0105216656084590882281242bc23b047a23bc011886a907b031c4354013802a190431f84df09b60b44166815b062623bc00989c4841f1a4c017820e905b05bc535479582de297a36dc47715721b6c2ff44b78c8a190425b817c8dd703d411e841b018235442e446db8f3a1a6639f86988d27238c26f84d5046119a644b88c7019e26a2135c6410c7e135426785e708b90116322864102fa14d413580448cc3343c2b1465f8c7e24ba022c63f05a20b1c51b8185008a20b4020883c808b00ec01e8876802b191431f84d505a60b1c022801501be226a25bc53504d628da12dc7990cc21ca41e7423189da0d2a00ac015008a358a00ac015008a191431f82d1058e05f41188189123e09ac0208a36846300543208645008a25ea00ac6450c7e19045058643141209b400a865f0f2a11dc31a82310a3617f42ea8a6f12ce0b1c15f81f704b508c602284df09aa0d2c31f86450c82282c00a865f02fa1a4c23b80f3008a0b441638ab90082061448f409b84d605f2040c579046e07ba03fc4db09d60c5203dc477009b03cc06c40158c7e1914079864314121a0c00a8869083608f40604015808a18fc32284df05a60b4400a8859018e026200ac63f0c861914504807b13f6103439b869f0c82282c23b80f3008a18d402682a50462005405580c7119a126c26380e9010201f450b404d8ef618fc322804d12ce190c504807b13f6))) (q (ReplayFast.packedGroup 6 0x5824c9c1a5025925f60af831d0a4e062c4c943b592fa0ed2502c20313fb04c4097818b026627f24ffc44112d21c7c66e8ca90406058c0c5813093fb19440af49fb8e96057c2938979831625e24fac6590d4e1b0c4fa49f7844607a24fac10d13e3057c4f7c133031604b24efc5b90e8a1dd42d149d385b6139439189d312d12776138818493a70b6c2728cbd07c21dfc5f449d1851617024e4c0c70149271639e87aa93870d3417848e58e460ed232ac65512d11e8e2728797997a1de23c4c5550ab6149a3bfc3db0efd1e1e1ed82db09ca32f43bfc2f1069a1de622083208ee732f4190476d86aa0b9a3b0ca0f0e6d197616d865c8db70b6c47246ab87321aaa0aac0f502a903ce07986da8eb318e46bd475181e6344a3a7c0f31a31031620a80c48d0b18f4342473f85b232fa040c2670101170e23685c28cfb18e433e47338c7629ba380c6431ad51bd63218d348b9318ec2e445c78c76171a30dc6370c35187631b861c8b8b18ec2e245f98c7217e2172c2d705c9021e07b8086810703dc04145638c7a158a060c0f5018102fe07a80be818703d406145fb8c7217ea2ffc6390bfd17f631c85fc863b0b6418e431b85b20c6a190c2d90641157e31e855e8d371bd434d46e78e7e1c02350c73f0d41000e37380028daf1b9c36b46918e661a42337c7330cdd1c6e3b6871a8e271db438946cd8eda1b32364c76d0d911cbe3bf872e8e531dfc39447118f2e1c42398c7a30e611a3e3b0868e8e971de43ac47418f121d42336c7890cd91cee3c387728e731e1c3a744e58e961392263c741098d1cde39d84c68e6b1ce426346f18e6e131a377c735098d0ad637882b48cb71bbc15a40038cb6000a325c64b00050ed616d83b487730b6c1dc408581ee0212173c2d705cd03a607880e883830e5c0e043118c7e0c42351c6410d451a2607f8688937f09c46ae420f84ce083a430c0f710c126f631e8d7e937703ec6b749b981f235b24dbc6411a5526ce41e8cfe813303fc04c409381fe024a04bc0ff012d025607f809481bf03ec06f45718c8a15c22b7c6450add15b6322856c8c1b190430645d38c86174a319c63f0c65174632185d08b9f190c2e745cd8c861732076c0f901d918c631f86308c5f18fc317462d8c7e18b2315c63f0c55182e320860a8c13190430446078c82181a359c77f0d6526560f086d302c1264e2ad834d0aa91bce15a84c71a9a1bca4bdc50312f3156c2aa496988820b641dc4967856a1bd4379494983c2058c369cd270da5251e2ad855292770df417841b185ae0f8449d41ab83560aec0d8406985ae01a249ec3db118d24ee21f8cb891c7190c31f87910b611c2e321863f11c51be62ee86f90e1524d6308878a926317bc56e46758e6619d2491c1f703f213ca471c2270b6123562dc85a2913b191444e88d509fa13e44dc48d58c8a190c4f484fb1375234e320863f08aa17923c6c7610f19234632188d0913b1914321889c91a3234c47188d509ee2342171c2d705c5247e16b8a9c9223110c55e490f8c8a268a3a3c5ef09ca176c68387468d6b191431f86b48ebf1de43af48f5888233aa42cc6110bb91dae28e817c81372b24561861101351bae26a84cf08ba19143208ae3158a1dac42c86ea8f171774653878a91d3191432189bf13fe13f447448d38c8a190c46946578006195c35748f389ca000c32b874a91df27bc49e853b13d123b611180ba91cf0d340c5855690cf1914321864110cd23962ee8d090771238e27c84fb1269234e4a188d309fa24ca46ec34d0d7d235e41e86450c7e263c29d89948f23080c66446c58d8a17743738790919f0b5c17386f780061bdc3c4864a91970b5c1f088c78caa0ee244ec8e511ce13dc46e489b8c22151a44bc6450c8624f449d84f7126121ae67b81628ebb1e243ae4867940e23ac27e89c090af190431f898d132a175c4c9485591ea14e447942d385a2015c15f81ad062e135426782c704ba11741698925131a065c3b542d3862e1354267845d05a6015c6b383590ed622fc02f89289093175c486483f866605cc41f4349862e135416382d301be137c1a486450c82133c15f825d08ba219c42b88551092221c4c2894913112156222885490af1914320885690cf0c5c26a84cf08ba219c42a8445120d219e18b84d509be0d24482485b947205cc571485994720ccc57148579346223c4d38949109d215651e833315d920fe6818160907b14fc29e8014906b191432f853912551dae2228af08ed30b6465a474d907e215402f88348e0707dc05446eb93a6274428f89108d7305f43228641138e14e4487851f13911ad649889bd0a7626e2358c2d919e90316079823901891aae00881bb007219920e0c63d038213ec2b14311894e18ca10fc21f03d20a54059430f861e136418846a38502182a345c3a508f6138a2b0c63d0ac11a261d680948d0b06dc2af467d84da17f233dc69d0d01170e1c883388b8303c41c4805f0b6b131c35180e881b303dc01d847501b112de079826900720362206c2c505860ea40288098841f18e4237857d0bfd06be1eb83c082ab08f420d84c70cf60302009c155005a004a0aac4d509be05541a3803100250556320863f05a6135416882c713be284c0c28923096e010406f889c80ff13bc0bf40698d620492024c0f7047a106c3b480848027004c523404782fe) (q (ReplayFast.packedGroup 6 0xb643a287750e82139437d818b19e20ef45bd8d89187936be28484f105b232943838ca90e9625f40c58db11b5d36de0a3812c9b5f1d143ba87411b5e36d65988db3805a2df26d8c18b0a1213c41de82d90e8a1dd43a084e50df62dec6d7c131146a080c2dc8cc918212dee6788be8877b0b6465287070e8a1dd4284851b077a0b643a28741194a1c1c6548bf50b7205841fd84fe949f293c0c882d9194a32a4383874b12fa2d340168b88949f02b4284818b05b2329438387450eea146c5f7812d0262293c08b83db16f6079c1e184310bc60c841a6855896f7080c16c8cc918150ef60968a4f028e2dec1ed83bd05dd2dee2aa8b7b05d909de13b81c505a902b60568d2a9b2717b42f3847d1b2536b667b815e8aff2bc40b285230a4230dc61e85b90a0215fc0998a6a9b5708340ee4da9874e355a6d3c333166107ce0f98252815b142427580ac92f707442b7420b88461012056c0ad0316142416c820b194a32a4383874b18aa25f461a897b03222d2c0168b8692f731445f682d90e8a1dd43a084e50df6146c527812d0266051c4bd8da596260bdc171497b869a0b7c4bd4da38266080c09249d382ca058238dc0c7004d082e10589d303220b64272872312d20b64652870707c20f741ef844119860c84198832f15322a6c38d4da187c20b92056cd4d0159367e1d082ec9a9b13ac28446e9829204b2056ca5f015a31520ebc6e90c3902b60c5851b03ae04740568d6a83af0b6428484f10e8a1dd43a08bed18a2362462b40ad86fa0bb41788555083e15cc1d5831503aa075c01280ad00ed2dee0ea85728c2f0bcc1ed82ee886b10d4386454387b60b9a284c50905b232943af87071952185c6b3854302be05cc5bd8d19863a14842a24b7b86a60d645bd45438a120b64652874b0e0e185c6b381970a860c746a4835302e62dee5bd802d1655185e6958d4d031604c4101850905b232943a287070eea367c2a1c509032e359c1998d191651150616c87450e8232943af82dd0aba239428082f3082e0bb42a1834d0c2e15026cfc31d1b370d3429f82f11b330f6c2d24d4d9ace142416c8ca51952058c0c98ba094c333e43b14a5988620f0c1ed8d4c949700b45a54a39805a2d62284c5091ace2f024e1c3fb1ae60bbc1cf8d988a13270c52c8a391ace0b6427287450df62984284843107860f6c5db8cf116f20694525450985b2139437d8ca50e0e0c841a68bb719e22de40d2812d0a121552530c51b09e60f5c16c87450eea139437d851b077e0f6c52781a5176e33c45bc49c39472359c4e18d8f14c2366a4e1c51b14b228e416c87450eea32943838ca91b3e270c1e183db02c6062c5274d9f87f60efa530cd8f14c1366617783c3060a35d2530c3d507a629845328d989b3b331c3294d9b94c229941e083bf07ce35d26cccd7509c60fcc1e14d978bd6179c14e83109b2b17b42f282750c19364e13d860c938710c41dd89c30641364612285ce9b1f0da418082ec9b1b0f5c1df43bd869a0da41748321062a10c421283bc89ff0bc4177834d05e60c7429084fe9b17036c0514d898b7228d609681310266080c51a46a594121a924fac2d913e9361e0b086d303bd296652c8d6714722f045db82d9194a32a4383874b12fa2ca427286fb19e234660168b789473359c51c497d82e60ccc4be4a5994b2359c51c8bc11a3235ca6c2c18b1491346616c8ca5195233f468c4d838272049251cca39177536061ea83c093f70d344fd4cf186aa33c46bfc2e71afb10c41ed83c29af716442794d75889611442714d6f8bd6183415b86329adb1d5c3a14d6b97da06445c34d6785b228da6b1c3551ab71bec1734a4b9436292a6a8c2d911e51da63b4831c9a370b6464f4a219a360eda506c6fb05c923962ae85028ceb110450646198cea1b0a2dfc8e50d85150e16c8745194a1d043ae8ca9027910d667c815e86af04d451042fb832e057a0b4c43506ae0c8209ec55d02c20bec0b48171066204f217dc1950c32150a09ec32f0de61cdc2df86ff09fe140409e82fa9a9b0d4c1734d49863a14f42934d35800e1962695c2d91955349e65481628f470b643d146a18d420ad268cc37d16f132ce6598320949732b43ba8a4b05cd344e0c881268e370d8438d873699d333a40af4a5985b2329452c8ba09a1f001c5824d0383da077267fc1351a0133d62d184fd024932fe0b98160997306440af4ca7818e00a2649c2f705c9082e51c820b0ca91e1e099812e84170b6c2728cbd07c20f741ef878704162bc62208cc284170b6c3a48cc7194a32a42728cbd0d220cc454d84410642082c60285c18446345a105c1e101a6058c10585c095cb051c08d4adb8b721602566c8e509c92b1e1f08654957b1e1c4ff465585b61952129c25303cd2ae61a68a8385e20f6c4b44a7d8c4a1542537c19f028604b2535c1eb0235010e03c8042944705bc5114a5f85b61dfe2728723197a1dfc4b44a59995205bc0b04947928e167a527c131025a080c2d2860f0ab2154c51ec3a11479292e1a685a51493183c2ac4a3985b613943918a3912d128f60ea8d56947328e41f08787176d28e616d8a3782de327a51ac5a1128f14043078946944704ec510c0070219286e1018130943325a41908a1787b6270a509c44105da0bbc1a683db141b0c8468d8968941711044b48d1b1985193e3278a099952) (ReplayFast.packedGroup 6 0x1cec3a1491f822606022a3c6410c7e151a488c1370245151e2f284310d6102866798754808f011c0508a9e886b080c0f581e486ef11642f2431d886a0c72023c2d9008d0d0e0c58162808f011c0c58caa839b191431f82d1057e06a40d383770aa10286050891f008e062c3228641039a14d40b28c9c839b13bc53280a1008e062c1a18a3102da3462050c4ef112e2abc4888ab514ca073449f8aa7008e062c27385470c2202822a3caa905b61d143ba875d112e2abc2a3834d05e20f6c050859f8b72167a49fc897155e244455a81cd008e062c321863f12822acc30884e7155216e441087450eba1dd444d8a170b3d244648888d3154d2446023818b11df0b6c65548978c8a18fc1b8855090af1bec17146c58d8a058a35ac78d0d81011e02381cd89da2ac2023c4e70d6a073402380a195522acc4a08977154e080c16d81ff19e6238c54780a119b229da023c4e7008e1ad46b0864309be136c26a84cf155e2aa42dc889706e61bdc0cb87e7195507362778cfa808f011c0e6807514ed011e31f8641039a17942f384ef008e1ad46b084df09aa133c16882cd058e04c409684e702b6116469481e3005a0e0c17682f100460eec05341cd839a2ad241ac19302450b4e654870702c620f4190426b85a629520e6cd61155e07342ea86450c820b1c15f825d04d620d42eb89ad0a7624b241ac90f0a7624a20e6c5d5057e0b1c12e81cc8cbf25bc37841cd906a23bc0968d6109be133c0f381cd04d6197c41e8857005a0e0a0e6c6450c82137c26a8347039a14d2477c8ef0326197a477c6b514f2287453c85d50c7e1354267845714f610fc4d448358baa0b1c15f82590d6a13542678911106a250422b893e906b2b2447788348ee71dcc361493f927e2a7a488c6b50c22175426a84cf12220fec22e83c29223175416382bf04b218fc26a84cf08ae24444d44a1d9ae60d3450e4835906a287249fc6b512ee18fc32185af07b6080c4a08d610c8a190449f8ad1152225244ca81e1107a059436a8535197a0cb418e493f887e337454b83b90e3e1c1c190883d127d23be41e8a1c912f225c32286430c7e23ba657c43f0771290616c843f118d287616c81ff19f219143208769065a274c29a476594121c7a342c835124917d656a861115ad06de0db86850eca1dbc3b887a112ce1cf42fa861c93eb16e43a287410a09251605880768d6b139c35a4943832e064c52048f78c8a18fc47b4937800a1962499c19319392466004816d13e923464c580c2912f20f432286430c7e250c29c89448d6b246454f8933153a0d4c55484db09be0c2c6b084cf12320dfc49986b5143a234444b8caf126e136c26f84cf126613540cb86f6926f051c01680469267358455740478c8a190426f84d505a20b1c02349199ac23434277802f155e0b1c168817f0c8a18fc48c8cfb02da23de48b885511ed246616882cd058e0afc5164917907a191431f89170a762462468c8d1107a227235ac6450c7e1ad441e89330a7224da68cc91f193933ee16882cd058e0afc69c4763913633ec3b14d0d899e137c6b08031070933c62a78632996f09142e84b7b81ee1cdc39a86631316021415780c29573037c13c80a6955b121413980de950711e422e4a75806203b2527c1cb0add0a7e14f80ec948f109420e82ea946b15746b68526928f0d640cb85408def290c52384e28aff1bdc17145018b7214022a0c2d9194a32a4383875f128d05a639183b8827b14242758169015a04f42848c511a560b645508aa509ca1bec0c58541186a0d4c6db8da48a83062c16c87450eea32943838131025a080c0998d9b0a820c720b4c0ad027a32dc5f6413d8afe02b416c8ca50e0e28d457882d9194a1c1c3bc82d9194a1c1c0b487450e821394391875f19520d4c18c8c3715322a6c09e4a359a3602b416c84e50e4632943af8707146a2ae468c4a3585b21d143ba818b0262080c6cd87a28e970b641b6cca51952058c0c5836c8aff02b4284857f196e02b22bfc2d90e861cec3a2874109ca1c8c65287070ef20d341a9874b09e22a0c2bf4a1b8266046a3a5c2d9194a1c1c0b487450e821394391875f0e9632a40af8d0d1a920c6453a8bef027b0ee41ee813c92fb25bc6aa49479a32057a3c8c203025d1686097818b0406252227fc20d02490db63c88130815b0b646528ca9015a14240b18161031605cc27f8aad155e303c5a8836d17e600b40c88b8c89ff0b646528ca902c6062c3a48cc719a6332450d8bf286db04b40988145028607cc68f40ad8a1213ac69580ad06da293a1dec34d05cd0db628484f1077a064416c8ca50e0e32a43a5897d0e8a1dd427286fb03160db427f8947005a2d1c5a985b9146a183c2cf85a107b6080c1e185e303d1251e5c18b8f0b72251c51ac559069a35fc19049478c1e1894313859f0b4203b41ed8203017513fe28484f1077a064416c87450eea1d0465287071952062c5bd8b8f0b72058427f83db128e047c2d1436d8a120b64652870719521d2c4be84f10e92331c3a287750a3628d467885b906da183c2d0820d1b1300b459a436d8ab2154c1a6836d0642355c21882bb0586095c2f64cf199a630425bdc37d1ae528d66698b7e877b14246d781f309e20b64652870719521d2c4be87450eea1d040c583bd1b6a29bc0968a35028a34dc2dc8a2d005a2e3a1dec50909e2)))) (q (q (ReplayFast.packedGroup 6 0x966168804712e108ee1688045008e191426f84cf057e244c513802d070606b435c883d127106565548aaf008e2aac5588013032a045c26f804509aa34bc26782d1059a0b1c15f855d113a0bb41c1823b06660f7a11dc6450c8619044eb89d50af2254a0cac04709e505f622083b6802729ec0ca8aaf02fa004c29d83930a820dda0cac17d0726096416e8045008e191432186410c7e137c26a8a0713d623ac11d81950b2a16bc17489c110ce105c2e387810dfe0c741a289d6863b0e4417c41958c8219140be839313d6190c503801304b2065418e84e91566165c4fc8c9110ce2aa218ec6410c8619145038013008e13cc55985190b2e0ba44fc431b808a011c26f84d5068905f61c9825914f606545578045008e191432184df09aa0d141bb831b09e614640be8015063a17d44ea89c705d2273c2cb8af30bde13f457a431d8c8a190c31f84db09aa16bc4a082e907b227a44f0857715610c6e5578a7b06360e4c1bb817d8a3e147426f804509aa011c1a2817d0a760c7218dc4570c7e19042f2843106ee0e4c53d831b0beb148c68d431b85b20c6a22bc0150726096455784570a5314a455a445789d22aa426a8045099e250422b863f0c8616bc00a8a970c8a279c17488e889fb18fc32085e508620b64169c2d319490c6e65a831a87272abc02280470c8a190426f84d5068a13f40be83930a72275a27ec4df09aa2abc1bb835914f6136c26782d1059a0b1c15f83330dee0f7e0168a2c87272abc53d84df008a135402383450726065416882cd058e0afc69c84df008a135402383450c8a0b44163818102de244a1dec77d0e690e4e29c876a86ef011454f4259808a2a7c0ca8a7b155e096441e835314ce05bc68c4259832a0b1c16880470302011426f84cf06fe29ec55784d504b2245c4d98523068a1ae212cca7b0a822aba0e6c749198e07720cac0471556011454f84eb155e2aa427880450c8a190c32084d5099e15740ca8ab1113a096450385b9156625040e68aa7156a115c21f8a0084b313c455886410c7e148c2f78ab50bca10c447341cd808a25041bb41958aba137c02284d51a5e13ac27886450c86136c0ca89d511be13f44da830b1562191432189d509b613542dc81cd07b2250455941cd8c8a190c4ea85771395065632286430c82275c47084f913b505c616c84e4808b05c40228897155d011654e81710c8a18fc0228553155d011602281cd04b2342c32285f505b618fc3a28cad032a0ef42a842598c8618fc56c4195955e05c62fa8195008e05c4278802f144d05c612c83df07260b6c2ae817111c613d4022804709e619043218645140e136c26a83d913e62ac4547857b03ee25920b8c17104b20e4c2ae80150a53184455943df82e209641c9855d002a18440ca85ef07be2bcc278816f14e50f7e2ae80150bae14a21c9c171032a09641c984e909d60f7c2f7816f14e10f7e0b880130c222acc1c984eb05b6065412c88e30e161e521c9c17105b609641ef85750726184456f88e30e162a4a1efc19504b22b74278882c832b09640ca83df02fa011c26f84d5110506560ca85f5808a2a9a294c63f0c8616bc1ed83dc832b05c4294843105b618fc3218195127a16ba294c5d5008e190416882c7057e00bc12e81851092241a0cac1710baa0964022804705a20b1c15f819507be17d4294802f04ba061422189068a53175426a84cf08b50f7e00a851d002506560ca8611002617bc1ef84e915610f7e00a855d1551065656a82db03290e4e00a80130aba24c20cac743146a1d5c56f852909d217bc57941718c8218fc0b885e5156905c61c9843104b201145538ab305b63294654874919ca1a3c1dc8163076e058406980d107be065c0ca847102e205cc074869f1a2201321c9c431008a190c31f85af07b60e4c56b83dd85b6231a1c9c70b19bd096602386430c7e0964576807514fe2b64023804504b22bb431f86410bca011c5678ae715da01d453f843105b6133c15f874919ca0ee41ed867f05e20e4c1b9859d01da33244768a948727004c00a843105b6011c5088635194a1d243468ce507720edc1ed83dd07be11bc178832302fa0e4c37880d112de19f212cc047008a096456746198c221b6a12cc2db0c7e135426782c7057e1754221845b04ba26a4487853b1955018e30c8062808b234c02382d1058e0afc0228ced04ba096401881ad0d0a00bc42d468591ae1a1212cc02f11a60afc02282c704ba33b402386450c82137c26a82d10696061401881ad11ee2b8c484890d0a3a2412022c8d3008e191426f84d5099e0b4416382bf14ee0fec4668259006200bc19283291a9e03b404a8d5d01be011454882c7057e09643228641131226b44d18a978bae2ad2548c875120e033c4514989858e0afc12c80470c822aac290851f131129ee0238aaa94ef0ca41e14a6580221992466c3fb11a60b1c15f88cd044609740f448cd8c8a137c0e680311a9d227644e83531539227629b831709be133c1bf855d09ea011c2ba86450c8619044f589e90af2256c466889d022e13ca52ac5f70de5250e02382d1058e062c48b8181030a36dc016894285c3165c17043778c8218fc26a84cf06ed289e6bb816f02e6289a518c3530ed128760a3802891cf0b640ff84e519f232f40af832111ce20f455749779ada14a2473c6450c7e057c4738320927f) (q (ReplayFast.packedGroup 6 0xa9615382a5055210f421980f901de03ec27082cf08360ef439e84f50f061dbc6ab85c50bde157c46080cf11210b862ea84d1057a0b3431885370c5e165426b82c50c1603fc27082cf01fa0b846ab884f134e218c4d289a3047a106c0e1839b0a2635e406045138f0a1dc42e285ef0abd0b862ea84d1057a0b3431785950c62135c162860b09ea0b821dec63b047a106c1de85c685c314dc07f80f901de03ec07e88bf109e269c4478863134a18e423b823d0836171c3c08783141e24344d18549131a127c1c7873c859b135c16285d50c1603fc07c80fb09c20b3c07e86690c6e270c45f884f134e223c43184a108ee196c17081bb038606fc0da890713462364166897b1aae144c28a854d134a25fc4c6841b00220e6402d8b7a85c303ec44784d7058a175430589a708ee09b407c88bf09420a3c07e886301fe213c31b80ef09c20b3c4e282b512ce1eb43c2861f0b2a271c4d18d5709ea0b844d2851112fe0e6420c86f285c303ec44784d7058a175430589a708ee03e445f84a101fa218c07f884f0fea18dc07785970836267c39e85c907320e3c2f7897f05c226341748ab6938f03bc4b3877101fa218c07f884f09ba0b2c1cd890d0de613d420d85d11349271607c88bf09420a3c07e886301fe213c31b84dd059603bc11c822f047a08d446c896b134a252c35089a30736271c2e889b50b2a16ac4cb861f133e10244e249c789ea145c2b0897f0ede106439e46a189c20b3c2898d568cb7135c16285d50c1603e407d86691386223c4d3826d117e128414780ff109e18dc27082cf0a6e15bc4d1853b03860e6c16680fd10c603fc42780f9117e03bc16782bd035206b402b86a112d604a446c800f04720214331865a8d4308bc35080e8938703e407d85d705a30b4446249c18326335246fc8df05a504360b6810c913b262444e49b58496162c2e941cf839e02624d9c22b0e7d2626177839f05e1018e031816292ef244c2218d3a92e318042f549658e1a0c824b0c4b50c5d088612a822103d1255e1db8d090bb5254e652875f1aa5250e16d8ce0928318842a8402781fe03f4013493d87b602d249cc4e109ae139c1a549318bde25da497c0c113161bb2496c26d0bf5245e6ce81e080df0e8c037423f848e08fc097409b88f2128c04d491388860ee20c3c30705d9060e0c182c3030d243e0148025083e0eb4169490d83860e6c2b0490580b20a2c07448f9872a11b439a48f78482071c094815891d708f42e248e985b230ca472c8e503d2239e14a80ed11c70fdc47148e5853602c407688e389520f0a470c443076d237e212841d05dd05e60bc817b04c115ce2b98d9f1aad235e17682f1083e0c52469c1cb0c861dac17648cd88421732463c229026115b61d0856c8d1300943448a1c913b0c541774897854612d4076488388fa182a433caad014501be0e4806f01291ae615086b890b712c414e862e90ab15442ac81cb1aad212617682f10637128c18d483d8c061792416c4af053d1e5632f85fa8ed70eac2b847538856174a39fc1a502611c2e0fd8d8a8def100c05b46f58b6216dc21085d28dd712c431846b9896233c2126c24d01651a7e1fa83c28d2711541e1414d829a04b218dc41f06351a2e12284ed0ba51a1622285dc832b03e407e81948cff03ec07e8d208c8b13c41ec4643874215340e585708c830eac2b6463f8c4216ba31ac5530ab228f409645f5888a0c822cdc2d91981151e64b8cad05ca166c0924529848a139c2e945198b5636420dec51f037913f621085d089c70ff41df44df849e1bd226dc2370af217120dec1bd0abd1356256829d0b5a18ba267c27f0a66182a050c1390a0a028409244579aae0f7e274860c8727100c1784391895e26e21bbc42f0ba50d2622a83c084ef15942aa4013802609da1a2c01313850c760098d748637004c34542d580263562169c01309c5098600982d484bf097c15b826085a3033c44a42cd925a24bc2eb8928858f051c09742bf82e6057a135c4a1051e359212cc4a1051e1bca11dc1730e7d026e1dd84588113022401340758a3a147c47c4015802a2582022c1390245004e0228a9f0c7e19140098551069a154c0c58547156a18fc32280130aa20d342a9818b008f111435840158a3e23f2009c23b0026136c00a850f09be0c540a38045008e01d453c84fd1501011e02280150636004c11d81150c7e190c26d84df0a1e0c2c13582e90b5e0c540108259008e1bac1a4809a84d7096411d801309b6005428784df062a051c16882bf035200841858117022a0c6c02280470c8218fc16382f104d625140f282570bce1a14375426b84b2011401942598476004c26d80150a1e137c18a80230616045c278804509aa133c0168383014e35cc1ec423b802a004c28784df09b60c2c0238045002604cc00a82f30a1e2abc11d8ac3158229a4472816f14121d4a11dc2d90c7e190411d85e508620b4c557423b92ae133c02282bf058e097400980150a1e011c16884f30636137c11d802d070606b4342826b158908ee16382d1008e060434985290dd5026e023809b1595065611180b2802b011454f801509d629ec16682c705a20afc6b38d38802b011c5558aaf1552157400982d1059a065427884df008a1354023834504b2056c32284cf058e0afc00a823b066634e4516816f005a0e0c0d6894310a9) (ReplayFast.packedGroup 6 0x272c33481890b8e0b8409f85d10ba626d42d58583114e22cc1688267046a0a243a8413f8312171c07c88c1059a03fc41982cf057a13d428b889f001e08e4043867910d21acc3b7813f0ac2047429b853b03522292170c0f901fe20cc07d886f09c2135c01a803b069622da0c4c4e1059e0622166c0f901fe20cc27082cf07360e6446088b5031314446ab4121818a03e407d802710de11ac07f8833055203bc27082cf0e7a1bc4263879d1a221c9c6bc81211182355c3508511113e22d411c85f08243031407c80fb004e21bc23582a509ba0b2c16284d7024215d430685d305a201ee33e851f114603e407d886f04da062401a807a83130b1416784eb0311048607c80fb10de0b1426b892d118a18342c183d11175009e26b82c5004e182c16685ec804f0ef407f80fb018a033c41482e111220e6c0e180f9059a19a431b8121092a0aa415280ef05a217a42348aeb15de157457080270c3e08f420d86f30e7a17dc3c185c8804f03fc07d8829004e2894008800f110a145c43943bd81fe03ec06280cf10520b84448839b038603e416686690c6e048424a82a9054a137416580ef058a135c29b861d0f521eac507856109ea17b430582d108d21cf420d861f0ba615d43d2896f0f5603bc07d84690bf61cf4133841510fe162c44542e181f203ec16686690c6e048407f80c5019e20a424a82a9054a138416780fd0ade355c29b84f507be187416885e90f4e1eac3d6846915d61df41de861f0d4214441708872877b03fc07d882901de08f420d85c90e7a17dc1c78967111206d42a68878859b048407f80fb018a033c4148495054a137416580f901de138416782cd112215bc6ab865b0a920f7c43c888900ee119416881b500b20e3c5288a5d0c7218842748a5b0b9e295c30f85bb0b7a2952166c0c501f203f416683bd0dda187a1dec0ff01f6033c4148879073618f424a82a901de106c23286ef0d3a2412166c121018a033c26882bd059a18cc2ca87810c3e119406282a9083608f407f80fb019e20a41cd81c30c7a048424a80ef058a135c16783bd0de61cf427c878310e617142ba860d05a235a4133891f10fd1e0607c80fd0ddb21744e580b8859b03fc07d80cf10520e6c31e8495055203bc29b854f1112016c23282cd0c3e272c446840f0b690b3620d82cc88cb03ec16284d708d2119444a888b0867163430642cd81fe03ec414839b038618f426e80ef09c21cf437784c70ede1c64333856106c2021427a84f705ba002c1898884824303fc07d80c5019e20a43dd82a9054a03e4153828f01c60a2c143866910f2220432d885d1122187c1cd8049001e003432c88730d5e10cc09481210f022a1c31082cc818b03e407d88bf0f2a268c062828f051619a432d8928818b03ec44780f9117e13841678795134615bc6ab83df134e09b423b853701fa218c06289a5083608f437680ff109e0a94077892f0cd2128430e87ab0f5a1cf44b3838f036a26342a68928925f1384167856f01fe213c07c88bf01de196c2a48929131a06d424f838f0de51e5607e8863018a269420d823d0dda03ec44780ff109e03e445f80ef058a135c16781c30736039c4d3860d0f2a0554132826901ae252c4838665001e247c46c479581fa218c07f884f01f222fc071828b050e0124494896b09d2002c00788f711b105560e1892e81cf070c20d823d04da0554073892e84d734c4060415588ee0e6c0aa40c58dda03f443180fb111e03fc42780f9117e0a9426e82cb01de0b1426b899f018a08e4117823511b225ac4a586a110ba268c334839b09421e5430685cf09be269c2ca897f08ee1064135479581fa218c07d888f01de15d42c58585132e269c23884150f291bb616284e109ae0b3c31e86391346115c4d340c593c2267c4e780fd10c603ec44780ff109e0a9426e82cb01de0b1426b82cf056a355437688691a62275c4b786b312fe276c46c800f018a265c4ea860d0ba6269c27a851108ee19f40a089a302020e6c28f8087120e00d40c449db93c2267c4e782a513b5278607c88bf01f60a3c143866910ba25aa4cfc0fb111e0b1426b826504da252c4cf89a693b703f443180fb111e03fc42784dd01de0ad46aa8d3112de275c4bf84df13aa265c20a80c093af34c420c85f093ab15d42c189a708ee17ea4e7c0ff109e06fc0e188d90d42268a4e5c4dd0596169c2e889c789d2173a4e2c85d0cd1267e2c2860c90bb137416585a90ba213a46c842cd89a20af41664781859e0af40d4443382520b2c16284d7059e183427484328cb71384167854b0add17c600880c2887b002c189443389e2055a1efc4d7058a0f7a013c0ff01fa009c28b802485c300ac0078a24859b17ac31742a589a20af42ea82cd0c5e0a942d485a701f203f405c42a5859a0b842ea84d1057a18bc2ca863101fe03ec30f82a50866144c067882907360e3c4488549111110ce154841b047a135c16285d50c160b4431c843d086603fc07780fb09c20b3c1de873d09ea1e0c6ab85c50be21bcc2e380cf1052070c44845c781fe03e441981c311810a9626b82c50baa182c16882a909a20af431885370c5e16542e382a48c3f03e407d88c3019e224a168c0f901f60b422e3c0ff01f6144c067828b105221e41cd854b1121144e07f80f910660e6c1c788c10a9222e2154c0f901f603f442e80cf10bd))) (q (ReplayFast.packedGroup 6 0x10e4248848f117222f42738121118206a431982670b5a13bc0ab803101e604c20d4c0f901fe20cc11e841b09ba138429b82e1027e1dbc3b889d7030210f445a412189c20b3c2a48570817f0124013851b09ba0b2c07f80f901de03ec07e80bf019e11ac419885f118608e409084df0ba61c0445a84f50352230420c863d137a1dbc4eb873d045e124c4e282888473012405f80cf01f2009c44f84ed009202fc07e80f9019e217c07f8833001e06fc46180270a36137416585d3035208e40438035007624e445b423981f203fc41982cb09ba174c0d484f501fa217c00781bf047219e4434898b0ede158c4608511054a22d20d4c39b0732230428888b4817f0124013851b09ba0b2c07f80fb0c3e048413285d303520aa441480bf05560e6c1cc88910a222212155c0ff01f620a4439800f037e0aac04240bf81fe03ec4148873001e08e407c886f059613742e984f50a36015c02d8889056222444de876f1a6202fa158c4d109c214442b28385055b100c17742ab81fe03ec4148873001e06fc11c82cb09ba174c27a867910d2262c3b785631122144444282a58832030a0d4c0490c3e0b2c26e81210ba613d4013851b0352137c07f80fb055220a44488885073626f420c80110ede1b9c17f426589ba0b2c09085ce8353137416580fb11260484380404981f60124447415581ca01ea079c2cf057a153c0d640e38cd2152431840d7825206a2060c5ed0c11012601384ed01fa218c15289a5083618ec07980d701fe213c07c88bf01de03044d181c307360554071828b050e012449482890016003c00888d912fe143c47b40c181f222fc01380fb09c20b3c060828f051619a449480e78a96139c2b840c181fa218c15289a5083618ec07980c101ae03fc42780270a3603bc07d84e1059e0aac27a857104ca259c073879f120e00e451d80550a5a269c23b85fe84cb03f443182a5134a106c31d80c101ae03fc42780f9117e009c28d80ef01f606ec0da890712520994298854b134e260c33484770bfe0e54250865e855718ec28d87590b92269c3c2852f12ce06ec48342a581e6030406b80ff109e03f443180270a36137416580ef13c2048450a85d309ea0dfc4d187010a222364015800f143d03ce06080d701fe213c07e886301f222fc013851b01de03ec158822f047a08d414489a51296217433484a1054a16142c589a7132e11dc20a85ff01e61e7401c803b0e7a241c4c1839b0a62268a152c0fd10c608f44d2822f0512009c26e8528818303f4431802709ba15d4060822f047a0a2429489a4818303fc42782a5120e06ec06b80fd10c603bc06084c3097a106c25b89a50d32278415a40c181fe213c1528907007206ec07e886309ba1384355897f018212fc332800b001e34cc46c40c181fe213c07e8863054a241c06084b6854b15d406b80ff109e03f4431802709ba0b2c13289a708ee039c15781bf038623644d187010a6226944c1841b00760134060c69513160302073c265134e11dc07f884f01f222fc013851b09a2138407389a30a62260c1ca803b054a198c3898083066e015c02c805b062e24a44c6854d07050a9607f884f004e09944d380e7134614c44c180d70d2e0362073c4770c72035c07f884f01fa218c07c88bf004e146c26e82cb01de03ec073839b134a174c4f084f5137a1dbc3b88a0f10d2259c152822f11b20a2426f885d12fe19a420c84a10e6d099606b80ff109e009c29785331346260c01d847504ca1a5c026426581fe213c1cd81c3004e146c26884e10cc61c4c5078861066e157c02b8359062e14dc1c1898c81af009c15582ad04d2035c132826d120e252c4d3852f13460ef407f884f073603f443180270a361374043866510d2105420d876f132e26942b184f513690ef6483894b01fe213c07e886305960b3c005800f0022236438a897e86ff070c1cd8660859b0e6c3b089bc854b003c11c808701ae259a144c0f901f625ac45980cf1101075e2b2855283130fe41e1413f8386157a090c4ed004d031630885a480f7234439a4027818a0a9407f80f901de03ec16284e109ae0b3c154802710de20cc0c481210c3e08f403d84b907360e3c46088b90ade04fc2a684570a6e19a445282d1051a06d413681d680f703e407f80271066031415480fb10de048430f823d0836062423580ef00f619a42498289098d01ee0c480c50552048430f841b01f203ec013886f08d603bc03d84c7047a03fc41982898f820604006c00d11e506066bc80c280f70314090861f01f203ec013886f08d60aa415282c509ae0b3c247843b0872124445e88b9027e230403d828905c20b343058aeb15c20b4428f84f91146227c08a8180859b188416642e181f20ba41b888b509ee2afa166c4dd09a20b1426b84050bd610cc1e04289883603e426882c509ae0af431986310b2a17ac30685750b1a23ac42288ba84cf1344270837f07f22aea03dc02701f2031424888b9027e134416284d7057a01ec31884e90c1a17aa03dc4f5004e03e446080c501f621bc23580ff10660a9429b83df121a0b443b787670d3225bc03d413f89c20b3c2a4856e8243062407c8027018a03ec166813f0242123c24988bd139619a20c4c0f9004e0b1427084d7059e18f431c88c108ae231209fc0f9004e03ec43780c5055213741658415081e106445d88bd116a) (q (ReplayFast.packedGroup 6 0x2a233cc20d1a2519d60c9812309f61512339c4ad06ed15961f08618809b1594026466987c20d4c33a41b186a606c2333c44318e9199636381768cc3074c04b465f895a18aa32dc6110d890a8e15186328c3f08342af461d832e058a305c1350619182639683e48bef18cc2f245bb895a18c20b4c6af086205a221ec16f13290df61be8993087a16ec28a82ec8be3172c2d745c7888a330a2e2c37d030d004e11f80128b7b0a5c31945bb86fa06942aa45ad880624ea2c7c4030b65153e150854f0dd5162e67b8cfc86f73414293436b86f60dac16944b7896e07822c2c3590b35160e22087250e1a2862235c65908d515c62c785e684ff09fc2f3456f876204f22b2c6cd0d2d10f649d837d034a1cfc4c98565087a25122b2c93b06fa069439f8993128a00841764563860e284a2b0c299034d157e0c8864c8a930d5411c89648a8f09142e9454381e21cf2299c35519661db2297c3db0ed914a662384ef177114660b7851382c21b4c66645118dfe1caa282cb2909de2d3a27ccc5709e22eea27bc4ed169d138662984ed18ad137e1a6854289bb2d342748b52899f18842f644c3834a18d225fc4430e8d07460e88d56897b0b5c27244b99436049225bc0d30d221b5224ac67305c5124e16b81fe88eb1b0c0b0446b8d8632e2233c18b017d119616b865888c318bc31a445f99b60ee221ec1d30879115e0a38992887b04b4098824102b510ee16b88f284d311041344439894a2a0a219c4411442330a20ac0e70a050f7e10082790149092e12585d2877b0354068439182de27f212cc0f104b10cf62f785da854b0cf415240c9818e0324057812f0262071c0ad424d8432093409743838c4217921bfc0fd01f6028a1bbc2a10c610d8623e860686831a9c36a810f02661e440ee43398f0e043a19bc22503c90c7e18182ec8627064c48842eb87a60baa132c3e104c90c16001872512d10bfe1df847911bd0bae1f383be85c30dc417842d1860a141c16984a70aa10b361f583d3077d0b2e1f583be85630c1c17742ab88820c7a154c2030c1e16da152c34105a50a2621182ea84d31bf41db42598c6e0962133c1470d11099616d8acc847b03dc47c40e78386039a086c009021908e616b8002808700140214049852e0122117c2a312c106fe16b88e8836b10ac26f41a984a20dda0c0c4210a3104fe24384ce8243122c35141138a8e1412079c3a3012903be241860a81cf0e6c0418877027d038e23084c908bd03060638915072202ca05fc22b0261021611381e480f707140d340498bc6009e2538630801b009c27680bf00920aa411e841b0c76009c07f80ef01f601ec24a80cf1052030444881c30736038c43a800d010a11a423382d10a66221a006c0fb009201ec06780ff10521eec00682a881c703fc07d804900f6033c41482a901ce003c071887281cf012403d80cf01f603fc41480c111220e6c0e187bb017e0aa411e841b01861a1c3318087006e23ca071c0fb01fe20a400880e30a1e2212071c0ff01f620a426e84e10016004418a8884818303fc07d804900f6033c4148495017e0aa411e841b0c76009c28d84d101f203bc15e80f301c621cc06084c70e6e1cf46bc87130f3a044c43a81bb0242221c29680e705a235a42ea85d70de619a414586310a9621e2089c0f301fe03ec41482a9047a106c28d82cb059e14bc168873310fe044c061800b0022056c28a8884824303fc07d8829007a0ce2073c0f30a3603ec298852d1ad217f416840c1809201ec06780fb01c621cc07f8829017e0aa411e863b004e03e41ca838f0732221c44488850a62145443a8121037619a4147822f0181038e0138049019e03cc07f80fb1052125405f82a9047a106c31d84d101f203bc15e80e7072a0e3c44388890a5a0b440c085d50bae038a0c0c0cf01f603fc41480ef0552125407980e7072a221c29682d10a6235a4007851b0bfa0556468879881e703ec234846705a214b444340e7801e06fc042c155098e199c04240c181fe03ec414851b01de12fc1ca88870a6214b46b482d112ce1e7c2fe407b817e0124154823d0836009c07f80f901f620cc437846b00f6227c00780e701820e541cd88b7118214c4451826900722732073c0f900f6227c07f8833017e012401384d1057a039c1ca839b0a2622dc46086310a5a17aa073c2a901f203fc419800f01f621bc235823d083618ec28d80ef03021dc426384911172039c46084e70241039e27c89bc80f703e407f8833004e1384167807b0b8e06ec0da88a3114a14c445b839501ce030203dc04901f203ec437846b01fe20cc05f82a9047a106c31d80270a3603bc0798669092601ec45a81a9045e03041ca839b071e22dc46088b90a6214b432188a305a2229413485fd051a25f2060c04901f203ec334822f092621bc23580bf0552106c31d80270a3603bc16284d70e7a1e7433e80c105a108be16284d70baa18244e141a981f203fc41980ef09ea1454117407b80220e6403d40f3809203e407d886f08d602fc154823d083618ec01380f309ce06a2117c2cd118106a607c80ff1066137407784e1059e06a44608571024214dc289854b11721bbc26388a50e3235e40c0805d06c217c400582dd062622d20d4c2cb01de0b3c1cd84c70302002c277815a81e703e402482a9017e009c28d84d105960b3c15e84b90876) (ReplayFast.packedGroup 6 0x27443286dd0f321adc2ff46dd84e609e44a6823711a102061398279129a0a044d68721068e268c0ca827d1212098c39585c90ef61e6436e80808ef709cc14089ad08d209e44a68263041e1ade2fd851b0f01172611b877b0b9213d416082c30202040c46d815b00461adc432472b88d225bc39385fb0bae26bc25689a107660f2a390c195074a122413e827312120a044d68279129a098c1678407085a10ac212841f10ca26ac4cc89a1046a11bc2c380810202040c46d86b712de1c9c2fd83cf0baa0ec41d986e188b6268a35bc2c105861dec34185c9018613d4005815a8b0f09ac370434784e60c6c4d087a9032a122414089ad0c7209f44848279129a098c24684cb094e12a425289af1182263c078828f068e2664237874d0b0e26ac11888db046606e40818d3e84630e9411881b48b0f1ea41398281135a18e413e890904f2253413182370b2e136c3c187850e7a259c1c781b910a2236c010840c868f0d1c276872a881f10942078587068d103e24482c1084a0e94167858707b21a7c2e74195874a12241398281135a09e44a682c10aea15e42be89ab1332109c2e78347059e1a7c1ec415584e6236c005827d12120a044d68279129a098c19681950a6a0504432838709820e244c7811b02aa15e42be89ab1332109c24282d305aa17a44d789a30bae2f820aac473046605542ff414184e609e44a6826304fa24244c28281135a148c0ca8865046a002c239853505821eac42883ad0042046c46d81b9020605042ba8720828308d407a800b0c722f7c2bc857d1356266421385d30b9e121416784f5091a05041ec86b707ea1cf420789a08f57148c23981bb007a021c33b896f1a8e17fc39981770aea26ac1cac103036a236a0cac00b0046007c46d88510372040c1ca81948f5309cc3d44195807a06523c0c2730bae26bc13e890908d218e424684ad096a12c44d088c1131e1e043a687a98812103c3cac9990f2302744324781899a12241a5474d81e200d402888510376016c1c789d88e5712241d2871d81b60d2a1a3c489074a0b3c1ec80db089e0d1a38ac26f05260982358c43f19751ab61d187508d4b17746c281628d2f2c1c60582f7180919fe389879a8ccb0c04167436986d20b3a02fc135000e017a32ec16d001236b232bc39508e6020c2fe896f0ced0a6e14d80ec8ca308dc39985790e29169620786f0863b35cc1fd831d08730efc21c83c28a2719440b0450d887e166a26bc19100c50b9e0918cef05cd004e1cf83ab12810036006801289a3003439543b5801a1a5a1c2c00d07090dae006836a854b003415242d1801a0b421bfc00d109105e60068178868b0034487431b801a0c6a18ec00d06890bfe006831c85a700346b842cf801a0b4a130c00d04c10b1600682f1094a262417f424f845604bc2d9850d049e161c21385d2857b0f6c46a41cf844e07a2029c053039d0656332808682ff0b6c479404180820342086c16d0d4a04320b4c34d03161ac207ec19710d503e60b6851280bf0b5c02ec657024500361da805d001a03e407e80b303c60dfa02ec4d10062290c02e83b500be134422a82bd058a09740f480ff84061ea207dcd270d59017e02f83b500ba06542688455057a0b1412e82cf034e28fc3c880ff01f2249c45e80591099017e07c80fd1279017607c80fd127a03e407e8781076a1eac268802f059e0ed4162805d0cfe05fa02ec3b5059e0af40ca81a709a2017c51f8a2906520c9c02e405f82d20ed416782bd032a069c2688431064e0ca402f8a4d07721c7464b87750b4a183c09381930ab2294a02fc05d0cba28ca02ec0ff01f203ec02f874d00ba23c401c887a80bb016402e88c882d30ed40ca8ad3150a296c0b48d1289a3134426b879508b1197632e8d128f8333e467e47a98f5233f23c0c20301650ed65458781076a1e5607c80fb01fa1e523c0c1db0f011eb6003813519610ed655180fb01fa02941bf83c503d603e407e80b3016a080c1ed83b480d304cc17980688f5703e407e87aa8f4f0644680479181f603f43c8405f81fe03e43d387ad0f820104417805f10711f0607f80f901f6209c02f88248f5b03e407d803d00b600ec43647a78f5a00ec3d347ad81fe03ec41d804110551eae11380b2814316e405047a99932344a3d3c0f901f621f402c88708ee71dcc0af47a586aa0b8a3cac0b50f230eec05247878322048a3c0c2c5057a095c006477d852e097205cc42901711dc611287608edb174427e8767884e0efa3b0c12f038e04c23acc42104951d460e980988e57107424182d28e4b00bc22e429b853602da333c7250cce31c2392c441088a31f2390c5ff0f321b740f747159a961722380c2db0cb11bfe3ba8c97195a0f841068cf51b411bf610b81f103c91bb60d188c686f70dec0af46eb8146029c24280de8123088c097402b8122054c184802a8da71b4c2208443189d1b4e62d844518851b365ee844508862f521c2c8df070915361d0854d149d1b1e0fb80848d67085c0f246ab844e16da04fc4e307fa089c042809f017114c6298897a8d471d7444d46a18916037a34ec0c701691a661bc8a7c8aff0bdc2bf469788f2107425182d28d2b0b6466744bf85b612fa344c49f13a1191e16d8720836f18e40db4289885a0a22138c27104ad180630085e486af191c1ab468782da265233ec0d503d6))))) (q (q (q (ReplayFast.packedGroup 6 0x26b44cc820f0f321ca44c0857d08de10441e84051806a01444c285230b8619fc107403781b609cc13e890900da06cc49582af056600dc0088851001e260414089ad0c720b0c15b809d00de21944c7838b010e019c460806b012a024c1d48195130a262c3714067856e09cc008885104fa242403681b3125601bc4c7808703720abc15382b3006e0a044d68279129a0b0c04189a1083a0204033809481031fdc1608263075202044c2879d0dca11cc29185ff0e6615d44d585cf030216544b68d010421020e15b82730022214413e890900da06cc495806f131e021c00789810716027443282af054e0acc01b8281135a18e413c894d0582098c16182df04d61e7404184d90752261423985230dde17fc399872d0aea26ac1f285950b9d020e04a809900ae002c074867b018501b624282730022214416182b70136123406d8087131e0e8c07982cf00da1074041409b81b600dc242827300222144007898104fa242414089ad04f2253404e8865013623040bb815481370b0c139801110a209e44a68281135a09f4484800f1302121401b809d10ca026c0328094813708d407a863904c60b0c1c383a90102026c4c2879d02aa11cc46084c71af20654049806b12560a14146896d020626ba0cac00b018505563ce80f10c72098c1618235056a0a3c143828b135e25b4495806f131e0e2c081809900160552081c2c104c6133426c83a9130a11cc29181030bfe26ac2ba85a90b9d05561c580f1078a18e413182c3012a055402b89a101860b7c340898b0e321cb439a835f07c611cc219417781e200dc139801110a20a044d68279129a0b0c69880810132002c04e8865046a030a040c639070e0ea4040873c82ab107416783b5095612b44d1898f135e11a41c58258813718e41c383a901021bca01bc273001e260420c8790802309cc13e8011121200dc04d41038c721cf43ce878304c60adc11b857909b61bcc2fd85950c26175431789ae81371fdc4794087891a125c24f8491134223044d18a750135020e4d0849b11810206239898480230044139800f13020e6413e890903760a044d68279129a098c06e8081133202744328419046a2992040c6770e4e25bc331839901ee18e4208846f0afa0f3c39b85fb076212342ea84370dc10046139827d12120a044d680db002202044c24011891209cc13c894d050226b408189ab0af2003c4c08417073209f448481bb010e0044432808301ee18e415b809d133211bc0aa8177091a35120bbc0cb059d055602b8154820709cc0078981073209f448481bb010e0044432808300ae03dc14089ad0c7209e44a682b7085e036c06e809d13321044237857d010226140818d4482ab13341ce80ed131e016c4604103891a0b3c076839d1182127c4c74081865a148c29a8b4e801f09f41398909050226b413c894d04c60adc040898508e6148c00784c1020613341cf83ad131e21440dd803d082626ac0bb867702aa020a0bbc96f1a8e17fc0bb85750729055602b805b01da23020a0c9c709f9040e139800f0f52268404084c10282101c14089ad04fa24244c285230a6a0b0c08184ab094612b44c789a3135e17a418c85d7191200bc04c8b75007a2142007c273050226b413e890901022614291847304f225340aa800f131e0e7c0818263085a10ac43289ab046a15e4399858712de17240f7410381ba0b3a007c15504e60a044d6827d121202044c2852308e614d431c8279129a0b04131838902820654118820f0bfe1ccc4cc85751356121421281b50ba60b3c46d84eb075a040c5808851001e1e42118c3890f361e74331873d092e127c24e8491134223044d789a3083e11fc1678897075a015c42881bb007a020a0cac273058603dc42883ad01b602620aac273050226b4040898508e609f429a863904f212340aa879d0462268425584af03290556265848d099a09cc14089ad04fa242404089850a4611cc29a863904f225341608263058617fc2fe87330aea26ac0da85d311b613ac0dc810314da0554119898f07121cdc3648177006a00f404c88508467132c26684c905a60b544d785d7134508c624689ad08e618e44b78231134612a425288c1131e03c41c486f0846326b431c84730f3a08c44d787930f4225bc265848d1212148c4a684310bd2175c57486f10712263c25988c1051e186c2ca859d0b2e25b44d58cb70a2e13ac46d810317c108c6265848d099a132416984b5032b263c46083890a8502061398281135a18e413e890904f225341318489074a0654390848d09960d1c4d184690102103c4cc84c50e561a0c20d89a10766096c2eb89af05a612d44c788c101e21d343788231071e236c4288233081a002c00f80c310c9096e234825b0bf5106e262808104e60a044d68721068e268c234848d032a122431c827d121209e44a68263095612bc256898f118226bc078828f0e9a175c11885fb11b6106c3cf44c5810209cc14089ad0e420d1c4d18469099612340ca863904fa242413c894d0582098c26287a9134212bc25688c1135e0a3c2eb85fb0f261e7c3d0861b0b2a174428b88db083708cc0dc8966810309cc4d580810827104c20d8794810309cc13c894d13560a044d68721068e268c23483a50912020427a86510a361c72040c2730102266414089ad0e420d1c4d18469099606541318d2d0016) (q (ReplayFast.packedGroup 6 0x15e44ce401f814e04a42ba80510d72177c151859d009e0a84188854b034a14dc25385d5038e098413180cb018e0ad405d820b080a0dfc287801f02b604542c381bb0aee22bc4b1884301ce25520ddc8ab002a21044a8805b0375013e15083110a9606942f185df038e098435c8129077e0fac1a48231053a0bfc05980c70b02013c1d7826b01b602a2027c03301b6013c141459d8bbe178c4a745818a1e0c3a210c2b5041501462e78051084202da105c0b3041602ea22cc0a901ba116225ac63d0c7218ec50340b9883a02e2151c2a312b225742bb895e854712d415189e2896b15ec2be89ec854715e44f2429d896a0a8c0d2829e8213042466541b584aa07a40f3829d036a364a282c50b0ea513de16d82d9188509161eb8244848f091c2ce410b82de042a249cdb703ee2b944df81e6851f0a3c282442383d6160219ccd81059d0a3e1478b350672075407983d105b6108c018877f1691108e16d8b3103e22c921a0c423041d0ce65a5823101e50af611381a883e304dc3d340f381e60f441478b3481e72cc45a381d501e63364679849281e703cc0eacb4f09ce2d32079cb3104060a3c09b8b35168e079416b81eb1962001c079891515f103ce0f281e904de13d4080800715f20de406081f1018e12bc0798295006201cc032802904c22d2401282f303aa05c42aa8b50851f0a3c28284f70b861b5c666428f969e139c5a6850509ee0ce468186cf0dae1dd42498b4706820b6c5a5828f03720af45aa434189ee141419c8d9d1a050ce628284f703da2d3c2738b4d09da080c19c8b31026e08340878b550d4e06a42328b468673080c27b850506822d1c16b864903da0ce21a0c50509ee07b41a0865905b617261188b4a8053031c38d802903a601940ab82b901d9170e00081fe8b1f33e436b81dd03d6347457241a98dee06a42c745bd832201121efc2810d4109161e084ed09d2079c1ef824489ef13dc5a945ab82de336464c81608b530f8425e872312250c2e1ed830a84a30b3412845a783ee029c43381e686af05b41ab4593886a0492122c3bf03ca164c12285ab0ed9169604282270a290a4e149809b04ad10161768404848f090412381e48487090c12481e480bb064402e44f387ae13ca28ac6211a2a14542d845a384a607941098260842b07d413081f1042a07922cec15304c1165e2bd85a28b1304e441a437586ea0b3a2c3c5870b12246c2be89208b1315ec2bc891c8b0f240447f857711f915fe003800915ed15c62b88c2d088a30822b8c4410886309a2b6c6410ada0bb2169c2d905a515865e084ef18cd154e5db84ef1871150e3ae854482ab334c1068cd50d9e062c3ba8154883705cc20d453382c233e42c144c18a6213045be45318322065c5f9451788920b3a013c5cb0be216cc14e80268967100c1c9869d018e12cc14d41bb837600f432b45158b121d6227ec2d70afd0e5616b8394860b0b64182442585ae24da1efc27507bd01ae212806a854712d415141b78a7606da155c2d9055509a616c826885a30c0416843ad85b23312010c3ad0042198226dc1ff19f20bea074c0e90bed136625584ad0ab1039e02d80e6898f12ac2568550898b0e842ac44c183262e32252c41f075a0b3a24ec16f16590e2e24b838a81cf00f429080e68717102c16f838b093718243774491895a16f223dc47b09460b3a246c40d162a04dc5824473894a11341b182ce88d305cc021445b941a12f2024c227039e0ff402485b6886f18843be443388aa0caa216c3a70a6110ae30e81970d461af220dc2d9066628d220cc26102f2053c08d40d7838e0a6406b44179932338a209c19705f629846a9440f88b60caa206caff177a04e45d0440785ae2eda1f2c46d08221cdc38985c287bf178444143d184460f3a0c0c63f09da060468a43b586560ed417843cf83ca08fc0f4418189ce06043b3868a847f09bc69e8761047d07d60fa8252876324fc56d423f847e09821ccc455035d0e56272835b1ab50e3e2d9858903c90de606380b286d30de41b4435f83f207921a3c9410ab2072c2b040ff81fe079219bc40305c10c66000836c861710c429942d5834618d414e813085a70d644a942c589b2350a15ac4a9053d0ace07082af87b602ea153c6fd066e08943b881e90e2a04c2147c3f9037103d607a85a4803f0eb400f42858a122c5a13ec2b70586069a13cc3c1077e11241f482ce83c7078c6cb426b83a6024a12dc20d1b050966177869d016a032c18a4251818e00a401283ad0615093e06483df014d08d62aa80970aa1028610680a082e30d4c42b817084670ff412784e284630fec0dc422d927e1602108c3fd07f631ca107cab9014906e616283c2836b078c2b841b385b60014329419591ca027a0bbc2d9066624c20aac55905e2183c6cc414183aa090413041038c42154a079c071137103a612a85ed053a07a2061c02d01d9026e15b82c3035902666ae81c5056e06b204bc2a10c5d025615d862e810f075428a876a810710446a2401f8586007c04c802d012d020625480ec80db079c116406b8902019e1d282ce80a70ea40294051885e09442e740378b4e10840a0401180222f340b98b2a802305bc0b68b5a801f0a0413c827d04e625344d68909001e26040088851006e266402880670a36148c4c2848907520d2a033c27304f22534140800f006e) (ReplayFast.packedGroup 6 0x1f8c06787b881ef0fe41ec844d107900ee0ad80a1019200f420182db0692003462a8031170e065c62b851b18b203dc2ea800d05b20b6c27a85b90076173440187c3102612843f3846d11a60cd440d870f0a721cc4405844708e6206201ec0a107f600f20d3c5b90f8500f60d384ed0079069e16d80a1033f100c62c403d85b6315c62d80a102b6003462a819f0192165401e419f85b603dc1fd80a082bb097c3ec415b81420fec27b41558896360201ec65f0c2200ee27a85b90b9a208201cc03d007200ec3e6403d8f7a00f43db414587f21242050c0a102530b5c16d8c34822b128c255832a81430b5c0df803101422e0a088c7ed0f6200ec3dd40a1837e0b5c1fe8c3f022213342698115005e02845a3834d073e0e8c1b28c3b032e187435e867100c21c6c03c8b0e822b0b5c0df8111086211546208115069a0d942158c3a822b0b5c0178b47022a1b043c685dd0c1e184461d85670aa1045616b816102da13bc5db4111837e032408883f7008504460df80c901960cac255833881ef139c62840c987de0b6c16b83eb18690286017832b008610741a040678a120a3a010c2cf05fe0fdc1e1400d86e20034176833705e20ffc01083ab0142141c03340a186e20bc41f783ff05da0cdc01083ab059e139c19f832b076a11fc0644097891a1034050813b17dd025622189130db61c7c3078ca906861562033c855012a15ca027c1e903ca10dc12585b0808b07a413781e4806f01144bc804e804300341b885550aa2008404b4023804600dc1b8806705da13340068371075615542a882f107f2025a033c0670781032e227851680cf0dc42278449059e0f9c1784023801a0dc4011832b05da0b8420f84a3081e134c23f847900ce139c064c9c90629019e1b880230656003417084a3081e11e423f8431005e314c62d8b4b02e60584360878d067a315c05481eb03f2361c604402385c2019c196800d06e200c4176833707fe00bc1d28c53170e2d2c0b981610d861aec337875708d2008c589406786e20cfc17883ef00cd01ee021852b098d010e19f833b059d00de1b882ed05c20fcc1dd806b0655004e00988548047061c42a80970f11004e04b862f0aaa0aec6d4400f859e0d2c251832a801b0dc4018800f006e0cac229844d05da0b8420f82cf07560c042aa85510c4e177c006853512460dc401b803105da0cac226845305c2107c16783ab0aa2189c2aa800f060210cc009882d0bc6177c006853500f600bc181818b07b60bcc21881eb004613c4064804317da2c1400286468087010c3238005163a2c1c22f8daa81930dc459a8b3102aa23bc5b7402386e200c4176832b089a114c170841f059e0eac2a886270aaa00bc18185df001a14d40c5843307b610c40f580230c8e02e605c8009000a2bfa05ccb29000e2be203dc19f049a27dc13081fb03fa35ec127400d801a01ea050c135081901465bf819117c9013e09c85028087302462b8b1318b22fb40508c50806f00dc196800f06e200c417682f107de019c017837f074a014419f8489090e1794052824905da0bc405783ef062a17ac31384f503d609bc11f826104ae07dc692818b0085008e5f68b131776008c6294043809e010c05c81d516622be4011c135004502e60048ce90221010e0ae86c30cde2ca457f804316f1013e0278b2902e62efa027c16d02de075201bc00f06e200bc17682e106fe107c1d28051006e0b3c24489c8806f132434c84d9095a083c1a585690a5a17a41248714801f0dc401b82b705860b0402780a701520a24139828101ba003c176837f074a17a431282ce80cf0bb417883ff00cd003e1b8828900620cac22982ed05c20b3c1d580130aaa154405781a7001e04ba027c25305820b0c15b83710062291c01782ed05c2013c1ed805108660cac1da843108f20eac18183d90aaa15d427881a702b604bc10180b918122e942bf8646817333745dd843d09c100de01b8371148e00bc02782e107b60bb437583c500620144219832b076a11e41d580c700260f642aa80af09da13c40c581e50192032c16d80b9162e2fc45df8b4f01cf001c1ab40cb98122fb45c3861f18b102e62df815f00eb05cc0b78b2880a30bb452383a506fe01ac24083f3095a0d2c30083d8809f0dc42738d8f076a12041a5403786e202a401780df13761224195402382de33a40854021898e0b8200fc143028a098200ac9f50c2e277a007c051009e0a8418881a5056a0084028801f05420c442a585370bc6129c2ef81290baa071c13082630d7202cc05d820b006e0b74176837f0a1e008c06481010152045446b845901b60e1c18b800f00ea167405c85fb0bf211bc00a40b98f261e6c38c8a0f01ce23ec0de895a80eb22c445688311152228403a803d051d003e25a8263017208dc0f786d90dbe350438c8a0f019603dc00788c5118206f4451400f84c6039c0dd8287001e070c6aa41bb920625d40de897281ef20cc42580e7893e0d72065c0f101ee12ec1ae88368173214c461800f1322261c073890a80a30a8418881a5094e1ae4094847900a20ad405980bb0172082c065840505a213c4064401f85420c440d281290aea007c02882b5019711e405c83d880a30eec14e80ba803f04a42ba80510bc6177c065801e804304a425386b905420c440d2802105da1082065c0cb136215f44cd40cb8af6))) (q (ReplayFast.packedGroup 6 0x38434e405985b6008c16b8031170606441e88be8802f0b6c01182d700622e0c09f801700b206445f4405985ae0b6c0118c35006223944764017827e0b6c01182d7161e00c45c1818b000230140a48be9025a231c09981310406078436786d50cda1a440ad84310102034c05a8059017a005a0adc2db00460b5c5878053186a03240188b83005e0cac12f8b470d5a01e43d8414985b6008c0dd413f85ae0b6c01180311706062c06b819103f9032606486928107187c626405380a60b6416b8c33010604a616d81b91885020e03e805380a6020c19383c281ef138c61f408385b60c9402982d705e230d202dc53900b61f12029c32505b6020c01181bd02ea0b6c04180230292183c0e180f700a6156c09481c118b6184462c83ed027e11ec0ad81be8383052402985390a761f740e182db0106008c2ad812900760fcc1f382a5137e1fba029c2db0106008c0a481c300a614fc3e7842d1011014e0e18053065a0dea0bac083073a05d2041c1490c6e183c02981c301ee0b6c16b8a99188230d40e08c3b0c22185461f83f507d2082c1078387073a0e94094813f046e17bc2f9815b187a0eec2748c370aba1ff4041881082531f4c09487ce82b7175c0ad8816846f06fc40e420f85ae0b6c61a847b0671082e1d3842d08f60b3c3e884870bae1f520e0c2d700a6070c06b832d0382156c293837b0eb6062c0188cf9170632e40fec12d17d107060a4860f064a15420a4c149038207f416b82db186a03dc25684d50386082c1fe862e84170b5c3148297187e07a46028995041a1bb45f441fd85ae0b6c61a80f707fa197a0e0c4ad01ee13540e180d700760b6c011812f0b760ddc32f82b705760fb41fc82a518aa2fb40c281930f91052602981c301ee00ec16d82d70fae04fc4118149103e0e9c0e8842d004631042f784e91879052607b81c30fae04fc411805305b60b5c0a48c41186a17bc61e81af01ee070c3eb813f1046014c16b8149188217cc2f782db186a035c3e3832306360eec40787ff102a0e3427d841105f214441e5414983861f5c06b803b00620b6c011802f013204b426087ea80a700ec07b8c6b05b60b5c61c802318ce314c1fc8c690c22197c0e187d7085a207c06b87c707e60f9c1528053001607043ff82e90062203c04c814883830b5c27d81c1072e1dbc37382fc80a7070c16d803b05ae30e401180f718a60fe432f8c6b18ce31a430887d707e60f9c1528b4f162e014c3da807900622e2a0e1c1fd038605cc0fe80310076003c16d802301ee082c1fc83e70cbe0a9403a8b5716a22c945aa81970c2213c43f58b53013617bc4db882284170b6c0178b4a83fb0b5c01d8c3902e607be0178b46819f0b5c0c180110fa2033c3df41bf904614e4406415b8bae14e440341498a72056a0a2c51d0fa5050e0a18b6b02da2f6a0a1c173093904a607b85390a7a1f5c33987c881af01f407b803b05b6050c01181bd037e070c0f784030cbe316430881fd170e065c3f581c701ae06ac0948bbb029231442b9814483fb00c403e41ef87f6050a0e1c03b05b60fec62941bf81ee0b6c1fd8c5a837b0b6c1fd8c54828b157440f414385ae00ec61c807d037a00bc5a3817305ae04cc61c8145176e00bc5a38147161e050c0188b8304d601e43d889dd0f5d06f616b807d02662fa407d81bb85ae06440188b8281f703ec09141a7906a064c07d419f929230220bac3a505d9003e26484cd099612ac017800e82b714f43f54145800200f203ec07d09ed04a6000839081ef00e427b83fb019100f60b785128073032401e803b05b6008c01c80f707e60fe422a81159b2a12446b740f781920b6c0cf803105b62e1c08a859501ee0b6c064803907fe0fbc01782cf16960bb4064803d05b6129418183011626233403c87b2822b0b6c07b803d18ae00e406485b918a20ffc1f7866505d903de064803909560d8c1f782ce8073032422682db004600e42f285eb0806124201cc0c9005e00c422682db004600ec245848709060cac1a4834d18a631545c38b4b02e6065c17d84130d7a314433884eb00c2060c01c40c98192055409440c9819200f401d8d9502520b6416b8455186503a61de80a881930b6c16b8c3505b20b5c61980c90c1e00f401d83db08aa0d240178031083a225c16b80e901ee04042758553187a30fc5a38c3702e6167c504877681ef0b5c0c180110fa2033e06787cb155a1eda074c2d701d2060c00887be81d30b5c2758c3d187e30dc2e681a681930b6c16b83fd186902860118144807b00f41cc803d00fb0fec0df4043805a2e1201ec2db05ae00f427b800d186900f6094857500760b6c27b802f18a631545a584e918a21574278856d09f205d40c187d2807700f4276803a807b00f4050815b001a0324256804300fa0fe42198455069212441b184d10bd501f605084030142056c25682db001a31540188b87032e18cc24882a10fb100ee06480a102b600ec1ff8042807700f4050815b05b600c408a80e900760d24058829f01da2e1c2018131052a31645f681e90c3e302201dc15b014200c401e802f001a0b6c0748349007631545a58b87069e01f40cb80610ce21af430e40e982b6045401e80a101d210cc22a836309a21792074c0c90142056c01e80f7022a00c400682db18aa2e1c1ec8197089a180c242832b0bd203a41a6829300c6) (q (ReplayFast.packedGroup 6 0x13ca03dcc7f1b0201ec06c426384c632e215ac00d0462322a158c16d02c1006e0dd86fb037e1ce4668866b000e04ec17b8a23003605c408687a508290ab60d586c2854b0d4c0dd82a38b361bec52c428986a60a220e2c16d03890a861f08646853b358c25e4299801203fa14bcce50131042607e80ff19f204240b0429583561b52149c355050e0e52144c8cf1afa0eb2143cd7d0b3509160fc82448503062c037415d8502080c0ae42818262062c10742798df20c8213bc1610d6a0cf213ac3530a1909ce00380fe8247325c6568621024a048c101818b1a2a137c2ac426d83260d4c2a0426b894e0062131ccf901f9095e10f825c84a704dc07d424f86be080c2d5421b82de07120d4c403044e0e3a00ac403055a06a431f821b0a0900060008014849b00041d841f1800207c2084c00102110176000805c849700046584249800233fa073c00101cd090600089de847f000426d423d80021d1a11bc00113e908b6000878a844b000432e420f800221aa105c001193d07fe000836c83fb000423541d7800228da0e9c0010b15073600089528397000449a41c9800234d20e2c0010c9d070e000864a8383000432941bf80021d0a0dec001194906ee00084e4835b00043a241ab80021962001c0010005067e0008cd6802f0ff400b4175882e0c4a07bc403055a142c31f402981ee0de448a84af00510576000891682b700043d6409f800207fc3548135000e027c21a810e82af09dc42d81d682930ac40a2c3db195d04fe0008ca082530004667405980b20bba090c3db1229044609b80c2816702cc41680b681ff000447940fd800207fa046c08d02a6009207bc71b01ee329a07ac71b194e03d407bc1d30482055a07ac91506f20ffc01440ef88061bdc44e842f0b65030e000830c813f000430540499a46245434e80c70b4e0a4447180c2802f0f0c1df8049044e027c68a801681cb12a434e40d7878a000411640d580020732015c3eb00420854063802a81930004664405980b20bb2039c403072612cc039869c818b000449940b180020f844ef409b859e0da418f4037869a00da04cc0010e9101fe310863f084e006203ec19700df00046554061875a285c323405b894e16da02cc3e706d5014e258862a807705bc0b68b3e80730a6c05a4023800203f200bc8e31505000600b82d900020b5c1188c32803316bc2a385b6802f13dc000c00105ae0b6c61a803100020b6c00c80230072100c06b83db05b6316c5c38c55002e197c62c86110fd606ac097820301620a6406281ad0eee072c0e4875f103e1ed402d889a8073000416d801918b62e1c0118c5505e20d3401c803b0856316201dc03b0262153c2db403b802e0b6c1018225033d00e600082db00320bc41b7834d004606ac16d8c5b170e315400b807d085631643ec803b0d55006601c82f1069a016401c82db0046000400b8b8700320384031401985b62e1c5528aa118aa005c029806f01ca01fc0b186bd0ce21d740308545073602643ef87e1081200643ed4099835623b4149407f85b62e1c03780e5154a005c02982d70fe21fcc3f6816308121af41f186710e5e08f4030406f85b62e1c00b806280b300e402c832905e1016601780530072175416d802300020cac1b1836f070a118c241848500de026c02c8099038a01fa04cc1290a69016616d854d00b2314a037c01700a60b6416d87db0fd21f843f187b9091e111c13687310f2617f428d852300b225ec3e44001800201bc1fd8a7680fb005c0ae406f9ae6000202cc01700a6016404c807c80330b6c23683cc8003006400080c905ae01bc6208c39002e058c360878d0d861a4402982d7065610c401780d1067a2d1c06a8c3d02e602a40fc81eb1b0e3012067c279089e0f02037c06f0032033c16580ca819f00641e0406f869a006406482d706ca0d9c6208c3b170610ac07b403b852e18c200cc2d7000230e40648c41002e058c360878d003210c419e83d71879006616b8001187203246208019007601bc2f78c3d005e00c447384f1019d036619580bd86ca0dd2037c00105ae30e400b80530fd20cac017854d137e016201dc27501dd00663fa80170fb20b5c6208053065600bc2a7806f168e1fec08885d702421fe2000c2d70192310402980bd0fda00ec3f980170fb204fc0b186c10f1a1b0c34886bd0cda2a6c54c851b05b200041e983c3019610c41c380310d8a03442ed82b5093211dc13683350e2e1c4434e869b01ea1bc458780d90816006205ec2d7017a30f4064813f078a310400b81630d761cec36186910d7a325c01d825f078610c436280d301c200c45c188ed013e2fa461f8d1301fe1664211413f80760efa094c4e70c8502f601d8d8c80b3014c02c80bd0a3e148c40040bd80a62014290881c80fb1f6c3f4851d0fc9016602987d5028a1f3200bc0170a6e062c02c84c100fa04b406b81b9002e0b6c0cb8b8680fb005c16b819717050166018801703160b6402c80d7025a064c5f5401785b20b6c16b80171866310c03e81b880b30b6416b81291865005e16b801718760b6c62a8059017a04fc1b182eb019504fe00b818b098204b406b82f0817b0dcc6b94059802e01640188b8c80b3005c0c5853105b6315409680d70785005e0c582db05ae00c40118b83002e0164602802f168e06445f48db70262101c10186868103) (ReplayFast.packedGroup 6 0x4b41018133000106861a686a4831336dc0a385a080ff01fc1df41838c420d1a07bc98904b1033626580cc802b03dc00a410f89de124a085cd370b450086080802081eb0a340db40f181e216d2079c3590855022622281ca80b311041d6404180820582027c021177500a613081a10ad2040a010c1090052013c1268d890041013e0448029809e0a6400780f3026e005c02c8021023a09140168b5316aa08dc04f82f300522be2079c00f002e016401080f3053200b45b9850903a903ce016829916c9013e0278021016f0a64525409b805a2cda027c1090042013c04d824d1b11026e027808980b2302a027c04f01360084087817f009e022414c809b0042110409b81f9005a28bc5158b5103ea031c37581eb197606fc2cd81ad12860e246688351195a048c08583e51b422d5204dc059004210ec01681ec81130a64010800f0385013e07f800900b200846c4808901e600840bf808903ea016411380c7016e0d7c0d383f1009d022600780210012070c003817f00b20474044802d03da06245aa813701ea026c5a9415b805a054e0868b36811301640108c37187e2c3c09b8509018e043461c8b4709da022404d8c3c81e706a415e408b8882020a02cc00f0042054c07f824f000e002402c808b162213a458d8695160e056c0fa84e71632092c11086fd03b20982045c02101fe002400784f5005a2d240458b350d2a1372045c0ff0012003c0108153049e00b45a4805905ba056c0fa8b5109ce03cc0da81830a12091c5aa86fd0116098202cc17f005a2d1c183815500b1093e0048a4a82b70d4c151815a84970a1458e42158bca12442f541538212054a0bfc02d0171054e0bf8021001236240bf824b000e00240078021049e07e4129815309ce2c5c2b78b1d044208540ecc1a10ad6040a0a9c02d03ea139c0c18b4f0ade2d5437e822104c2054c045c08b034215ac0ec4253804a2c62127c0090385092e004800f0042070c125802d0ac602e2125c009043f00b45a341a7987605be0b781a6838700b45a44025818e087c10a81530116009208ac02d167103061ed82f3018104160c8810482270ff461f40c1994e368c48a408f8c4209fc177408d92e21244300408386a6166a034c3530ef100ae52f8c088043003c046802b010600840348b85000e0a2400381c3026a2e245c682f70226048c5c84069804200ac04f84e902290086041802b011a003c0478b8515f605541668021099a047403480290182239c14f839f171a13041a98924811f023c57d409b85e608da041c27300562bec015808d001e04740418b8302aa026c5c481b98982094a041c31d170500ae046802b03a6020c003800f04962c42041c1d300560234041811d012e07c2041c00f000e0c74587402b811a003c041808f00560d540dc42118c42131408141b9823a01a4060802901c20bcc2608494805702340158155049e031c1668021099a00e41fe861f187d020e015800f010600ac046800f1866187c10881b88183055408e82cd00d200a40108897073e0eac266829f0aad00ae015808d001e0bac0e98c0706aa023c0c880c108620f0c1ed8c0b026e0b9a175c02b011a2394007808f00d30b7408e869d06f209441ed8029040601a2125c0c1049610c437d852f078500ae046824f005507c60c880fa8057301404681f111ca00aa127cca307f6031c12784510535093e1fd869c81370bac0dc83f30135023e0aa82cd00660084184808f0e3500ae0aa80c7043e00ac34e408d84722e1c084823901fe001c57d823901fe0024007808c83f30d4c3cb815a811b2e145bf8b25148a11040468b89026e07e45c781bd1976166c4a180fb0d1a0f241e3868901a507e65c4824f09da2e2a06ac20d01a904160fc80fa81830d540c88104816703040e7408383b60b74041855f0406031c16b891506f202cc6248401112e040c2ac83a1070104163b98321020a1c1464b878685df188426785e708fa1832041c083180d07c60f88c368567080c15942e988821522046c0c7043e023410a411596fe04545c740038006160a170c00509f9041e06a810701850b6e0b9820a801f00c400742d9827203ea16bc35b072a0acc26b42d1800a2cba165c00501fd0aee1ed8080801f003c11c8b78856b05cc131424b8d8633f2074c3c5076603a2007c02f001d08e60c8806e83fb064c112400f8062003a0adc6c3192902861298b4c801f003c14c8b24801f003c16e80a102b5030611380c082b7056c079416f820a0312089c23903861d5408940cd87de033401c400f805e05bc0078031001a00245928b51034e07e60828262801f05fc00741ed80122d320c4c1f503f205d606386ea82df00bc0a1415b82de098a0a1c0ff00122d1a08ac1ed02b5043e09b870104961abc2c940a1801205b40fe407b83260922007c07b0142003c273802f02860312007c00f014301ec0178193044a0a3c0b78175169901ee03d8c35001a315203dc07b001f13a422a84e70d260d24087800d001e062408a84830bd602842f2410f80622e0c0178011168e00240fe407b80f600341188c5480f701ec08781f1172a28e4126c1370219043e1a48693005e00c408781f107fa2e62087c137035a06fc64b8cd1021e030c27f820303ca07c45c0410f878a07ac2c8810f049a00245ae407b856a320463b84550d260d2420e807b0a36)))) (q (q (ReplayFast.packedGroup 6 0x4118803b174e042c0d2873f1326055c0a681331832001c584410b8462307460f8089183500ee04380e3034a1cfc4c98157029a04cc085802d0afe00ec289410b810e014c5d78bb5005a09ec59340e380a6021c03180e3088a03f40418cf9056200b45a040e3982a021e3a5805280e3111416e4053806207fc0388ba8808f018c5e44001808e014c1be808701c6045415384e7079e080c085819d025a04cc0ad8c59000231420adc08709da038c62b411580a600c404580e380a6297c0718053008e0df404383cf054e042c0ce812d0266080c27384ed0062311462580011899038e0718a5f00a5038e01881ec8117022c621408780a600c404382a70056093a043c08718a6021c0238031188604f462c408b83323022043c05314be00c4045802d03c6021a045cbbf008e00c45dc85091789021e10d829916cd014e1e88053010e07fc5d58993026600b40868b3a810f014c604805302120be2029c03103fe014c15d89b3010e264c099815a810f00b44c9813300e2110408688cb1685014e0ff8c0503fe014c0458c0e80a707fc029803100e306f4654802d167205b44f8810c809b04cc0268ba880a7018c5d3404f85320452026c10d022900f66258c45009a3132003c007007901361f088d4808f011c026802d06fa00c4038804f054e014c071815d02ce24645b6808716dd05761778c86809f00ac175819916760724586404d808e00c4038815d009e01320a9c10d169501360a9815d005a0a9c0b58c7916b2199c0268c7a82d70a9c0b3829916da0b4c5b7416785322d8a0a9c02d02a505760ae802d132604cc39f8167040604345b18b3b088a0b9a0b3c10d16e105760168153186a0a645b181b316d9054e14c8b7080e32eec023c3d1008d013e111873e809b0ac435a8858808f013c0238031005600b40268c07166a05b4299404d805a2af4176404782ba013c01880e3005a011c221899302661cfc10181a50a6e097c494804d02a60a7c4d985a9168501362218057023a06ec25b89950d0e1a44391828b02d6059c06888e1033611c40264047809e00c4016815d021206c40388c05053e2d041a98467008d01c659c82b10d861c8c05f822b122601c415741b1888608bc0d88c1d18362cdc12986b5056106c614f8b4103622d0a14fc00905621c04361422f982e30942b28c2282bb013c018802d02ba26cc0848c1f184e2b1c618415d845e05742b88c1f184e2d14617816d06a6119c3b9415d837632f40ae800902da28144ca422f83fe307c6138c310cd230ba0aecb7716d201a45b0404f82ba00b4018802b045e2ee455e8b2715fa0014027422f976a2af45ec415d805a05744d9822980c62eda0aec25f05f600c407186cd04521cfc101822f05a20bfc5d989ff096e05741ed80e10d3a0a7a17fc8f505fb0f841a6809485a30b9c5d3422f85a22f22114c063179e2f44308861913520f6c117862d045202ea17dcbb517a6018c39f803117b227fc1f0822b17c50be60318bca809f013c5d442ed96920724588427980c62f3a043c4450c2209e432d834d0a7a062c1768a03010e04b2177c91916e10bae1398b1e839305b40e4847485cf078436a86d1197a32a468382dd83420c82169c35304f10b465d48bd917ae0f8444c42a98132331c0f082a904590af61588b548527150c0d642898886196a0d9c4450105018e5e0828900c606cc1498b78857707fc5d2428980c60a240168b2906a61da401f820a84f3184422282788513018c14481b28537031c1fe82ad0d3a113c14d42018402028a031cbb900c603fc01780b883672f045dd808b03650ace15980d280c700c45bc835b032e018c15d839483672ee4018807d16f10106220800503661094155868f0d860102156c3fd07850a7e1688b02851b32fc00282ac832b00c40ca403785ee00da0fcc23900622de20e9c3d3019d00de01b82e2833306641188bba83330664139831703b600ac118869509da2c8a0ccc231062e076c015874b0332001c11881f903ae300c0e98231051a16b45ce41f98462075c601819f191d06660eb8b20831305b411f406185322d5a027c43f00c100ae027802b180d04861018120809f00ac027819f00e63132027c02b03fe2faa015c04f046200aa027ca5f0332013c0c481f904622fb40cf85ad18b10a36601813f191907e6027823118aa062409f8bec809f07fc0fc8231009e0b4a0fcc23103fe2fb40cf8c588333297c0cc82311811066652f828d03f208c45f684eb04622e1c14f8c59046231440cc8c55057a0b4e369859b069a0e4a15ec4f100290666118819905a60a8e2778c52853f08c430f8b86851b06240fcc28d14be07e214ac68d037907e61188bbb18122fb4083807318b1041e08381f8851b08c414a828d17750a5652f823102123022146cabd17490a160ff8c08809f013c5f6427f836a03fa0bbc17302ed09ee222883e813f043404f8af8849f00b4127425982e60312029c65f00a60bc2129c6110d09093e05c80fe849707fc5bf41cd84961d8c63181cd18d1092e63281cd18d5091e260806e843b02ac14d4213805e2d520fcc29519a507b60ff8c0683c72d240048bb883b3111411e41d5869a011a0e5cb05000a2cc20e1cba5000e2c1a0dbcb25000a2bea0dacb1d000a2d52083c20d020d06a60048b548217084c10e810b04c209ec0f141a78262) (q (ReplayFast.packedGroup 6 0xccc1a6806f027e08b40c58a490ac1010e6358c6502e60ccc20d81bd0ed231bc65489fa802b04045a482db0a5100160028015005e1a4c02181f70b4e02bc0f2404381fa33e40d68cad09de13ac0028015006200bc118808f0246001400a815506920f4c34984ef08aa06bc6ca84ad059e0f6c018802f05ca066c21d82f3030a03640c480c0802b00f400a80050462301400a84f1000a08c4275813f1876067c61f811300fd00562778005002a022c0218c0d00962dfa021c01509de13ac002810100860144002808b005a03f436b8cf909d613bc0cf8b9102c6047c0cc4051811606b40b8826d005a2e32021c4ef000a005427584f1054a010c5a88185033e2d52021c005002a0a94277808b01fa1b5c27584f10202010c0c2805119a60722028c2db1715010e07e8cf9197e158200ac0fd19f2040429482db169233f4021400589de001408e8c5305b601bc5a5802d1ad500160028a5f00290016002803d83ee03f467c8cf303ca080c0b081650971001601e84ef000a3034025c2db1b1100f60028015180a2dfc27580ad00a1005600a84ef006200b462382db1691005600a800509de03340fb81e50406047407e8cf3007a00342608126807b1f045c24015802a001402e84f109d6029c0fb81e5040606b43ba80310079005600284ef09d613c402e81ad0eea03340fb81f51a46079412a8203002a05d4017803d807a30ca00ac1f703ca080c07e81bb018604cc08d801502f2090c02580a2802b005438040cd819a023a02ec4ef00ba1b1c053c031180d017602e80fd19f2029c06681f703ea1bf41108418819b00bc60340a7811e07dc0fa86fd044209840a789d30235023e6068b7f056a2cd202ec05d09d603f467980511a2e07dc37e8221040604940bc8a1a80a304740288b0705b2302a02ec0fd01fe00563e081b6800b0054002805d18b204f4151401580ba001404784ef18a6029c5a5802d00ba023c2778c53170e251c278801518a9029e0ed8157051a2c4a039c263170d01760478a5f000b023c002802d005e13ac0ed802b170a187c2af8c4d040603ba002c4eb011e01740028b4880bb023c018800d00ba01cc06680a703d60354636807d1721029e06380a701461214322405d823a00c400684c100ba03040d586af024e08346318b910b7a2c72060c1b50c3e06da02ec4ef0062100c278819501de087407b400583b600ac6228b110272001402e81ab170a1abc2c4825b189216b462640ad835a325c0dd86fb01820a72047c4ef09e202b404780fd0dae334c61f40ad89d6023c0d081c3006214dc0e880ad18b1074607e86d7035a1dd40e4820d0dfe0f846d582650b2e31820e4cc6905b600b45aa41c3835a325c0e881c903861bfc6348b91056a084a0e8cc590cf22e1a0e4c1ad0e82325c65681c30dfe00dc6268b91053a2c74060c0c10f49070e631867917110686275808f01fa33e40d681a1192a31b20d0c20d1936317c37f8c54811f06840478c3903630b6c10f41a1811e13ac0d0802d03090686016803101fa33e40d6810102e232fc5a8826d169105c63ae8c970a523174633817106a619d2047c08f033b03f467c812399fa2e0a00cc62104221564162838109560062047c4eb03b606b407e8c970dae066c31081230266047c09382030a2a1bd408d82b904e2023a0cdc11d048d061631081ad01fa325c09186d70266047c09382030a2a1bd408d82c90582061208fc1330316047c081821103ba07445354199835a047407d8123098102b662180ad18a5065626484530c4636520c4c3a90e3505ae08280fe82cf06f46838c2b1842111419e41138462044a01dc03b178d0576133800282b7065400b404d809a000a003c0070005055e18b802a80030004001413b82762de20a6c43f01fa02642868cf90f1a0682062c44102fa02361e2808c80230044062414b88aa0d24043858d070504ee00180fd0f822e8204ac3e1012a2f1a038cd0700e1025646e8094822b297c5c2400387a2000c15d409b85fa1afa043c621010e0f02046c0d10cfa077a00dc3330475000e0848b7f011a000c084801b0136038e017808b180d026e0848c090006038c084809b180d038e0468109005e006a04dc3550f45023621d800281170d54143829c81130bdc62240878706120c6ca40839b1a0c2c0d740678d1e331c672844312260acc0f0405387b62262027c0e91225000e0ff8ba503fe301402783170462022c02781ff062e00ac0e18002809f07fc027800d180d013e0ff8b7f03fe013c01582731615013e0ff8c0f031200bc59a404d857601340ff802d00363542026c1ff009e264c018804c809f07fc0318031009d00ee0048b56800f00041188087000e301200dc0091669001e0168087000e014c00d899302662e9408680671685006e0298001003600b40438007182608c42848c0d09ce303c04184310786085412880c7011a0f7c302814b0401006e0298087000e006c2848c128037021c0298ba5005a3034273801b021a2c1c09d8c0a800f014c04380010462001c5d38c1f183a026c08681330112264c60d400780a6021c00380e3132604cc016803b0217026407e81bb0f1a33e465e8070807704345a2401b967a006c57b4007800e014c0438bb517662eb4031873f1326080c0998445005a2c9c16d8baf09da2ec42cd824105be08da003c053010e) (ReplayFast.packedGroup 6 0x1245f68bf500de2fe40fb804e80df02545fa804903ee07945f684eb17de080c0378bf70482025c220802f17d501be0f281e704aa07cc10b807b04c2046c0a081c7020601bc01684c0812f07dc0248bed052e0edc14a80e8809f17bc221833d12ae1e3c3488723009d01260ad8048812b0b6c598404981222fd45fb823117d206f465481f703ca13ac1018bef02c209040b283db023604cc024823705ee2c12048c1d71741023e0e580fe811b2e8414c8b3080eb2fd403a80f9166502260068be6810b05cc13b408180622df2029c08101c20de434e820300a502064bb8121096d01fe04080d280f70464359817880eb018c5d14073828e0242038c4ef000501b60328b7d00cf1704001406583b60032030c4ef0275017602e83d1049501765be8005004204ea028c3d100a1007e53786ed04c20864376801f025d014600189b3000d012e5bf87a5180d01160d186e905a901060028bb70042310201fc109001900a606781d307aa0b3c065869e801b00a4007803f001a010407f8105005e0452020c02d001b00fc014800f008a010401081bb0e46012c0b681fd049a098c5c68b89172600340a48b84809705ac5924045801e00a401f8299008200845ab81bb0e4601145a881930142061c0a48373169101160dd8723001a24ec0a28b488083010409a8045021a01ec5a840458082039c0068a5f1691010614c8af8807f003c014803f046204fc62a403f808200fc006802104620474016804518b6310c6288d6b03aa061a022c03f005a08c409b81f1170d0106118811d00822c4c6b58248808300b401fc03f046217240b68072807f08c401f85c516960934628403f807e08c409a8152807f08c4589402980a2003c014800514be2ee2014c00f046200145dd4027806204ea012c227004d005e0fa86fd044200a2007c00f002e009401f804109ce2e22020c005027609340178b24807f001409d81d717150096002816b0275005e007800502760094619801717090096002813b02d6001409d8021172604fc0858b8c802f041421d400f801e005c14c8d88802f003c0028ba4801f005c012800e804f01140f480bb01d60972012c025005a050a012c031004202dc0138025189e313401f8c4903260a2201fc0b7004e009462680210136313a012c0b7004e0094016802100c10096016843f0042001401282a116aa0934631827b09ce31a2012c00916aa0f84012403b818e02e2013c02d004202140e7826f04ae031c00280b900ca139c0254025948200ea007c02d000a00945e28bb7002e2eec1148027001e0252013c00516522eec5db8bc507c22ee42208a0b0772191c01f8764804b00b400b8051000a2eec0138bb9045205345e380250b49009e0028aff16522edc0208bb8802f009c1228017004f03f467c8d89000a0ac45d240178062005c013802d00ce139c02e4067805a009c07e8cf9057a017428d8299037e1ce40de8d0701fa33e40dd8cbd00422d4c5a48a2b168e2d5c5a685c70bea058c22281370222140411b838906a2176c116820705ea03d202ec05d0012012e14c804a80cb001408e8097013d009e0028bc517722edc5e180650a122efc2738bbd004e16e457f802d03ea055406f8067018604cc1284067840607940f580d71391019600280650451005e018801680a300140fc4017800a01440108017174901460288005045200b409f829916a1014601680510a360a3c14c8065800a01565dc810b178d01460288c07166a303413d8c1480a30914002805d00a2015202ec005169e01d41054051800a00ec004805080ab01545e3821b18d501560e28051800a2ee45e18177177d012e0028b2904362d3a01ec44101a500de654870700e100d60448b10804f04e417b8236803b0ff401383c2800b00f400e8231000a00d400e82310202154c0de8ca9197e2d1a01ac02d0339001600e8005006a00b40718b7e806b00142778015966a0b6c606400589d600d400e8005002a00bc016823100860944099819f01f606445c84015806a03f40d686d7195a00540f082030095005627780fd19f2007401b801501162c9465f8b8a806f001401a801d023a097c01b404b922a0de41ed806505ca0bcc38d4043855a138c1fe80e5150500de27580310462031c128829b022e054437582b700da24541bc83f701d900d601a801d0462301458384eb181606fc07e81ad05b21ce46798cad032600dc60740358086007400284f109d600c4016819f04fe0ab427180351505010e11c801d046213ac07e81ad19e632b43a08b8917062bec01b819a806b132c251826a803b00f400e8035006208e45c34035803a00d418b803109de033201ac01d000a00c404c806f0322019c5c9401d89e2001408e804309d600d40fb81e503ce0a4412e82c3058205ec06d870b02361c0c214815907b200742408054806b001402184ef0096014401a80fd19f2017403f8167185101fe04c878d0d1e03240378209040a063422280d10e9e176a02eccfd005a2e7a028c239005a2e6a025c04b000a010c01a8101013203f40de878d19f21c1c3698161064232ec0b18389031a1b2c2ed8c150132331c34786d3011a250a025c4ef000a311c62584bf189d010e00284ef020200540218c5b09f22d2c0bb8c52808700140218b53051e2d5c21f823c808713ac2778005008610fc08086b10a1a))) (q (q (ReplayFast.packedGroup 6 0x1c278800903fe03f467c823100221a5c0078c0d1822302c59a8c13057e27bc11b401187a2001c0a3806e80130f440038003003e1c2c0048281026100261e880070006007c0bd800903f6046c016800f1abe02bc31a83c30bc6177c011400987a2001c2788003001e007c376800900360fdc3178011005e097c00e84d30c0e008200ec003001e08c41c088548023006c1fb83eb001200446c080330027000c00780d9017a004a00dc0110785002600883c3000606941fb80088023009400183d1000e29bc0088457018e0572008c025003a006c1e880070062000c098812d003e07ec00780330022037422e84a70985004605180a901562a0c21c84cd002100c6001802500360694019402587a2001c00784f106c2097c011c3d1000e000c00f802182f607ec06d8282803b003c1e8800709e20d8400184a3003a1c9412f847f003e05ec0fd8282803b006c1dd84a300061174019847f0e7e02bc052401b87a2001c2278449003600740a38345015e04ba00ec01b07b607fc118830f07a2097c0018031000e1a5c537802f0126116c0368b09166e01e4423401b87a2097c22780030062003c00384f106c20efc00f86ed007218bc07683290aa202ec0fd809d0ab6080c141816501920f4400384f1001e06fc3ab808c8027004c1d3823480130f440038003001e011423040038006002400d800d00120074001801b17ca0194007801d17e2012400ec00900060f440594009801208cc0048003003a13ac003401d87a20022008c077005a1d42004c003001e08c40048c8317fa001400682790a3213a4642400984620024008801d00420014006804d02de270404b4021801208c45ff801d17d6004400180211802003c1188d4d17f500861188bff01e636ca00ec02f002308c4004800f002200740028021179a07f45ad402184620034010820d04b22d7a010c0c900190076007823117f62ccc0b9823f01010046008800f04622fec5f58b3302e60ccc0dd81bf037a32f43ab8ca91a92057a008c005001e08c400840098042007400482ad0862003c1188023000a2fec5fa8b33010a3002011c2310042026c0448009027e01d2010c09b01120324101805b055a007427184790e490076156843104621154010801d005a08c41568455004217542188041001e08c45fd883f166500762c2805c801313a4001c00904620074602802300ce00b4011802500061704004801d04623012012c009046230ec004800f046230dc61c8b470062106c6194023803a002404d8088803b002400782311872002400e8231036100865f5807b0042011a00ec009046200745cb81ff04722ff200ec009046201f45c140098012017c011805d06b600740018025097a022c1ca86fb07b60b8c3498c0700e600d2011c01d00be000c004800f09e208cc0de80611a0e2e3c5c58b9300462e42030c19706b6073202fc01d00be003c03081ff1819018602f802d001201846058b350836029a030c1ff0039017e00e85c100c600b400781d705322d3a00ec009001e007402f8bf1014228c40168da680bf00740048b7d06b6065c007829317e215745f7405180922f9200ec13f0013003c62f8c67003a01440318003005a2d44004821a80a3007401285c1181d00960dd831908c900765f98005001a018c00e81b8804717bc028400f80c2017c0118065001e00945fc810b17d5017e030802300ca017c007802517f22fac0d98bf280c30184018802f004601940388b3080c300c4034800900c101a60dd846500bf008c03280ad004b0f44011c4ef004600941188bb700ab00fc5f4404d805a04ea012c4ef0466001a011c023001e0094277805500c500960188060804700fc080804d00d1003e2778231004600945d08229001e02441fe8180804b0a6402f802100462cc40178beb04622fa4012808b00b9017e09d8043805a2ca2011c23307a2001a00ec01d000a018c0168107035203fa00ec01d004608cc156843107fa006c5f7802d166200c45f5835305c20c8458287090d1e01fa011c01d04662fca00ec005007e018a00dc0c109d6018c00d801d04e62c1200ec4eb0046006c031802102520a64021801d005a2d4a021c2731632270458e4023803613ac03180c10046010c57d84c100bd010e275806302d6008e00d84eb00c603045be8bf31a1e008a00dc0c10036010c5be84eb00c613041128b31005e2fac34a808317e9010e00d84eb00c6030401084c101860a6c02140c38c9a080c1068b9105ae31b200dc4eb00c6006c010802d020e0a640948b55003a2d4a00dc4eb00c603045f9802d166200c45f5835301f22fd400d84ed17e103060ed80b2816f163c07e40b389d60132056c23117d102860188bea813f022c5f4409b846201945f440898462022204bcd5118e502460cf8bc4811b30546088c0d0bde1492036c23100da2e0202dc69f07ea016a028c6110bb1007e00f805080f700145f5405780ae04ea037c23104a1005e03781db14be005a037c4ef174201a65f284ed02522fd200bc017009f00bc046403783ae2fc200bcbe517d22e845f58441002e2df4174835519d6343c0598bf6802f2fac5f48ba1002e2fcc034870d19f20ac4012c02d1661005e0128bf91742075c5f88ac7002e2fda012c5d5009e00dc38f891307b60f840128bf6809f09d45f94049809213c404840498122) (ReplayFast.packedGroup 4 0x260048101009d00265f5800300122fc4080801717d9002628d8036800f001c5db8003000e000402a4007800630d40048007186500260048c05001f02646728cc70d1e0312004c5c1000a2fa2003c317000e2c3c16581ee800f001c0048005007e009a004c007000a00fc5e440079866000c5f48001005e043c00180011b6e0b1c0c58203180a000c05b80008007001c01f8002800f00740eb8003801204ec00280070006007c5f54003800e00140018bf909e22fd40078011047a13ac2188d8107860fac1fb8012800700140038003005e11541a4869302aa0b3406c83f7059e01ac1d4871b011d004600380050035003e002801d0006001400384f117ea002411880111a46345c275829100422fac007802317f200640b481828047001400384f103b22fd2007c005000e000c2788bf50022348c2758d17052200845f5800f0862021c2228bf88043000c0038009001e052c0148bf904ba0d94161827d047a15542188da9065500460018007000a003c00883fd055a10c40108beb02960aa45fc4021800a001c00fc00916fa08c404f4011800a0042004c01f03ae008400480050085008616d801f8012003c0028bbf053200b40078b4e803b001c00dc00f17e100460038be48013001c0078bf1000e00b404a400784660f4400384eb07a2)) (q (ReplayFast.packedGroup 3 0x13ac6038c0d1822000c6058c09005e2cd40de81ad195232b415f818b017e304c0d3800701620f841018c930256051c583401189de002a007cc130882166c1ee834d07b60f841788006800b002c277800b001e01ec0028bf1005e0252007c00b000a2fc4028800b000600140078bec8017000c0008ba100062eec00580271771002e6a8813b00162bfc016831700ca00ac0038013001a11046738bc500a600ec5e3865507b6345405a820301c212da005c0570276002c5318017005a004200bc1c1055601641348305041e1a3c1c4846d0812125c0c780f10079004e18b8063000e04ec032802b02fe3542008c0050171) (ReplayFast.packedGroup 2 0x810900090006006800100120012000c00700060002003c101000b001400580110b8207fc0098007062e2a345448c0d037a06b404c8707195a339400a800f0b2a1de4578896902fa0cc4197849708120e2c24d802d0095004e00185c10509001e1e884f103fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24453 : (runProg 6 (evenMask 217) (s24453,get4 s24453 0) p24453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  intro h3 h9 h13 h21 h29 h34 h50 h51 h53 h57 h66 h67 h74 h75 h77 h85 h98 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s24453 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4607,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1355,Z5864,Z1355,Z1355⟩,⟨(R u75 Z2234 75),Z7604,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3189⟩,⟨⟨Z360,(R Z5127 u29 29),Z360,Z360⟩,⟨(R u96 Z1561 96),Z6436,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),Z7783,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3432⟩,⟨⟨Z883,Z5441,Z883,Z883⟩,⟨Z1850,Z6801,Z1850,Z1850⟩,(R (R Z2650 u50 50) u51 51),Z3658⟩,⟨⟨(R Z1143 u85 85),(R Z5713 u29 29),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2025,Z7119,Z2025,Z2025⟩,(R (R Z2970 u50 50) u57 57),Z3862⟩⟩,⟨⟨⟨Z186,Z4727,Z186,Z186⟩,⟨Z1399,Z6020,Z1399,Z1399⟩,⟨(R u112 Z2274 112),Z7705,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3248⟩,⟨⟨(R u74 Z504 74),Z5209,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1607 96),(R (R Z6541 u34 34) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2411 48),Z3465⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5506,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1897 u5 5) u53 53),Z6864,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,Z2750,Z3703⟩,⟨⟨Z1184,(R Z5739 u29 29),Z1184,Z1184⟩,⟨(R u112 Z2064 112),(R (R Z7491 u34 34) u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3021 u51 51) u57 57),Z3880⟩⟩,⟨⟨⟨Z267,Z4831,Z267,Z267⟩,⟨(R u96 Z1444 96),Z6120,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u13 Z2313 13),(R (R Z7740 u34 34) u98 98),(R u13 Z2313 13),(R u13 Z2313 13)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R Z5264 u29 29),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1648 96),Z6608,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2465 48),Z3522⟩,⟨⟨Z1015,Z5580,Z1015,Z1015⟩,⟨Z1959,Z6988,Z1959,Z1959⟩,(R (R Z2808 u51 51) u53 53),Z3764⟩,⟨⟨(R u32 Z1219 32),Z5784,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7527 u34 34) u98 98),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3066,(R Z4211 u29 29)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5001,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1518 u77 77) u85 85),(R (R Z6362 u34 34) u98 98),(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R Z2347 u77 77),(R (R Z7756 u34 34) u98 98),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3333⟩,⟨⟨Z724,Z5388,Z724,Z724⟩,⟨(R Z1786 u51 51),Z6670,(R Z1786 u51 51),(R Z1786 u51 51)⟩,(R u112 Z2485 112),Z3569⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),Z5634,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨Z2002,Z7008,Z2002,Z2002⟩,Z2865,Z3823⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),Z5819,(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2203,Z7560,Z2203,Z2203⟩,Z3141,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4635,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1371,Z5870,Z1371,Z1371⟩,⟨(R u48 Z2243 48),(R (R Z7690 u34 34) u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3207⟩,⟨⟨Z380,(R Z5140 u29 29),Z380,Z380⟩,⟨(R u32 Z1579 32),(R (R Z6493 u34 34) u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2389 112),Z7811,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3437⟩,⟨⟨Z900,(R Z5460 u29 29),Z900,Z900⟩,⟨Z1863,Z6830,Z1863,Z1863⟩,(R u114 Z2667 114),Z3666⟩,⟨⟨Z1147,(R Z5723 u29 29),Z1147,Z1147⟩,⟨(R u48 Z2032 48),(R (R Z7131 u34 34) u98 98),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u114 Z2987 114),Z3868⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4757 u29 29),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u75 Z1403 75),Z6050,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2281 112),Z7713,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3255⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5238,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1631 32),(R (R Z6548 u34 34) u98 98),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u112 Z2431 112),Z3496⟩,⟨⟨Z967,(R Z5537 u29 29),Z967,Z967⟩,⟨(R u69 Z1912 69),(R (R Z6949 u34 34) u98 98),(R u69 Z1912 69),(R u69 Z1912 69)⟩,(R (R Z2759 u50 50) u53 53),Z3710⟩,⟨⟨(R Z1196 u85 85),(R Z5746 u29 29),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2071 112),Z7514,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3032,Z3884⟩⟩,⟨⟨⟨(R u69 Z277 69),(R Z4850 u29 29),(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R u96 Z1451 96),Z6136,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2326,(R (R Z7744 u34 34) u98 98),Z2326,Z2326⟩,Z3318⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5277,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1652 96),Z6624,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2472 112),Z3531⟩,⟨⟨Z1019,Z5597,Z1019,Z1019⟩,⟨Z1974,(R (R Z6993 u34 34) u98 98),Z1974,Z1974⟩,Z2821,Z3771⟩,⟨⟨(R u96 Z1235 96),Z5794,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2142,Z7531,Z2142,Z2142⟩,Z3078,Z4315⟩⟩,⟨⟨⟨(R u69 Z330 69),Z5053,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u32 Z1533 32),Z6372,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2351 48),(R (R Z7761 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3341⟩,⟨⟨(R Z749 u11 11),Z5408,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1796,Z6685,Z1796,Z1796⟩,(R u114 (R u113 Z2550 113) 114),Z3614⟩,⟨⟨(R u21 Z1099 21),Z5652,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2009,Z7015,Z2009,Z2009⟩,Z2870,Z3828⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5832,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2218,(R (R Z7588 u34 34) u98 98),Z2218,Z2218⟩,(R Z3155 u117 117),Z4415⟩⟩⟩,⟨⟨⟨⟨Z159,Z4659,Z159,Z159⟩,⟨(R Z1385 u11 11),Z5934,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2253 48),(R (R Z7694 u34 34) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3222⟩,⟨⟨Z398,(R Z5144 u29 29),Z398,Z398⟩,⟨(R u96 Z1599 96),Z6508,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2403 48),Z3447⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5476,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1868 u98 98),(R (R Z6840 u34 34) u98 98),(R Z1868 u98 98),(R Z1868 u98 98)⟩,Z2671,Z3672⟩,⟨⟨(R u21 Z1160 21),(R Z5729 u29 29),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2041 48),(R (R Z7135 u34 34) u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u114 Z2992 114),Z3872⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4771,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u32 Z1420 32),(R (R Z6064 u34 34) u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2295,Z7732,Z2295,Z2295⟩,Z3261⟩,⟨⟨(R u75 Z557 75),Z5245,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1638 32),(R (R Z6560 u34 34) u98 98),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2435 112),Z3506⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5543,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1932,(R (R Z6961 u34 34) u98 98),Z1932,Z1932⟩,Z2776,Z3733⟩,⟨⟨(R Z1200 u85 85),(R Z5750 u29 29),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2083,Z7519,Z2083,Z2083⟩,(R (R Z3047 u115 115) u121 121),(R Z4007 u29 29)⟩⟩,⟨⟨⟨Z288,(R Z4855 u29 29),Z288,Z288⟩,⟨(R u96 Z1458 96),Z6150,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2333,(R (R Z7748 u34 34) u98 98),Z2333,Z2333⟩,Z3322⟩,⟨⟨(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29),Z5330,(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29)⟩,⟨(R u96 Z1656 96),Z6640,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2476 112),Z3557⟩,⟨⟨Z1029,Z5618,Z1029,Z1029⟩,⟨Z1988,(R (R Z6997 u34 34) u98 98),Z1988,Z1988⟩,(R (R Z2834 u115 115) u117 117),Z3794⟩,⟨⟨(R u96 Z1242 96),Z5807,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2162 u10 10) u34 34),Z7537,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3103,Z4351⟩⟩,⟨⟨⟨(R u69 Z340 69),Z5065,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R u96 Z1547 96),Z6392,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2361 48),Z7769,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3384⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5422,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6700,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u114 (R u113 Z2557 113) 114),Z3618⟩,⟨⟨(R u21 Z1104 21),Z5679,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2015,Z7021,Z2015,Z2015⟩,Z2891,Z3832⟩,⟨⟨(R u74 Z1336 74),Z5837,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u75 Z2225 75),(R (R Z7592 u34 34) u98 98),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3165,(R Z4527 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),Z4699,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u75 Z1394 75),(R (R Z5992 u34 34) u98 98),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2260 48),Z7700,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3229⟩,⟨⟨Z405,Z5164,Z405,Z405⟩,⟨(R u96 Z1603 96),(R (R Z6533 u34 34) u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2407 48),Z3456⟩,⟨⟨(R u114 Z927 114),Z5487,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1873,(R (R Z6844 u34 34) u98 98),Z1873,Z1873⟩,(R Z2679 u115 115),Z3680⟩,⟨⟨Z1167,(R Z5734 u29 29),Z1167,Z1167⟩,⟨(R u48 Z2048 48),Z7143,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3006,Z3876⟩⟩,⟨⟨⟨Z261,Z4799,Z261,Z261⟩,⟨(R u32 Z1430 32),Z6088,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u13 Z2308 13),(R (R Z7736 u34 34) u98 98),(R u13 Z2308 13),(R u13 Z2308 13)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u75 (R Z563 u67 67) 75),(R Z5260 u29 29),(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1644 96),Z6584,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2458 48),Z3515⟩,⟨⟨Z999,Z5555,Z999,Z999⟩,⟨(R Z1950 u34 34),Z6984,(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z2795,Z3760⟩,⟨⟨(R u32 Z1212 32),Z5764,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7523 u34 34) u98 98),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3054,Z4135⟩⟩,⟨⟨⟨Z308,Z4900,Z308,Z308⟩,⟨(R Z1514 u85 85),Z6160,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R Z2343 u77 77),(R (R Z7752 u34 34) u98 98),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3326⟩,⟨⟨(R Z697 u10 10),(R Z5368 u29 29),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6656,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u112 Z2481 112),Z3563⟩,⟨⟨Z1040,Z5625,Z1040,Z1040⟩,⟨Z1993,Z7002,Z1993,Z1993⟩,(R (R Z2839 u115 115) u117 117),Z3813⟩,⟨⟨Z1250,Z5813,Z1250,Z1250⟩,⟨(R Z2183 u98 98),Z7545,(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R (R (R Z3127 u29 29) u53 53) u57 57),(R Z4379 u29 29)⟩⟩,⟨⟨⟨Z354,(R Z5104 u29 29),Z354,Z354⟩,⟨(R u96 Z1557 96),Z6420,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),Z7778,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3394⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5434,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1839 u34 34),(R (R Z6721 u34 34) u98 98),(R Z1839 u34 34),(R Z1839 u34 34)⟩,Z2646,Z3645⟩,⟨⟨Z1133,Z5704,Z1133,Z1133⟩,⟨Z2020,(R (R Z7085 u34 34) u98 98),Z2020,Z2020⟩,Z2959,Z3854⟩,⟨⟨(R u74 Z1343 74),Z5858,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2229,(R (R Z7596 u34 34) u98 98),Z2229,Z2229⟩,Z3180,(R Z4547 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z4611,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z1360,Z5865,Z1360,Z1360⟩,⟨(R u75 Z2235 75),Z7613,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3192⟩,⟨⟨Z377,Z5137,Z377,Z377⟩,⟨Z1570,Z6440,Z1570,Z1570⟩,⟨(R u112 Z2386 112),Z7787,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3433⟩,⟨⟨Z894,Z5446,Z894,Z894⟩,⟨Z1851,Z6804,Z1851,Z1851⟩,(R (R Z2651 u50 50) u51 51),Z3660⟩,⟨⟨(R Z1144 u85 85),(R Z5720 u29 29),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2027,(R (R Z7128 u34 34) u98 98),Z2027,Z2027⟩,Z2984,Z3863⟩⟩,⟨⟨⟨Z187,Z4731,Z187,Z187⟩,⟨(R u75 Z1400 75),Z6024,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u112 Z2275 112),Z7708,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3249⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z5211 u29 29),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1608 96),(R (R Z6542 u34 34) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2428 112),Z3488⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5508,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1899,Z6866,Z1899,Z1899⟩,Z2754,Z3704⟩,⟨⟨Z1192,(R Z5743 u29 29),Z1192,Z1192⟩,⟨(R u112 Z2065 112),Z7492,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3023 u51 51) u57 57),Z3881⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4835,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1445 96),(R (R Z6130 u34 34) u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u13 Z2314 13),(R (R Z7741 u34 34) u98 98),(R u13 Z2314 13),(R u13 Z2314 13)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z590 u11 11),(R Z5265 u29 29),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1649 96),Z6612,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2466 48),Z3524⟩,⟨⟨Z1016,Z5581,Z1016,Z1016⟩,⟨Z1960,Z6990,Z1960,Z1960⟩,(R (R Z2809 u51 51) u53 53),Z3765⟩,⟨⟨(R u32 Z1221 32),Z5785,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7528 u34 34) u98 98),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3067,Z4243⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z5007 u29 29),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1519,(R (R Z6363 u34 34) u98 98),Z1519,Z1519⟩,⟨Z2348,(R (R Z7757 u34 34) u98 98),Z2348,Z2348⟩,Z3335⟩,⟨⟨(R u13 Z738 13),Z5389,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R (R Z1788 u3 3) u51 51),Z6676,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R u112 Z2487 112),Z3572⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),Z5647,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨Z2004,Z7009,Z2004,Z2004⟩,Z2866,Z3825⟩,⟨⟨Z1281,Z5820,Z1281,Z1281⟩,⟨(R Z2211 u11 11),Z7566,(R Z2211 u11 11),(R Z2211 u11 11)⟩,Z3147,Z4403⟩⟩⟩,⟨⟨⟨⟨Z141,Z4639,Z141,Z141⟩,⟨Z1373,Z5871,Z1373,Z1373⟩,⟨(R u48 Z2247 48),(R (R Z7691 u34 34) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3208⟩,⟨⟨Z385,(R Z5141 u29 29),Z385,Z385⟩,⟨(R u32 Z1580 32),(R (R Z6494 u34 34) u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),Z7819,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3439⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z5461 u29 29),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1865 u98 98),Z6831,(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u114 Z2668 114),Z3668⟩,⟨⟨Z1148,(R Z5724 u29 29),Z1148,Z1148⟩,⟨(R u48 Z2035 48),(R (R Z7132 u34 34) u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2988,Z3869⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4760,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u75 Z1406 75),(R (R Z6061 u34 34) u98 98),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2285 112),Z7715,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3258⟩,⟨⟨(R u75 Z544 75),Z5240,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1632 32),(R (R Z6552 u34 34) u98 98),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2432 112),Z3500⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z5538 u29 29),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6950,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R u114 Z2772 114),Z3712⟩,⟨⟨(R Z1197 u85 85),(R Z5747 u29 29),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2073 112),Z7515,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3035,Z3885⟩⟩,⟨⟨⟨(R u69 Z281 69),(R Z4851 u29 29),(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R u96 Z1452 96),Z6140,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2327,(R (R Z7745 u34 34) u98 98),Z2327,Z2327⟩,Z3319⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5284,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1653 96),Z6628,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2473 112),Z3533⟩,⟨⟨Z1023,(R Z5603 u29 29),Z1023,Z1023⟩,⟨(R Z1976 u98 98),(R (R Z6994 u34 34) u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2822,Z3773⟩,⟨⟨(R u96 Z1236 96),Z5798,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2157 u34 34),Z7532,(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z3080,(R Z4327 u29 29)⟩⟩,⟨⟨⟨Z334,Z5056,Z334,Z334⟩,⟨(R u32 Z1534 32),Z6380,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2352 48),(R (R Z7762 u34 34) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3351⟩,⟨⟨(R u75 Z767 75),Z5413,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6686,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u114 (R u113 Z2552 113) 114),Z3615⟩,⟨⟨(R u21 Z1100 21),(R Z5658 u29 29),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2010,Z7017,Z2010,Z2010⟩,Z2873,Z3829⟩,⟨⟨Z1307,Z5833,Z1307,Z1307⟩,⟨(R u75 Z2219 75),(R (R Z7589 u34 34) u98 98),(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R (R Z3156 u117 117) u121 121),Z4419⟩⟩⟩,⟨⟨⟨⟨Z160,Z4663,Z160,Z160⟩,⟨Z1388,Z5942,Z1388,Z1388⟩,⟨(R u48 Z2254 48),(R (R Z7695 u34 34) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3224⟩,⟨⟨Z400,(R Z5145 u29 29),Z400,Z400⟩,⟨(R u96 Z1600 96),Z6512,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2404 48),Z3452⟩,⟨⟨Z920,Z5477,Z920,Z920⟩,⟨Z1869,(R (R Z6841 u34 34) u98 98),Z1869,Z1869⟩,Z2672,Z3675⟩,⟨⟨(R u21 Z1161 21),(R Z5730 u29 29),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2044 48),(R (R Z7136 u34 34) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z2995 u121 121),Z3873⟩⟩,⟨⟨⟨(R (R (R u69 Z244 69) u77 77) u85 85),(R Z4773 u29 29),(R (R (R u69 Z244 69) u77 77) u85 85),(R (R (R u69 Z244 69) u77 77) u85 85)⟩,⟨(R u32 Z1424 32),Z6074,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u13 Z2305 13),(R (R Z7733 u34 34) u98 98),(R u13 Z2305 13),(R u13 Z2305 13)⟩,Z3262⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z5247 u29 29),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1639 32),(R (R Z6564 u34 34) u98 98),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u112 Z2436 112),Z3510⟩,⟨⟨Z989,Z5547,Z989,Z989⟩,⟨Z1934,Z6962,Z1934,Z1934⟩,Z2780,Z3756⟩,⟨⟨(R u32 Z1203 32),(R Z5752 u29 29),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2084,Z7520,Z2084,Z2084⟩,(R (R Z3049 u115 115) u121 121),Z4039⟩⟩,⟨⟨⟨Z289,(R Z4856 u29 29),Z289,Z289⟩,⟨Z1499,Z6154,Z1499,Z1499⟩,⟨Z2335,(R (R Z7749 u34 34) u98 98),Z2335,Z2335⟩,Z3323⟩,⟨⟨(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29),Z5336,(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29)⟩,⟨(R u96 Z1657 96),Z6646,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2478 112),Z3559⟩,⟨⟨Z1034,Z5621,Z1034,Z1034⟩,⟨Z1989,(R (R Z6998 u34 34) u98 98),Z1989,Z1989⟩,(R (R Z2835 u115 115) u117 117),Z3795⟩,⟨⟨(R u96 Z1244 96),Z5809,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2166 74),Z7538,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3104,Z4355⟩⟩,⟨⟨⟨(R u69 Z341 69),(R Z5077 u29 29),(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u96 Z1548 96),Z6396,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2362 48),Z7774,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3385⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5423,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,Z6704,Z1818,Z1818⟩,(R u114 (R Z2574 u98 98) 114),Z3619⟩,⟨⟨(R u21 Z1105 21),Z5683,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2016,Z7025,Z2016,Z2016⟩,Z2892,Z3842⟩,⟨⟨Z1338,Z5848,Z1338,Z1338⟩,⟨Z2226,(R (R Z7593 u34 34) u98 98),Z2226,Z2226⟩,Z3166,(R Z4531 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z4711,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u75 Z1396 75),Z6008,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u48 Z2261 48),Z7701,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3234⟩,⟨⟨(R u74 Z497 74),Z5189,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1604 96),(R (R Z6535 u34 34) u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2408 48),Z3458⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5491,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1892 u53 53),(R (R Z6845 u34 34) u98 98),(R Z1892 u53 53),(R Z1892 u53 53)⟩,Z2734,Z3684⟩,⟨⟨Z1173,(R Z5735 u29 29),Z1173,Z1173⟩,⟨(R u48 Z2050 48),Z7145,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3009,Z3877⟩⟩,⟨⟨⟨Z262,Z4805,Z262,Z262⟩,⟨(R u32 Z1431 32),Z6090,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u13 Z2310 13),(R (R Z7737 u34 34) u98 98),(R u13 Z2310 13),(R u13 Z2310 13)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R Z5261 u29 29),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1645 96),Z6602,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2460 48),Z3517⟩,⟨⟨Z1005,Z5562,Z1005,Z1005⟩,⟨Z1953,Z6985,Z1953,Z1953⟩,Z2796,Z3761⟩,⟨⟨(R u32 Z1215 32),Z5765,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,(R (R Z7524 u34 34) u98 98),Z2110,Z2110⟩,Z3055,(R Z4147 u29 29)⟩⟩,⟨⟨⟨Z309,Z4903,Z309,Z309⟩,⟨(R Z1515 u77 77),Z6162,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R Z2344 u77 77),(R (R Z7753 u34 34) u98 98),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3327⟩,⟨⟨(R u74 Z714 74),(R Z5369 u29 29),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6660,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u112 Z2482 112),Z3564⟩,⟨⟨Z1041,Z5628,Z1041,Z1041⟩,⟨Z1996,Z7004,Z1996,Z1996⟩,Z2840,Z3817⟩,⟨⟨Z1254,Z5814,Z1254,Z1254⟩,⟨Z2189,Z7547,Z2189,Z2189⟩,(R (R (R Z3130 u29 29) u53 53) u57 57),Z4387⟩⟩,⟨⟨⟨Z356,Z5106,Z356,Z356⟩,⟨(R u96 Z1558 96),Z6424,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),Z7780,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3395⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5435,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1840 u34 34),(R (R Z6738 u34 34) u98 98),(R Z1840 u34 34),(R Z1840 u34 34)⟩,Z2647,Z3649⟩,⟨⟨Z1138,Z5706,Z1138,Z1138⟩,⟨Z2021,Z7086,Z2021,Z2021⟩,Z2962,Z3859⟩,⟨⟨(R u74 Z1350 74),Z5859,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u75 Z2230 75),Z7600,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3181,(R Z4551 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1362,Z5868,Z1362,Z1362⟩,⟨Z2236,(R (R Z7688 u34 34) u98 98),Z2236,Z2236⟩,Z3193⟩,⟨⟨Z378,(R Z5138 u29 29),Z378,Z378⟩,⟨(R u32 Z1577 32),Z6442,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),Z7791,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3434⟩,⟨⟨Z895,(R Z5455 u29 29),Z895,Z895⟩,⟨Z1852,(R (R Z6808 u34 34) u98 98),Z1852,Z1852⟩,(R (R Z2652 u50 50) u51 51),Z3663⟩,⟨⟨(R Z1145 u85 85),(R Z5721 u29 29),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2028,(R (R Z7129 u34 34) u98 98),Z2028,Z2028⟩,Z2985,Z3864⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4751,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1401,Z6026,Z1401,Z1401⟩,⟨(R u112 Z2279 112),Z7710,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3251⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z5224 u29 29),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1628 32),(R (R Z6543 u34 34) u98 98),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2429 112),Z3491⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5534 u29 29),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u69 Z1901 69),(R (R Z6891 u34 34) u98 98),(R u69 Z1901 69),(R u69 Z1901 69)⟩,(R (R Z2756 u50 50) u53 53),Z3706⟩,⟨⟨Z1193,(R Z5744 u29 29),Z1193,Z1193⟩,⟨(R u112 Z2067 112),(R (R Z7512 u34 34) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3025 u51 51) u57 57),Z3882⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4848,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨(R u96 Z1446 96),(R (R Z6131 u34 34) u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u13 Z2315 13),(R (R Z7742 u34 34) u98 98),(R u13 Z2315 13),(R u13 Z2315 13)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z591 u10 10),(R Z5266 u29 29),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1650 96),Z6616,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2467 48),Z3525⟩,⟨⟨Z1017,Z5585,Z1017,Z1017⟩,⟨(R Z1971 u98 98),Z6991,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R (R Z2810 u51 51) u53 53),Z3767⟩,⟨⟨(R u96 Z1229 96),Z5788,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,(R (R Z7529 u34 34) u98 98),Z2136,Z2136⟩,Z3075,Z4251⟩⟩,⟨⟨⟨(R u69 Z328 69),(R Z5008 u29 29),(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u32 Z1531 32),(R (R Z6364 u34 34) u98 98),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2349 48),(R (R Z7758 u34 34) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3337⟩,⟨⟨(R u13 Z739 13),Z5393,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R (R Z1789 u3 3) u51 51),Z6680,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z3578⟩,⟨⟨Z1095,Z5648,Z1095,Z1095⟩,⟨Z2006,Z7010,Z2006,Z2006⟩,Z2867,Z3826⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5821,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R Z2214 u11 11),(R (R Z7578 u34 34) u98 98),(R Z2214 u11 11),(R Z2214 u11 11)⟩,(R (R Z3152 u117 117) u121 121),Z4407⟩⟩⟩,⟨⟨⟨⟨Z152,Z4643,Z152,Z152⟩,⟨Z1375,Z5872,Z1375,Z1375⟩,⟨(R u48 Z2248 48),(R (R Z7692 u34 34) u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3210⟩,⟨⟨Z391,(R Z5142 u29 29),Z391,Z391⟩,⟨(R u32 Z1581 32),(R (R Z6495 u34 34) u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,Z7823,Z2401,Z2401⟩,Z3445⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z5462 u29 29),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1866 u98 98),Z6832,(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u114 Z2669 114),Z3670⟩,⟨⟨(R u21 Z1149 21),(R Z5727 u29 29),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2038 48),(R (R Z7133 u34 34) u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u114 Z2989 114),Z3870⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4767,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨Z1408,(R (R Z6062 u34 34) u98 98),Z1408,Z1408⟩,⟨(R u112 Z2286 112),Z7717,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3259⟩,⟨⟨(R u75 Z545 75),Z5243,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1633 32),(R (R Z6554 u34 34) u98 98),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2433 112),Z3501⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z5540 u29 29),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1924,Z6952,Z1924,Z1924⟩,Z2774,Z3716⟩,⟨⟨(R Z1198 u85 85),(R Z5748 u29 29),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2074 112),Z7516,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3044,Z3886⟩⟩,⟨⟨⟨(R u69 Z282 69),(R Z4853 u29 29),(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R u96 Z1456 96),Z6142,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2329,(R (R Z7746 u34 34) u98 98),Z2329,Z2329⟩,Z3320⟩,⟨⟨(R u75 Z600 75),Z5309,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1654 96),Z6632,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2474 112),Z3540⟩,⟨⟨Z1025,(R Z5604 u29 29),Z1025,Z1025⟩,⟨Z1977,(R (R Z6995 u34 34) u98 98),Z1977,Z1977⟩,Z2823,Z3774⟩,⟨⟨(R u96 Z1238 96),Z5801,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2158 u10 10) u34 34),Z7534,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,Z3099,Z4335⟩⟩,⟨⟨⟨Z335,Z5058,Z335,Z335⟩,⟨(R u32 Z1535 32),Z6381,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2359 48),(R (R Z7764 u34 34) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3352⟩,⟨⟨(R Z774 u77 77),Z5414,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6688,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R u114 (R u113 Z2553 113) 114),Z3616⟩,⟨⟨(R u21 Z1101 21),(R Z5659 u29 29),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2013,Z7018,Z2013,Z2013⟩,Z2887,Z3830⟩,⟨⟨Z1316,Z5835,Z1316,Z1316⟩,⟨Z2223,(R (R Z7590 u34 34) u98 98),Z2223,Z2223⟩,(R (R Z3157 u117 117) u121 121),(R Z4519 u29 29)⟩⟩⟩,⟨⟨⟨⟨Z161,Z4671,Z161,Z161⟩,⟨(R u75 Z1389 75),Z5943,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u48 Z2255 48),(R (R Z7696 u34 34) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3225⟩,⟨⟨Z403,(R Z5146 u29 29),Z403,Z403⟩,⟨(R u96 Z1601 96),Z6516,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2405 48),Z3454⟩,⟨⟨(R u114 Z922 114),Z5480,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R Z1870 u98 98),(R (R Z6842 u34 34) u98 98),(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2673,Z3677⟩,⟨⟨(R u21 Z1163 21),(R Z5731 u29 29),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2045 48),Z7138,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2999,Z3874⟩⟩,⟨⟨⟨Z247,Z4775,Z247,Z247⟩,⟨(R u32 Z1425 32),Z6080,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2306,(R (R Z7734 u34 34) u98 98),Z2306,Z2306⟩,Z3264⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z5258 u29 29),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1642 32),(R (R Z6568 u34 34) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2437 112),Z3512⟩,⟨⟨Z992,Z5548,Z992,Z992⟩,⟨(R Z1945 u34 34),(R (R Z6982 u34 34) u98 98),(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R Z2784 u117 117),Z3758⟩,⟨⟨(R u32 Z1209 32),Z5757,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z7521,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R Z3050 u115 115),Z4047⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4868,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1505,Z6156,Z1505,Z1505⟩,⟨Z2338,(R (R Z7750 u34 34) u98 98),Z2338,Z2338⟩,Z3324⟩,⟨⟨Z671,Z5337,Z671,Z671⟩,⟨(R u96 Z1658 96),Z6648,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2479 112),Z3560⟩,⟨⟨Z1036,Z5622,Z1036,Z1036⟩,⟨Z1990,(R (R Z6999 u34 34) u98 98),Z1990,Z1990⟩,(R (R Z2836 u115 115) u117 117),Z3800⟩,⟨⟨(R u96 Z1245 96),Z5811,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2169 74),Z7539,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3105,Z4363⟩⟩,⟨⟨⟨(R u69 Z342 69),(R Z5091 u29 29),(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R u96 Z1549 96),(R (R Z6409 u34 34) u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2363 48),Z7775,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3388⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5427,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1826,Z6712,Z1826,Z1826⟩,Z2628,Z3620⟩,⟨⟨Z1114,Z5685,Z1114,Z1114⟩,⟨Z2017,Z7030,Z2017,Z2017⟩,Z2946,Z3852⟩,⟨⟨(R u74 Z1339 74),Z5849,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2227,(R (R Z7594 u34 34) u98 98),Z2227,Z2227⟩,Z3168,(R Z4535 u29 29)⟩⟩⟩,⟨⟨⟨⟨Z184,Z4715,Z184,Z184⟩,⟨Z1397,Z6012,Z1397,Z1397⟩,⟨(R u112 Z2269 112),Z7703,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3235⟩,⟨⟨(R u74 Z498 74),Z5192,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1605 96),(R (R Z6536 u34 34) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2409 48),Z3460⟩,⟨⟨Z936,Z5492,Z936,Z936⟩,⟨(R (R Z1894 u5 5) u53 53),(R (R Z6846 u34 34) u98 98),(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,Z2748,Z3699⟩,⟨⟨Z1180,(R Z5736 u29 29),Z1180,Z1180⟩,⟨(R u112 Z2058 112),Z7153,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3018,Z3878⟩⟩,⟨⟨⟨Z263,Z4812,Z263,Z263⟩,⟨(R u32 Z1432 32),Z6100,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u13 Z2311 13),(R (R Z7738 u34 34) u98 98),(R u13 Z2311 13),(R u13 Z2311 13)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z565,(R Z5262 u29 29),Z565,Z565⟩,⟨(R u96 Z1646 96),Z6604,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2461 48),Z3519⟩,⟨⟨Z1009,Z5563,Z1009,Z1009⟩,⟨Z1954,Z6986,Z1954,Z1954⟩,Z2797,Z3762⟩,⟨⟨(R u32 Z1216 32),Z5767,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7525 u34 34) u98 98),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3056,Z4155⟩⟩,⟨⟨⟨Z310,(R Z4910 u29 29),Z310,Z310⟩,⟨(R (R Z1516 u77 77) u85 85),Z6166,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R Z2345 u77 77),(R (R Z7754 u34 34) u98 98),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3328⟩,⟨⟨(R u74 Z716 74),Z5374,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1765,Z6664,Z1765,Z1765⟩,(R u112 Z2483 112),Z3566⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),Z5629,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29)⟩,⟨Z1998,Z7006,Z1998,Z1998⟩,Z2841,Z3820⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5815,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2192,Z7551,Z2192,Z2192⟩,(R (R (R Z3131 u29 29) u53 53) u57 57),Z4391⟩⟩,⟨⟨⟨Z357,Z5107,Z357,Z357⟩,⟨(R u96 Z1559 96),Z6428,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),Z7781,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5436,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1841 u34 34),Z6795,(R Z1841 u34 34),(R Z1841 u34 34)⟩,Z2648,Z3651⟩,⟨⟨Z1140,Z5707,Z1140,Z1140⟩,⟨Z2022,(R (R Z7097 u34 34) u98 98),Z2022,Z2022⟩,Z2965,Z3860⟩,⟨⟨(R u74 Z1352 74),Z5862,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u75 Z2231 75),Z7601,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3182,Z4575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4631,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1369,Z5869,Z1369,Z1369⟩,⟨Z2242,(R (R Z7689 u34 34) u98 98),Z2242,Z2242⟩,Z3205⟩,⟨⟨Z379,(R Z5139 u29 29),Z379,Z379⟩,⟨(R u32 Z1578 32),Z6446,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),Z7802,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3436⟩,⟨⟨Z897,(R Z5459 u29 29),Z897,Z897⟩,⟨Z1854,(R (R Z6829 u34 34) u98 98),Z1854,Z1854⟩,(R u114 Z2666 114),Z3665⟩,⟨⟨(R Z1146 u85 85),(R Z5722 u29 29),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2030,(R (R Z7130 u34 34) u98 98),Z2030,Z2030⟩,(R u114 Z2986 114),Z3866⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4754,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u75 Z1402 75),Z6048,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u112 Z2280 112),Z7711,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3252⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z5236 u29 29),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1629 32),(R (R Z6544 u34 34) u98 98),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2430 112),Z3495⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5536 u29 29),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u69 Z1906 69),Z6948,(R u69 Z1906 69),(R u69 Z1906 69)⟩,(R (R Z2757 u50 50) u53 53),Z3708⟩,⟨⟨(R Z1195 u85 85),(R Z5745 u29 29),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2070 112),Z7513,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3031,Z3883⟩⟩,⟨⟨⟨(R u69 Z276 69),(R Z4849 u29 29),(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u96 Z1450 96),(R (R Z6132 u34 34) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2316,(R (R Z7743 u34 34) u98 98),Z2316,Z2316⟩,Z3317⟩,⟨⟨(R u75 (R u74 Z593 74) 75),(R Z5267 u29 29),(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1651 96),Z6620,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u48 Z2471 48),Z3528⟩,⟨⟨Z1018,Z5586,Z1018,Z1018⟩,⟨(R Z1972 u98 98),(R (R Z6992 u34 34) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R (R Z2813 u51 51) u53 53),Z3769⟩,⟨⟨(R u96 Z1232 96),Z5792,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2139,(R (R Z7530 u34 34) u98 98),Z2139,Z2139⟩,Z3077,Z4311⟩⟩,⟨⟨⟨(R u69 Z329 69),Z5028,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u32 Z1532 32),Z6368,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2350 48),(R (R Z7759 u34 34) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3339⟩,⟨⟨(R u13 Z740 13),Z5394,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6684,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R u114 (R u113 Z2549 113) 114),Z3613⟩,⟨⟨(R u21 Z1096 21),Z5649,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2007,Z7011,Z2007,Z2007⟩,Z2869,Z3827⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5828,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2217,Z7579,Z2217,Z2217⟩,(R (R Z3153 u117 117) u121 121),Z4411⟩⟩⟩,⟨⟨⟨⟨Z158,Z4647,Z158,Z158⟩,⟨(R Z1381 u11 11),Z5930,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u48 Z2249 48),(R (R Z7693 u34 34) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3211⟩,⟨⟨Z392,(R Z5143 u29 29),Z392,Z392⟩,⟨(R u32 Z1582 32),(R (R Z6496 u34 34) u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),Z7825,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3446⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5473,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1867 u98 98),(R (R Z6839 u34 34) u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u114 Z2670 114),Z3671⟩,⟨⟨(R u21 Z1159 21),(R Z5728 u29 29),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2039 48),(R (R Z7134 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u114 Z2990 114),Z3871⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4769,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨(R u32 Z1419 32),(R (R Z6063 u34 34) u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2287 112),Z7729,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3260⟩,⟨⟨(R u75 Z548 75),Z5244,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1636 32),(R (R Z6556 u34 34) u98 98),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2434 112),Z3505⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z5541 u29 29),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1927,Z6957,Z1927,Z1927⟩,Z2775,Z3719⟩,⟨⟨Z1199,(R Z5749 u29 29),Z1199,Z1199⟩,⟨Z2079,Z7517,Z2079,Z2079⟩,(R (R Z3046 u115 115) u121 121),Z3991⟩⟩,⟨⟨⟨(R u69 Z283 69),(R Z4854 u29 29),(R u69 Z283 69),(R u69 Z283 69)⟩,⟨(R u96 Z1457 96),Z6148,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2332,(R (R Z7747 u34 34) u98 98),Z2332,Z2332⟩,Z3321⟩,⟨⟨(R u13 Z622 13),Z5312,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1655 96),Z6636,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2475 112),Z3555⟩,⟨⟨Z1027,(R Z5606 u29 29),Z1027,Z1027⟩,⟨Z1987,(R (R Z6996 u34 34) u98 98),Z1987,Z1987⟩,Z2833,Z3793⟩,⟨⟨(R u96 Z1241 96),Z5803,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2159 u10 10),Z7535,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3101,Z4339⟩⟩,⟨⟨⟨Z336,(R Z5062 u29 29),Z336,Z336⟩,⟨(R u96 Z1546 96),Z6384,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),(R (R Z7765 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3378⟩,⟨⟨Z777,Z5417,Z777,Z777⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6698,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u114 (R u113 Z2555 113) 114),Z3617⟩,⟨⟨(R u21 Z1102 21),Z5671,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2014,Z7020,Z2014,Z2014⟩,Z2890,Z3831⟩,⟨⟨(R Z1333 u10 10),Z5836,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u75 Z2224 75),(R (R Z7591 u34 34) u98 98),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3163,(R Z4523 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z4695,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1390,Z5956,Z1390,Z1390⟩,⟨(R u48 Z2259 48),Z7697,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3228⟩,⟨⟨Z404,(R Z5147 u29 29),Z404,Z404⟩,⟨(R u96 Z1602 96),Z6520,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2406 48),Z3455⟩,⟨⟨(R u114 Z924 114),Z5484,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1871,(R (R Z6843 u34 34) u98 98),Z1871,Z1871⟩,Z2674,Z3679⟩,⟨⟨(R u21 Z1164 21),(R Z5733 u29 29),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2047 48),Z7141,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3005,Z3875⟩⟩,⟨⟨⟨Z259,Z4776,Z259,Z259⟩,⟨(R u32 Z1426 32),Z6084,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2307,(R (R Z7735 u34 34) u98 98),Z2307,Z2307⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z5259 u29 29),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1643 96),Z6582,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2457 48),Z3514⟩,⟨⟨Z993,Z5550,Z993,Z993⟩,⟨Z1948,Z6983,Z1948,Z1948⟩,Z2787,Z3759⟩,⟨⟨(R u32 Z1210 32),Z5760,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7522 u34 34) u98 98),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R (R Z3051 u115 115) u121 121),Z4131⟩⟩,⟨⟨⟨Z300,Z4875,Z300,Z300⟩,⟨(R (R Z1513 u77 77) u85 85),Z6158,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2342,(R (R Z7751 u34 34) u98 98),Z2342,Z2342⟩,Z3325⟩,⟨⟨(R u13 Z679 13),Z5362,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6652,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u112 Z2480 112),Z3561⟩,⟨⟨Z1037,Z5624,Z1037,Z1037⟩,⟨Z1991,(R (R Z7000 u34 34) u98 98),Z1991,Z1991⟩,(R Z2838 u115 115),Z3810⟩,⟨⟨(R u96 Z1247 96),Z5812,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u74 Z2172 74),Z7544,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3108,Z4367⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5101,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1556 96),(R (R Z6412 u34 34) u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),Z7776,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5430,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1828,Z6720,Z1828,Z1828⟩,Z2645,Z3644⟩,⟨⟨Z1121,Z5692,Z1121,Z1121⟩,⟨Z2019,Z7033,Z2019,Z2019⟩,Z2958,Z3853⟩,⟨⟨(R u74 Z1341 74),Z5852,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u75 Z2228 75),(R (R Z7595 u34 34) u98 98),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3176,(R Z4539 u29 29)⟩⟩⟩,⟨⟨⟨⟨Z185,Z4719,Z185,Z185⟩,⟨(R u75 Z1398 75),Z6018,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u112 Z2273 112),Z7704,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3236⟩,⟨⟨(R u74 Z501 74),(R Z5197 u29 29),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1606 96),(R (R Z6540 u34 34) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2410 48),Z3462⟩,⟨⟨Z941,Z5505,Z941,Z941⟩,⟨(R (R Z1896 u5 5) u53 53),Z6856,(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,Z2749,Z3701⟩,⟨⟨Z1181,(R Z5738 u29 29),Z1181,Z1181⟩,⟨(R u112 Z2061 112),Z7157,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3020 u51 51) u57 57),Z3879⟩⟩,⟨⟨⟨Z266,Z4817,Z266,Z266⟩,⟨(R u96 Z1440 96),Z6118,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2312,(R (R Z7739 u34 34) u98 98),Z2312,Z2312⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z586 u10 10) u11 11),(R Z5263 u29 29),(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u96 Z1647 96),Z6606,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 Z2462 48),Z3521⟩,⟨⟨Z1014,Z5577,Z1014,Z1014⟩,⟨Z1958,Z6987,Z1958,Z1958⟩,Z2807,Z3763⟩,⟨⟨(R u32 Z1218 32),Z5779,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7526 u34 34) u98 98),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3061,Z4195⟩⟩,⟨⟨⟨Z320,(R Z4926 u29 29),Z320,Z320⟩,⟨(R (R Z1517 u77 77) u85 85),Z6360,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R Z2346 u77 77),(R (R Z7755 u34 34) u98 98),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3331⟩,⟨⟨(R Z721 u77 77),Z5386,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1770,Z6668,Z1770,Z1770⟩,(R u112 Z2484 112),Z3568⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5630,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1999,Z7007,Z1999,Z1999⟩,Z2864,Z3821⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),Z5816,(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2201,Z7558,Z2201,Z2201⟩,Z3134,Z4395⟩⟩,⟨⟨⟨Z359,(R Z5116 u29 29),Z359,Z359⟩,⟨(R u96 Z1560 96),Z6432,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),Z7782,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5440,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1844 u34 34),(R (R Z6796 u34 34) u98 98),(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R (R Z2649 u50 50) u51 51),Z3656⟩,⟨⟨(R Z1142 u85 85),(R Z5712 u29 29),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2024,(R (R Z7118 u34 34) u98 98),Z2024,Z2024⟩,(R (R Z2968 u50 50) u57 57),Z3861⟩,⟨⟨(R u74 Z1353 74),Z5863,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u75 Z2233 75),Z7603,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3184,Z4587⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24453 ok24453)
