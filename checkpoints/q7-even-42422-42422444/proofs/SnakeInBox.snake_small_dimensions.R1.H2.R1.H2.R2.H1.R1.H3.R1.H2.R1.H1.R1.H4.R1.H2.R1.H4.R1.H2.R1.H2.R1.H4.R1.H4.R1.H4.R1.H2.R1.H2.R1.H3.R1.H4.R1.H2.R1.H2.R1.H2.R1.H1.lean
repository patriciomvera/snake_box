import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s37695 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3424553) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 8043735266125826129950) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035269) (lf 141297579507738) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925351) (lf 8560172033800502018062) (lf 1925351) (lf 1925351))) (node (node (lf 1207006484530167821) (lf 3162467) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 104465417232550) (lf 7600896323561772761134) (lf 104465417232550) (lf 104465417232550)) (node (lf 114363102478478) (lf 115459526115398) (lf 114363102478478) (lf 114363102478478)) (node (lf 7584161873) (lf 9003056027753991962650) (lf 7584161873) (lf 7584161873))) (node (node (lf 7674566190327676371080) (lf 6420169578360718196752) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819292327) (lf 8855365006862502707272) (lf 12819292327) (lf 12819292327)) (node (lf 65426915254343) (lf 7748371176069194350600) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440393833) (lf 9003056034351061729318) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120409073901723) (lf 9371927857734559154200) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292335) (lf 1157532865501102088) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 7231871351402665394188) (lf 1810525) (lf 1810525)) (lf 1056893))) (node (node (node (lf 13221798021) (lf 3506491) (lf 13221798021) (lf 13221798021)) (node (lf 89464347826477860678565896) (lf 9150368779262130241576) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 181425459003467) (lf 1125988427864424474) (lf 181425459003467) (lf 181425459003467)) (node (lf 16577781927) (lf 9002956941965119864846) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046280383705464964) (lf 3342703) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702673) (lf 9298086850338686091310) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 1157552661676752978) (lf 14027448465) (lf 14027448465)) (node (lf 66528306159701) (lf 7748515306650433257508) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 98966516727940) (lf 7527046280379342618640) (lf 98966516727940) (lf 98966516727940)) (node (lf 12416622761) (lf 9371873843126332932172) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 9076680864566774104072) (lf 5973401625) (lf 5973401625)) (node (lf 68727732068443) (lf 8560235113882099269700) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 14832345229) (lf 7895990175650529263644) (lf 14832345229) (lf 14832345229)) (node (lf 1564833) (lf 738678858970333196) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 945832893065248780) (lf 16980353237) (lf 16980353237)) (lf 3514795))) (node (node (node (lf 110510650499207) (lf 3211591) (lf 110510650499207) (lf 110510650499207)) (node (lf 8560118005452542083208) (lf 9371864816135868874792) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 42336231399437) (lf 1157560355171254308) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835670185) (lf 9076536759274302636058) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96216999387271) (lf 3408249) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325524299813) (lf 9371873829932193398836) (lf 64325524299813) (lf 64325524299813)) (node (lf 6107619411) (lf 7231754255613330292744) (lf 6107619411) (lf 6107619411)) (node (lf 139104664330421) (lf 8560235096289913225252) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117658348617862) (lf 9150422809263519252496) (lf 117658348617862) (lf 117658348617862)) (node (lf 16845856923) (lf 9371927890719907987540) (lf 16845856923) (lf 16845856923)) (node (lf 1794139) (lf 9076897037348888281096) (lf 1794139) (lf 1794139)) (node (lf 1144052860663447770) (lf 1108000964973576262) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 270365) (lf 9372026939125384740892) (lf 270365) (lf 270365)) (node (lf 46734412161093) (lf 1157562552583929868) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 9224470992137856385036) (lf 17114587355) (lf 17114587355)) (lf 3440913))) (node (node (node (lf 7379454317793767399558) (lf 3227987) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915460010125) (lf 8855220876281263800364) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758931085) (lf 1107976776456257574) (lf 13758931085) (lf 13758931085)) (node (lf 16980222125) (lf 9224254827052323602458) (lf 16980222125) (lf 16980222125))) (node (node (lf 26939175854093) (lf 3473789) (lf 26939175854093) (lf 26939175854093)) (node (lf 16443154597) (lf 9372026953419035902006) (lf 16443154597) (lf 16443154597)) (node (lf 134704738771155) (lf 9076437670186895654920) (lf 134704738771155) (lf 134704738771155)) (node (lf 13798732086666477846582) (lf 9224254833649393369126) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 50029859676187) (lf 9372062961325334003728) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058205) (lf 17247551521) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139083) (lf 693631313126834188) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980549821) (lf 9224471026222716846154) (lf 16980549821) (lf 16980549821))) (node (node (lf 99517145063557) (lf 7379517371482252951582) (lf 99517145063557) (lf 99517145063557)) (node (lf 1468220762757857351) (lf 1157552657113350158) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105567) (lf 7748371179367729233934) (lf 2105567) (lf 2105567)) (lf 3408159)))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (node (lf 819750800968704134) (lf 9150566932148176764958) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128106595131529) (lf 1157536165243994138) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908965) (lf 909805195021041678) (lf 1908965) (lf 1908965))) (node (node (lf 95118293049483) (lf 3309923) (lf 95118293049483) (lf 95118293049483)) (node (lf 104465350049934) (lf 9297996778346138517550) (lf 104465350049934) (lf 104465350049934)) (node (lf 5436465229) (lf 141303619682374) (lf 5436465229) (lf 5436465229)) (node (lf 16175145137) (lf 9224470999834437779482) (lf 16175145137) (lf 16175145137))) (node (node (lf 679963) (lf 6346391609265000529936) (lf 679963) (lf 679963)) (node (lf 3825655833) (lf 9371900862525073948744) (lf 3825655833) (lf 3825655833)) (node (lf 12618104422856315822162) (lf 7231871349203642138632) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 113643749955258445950812216) (lf 9224480013630762303526) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 981886983952629915) (lf 6346391615862070296604) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325151) (lf 1157536164036034568) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 8560036924712169029644) (lf 6241869853) (lf 6241869853)) (lf 2105597))) (node (node (node (lf 1171591) (lf 3440961) (lf 1171591) (lf 1171591)) (node (lf 128104447402149) (lf 7600878305864728363048) (lf 128104447402149) (lf 128104447402149)) (node (lf 129207314784459) (lf 882795697723179044) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642281) (lf 9076842997451894620174) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 9371909855430677545006) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 1157562557281550418) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867093) (lf 9224254832549881741348) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116560313417860) (lf 6862972500923845558288) (lf 116560313417860) (lf 116560313417860)) (node (lf 16711622825) (lf 9372062994310682837068) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 1107960283043250184) (lf 8120901705) (lf 8120901705)) (node (lf 69827243696187) (lf 9003056050843736145988) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 52228882915343) (lf 7896044218846057807900) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105533) (lf 882794047046451212) (lf 2105533) (lf 2105533)) (node (lf 16980353181) (lf 1125976880844423180) (lf 16980353181) (lf 16980353181)) (lf 3211529))) (node (node (node (lf 84122371432581) (lf 3342663) (lf 84122371432581) (lf 84122371432581)) (node (lf 163831125229612) (lf 8043744278822639026216) (lf 163831125229612) (lf 163831125229612)) (node (lf 114912724082885) (lf 91270270205990) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150634525732254580904) (lf 7453232287984164061210) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 96217938911371) (lf 3506553) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416622757) (lf 9372026952319524274228) (lf 12416622757) (lf 12416622757)) (node (lf 120410953392339) (lf 8559919828922833928200) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117027413064843444) (lf 9003056033251550101540) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1253401) (lf 8043681215233716191248) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 9372026971011221946454) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195859) (lf 6051171644292049518604) (lf 67626341195859) (lf 67626341195859)) (node (lf 1135045110511911098) (lf 1126027458379579462) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1319069) (lf 7379454321087469649950) (lf 1319069) (lf 1319069)) (node (lf 178126521434181) (lf 1157515273717448718) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967038111) (lf 7231817309306648477710) (lf 14967038111) (lf 14967038111)) (lf 3391763))) (node (node (node (lf 13624254603) (lf 3424597) (lf 13624254603) (lf 13624254603)) (node (lf 846773498580074636) (lf 8855364991469339918380) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523139655) (lf 107762944622660) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135039063197843628) (lf 1098962979258941466) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 44533509398537) (lf 3383707) (lf 44533509398537) (lf 44533509398537)) (node (lf 11437512784544570728486) (lf 9371864826031473524794) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14832804051) (lf 7231817306008113594376) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672183) (lf 1098969576328708134) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3959676955) (lf 8043492068447412797464) (lf 3959676955) (lf 3959676955)) (node (lf 16980091037) (lf 1157502079175065608) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356811) (lf 9002704739286475030540) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827243728991) (lf 9224416987425234813010) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1026915284316102788) (lf 8043618172535514284062) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1646665) (lf 1125988427059118094) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 9224110705267177717774) (lf 2105565) (lf 2105565)) (lf 3178789)))) (node (node (node (node (lf 1122437) (lf 3391789) (lf 1122437) (lf 1122437)) (node (lf 1035927981531652230) (lf 9372062969021915398174) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972891882211803272) (lf 1157540563290570778) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2007269) (lf 1107963581578133518) (lf 2007269) (lf 2007269))) (node (node (lf 112709673787525) (lf 3260777) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583703087) (lf 9150485876150976970798) (lf 7583703087) (lf 7583703087)) (node (lf 7583965261) (lf 945866983227408458) (lf 7583965261) (lf 7583965261)) (node (lf 7986913395) (lf 7453232293481722200100) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295474329) (lf 7526983229984559317008) (lf 14295474329) (lf 14295474329)) (node (lf 8120639541) (lf 9298122893429356281928) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068499) (lf 8560036922513145774088) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302812360920) (lf 1098986069003124804) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 51129237069837) (lf 9371657643955939688476) (lf 51129237069837) (lf 51129237069837)) (node (lf 499769) (lf 1157559253780561928) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 882782497476739084) (lf 8389369933) (lf 8389369933)) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 3547567) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402121) (lf 9371783751342576058408) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058124478226456770) (lf 909817295487451172) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1621357445551554600) (lf 9224480000436622770190) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 43433863667727) (lf 3195253) (lf 43433863667727) (lf 43433863667727)) (node (lf 8855234388183685070992) (lf 9150666020136072118318) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728595) (lf 1157560360539963508) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681428) (lf 1098968476817080356) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12282175623) (lf 7895990169053459496976) (lf 12282175623) (lf 12282175623)) (node (lf 4228341787) (lf 9298140911126400680014) (lf 4228341787) (lf 4228341787)) (node (lf 14564384969) (lf 9002920909869565952008) (lf 14564384969) (lf 14564384969)) (node (lf 13946306041455445950522) (lf 9224480030123436720196) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 10671579279) (lf 8043699236229295472668) (lf 10671579279) (lf 10671579279)) (node (lf 1450145) (lf 909815644810723340) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 8560235083095773691916) (lf 6376087583) (lf 6376087583)) (lf 3244301))) (node (node (node (lf 92919001391241) (lf 3195211) (lf 92919001391241) (lf 92919001391241)) (node (lf 19998916654) (lf 9150666016837537234984) (lf 19998916654) (lf 19998916654)) (node (lf 13758980293) (lf 945847186716147745) (lf 13758980293) (lf 13758980293)) (node (lf 1925323) (lf 9076545766473557393434) (lf 1925323) (lf 1925323))) (node (node (lf 6420178585566483398790) (lf 3244411) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548469) (lf 9150485880549023481910) (lf 1548469) (lf 1548469)) (node (lf 119861130453186) (lf 6051171642093026263048) (lf 119861130453186) (lf 119861130453186)) (node (lf 69827109511255) (lf 9224471005331995918372) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1253513) (lf 9371864802941729341456) (lf 1253513) (lf 1253513)) (node (lf 8389107765) (lf 9372063002007264231514) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694859) (lf 7748272099076415275020) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084797) (lf 8560235117180634153034) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 29140078370853) (lf 7527046288075924013086) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 1157532865903755278) (lf 125908377247941) (lf 125908377247941)) (node (lf 778329) (lf 8559982882616152113166) (lf 778329) (lf 778329)) (lf 3490073))) (node (node (node (lf 909811796654784651) (lf 3318163) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 4228243495) (lf 9372080991117006307372) (lf 4228243495) (lf 4228243495)) (node (lf 5302214671) (lf 1157540566109143108) (lf 5302214671) (lf 5302214671)) (node (lf 8523751471) (lf 8560199061995336056858) (lf 8523751471) (lf 8523751471))) (node (node (lf 82209907429036952849055752) (lf 1144024269602144328) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16577405111) (lf 9371873833230728282170) (lf 16577405111) (lf 16577405111)) (node (lf 14564368581) (lf 8559982879317617229832) (lf 14564368581) (lf 14564368581)) (node (lf 140204310192311) (lf 8560199068592405823526) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 87421711769739) (lf 9371765728147973521432) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228309039) (lf 1157509775756574728) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855771) (lf 7231862344203410636812) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711704186634616894) (lf 9224471042715391262824) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 30239724216359) (lf 9371846796239801221150) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 747682203089248282) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777825) (lf 7748380186566983991310) (lf 1777825) (lf 1777825)) (lf 3309861)))) (node (node (node (node (lf 11074117765) (lf 3506485) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 7379481348182792060968) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 1107970178647597082) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 9002920913168100835342) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 3244399) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703081) (lf 7896134300734210031662) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 1157559258209747018) (lf 7583965201) (lf 7583965201)) (node (lf 7986896979) (lf 9076545771971115532324) (lf 7986896979) (lf 7986896979))) (node (node (lf 12147990661) (lf 6346436645261274316816) (lf 12147990661) (lf 12147990661)) (node (lf 12416639157) (lf 9372026963314640552008) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568621101266) (lf 882780298453483528) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2056315) (lf 8560199085085080240196) (lf 2056315) (lf 2056315))) (node (node (lf 10537361549) (lf 6420241642551826022428) (lf 10537361549) (lf 10537361549)) (node (lf 96718788214909369626001440) (lf 1157562552315494408) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 9002893890470824935436) (lf 14832853197) (lf 14832853197)) (lf 3350935))) (node (node (node (lf 1188989886728896521) (lf 3260741) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 128105521160329) (lf 8855337967672552390696) (lf 128105521160329) (lf 128105521160329)) (node (lf 8634058124478159274122) (lf 945846090358997028) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108474212521) (lf 7453223280784909303834) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 87420906365067) (lf 3211639) (lf 87420906365067) (lf 87420906365067)) (node (lf 1523892) (lf 9372080992216517935150) (lf 1523892) (lf 1523892)) (node (lf 63228026200147) (lf 5239505895649074839560) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104933028053) (lf 8560199067492894195748) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429708423) (lf 7379517363785671557136) (lf 14429708423) (lf 14429708423)) (node (lf 12685107355) (lf 9372026966613175435342) (lf 12685107355) (lf 12685107355)) (node (lf 16711885013) (lf 9076743914961557405704) (lf 16711885013) (lf 16711885013)) (node (lf 139105067032763) (lf 1107996566926999622) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14966579343) (lf 8855419025868775440412) (lf 14966579343) (lf 14966579343)) (node (lf 1614019) (lf 1157552656979132428) (lf 1614019) (lf 1614019)) (node (lf 6375989279) (lf 9003056020057410568204) (lf 6375989279) (lf 6375989279)) (lf 3244303))) (node (node (node (lf 6198790635083801870468) (lf 3391821) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11068316686594672459788) (lf 9372080988917983051816) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13758980237) (lf 1157552658723962918) (lf 13758980237) (lf 13758980237)) (node (lf 16980517069) (lf 7748515301152875118618) (lf 16980517069) (lf 16980517069))) (node (node (lf 7600842271574581174406) (lf 3375485) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 2007221) (lf 9371900852629469298742) (lf 2007221) (lf 2007221)) (node (lf 12544200349672429731908) (lf 7453124191697502322696) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69826975260727) (lf 7748515307749944885286) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14563877001) (lf 9371900831738748370960) (lf 14563877001) (lf 14563877001)) (node (lf 12685107373) (lf 9372081028500401651824) (lf 12685107373) (lf 12685107373)) (node (lf 104575551798932480008470554) (lf 9224011624975863758860) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599029) (lf 9003056054142271029322) (lf 16980599029) (lf 16980599029))) (node (node (lf 160532187643941) (lf 7600842271570151194654) (lf 160532187643941) (lf 160532187643941)) (node (lf 8412670170696942895236) (lf 1157536164438687758) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 663585) (lf 6125057700878335901710) (lf 663585) (lf 663585)) (lf 3473693))) (node (node (node (lf 42334217707533) (lf 3473761) (lf 42334217707533) (lf 42334217707533)) (node (lf 385039) (lf 7600878309163263246382) (lf 385039) (lf 385039)) (node (lf 114912858300559) (lf 1157560357318737988) (lf 114912858300559) (lf 114912858300559)) (node (lf 201219084517422) (lf 8560235090792355086362) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 97316510998665) (lf 1144052856904466556) (lf 97316510998665) (lf 97316510998665)) (node (lf 16577454263) (lf 9372026955618059157562) (lf 16577454263) (lf 16577454263)) (node (lf 16443416773) (lf 6125057697579801018376) (lf 16443416773) (lf 16443416773)) (node (lf 1144050661371592886) (lf 8560235097389424853030) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 120407060603019) (lf 7896134288639582126104) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819325111) (lf 1157516372826439688) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 8560027917512914272268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153061709118423230)) (node (node (lf 161631833538599) (lf 8043708244528061857822) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259986953) (lf 1157532866709061658) (lf 57729259986953) (lf 57729259986953)) (node (lf 2900082) (lf 9224119712466432475150) (lf 2900082) (lf 2900082)) (lf 3227943))))) (node (node (node (node (node (lf 1138821) (lf 3457321) (lf 1138821) (lf 1138821)) (node (lf 127004935774343) (lf 9371900839435329765406) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912455598217) (lf 909811792090505242) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892547) (lf 9002893891570336563214) (lf 1892547) (lf 1892547))) (node (node (lf 86321394720907) (lf 3195235) (lf 86321394720907) (lf 86321394720907)) (node (lf 96768768655502) (lf 7896044228741662457902) (lf 96768768655502) (lf 96768768655502)) (node (lf 999913480378728590) (lf 141301337702470) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 7584161841) (lf 9076843004048964386842) (lf 7584161841) (lf 7584161841))) (node (node (lf 7674638256168252850316) (lf 6862891436130552741904) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577454263) (lf 9150512912042392404040) (lf 16577454263) (lf 16577454263)) (node (lf 52232641470535) (lf 9002749773083725561864) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528440393817) (lf 9224416963235979001894) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 120409073868939) (lf 9372026936926361485336) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819292319) (lf 88519813414920) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 747674508655378444) (lf 6241869909) (lf 6241869909)) (lf 1056889))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824421) (lf 9297942731852075089960) (lf 97318121824421) (lf 97318121824421)) (node (lf 181425459019851) (lf 1157562553523453978) (lf 181425459019851) (lf 181425459019851)) (node (lf 135255501365414) (lf 9076743918260092289038) (lf 135255501365414) (lf 135255501365414))) (node (node (lf 7527046286980976582794) (lf 3375473) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686383) (lf 9371873826633658515502) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 1157559258746617938) (lf 14027432137) (lf 14027432137)) (node (lf 66528306159669) (lf 8560172045895129923620) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 116558702772356) (lf 7600833256674315042832) (lf 116558702772356) (lf 116558702772356)) (node (lf 12416622745) (lf 9371900864724097204300) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 9224254817156718952456) (lf 5973385289) (lf 5973385289)) (node (lf 68727732068411) (lf 9002956971651933814852) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 8117414157133615939724) (lf 8855220867485170778140) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105535) (lf 1157515273583230988) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 1044912086343794700) (lf 14832803997) (lf 14832803997)) (lf 3547567))) (node (node (node (lf 92919001325703) (lf 3227975) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034123400) (lf 8855364989270316662824) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12249052440094493458500) (lf 1157562554194542628) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9150666052579048063176) (lf 9224110711864247484442) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113809185431687) (lf 3424633) (lf 113809185431687) (lf 113809185431687)) (node (lf 1387141674337476644) (lf 9371900851529957670964) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 7718232147) (lf 630578719320277000) (lf 7718232147) (lf 7718232147)) (node (lf 1135043461982748884) (lf 9002956954059747770404) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 117659959279768) (lf 9297996761853464100880) (lf 117659959279768) (lf 117659959279768)) (node (lf 1126004373065261210) (lf 9372026969911710318676) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 51133398278219) (lf 9224470989938833129480) (lf 51133398278219) (lf 51133398278219)) (node (lf 1144052860663447738) (lf 1126015363751493702) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 270361) (lf 9372062967922403770396) (lf 270361) (lf 270361)) (node (lf 1459212463857270853) (lf 725164211931660302) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 9224479999337111142412) (lf 14967070879) (lf 14967070879)) (lf 3457297))) (node (node (node (lf 7379454317793767399556) (lf 3277139) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12684992677) (lf 9371729710346070769708) (lf 12684992677) (lf 12684992677)) (node (lf 14832738445) (lf 1157560355305472038) (lf 14832738445) (lf 14832738445)) (node (lf 1135039063198040268) (lf 909811792090808346) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 44531361898509) (lf 3506557) (lf 44531361898509) (lf 44531361898509)) (node (lf 1499191) (lf 9372062982216054931510) (lf 1499191) (lf 1499191)) (node (lf 14564368595) (lf 9224011622776840503304) (lf 14564368595) (lf 14564368595)) (node (lf 13798705064518622036022) (lf 909818389160575014) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 3959660571) (lf 9372080975723843518480) (lf 3959660571) (lf 3959660571)) (node (lf 16980091061) (lf 141300800765985) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066955) (lf 7453178237092054122508) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445872513900345000124) (lf 9224480033421971603530) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99517413499013) (lf 8043600158137004769310) (lf 99517413499013) (lf 99517413499013)) (node (lf 179225630408775) (lf 1157559254183215118) (lf 179225630408775) (lf 179225630408775)) (node (lf 1826977) (lf 8560027918612425900046) (lf 1826977) (lf 1826977)) (lf 3440927)))) (node (node (node (node (lf 1597579) (lf 3260715) (lf 1597579) (lf 1597579)) (node (lf 1035927981531660455) (lf 9298140884738121613342) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128107132035209) (lf 945840589646340122) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 945833992576876558) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093899) (lf 3342691) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288719405) (lf 9371783754641110941742) (lf 3288719405) (lf 3288719405)) (node (lf 7583965263) (lf 141303753916486) (lf 7583965263) (lf 7583965263)) (node (lf 16174948529) (lf 9224480007033692536858) (lf 16174948529) (lf 16174948529))) (node (node (lf 18388500506) (lf 6420178585559972954128) (lf 18388500506) (lf 18388500506)) (node (lf 8120639543) (lf 8043744296414825070664) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415315) (lf 747672309632122888) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 909834881834991684) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 981886983818403978) (lf 6862900449926877265948) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 516157) (lf 945844441561317384) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 9002758782482003574796) (lf 6241820749) (lf 6241820749)) (lf 2105593))) (node (node (node (lf 11208351879) (lf 3473729) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824393) (lf 8855256902879259574312) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410282221707) (lf 1157532867380150308) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129453998121) (lf 9224416950041839468558) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25840603766799) (lf 3482023) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879653521) (lf 8855419035764380090414) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 1157559260223012968) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 909817289648947236) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10671562887) (lf 7379481334988652527632) (lf 10671562887) (lf 10671562887)) (node (lf 16711622809) (lf 9372081008709192351820) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 1125974681821167624) (lf 5973286937) (lf 5973286937)) (node (lf 69827243499579) (lf 9076843027138708570180) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10551960982613844549658) (lf 8043618171436002656284) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1515697) (lf 1157532865769537548) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 7748542315054057996300) (lf 6376087639) (lf 6376087639)) (lf 3293449))) (node (node (node (lf 92918464454789) (lf 3457353) (lf 92918464454789) (lf 92918464454789)) (node (lf 163831125229612) (lf 8855401018067335692328) (lf 163831125229612) (lf 163831125229612)) (node (lf 14027432139) (lf 141298384814118) (lf 14027432139) (lf 14027432139)) (node (lf 9150666052579047833768) (lf 7748380193164053757978) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113810124955787) (lf 3187075) (lf 113810124955787) (lf 113810124955787)) (node (lf 1515701) (lf 9372062981116543303732) (lf 1515701) (lf 1515701)) (node (lf 981902380739748034) (lf 9002641686692668473352) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1135041811574325428) (lf 9076843009546522525732) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1261056277933719577) (lf 9371846788543219826704) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8389107771) (lf 9372062999808240975958) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905947) (lf 6124958620587021942796) (lf 52232909905947) (lf 52232909905947)) (node (lf 1144052309766652090) (lf 1108019656671526982) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1319065) (lf 8043537107742221467678) (lf 1319065) (lf 1319065)) (node (lf 178126521466949) (lf 747686058359308302) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587343) (lf 693632412638461966) (lf 17114587343) (lf 17114587343)) (lf 3408153))) (node (node (node (lf 10403045515) (lf 3490133) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 9371873825534146887724) (lf 1433647) (lf 1433647)) (node (lf 52232104534087) (lf 141300398080068) (lf 52232104534087) (lf 52232104534087)) (node (lf 1135035764260307116) (lf 1107970178647900186) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 82208726765350394861289480) (lf 3539327) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1396180759832100919) (lf 8043708259921224646714) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 134704470319301) (lf 693629114103578632) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775308983) (lf 1107976775717666854) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6107160603) (lf 7379454317788934766616) (lf 6107160603) (lf 6107160603)) (node (lf 4228341807) (lf 725157614459142152) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356763) (lf 9076491715581447454732) (lf 138003676356763) (lf 138003676356763)) (node (lf 8523833439) (lf 9076897078030818508882) (lf 8523833439) (lf 8523833439))) (node (node (lf 1026919682362613892) (lf 9371783745845017919518) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535120453701) (lf 1157562552718147598) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810593) (lf 7231871352502177021966) (lf 1810593) (lf 1810593)) (lf 3195173)))) (node (node (node (node (lf 11074084997) (lf 3457325) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 6420241649148895789096) (lf 1384489) (lf 1384489)) (node (lf 1044949476249731208) (lf 1157552657918656538) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1876165) (lf 1125977980356050958) (lf 1876165) (lf 1876165))) (node (node (lf 95118293082253) (lf 3309929) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288702993) (lf 9371846805035894243374) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 1157540566511796298) (lf 5436448785) (lf 5436448785)) (node (lf 8255348851) (lf 7748380198661611896868) (lf 8255348851) (lf 8255348851))) (node (node (lf 12147957893) (lf 7600770206279531741200) (lf 12147957893) (lf 12147957893)) (node (lf 3825541145) (lf 9371909869724328706120) (lf 3825541145) (lf 3825541145)) (node (lf 14967038163) (lf 9002758780282980319240) (lf 14967038163) (lf 14967038163)) (node (lf 9445854497302812229816) (lf 1107993268392083524) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164998020239958042) (lf 6346436651858344083484) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 499745) (lf 1107974028146950152) (lf 499745) (lf 499745)) (node (lf 6241755165) (lf 7453367388276404027404) (lf 6241755165) (lf 6241755165)) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 3178821) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168319113) (lf 7600959370658021179432) (lf 101716168319113) (lf 101716168319113)) (node (lf 8043708269824413548682) (lf 1157536165915082788) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621361843598065704) (lf 6125057707475405668378) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1215997190170869775) (lf 3277173) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12550856885) (lf 9298239972726016966702) (lf 12550856885) (lf 12550856885)) (node (lf 50033618231379) (lf 1157562559563251828) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681396) (lf 1107975676206039076) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14429659271) (lf 9297942718657935556624) (lf 14429659271) (lf 14429659271)) (node (lf 8254906427) (lf 9371927887421373104206) (lf 8254906427) (lf 8254906427)) (node (lf 16711885015) (lf 9076707886164538376200) (lf 16711885015) (lf 16711885015)) (node (lf 13946297033705831219258) (lf 945866977925742662) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 14966579355) (lf 9371864809538799108124) (lf 14966579355) (lf 14966579355)) (node (lf 2105521) (lf 1157536164304470028) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 9002956940865608237068) (lf 6376054863) (lf 6376054863)) (lf 3293453))) (node (node (node (lf 110511187435657) (lf 3244363) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 9298239969427482083368) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 945847192018108454) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250187) (lf 9224119719063502241818) (lf 16846250187) (lf 16846250187))) (node (node (lf 7600770206283894702214) (lf 3277179) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443220149) (lf 9371846809433940754486) (lf 16443220149) (lf 16443220149)) (node (lf 1744981) (lf 6124958618387998687240) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 9224480012531250675748) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1777817) (lf 7896134284241535614992) (lf 1777817) (lf 1777817)) (node (lf 8389107757) (lf 9372081016405773746266) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 8559928838321111941132) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658288700) (lf 9002956974950468698186) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1315079681447624741) (lf 8043555122140730982430) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8412670172896167502018) (lf 88520216068110) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778321) (lf 9002704740385986658318) (lf 778321) (lf 778321)) (lf 3375389))) (node (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 3154436111) (lf 7600869301964008489006) (lf 3154436111) (lf 3154436111)) (node (lf 6375989319) (lf 1044942876494856260) (lf 6375989319) (lf 6375989319)) (node (lf 7583948847) (lf 9002920919765170602010) (lf 7583948847) (lf 7583948847))) (node (node (lf 79724190736521) (lf 1144026468625399884) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577405111) (lf 9150566947541339553850) (lf 16577405111) (lf 16577405111)) (node (lf 16443449557) (lf 9002704737087451774984) (lf 16443449557) (lf 16443449557)) (node (lf 135805189939383) (lf 9002920926362240368678) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 102815008792731) (lf 8043618169236979400728) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309023) (lf 738678858701897736) (lf 4228309023) (lf 4228309023)) (node (lf 138003407790235) (lf 738667309400621068) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578889951) (lf 9224480049914646020200) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1324087980348211239) (lf 7600977379558972555294) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729796874311) (lf 747686059164614682) (lf 57729796874311) (lf 57729796874311)) (node (lf 2105553) (lf 8560036925811680657422) (lf 2105553) (lf 2105553)) (lf 3326245)))) (node (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 7527055300772736909352) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 1107974029354909722) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 9076707889463073259534) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552966797) (lf 3260783) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703057) (lf 8043708253324154880046) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 1107996569813041226) (lf 14027448525) (lf 14027448525)) (node (lf 8255332435) (lf 9224119724561060380708) (lf 8255332435) (lf 8255332435))) (node (node (lf 14295474309) (lf 6420223621556246741008) (lf 14295474309) (lf 14295474309)) (node (lf 12416639145) (lf 9298276015816687157320) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 7453367386077380771848) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979507) (lf 9002920942854914785348) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 12684861595) (lf 7527046286976412385308) (lf 12684861595) (lf 12684861595)) (node (lf 1564861) (lf 725157614727577612) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 9076680866765797359628) (lf 16980353243) (lf 16980353243)) (lf 3416479))) (node (node (node (lf 1188989886728962057) (lf 3293509) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 6789194545579406164104) (lf 9150485872852442087464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 1157540563961659428) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 7748371185964799000602) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96216999387275) (lf 3252619) (lf 96216999387275) (lf 96216999387275)) (node (lf 1523894) (lf 9371765743541136310324) (lf 1523894) (lf 1523894)) (node (lf 6107603027) (lf 5682227753418909384712) (lf 6107603027) (lf 6107603027)) (node (lf 139104933028021) (lf 9002920925262728740900) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429905055) (lf 9371765723749927010320) (lf 14429905055) (lf 14429905055)) (node (lf 16845873339) (lf 9372062995410194464846) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 9224317867551502254088) (lf 14564270233) (lf 14564270233)) (node (lf 140204578791611) (lf 1126010965704917062) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 8191210140627843104910) (lf 9150566931048665137180) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663171) (lf 1157559254048997388) (lf 1663171) (lf 1663171)) (node (lf 8523603999) (lf 9076842996352382992396) (lf 8523603999) (lf 8523603999)) (lf 3293455))) (node (node (node (lf 7379382255801213173892) (lf 3457357) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 7527055302971760164908) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432133) (lf 1157559255793827878) (lf 14027432133) (lf 14027432133)) (node (lf 16980517037) (lf 8560172040397571784730) (lf 16980517037) (lf 16980517037))) (node (node (lf 7600842271574514024582) (lf 3391869) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416622757) (lf 9298140897932261146678) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262711230546) (lf 7748272096877392019464) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 65428660084791) (lf 8560172046994641551398) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1269787) (lf 9298140877041540218896) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 9372081032898448162936) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 6051225687487578062860) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599005) (lf 9076843030437243453514) (lf 16980599005) (lf 16980599005))) (node (node (lf 160532187676709) (lf 7895990176750040891422) (lf 160532187676709) (lf 160532187676709)) (node (lf 8412670172895966150788) (lf 945844441963970574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106390194915959185433296928) (lf 7231862345302922264590) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490077))) (node (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154436111) (lf 7896026214343152943150) (lf 3154436111) (lf 3154436111)) (node (lf 122609439694991) (lf 1157562556342026308) (lf 122609439694991) (lf 122609439694991)) (node (lf 201218144714798) (lf 9002956948562189631514) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 114908697043081) (lf 6420151563962208682000) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499303) (lf 9372062984415078187066) (lf 1499303) (lf 1499303)) (node (lf 9003002018649834406084) (lf 7231862342004387381256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1117028512710705334) (lf 9002956955159259398182) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 120409073885339) (lf 9371873814539030609944) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 882780298318979080) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 9002749775282748817420) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1153061708849987774)) (node (node (lf 100617059377319) (lf 8855364983772758523934) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259970569) (lf 84667093229594) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 882783596988366862) (lf 1892581) (lf 1892581)) (lf 3260711))))) (node (node (node (node (node (lf 1597573) (lf 3162411) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 8043744273325080887326) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906181) (lf 909815645750247450) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925315) (lf 9076680867865308987406) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743115) (lf 3228003) (lf 95117487743115) (lf 95117487743115)) (node (lf 104465417232526) (lf 8043618181331607306286) (lf 104465417232526) (lf 104465417232526)) (node (lf 122059751022734) (lf 127554154201158) (lf 122059751022734) (lf 122059751022734)) (node (lf 13577380161131920359472) (lf 9224416956638909235226) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7674638256168252850312) (lf 7600761199080276983824) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16577388711) (lf 9298086864632337252424) (lf 16577388711) (lf 16577388711)) (node (lf 65427317907539) (lf 9076536749378697986056) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393785) (lf 9076897053841562697766) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 837756402579759242) (lf 9372062965723380514840) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 17114325175) (lf 141296371548168) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 7453232280287582666764) (lf 6241869901) (lf 6241869901)) (lf 1056881))) (node (node (node (lf 1122439) (lf 3375425) (lf 1122439) (lf 1122439)) (node (lf 101716168335525) (lf 9371729708147047514152) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410416455883) (lf 747687708901818404) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 9224317870850037137422) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980775231620) (lf 3408241) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686313) (lf 8855401021365870575662) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 1108000964973576225) (lf 16174948557) (lf 16174948557)) (node (lf 68727329415253) (lf 9002893903664964468772) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 116560313417880) (lf 7895981161854204739600) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711622837) (lf 9371927886321861476428) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 909801896486158344) (lf 8120901717) (lf 8120901717)) (node (lf 68727731871803) (lf 9076743947946906239044) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1302559) (lf 9371729701549977747484) (lf 1302559) (lf 1302559)) (node (lf 1548465) (lf 747686058225090572) (lf 1548465) (lf 1548465)) (node (lf 16980353229) (lf 1098955282677547020) (lf 16980353229) (lf 16980353229)) (lf 3383707))) (node (node (node (lf 110511187370119) (lf 3260743) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034107016) (lf 9150512894450206359592) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12249052440094493458444) (lf 882796797234806822) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9150666052579048063144) (lf 7231871359099246788634) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 96217938927759) (lf 3449251) (lf 96217938927759) (lf 96217938927759)) (node (lf 1387172460931514421) (lf 9371909858729212428340) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 7718264915) (lf 7453115184498247565320) (lf 7718264915) (lf 7718264915)) (node (lf 1135043461982748852) (lf 9076743930354720194596) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 117659959230598) (lf 9371783738148436525072) (lf 117659959230598) (lf 117659959230598)) (node (lf 4094124085) (lf 9372062998708729348180) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978123) (lf 9224479997138087886856) (lf 67626206978123) (lf 67626206978123)) (node (lf 1144052860663316666) (lf 1099005860212703302) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 270353) (lf 9372080982320913285148) (lf 270353) (lf 270353)) (node (lf 1459212463857270853) (lf 1157509776159227918) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038159) (lf 6051225688587089690638) (lf 14967038159) (lf 14967038159)) (lf 3490065))) (node (node (node (lf 9597722763) (lf 3293523) (lf 9597722763) (lf 9597722763)) (node (lf 11611185293) (lf 9371765739143089799212) (lf 11611185293) (lf 11611185293)) (node (lf 8117504253868195217548) (lf 1125991177113255974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135039063198040236) (lf 945840589646643226) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 26939175854089) (lf 3539325) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424767508519) (lf 9372080996614564446262) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330785989) (lf 6051225685288554807304) (lf 121510330785989) (lf 121510330785989)) (node (lf 13798732086116386258998) (lf 945847186716409894) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 6107144219) (lf 8043483061248158040088) (lf 6107144219) (lf 6107144219)) (node (lf 12684992669) (lf 141302814277665) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356819) (lf 7748326142271943819276) (lf 138003676356819) (lf 138003676356819)) (node (lf 2089087) (lf 9003056058540317540434) (lf 2089087) (lf 2089087))) (node (node (lf 125906229502117) (lf 9371765731446508404766) (lf 125906229502117) (lf 125906229502117)) (node (lf 179226167279687) (lf 1107974028549603342) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810649) (lf 9002749776382260445198) (lf 1810649) (lf 1810649)) (lf 3490079)))) (node (node (node (node (lf 106661890015364) (lf 3309867) (lf 106661890015364) (lf 106661890015364)) (node (lf 1035923583082487942) (lf 9371927861033094037534) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107668906121) (lf 945844442769276954) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 1044913185855422478) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835723) (lf 3178857) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719401) (lf 7600959373956556062766) (lf 3288719401) (lf 3288719401)) (node (lf 5436465169) (lf 137449758998598) (lf 5436465169) (lf 5436465169)) (node (lf 132506789224625) (lf 7231871364596804927524) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10537345157) (lf 6862900443329807499280) (lf 10537345157) (lf 10537345157)) (node (lf 3825639465) (lf 8855401035659521736776) (lf 3825639465) (lf 3825639465)) (node (lf 14564384979) (lf 7453232278088559411208) (lf 14564384979) (lf 14564384979)) (node (lf 113643749955257345633878072) (lf 945863679390826564) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 981886983952621706) (lf 7600770212876601507868) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 516153) (lf 1044923633363648520) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 9076545758776975998988) (lf 8389369941) (lf 8389369941)) (lf 2105585))) (node (node (node (lf 1368199) (lf 3506497) (lf 1368199) (lf 1368199)) (node (lf 128104984289447) (lf 9150404808059149271080) (lf 128104984289447) (lf 128104984289447)) (node (lf 129207314800843) (lf 90170758578212) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500509225) (lf 9076897040647423164430) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43432789811215) (lf 3506545) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686377) (lf 9298140893534214635566) (lf 16174686377) (lf 16174686377)) (node (lf 16174948497) (lf 1157560359734657128) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 945846087204782116) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282224793) (lf 7527055287578597376016) (lf 12282224793) (lf 12282224793)) (node (lf 1531963) (lf 8855401038958056620110) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 7748542312855034740744) (lf 8120901657) (lf 8120901657)) (node (lf 67627683373115) (lf 9076897070334237114436) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 86441664369572614550798350) (lf 9371783744745506291740) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 88520081850380) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 8560199054298754662412) (lf 6376087631) (lf 6376087631)) (lf 3326217))) (node (node (node (lf 110510650499205) (lf 3490121) (lf 110510650499205) (lf 110510650499205)) (node (lf 19998818348) (lf 9150548923247225389096) (lf 19998818348) (lf 19998818348)) (node (lf 114912724082829) (lf 909818394999078950) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052578913616040) (lf 8560036932408750424090) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113810124955783) (lf 3195259) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443187381) (lf 8043618185729653817398) (lf 16443187381) (lf 16443187381)) (node (lf 117661972979906) (lf 9224002615577585745928) (lf 117661972979906) (lf 117661972979906)) (node (lf 2023543) (lf 9224416962136467374116) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028833030774792) (lf 7600977371862391160848) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094074925) (lf 9372081014206750490710) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195851) (lf 7231763265011608305676) (lf 67626341195851) (lf 67626341195851)) (node (lf 2072701) (lf 1126034055449444422) (lf 2072701) (lf 2072701))) (node (node (lf 1319057) (lf 6420241643651337650206) (lf 1319057) (lf 1319057)) (node (lf 117111747322053) (lf 1157516373229092878) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587295) (lf 7453178238191565750286) (lf 17114587295) (lf 17114587295)) (lf 3424537))) (node (node (node (lf 13624270987) (lf 3424599) (lf 13624270987) (lf 13624270987)) (node (lf 401455) (lf 9372026947921477763116) (lf 401455) (lf 401455)) (node (lf 5302214727) (lf 909834887673495620) (lf 5302214727) (lf 5302214727)) (node (lf 1135039062795190444) (lf 1125984577425817626) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 82209907429036952849072140) (lf 927848737299611694) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639143) (lf 8855364999165921312826) (lf 12416639143) (lf 12416639143)) (node (lf 14295916741) (lf 7453178234893030866952) (lf 14295916741) (lf 14295916741)) (node (lf 140204310323415) (lf 1125991174495584294) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 50031738740763) (lf 7895981166252251250712) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 1157503178686709768) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855819) (lf 9224065668171392303116) (lf 138003407855819) (lf 138003407855819)) (node (lf 8523833407) (lf 9224471030620763357266) (lf 8523833407) (lf 8523833407))) (node (node (lf 1026919682631049348) (lf 7600959365160463040542) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166964805) (lf 738678859909857306) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777873) (lf 747675608167006222) (lf 1777873) (lf 1777873)) (lf 3227941)))) (node (node (node (node (lf 13221568645) (lf 3391797) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 7527046293573482151976) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874296242312) (lf 1098966830100152346) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1876133) (lf 7748542316153569624078) (lf 1876133) (lf 1876133))) (node (node (lf 112710479126669) (lf 3342697) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703085) (lf 8855355985369596788782) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 1044946175029739594) (lf 7583965257) (lf 7583965257)) (node (lf 7852679251) (lf 8560036937906308562980) (lf 7852679251) (lf 7852679251))) (node (node (lf 14295441541) (lf 7895918111459421437968) (lf 14295441541) (lf 14295441541)) (node (lf 8120639529) (lf 8855419050058031251528) (lf 8120639529) (lf 8120639529)) (node (lf 16577650899) (lf 9076545756577952743432) (lf 16577650899) (lf 16577650899)) (node (lf 9445854497302006923448) (lf 1126007667170000964) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 85837127663781805736280076) (lf 7379454319987958022172) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 466993) (lf 1157560353292206088) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 7748515293456293724172) (lf 8389369885) (lf 8389369885)) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 3195205) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447385737) (lf 7896107275837910876200) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634004080183119200394) (lf 945846087204503585) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404841) (lf 7231862351899992031258) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1216014783430656015) (lf 3309941) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12483739828) (lf 9372026949020989390894) (lf 12483739828) (lf 12483739828)) (node (lf 63227757764691) (lf 1126035157578367094) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724918087124272185396) (lf 1125990074983956516) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 14429905049) (lf 9371729694952907980816) (lf 14429905049) (lf 14429905049)) (node (lf 8254873627) (lf 9150666037728258162766) (lf 8254873627) (lf 8254873627)) (node (lf 14564384921) (lf 8560235080896750436360) (lf 14564384921) (lf 14564384921)) (node (lf 13946306040905085960250) (lf 1044946171204288582) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 122606218076303) (lf 9371900838335818137628) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105505) (lf 945844441829752844) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 9076743917160580661260) (lf 8523604055) (lf 8523604055)) (lf 3326221))) (node (node (node (lf 110512261177481) (lf 3293515) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094009381) (lf 9372026945722454507560) (lf 4094009381) (lf 4094009381)) (node (lf 14832738507) (lf 945847189870624806) (lf 14832738507) (lf 14832738507)) (node (lf 16175161517) (lf 882790194058133530) (lf 16175161517) (lf 16175161517))) (node (node (lf 7600842263877932630150) (lf 3309947) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482917) (lf 9371864823832450269238) (lf 1482917) (lf 1482917)) (node (lf 64327135158341) (lf 7231763262812585050120) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440148023) (lf 882796791127900198) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12416393353) (lf 9150512881256066826256) (lf 12416393353) (lf 12416393353)) (node (lf 8389107741) (lf 9298276037806919712880) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 9002650696090946486284) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227422780) (lf 9076743951245441122378) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1315079681447624741) (lf 6715398556030482104350) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 7822338331541218279556) (lf 141296774201358) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 761945) (lf 9076491716680959082510) (lf 761945) (lf 761945)) (lf 3391773))) (node (node (node (lf 24740957921293) (lf 3408225) (lf 24740957921293) (lf 24740957921293)) (node (lf 385063) (lf 9371756733043346669614) (lf 385063) (lf 385063)) (node (lf 5302181903) (lf 1157552660737228868) (lf 5302181903) (lf 5302181903)) (node (lf 8523472943) (lf 9076707896060143026202) (lf 8523472943) (lf 8523472943))) (node (node (lf 97316511015053) (lf 1144046259834699888) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819292327) (lf 9298140900131284402234) (lf 12819292327) (lf 12819292327)) (node (lf 14832804037) (lf 9076491713382424199176) (lf 14832804037) (lf 14832804037)) (node (lf 1144050661371723990) (lf 9076707902657212792870) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 120407194837147) (lf 9371846792941266337816) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228243487) (lf 1157515273314795528) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675210) (lf 7453223273088327909388) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153061709118619870) (lf 9224480056511715786868) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 161631296618535) (lf 8043699237328807100446) (lf 161631296618535) (lf 161631296618535)) (node (lf 57730333745223) (lf 1157516374034399258) (lf 57730333745223) (lf 57730333745223)) (node (lf 1712289) (lf 9002758783581515202574) (lf 1712289) (lf 1712289)) (lf 3162407)))) (node (node (node (node (lf 1351813) (lf 3424567) (lf 1351813) (lf 1351813)) (node (lf 57727112224777) (lf 7600842277067709333544) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033081294923) (lf 1107970179386490906) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577798375) (lf 9224281842053018107918) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 3285391) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702701) (lf 8855364992568851546158) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 1157560357721391178) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 882795691616272420) (lf 2007157) (lf 2007157))) (node (node (lf 14295670941) (lf 7379454313390888255504) (lf 14295670941) (lf 14295670941)) (node (lf 12416639129) (lf 9372062992111659581512) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 7748515291257270468616) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979483) (lf 9076707919149887209540) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 121506572230797) (lf 7527055294175667142684) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564857) (lf 725164211797442572) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 9224254819355742208012) (lf 14832853149) (lf 14832853149)) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 3342661) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118009301034123428) (lf 9298059825442386935848) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388921925) (lf 1157552658589745188) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803241) (lf 8560027925209495666714) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113809185431691) (lf 3277175) (lf 113809185431691) (lf 113809185431691)) (node (lf 1482805) (lf 9371846808334429126708) (lf 1482805) (lf 1482805)) (node (lf 7718215763) (lf 6051162634893771505672) (lf 7718215763) (lf 7718215763)) (node (lf 136905641205973) (lf 9076707901557701165092) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429905031) (lf 7896044212248988041232) (lf 14429905031) (lf 14429905031)) (node (lf 12819325083) (lf 9372081009808703979598) (lf 12819325083) (lf 12819325083)) (node (lf 16711884953) (lf 9003056017858387312648) (lf 16711884953) (lf 16711884953)) (node (lf 140204578660539) (lf 1044950569250865222) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1318945) (lf 9298140883638609985564) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 1107974028415385612) (lf 1728707) (lf 1728707)) (node (lf 14967070935) (lf 9224416948942327840780) (lf 14967070935) (lf 14967070935)) (lf 3326223))) (node (node (node (lf 7379454313395251101828) (lf 3162451) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686309) (lf 7600842279266732589100) (lf 11879686309) (lf 11879686309)) (node (lf 14027432077) (lf 1107976775717404705) (lf 14027432077) (lf 14027432077)) (node (lf 16174915757) (lf 9002893898167406329882) (lf 16174915757) (lf 16174915757))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 16443187381) (lf 9371927874227233570870) (lf 16443187381) (lf 16443187381)) (node (lf 12544308438262711230532) (lf 8559928836122088685576) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69826975031351) (lf 9002893904764476096550) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2080612379) (lf 9371927853336512643088) (lf 2080612379) (lf 2080612379)) (node (lf 16980091067) (lf 88520082333708) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439179) (lf 6125012663782550487052) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598973) (lf 9224416983027188301898) (lf 16980598973) (lf 16980598973))) (node (node (lf 99517413531813) (lf 9371729702649489375262) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834058006599) (lf 1157540562485264398) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827037) (lf 738668408912248846) (lf 1827037) (lf 1827037)) (lf 3522845))) (node (node (node (lf 1206988891270283277) (lf 3514795) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 97318524477583) (lf 9150404811357684154414) (lf 97318524477583) (lf 97318524477583)) (node (lf 122059751022794) (lf 111061479538758) (lf 122059751022794) (lf 122059751022794)) (node (lf 201219084238894) (lf 9076743924857162055706) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 114910844559501) (lf 7895891089861657165840) (lf 114910844559501) (lf 114910844559501)) (node (lf 16577388711) (lf 8855355999663247949896) (lf 16577388711) (lf 16577388711)) (node (lf 1761367) (lf 738665110377365512) (lf 1761367) (lf 1761367)) (node (lf 1144050110474928310) (lf 9076743931454231822374) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 102815008776331) (lf 9371900836136794882072) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325087) (lf 882794046778015752) (lf 12819325087) (lf 12819325087)) (node (lf 9224362949183415074970) (lf 9076536751577721241612) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2105473)) (node (node (lf 96218610196615) (lf 9150512888952648220702) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485877768) (lf 88521021374490) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925349) (lf 7453367389375915655182) (lf 1925349) (lf 1925349)) (lf 3309863))))) (node (node (node (node (node (lf 1138823) (lf 3195179) (lf 1138823) (lf 1138823)) (node (lf 127005875298439) (lf 8855419026968287068190) (lf 127005875298439) (lf 127005875298439)) (node (lf 119310502109321) (lf 909811795781828634) (lf 119310502109321) (lf 119310502109321)) (node (lf 128658297356482) (lf 9224254820455253835790) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 112709673787531) (lf 3260771) (lf 112709673787531) (lf 112709673787531)) (node (lf 855780697969049742) (lf 8855274920576303972398) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122059683872910) (lf 141302814277702) (lf 122059683872910) (lf 122059683872910)) (node (lf 16175145169) (lf 9076897047244492931098) (lf 16175145169) (lf 16175145169))) (node (node (lf 7674638256168252833928) (lf 7895909104260166680592) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655861) (lf 9371873840927309676616) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003847) (lf 9224110701968642834440) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528305946681) (lf 9224471006431507546150) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 981871590655615114) (lf 9372080980121890029592) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819226783) (lf 909815644542287880) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 7748380185467472363532) (lf 8389369947) (lf 8389369947)) (lf 2105599))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 7379517376979811090472) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813212455051) (lf 1157516374705487908) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642313) (lf 9003056021156922195982) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046286980976582788) (lf 3441009) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879686289) (lf 9150548926545760272430) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 1157560358258262098) (lf 14027432081) (lf 14027432081)) (node (lf 64329148440629) (lf 9076680879959936892964) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 116560313385092) (lf 6715398548333900709904) (lf 116560313385092) (lf 116560313385092)) (node (lf 12416524441) (lf 9372026965513663807564) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 945830694041993224) (lf 5973385241) (lf 5973385241)) (node (lf 69827243696219) (lf 9224317900536851087428) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 34636696870927) (lf 9371765730346996776988) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548449) (lf 1157516373094875148) (lf 1548449) (lf 1548449)) (node (lf 14832738461) (lf 1107962482066505740) (lf 14832738461) (lf 14832738461)) (lf 3178761))) (node (node (node (lf 110512261111943) (lf 3293511) (lf 110512261111943) (lf 110512261111943)) (node (lf 3959808045) (lf 9371873823335123632168) (lf 3959808045) (lf 3959808045)) (node (lf 12249052440094493409292) (lf 1157532867514368038) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8855486620552901755048) (lf 747682205236772890) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113811198713999) (lf 3473785) (lf 113811198713999) (lf 113811198713999)) (node (lf 11363716799950966136868) (lf 9371927873127721943092) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12470512453668972429395) (lf 7748263089678137262088) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1135043461982617780) (lf 9224317882944665042980) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 117659959279750) (lf 7600959357463881646096) (lf 117659959279750) (lf 117659959279750)) (node (lf 4094124077) (lf 9150666042126304673878) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905995) (lf 5682236762817187397644) (lf 52232909905995) (lf 52232909905995)) (node (lf 9372081034554964132026) (lf 1108013059601662022) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1319071) (lf 6346436652957855711262) (lf 1319071) (lf 1319071)) (node (lf 178125984563269) (lf 738678859104550926) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587351) (lf 6125012664882062114830) (lf 17114587351) (lf 17114587351)) (lf 3358995))) (node (node (node (lf 10403029131) (lf 3391829) (lf 10403029131) (lf 10403029131)) (node (lf 12684992653) (lf 9371846803936382615596) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 1157562554328760358) (lf 1695823) (lf 1695823)) (node (lf 1080992568731861164) (lf 1044919782925189146) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 44531361898505) (lf 3359103) (lf 44531361898505) (lf 44531361898505)) (node (lf 65425170161703) (lf 8043699252721969889338) (lf 65425170161703) (lf 65425170161703)) (node (lf 134705007206611) (lf 6125012661583527231496) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672215) (lf 1044926379994955814) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50031738724379) (lf 7895918115857467949080) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 141303619682337) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066907) (lf 8559982881516640485388) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523833463) (lf 9076843034835289964626) (lf 8523833463) (lf 8523833463))) (node (node (lf 1026919682631073957) (lf 7896044219945569435678) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 179226167328839) (lf 1157560353694859278) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810641) (lf 9076536752677232869390) (lf 1810641) (lf 1810641)) (lf 3522847)))) (node (node (node (node (lf 9463472261) (lf 3326251) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981128999046) (lf 9372026940224896368670) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1044953874766045380) (lf 945840592800858138) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15638241445) (lf 1098956382189174798) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743109) (lf 3211625) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719377) (lf 8855337970971087274030) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 141304022384710) (lf 5436448841) (lf 5436448841)) (node (lf 1153054011328954544) (lf 747687702794911780) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 12147990681) (lf 7379409277394614468624) (lf 12147990681) (lf 12147990681)) (node (lf 3825639449) (lf 9150548940839411433544) (lf 3825639449) (lf 3825639449)) (node (lf 16577667287) (lf 7748380183268449107976) (lf 16577667287) (lf 16577667287)) (node (lf 136905775554793) (lf 1044942872669372484) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286173) (lf 8043492070646436053020) (lf 1286173) (lf 1286173)) (node (lf 516145) (lf 1157552656710696968) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 9224119711366920847372) (lf 6241820701) (lf 6241820701)) (lf 3187075))) (node (node (node (lf 1122313) (lf 3522881) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 9371765736944066543656) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410416439435) (lf 141298250596388) (lf 120410416439435) (lf 120410416439435)) (node (lf 1621361844068098120) (lf 9224470993237368012814) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 43433863553039) (lf 3178869) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686353) (lf 9371927869829187059758) (lf 16174686353) (lf 16174686353)) (node (lf 8855378520966094717072) (lf 1157562558757945448) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727329169461) (lf 1044925280483328036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429708441) (lf 7600842263873569800208) (lf 14429708441) (lf 14429708441)) (node (lf 8254890043) (lf 9371909873022863589454) (lf 8254890043) (lf 8254890043)) (node (lf 14564384981) (lf 8560199052099731406856) (lf 14564384981) (lf 14564384981)) (node (lf 13946306041455445950554) (lf 9224471022924181962820) (lf 13946306041455445950554) (lf 13946306041455445950554))) (node (node (lf 10551960982613844549646) (lf 9371846795140289593372) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105529) (lf 141296639983628) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 9076707888363561631756) (lf 8523604059) (lf 8523604059)) (lf 3178765))) (node (node (node (lf 110512261111941) (lf 3162443) (lf 110512261111941) (lf 110512261111941)) (node (lf 19998916652) (lf 9150566937645734903848) (lf 19998916652) (lf 19998916652)) (node (lf 121509793849541) (lf 1157536166049300518) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056427) (lf 9002758790178584969242) (lf 2056427) (lf 2056427))) (node (node (lf 113811198828687) (lf 3219847) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058213) (lf 8855337975369133785142) (lf 12685058213) (lf 12685058213)) (node (lf 119860996235458) (lf 5682236760618164142088) (lf 119860996235458) (lf 119860996235458)) (node (lf 66528440377431) (lf 9076897052742051069988) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 10330573028833030774792) (lf 7896125277042280857616) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094074909) (lf 9372026973210245202010) (lf 4094074909) (lf 4094074909)) (node (lf 67626341195803) (lf 639588117598289932) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084829) (lf 1126035154961088582) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1351717) (lf 6862963501421172195358) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 882794047180668942) (lf 112713432342661) (lf 112713432342661)) (node (lf 778333) (lf 7748326143371455447054) (lf 778333) (lf 778333)) (lf 3473689))) (node (node (node (lf 13624369291) (lf 3539291) (lf 13624369291) (lf 13624369291)) (node (lf 3288719399) (lf 9372062976718496792620) (lf 3288719399) (lf 3288719399)) (node (lf 43435743043599) (lf 1157536168062566468) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523751503) (lf 7748542322750639390746) (lf 8523751503) (lf 8523751503))) (node (node (lf 82209907429036952849072136) (lf 1144021519950659638) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1515703) (lf 9298086856935755857978) (lf 1515703) (lf 1515703)) (node (lf 16443416787) (lf 7748326140072920563720) (lf 16443416787) (lf 16443416787)) (node (lf 140204310323383) (lf 7748542329347709157414) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6107389979) (lf 7600842268271616311320) (lf 6107389979) (lf 6107389979)) (node (lf 8523341883) (lf 725164211529007112) (lf 8523341883) (lf 8523341883)) (node (lf 120410684874907) (lf 6125057699778824273932) (lf 120410684874907) (lf 120410684874907)) (node (lf 8523800671) (lf 9224480037820018114642) (lf 8523800671) (lf 8523800671))) (node (node (lf 1368103) (lf 8043681222930297585694) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 1157515274522755098) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105561) (lf 7453232281387094294542) (lf 2105561) (lf 2105561)) (lf 3260709)))) (node (node (node (node (lf 1155205) (lf 3424565) (lf 1155205) (lf 1155205)) (node (lf 22542605918217) (lf 8043555127638289121320) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874766045320) (lf 1157559254988521498) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16443547845) (lf 8560199055398266290190) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552868493) (lf 3211631) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670225) (lf 9371864819434403758126) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 1157552661139882058) (lf 5436416017) (lf 5436416017)) (node (lf 8255365235) (lf 9002758795676143108132) (lf 8255365235) (lf 8255365235))) (node (node (lf 14295670937) (lf 8043492064049366286352) (lf 14295670937) (lf 14295670937)) (node (lf 8120639513) (lf 9298239987019668127816) (lf 8120639513) (lf 8120639513)) (node (lf 16577716439) (lf 9224119709167897591816) (lf 16577716439) (lf 16577716439)) (node (lf 9445854496202495295672) (lf 7748542345840383574084) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10478164998020239958028) (lf 8043537106642709839900) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 401441) (lf 1125988426656464904) (lf 401441) (lf 401441)) (node (lf 14832853205) (lf 8560172032700990390284) (lf 14832853205) (lf 14832853205)) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 3227973) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289417) (lf 8043681228427855724584) (lf 128104984289417) (lf 128104984289417)) (node (lf 8634058123378647646346) (lf 945846092506480676) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 128108608430249) (lf 738675005982015514) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1216014783430770703) (lf 3162487) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1491124) (lf 9372062977818008420398) (lf 1491124) (lf 1491124)) (node (lf 5839167571) (lf 1157562559697469558) (lf 5839167571) (lf 5839167571)) (node (lf 13724936101522781667380) (lf 7748542328248197529636) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 12282224775) (lf 9371756716550672252944) (lf 12282224775) (lf 12282224775)) (node (lf 11585104751533025091610) (lf 9298239990318203011150) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564368585) (lf 9002956938666584981512) (lf 14564368585) (lf 14564368585)) (node (lf 139105067163867) (lf 1098989367538040902) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 12819095695) (lf 9371909845535072895004) (lf 12819095695) (lf 12819095695)) (node (lf 9445588753034933305504) (lf 1157540562351046668) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 9224317869750525509644) (lf 6376054815) (lf 6376054815)) (lf 3211535))) (node (node (node (lf 110512261243017) (lf 3342667) (lf 110512261243017) (lf 110512261243017)) (node (lf 3020201997) (lf 9372062974519473537064) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849485) (lf 1157540564095877158) (lf 121509793849485) (lf 121509793849485)) (node (lf 15772262573) (lf 7453367395972985421850) (lf 15772262573) (lf 15772262573))) (node (node (lf 7600842271574581174410) (lf 3342715) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16443154597) (lf 9371873831031705026614) (lf 16443154597) (lf 16443154597)) (node (lf 64327403610181) (lf 639585918575034376) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975260759) (lf 7453367402570055188518) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12416393353) (lf 9371873810140984098832) (lf 12416393353) (lf 12416393353)) (node (lf 12685107381) (lf 9372063014101892137072) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 9076437672385918910476) (lf 67626072629275) (lf 67626072629275)) (node (lf 14020102025498824769596) (lf 9224317903835385970762) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 160531650773029) (lf 7379481342685233922078) (lf 160531650773029) (lf 160531650773029)) (node (lf 8412634141899923931268) (lf 909815644944941070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 729169) (lf 9224065669270903930894) (lf 729169) (lf 729169)) (lf 3440925))) (node (node (node (lf 42333143965709) (lf 3440993) (lf 42333143965709) (lf 42333143965709)) (node (lf 516143) (lf 7379517380278345973806) (lf 516143) (lf 516143)) (node (lf 6375989263) (lf 1157559257807093828) (lf 6375989263) (lf 6375989263)) (node (lf 201219084517454) (lf 9224281848650087874586) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 97316511015049) (lf 1144050657881211000) (lf 97316511015049) (lf 97316511015049)) (node (lf 1564855) (lf 9371927876426256826426) (lf 1564855) (lf 1564855)) (node (lf 16443482325) (lf 9224065665972369047560) (lf 16443482325) (lf 16443482325)) (node (lf 1144050661371723958) (lf 9224281855247157641254) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 102814874558603) (lf 9371864807339775852568) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341855) (lf 747686057956655112) (lf 8523341855) (lf 8523341855)) (node (lf 8191345281055680184474) (lf 7748371178268217606156) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445881521099733975230)) (node (node (lf 161631833489447) (lf 9371864810638310735902) (lf 161631833489447) (lf 161631833489447)) (node (lf 48933166964745) (lf 882794047985975322) (lf 48933166964745) (lf 48933166964745)) (node (lf 9445732885817342951584) (lf 9076545759876487626766) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3211559)))) (node (node (node (node (lf 1613957) (lf 3359035) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678582280) (lf 8855220874082240544808) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 181424653697099) (lf 1157560354500165658) (lf 181424653697099) (lf 181424653697099)) (node (lf 15638257831) (lf 8560235084195285319694) (lf 15638257831) (lf 15638257831))) (node (node (lf 7526974222789667537028) (lf 3309935) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702697) (lf 9150512897748741242926) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 1157562556744679498) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867123) (lf 7453367401470543560740) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14295670917) (lf 6420241635954756255760) (lf 14295670917) (lf 14295670917)) (node (lf 16711622839) (lf 9372081006510169096264) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 9002893888271801679880) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979451) (lf 9224281871739832057924) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12684861581) (lf 7600842270470639566876) (lf 12684861581) (lf 12684861581)) (node (lf 1564849) (lf 1157509776025010188) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 909804095509413900) (lf 14832804045) (lf 14832804045)) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 3162439) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560081976655523119240) (lf 9371846801737359360040) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 51132458688581) (lf 1157559255659610148) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789159081) (lf 9002749782979330211866) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 87420906365063) (lf 3309943) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864357) (lf 9371864822732938641460) (lf 64325255864357) (lf 64325255864357)) (node (lf 63228026216531) (lf 6124949611188743929864) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641074869) (lf 9224281854147646013476) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100066162573446) (lf 8043618164838932889616) (lf 100066162573446) (lf 100066162573446)) (node (lf 16845889723) (lf 9371909876321398472788) (lf 16845889723) (lf 16845889723)) (node (lf 9150562459341049888920) (lf 9076842994153359736840) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 138004481663163) (lf 1098993765584617542) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 270367) (lf 9371927859933582409756) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 1125988426924900364) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 9076897039547911536652) (lf 14967070927) (lf 14967070927)) (lf 3408145))) (node (node (node (lf 7379454317793297612932) (lf 3195219) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879686285) (lf 7895990184446622285868) (lf 11879686285) (lf 11879686285)) (node (lf 14832738501) (lf 1107976778603741222) (lf 14832738501) (lf 14832738501)) (node (lf 15369609389) (lf 9076680874462378754074) (lf 15369609389) (lf 15369609389))) (node (node (lf 9346855575561) (lf 3441021) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443220149) (lf 9150666024534118629430) (lf 16443220149) (lf 16443220149)) (node (lf 119311307530437) (lf 9002650693891923230728) (lf 119311307530437) (lf 119311307530437)) (node (lf 13798732086666477846614) (lf 9076680881059448520742) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 32437673631771) (lf 9372026932528314974224) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 88521021857818) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139091) (lf 7231817308207136849932) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980549853) (lf 9076897073632771997770) (lf 16980549853) (lf 16980549853))) (node (node (lf 95119098552453) (lf 8043591150937750011934) (lf 95119098552453) (lf 95119098552453)) (node (lf 1468220762757857351) (lf 1044923633766301710) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827025) (lf 7453223274187839537166) (lf 1827025) (lf 1827025)) (lf 3359007))) (node (node (node (lf 1207006484530069517) (lf 3539297) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 855780697969049742) (lf 9371765740242601426990) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999913480378728590) (lf 141300800766022) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1974385) (lf 9224317877447106904090) (lf 1974385) (lf 1974385))) (node (node (lf 114910844559497) (lf 5829873768000938803216) (lf 114910844559497) (lf 114910844559497)) (node (lf 2023607) (lf 9371864833728054919240) (lf 2023607) (lf 2023607)) (node (lf 65426915254355) (lf 7453223270889304653832) (lf 65426915254355) (lf 65426915254355)) (node (lf 2039929) (lf 9224317884044176670758) (lf 2039929) (lf 2039929))) (node (node (lf 120407194820747) (lf 9298140881439586730008) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325179) (lf 882780302412906504) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956382669815962) (lf 9224110704167666089996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056895)) (node (node (lf 127005338443943) (lf 9371873817837565493278) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485861384) (lf 84671052955674) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876163) (lf 7748515294555805351950) (lf 1876163) (lf 1876163)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p37695 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xef4267811b030d288e3c4878714461d02815c7ff20560f92856c06b001905e62ce8179034505f61be817d03750c1e1b88307073142ae15281dd047542a63c1851f0b56176a853c51f0f060c2c1b886d507321c2c8428828a12f128c84b5083a106065a852c5e10909428e1d185e1037542860bb800ca13f18341ed509d80ce02822c1c77f0b061cac2ed877111ce21ca84dc1c906b60de41db50998c1e07aa84bc3cd082127b61dc849d0b7e424c4f685f7084a14dc1ed4ba997522eac1db5095879a167c23250938b2e16641ed5091904e0e627c3c5f91f0e09324f6c49d08fd275e4f680af015a275a4f6c9ed01562a32847c23b048a187c108508d87720f62845c1dd04894226033809ca10f1e8c43f50858f3a230a841c5db0faa237443a44b38b0612ca408c8dd102112ce2d584b2a1031ce42bd507f8392169c04d81a28967146c25985db09b221d483ec8dd10cd21ee3d0887b0bb5239e47488e6a0f730ac61483b6a0f318341ec50778c9e19aa83ac33f20c30bd415d46418c821c5a409d06110252e8e327866697432e8c5d083b6a0e70a941af81dd04d141c60cb82c70fae231440b506f8c12181a836c35f054a0eda82cc3b920b141ae16a8120a0d3107c7edcfdb049d419e1bd83428f6f1edc4678850987730ec3fb48d590e22352803c5f9200e07d2832c0b70f72210a82fc35520bd418e05b87f90f7322ec3dc481f91d2207a830c8ab0fb1417e3c085950732065c413905d91ba1f5282dc399115222ac415505989da133a82bc8bb11a1415616a82d91af5414e7ed8420966f1e343c48787167a19c459b50518d2617e2827d02507c5413643888469f3713f40a347938f263e6a825c26b04a141261398250a08f3e9460b50458046034a821c1f503b241067f987f4a07f0054276903d82a2048a81dc0651ff52d1e3c6878b168d1e663cc880ea0731e6441e5037801a004c1345035884640ce7ed8250a0633f141f1502f8f321ffa816c7ff07ce40ae3cc8848a053233c3db50278f1a1e2c321864507d2084c1f181f5204b211c43887fca04700540064fe3803a00327dcc3bd07de0fe463c8f7717292b7e3c6878b0c5618b456f4b478c5618b45a34f77802a3ea261dc8cf10bd2fbe7f185f8973f22ec4294a258f121e1c32787410c9e1e243c38a231f7228943a14a518f321fca512c1ef07460ecc140832d075e28947bb8251100a20243c787930fd222142fc86110c2a18246518c3b194208f410c81d90d462942512c32d0bd217842bb86110c2a1824512810917dd289613a878d0f12289412982570cd211640848b9e944b092c40288090f1e1e4c3f488850bf21a5451281d69f733ee42f485e1144615dc810c3bb2033193c3034fb98bd2178451185770c9e07bc3c4878707660e8c2fd8743065a0a0480c82751efa201c40487910f261fdc4428fb119463ee4802c78d0f1240127dcc78b0be617bc6388fb90bf21a44653861d1906103c65083ef03ea18a4548501f8776006c22983daa033193c3c487870e8617ec3c58faf203140760ed901b9fe6201280cd0170d2a042460b5017865a3e2a80ac61d1962141c6445013823e0032808c025001921964388864a01f17e44438863913a218a806c253201709d412650098bf2401e3fb88cf110540162288662a00708640ec500184f607e2511c64f0f121e1c2b68a230e853ffe2368c8a9ffb0fbc1f14ffb803600327fcc01d02513fde2f985ef082219327fac4eb0d853fce46587e89fab3f542104ff19f0a214a7f7c78b0f1213bc3614fed81e6008c7f3c06501a93f5e12986649447288c2fd878d0f12198c332832d074607bc1d982811fce1e4c3fc88430a8210ec7be880d0f2e21542108fd7193a09d42fd81ef0f1a1e2c3c38c7f0c463f4c0fa82130c9a0fa41f286d51fd71b7455b4fd784ea17ec1de878b0f0e17cc2f4861d18fe3f4c0fa82e31fae1be415b826509fa13240f1846507ca0fa41ec4fe985fe1be27f3c8091ef93f963c5878905ae1b127f1c8891fc33f642114fdf910a3e92511c32d077a288c3034fdd9f820f1a7edc80d1fb321c442a4fd79866086464b4fb98f1a1e2c3c48fb89fab21542fc879711113ede13a8fb71ef9288e0f783a307660a043c587870c22184c30a860914461bdc1718fd384ea3e0a511ca231efa20243c98885144a3e9462082191959289661f82191955288e5118c791fa231da511c3af076607bc11e8a510f1a1e245128cb1195a09d47be8a1f1446201431386a90f1e20cc1e44a2594a21e1c13a8f7d144a201c36987910fee07ca7e8c6911f1529463c6878b0f0e295c528867114413f3e3c887f71f9b3eec15d4fcb88da3f262118fc787ce3f167ce88509f8710841e58fc1909e3efe46588329f7b0b8c15d4fbb85c607e27dcc5f915621a7c5594fb7900e1e443fb81f49f6b01947d9c02900193ec63c587891f5f0b643624fad801e18147d5c0651f53008c0064fa780ca00327d2c6910bf13e8e7c082509f4317e41f38f9f91063e7646788409f3720241274f998bf23e1c1284f97917620227cac1f90f261fe27c9c6911f231e4c7c7c8850bf129ce3c5878914e62a7c3558aa09f1b32242368c989f173df47c4c5f91f0f20247c2c8bb11093e0e7be81f91f03201c7bfc8cf0fed3df613a82509ef709d40fc4f798c421bda7bbc27518ad) (ReplayFast.packedGroup 6 0x3efc41f426f8f0e1e2c571878915ca1df41d483a3219209bc2fd86090c221bdc5b28cad19561c1435486ab0e062b6455d811d022e269c15d89710b2a0d54477814f0f961e6c3ea88db03261d540ad8719068523be3c3878915ca1e2c571826f0c1243243088cab0d522b643558abb0c2617bc08b89710c2a17cc1d983af005e4332137d0c913ca1e1c3c58ae30f1a2b843c48ae50efa17bc2f486650cc609bc47785d50bae1494294852d15b22b4c4b883cd09f61a7408889a706aa1d5c46d81510f36025c452893b145f0a6c34248ef84de1e343c489e50cc61e1c3c58ae315ca1df42f785e90bc223bc34e86a90d562b6455d84fb022e04742288971134e070c2ca8355145e1e6c3ea88db03261d540ad857715ba15542ab8c92945f1e1c3c58ae3062e070c3e5814a91df43243c3878b15c61e34570878915ca1df42f983b5076623bc4d381c10b2a0d544638757072a0c5418b88db11c628bc4b8879b0f4222943ed8685032e125424c807315a624ec02b810691df1e343c489e50cc6199486487870f162b8c570877d11de1c3446088c311921e6c3ce87a111b6229c3e8903912e2070c0a7802f012e24ec863c29b09321a1281cc7890f0e2b943be8111021e2b6455d858d1fef0d443ab48ef862e0c444b8810f1575231e1aa85950e1a1d5c460880391ba236a2eccf89049d09be3c3878b15c609bc517831509621e343c489e50cc619948648ae50efa29fc56c88ef118e40e438686ab157617644018097127600c408b8970812f17cc1da83b3012d200e3c6878b171e13b47fb45d98f0e1e3457082990f162b8c18a90c90efa00bc110880110061e743cf88a70f9e1a142ec84950932053c569893b00a625c281cc77d0f121e1c572878b15c64324258826f145e0c5453f88ef15b21e34570829913ca198c2f985ef0bae14a43428ad3114e0f343ce8801044200bc20848c78f0e1e3457082990f162b8c18a878913ca198c33290c90efa17cc1da83b31186231c3ce879f114e200c3428221093200bc49d8097812e041a53fc6a90a4a163438684db20fa2302477c26f0f1a1e244f286630876199412990c90f0e1e2c5718ae515b223bc27784ed195631d435588cd919a0f2a477c78715b21e2c571843b0f122b943c686450c3e187432683e9079a23bc15e86ab0d8a316c51190d291df23bc6238fef144631dc63d905111021e3c3f481da91df0f0c466c83d14a2076a137cfef04dd1fce82081f68f2b1fc43c8c871107509be3c3878b15c6431c56985290f1a084c3c489e50cc610ec332825321922b94477826f1576077430382bb065a1e443548ad909da045c08e8971134e1e5461e8c7503aa1fcc81c83ca8f2b1e243c38ae506aa16543c58ae3062e070c4f2878d0cca07741d7861f215600bc0a787cb0f361f540cb807321951e46655861f0c3a316c6588a23196607dc34b87f70ff61e443ca88cd117a1cd4372854109fa1342137c7870f162b8c56985290f1a2b8424a878921922b943be83b307461aac1888cab0e1a190c30f88c318b61e74453868504de0a0453f50c793ca1e1c47790c70c6f18dc30350c78f0e23bc4f2878d0f12198c86b90c90f162b8c5728cab0d56431c55d50d78f161e242f985ef0d86181c1e68637081d43561e6840ea1931e1c3c68ae10f162b8c3138ad30c5228bc31289e511de17cc2f783b3075e0e8c15b90c70bf6184c30a8419047a00bc02a804700ae084449d8971038a0a6c24c83170a5a053c3e6879d0f8203bc0548284a18f1e343c483b3075e199433181dd048a011c027800d011a41ca7dac8c511bd2b5e0358fb295ab194430085fd0f1a1e2c3c485f30c8a190c0ee90950cd927962fe87870f162b8c3c48ae50efa27940e7801d15ae2aec0f686ab06a20c4432b82c715aa205c2c8879d11be1d5a56bc2d513cb2b5c32885fd0f1a1e2c3c485f30bd20ecc1d482690cda11944f284f90d8527964f290c695af19443c388ef002e3ed48644a6582ce1c9461149e58c9e17f43c3878b15c61e2457285f3076a0ecc1d783a907461aa43558ad91576045c08e811f057625c44d3834303860c5c296859506aa056c0c987d50f361f2c0a7802f13ca432c0838245127600c451749e58f0e1e2c571852d062e070c3c48ae5134e16541aa815b03261f543cd87cb029e00bc43a878d15c223bc3be85f3076a0ecc033800d14ca195c56a809f092204142ed80c3017e2b5c2dc89e494cb00bc2fe878d0f121e1c2f985ef07660ebc3368a6508c2433620c824515a600dc5174a65a19601cc31287870f162b8c3c48ae50f1a1df453286650cda0d4c300864f0876118432286430dee0fa486690d30d861b1408b811d12e2269c0e183170a5a1654386819720ba2302869ccb118ee32cc34b90d1878e433e2fc883311962202866c7870f162b8c3c48ae50bde0ea41d186a90d562b6455d811d05760d0c8448055212d432e3c3878b15c61e24572878d0be617a41d983a904d2199433686010ca2190c23283cd0d862b6435490c6a1931e1c3c68ae10be617841d983a3050a120c53f867315ad431e5dd878707660ea461f826904ae2992862c3410575430e34b85f8a18311b464750bf8c323f9285ec06b031942ee17f86f6a1730d040c250b78362061a85ac067001942ce00b80a0a16307d401c87f50f4f232c3d350af8006)) (q (ReplayFast.packedGroup 6 0x6ac1c6814a87171e2c3c3858d0efa0ea41c5835506960d4c4e18afb14de41fc0ad817b02e642845a88a110b621a942ed88730f4a1f7c0d546a58f0e1e2c3c68b570be61784245849916762584061847e8727184c0ea846108a20efc21d858d0efa1aa429284dd10ce21a43cd879d10ea237c3ab839306aa0d4c7d8877d191232645dd86a5083e213c3c787af01011a96234846b0bb5075626981d50c9b0ee487241d5a1ce1e243c6866921b6024c3c385f30bde17841d983af075219342ff86150c12103c0ea86a9191231dc65583c10c5228fc11e8245004e0044134800d00d2019464c8be308fe11bc58341d58be617bc20782530f161e1c1d983af07520e8c8718b1d18ee31d483d862b0d4a1abc0ea87e98fd21e3c440c8810bf1193686d87890f1a19a404984d30f161e1c2f985e10cc61804302865108fa43a435486af16762b2c32690e318d611b4637464d8f1a1e2c2f985ef0c8a190c8398411001e1934023812301120032874c5f30bc211f43c385ef191231dc64c83c108da2c1c2078411152e316c13a9026a1cf436c04984d30f1a1e2c3c385f30bde0ecc1d188f516ae1aa48728c7707822c6420784110c122a5c62d828104ea2ad2872c61315b9427e00f909ea1c71e2c3c385f30bde0efc1e0840f163943861a9875711b6237c3cd879d10ea21a42ed84db08e6140c1ef48b9919e22e286fc2d921bb0bec15b50db85b2069a86cc15102893e9e57283fb1f4d435e034800c8f2b1e541e450d38c5a2952866c61903d542fe0168242a0e318a451f50398f161e24088810f0d8d25d62f985ef08321e343c58787130626147d489749fe300d45c74fa98c4e2b9463a8fa787e2321a5c0c78d0f1617bc2f984110c961e1c58e898514ae00dc5724b298f1a1e2c325878716ae260c52a8b190c5a00dc5c74b278f1a1e2c2f985ef07660ebc11d84110c3e190a01fc5f3076a0ecc1d7803f207208ea591c6ab06a20b14386881511ba2302590c02d00192bfe20483d695ab0f2c55fc79503b12a5e3c6878b0c3e08c4322404d809601343254a4180622e3a4bbc3af048a08f4013800f001925467cf85f891e70a04142802b1f4d19b60e09070829f14b40a743158be617bc023841684ef1864170801d03d90886307878d0f16187c1148644818f17e47f8841e81271e343c483b3075219a404980c7217e09a2063c0930f121e3433483b3075223cc13487870f162ca43c48b2b0d522c8c33680930f1a19a4593877d07660e8c0e781dd03ca29043318315053218a43278ad516ca32bc3a88977005e0884400879d1052229c1cc868504ee122c24c8a9716422544063828492ef024c336878d0f1219a40f2866315aa1e2c3c38b29164e077452086290be60ed41d98107171e2544018811712ed23ce33680930f121e3433487870f162ca45938aff03ba079452086630c5218043228caa8cdb024c33687890f1a1e1c479878b16522cac2f983b507662afc0d386ab17762bfc30a866303d6193c3288cb31f522e0411381071722254406f8be300d64326015800c97031e1c1d983a30502316c13a8a9695ff1e243c68ae9970219a24fbc3c713671e540eb41a78f161e2430886c481271e243c68ae90f0e2c9c2f985e107660e8c04986110cc619447d6828509062a5c3398b20812701cc3c4878d0cd22ba401790c9012619b43c388f30f162ca45958b27076a32ac5b386270c522bfc520804700aa015c006895112ee019c032808905360c5c8518c1717c626cc82f81a713ed43263c5878716521e2459586ab0d522afc591811d022e26cc4bb81c10b2a0d540cb852d062e053c592c7d511ba1f2a574c78b0f0e2ca43c48b2b0f1a2c9c57486ab157e4324866862914812ba63c4878d0cd209943c5878716522c9c1d983af01260914520862919561844331864f0ca21b1465790d300ce3ea2049c7890f1a19a40398787164e1df42f985e107660e8c31286090cc6193c3288ae91366024c4a881c50536126434288ad0f421f1407680a9050a120c54b80af16412ba63c3878916561df42f485e107520e8c0e0859506aa1d5c47187a10fb606540ad83430af62ba40b38b24a1a71e243c686690f161e1c5948b2b164e1df418a82990c52434c04989b30b2a0d5446387570bae2384342879f1151434e3c5878716521e34593862905320c54336877d12a2027c24c8685114e1e74461870d0a4a047459150cd8f121e3433480730cda1e1c479878b16522cac593877d0be60ed41d986a91646047408b89b312ee07042ca8355032e14b418b87d50f361f2c452814f2192290414c80310d0a25442458085020a2c84865c0c3001943263c3878916561e2c59486a916460ebc3c6866904ca04744d983550b2a1df40e08073032e1f6c3d088e30eaa19b447985f3076a0ecc12290ab0c12198c3288fa900ce003404f9039805604127d4c7190f0e1e2459585e90bc20ea41d183430af62ba43928b248cdb1e243c68669002e3ea2334c66d0bfa19a27d4c01d17030ecc1d482688c9b1e343c5864500ae190a325c64d0bf6192a572cb8517020fbc5c7484b9156212a571c3b3075e08f412180131f512b863c6878b03ca07743264add803e0f6a56cc60b0f161e243614ad3802e003255dc1a313cb01bc00649a78f821e744b8c7cd029924ee045800c91df0f94382c3c90e07) (q (ReplayFast.packedGroup 6 0x26e16a85f30bd20ea409481ed0136146c83f40518f0e1e3458c821300221634269877d078e20cc41d878f0f2e20fc3f881d903ae0af48708127093201444a544b38c123ec4304801108761e343c485f30bd231dc64485d70c02180c3328151001a023425945d7952e316c5b386250f1a1e2c321864507d2084c11a8c3f078e20cc41d878f0f2e1fd441f87f103ee07d41f281d903ae0a2c1a890a68717009402186a900a6134c2f985ef07660ebc208838b017a156465590bf0ba515663c5878909171844361438b8be60ecc1da8029020a014c2f784110086149435481d509a61e1c3be83af0cbe0e2c0168133026209bc185848b0486156408785d3190e31d45c788c707e226ba2e9c78d0f0e174c31390d28ba71e343c39071163115661d783b3048617bc2f9841100021e2c3c487870d8e07ac5c88cab18ee322462d8c3f042e0fbc51f448b8a4a1aa4269878d0f161e1c3be83af0c4a2b64321864b14fe40548558b2315890e2e2f785f3082200043c6878b024e0e2c3258ae1164d0e2e2f785f308221e1c4ba817f16523ea44a58175147d05fe1d983af211505d63148a40817b1e343c587890c12190c04ac6010cc9010e02981d50b1a134c3c6878b0f0e17cc2f78b5711ee05fc02189850a4e02f400080070246049c1c5817500e6116404d8095033229bc4b082950ab2008c015848b08222e0457185fd0c02190a2acc78b0f0e1df42f985e1076a428c23f8a11167616e405685db01da152443c41758716001c3c5878711ee1df42f985e9076a0ecc1d48465034619440ad848b0ab2040c21c8b3b12c205d40bd8a1115f616e4056836d0b5b176c0d680cb10e515662f990a48917001c3c5878711ee1e343c483af004600ac5c08ae321561824332438b8f0e1e2c3c68b570be60ed41d9848b09321a9459d896108b2030c08140bd83aa02f4008838b0f0e1e2c47b84d30be617a4259c4650bd20ed41d48abb024502f63c3878b130a1e340ea84d30f1217cc2f785e9076a0ecc2088b81163a0e2c23281070ca225840198ae50c122b643328b2717222b8405e438b8f161e1c47b81d5002e24ec086c4d30245010e0bf878b0f0e23dc02981d50b1a17cc2f483b5021a270c1aa838b0d5e2b2c0898043001a12cc5088151008a1194046808721120194851451b80de1192259c78b0f0e17cc2f483b50766146c017855908ca01bc259842700da2f1459d8103015a25822acc7870f161e345ab8073011a021c0cb8a6f12c21f6414a849901e215263cf87c28a371e1c3c5878d16ae1df42f985ef0bd217842088b1d0a461254022846500e60194841847f0b722cea022c78b0f0e17bc2f98411163a01bc2598bf918020fc45b840438f161e1c4e1878d16ae1df42f985ef025628440218411163a04cc2918495169616dc8418073008a146a021c7870f1604ac5088007138617cc2f0802300862cec23f842508b2061c28d40458be617a423280070f161e1c0d28045030e109459d451b8be617a4232841b0f161e1c0958a11008a2cec2128b5102c216c45fc819309aa1f742ac83938f4621ba022c78b0f0e17cc2f783b50766010c2088107163a25840998029015a2d2c1ee8bd480871e1c3c5878d16ae00f401180450086258458e8a570c9602b43158be087171e2c3c381d500a604344e1835502fe23dc2c684d30efa17cc2f4875711c61e843ed8197032601cc2328393022612cc00690db071512ce0ad878b0f0e0ed4215806d16a2428c0b08a1087271e2c3c487870be617bc3638c77191204a4008841117220fc458e410d8f161e1c47b85f30bd20ed41d4810d2072043c56586af07160034045846500de068a1c5cc8918ee17cc2f7838b008a10421c5c78d0f161e1c58e83f107de2e4465580430c9505fe3c587870382070c4e189852072043c5b380bd8d5e2b2a029c1d509a61e2c3c385f3076a0ecc1dc801f0c2611841ec8393017a070c0e2898512c2014c08340bd8f161e1c1c9801f0772134c30983d903aa118405e85d10bae146c2938b4b130a0e2c0ad87870f161e345ab877d0be617bc1da83b302a204d40978107082e09bc50889610c4a0dcc0bf438b8f0e0e4c3c580bd0a362d2c29389850bae17443c68b57003e0ee4269861307b2075423084510b1a1df42f985ef0bd217841da83b30752068c4e18355071615dc2bd87190eaa236c3cd88a5207e041c20b89610c4a28ba1c5c78b0f0e2d443c3878b0f1a2d5c3be85f30bde0ed41d98151026a04bc083841704de28444b0862506e605840bfc29b0d0a06ac0b9c8a3019723a43ef40bd8f161e1c1c9878d16ae0754228801f077e0ee42c6877d0be617841c58173019602f42ed40cb83aa0ee41df801f08a20e4c1c584d308c217a41da83a90ba6032c0d184b281971e2c3c385f30bc2032c5a8817f142216e426cc47d167505fe0bf8175001a04ac09140cb8f161e1c2f985e10b5a16c459d8a1108fe0334065800c896716343c587870efa17a42f084b316a215dc2bd84b10e3213643aa8fb510d112ce269878b0f0e1df425985b11696284426ec12f024502f624584990d4a2cec4b0847f017a00320b9c58d0f161e1c3be85e90bc221cc43a88770f4a1e6c3ce87df0faa219c46d87cd09ba13643aa86af09621c64565857516a21c942aa85510a922bec0c98c09138605cc0878a11130a) (ReplayFast.packedGroup 6 0x22433440c18f1a1e1c2f985e9076a0ecc1d48465085601b40378427169e040c0d190a31672257c4e08a0f015a05845e240bf919202f643e87d0812f0a44342404582ea00fc1f7804384ea316201fc275189500d6021878d0f161e243c3877d0be617bc2f483b3075e0e8c86d8035082200fc31286090c86192c05e86010c06187c59386632156073c00e82650502025c23280bf01822d5c5a2896115962adc24a81c505360d4434288a511521e6c3cf881510560c1c13782c3061e261408881311386011400640c18bde17cc208861f017e0e8c1d982810f0e075429480c114ea05d41f8827516f105d613a8c46818318943be8311164502fe1d183b305021e2c3c38b1d157a2a4c355827518b500fe2f785f3006a104486d80430f1a1e2c3c383b5076601444788b19163a2c2401f8b6519561aac55e811d022e047c4d78975062e0a5451f829902ea252c083810500e6019482f800d017e03044f8837515250a5601a80510bde17cc20887870f162c7486d803f19561aac55e878d0f120ecc1d7824502fe185414a8664807f17a401a90db0bde1e1c2f9841100a21e2c58e88f10f1a1e241d983af0ba60914121801d0c2a00fc14a86630cca025c0bf826512962af423286ab1776037c5f183f780da432214ac787008617bc2f9803508222c243c58b1d21b61784328847d160e0a5455e86ab1f190a560e787870f1a2c643c485f30bd204740ee89af0cd2299c0e0859506aa119414a807304b2204c042403f8f161e1c58e8b910d560b5455e40358f1a1e2c3c385f30bde0ed41d983af0772007c309803f082e0f5c1ec845108c213b4083803516ae2c744b0805314ae090c1fb8489170a1e2c3c385f30bc2110c26c44898f161e1c2f485e107f22ebc6418c7f01be00b45ea800d00d615dc600855316a10fde1d783b30f161e1c3c68b570be617bc20b8b1d076a041c4b0805314ae090c14d81c5092a1df42f485e1190e2e3c6508bb90d0a0fdc06f8033114a22a45f089850f361e7c015811702221f5443c800d1596270c03583510b2a064c2bb85db0a962d42029c62b1fe100d6309801f077217cc2f7803f082e0f5c22885e108fa436c01f85f30bde105c309801f07720f641d983b507ae1184083805308a21e343c58787075e00d4121838b09122c643398a9303fe07ec245846d19121c0437b8c8a89171e2c3c38c990e021bdc64e44898f1a1e1c313895f08861e343c38c89170a1aac0198ac9022e260a221c3f908da2e221c5cc8708da325a029c78d0f0e2c1c59c89570c4e2e3c65580330d5625ec08b8ac0806b17cc2f784170f0e174c6438b8f192e11b45838a47006a255a01fc613003e0ee486d878d0f161e1c2f985ef0bc20ecc1d783a3007e0f5c83c86430c9602f422884ed0c3e187423e90ab0a320a0402981d50716110c3398b1907ba2d22221c787165e2b04355901519450e2e5498aa307ba2aa20eac3a307660a043c38c8918961aac13a8a7480a71e343c5878716ae2cec3398ab6807f184c00f83b900861e343c587890f0e17cc2f785e90bc20ecc1d1803f16ae2d1484b84ed0126198c327865108fa15d459d8b51083a31fc64f8c930aaa11d43398c0917b22adc03590c9050100fe31280430f1a1e1c3be85f30bde0ed41d9803f00a6024c2309097020e2d0c59f8959038a126414d8685114a229c454879b0f3a1e7c46d87cd118620ac0ea8ac3071612242218317061625f409a826e88871e1c3be814b088512263c3877d0a5a1c1c221c97d021e04bc09a89b5140609bc1aa837307310e2e3c3877d03aa2b0c221875707220d5438689b50a5a0e2a221c7870efa17542ca870d136a0c5c1c5c10f12f9075635583110136175438640538c4a184c1df83b921b61e343c587890be617a42f083b507660ea421d8669213e198c27686010c9e194423e86450aea12241c5879b114a014c0ea810704d241cc11084430d56322464c8c5b04ea11b481344438f1a1e1c3be8937145e2b220eac7890f1a10ec33485910f161e1c3be85ef0bc20ecc1d7807304ca111c11d885b0f3e1f64470809b010a075428c8397860a1bda0eacac5023a26da042c355032d014e2f985e108fa1e343c3877d072e2d845b1868508da2ce201fc0430c4a184c00f83bf07721e343c587890be617bc2f485e1076a0ecc0ea909709da024c33486630b221804327865108fa19142ba848907161e6c43a88a500a6041c0428265007e0032029c51f0f1a1e1c3be80530b66176c0e283970d0a257a029cb3312ae0714029438b891216443c3877d10b2236c04d838b088e110c039841d20e62b02244c78d0f0e12442448b3887171e343c38b4f158e12448398073088d075627e83b90f1a1e243c3877d0be617a42f083b507662d0c872845108c2041c4ac81c509320a6c34288a511521e6c3cf87d510f2014c5a084cd0aea15dc327874302b605ec4da859506aa064a04dc6ab1fed014e2c390a880a33e9c5728c6b07f231d2021c78b0f12134c0ea805300861aa41c58051091617bc2f984110f1a1e1c1d983af172231dc64483f11632026c2598a3f048a146e3048b2689671e343c582130c52192c655409b8f0e23c400e861501360032028c38b00861494354805303aa10ec26987870be617bc00884b3081e15645b38cab18ee32242e983ef11e200340288c3f0c2a)))) (q (q (ReplayFast.packedGroup 6 0x3eca2a5d02b03ed0a6614c87890f0e23e400f800d0052146a14cc51b01521e243c3878b16b602141da85f30bde17a41d4806500d6068c4e281c10a96189c3148b1f14b2105c02a802f0532015c4b1898709320c5c29689a701dd152e3c487870bd2146c03283a9076a01ac0d1800307662ee42a584ed02520b543638c3c8a97146c0368c9700d6304c3c487870bd2178465085770a951c2630983d88e0f0b5486e46c784d2095c53846ab93660f22352c26908ca19a2342c2fb028d19b600b81268baf182432145b797c62f843808be68b6740240fb4587911617e20a7ca5900ae053c4c3451b87660e8c2f985e1090a0a142c340538bde17cc208878d0f16014c28d864a8b1b114c034809e829f0c5c0a74299810a1e243c382990536296402a89628b0f1e243c38b3d010a19cc55c457985361264076414d838605322a7c78b0f0e187437a454b8aa62d4a28fc01100191366089800c892f182c245c61d0c0d014e04287890f0e17cc2f783b3075e091420b8a5900a62c7a221c06715a50f4600f800c8297185c24540bf83860c5c296814b017e1c321cac87d0fb507f60fe89bf135a05b44c841fd83fa27ac0b08af6871f0b6415c438d82da308a183c6110cc90b1e82d8684852b02143c5878715f618a451841fd82ce057c50641d58c2e181a075c78701d626920bfcc6717ea044619a824e81d71e243c38ab9155e299454540e982ce308a073c3351515021686d80e7004a0ea407485e9076a1e1c3c680851382039c00880eb03461e245ac88f5001a42840bc8af9169e1c94659864f0e8d03ae3c3878d010a27043c48b590f162d5c35486ab060d039e3c3878d0f1200d45ac40c1803a3eca04dc2690cc902163c3878d01d20ecc1d480eb010a09a453640858f121e1c3c68b590b2a0704073879b0faa1df43c58b5711b6026c56483550eae02143548b43023e05fc07488f50be60ed41d9825300ea257c08181070046003408883d1018105fe07587890f1a03a457441118f121e1c3c68b5906aa16543be85e90bc20ea41d1806b00da19943aa864f0af60d0c08840eb839e039c3cd88150f121e1c3c68b5906aa1e2c5ab80eb05aa2b22097c06d001903ae3558311058d039e3c3878d03821e2c5ab87cb01ce260c29683170295039e07487870f1a17cc1da83b301ce257c0a8810681cf1e1c3c5878d16ae04bc5a4851f10ea1f843c48b590b2a0704074877d01d60e34185826f025a054450785b70bb606bc07380e316d103ae46087870f1a03ac564878b16ae04bc5a4851f02fe209c3c48b5906aa07043be8399052a1c2436a826f025a283c1b682b315f105fe3c68787072a0a5c1498a5514da1e1c3c5878d16ae1df414a815102fe1c32097c7870f1a03ac56488c1104e1e245ac8355038203a43c58b570efa17cc1da83b3025e04d4507826f06160dcc1cc829502a2045c0838b4312be149414b82930e1a2954536817f8c4a05fa075c8270fc21f2c3c487870f1a2d641aa81c101d21e2c5ab877d0be60ed41d9831101d6260c0ea85d10a3e2d240978135141e09bc1b98399035e02a4081895f03fa1e343c3838f01c206bc0978a0e83fb1e1c3c6878b16ae07542948b190a3e2d242e887cb01d6260c18888270fc21e245ac8355038203a43be812f026a283c1378373073206bc14b80e514aa015c5b441d58f0e1e2c3c68b5706221e245ac86ab0efa230438687cb01d6260c43a81d50c4a1e1c3c5878d16ae0c443c48b590d560af41aa85950382063c07488f50efa17cc2f485e1076a0ecc1d78151020e257c03b809308862c642e98497048609142ed802d039e00747fc800d058e030440b84ed0f3a1f5c46f81930ea6056c2a781fc888717cc2f78419003e0f3409441d58c4a1e1c3c5878d16ae0c443c48b590d560d542ca80e907660ebc3368151039e2da4122821d14a903ae18881c10a5a052a074c7890f0e1e345ac878b16ae01cc0748983038614b418b84430f0e1e3400b80eb11ea075400644b38f161e1c310839689171e2c3c48ff489130e640a6882908e723143e64443938216540428b25029507f638c8579169d044657c8725169d03ae07580290be60ed41d98025020903ae01287870f1a257c074898301d62c64019802916da2e143c687870be617842428475167103ae01485ef0be6104408890a501d61e1c3c6895f0f162d5c07489830a5a070c039878916b21df459c81fd156a02bc1478bd501da11cc23687c317b21e7c2298879012616442ed41fd87660e8c0fe828681d71e1c3c6895f01d2260c0e1807314aa00c414b802508861e743e080f101d602a4088444380621e1c3c5878d16ae0c5c29681c312e10c1e5a1811d15910b0e3088fee82571e8443541118f0e1e342f983b3076a04144af85ef0bc2123424b849316722c64049847f08a61042074c0730f121e1c3c68b590f162d5c3be85f3076a0ecc161812b004a04c409980290222283c13786f9169204144e081bf06160dcc28f85b70daa257c2ca835520be420c0748b94858701cc00b878d0f0e1e245ac88f50efa00340ea89c1038216541aa80850fb61e844718757052b1e243c3878d16b21e2c5ab86a90d562d0c08b8ac8852323a440d41118f121e1c3c68b590f162d5c088903916861aa43c3878b0f1a2d5c098813304de1be45a486d5196107563c4878d0116) (ReplayFast.packedGroup 6 0x300240ac7670f5d1f5e30085fb0f1a1e2433186650876094c126880d10e22154860841e8fa3003c80847cf88761082103c8130f0e2cdc38f8b3282ff09ac1d483a30686032430186010bf61e343c483b30f9e198c332843b20fe094c40a885310aa22ec4388885101a093c13a817f0c421f5c7f282690132003410382ba8f9f17a42f0857b193e302419a88130fb603a21c6c6030bf6006c1eb40e98f121e1c5758af10e3a2bba064c6010bf61e343c4878701d21d0443780e90f9e28943c386010f121d0c19683b3019202a41d1828510ce1e343c58483189e09e430f8251192e31fc4038475119e2a7454f88410c4e0f8a074c6010bf61e343c4866510ce03a403780c904f2327c054848307660ed42f9806702060e8c14286010bf61e343c487870bd21784129824d0cc6201c4048465119e22ec4208885071a1f4464e8767154624d43d780ad02fa27723e8c0c910ce09e4054848307660e8c142878d0f16187464b8c7f08ea0f8c54e8627153d1ebe3c38053155e1c94545438d80de327c2f485e10aea052c8288c9881d318042fd878d0f1203a433240eb94c219bc52e40e9819202a430085fb0f1a1e2407487af090503a643983a907460d0c1da80c90152428c1d982850f1217a441980690346229c07580e90fa22a8454d838d150103a6075878d01d219bc55548a784f20322452c6971f1d20ce1d483a306860ecc06480a9050a219c0388089106521ce30085fb0f1a1e242f485e10af621be215866290cf18042fd878d0f12199406486010bf61e343c482530cc610ec433886b883e2154438880d10d309e4126486788e2032240dc3b301520e8c14283a90686206c23882791501206e20d85e90bc215ec1da80a921461e243c3827908e21f445518aa115360e3638f838c8fb717cc3ed40c9903601b42f980c90fb7178423e47d78fae0cd465b8fa519651f5e8238c1e890717cc2f08482819318042fd878d0f121f6c40d866500da01ac03286010bf61e243c383b30752094c13480c9144a1d0c627832d0c42093c7f28c9d10123e4c64c40c980da01ac60485e907520ed403281a30f0e17841d983a3068615ec64f8833050203243eb48339812327c19a85e90bc215ec3c488330ece32743108c4f04ea20ee542871d151120ce3c3808501d619cc5784827866a09447e7880690371f6c30085fb0f1a1e245ec866500de2f141da90a30bd20ea403481a30c0217ec3c687890f0e0e8c129866308a210ec2158bd10e822fac1a1833503fa093c3b3880d17ce21c430e883b17c22f5440bc3ef078d1f6e30085fb0f1a1e243ed86648fbb089c0f447db8c0217ec3c687890fb6023433147db84a618042fd878d0f121e1c1d983a904d2198c21d87dd0fb61d0c3a0832d0a821f9e829824e8fb701ac20d85f30bd21e342fd87890c020ecc33184650876094c1d187e704d60a041268621101a202443888bb10aa2214210841f0fb6155c86047e78bd201ac1d483a306860ed40d1878d0bf61e2430086630876094c40a885510e220343f34815883617a42f0857b0842107c074c0e9102719d4339808481d31e34075866f150e268c39580e88fcf0ea41d18343049a0aec17d827502fd1f763ee841f0fbf11b45ea47dd8bf6214c42a88bb10e22214406824d04ea2f343108fe517ce3e945f147db9846307c2a88fa51822052c60b47d9925a253405889108faf07f431087d58ece32723e8c78d0f0e27fc4fd867113b11f3e30087890f0e1d0c0c187408f9b17e47cf83e28f9718042fd878d0f12118433147c5951a1f0e583867116011ebe213866280c7275c4a3406180c6000403047a5854e040a3d1c67b083e1e867ec889e8f3f17043bd479d94fa3fac553441585ee0aec1be813e8827104c2f684148f37128c2cc85f68f2f12ac081478f8d8216843b147578f120c9435d87128e8f0edc16482688e1b0d543aa46c7802a183457f455b8c260f5a28dc61307b5111e29885c5093a17da1ecc3c1091e111a1c9c02901a10a660d5855b07261f9a0cbc01d2131053e0e280770b26065a04dc3bd09de133a029c51b0052014c00b851b00ca0a62029c053002217a42f9809b029e119428d806d00a6008c14cc7890f0e23e4006414f810a1e1c3c48b2b0922014c3c58b5b0f1a0ecc1d483a30cd209a430a86630c0219440a789630532015411a8227163e0a04313804315710a6604d87890f0e1e2c5ad80850f1a296432286290531053e029802f0a3602a43c487870f162d6c042877d038a0a6c07787c50f8621f445588ad0f9e431c3138629029e2c7a14ccc9718ea11045dc4053810a1e1c3c485f307660ed4083896309320a6c0e2809b0a3602a43c58b5b0efa17bc1d1841100a62c7c3138051218e0884456828110fa2ae43e28175007e0fc4077409b8f0e1e242f4851b003e1b1c03583a9076a01940d189c50be60ecc3c5878d0532026c0838963010a0704054877d0c4a431c456887d0f8a15e403a8a7100ee2cac30685ef07b21c34322909720e604a2386c0850f0e1e242f983b30a36007c363829900da17841d1861f050211f455c867316790f6628d801f0d8e01b414c860d0f121e1c47c878d0f1617cc2f785e107660e8c58f83d90c8613b430e861f0a320a0423e8b4d15722cf41ee803e81371834204864b0c8608d4300809a8d8f146c3c4878711f2)) (q (ReplayFast.packedGroup 6 0x1e1c5898b0b0e3a2c424a5d04f03f1251e3e1884291eb22ec44c48e18a0e3e8246dc6970ece20ca46bcf7f1069234634b87670e69231e86783ca914f0fa4109864a9117155c21148338e6a3e444684827822e050a404c78d0f1620ca3ebc029104d1f563b387c39176226433e42058f1a1e1c4638a988097145437c40498f0e18043c480490e86012c3108341144a2f3430e8621040a1e1c30087890e860d045128bf50c42222a102c7870c021e243a18341144a312c62c87410a820cb406486030f1a1e2c2f985e10ada11f46278ae30fae11b42e988f52069012e02488a70faa17bc2f0804b0a3200ac30f878b0fae1f0c46b88db040a07fc2e989470dba202246dc2fb0905044e3c681128907180c064800d07660ebc15b820903c2120a46bc7870c021e243a183410c3e32840848c128f871e1c30087890e860d0460f804b0212329a025c7870c021e243a1861f0e82150419685f30bc215b423e87d70f86012c135820503fe23242e989470db23e62464cc97071640d2025c6030056032400683b3075e035417d82b704120784025908e8f8717cc2f087870c021e243a0856d08fa15043a1832d01921e3464e8cad1ffe322c7dc87c320691f563c386010f121d0c1a0874117aa2f143ea8bd90ada04245ee47d58f0e18043c48743065a1f52453c0490c021e1c3c487430e820cb41a08a2517ea312c3ea88a7189d1f5623687d4914f15b4445c10918ad20561a08a24809b1e343c587891029012602482fb00990ed682683e68227292c5a38b0c809b012402680c90c060adc1da802b022600322e9c78b0f0e02142e988e10c562c72404c6d3149a2d1c58741138362044a241c011211d0ed60248621009a120c06486030c021e1c2f985ef0bc20ecc1d18beb050a2f9c2428bd50ece10e42b78bdd0a32141c1378813165d01260268049076a0bfc40448838c5218ac548424b8c0217ec3c68789190e0f9c42088cf100e3f5c12548339562287c3168a8e876b2f3413a82ff0c3a2f8415d832d1f4623240fa404987660e8c140804d0906032430183b50be617bc2f08833036200a41c9800d110614640248140910715bc85748338192180c30087870be617bc2f08beb179a2f9c2428bd504ea1d9c21c856f17ba14642838aa8901306c40148808904f06c40a3404d87520e8c1a180e7009a0ea41d18343101f0bfc15d47ff90261e343c38aed0ce22bc2026c04d0c4a188a026c3a907460d0c02680e785f60aea048c80f0e6a208c46b404d87520e8c1a1878d0f161e1c1d98281009a18746578c1300863164643833504a2252c5458a87100e0b8c33788cf0df22104419404d87660e8c140894d07520d0c241878701221ffc0268883104e2fd40738c62904f119c41382bb05c61d9c33e8f951131209e4138c1e91070ea41d183430192180c3c388a704ea2fd43b3833512b2109457b855518ae134426782bb057204f4809484791063e923ffc7871826010c65680e78ece039a048cc67196e32bc46d8c8f009a119c15d82e303f21ff43ff88711046211c44588a107ce19f436b85f8809b032430186010f1a1e2c1da85f3076610d401480d5001a0244026810692b318042fd878d0f12198a4a6c3a907460d0c3c383b317d60a145f08bc50c3e187419a8bcd17ce09d43b38a8a910f221c2fc4049802e012408349478f1a1e2c4a38adf159e18a4568494b995e304c19a8f82928f1e343c58a2b145a189c513493b8192180c2f985ef081e105c49bc0152021232606486030432086c5e48b6d110b004c808483b90760ae2404c603019200343cec2b70227044c09f448382fe032430085fb0f1a1e242418bd9193e1e7431087db193a1a5c33282531192230410285f9110a22ec404824b11870cb415d448382fe03242f985e107660e8c2418621050211f446088c292231e243c38aa3154223e638f871d206923d63388a43166a18b458048f1948629143138a3291c31e2c3c385d314ad236e13a8c6691870ecc1d182810f121e1c5f58bcd17aa09d42368aa315421c7c3ea448382fe120c46187db11b62384478820505760cb412888091176221486188f491ef1d9c33e48f5a1821f52478c7db01922302137c78b0f0e09ba470c8db0c3e32b47ff87d711be081415d832d0fa9237e3c6878b153e2a743138a8c91b70324464c26b1181231e59786711659230e0bf84830f3b03242f985e107660e8c140847d118109be3ce826f0da61b4453d426f8f0e1e2c3ce826f0daa2aa2460c0290362036a454c32d1f31225e4678896914f09d463147dfa05a07e22dbcfd70499120e30085fb0f1a1e2c3c487870be617bc1d983a317d6120c5f382850ece02143ef827510262f3459d861f17c216dc31386c3160e435433147df8f0e1f7c55148738c4e2932437ccb1194e052c63c4867a01207e2429c8830bf120ee08c8184906713f41f3481596aa294c3168b168faf032430185f30bde103c7bb84168fab18042fd878d0f12198c332843b04a641a2391c72b0e4a014a14ac7290e46014a0bfc17f05291ebe0748b330e3e2cc214ac5e90bc215ec1d483a306861e243eb8c9f18120cd440a8c97052a20ec3d7429587660e8c14081ff0c421f5414a481587660e8c30f861d0502205464e47d78c0217ec3c687890fae198c332843b04a60934406887110aa107c210855708da) (q (ReplayFast.packedGroup 6 0x17e644485f88bb721fc2ed487590f2176a416c8770bb520ae43a85da873320b41cc47c790560e62085c7c702151f263e4810a94870ee481d41ab837e06aa0d6c1bf035903be0e280ee835f06fc0d746f38ca61bca3cfc7870f3d1e3e3c4878e8f4b07343d24797839a1e5a2c6c01b0b19156e1dc855a8a370ee428d4579838a15e2520c785218d28de1dc8adc946b0ee48494179839205e20bec1c702f9128e251909494630ee483c4a2f90262cda083c1cd020d04060e68100820b073408243d787720f5a081c1cd0205068e0e481a2886b0eec21a468f8f1a1a3a1eac3b907a90f6e1dc83da899b0ef426644cb877a132a1e9c3b907a5133e1de84ce88630eec2184439877610e2219c3bb086510de1dd84369053194480247178f161c5a3bdc7870ef51c563c587148e271e2c38947118f161c420ddc1c703751de63c387788eef1e1c3bb47758f0e1dd23b1c7890ec51b1e1dc86c69003009486c421f843e0e6441488c5100120be1cc85db210e20ba412c825073120c61cc8831105d28b60d880d29457019407980a0918308640fb489980d62302243c5070aa23f22240c5f91f0a2262144c4870bbe1202141c283073e0a22510c4d30791287e11080490f1a1e2c3228a97164d287600b8b20942313f43eb451f8046147a507c3e314073e743f549ff993a141c64948d58fd2075a268c3bd09a11a16016868490ab1e2c3c380851676189c58347358e6a235442a49fd934a11b45ec49fb9f8a108a4e2c02d028d26fe1f787058e0a0f8a4dbc703078d1ebe0fb82e3056d03a607487230f5d26d6024878b0f0e42ea3d7c7890f0e1eba103c723040d260e024860692ab06c485e48f1801e42d2379c7890f0e1bca464c3ef108313541e447f787de0f0a3dec0490f161e1c37b86f50f770b8c27e87de849702dc101c8230f79078683181f8819321c43dd404b80224042024c0490192180c1d983af0096187c1018201001a0adc0f08011048905fe4ff80ab12ad044e4fe80ab12a9012602585e10be6012405484850c3e18043c487871082044c3a1874113060cb42a089a50c5209e44644113809621041d983a3009202a414285e10be61214310861f0f0e044c40488f1195a32bc3b38aa2822709e402440bf902618a2025c9c50226012405480c90c0618043c487870be61784242804b137e02fc2b88740817f17842f98049015212143c383b3074609fc13c89a515461e24550824b0c3a02fc0bf424b8fee31620bfcc9d122232da05fc5e10be6012405484850f162a7c3be89b7136a092c4fd8a99056604d453980bf12dd012e02482790bc217cc054848507660e8c13f87890f0e0ea40bf898300960d0c30e82bb05c6280c5518aa1150227ec38f8cb6940701245018475191d280e1d483a30686280c19a84751801280e13c83b3074602a413f878d0f0e2a1c3378a8a93f71e243c38aa315422a04125871f18ce1f7c647417f809209e408986010f121e1c4d2817f0e861d04511832d0a8240d462749f185c6230a4e2c6250095270e26c813e9083187c06486030be617bc2078417102b009c811462d8e021b8a314c78d102a21043168629160121063c6878b166a18ac58147f780922694089860114461e2c3c38623190e32bc64b871d0846214446788410fee0f9c80084fd05c61be2025c04b05fe188a4e0c21b03ed012e089878b0f0e012c31149bf8ade10e24dbca79136b1e2c3c38aa30da62a7a4c1c1130c02257e3c48787127715b43a048bd913a22f2469c7330f9722744694115801a04540a044838436152a137c78d0f16287454f86291539092e3c5878715461b4454f4205810a2cec3148a468227012405485ef0bc20ecc1d1824b0c3e188428c8285022616dc13c820508ea322c137820112762022102c0490496188408982790c3e16dc1d983a301520a142f085f3090a18042fd878d0f161e242f783a9153a2a7c46f8629081e105c50e82270cca1f2c13441138092092c2f080a90bde188428c83b307460a1408982030402120a089c0c90c02180c2f085f3009202a42428205134a10d430f88f10bde044c20b83cf122b009c00648f188ea321a1e7c5f30bde0f3c2074885815e02c448a48098f16202240ac78d0f1623c2379c5730e8116de6438cad0a0e3282125c0490b6e187413c881509fa1bcc15d8983065a092c44284751895221630180c912be321c7d181f5043608645c28885185d257e23a80488497012413c80a907460ecc14385e10be612143c6878b153a2a7c50e8629049520564af85b7809202a430087890f0e17cc2f083b3074616dc6458c63194e09fc2428475136a20543a149b58f1201241398aa10f0e2a8c65b869b0e3e220e7c49048901320244418a210c4e28624d7ca4f0c4e28da2dbc5ef0bc2146402480a90c0217ec3c6878907660e8c13f827904de0b8c4da89af20021fdc46788070b6d26d62f085f3009202a4242878d0f0e2a64552866f155126ce10d8a18935f312c2838c569307032430183b3075e08f4442824282271e2c0898982935b0f9c4d3cf9d100d2696238847518fd268e16a82b893230b5415b48738fee233c3f581da82271e2c0898b4710e526163c680930ce22bf24c1c113161e18a451a497d8fd2076a4bac2bd0d8925c61f3867b12c323d4421495f8f161e1c7f449598f1a1e1c3e2494d8f12) (ReplayFast.packedGroup 6 0x190c33286630c8a104422c823504d101362f085f3090a119c0ba86510f1a1e243c383b30752023c026821303be1854308849104d219a42128741088a2ebc6178c891052323a222c445195e2ee461e88291955174e12b88d4888b0ecc1d783a90746174c42c8445175121662228c7718f620a612b869311a9174e1d983af07520e8c222907a892301b41dd8490888b0fbc024878b0f0e0f1c41a8f9d10fe0f7c31984fd0dea111436790d0888b0f1c41e8a51188232c486886a303b1077e0ba804d0bc217cc242806d0ca20eec3c6878907660ea4332866308b209a40ef800d00562b8a0bac613105101360478049088a08340ba804d0ba6321c02189771435174e2f785f3081e1e3440485d3008a19c451c459187de21622bcc70307c505d632885e10be612142f7840f088a15e40478049041a119c0268175190e010c4bb45798f1a1e241d983a90cd2198c30a82690b2215e24bbc4670ca21e243c384250e821ef46578cad0ece23dc55c8aaf11421c943cc825082eb17bc2f9840f101201140ba803f10b326dc1f1404d8092111410685ef0be6103c04786510f1a1e243c38c4718b2312c40485d307de26143388425162a013438e874118cd1efe30a8606888b17cc2f080290909023e2f085f3090a01b432883bb0f1a1e242f783b3075210ec33486630c2a184c134840f011e12442c885790056008c22287be8af3012410687bf0af211123dfcc27187a09d44044591809203cc061820d088a2dd4613821b187911162228b8f04322de2222c217043a3162047c78d0f1210ec33483b307520eec20d806d0ca2198c30a82690922111404790ca888b01cc2f785f3081e02a42228051004615e6007805c89230ecc4bb44458f1a1e2451c8a3d123a12442c88579088a21643df4fa78ca210d27d2c31f0e293e7e003800302060404155805e9f2b068c1b081269f27168c7c8c35b03453e362cb857a9f0b00841eb4bd1979e2f442fb4f8387d2191a641c2b9056e31e619682e31f05041e150810698c71bfc3714c578a0e0f9a61fc2fb0411307e2838ae8982f11b420f4ad989a62d12280c50115b1304e27e8c1189a61332606c3f11b452fd61de90b497cf0ef48564be386be0a741db4bb7976e2ed41db4bdd982230341db4bc98e0218ca5e2c54108412eee26a86b68d671c043594b9184a63e1a5c0cf8f0bf22e7c82688b296e322f43fd4b558c3e2d525b6c13f0a6a14625b4c34112a92d9e0a8812696cb19fc3184b6384a6093a5b0c46f083d2d661f88cf096af141c1f24b55845208325a9c2d7056d2d3e0c780809147228c42b4b4d8f3222825a5c423014f150426884fd15d1028e053800301452d263a48743070a1e7a5a3c31f0e252d162a084ce96870fa410989f6916711bc45947938f261fb25a0c2e30dc122ce45983e2967f01945694b3d84e62b84824416d82da02da59acf8f0bf22e7c3c884210a822cd259cc4ed14612cde196874a966b133c26983ca837f16c40df4b338ae2133a598c4e9099d2cbe59583e6965b13f42684b2b89fa2c4a425c84b10e92ca62af85650bed2c9e00d83d6964b13942674b239fe62bb258fc4ed09992c5e27584cc962715042684aa59f1e17e45cf879115492c4625d83ca961f03d404e4b0d821238d2585c7b301012c261a088ae9603042471b4a739f1e2e7c5394affa09a0f9257ec7650dc908b6116820c833b061c0e4819d0bed2be6389864a95ef182c3034af181922032577c2a10501228e3cc824c903f0c5c41743379146207c19b4aed842e075a575c95115d311b41f34ae588da0f7a570c32d1f992a9e7c78f97154e09423f2c7e507312b7e2a0842295bb0fa42698a3090430cdc0d587e510412b6617382e5105d2b3e00f83d685330cb414c4acb92a20f92564c5330e252b1e0848e44958b406c1264ac3877218343034ac182a22af6008805e95773f0420f4ab59f1e09cc7cb824c9557085c8034aa987de0f92553c9f110cd2a961e584bb08412a66139824c952f0fe41f2427784a609da548c3fb19d52a3638086b4950f11bc7e3841e94ff0cec15c48bb8c3622ea53ec4a7020929ee29e812694eb0cb41274a738982108a538c0df00fd29be1f883e494db0b644624a67843a075a532c06b03622264069827d020d29860848e3c94bb019c7fd4a578422083c1358213049a406c0eb4a55865a039a529cfdd083d293617d90c49497019c00d83b9001907561dc81d4948f1c0442988b90dc52916171899091d3042472348dd8c360f6a467c32d04a1232e17190c4918b0d0415c48bb804207b2459c41f07d210ec1eb48af80ce06640c548ab82123932446c24f065a223244ec32d111f0af415c488d857221f615e81da90e311bc1f3484d8332005c09442998a821d2a0dfc1bf05311d1e1af87468b070dbc2c1470987721c223bfc049204d0f662c583d88e1b1e0438640978f0a025a01ac03500a51c2e190906c8c831e2c32041c18f061c2a0cac1c10329064e0e081928ee31dfc3b840f1838a03c2076c1c501d91d4e3c087528eab1e043aa482390fa21323f2c87d0fc91ed641187b48f5b208c3d647b390e21eca3d5c8710f55216e455885a90db2314436481d918a20723e4c8dd0f91216646e8858821723a40854889913a22ca3d8c8bb0f6121fe467888e8f53233c3d44879919622ba43bc8cb1119))))) (q (q (q (ReplayFast.packedGroup 6 0x292a042c5e107520e8c7c6834301d2206c5f540478f161e3402480350c121914109864307d217cc2f0804d08fa0ecc1d48c7f010a011c13480ef102609e413a8bd9189e3fb40158fe71712037401c83e30f5a2122077c3a9009a00d404283b3008e09a41298c7f0f161e3402486090c860fa42f985e108fa02fc6278a1f01d627f41f189a7049903ae0158a42817f1e2c3c680490c8a0ecc1d781ef0efe08ec7f689fc808f013401a8085186631fc3c5878d0092182432286430be6178423e87890bde19a433286050c9e327c04b82571766118450f8411189e3fb4007804704ea27f40c140978f1a1e1c4c2408598fe1e2c3c680490c121914109864307d21e242f985ef044208d4627841104ea07d43fe87f9209a3e5c1f284fd008a19a41e6854f099a27fa022c253049900d602480450772184c01a8606809f09d47c34035808a00d402680ef1766184c2f985e108fa01240d38657009e09e413a895917b2313c123825700561ffc61982110042015615981ec809f013401a864f193e325c2f985e108fa1e343c4804f03be237c42c8627010a298c559404f809a17cc2f0847d008a184c01a80ef1766069c32b80bf0c9e327c1dc85ef082e013c1e6831500aa025c2ac80d5193201ac3498c091f1e0cd450d40bf992e01243c687870be617bc05f8417079e12440f48c4f186609d412b80ea834f013402280350c9e327c0778c9718fe184c2f985e108fa01243c6878b0f121e1c2f783b3075219a412982691f0a0fa420b81a70922313c13a826f049a21644038f9d1efe0f940fc84fd0daa1bd464e41a787520ecc3c687890cd209a41099073044e069c6278c9904ea1a4c8034097993e31fc04b8c9681df0134022803518fe325c30983b90be6178423e878d0f1217bc00d84610cc60f5c3278417193e3fb404bcbd913fa09e413783150305010e21d8668806b01141dc804d0be6178423e85ef006a077c20b8015008611c4409846d17aa008c006804d0bd217841d483a300d630041ff90c10af60d0c2ab83351509010e02286130772012480c804280af089c2484043812e09d42f985e1009a11f451785ef006a077c20b80490f161e1c02b84910086319c38d820480af09e413685f30bc2013423e8a2f005e015402b834b0e361e2c3c380851676255c4bd849901de0c5c29687c108e605321a5c27504f200bc3c383b3075229a45f58c670ce23fb41138bc104d2310c12b8a6a812f01142f985ef0bc2013423e803503be105c00a802f07721e343c587890f0e1df45518a9d15422a7c04b826f0d060c5402a8057125e25bc0e283170a5a0ffc0c1849515020d2c1b78488892b0ee41d483a3065a0d0c12890a1101a267c52e8fd9178201dc20f41838f122a843c38aa307520e8c38f871d15022a6c1a1818300190ffe30989b6812f17cc2f0804d08fa01143098096806b0114309804d0be6178423e83e9156211b401a88df012f24444db8cae806b2ac42368045077e17cc2f0804d08fa2b8c0218035156e12ca01ac78b0f0e12543388097167622b4294882307fe00bc01a44b3995e02143b384b319592b8e2f985e1009a11f45178ab108da0fa402280bf07f221543388ab714d21c6e38d871d17dd29a63c683b307522e6413c827517d6319c7f68227178209a4621825714d12ade30983b900924062558c3e9008a184c1dc85f30bc2013423e8049190e2ac446f8855007e406464787670966322a558c78d0f12204c42c8627010a2acc4db8c8f14c71c6c38f8f9894373e5c12849b78f1a1e2432786630cca10ec1298b7504992166409878d0f161e1c558866f156d01162f985e1009a11f42f7840f03be0114049cc9718fe0fbc63740458bde17cc20785e1009a11f40ef80510f1a1e2c3c48093087619a412989b708da011463a8859088232bc4bb864f1fda198c5718611049a2a8454f8cab1f2e1a7c7c740458bde17cc20785e1009a11f40ef8051017e237c0228a1b15c526de2f785f3081e1784026847d03be01446438c6b14c6237c220847112ee3fb45ea40938bde17cc20785e1009a11f40ef80510f121e1c04987210c9e26dc7f68ae316ea0944196874296eb1e243c3880d1fb2108458ac5410e812b8e2f785f3081e1784026847d03be17a413c8a6317a20fbc5f049b78be61784026847d0f1a1e242f48465136e2a5630a86628e43323c63d83ef195d024e2f785f3081e1784026847d03be01443c685e90e422164531891108e22f547f68465012619bc54a4a638bde17cc20785e1009a11f464380bf03be014413c804517aa286e1138a1a90b317bc2f9840f0bc2013423e81df00a211b41f789110086216413c822717c2286e7f686a48e4317bc2f9840f18d631d423688df10aa107c5178b9f0e363e3a029c7210e4e014a414c78b0f1225d40ec46a58f1a1e242f985e907660ea4352404d82ea023c02688290c2a23544dbc3a9076609a42f785f3081e1e343c381df12ee260c12b898592b203ae0758a6293070ecc1d783a9074630f483d83ef185d25de1d983af07520e8c5dc8baf07de2ea24acc8130f1a1e1c534867114d52356328806908b210d242cc04900a2124402248298ca220261dd89828923009c10640bf817e2022222c18f0241077e3c6878712b2204c547866f1525023e0ba865100921e343c587890be617bc1d983a90c12) (ReplayFast.packedGroup 6 0x19a421d80c7096619bc5a046a583a21a943c387890c9e1d0c19686f28d5309ac7cc46a58c9e00d413587890f0e1d0c3a0832d0a821a9435490348d4b1e1c3c4864f0e821d0c04785e90bc21a9434887870f12193c3a085410e860cb401a826b058640d42368c8883a3014c0478049193a327c32781d10d321a446498c99077a0a56308860683a3023c14a8c6f00a6327c3278c9d006a09ac024878d0f121e1c37a8c93077a288c3a187bf189e0cb461986070c22326438081d10f220f1c1e4843b09a619a4266825309fa0924403880511723fcc37181db0e470b8c38dc2bd056d0746380832d011e00d41358049101a224c45a88bf0c66084c10e8b89004e083c17186e309fa092426681d109a62a3237ac08f0c9e1e243c385e90bc212c4357c7430e821a961a08576852b014c0478ab7193d014e02986af052a0cb41df86a50de73e242acd04b00690a561df86a5011e156404b8c9d0e021d9c14a46e18876094c2dbc8a3083d15661df86a5011e00d41358587012e1e6464c80450f1a1e2433483cd0ab10a563c5878715f60a542db878b0f0e2bec14a885311723ef437045b7811e16da357c0530bde17cc312840e82eb05d401a46a58d261aba259c04907660e8c14282810056083a1e1c08f0f1a1e242f985e908ca2a54352414b8c261e343c483b3075219a47c2855b003609a2029c05309660efc04787190bde17a42f086af012e32640a585750a320f0c4a646af8d2e1a6c43740978bf2161c7ec8799012d0f0e4ff8c7e80a712cc0298697011e00d413588810bf2161c7df8fd90f32025c6378c99008a1e343c486690ab210ec26983c2812f00d4135878d0f12093412882530e461f3c3344053811e00d41358c9d0d52025c14a805320691aa60478fff193912ce0478693096616de64e8fff012d12ce3c587870e021d9c58e408f8d52023a1cbc2fb15a1023e4da86f3011e32da0bac3b307460a02047c4b30de61aa402483bb0ca205d41cb85ef0be6023c20785b70e421efc621878d0f161e24348870111022c6c7df83c7079210ec357866904a625f2379c651072e257c37986910d2a26d465346f38ca200d413587890f0e22a43a145b78f121e1c657895f19421a5444388630b6e2c541d745b780921e2c3c384fd0dea16da354c3970d26194401a826b0f1a1e24354861517221992354c3970d2612cc0ba808f006a09ac3c687890d5219a421d845911023efc1e389771306095c7c346a9872e1a4c338c03504a609ac7c3462787de1f32259c175072e00d4135878d0f1212cc33482530c4e1aa463d44b38ce205d461583970ca200d413584591756095c35484b318f51aa63498f868d07116413446718ca20eec02487be8c5b1c0436f462782ea1944259c4b312be31c2259c1750ca21e243c387410ae604245fc4489988223dc621447384ae09321cbc4b308ce05d4239848918ee023c6448cab07de00d413587cd0d2e0e5c65887bd18b512ce01a83b3074612cc142454f8426094c0eb44b38ca201b421a843b0965024604882508a531f2c405439780921e2c3c38697072e32c2259c473091205d463b803504d6023c6448cab07de0f1c41b87911f2e17e414a8250892b00ac7f1447388e612263288611101111ce024878b0f0e32cc2398cb10dee1bcc51282fd18b511ce328847302ea31dc01a83b307460a14036808f191232ac1f7848908ce1f32244c17518ee194421c84350ada10ec65183c70d32433a239c7890f0e1a5c34c8cb31276328a1ffc6910c590f3e13d81f4875f1a5426a84c6869709d40fa43158f1a1e247cb8b9f08461084409826f849a09b61298042840f06c4068420589a6077e86783c8817f3f8440640978bf23f642c387990f1a1e24063842308761c8c5b18668810b22f4443404d950a1c7c55640478fe6075a01cc85310fe18ca01ac0350c121e34024878b0c860fa402685f30bc211f43c483b30752011c0428039044209a43348097087602fc0c1c46d007d02fe6178257175d00fe818841e807300d4304878d00921e2c321804d010a02fc20480470c8a084c1f485f30bc211f43c481df007e060c01c83e3108621245cf902f083e07dc21d82e30cd241cc15b40398f1a1e245d38b7907c620fc42187a71f2e2e7c01c841f084610ec03c85410cc6093c327820718cd060e01f80350c121e34024878b0c860fa43228213008e021402680bf0812077c2f985e108fa1dfc48883ff18cd00fe01a86090f1a01243c5864307d219141098047010a013405f840903be17cc2f0847d007e0ffc0c141df8f1a1e24409846d18962e145d781f50ffa1fe43d58fd91f2e00e4126825104a601e433284210c9e1c8c86041a78c9e2b0a0c1c03f1222323a05fc78b0f1a012430486450c8617cc2f78411046a1a92042c0470f161e3402480350c121914109864307d201342f985e108fa1e240428183046a3fb420481a704ea07d405f87fd0fea31ac5ea8c2f0f223fcc4d283c9105226dc4888aa1153e1aa465941a7806a18243c680490f16190c3228085030617cc2f0804d08fa3fb40238c4b08da2f3413c8911136e319a0c1c78d0f1217cc2f783b3075e104411d846104ca19a2042c0470f1a00d430485f30bc2013423e8789143e118400d866307b6193c075808517aa323c4d28279122102162f985e108fa11b404280ef805a)) (q (ReplayFast.packedGroup 6 0x2a762e184d09537114c1c64a958c02098e108820f056e0aec1bd829f06420b4c1db426184c609741db425b84b609841db4a8b86c61e3a544c79111252a1630f8646950318843034a6b8a661c42534c4a114cb16fc2424a638c3e083a52ec01908b209940504a2f844e004c013860f0c3e2d540f5808f006b083c1c08319006928b630d81ea945702d43dc838a944b170439e877691bb008430d88dd086e3e1429b85bf0b2e12742fb479b8b7a1e6a511c441078d287e2208a1b95760f2a119c013046607aa4ffc5c9037527f6254868e93db0d8c4ac435f8026089c1af49eb8b3e17da1afc1e906be07aa4e9c6f70dfa14cc38b45cb8b961de24e8c3f1078d273e4af8632937b16fc2e284d0936f15b426849b5917a22423cdc5310f3526c62388422913722f444d45998b3211924d2c37913370c6c4c247b788e2108c3db80b6930b0a941ac83b6930707340e580270026260a34fc1c703961a7a4c1c22700b125ee00e81c9039641aa4bcc01f0245259e0e481cb024523f60e681c7039625e447e80ad12cd1696332866706c616943b14977893e0a8c347495fa09a224a4acc6010bf619ac33284a50d1d255e01290b4929b14bc49dc5c50bed24460008f9d0f523dfc1f2803b03ee13f40a482e3028923ce2b6843691bf3dfc7ce83e50daa07da461c5330e29190628a84cc86530ca432041958b2a200c82e8755066a065231cc4511f4d09be10d863304de07da29dc5310a76051231bc6390c6d22fe0cf88b5802e04820bec5c902f922b629e87168c8b180c2ff864491530564203805a914b15b426748a388c22c9a44ac5990b3e133a437c0a5013e0a9c08248598c9e41ba01ac03517c5067601a819c90ab00d4594479b806a1e6a223c035088d1d1e01a8746905300d44f6470b806a1c2a411c035213517de01a85f6876f00d41db481b934e0f8a409c54108ce10e2405ca5103b1202621d87ff88ce10d2370c6e114151fa65448a8b0e3a2a12240c4810cf91f763c981da8fb70f2c3c888b48fa72afc1e447cf936227d40af8ae682c305844cd41679312274c0b389ce8f7b13242bb47a7815a02ac2db478d81e6016a3c5c5511fa91e2610d81f48f0f00840f4477f801e2fd23bec33504a109b61dc826c8e430fa41f146f580d628b2379c6970bf11b8657a815f13791b7e7cb88a48d5f155c19a903482c305844e8469f85f604fa338c00f1455190e7ec87f08c5f1fa40ec46298882031a2f9c8f70d2e12022f7c2e3010b230c46d40518d2e021402845e990ee22022f0c067033202922ebc3c1098d156680490008913008c5f343df842e152a1e1c25115e202da1d9c71d13d50ea6034845308690e8e27784cc844301b402541d188de00fa065c43b007d024e27e83de811f004c3ee40538fa6032c0d540518ece1b7a024c8791101011627c908c806b023c02887890f0e00d464f864f0e8601440478035193e193c110805300921e243c385e90bc20d043a08577077a181c3098092806b00d404780510d2e26d464e4035806a09ac3c687891f1e3e5c0e880450cd1074604780511f1e3e5c01a826b0be617a41d983a30ce21564196824d03a211945d9861304ae30cc01082bb050207ec0f441d1811e0884028805308c2024a0bad033083d052e00f8ad681d340bc04bc21903e901461108053006a0ecc1d180970bfa17fc30980510786003c4794097806a09ac0748097136e323a04bc0e9012e1a5c4da8c8a81d311b401a826b0f1a1e243708175006a0ecc1d185d7050a00ac110805307d209ac1d486050c9e07441298657049a052c40680510e423f64211854101d20d0c7d6806b206d074632781750bae0884029808f006a09ac024878d0f161e243c385f30bd219a421d85b7083e214442b88970f3209442f7846503a2095c244802103d2089c0fd86f70c521a7c657462987d20fe442a8b990ece2e522f7c03507660e8c142822100a611847d6805083a3088402983e917722f0442a872903a11226327822100a60fa401a826b00921e2c3c38c3d091218bc31445d7811e1f6a136c0210019088602983e900921e343c585d680a700d43c6878907660ea41d185ef0c26014c13686650cc611841348221050109b63c580490f1a17bc30980530c8a00d41d983a3050207ec04785f30bc211f4142864f0c86102401585f307520e8c5218a6506860aea029c053011e09b464b438b90860f8a136c38b04da210c1f18c868d3f23dc656426d806a09ac3c687891f2e2e7c126826d083d17be04785f30bc211f402986af07161bcc3088cab190e17bc2f9840f0f161e245818b050d3e1f321c5c08f07151bce02986af011e325c01a826b0f1a1e2437986e18cca1b8433146f38bde17cc357840f00a6023c64b803504d61e243c385e10c9e11f46578b0711f22c12357c03507660e8c3048a1f05011a9634885f88c5f07ec37b4053936a014a161c4670fbd014e04787890f0e17a42f082c30962014c32786ae896713540ef43158432075c82081f484df40bc44a41d1806a09ac3c687890b0e031c3cc826e80a70b0c0298cb70d3217a404784b10bc215d40e8803504d60ecc1d182850b0e3e3c3cc831504a2154c196895518450b0e02986a5195212cc1618cb28967014c3528cb703a200d4135878d0f121a443808f8f10a63e5c43f88b9049a18cc31782530426) (q (ReplayFast.packedGroup 6 0x1f1c4178549032203b2175c005038e05744f442c78536126416341fb838e07244dc815f140d06be0e381c9000a178c1d0877703fa17c41d687150fca07340e5863d0c7601840fd81af006200dc4a441fb838e07244cb815f139506be5cb876717250136002804d15e5064e00281c703921b82026c1c7039225a2002c1c7039206240fd8b9d009a193c0d78749000a2f541a78c0503262f3419985ac800b07340e4800b000a0baa2d6c64f0be217ac15d86ef002e259c303861309f50cce26884fd15d62ff2175c09d0cc2027a174c1c7039600040a0428f80d210da0fdc1fb009a193c3a58c01051d0a5e12b897c851f178c1d0877a83f707ec0e381c903122fcc0c9804d179a30540e683b107420a3c5fb8297050209d42fc879105d20f2c03c807b12010ba61d683a707620e8426984d5099e2f7214bc1c7039206245f98193009d0a3e32785e30bea2f84228806d090a10c20fdc1c70392062460281fb051e064c063428f838e07240c48c05039a0ec41d08467050211c447541fb838e07240c48c0517e60134327843b08822fdc0fd8297051e11b45fe42978c26094c12b866717da00840f4863f1f090a3e21d86c716de2fcc03983ad039a07241d383b1051e2fb4134823b042e264c03b8918851f184c7c283e917fa0f8c4218f97201507ee0c985870f3240340e381c9031201342208bf70c2610ec32785f5076207ea13bc3e307d22b3a0fdc68f0ccd06be026864f0bc60e843bd874a8327071c0e48189009a2f3460a864f075a0e9c1d883a10d221a543a58193183506b628a84d083270bac5ee404d8326071c0e481891842178c1d385eb07421de413b838f0ec601340d687e90e5606ba0d6c5e3039a071c0d641af8fd21c9455c41ad8bea09e45e180d7137611f2026c1c70392062460a8693009a306c3b38aaf0ede09e45f78bc313763012026c1c70392062460a81c70392062402681ad155d01360d78279009906be0e381c903121dac3b68b5f037a072c0fd87e913d225cc57a828f04ea1d440d78bf305fa2b320fdc1c70392062438f8aad035b09d46008bf28327071c0e4818918420e9c2f583b1074206b413b838f0ec60ba40fd872b050a1d9c0548193183507ee1978333038e07240c48c150be20eb40e586a918361c4c0fd87250e9e0ecc4c08b510a5a09ac5af81bd07620e8414285f3015216e424685ac83f7071c0e481891836072c4c38b5b0e020c5c1d883a10502072c4c38b5f037a07bc15d81fb14b200c414b821e8d530ec41d082bb05fa0a02174c1c703920624610838f182a1a4c35441ad8bc60e843bc41938d9a071c0e4818918420e9c2f583b10742072c1c7876303260ccc38f897f141616ec0d687e3103a0a040f782fd15b60c241744193838e07240c48c1513d226ac57a83770b7616543a88192927f2d3433e481f87620e84142478f8a5a207a372c7670dc91c76328834f80d2116421b427784ee0ae2029c34f00a509de15e83a70bd6071c0e481891842073449f871d0ec609dc1d683b107421e3c16b8bdd17da1a6c4be493f838e07240c48c21039a0e9c2f5893f12ba1c7c4ad838f0ec509de12981c70392062461083ad039a0e9c2f583b107421c743b1827717da095c5ce80a308b230142a8809b17b91e3e15c878f099d09de1d385eb038e07240c48c21039a1c7413b8762928713ac267471d92861c9438e89449287250c3958962821b04341e549bb80da07340e3826b01a200ac13a8bf2832706b40c987e090d711c443543b387661c9438f8a0c87670ecc4f4476f84d607340e384670edd23ae06b8bc28edf035c3b74193a0ba064a3b7c0af17850ca605e852b13750c4e2f881c706260c3c4e589df0d7e0ca23abc5f1075a071c47588e50ee21b34389869d0d722822373c5e307421b9c3bd4753838e07240af86e903fa073448b8499069217c40de8757168e259450587450d3a32d43a988e30ede21ea374c5e307421ba43bd4a098ea6282a4ddc03302991bc60b4898e85d70aec37884d08523209414882ea905b20b4436850892d326ec0af8a0892cb057c2ca8a0a8fcb071c0e481cb12d2057c4b241af86121f940d74c23838e0724395871f0dc13026016820e98030bf415d4bf986720ae25f5c25703ad2b2e1f78aca97cf09e433d4be3864a1afc38b4be188a210da5ecc367053a09a25eac64f0e952f4621b849b08712f3632787590e912f0600a83d4977321fc3f54bb3893e1a3a5d7c003216d2eae26a8a8c975315bc2684ba78bfa1b0c19286ca93370de40f6899b2199253624d889509a225342674b99867e0be415d4b95801e3eaa5c8c6390b7e10da5c7c61d15852e261718142970b07340e383b10742035c069802b05012de628c814296eb0fa4109864896c707340e3904496772cec6404b4187d2016a59dc56f17f92ca682081d6964f0fc458ec21713ed2c6e1d683a707620e845db856f17392c5638786c480a7014c0c94b0584a6076a581c3fb07de2e0a57dc3210632083a573c3fb0e020f2454486328f7b006413281ec832f0b540cb40d98b2e16f43de40d781ae001c06c47a580b2017c25587a495c70adc1ab82ba95a3017c02c8531095617da55fc4751ff92aee004800b05560a7c06a4ab78a621462559c43d087e20b2558c025028d2a7e54f82bb06fa06ec54ec51315392a7e1c1813b0376) (ReplayFast.packedGroup 6 0x1e140e24b558d222eaa02bc02700ad0d3e329834e8c5b1a443164b158c162c52249c65109250ece01183b291bf01bc46f469f805a1a7a5a8c00f01e6008c02e4b4383320612594c0b70a820cb40d2818c8a9f153c3384af58eb21d02579c8d705d52b6e00e801119f92b3610c80469573184474b40358c1e00d2381c61f04621c0a546c235002607aa1fbc3bb07ed27e64fc8a8c955f1d6483b4aad87de2b92546cf9d1efe0f8c50281f491bf194c46f4757857a1d5a53ec2751f75298e1f782190a95297637f8648845308a453140358c3e00d252cc5551e7528be3ac86628e5f1d9c3974a258aa6108a506cb7103f9282e2e3877494131d3438086b0940f1d9c0484a0584263e0a500c4590cd50e261c4877a93f70aac11e49f98cfe19ea4fac2530ccd26e63ac89b9179927be3ac86ca93d3084c0fb48d984f209423f3c44104ae1f9a364c2bd11b21b224f1c8a10cf9277e2a98ef693973a2c34c8996937b1dec3a047798b8e1de24ddc887117a07f24c1c6530871015e4c1805688671504219435f9eae1a5c7aa405786be015c113808f041e07ac14e838115f60eda01acb55045207ac01a81e893731d044d5c37f0ef5266e36586c3064a230a4cbce7d0d2e39fa4c5c2751efa2d3433d446388ba118a4b2c25312c9261e30886091c4d260630886091e8925fe2388bee91e7086413a88f292e711bc4fd887092d3184c7504965887619c2456c6131159258e30a86110c123b224aec6110c123c024adc6110c123d924abc6091ce1253630486111eb1252630a86131ae124ee30a86131c69246630886091b710a3630486111d01087e146821e922f08645f548f39652025a471c8e3110123ae02c879700bd20be30a882e91cf18246c448e5a0ca0f8a471cfbf102d237e2b984388af30fc42bc47ff88761ffc1f148dd87de212441e83e31012205a46cc6ff0c6522b630886091e5122a6079809c9147037405a45798af2274243dc21300b116d610e85b4905f184c3048ea2903b0fc41f147e980b62d0c02c47e587f233523f1c4d50d551f4e2788407178117762ee85e708f91f3e1f88704837b19ec0de80968f8f086410e8d0e8f7b119c382446388c617da3d7c19902451e3e17f81448f1b027453e80a48107001c00b85350a62048c041805a8eff0c9438b477187f608743e9476d8392073404e476b8cfe192a105c2fd04151d5e10981d88ea70e0415d475185fe43123a7c3f10fa5115e3a685268343005c23181a10149113622684568e8b1ce4392c35d0ec51c562ab8fd48e1b10e45e8893a8e07009c10746f1804e1dfa376c1cb03920482375c83d07951ba628a86fa8dcf26f423f46e584ce097c1db46e185fa0ada35dc1091b891ae613a80968d670cd47be46a987e20f2232cc5970b3e10da32ac1091ba918f6129867f0cd118ee28684e3099918d61e4870316ad17861f888ee869f15b41a785d5929a10e22e8c587205e1eba2e7c58705c640bc0fb45b583b21ab431945af91ae0f222d6c3ef03bd164e10c83ef0fa5163e1f882170fa5115e22b85f68b0715b438e457f88ce2352163c2751905070e0e1878e838b0714163419d80ce06722bec5af0b05152630c899a8a5b237421a452b8d2a2eea293c6910d6514863488a8c892711445c84477803e22a21e6c00f12ad0ece007878c848319445f040458c2e007c022423f84820eac11f4399802e17821cac06914b90d3e32988f2835f00b40d7414f8c2a053a076c37f01d90d2629c8be2866718543de4331930628ba195c32b11590ca630988a286270dfc512430f8c363e12184c8df0c650bae1fd83c8852711d413d87de83fb1a5c37241fb8afe17742be417d800e0544400817d027d06f647a87f8835f18841828210832b0bfc15b41938b361d8a0c8c29d04fd059e15686351765053e00c826503d1053630085fb08920f5c24e843481db1cf42e08778817b178c1d0861d0ef501362f183a10dda1dea002c005009a05bc026800502ca001402681c7039205ac4c5404d839201344d58005038e1bc2026c00505d602f40768331009903b60e681c7000a0bac0af891703921e143c081fb1416196432d89f5014601dc5ae40bd839a071c00282eb02be245c2f181c907420a4c14d816703f6195432d80bd0e921de205ec1cd038e0014175815f122e0a6c0fd81c90526059c32e89f50cb625940c9834907661c344718395029d01360e3800505d6057c1a487e5037a07241d385eb017a17442ea85210a4e14b42958a05140201344f786e7062607f441887570e32308c35c8762817b071c00282eb02be1f940e480bd06120c5c18789e3009a277c37481fd01da064c4b2874518461c3447188d911ce05342da8a050dd606bc3a981fa829b07340e3800505d6057c48b81bd10f612643b881fb0d9a06ba076c3a70bd61aec5ea8762817b07340e3800505d6057c48b83490fca17c40de81c90bea42441cc80bd065227bc0ca80ed032220bc4b285930b1e1f3c0a68a010cb200bc1e681fb0832189416341918152071c00282eb02be178c2fa8477090a27e2076c1bd05d60d248488195106223943e38549039a071c002815f122e178c0e483a1032203b42e7807500ee059c3e7866103261d5438c8779076506560e681c7000a0bac0af89170692072424984990f9e07ec32c865d0326059c03a81948323)))) (q (q (ReplayFast.packedGroup 6 0x2f42a0823b03221d0c196829b06ea3f6c211437588da11c45e943558d22013a0c8c75903210b860e681c9013e019c026864f0016001c0e5805b0c6e016214dcc7d17ae178c2fa847f0be20ec41d08411170e0fc4142806283870ec41d3801704d102fe05f824c833b0ec41d382690bc60eb40ce864f10b2122c30f80bd137208ec3a081918cb6070a046c03f07620e9c13481cd0392023412983b1074e09a404c86090006001c033829b039a07240e5812309a6064417087f100b61e4423e83c8862f09cc18a42e18be207342fa81cb07d2106443d86aa85372fb414d8109186d0a6e0e481cb0246071c0e586ed027e050415984c90009026601f83b1074e09a41298c290132000c003806705360014196824f100a3fcc0c8429b8bc617ac2bb81c70392072c0f1c1410992048a04cc1cd0392023600b809e809b178c2f5857b033900fe1d883a704d2094c21d804d013202342308c29007e2df434f8c45042e31b40f1832d000a0ae42a082bd0842190c0e941e398d231b4834846708de2e145e7403f98da00fc011886b179d00fe0e681cb00b60fa463481d1007e2f3c2338b6283bb0e9c1d88682838b11d41f3419183b60af4376404d877e178c0e381c9074e17d42f583b10742035c13484650cae197c33083bb009a06442128427000a061c006834303c60adc81087410dde1dea0c8c3a70762035c1348191003a243a0c8c3b1074e035c134801d0321070e2f883ad0bea27da0c8c04d13ae17ac2fa83bf01ae11941dd83a70cba198432f86570be20eb41d0800d13ca10ac0368005068640843a0881f017a106438b81c508fa0eb41d882430322070a0e2c5e307422a043bd404d805a077406b85eb0bea0efc23283a70762195c32f866113ae00040038269075a071c0e483a10396090c0f581c505360b842128005030e0d0c81082b30e8201340a142e1877e17c42fa8419005206461d0819100c62f2c5ef821b16d5018e0e681c700c50a6e0ee89d708f9071606b865f075a07744eb85eb0bea0efc23286610cba0b842f88717075a0ec412183bf0be217d420c83a108fa0a040e1c1cd038e07240e58a3912d627244ca8a3d1476247450c878505360c5c2ca835509320dd40e181c50b6216e44d784251465077606b85eb0bea0efc23283a70762195c32f865d13ae0b841dd826903ba17c41d685f50f7e27de30e841115f10b8600083b1074e09a40ee82e103d5077600081dd0dd9275e06b83bf07620e9c1348025002617c40e685f50396016c02c8235081d04be1dd812e921f0b84376419d800a17c42f181c7074e17d41d0819c81af25ec06b447d96062e341f88c8480c7275c031892b0162243a031c1cd038e018a06bc09901ae10ec22c865f0cba27da06bc3bf04a610ec2fa85eb083611941328099011a035c5628cad0bc607340e385f5005611f40694ac59642180c004841b0bc617d41d883a108fa2e14142820d0426075c3f887ed1fb23e5c210824f0a820cb4002419d833a0d0a06bc5eb0bea0efc20d84650132099421d841b0bc607340e385f507620e841408ac508fa035a562c253195a2c745624cad90d62f1a562c86b16d62f2c13a8ac515d92c7612987e8950b09d423685b693ef094c61887e918622c745c383bf0be217d42088c7d07e227dc109821d150a32523f4c1cd039600943f44b1d970e30c46268b1d07e231f2655c4f109ea17da546c60f151904be011812e99530dfc1a14ca785920ada53dc53914f5328e10082b699430aec016839f06f610546008151211d327e14f8211070e0eda64ec3ef11dd32662208fc298470df461145c18b821342105c6210415325e31082fd053d324e03680da853f083c14f821098830d741a1479f8ef61e7c2e384d08eff3de462085338a661dfa647cdef08da37b2645c383028932261b18762990f06ec01481449907009409f4a5998fe398c52c8f3298ff31ec7a185571cc931ee2a985511cd927961dd89e487fb0f741fe4c7782e206ea63ac0110b4531c62fd86010cc531be153826897c7186c0f44819a1423e4a256c4ad17c5152616b85488a4b01a402544e782a2048209dc2b309a2133c08e813b03110c2e27384ce858b04c4006412b84320fbc2c883e30e0a20fc4248f9d0b163fcc43b902f03b218cc0fb834d0616149435682c5103204ac26d8c6b897a214a131c6030012098a5e6c7590c9e2f343a185c10b2e15da178c2f105960ada3d2c025002205443d24c09860a30222d1c121024e168c0d149a5856e0ae40f589a503d9319e10b904281ff03fc11b840b00c1316e016813e945b00845164c598a2613424efc9df1dfe392c2ab8eee93bf277c2aa85511c91277e4ef8e528e1b19643864c4f85ae18640f34c4b85fe1bf2623c6410a2a0bfc413819498870bb40168c2b056d310617e86210df930fe4288c3d912e23da619c7671c8130be233863898570bbc191813e984f0614611c3830575301601582088b5316a40d14c01805a30fa5f1c2af020515262a482b897c31334000861716bd2eee04f84a1018621ba5d5c6670cc616861b385a10ec5175630085d5086d1c36297870c96bf2d7c8464b938882108218fc319063e1b125c8c199030d2d7e1ed879b099d2d76171880093d742341eb852f13d52d6e11a819690cf09d443340cd819a06321efc3f107bd020e2978082838b) (ReplayFast.packedGroup 6 0x17c42f181c700620b8c5bc8c83027e065415e83b1074209fc003803300f2071417182bb065a02b64218f97209101e65e58b9b16d62f4c03c83e5107e3fcc4bd8bc704ae085c0e9407996d60fa432d83f100ea2f3a018c69f009a071c0e5803105fe106464182bb065a01e47e98bca80f317c42fa8079011b104420b807b8ca22e3a03cc3b1074209fc03d80630c260f5c2128279039a071c04640758c3a183403a83d680c7001c1dd806305c210b403c407b839a071c49c8a770156278203cc5f10bd6125c27d896680c7018c170861d1f4e01d61dd842920dd00ce1dd85f1039a07242fa858d10de1db406b841103ba109421481e5179e018c303861d05c100c61d883a10d3e09fc02683bb0be2178c0e681c7039217d40e58b79006201a42c6809f001a404406b8425027a31145e78b7d082223f41398063006624c2018c3b1074e00c44bd82688063072c2f885e3038e2de41d883a10d3e09fc02683bb039a07240188bcb174a01d4212842f001a404409e8b7701be241c492807b129d01d61dd869f039a071c02a842b001a404409e8b77017a037c44289528063072c2f885e3038e2de41d883a10d3e09fc02683bb00622794006842b085e01d45ed8109178501d602a8bb502122e7202ac1cd038e072403c87d900aa296c03a899c80ab02ac05789f280630ec41d0869f04fe009409e81cd015a2f4c5cd8b6b017a00c4492824704ae24f402a8bc68063072c0ce896d006600c42a5419d8392091c12b8075178e26a402ac61500a902f60e681c9134224c403a8a5e815b07340e381c904e626844ed893114be02b403a87df1759028e0848c1a809b1a7c2a085e3038e07242f583b10742072c01f80a30aee15d402690b9218a16e4003806b00ce0b8c17f814104fe13f405e896709a60b0c3738be5177a06744288f7f200106762a0819c8dcf134c2a086e7176a2e6c34c84c718764002373c5410dce1a6480784c68dcf2f6c14d825712f630da161c3b1074209fc6298c5f17962e9434c84c710c22e7c0cec4210846119c03c40bd9922326c6268bd70d3240043fe8865098e134c4b340a38d3e071c0e580a318fa313405e81c70d3e028c63e8c4d007e17d41d883a103961b9c13f8bd704e6067427e82c3027e0b8c23a87de858700fc05185f50dce0ec41d0869f04fe31345eb8273033a13240008966833b2f5c63e81cd038e072c1748141000e00943b68b871762037c23a892e817b00a40a0813f09fa132417180bd0219044e1408392821b00a40e681c70726067406940a3838e1a7c0e580a30052050426483b107420a040e38029039a034405ec00312cd028e0e3803f0d3e15040e681c90bea0ec41d081cb0dce09fc05e810d014631245f9846f12e613f41748141000e00943b68b77174a037c482815d1225028e2a081cd039209cc08981e3084210ec03c80a31759078e42888571efe05fe3cc8b3c82271504237842303222142086c0bd077a00fc2a08bd30e9e2f3c0868b9b00e21104210884f00963efc4e88b6a821b07340e481cb014610ec210884f1f7e005c08640bd858600fc1d883a10d3e09fc05e8be9038e311c5f2869710a63e7408982e30d3e2f2c7bf8f7a82272f4c0e381cb028604fc64184fd099200045b583e514de0fa43848bce817b178c1d081c7188e0b0c3bb85f50dce0ef434f85410be20eb40e681c90bd6072c0f18185065a23fc174814321124044171890f123a11bc81a827302fe317c5bb8ba50da202f40898465162e1c4a48ecc490387070c824490f839a25cc6248bad170609cc06f893091ff071c0e485f5039613f44b98c49209209cc403880d1efe07e47ec82e3084204fc641843b00f200044378bac83c7071c0e481cb0006001c0f1487b8c2619aa40fc43b1f85035e0e681c90eda035c04f4099839a072c04c474f8392072c27689788e7f11442ad468389aa1d3a330c21703e9197e23a8b6a8cb72dac1fc8bde852b193c14a46578e7e2bda321c011039a072c02c805b0c6f084c1f4854a850f2f6c6408c530bc607342fa83b10742072c143848508ea24bc4b78033129516e600185e3038e07242f58005030a15da20cc1c70396106205ec1cd038e01e406f87d880f307340e380bd00f216e403d89090162247a2dcc1cd038e072448080b111fd01e60e381c900f202b403b8988817b165403b80bc8b2b07340e4892300f6241224cc697140d11f613c85f2884f11c413c88f685c30b8423e8c6888330bfc09f43758e0209ba170c47d18e60fe45be42c3868215c4002429b9532070e7c09000833b09ac1614191838e072c7ce8f7f07ce07e427e8b88817b071c0e4899f0156263204cc02500b5023653c8927015a275201fc97b007d01362f185eb0aee0d042ba403f839a07241d383b104d200fc046861300360ca41ed809f000e019c02680990c26193c1dc85f10bea105c24585f10bc6071c0e5814109da146204cc1cd0392006c04f83b900ce013432786130c0e001c19483ad038e0ec40e5840900b208f41008c82811b026401f83b1074e09a42f881cd039217d40e581c3013e001c032808d017a103c02d40bd903e17c42f183ad0bea0ec4122841908fa11fc0318bc716d62f5c5ef8bd3043a11b4519408d87620e9c134803f039a07240e1809f00ca002c033804d0c9e0234303809904a60eb4170819d0c3e)) (q (ReplayFast.packedGroup 6 0x11b4445414388a21944331413d89de0b6436541138a822e4a086c611155d035e008812e817b095c3c98bea8163095c43e40ab8022048a051d01d15310266328866a811b0cb43ee407782ba01f203ac27b0be5015623a870480a711d41f1403f842e076201bc3bb009500ce81581f8806311c45124005806200140e381cb0066000c00380a3027d00ce34f8053006600fc0188005065a015420c800100521db45cd8bad174a00dc5d840558d3e014c019803f0062001419685f10bc6071c0e580550eda2eb45d28bb1006e2e6c0148141001a0ef428c40558066071c018869f00a6001419681cb00020ba409f84fd05c6005c5d68ba5176200dc0868b9a80a71a7c1d883a10502071c0e58053005204fc0188005039a034400180a280a700cc4bd803f0062001419683ad038e07241d883a100aa01d45b58bc70d3e095c13f823b1796093c10b8805142e271c4c98a131fe616c40b5858904e2014c0e94075876225ec02a869f074209fc03a8033007e00c4002832d00ee309401b8c2c80ef07340e381c904ae093c40687b3011a2ddc139891f139a266403b87a6811b095c2f181cd038e17d406f808d14e22424058847f0b29015602a897b075a07341d881cb004a005404c805908121a7c11e407580aa25ec019803f039a0ec41d08bd718621a7c12b827f189a09cc0468315170e325400a840901310156039897b006600fc0188005065a07342fa85eb07620e84232869f04fe01d4055805508ce044c05e8c4d170e035c61840bd888202f2089c1cd188a2df461480d784e6023205ec1cd015a30945b9827301be24b2056c25720d102ae1d883ad047617ac2fa807308ca00fc5b58bc717962f5c5e78257042e110450a407587620e8434f827f0bd617d4019807308ca25ec01f8031000a0cb40e681c7039201d45e38bd7179e095c3f384410fd2248452d816120d2000c0c3876e80eb00cc1d883a10d3e09fc2f585f500e6119401f85e308fe015201bc46f04e641240c88806806700dc2fa8033000e00c400283a1074e071c0e481870686194c21c85e3090900de0188005038e072c09f82b3006e000c376404d908a22f41ff4037806200141d083a7038e07240c383430ca610e401985e30bea1212019c1cd038e0ec41d0806d07261a7c1404031839a071c1d883a10d3e0134018806d022500c6026869f038e0e9c1d080310962311c2b7856d06860aec1718075015600cc0038001004a04f401b40338d3e013401884b10ada15bc1d083a706860aec1718075015600cc05680bd0c862daa05ec97b0e9e2f1c1ef8bce815b00c405580330d3e0134258856d0ade0e841d3834305760b8c03a856f07420e9c2b6834305760b8c14940ab806600c434f804d0ada15bc1d083a706860aec15c83b104fe0eec5e58bf318ca0cd405584c9027a02b45bb804b039a072c0018069085610bc02c8ba520e60152056c967066a07340e381c9015a24340ae8902815b037c00b8ba4815707340e38a8313ce02ac49e40338d3e013401884b1038e311c2b6856f07420e9c1a182bb05c601d415c81cb09fa0ba40a08007004a00dc0198c5e80eb2cec5e98c8d066a247201bc56f07420e9c2b683430572133454584d30bc61ddc1d8827f0ade0e841d3856d06860aec17182b9057a00dc5b5897b0e9e2f1c2c78bce806f15bc2b681cd039209cc80087f91f2e00dc8248075015a2e5c61080df02c62402056c1cd066a2dbc06f89330e3e24d203ac56d09622c6c3be8bbe80670e841d383430bc61ddc0e681c917962ddc5f98c65066a00cc5d2858d01ae3112019c5f1075a073406f89450da20b64389894080631a7c0e381cb006213f40a182ff0066314c62f8507189100ce0e581c7006213f40a0802502860b8c34f80330396071c27e8141000e050c17481c900ea0614051c2b30dd901d60e581c709fa050c17f80a30a0e04245fe4037839217d422c886e80672f6c5c58273050d00c601880110062005c34f804d0062000420c8033038e072c09f82e30006072401b8b6b171609cc800810916de06141968fa2806f071c018800307620e8434f827f039a07241d38037065a061403a8109178625ec139826917da2e74046c0df04ae247a03ac3ad039a071c0e483a707620e845ed8bb717ba09cc06f890102be242a01bc1c70396000409f8419075a07340e483a707620e8401b8bdb176e09cc06f8901121624a4189893502ba1f242dd83770fc206aa01bc2e3000615040e381c9011a01d408482b305b225ec00f8185173a2fdc5f68c15006e0eba046c69903862f9203ac541075a0e9c1d883a112f601d45d08b9b042e01e6139900680eb07240e5897b024a134c263885f1efe00dc8008bc6806f21747f9825715d900ce0018541038e07246298c5f02122fcc2b9818518ca0cb446d403187620e8434f827f009a17c42f181c7039600c41718b79027e320c0ca8007057a0aec019832d006e2e944bd8c2500c7095c3ee40378d3e01340e585f10bc6071c01882e316f2320c09f8195057a0ec41d0827f000e00cc03c82bb065a00dc5c180ad0cbe0f9a01bc69f009a072c2f885e3038e00c41718b79190604fc0ca82bd07620e8413f8007006601e40e685f5017a2eb413980df006e02344954037839a0ec41d0827f039623ec1d683e900c600dc03a8243123502f634f804d0396) (q (ReplayFast.packedGroup 6 0x5ec2ce8f90950f194c2b684308e5f1a5c3974a8388a2184c39f853707b505b6238816d13612a0630984510c72124c53b4a7b91b209e461e880694ef28dc567849d085d1ffe1f787fe94e320f452888351efe297e0fb8a5b8e46076201ac02d0069077611a840903b928f60cc908894730f3c7c0886892a70d2c7c0900a8717254c47b41d388ea000c328873f08a20fa40e9838a84771d6430b83d7021a08ec33143078eb20c1a519c7270cf928c6395867c944b0f8c3828f9d18d528660a8816090eb000c2f5c6170bd511de013840708ee0564081822b1579216e00f870882c3000c0b0458b855a08f21ecc58b0a4621d442d83d8942f3a3474a83ef1d1d28566ed821719a9284e0038144941f00b417d89da940f171c4f049f78ca610c24fac8511f3a2ba24f9c449058527be3ac8a0093db18444f749eb84321fca4f4c53906923e9415b46f9857603b437c49e78d3622024f0c64f15e9276e15b829f853e0aea4ebc65111fd1de626a88ee885b04d4090812500061324216437f8df61bdc1bf8778853f0a7c1088afb0f4d2756306836493a30b4453f48b5833222d20bdc4c902f604924e6c06d069d272e27282c293931a4402485208923007c30d82d509220ada4e3c61706c926e6208810c8a1f143c28b82c2923f0fbc48f8aa8935f05441d949a989fa20024d2cc1307c926860d8899d82a2320a4ccc2d50009230e29884cc8f3713f458f46c3920610d220cc01f100205444a2879b0e162adc84642dd8052290a0b8c1d9057a0652041c01102a2049c16f82dd0246200464185c9004a1c0c20c85fb0c06188400688c30a3205c436180830b51265e16c8194932b0b6415b499385b2263615c82b7065a0b8c0e1498985aa06524c2c5bd0af5026622c809892f70de41c1818492f329ec388496f87de2d5a4b6c065161d25ae4b38f6d0d2e3daa4b3c69b0d323dd24b0c9611e5e1a6c79149618d261a54793495392c20f9a118c2ed194d021e1188086929f06947cd494585e2009c370862105fa325c15d87a70421218614385fb04c227b40f644a7800e1e3a248c37903da07ac18d8392810f187c24880270772102400a86c700ba129c48a80bb010e21824a0c27d041124f623086c6927311bc1f14525877614920bbc6170d960ee400f812705720adc094835d0b5205dc162481b90d211d440d40398d221c0401c493588e2110420f44dd85662d220b8c17109b924ce1fc8a0f14cd202e10e880a9253054449449318a2a26da497c2e313d124b673180691ac11b9e0a884d10bea02e42e186e6925724ac1f78b5892572a4473349298dce17d2493c0251581103e012801102a2017c02c84ab081d02762b69058807b00f404e4925924217e2491c3fb043a07645dc86328dd317ec37447f38fe60762490d04d0f220f9448fc4fd18220f2248ec2570bb1246e23687cc901341343c883e310120f1a3ffc85311c63e743ff4913809634da481c0011205243e13c8f98902315bc40884d0921b17e48268b2f17dd242e60983fe9213012435a49079f2a048a482c5f907f22bfa408c5fd0ade01bc408490383322eea480c06f0bfe012a3cdc151004a17ec3cd90dc91ff1344408c42d099d197632e8a9f188d1b9621a843100de2042082c6530dc901062558041020923f62af8b2491f70de415b488b867e1d2c1c282ba910b019c03281ba90fb0e6c1d2828490c30a84081485f8cc62f64333485d8a620b0a42ac3790725118e2318b528c7f0ab431f89fc880b1014518482980522cfa408c5c303751fa65d78ad684b3204412c47d98a2213423e4c2791be11e9e1ab837b050d098e30f802d05f6182c1d082630c0d1e2e34d878a8b2b1a6c2ca479b95f60bec1688419027d1e5631c861304820ba439f479389be0b0a3c3c49d082d1dde236827520691dbe34c895116ad1db60fc8f81049910a627584288e9f127416147478d223e6238fc1b1027d1c362e485188e17172464146ed8f2a076a373cc8b03751b962b084368da30e7c13446bd8362061234fce731cf615447444365803e13b4226413b8ae2431409d88c48113000c0a8812101120d9463a465f805206c40a0465d988e1454407818109a1196e12b81da8c8711c461f84228bef1a5c3b3833504ea02422fac151028108be115822f050d17c624d840107ad17ae275844c8bc70ef442c45d593961a6c4cb45b98a5e14622cac55117dd15de13983c28a931a544a88870889b1134266452da05a07d223fc21b15cd024e04984cc800b00144d24463800a1522131c00504c511360028b5e888f00144f5442f800a32aa216c0050e1910a60028be0884b00142ea4419800a327a208c00508c500d60028034869f00141a743b7800a11321d8c0050dc9096e002825a84c3001413043ad800a2b421d3c0050f350e860028a94872700144c24377800a14b2195c00510a90c4e002844685e700143a342e9800a20a2170c0050e150b0e00285f6850f00141db427f89aa3f0a138c6bd0a720cac38b82f30289091e001843484770aa44fe41e5a18a0d041718afd0e9507760108be3145a183c187908d0cba191c325861d0a721afc192871283a723d47cb847504f22f9c126867f13e907362838a8683970bfc55841c98c9e2a020e3c61b0f0d071630984510c72000c1eb419d802a04ba0c8c6bf056d0586003805a82bf) (ReplayFast.packedGroup 6 0x9450c805f055602e411e839d064231dc090495d84d622624adc275200d253600882d916cd24664938a1905de27ea480c4d311dd234e10c83ef14e20f223cec219176229c4424891e8f2f2a5453f47818c22184c6cc40bb800e000c02f805901760a843cb417785b205da08cc003068223142b981190315172e3c080d381a636ec48c879d1201034e40783411b7a1a6c06989971b71034e4078341067a065417f869d0b0e40bc3cc8b3d1aa600a40d88ad71856180c06985cb13a51e760d880290a0e0f446cb88d315ae2534171879c91a71a6428386cd077636b44698db909aa221c3528863209a1e441d783e7083a0f2a469c3bb1b5a17fc16c88c505720adc59d8dbd065a1d34443855111a525367f1804b07a235e466483df1b2d2466035890182c6354a115c22b1281220e1688bf8900711d44d688d882c7200c0b14819809633220b1c1631b7a1a5c2ac480385c60aec19681631b7a1a5c44141638e3209cc4018dad08de246440c82bb0ffa24041718fd902c6078420f84230a0e05a41b68585037d24661968341206a0f0c0b58d66900709cc054880302c624040fc881905c60d046b381091b622a7c452834f000e2bf2480c2731f45058e054832d10321ff4826887107ce36b423388df1ace04240b7816902c636c415c8a9f114a15b408e898e903309cc7e6480389fa141c4db8db08f0701bc3c0c1091acd1d560848db10d6b18ec20746b1800e000c2ff82d5024e0ae440c81208cc302c434886951b760c4423684d68b6f02c4348890c89af184c6cb85fb0c821454269870507e23324012827107230bfc37d43518bfe17f42fd86090f7e35e2188c6091b610a3605886091b6233241f888408383135c1f683c8816702cc21e8ab310564214401828d03820e4418887550d6d0a3635a86b106a21d52059c7810f061ac2058c6611202261c139898112b607e417180b3175e02c44a6846f0b6e24642ff82bb065a0f0c81a816b079a0a324adc0b1129a24044c3898108de1ff47bf904d1fb2214c1f38423098613f42a084d112b502ce4c089630166085c81781f48b6f2eb44ae8901130e09cc2db48ad834a26722dbc0b1129a22b42208901130e258c12b85b708de2602480c6610bfe24045d78b9512322edc40687f112c6223612b888c976f02c44a685ff172a246445684410f223f641e584d30842150458884cf12b524064c08963042e2ec4059c8ad07e2212441e8a6f0792161c27e84d3096a13344ad40b192c602cc5d78011025e261c480828d0212256c5d68151153e257464182e3200214943fa8919176e3fcc0584bb7857200440a88127176b3e4c09043e1801e2e5a059c963176a261c1f0806900de2464146866100ef095c06f8aed04e61fac3f890290f6601dc0594661975a25721f0c661107a212445685fd07c12ed6330883d109222b42fe806d07c326041f883c7079210ec269843508ce0f8427e84cd096e256a330c963175a25743308baf042e2ec2330c66101ae261a330c0a9205e258c5d6895d0cc20a34084895b153e2ec410b8baf02a2320c1719000976340bc5288a5e8cc32eb44ae85ff00de09cc0258661175f18443048d3c8cc340bc3308962975b00b417d8ba0974b0af486e4457857a115c26e4ba18bf6276a5cec31b06420ada5cdc6970b0d240e48184429687019c5a14b978776435a5c6c47104f240d25c5c0291fcd29fe53f82b705da0a1a5c4c2bb0e920ae41b18319050d2e1e4e8828705960bbc15b4b8597a210dc22a82c28cb3196429b8b8388f60b0a5bec237050d2de619a8a7a83ab194c0ea4b7784360d2a578caf101692dce2a9897e96df225c33d4b6b86fa03425b1cf9711b12d7e13c82751bd52d662ae82c296771b1436585391f490c261fc821b10fe0c2259cc2170fe527166a882571bc10c1618289c4965f007430782d51346065c15b885503d9269600f8b388fef0fbc4d287f6964308740ec4b1d979a27b258dc2f71941209e41382b6948f1a445234b0f87de289223bc5ed08ed240e03389028eff0bf43bf41c7838e22ea4ccc01d133105de27c817696070cf461342658c360992347c3210d1d28f600b8a3c92cf1a544b34941805625022f8c60d0be117d601285f48287184c0a140578026015a42ac31b10a91d162cd8744871317341c449bb8d2e26ea199c69111010996194846104ca053c199863f1746071a187c5870f3221a20e3c1c70042146c1878a8b0c7e19a2413c029099a2a7c4134aff805a0bec0a243d187720f4257ec2b7022e04fa494c011025e24a24dec88b13792bee09783bb001a016c0348f9e8203040402d43ad87de040e10c803882030b0c29a810302020aac1d64af98eba31ba57ac4d519392b461d28280958b086455e4ac1842e2af612b89528a3b04b445a43fd8a3a0ff2558c32b09a126ae2e389aa8d1f0a9484540db85521a3a069c0090016036c06982a10f4d27b616c89ec955f1a241434a9988ea11f237ec4751f410ce657f86f281db0bfc407851501da0ce214fc6e105fa188414f4339856e134426686f90dfa18741a4419b85f600b403581b11886061415d833d050e250413e82ab01a106160cd8339030912260088488952b0b341698286952304ec5cc86410a2a0bfc0ca8c4709a2045c2e18c8682f70e8c16c82b7026a049616c82b9074613bc04d81250cda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a5c27e86db0d9e133458b826f13d2104c1cb8e32922b39043488e3e817700ac521822b045e005448a8287180a0c8c05d4bb7972a33a2164c691218a187c3018dd100560aec86e82bd059238f414b8b3f1acd0b2616482cf218a0cb419f8225050e250416b8bb7180209ac3a34bb79ba639a423a82791767200c1e18baf89fa069434245af857a187c74182cb050e22047c78ff31f2e23646ea89410456089467a8b211c81169e0fb83ef0b5d022e2d3808b034523ee47d82b897570fe41fd8d909707037c10b90b090bb16f442e4b7d88da18a23dfc2570f7d2d9e264890687b30f741ec84c696b30fe48278788964b0bf4310802d13b52c7e12b8a3895df045c0a24ad183622d0a564c89915de1bd2484c4d5121121ee0378a808b53194443d436986d216a2559cd0f1a6a0864680435d86ba0de41a14a7786f62b441a14a75893e12a40e243138c2e13ac58b831307a5297e00f8b1f09da0c4c1ea43678c2619440a1824106ce199a52dc613144f19445d5447988f22e0a509c537082d280e333866306cf0d9c0c949fb976607124fac2750f91230e29b88c293e7006c034879493a71574592481989ca206416185c509a11bd601486f48f27134426685670f25132e27684ca939714bc4e549cf80362e5a4b1c019172d257630b899b0b36250a3a7c32515910e9e1ed83a72119100e20182c2889f113c2728a870e9e0f5a227c44f13e52526228861314ee23522e2c5bd0b8a10c2123c3d307b61274123492988b6100c00a855a921710ec3c548e78c360d92448c61306c9208627589ec8edb100c1eb45b185860cac62c412582a204920f0c9f5182d070e33f8ba2817309cc3b69001038607841a387fd06da3f6421185b11041016e05c805a82ff40bc0bf442580de15bc212487f8212398240cc56316b1204622a844b05851f1e3e381d88f7f09d43b642258446089414347838796233441b82bd1f2e29d415c478183b623343f884d31fb22f1426747558a0e21c238bc69112d504b609680d08df72e745be45338d261a5c6df435187de1dba138c6fb016225242ff85fd0bf61efc1388d7709aa14cc1a88d730a0e35f45d682ff1ade200438b4351816217fc2fd85fd0f7e35cc05889490df617fc2fd85fd0f7e09c46bb84d5193a0d42299c0b112921bec2ff85fb0bfa1efc1388d7709aa0d4427e8c9d1ae50e4629986f684e302c42ff85fb0bfa1efc1388bad1add09c605885ff0bf617f43df86090eaa35f432e86410a2a0e4401482708eab02c44a483510bfe17ec2fe87bf1ae60fbc37d83bf0c121c043aa82e30f02134c26684fd155220fc43b86330426086c35a8cbc8f0302c415b82bd1ae61bec4a483bf06a2182423f8521197a22c44c3887e8eab17fc2fd85fd0f7e02c44a483511ae60fbc37d86910e0209bc65e804d09fa1d5448d8d748eab134401288110ac624a2026c04d15511c5e058894906a232f410d82eb10fe20d237dc0b10c2217fc2fe85fb0f7e35ea374ca5b11811ab61f489268b6b21dc7f983fb043a16d457340ab82a202aa330c8810b0e3fcc8178a5e8937126c2324635843201e226bcb21051b280c54b416389aa18d2058cbad0161034e10e83f9139e2a5a058c1630162034c30986111b160a346c38d831b020fbc26b8d8d0e021ab433086328d5b224c4488791117a242c1e446618c4a084c10e85b78d6a32fa26bc6110c4a0bc431d871707230bfc374428d9b0636042ff88c9106a3e741468d811b060fbc26a8625039e32fc11f8413043a2b9c51382ff1b190a361f7804b02a20f944b784fd094e36320b1c0d30162058c146431182a2168a146c8c104321fd47bf8ff303b20af414681951b4d0a3630888471b49058e06980b111821ff4826879102c6247c0b180d3016223043fd88bd0ffa41347bf87810c260a3418888471b350c4627e84cd09c61a7431285fb05e21c5c1c8428d8f0217fc54b83ff1982366c025815105fe1454509416381a602c40b1828d0c263652146c0d3016227ac15e83110a0e0a32188c8c113d60af43c087fb117a0ffc146c613032a366a0b1c8c10fea21dc7f987fd0f2240bc10c861107de298c0ec83c90c661ab46d984b50b0d034e05888e70c12184c6d18d9702c636b433084d7062204246b385f90f22034c008828c89af18240b18dad0c26368c26b86090c26365c33085b68b9707e4233895c8b6f17fc2fc87831241135e6d186611b2e135c2378d530bf2161c4908bb107e2084c664806b0eaa359a26bc4d70b6e36ea0b1c6090c26365c6d185cb1022359c0b18d971b4617fc2fe86fb03ee1ff4404878387e2206237dc213042e1d546644163902201b46a98a9f02c6311c6dd45cb86221e0c2ff85cb107a012c14645cb8bfe2ec410b881881631bec47382e3056e0af405886090c26368c6cb85cb12c61334269858f100233224b1c6090a2a36ec34881f185c60aec19685871f3207c45d845cb8c12184c6cb8da305c60adc15e80b1062213542c78cc91b4600442e546fb85c6258c6c186110c26362c6c086fb1b1e1a4c56585ad09fa134c26a84cd1b0d1bee1f782b70c4a17ec8628d5d0212361c4c786911b1a1904269834911de13f437d498f8b5a134c26684fd1595261e10986b493030b2c143487f9efe07d443f8f9d07de0f8c339863092c70b8c15d832d0d723e047be405f82a2) (ReplayFast.packedGroup 6 0x38e42c0c01308c5048673a8e49024239c410c8bc3000a148634c85b2824339d41ba8e57024211fe269894c8243265473180050a0e23bc1f482ef00220b640a88927071e048411b882286eb0dd472b8e4908fe39cc17f8ced0a42264471c452185fe085c00282b7057a1a0c731447f932e0dd66768e491cea395c1ba8e39148a1484739800509aa11fc73883751c721a644298f7f03ee084c0cb452186ea38e4241c01d08c50f7e1f8816286eb001416dc69905af085c42988811efe3fcc169c1f7009b1c8c01f40059cde0014169804d077a004c8088999134620042fa81510d620de454e8884809b39bc00280ed000a39bc26882d31cea0b6c73882d71ce601343838e48809b398c67683f9009a0dd216bc61905ae2d4c15c8b3b06f21ce43b0834285b72cbc1694161899a138c2cb83bd004a012c2fa81510dce170c2c0816085a739bc00280ed05a6001473784cd07be39d416d8e731cde001426684d31cc6036473883ef079220e44448ba50a410f7e2768e5685a738e473a8e4905a600147318e6f099a134c2418e71043213b472b83df0b4d120e71c8e751c920b4c1ef8483042608e411b87f3057a0adc15c88230022139a241ce7505a600147378927099a13442cb840b11860b0c2e185f487bf00145ae42db9cde00141d142d39cc600147378ced042e01340fb87fd0f22133416984d31ce2235c1fc8e5706ea0b6a169c0051cc639bc26684d30d520b4a026c0051cde0b8c41384cd15de0ada002c04d00090e868268aa8809b0bec026435397922ee40ec41919336133c4f68bbc809b0adc16a8e6f056e0af400284fd1cc638e40268e5707be39c426b8ced004e2e841b2404d9c720adc15e800509fa398c0268e73032239c426b8ced004e0a7c73a86911595064600280d98c3e283a026c2b7057a0aec00284fd1cc6013473884d719da009c1d08ba1053e398c73883ef1cde39d44d5819109a6036436083c90e821e443798e768323133c4cd85bd0b364202026ce6f0576001427e8e630c3e1c0c3058ced07e2013473a870f06a5013673783bd1cc623bc19c84d31cee195c26740058dc606447388e4909fa39bc2ed8e6f1cc61bdc71c848308c639cc02683ff1cae22dc30d8879089a001426982bd0a41120e009802119da395c1fd84828def39bc731821914c623042a58e570ff60fe445e8ced07fe00542f58e728dc739bc37185da86a70ef41a986068dc706447388e6f1c920b8c37b8b531ce6398c27e82b70dc6395c30d8021089a134c15e85211162144c18489cb125233b237bce6f0bb613f40c88e7105c639bc7248e63056e1b8c72b8e3904321bdc739870101a6144c67683bd002a404457184ed20b240f44ce81791846221237bce6f056e0af4731861709d6113400a81d9051a33b2371c2bd155220fc7f9900305aa38e20c8c1911cae0f7e4ea8e6e83232cbc0c842939f3a0a4a173c6910d4a214c82682939efe0f945ba81f68323392471c82e70c3a13f47318e6f077a06441ef829319da37345ca87bf1ac506460c88e731cea1a441718649a02e0aea173ce6f0bb638e472484fd0c920b9a07fc50d0b622e1c0a880fe85cf39bc4dd82e68c9339bc0c88e730d221b343128e6309fa0b8c15b874f0dc6133c26988ef07d2255c32482130cc11b8e2a08e6f05c60aec19688db05cd06460c8861d1cea13f473784ef1cde1bdc17189bb0dc51bde267854105760cb446d86e393da39da0c8c1911c7213f47378e6305ae118c5a98a8d057200841718ced06f2395c1f8854b0426313c1ac85e30685064673781910bb7145473a458188160b0a1a9cae305761bdc39d8ca8832339bc0c882d393aa395a0c8ce6309fa39bc16984d311de0fa40c8869705cf178c73b41918c1619841a9821305c6064432442d39cde144c73184fd178a33b430584cf05ce0b4c73b869706720fa41a942d3899e143430583bd0c0e195c39b832b05760ae45d382f7026a0b4c07f828686a7221c33088bd0426297437142e78a8239bc1de8e631806301c17182e505ce0adc15d82bd065a195c73b857b0d2e0ce441985811102221c33083eb07da1da42ed8ff30f96085441881db06a61cca5e2c3df17870b8c4ca4af38bf60d9246bcaf313811a8e17588d70f1118ce3518632977f08643304bbd8b3615ea5ddc2fb16a50b6e2758e7284670b6c1194a4389aa27224a3cae908da251a4a2c8531f3a0f9c23684751c72035c6e2405b8d2a214c7ce8945152e339400888711b8a008c2fc879111920f9417f8e3507d205444ce805b07a1251627e82ff128a200467249458d2a24ee1fc891a8edb141c52346f98d2a246a288c6111c7e24ec2fc83ef080e248471d44078bf21e44464430b8abe0c2a201c40708050e9e71a8015099e24ec1d3450b8df238cc1a48ce51c6e03b427e850b0a22251426784d317761db471c844f14851db61de834919ca13f42698bbb08da2ba442188491f2e40bc0f0843b0eda38d450f8d5b172a2cf46e2476d8eda272a5ddc0151487327471a49458a8215b47e58e3881db03b426846f9869225146724349869238ec34a8e3f132e09ba1a4c26f0a2a09bc31284d1099a065417f83490df11b3e236839784ea2d62137ce411c6e1a6471d86cd122a1a5c721826f107e3efc1cb88211c690e5e17584d313d909be1fc802f0d3238ec36689150c4a)) (q (ReplayFast.packedGroup 6 0x111c17385111c823944741821905c6128c74386950b6514461738293088e144400284a30a920b8c2ac82190a41156634c82e31d02156426a8dd1118e10ec2208d6705ee0bbc1d88671011633c2173c293088e0b8c1738e411ca239f4741821903ee1ff48268791123e39aa173c293088e001425182e6875b110459a42e785ce0b8c1d68e4b1c9e39343488a4709fa133426985ad1c8d0eb617183ad10ce1a447408e6907de230449087fc8dcf372c6758b951ac11afe34885b2875b39e473283ad1cf5128e3ac82950c222cec1de82b316390b9e71d8e3d05c638cc1738e3f122a0ef42ac8a471fbe214c6e284fd173e3dfc4e08ce502272e5426881131ab50b9e1de82948527111c35f82931c8a397c17186090946397434c8853117239542838c6305cd0a4e1498e5105c618242518e870d2a135417b8b870d1216cc50281de8527001425182930a931a647238e4f0a0e13540b183df0a92231c1f48ce71b8e11044d78d5c8527182434c82e310a622e414986090c9e1a6473484d5118e10ec22082f705de35841d8866b0cce1d7455742938a0e318c14946c987d2195a35fc6bf0d92178c72546c98d92111a371c1f90fbe1fe436b87c28d93178c2518e7b0d22191e17188668947182432785e313da1d6458e8379063e0cec1438689060e198c42a83b10946191a360c32d071d111e2238e6b1c82394472f86c11d061b2473e82b7057a400c2c98ff3097a2202364c3ef056e0af437146c18d7e0adc15d832d067e21643228e870d2a3e2a35fc5e31cf9111e00284471c66391472386bf1c9a0fbc3608e4b02c6265472746c1877a391c7228e4d07de0adc15e82951c9e1c0401c892304261ad467346bf8bc6392c34c8e33056e0aec15e833f10a6161c7ce8a5110b208e43aa81d903b619146738dc70426095c7278d5d0d62058a32bc213124d144634c8e351c7a38dc2838aca888f111c28846458c9e27b41668a950d7e1a241838645076241ca305ce351c6e141c34c89951c7e0f7c4a28ce48a23182c2888e5b1c6a39641de864f052a181c72e8691077a086472a85d30c6a214c0588dc906122eda288c60b0a22195c36483bd056e399473c8e7b057a1b02364c6570c9e181c15b82bb057a0cb43648e651cf21b0473d46c98d921a447348e8107de1b8e80189210fe11b262c38f9914a209cc80181db007e374412b8cf1172a02c2360c21907de0d4a32bc29513da0ef42698e651cf21c6c2c945119c7638f471b83bd0c9e0a5430389150a21182e30585e31cb1182e32b860a8d630fa45a846a9856e0aec046c2bd0119195e2f188591cca0adc15d832d067e195c7e88e7a8caf0af44f68a9509a61afc344858f0c8a08dc677460b8bc638ea223c6990c91034e6e88d67172a33c2045c2170b65022615e8b3881070fe43b74005800a1c1c04440058cae020c71c8089000a39d40458e730c1639c43808e630eda034c1718ced004e2e8400a800509620544400899d0e161c3455b85ed088d182e0448005010639d471c8e63005a187c34c82fb041e084c3b783e90652174c6b1408b800a39d434c80831cc6141c3058e710bf2413454b808b19d9020e72b865701051a0e83a87968caf2c94044462f8b0e22040ef8a5110ee134c36481d88c331884604460b84c60222041ce751c72020c00286990112161c5288ba503b1166e3798361a09a08e62838a6e8107001473a80831ce61354109869903be0fa411c892719d908e67398e75000a0f7c7314083847239dc1b0808319d9124654a82b88107001434c8089096212447388e630a0e16b44dd84d305c6020a248c089000a1c0c171849113750d8611c8e77000a0d84248c5071cc50d86379904d14de398a11cc0050d3202244f68e6309a616b41318e7082430cb44074089824202240cbc4911345022604482ff032e04841dc80152022203c00282391ce61a5471c8e4902fa0b746b1833384ae013a045c617002a0ee40a8804b09f20f6c81e812706c2022a11cc9970111065e71c8089032a0af46768e49042e048400283751ce61a543174089824208e40cb80150772404416a8089117508e67248e39047239c410c8121032e005473a83b9000a40440a88e630b3639cc19982bd04860fa448c82b68487090c5ab433383b23fcc199459b89f20b640934239832e04842048e75047239220cbc1970b35176e28383f9152e090e4af8bc8832f065c09082d5145a22ec1528243063626420cbc12105aa22ec12981970426254c72445cf88ea09ec29640d38a0e034a2e1c3e909a61c222cdce391c9233b410b80051cea1a642e78e7519da38e438d80051c92085c34c862e86eb007c1dc8617132a0b641c784f9024e04a41ad8a3701160b12090ce4906ea04844c48e571c72398c2e181950b360af44f58e708b370bfc2cd45c3800a265c73984d505c6170c73889a91939170e171859a8b4f08dc356459b8c3a189400289971ce60bc4571802502a2200420a84fd12ae0a1c3bc8689046e3e0a2cbc0f9046e0162090ce7506ea395c00281211ce6165c5ad8e711cc6141c57a4597824239cc73a8e571c92001471c85971ce208642cd83ef1cc5166e4208a891791165e72b8005024239cc73a8e4906ea398c0b183e9047308e417180050d32249c10985b28473249c15b899d047208dc168828706fa0aea090c3750242) (q (ReplayFast.packedGroup 6 0x1cae34d857a8e5339b4744869507bb17e43c8886510822fbc1ee83ae87230e4404580ed1cb11c3e6e48b951abd18b63168cf08bb72e546b645c39fe6400a1bfc80f05fe0dfa1c8c2430722170c2ed462d972a37422edc005057e3a143848e668b9313bc32045c384860e4430485c3000a153c00285c90bb609d4048846d100e214421182510a820cb426887bb0575179e17187de8bb739b43498e688b930ef44298f8f05ae0eb47bf8f97167a024437345c38116090c17c454f9cfe1c2473242f9871e0b644ca8b1505f231021c8c0051c861c2471b42438116090c2a783910b86396c10c89971cba1a544ad45c3800a07ec72a45b3897a0f222a7c54f0116090c1c88005132e15ec34a8e81025639a22bdd017101d153e04582430a9e0e42048c27508da02422a7c859096200142ac854f0d2a07ec734454f85ae3e3c4298f971efe2cf40fd858714a217e43c88e6919d6372c26a8841118e0fa421d84411ac2153c5a845598c121c3c3ac8b1d0d8a0cfc32243919c6a0e4400284cb1c7a38dc1f7850f88da1c121c8c3910009139e28788008997134c26a89ed1c7d0e460fd8e368487001412182c11cb238ec732812b1cf10dc60ca82ff0722312a173c9ed14e22882160c08b01db145407642bf84321ae43fa8fb71fe60cb44479002852711b42c8412b88da09d40958314852309d423683e30517252c42182e305cd090e00285e31cca07ee304864f04ea11b4048880710a20944805841f08460cb4129843b0a822e8c44586891711069e23685788123225c4fc408b85260ee40458e51012239340d38e4b09ce394c0fd89df173629441ba8e4f003e090c72386d30ed9090e7268e511c9e1c047198ce7047e08743948b20834f024414983fd0af502460458e510526024472581a71ca6277c72386f310ca1722048c08b0526394400285e31ca6391c34b860d003e269427683db07d210ec19c8fd509fa1504265408b89ce02447458e41183a306414983b906ea3a1c349828b1d06214c7bf801f0af6022c67a86d31181022e349858714a2214c7bf87891642022c576837104850a2e00289d51cfa0a2c2f38cf485171a4c60e8c19042e161c0458aab14a20dc40ec81d704870b0415f828b0521042e1f4805e8123139c08584b103f61a640488293077200142e183750bb6090c5cd855110a640bc45c8559002a18b434c84b10b661b4e17186ada0222674400805f0a621c32316c2130432399c28386ad0671156611f8ceb19e61564678850704321b4c3164243877233dc7448e6d1d0a005410c824307d21926808805f9232017a2edc699005e085c11f86491d1239b42ed8e848e53293c15e89788c932e6c2a8808b14a20b8c39581d88b87042c34c809109ce0a4c00282db0b86154444388630bce33ac2e4c01f0b91179e48586c68b931a64283833915ba131a2e1ce6d0a0e1a645758004869b10ec363410b81220a4c273810b069a0ee42bd8e7f1cf239ec5cd8219007240bc1f4801f1cca07dc1fc82e319de012c02fc99d1002172402f457b803e13b482c84cd0a1a144c2bd85e7112a16741ea903d082d0d3614984e70122042c27585d5177e39e2085c5c30d2e27545cd8a51021633bc204893d124e3594172c2130ba5042e6078c0b042e2aac0458aed03b20dc4172828b069a042c41245c38c1a0d9473f409189ce0a4c0028e430122154434b888710c6007c71b85070ede170c26344eb89d62c5c4a1895d1309024671d84e71c86001404882e30c911c6e17186a88baf1c6c67a45d1842e174a290d01b2015141626784cd09ff150427e8fca89cf0ff414943a7874e13321fec3b90c264062149c3fd05260014251ce551c8a397c2518e6087fb0a4c002852107fa39047358469896217547288e8b13ce3efc16b8cf50bf23f6444388631d1615445c98c1d183212c42ea84e708461084743846b08d20f6442043fd8526148425885d5000a13fc72989df1c8e141c379886507f913fe39482930a4212c42ea800509fe141421f8e670432279c7f99003057a1742282ce851cda08641f7850702c6152c5e18e8889ff00140268732887f221c43185510a0e0ff63b784c707821e2a026c4b10baa17e47ec888710c6279c7df85510c4a175c026848717fe2fec734842108460ebc420843d087e141427f884b07f9175e25885d505ae175c273c995071e0b64008837906860d6c27345d78bf23f6444388630aa233ac283876f0bae1082399c0051cda12c42ea872d8a0e2baa395c2bd056a0cb441986d38da61b745278a6b149101364f38ff3009a022a394c2930a42001472187279c6e121e23684868a430a4c00285211d161c9c7354191899e13342de81908e4f1c24728471b972a35aa384c27508da1c2438d87290e5a19f43d084228e3711b413a877704a21c9c49f470984ea3e645f7872b09011bde10c8d668ab323046784521800a0a4c29086f71c96394c2ac80048def0b8c35fc8670d2e39b413a846d0dc5192671b844784ea111a290c0050a42392c72985599c8e1526379904d077a1a5c54c846d1b8e18a440e8d5d172a339a290c9950c92144634886971d11128e13a846d0be502466198090888f07e423687d50ff10b9e15d8f97119d024613a869705760cb471b80911656251a149c2e71c8a0a4c2238e351cb6086472f82e309461afc72e42e78526) (ReplayFast.packedGroup 6 0x1e7c2368291122a09bc67284a3085238d2251c46d074f27b426989be852322045f788790a82133c4f0874109a6282471f4113800a013471e808b0bf638dc08982910d9e11b41f483ef19ca38d400a83d70876142c0634113800a022c0268e371c7a39041d3891504de3394214804d1c7a00140458e371c820e9c1378ce5122a180c71a83ef13da134c2a183c911de11bc41b84fd1b8a2e7c08943a78c0622042fc88530b0e3efc826830902fe33946e28b951ab6128c71a83a709ff23f449484df0b61128e22087f6851711b4145448184f623da1d1c13d01360e8c3af898488d3026c27f83a286fb13f42fa424586ca39520dfc603037d05868268fd91695013612280050116187430f804d1ca21e04723404d800a022c2fd86010c3e1874122837d009a05847358e7d08da185c743869505ae031c1a68cf482c311a4002846d04ea1b8c0b04469800a022c2fd86010c3e1874122837d009a399434c82db009e33ac12b893d1ac10df67198e411c7638dc283846d04ea078457489710876210c33f86671f2e4032122c08b15e601320b0c27508da219c2fc8481209a1b74574404d800a022c30e861f02c209142ea837d0db217e4826804d1096153c60f8468809b391c7358e6d009a39921bece431c821c9c71d42458c3e187412284a30c3a187c1be85491ca21c24745454986fa187c2f385491ca5179e1be80b304ea177c35f437d8c3a187c3018e471cd639b434b8b9b075a0b5c0bf86e6848b38cc7218e41186638dc2238275128e0b8c27e82bb15c6209c0a3837d06850586002808b0c3a05842f382450db3397c72a86eb1cb1091638c80050c3a187c12288551096215430e86d91baa39f40bf884910ae161c57484bf13611b6642a861f08da218c34c8dcf13ea1b62431c5f90b0e413460f817f1b9d215630e861f1c8e39ac7328dcb0d32207a2ebc65717d5091600280a9048a187430f85d7109739443c0ce4b0dd71a6439645d7800a02a4122846d0c3a1bac73e85d70d2a3a1c58e832d098a1dda2ebc61d0c060b5c31485d68dd702a4122846d0dd609d4371c5df0dc51bae236860305ae17e4314904d183e33bc305cb951ac9091630e861f0c06391c7358e650d320b5c122804e8bcf0584045861d0c3e00147198e411c7638dc30582750a0e11b42f346d98172177e36d86d9128d06fe1d686e682c3001404581610bbe0a240df45df8c3e391472a80a71b9106fe3c085df0c3e0a0c30e81bf1ca2393c1b9c691016506fe2368a9f09621c6428284d3016609d44ec883102fe0be405c86eb0b0a0dcc0df48319baa1a446e947818c3e391c6e58781103f05fc2c347818c3a177c3d040a782fe0be442480a68517287c269850482c30014045860305162e5430e861f02c2207c3c08e450e6a0ccc6af47818c062e5401780a90c3a187c418846d016620e42208257143e1e0454286a71c9d20e66b486911ad520c630e86030dce1e841d6481f8116187c1458603172a058440f8e451abe1c6e3df82570e35207e002808b0bbf0c2c30e860113da1d6426984e10b62177c34389bd18e2150440f47cb9caa1b9c220825713da134c3c141618116180c1458b95000a38d471b8d5b0882078427e816109a11e8673586911cd10a2e002808b0c3e0a2c3d0861d0f961f0c3ea8735104b11b441247358e6a397a412c3f105811f5667a869119e51f2e30e8e6b0d2239a43e1c4ef13d91e862fc904d1fb21e842368b4a8f7713f456f84d08f43187c72382d719d50a2e71a8e331c6e339413a846d07e20a2c40e4713803e3eca192c713168e0c9415b46178c2e13e40228a3707d2032a3cbc4ed099a13fc82c477984ae359a3b4c43b018d0a361468a66845b00ac13e822c8ecb11c42ca420b804e082c1a1424384863a12122c2570dcd082e1ce839f06f60914105476180562cfa39bc5870f32214c44b827911b225fc2388a30832318440c84243875a17e482683bd1cda0fbc2d6893909a6090c26684fd152d18ce10e87f1112618cc5904299853223622afc55f16611cd63488e5c8d9711bc40e45598b0e3e64528832d03b20af415a408b941e022a2a3c735084505c617189ba811700140b8808b0a8e391c729840788da1652059c46d1219022e1fe854702e202cc0458e451c8e265c7278695080d151e0b8808b01da392a2a1c3ef05830f8c382884309a62e7c56f84ce816705c404582c101660ff472240b39c96393438c8bf10d9a00142ac8e4f09aa1a5472383dd03be220446385470a860fb443c80b28ab3156442c45db8c2e13e416c838f11f63104365459389f205dc2bdc4610c99016e02d83751c7d10a621488750772408a1b8c69305ad0be623781e308450226171808882e30be40b8808b07fa0dc42bd83918d361a54744437186ea05c217cc08b02e20ff400280ed0a9d090e6eb85db19ed05c617c82430722022c1b88e351cc2396c10c89e71fe605c21b8c08b05f20e4412180050e6e1d842c985510d36203c1b8832d0eca20ca2c9ce851d1213540ca82bd0b2639b23b0c0051c7a1cee71f805b1c6d1cde4cb808a85f3090c1c8808b000a0be471a8e610d3639542ca846f1b920b5c6748023032a203c0a883570e5310541a142f984860e4417c808a8d3f15441ee42f9800a12c43948c7b05f21a7c26a8695118e1cce2fc84c1083a0ed2394c2f90e52)))) (q (q (ReplayFast.packedGroup 6 0x17ec254438d8ada1344267865311fe001c2c1888b139a056c54f838d0c3a12fe3cf874b1f260ace57e82b3085912a62b684d1099e14bc32988ff000611442e2844e871b07bc4e6865d0c450a468108609071a3cf41dd8275052223cc70582571b422e5414a83fd1a4e3cfc78684a38a162aaa1fdc2bd13190fce12b852103b50e368108583139a0e347068ac51a9d0e3605882cd84ae0b2635482e305350a4610c8273163e025c6d087fd0ff223540648f9708ce02dc0b4904882eb23546d0412b84ae0c5a089c21907f2135c391854a80b7034c049808b000a044c0ba805b080e394c31085d50e5a3a2a02dc17502260014069804d00b604ac148429988da2fba095c12b0432101c7308275200e176c1c84291880e3a1202dc04d011605d40f78623000a044c0698e4308da38f434d862700b638d20bac00501a6024c026808b02ea0a643668e6d18fe188c52a88da82eb044c069804d011638dc7338e6d0d36214c7bf8174822700140698093009a022c71d8e7f059211b40898e4b0c4239f42ea87671f1e23d433b867f0c4217547c790571cfe031c21d8c710e9a295439841139cf239fc0f7862304321b342368c0f1816065415e81d90fd61fc47ce8fd915d20f8c21183f307ea15142a6882c81a7044c049804d01160014166838d01a611b434c86950522393c3108e8685231a641fd8375161e0a421fdce4d0c423a0a069c113000a022c0268093059a0e34069869508da0fec10c82750d7214b43fe84bf1fc10fee74083a7871e265413a8c7881a7044c002808b009a024c166838d0d2a38fc71e846d01a60e9c71a438d8c0217ec71d838d1c96188473e86911cf61a0c17d86a904a60c1c15182ad18010e3673c812b1cb20864236827511e62af40de82531aca19fc2308666859b044c026808b05921a6434a82cc85330a6473542cd859a265c73442cd8bf6091474342c981263992148ce450c42397a0bac219079e180c13a85d30f121b9a089c291000a022c0268093022605d430182c90c42391c49d8ce7101e065419682bd121e0a5c6e38b951ab90b26045804d0c4641d416480e705f64374196833b0b5d0b26002808b0c06024c148804d022605d431182cd10a63e7460f88811fe63e3c7cb86030592039a166ce651276039c86e832d057a243c14b81908593437419682bd11b20a5c59086e682eb17ec73c8e671c9a188474181751d02214c7ce82fb0eaa0b22148c0050116044c7198e3701261884720804d1c7a0a4483a8e3b1c7e1be43b683e907f20b8c6728ae3045e249a148c005009a38f471b838d06ea38d211dc461047509be00a8648848b1d644f689e91f5d0646677860b1b9d05d614889ed09f2396a089c113177e044c026808b009e0b343bc41139c6e013471e8005071a38d4069c005009a38f40498e3b011607bc311873b1c6e11b430086cf04ea2c74672832d002a05d421d823a812703b4002811301a6013404981911d1639ac349846d1d0e13ac2a18e5e8323044c049800501a6013434b85111cda13ac23685431cc1024e0028093016639aa049c19101a609bc089804d011617ec00288811fe6024c1b28e611c8a395423685f3048709ac0dfd0dd0eae3002049c8810bf6024c12181bf07f608742da8244837f1cdc0df4191811617ec1b281130946064473086971cbd0646069826f0432044c02684a91d1639ac34983ef1d0e29c40c844a981a609bc10c8113009a1a5c2888e6d14e20fbc0c844a381a62efc137419194420642137c1131c86390434b800501a6022c2fd8e3704de0e36236862681a7013404585fb01a6128a17cc2131801034e02681131d0a022c00280ed0c063a0c34b86f31f1e413447a8e6708da18a440e842701a50a663108e46848b18bc734411381da0914089804d011617ec0028299094611a417c85490e6a0e343ea801509fe11321c6c46d0c0217ec01783f9126614140c1825304ae137c21d8839071a105c25486668a932bcc49d86031c8a039c86e832d057a243c14b854885f3086417c8bbf0e6a20c4479825705ba20e22a4c70f19d10be623782f904e61504596852c89470d9472d4299848a013400282990616128a049c3ef012617e2270c0171f65024e2d6846d209a134c04944a38a9202ca166c5870c060b5c0bf862c8533044c122804d011618042fd800505320fbc166430b88da150a166c30b0eb227b426989e909c21b1415e86ed04a6043418384a506560b0c5038ab085331c642fd8e8305221d644f684d313d2138436282bd059a10a46b382991c9a41d43cf83b113c204342b284108533180c2c782990c5910a612b84410f050a66237817f109202e436d83e6848b044c026808b048a188472382bf1ccd0916089804d0116180c30085fb000a128c72390750f3e09147338e6b08521e8473485f90b0e22041d68fd90f3216d43738299136110a61df8e670eb210a44f087430f9615041968b8c8947399c30182190946395441087a10c6a0b5c2e986e68947399c30185fb09461e8431a82d7037d128e1df8e670eb227b421489e90f961b1413982bd0946025a2a4ce830d223a02285c6a30d421a9c49144a38b861fd2214c75913da134c4f489750ee10a464408ff30eb227b426989e9118e1b1421d82bd160a0432137c3651c69044e0268e3d0116180400281131c66188483a8e371c82) (ReplayFast.packedGroup 6 0x153c1f983110ca62e3c12b801f0ac21484204873e8a4315dc67a4311826e095c1f9854f077614841888dc91ba20fbc10c87e305ce374a188c25703de09cc0958e5b04920c444958b8319e10c46741804b00220c4402f8e8107d2058a290c2570a9e194c1dd82cd0c12122c2908dd48aef141c085413780de04da1f9c3f30a9e16bc03785768b5f153c09b85778aee351c5608cce8aef09cc1668cbb07f70fec633456184ae085c51c41378ae60eec08c90c50682003409b818c87e7153c01b806f000605444e885a3057a0fcc6b0454f89620a42284c4751006253c2bb43ed88ea09ec4a588e505c622b2148c03f02120ba414885491d410a46084803f05220ba4036865307760b4c0258d01076f0fc440442e9807e1424174829107da01a401f865307760edc0848ec11d42006c1d4846704e62d648088d0085d300fc284865307da0ba401f83b702123a821dbc291021200fc1dd827308ea0b4c82680c9076d14260848de089d7086c4ad44e189fa06942fa44a984ea2a9a0e5c1a503950fb6148803f021237846bb827305a64134064847507ce02d405b84fd01be06942fa8d00876f20741f180b51a020fa406e853c852300fc0848eac81e31ff44068b3c807f00fc0788215877601a4270410580d2194c0828435087215a41db410580d211ec23c83b7020903c601f821502120a44078858300d20fb45408dfe87db01a454082731e42149468e857f16b10fae3f887fd0dd10856084803f00d2194c1dd82e901e2160c6ff82150096347210ac273042e07d43fe80c911aa119c05b81691f6d03c6084803f01e20a420d4c609091503c6254858300d2194c16982c7209a032440482d907d60fb413a806900e60eec292891319b611d405b83e7016a05a40d48fb71f32085434880f10a1221b43e044a980d20a6a1c6c6090e3a116446a8ba30ad20c563438484807f00fc2a4803f0e36042414889cd1b2a273403683bb0536147c66342d3901a1ff413a8ae11ef90ace1f88aed10121fc214dc653042e0fc440480778fe21ff4169403f895200fc03b829b1a9a042404e8d508537095c084829b11e6027470f429b84ae07bc7008b5f062901de148838d00ee02c42b04077871a184c1c684a9025601dc08482b3002a095c1dd815b204213ac32e829b20210ace04e82b289d707bc1dd801509d616d21c6c4a9007e0a441c68d97043204242a78d94871b0a44095825702120e34790454f8ada134427e85ce8a7b286402544a9807e04242a7853d0b5e18342548d511582336a2d7cd4d142a2af22a7c109052214f42a7860d0ac3007c0e987948a9f09cc01f82910ca6056c2a78cc11b2a15b454f834f136e22944e88b31000e068c57e842d057a319a2a7c25700ee34741c6c9b7061313f4085c475135a402a04dc2ff02f900fe04d810b0522042401f854f06aa387c6a88917071a1fac1848e228a9f336c66e8cb9114a08641f78257064b134c35542b39a6a04ac663409b8776026c0bcc61d10b1026e01f8291021604240ad809b042e0d5455e8d508137194c66d8cb90ada0d3c54f89b7114a2cc412b863b0b62222c04d800715fa13f42698325170e0b8c477868d114e011a01fc29102160424329815b02f200fc32e8cc704ae153a0bcc2910ca6056c159803f842e0fc45d88849107a0f8c1e483c708ce134c21d843513ee000c2b089d1120e05e40a4812900760af43d487eb007d0d564db88a509fa134c2f042b38522042c084815b0b5e274432983550ada0d3c54f89b7114a2cc4445800703461e7c159874a86ab331c69c8d3704ae0d522d7c5af09df13bc452410b821214f40858931071b170c1c68e1e8b8709cc15f8db104ae0922085c53d02120a440f783bb021607bc0ad85c31c3e271456680110da5170e13985c3043204ac1f780971b6a1fd41738877179236ca2e1c1ef1b62095c00885b593a2054435685a305c60af443990008b1f387c48b8d50821726dc1a788a509fa000c269810b11dd14f629e83bb00960bfc0be880e8a9f09cc124c195101e0af419681db20360922205c5e30ada2cc432985130b622044205854f143110363df8abd05c6084c1dd804b10022674206870c8a7b0424329815b0a7a163c71189c500220c441aa8e208a7b194c29e8109052216be1398475058e05fc15e88491142161c1f983e70cfa1b5c6da458f8ada26dc445879f0e821d6c07f453d8ada26dc598888b01fd12b6008831080bb12b402e440d881a17b4001800715f6017429e84ad895a192a148c1090521153e2fd84ad0cce2be4638431193a20b6418843d7802e2e5a174c01b08a60ea4147860d05d20f5a2a4c06d1501018655b80608a431a64027450b8d32161a0a6c14d0a15144600d814c8a1717ec54d801b08a60ea4174828e829b01a42fd8a9b203e0ea40a6865889ff0864285429b83de36c470f8257163e0a6c10b8ab305c613fa27cc4f918cd142e1e784a38fea3fcc27c81d8871b27144794291871a0a446d084a300da382c12b89530536085c1718d2709ff05f415d44a38776128a27cc2bd058d128e12b900b009620145918d2685230e3414885fb077601a427c8f3f09fe1f442518f0d1536407c00d814d1425128e6938f3d04ea128a27fc4f91e7e01a41dd861d1e821a443e882d71a4d13e622c85251a4e085c086825312a50e361c6829089d7)) (q (ReplayFast.packedGroup 6 0x13c069805f1c2a43141a082e304ea07e4817880f0a16386a02fc05f0c4a00fc02780d30e324314171827320021ff43fc80c91f2e23d423a88d910d22f9c05a867d06de095419b8a4080bf00fc704803f1e6600fc02780d3007e43141719001205e0d04407850b1e71013e01f81ef009e05740d2805f005e0b9c11f8113104a1f0c10b80ed0c761c44448802f1c02104c7018e0507f20c42089ce170f3a37f43cd811285cf017c0d2815d009e0c5c4ea87c3104a380c16b80ed05cd0b0623682c0862f017c0ae804f007e1f0c70c80ed0522386a07fc3e90071017e02787c302b600fc0768a9f0abe06940ae80ff00be338466f8cdd0d222efa07fc15b01da1f0c54f80ff19b233841b98cde834b057402781a50f8603b470782911c210b9e3488e04834b057466b82e702b6013c54f815d077a07bc706821905d203b44ce85f5024a0fa470882e309fa383c5e489b507fd057601f804f02ba0692166c3f112410576144827b08ea056c54f81ef05060ed416389d909fa0574266811d133d0696166803f03490c463808a3a85231a4416b41a5834a0a42184c2b705760af419681d920360942148cd2508e20a42174c0110c910b36027855f02b62a7c17482cd00bf0ef40f785f500be09bc289840280bf00441de81ef0bea012c4ce86b509fa017c171863685d30ba402782e7002a0ef40f790590abe1594201864885d3013c173815b00222a7c1de803f03de0544025805f133a1ad403883e905c6084c3f981f7057a1ff4336879109a60f2427f8f0e85cf013c166c15b153e03fe2af802502a2105407f85f483773f6416940458812011479f409b8772203c04d893682df1a5478d404f821206ec027880f065a3edc38d8219042e354470f812b19b5013e084803f03763854027816f1c450916308824482df11b40f789f505a60b1c7ec82d9084638840b78746856700440be9010853708641f541bb809e00fc08481bb08de0a4613980f101923f6405b816b084506ee0ad829105fe06545cc82bd04e6319c6968801133a145c0dd42919eaa207c34889931ea50a3e30983d2809f0424705804f02120a3c27f8f3c851f04ac69381a584e60fea095c00f02a2009420a8597170d042e0f782171565033634c86951c59013e0848da1059a382a01fc04f0b06013c4e680cd009e00fc1a7806f1b8a013c1a7806f007e38dc027856d09a203a627e83b4819b013c2b686531116056c54f834f000e133c268865d097d013e074803f009e0a440668e3a820b01bc01b40e9807e013c17481371c7500fe07480cd01d22734074803f009e194c0858e591cca04ac6b2810508a60ea428887d308ce2b0c67783971cf104ae55e8217033a33ba085c03f009e03a403680a90776042c732829b0321042e1dd806d0ca6095c73282b30a3e33ba074c0e90b0603a401f804f021604dc6e7410b821604dc4f98e58821704dc73280690ca60c4416483171cf103a609b804f007e03a4329810b025602746e4412b8ada194c20d82730256357c26884cf069e114427e852f000624b4543881908ce17c437b852c825715b412b812b034a0c2426841a58ada1344267834f1caa399c286851300061834227410b9aca373c72c825704e604ac73c8b8f1cca39f43df810b08ea1b740bf89e281d304dc01f804f051e03a42b684d1099e0d540d4834f09fa134c2338007193a0f9c42188490f7240bc0d28ccf05ce37420d2c273200202dc17181a515f90a3e09b828e85cf1434205428f807e013c20d80e9069e24b41668dca81d303a46e741a9936e2a1c2868513102103a61668d64809f04dc0274055878e0f2c1f484d30a7d013e0278215009e27cc2a780e91c6a38dc027852519ca0fc46e289931c7e135402a40e9809e03a43298453051e15a44a440e9809e0854027854f0ca60eec17380e91b9209cc2928ce9042e0f3c3fe904d11aa119c5ac8c571cb606a472f40e985ce01a432983f304e60e341e280e911b90e36173838d07e701a4292829b199d0f160348525053633c21c6c2c9062f094c1c6431191ba40bc35c42e79b9601a422c88d508ce09d407882c90192094c05a80dd2165013e17380cd05ce01b4027854f07760c443898e348623153c02782e700da0c441dd84cb0a3e33941f887bd0622013c2a783bb05ce01b4265851f19ca0fc40148653086a10e421d844b08aa15a41e282c3106a054c7ce8a6f047213f43c78e4086230b9c066804f0a9e38da173c137009e153c6e289931c7e046634a881e812f00a41e8404f809e152404b404f812e013c066c57311be01b41dd8119068203348564089918a0224862404f812e01b42a783bb009e357c6b0851f053632ea027c0970a9e0b9c03683bb0a3e013c5608ce8809f0a6c12b804f0d321aa417f8cf485cf025c2a7806d0776147c5608cea812f04dc173831107e6153c3298d4704e6007c2908d6704320c5c04b82530fea02c4228873f10ee199c1f48b648a432e3c6b584ad8a0e0ed623a83b501e10b9e09b831107e6153c6a38d5f095a359c1f7821911a613541738d68895b194c1dd81a91ad6141c2568cbb042e29bc81283ce895b35ac256802502a235a420a81630b4e2e1a206c237124d0c4609b83110a9e103412b852111e63742290c257025605dc7408695009d1036188854f0962194c5c78521157a103410b8cce8a43) (q (ReplayFast.packedGroup 6 0x1b3c68082d3209a1c84174404f9052331a023c089009e0a6c0238ac50162011c3ce821901da0ef40fd804f03de1f0c4148d991b3600e414883e905d23302058c2dd0161011e09d80ed077a07ec0278047019620a46cb80b181620d92065c07304ae27443e1855f0346032c276801f099a048c09a86a881973cac79480778d221442023c0ed077a07ec02783bf008e0f143e188291b7236ec1488691199219841098162808f00fc1de81fb009e011c4148dac808f07ec01f813b01da3d6c1df83bd009e07bc039825713a21f0c2af863b03461c44065823f1a5e104c10b807707e2011c8268a3b0daa0f92065c3bf0022058c174903d04260fa4192408985360afc044846d0196086413a86b90852256c0de87fd0ff21e14340904d1fb23e5c47a83e3182e108c128867d07ea16142d5832d0dae203c652882c819707cc04481fb009e1c6c6d8810b001e032a15fc08903f600fc15f8f5085370afc14d41f384ea0c2417184a303e50a6e0fd804f060e0a6a1ffcd3f172a36ea183c3bd10521c6c6d1429b83f6022479e423b8c9e08ea0b1c1510022103c49385e50a6214dc32f890681ff36b45ca8d2e811313e4044409780d6025a07bc8350b66214a044c0ff01ee0222065c0f3172a019401481510766105402c83e9170e0a9455d80a108ce032a07bc03f0212034c86282e307fd022607f80f7060e00fc14d81630112346a14dc29b209a07ec027803f02c6364c5ca84ff09963c7227fc1ef0a0e2d5c1f383e908ce0ecc5a88155157608f2183c1fb007e36b418384cb1eb50c1e183804f0d32256c1f5876e81ef03dc01f84fe82c70a6c8268aa9096e234a07bc1fb009e00fc78c8307099600a47ad801102a210541228b871eb203dc5a0816286e701ac1b945119f1e22047cb8ff31119142e31183fc89ff095c0848acd1196034a07fc0ff09f3013c014803f07a201ac188430783f600fc0448d2e85b715042a98b6901a503fe27c830701fe0b6c78940ff83f6013c7878f131a32086434c81510ba6364412283b301fe3c42183c30709f300fc265c75106210c1e18384ca862f08642e9430783f6013c1838317118a0d0415e82d915a2368c6d38a431b490c1e027831700d60c1a265c03f09963c2a044c0890621132e0fd803f09963cd410c82ff04ea0c22265c1fb009e00fc08480d309960d045688d9e8997095c46282bd05b2076c3f788891e723cd45aa8f36838719ec21d82530385125e236840a879f1a5420541fb83f6013c1e783bd0ae22ccc08dcad702361fa2214c27508da14b21e7c04f03f601ac04b83ce87ff10a423684c314e50f3e1e781fb07fe125c0fd808903f6013c01f8d1b118a431416c82e31a3e1a5468c8587081640bc2e543ff879e07ec027803f07fe02240358d2d118a0c1c4e882cb0996331a25ec43b14350ffe1ff808903f50ffe02781fb097a13e403588c506820c1c16c83ff09fe1a5439983dc89ff2b4466544f983f6013c0358307118a0b2c4e8806b1986132e0cc8017098f2c0c25fc3b112da0a1a25ec1fb007e231486282d905c634c434a8866892f022468e445589fa0b8c3eb444f89fa0b8c214c46d04ea1f7a205c85317de3e7426083e687ff2a9419bc4bd098a3f0a183c2570682110419b83fb0a821ecc5a7818a83f707ec306836503f60c5c01f804f060e18341ff827788da0b4c0dd904d087609da0ddc1bb182d0ffe16e871b1b550c1e0fd8317009e0dbc3068397060d0fee40687f111190e362af85b083f70fec0fd838d02c311b40b082d287f707ec01f804f079e0ef41cb871b1052331203bc21700ed078627e8a6e819b305c0c181e110a20fa427e8f7f01990fce826881c83f70f3c1c68317007e013c1f9871b072e07ec663860310510fce1cb8d2c87d7084c358438d879e0e3402783eb07e60e5c68c43f3877a20a41e2839719850fae1e78317072e349a1e9c74113561d221e7c36f009d0f162148ad9066d0e3601f838d1a4a0e5e13a84f8871b00fc02783171e660ef45ca871b1b3d0dce1dc8f7686df00a41aac01102a210545c3823701ee016219bcb93109e215c7f9879911190c5e01f83118212034a183c3651a4d0b9e033820588c20ca40cc840110dd07961f48205024d044e23a8283051223b2066c927125e200202fc64f021a0c1c21d867f0f45013e0f2805f007e013c06988c5218a04ec15e82e3022603344f58e1e819b00fc02780d30682203c02f81e5022600fc02780d3118a431417182bd0c9e13743ac82e7043207647f980cd11010b9e714869910cd079602f864f007e013c06988c5218a0d0409d82bd05c60b9c4f58e171ea240043fe87fb101e413443288bd1eb62d5c34c850707d207941c785411eb2131c1d784d310b63c62173d0c505c6231415e89eb1e6909561dc893682bb19fc5f3405f80be044c01f804f01a64314171813b068223140ae825505ce388413a81fb03f218747bf88471c450b9e01f804f01a62314862834102ba044c407803f009e034c86282e305ce38b423682750d2a2fbc26087de85cf1a6432390c484ab00fc02780d3118a43141a0815d00be044c15e813b1c16383c34a82d7052e335c0958d4e834b1d5434c895082bb193c3ac815d092e2d22089c03f009e034c08990c482bb193c3228759070a1d0a089c2e30e3211c405c405f807e013c069813b007e) (ReplayFast.packedGroup 6 0x1974767404385d6000403c8eab0086072e0848004833b203c17f832d0a11010e75c819d1d3e0fbc3b78ebd008633fc0e58ddf0ea23afc34d823e833b3ae40218cff020e0dcc6ef4107877209bc1f483ec80870fe45bb85c30ffa377c8268b57152e010c75e40798002041c530810700022c0408382eb0776000403c819d0442152a0cec19d04372a040fdc1d30d7501e601f80790742086c2758d0680f309d401f807900da08f40fd8d06847b172c10dcf8f12b63e5c10d86b319c901e601f85c50d363e3c11e80788b9f0fe43e645cb807e1a6c0848e428ae70424672410785d6041c0004121901217e2083c107007e04847664107820e00fc75a869b0b0e40bc5bb8cfd096a377456d812e896b1a6c40f41078b9621ec03783bb0a3e00fc20983a1020e08fe565845510cd041e13a823f00de33ec3288b590ae6119c21a88d50896041c37a43a184ea1a6c7548d070d462ddc25a83a10ff9172e43d854b807e0a0c13a854b007e072c0908de8839709d423a83b502fe03c427e85071092032455f80b703963a9a2a5c23f082615cc67d8cd10a96341a2b9c3f91365152e23a869b0c4d010e27e804282431a6c254404385fe1f5a000c2eb000204842a5813b1d7e12a434b80428a9700041758571024110ae2b78403899e0ef408d41219d5a3adc76081211bc2100c7508abf02fe2122201cde108ea09ec5ac8d01069301bc12a41219d820d2475083ef007e3b1c03782750ca2202440686f304a20484762434980de0674680827503f730bc5ac400185d6000475b8eab1d7207ec74f83ef069233fc10d83d581da3af401c8ebb07471f0c1d1434981da049475e8ebb0d2212a20fdceb903f633fc1fc821b01da0dd475e80391d7507ee00a85eb1d7612a4348804381da3af2000c2eb00023ab471b8043026b03b47594043807e3ad434b857680030bac0008ec100863a841f781351bc211d413d8b5907da340209acec107de00fc76383bb00da035c680821b1f66244442986970d263b144cb8ec2808738ec01f8ec71d8215246f0833508ea0b4c826898b07c618ac7db400185d60d2401f854b0002010c4e78135002a07ec276905913a6158c2158403178104d61a48043000200fc1e885c5000613b482c84cd085613f428a857307aa04d41f482bb06720cb42848de68693000403683d10087170401f854b007e0d240218ea91bd20fbc1f640438692010c71a8ddb0cba11d419a81228087010c35a4349807e08fc20983490b8b37a42e18d06869300fc32e854f0b8a3414668869708ea189c67d407999ca37141a4821b00f1170603686510b1723fc2ae85630c7607de328806d08f2204421a4001800e00042e081f68a973b346f1847504f617cc32e8eca854b0004003863915061e1c39f423d9f2e1aca0fbc0290b9600fc01285ce80870fbc01f8213173a08f42c5839f074a0a941a182b905760b8c0fb854b0ffa13f48268791099a1fdc54580428b9f3344683865d08ea09ec2f98d048b9700fc017823f082619742a785c51d9a378c765807588ea01d22e2c3f9043628fc2da85c388ea09ec5ac45b59bd21d9c6f342eb9d223a3c1dd82eb00de04dc74d85711d261a6c2da800d07a23a3c50b8e8d03be214c26a8f9d1d2e00444ca8cf905fe08e474c45b580de0eec74a80010b6a3a342e0c0290f2916d6000862708ea2b5c6ec457180de15bc4eb42eb85d600a41758e330b6a01b44e683d1142e3a3407684299d363a6421481df09a6133426784fd0a8217bc4dd42eb9c660bac2da8001000e37641a787951d363a3c23a8a1707c6210c7cb857085d7376471982eb0cba16d60848e9285d73a3c23a8e950c463a642e08e930b6a33e41fc83e3107e41347df86a51d2e0dd467c8e8d0c4e0bac21484d31149170634c88e08b6b11d42da8e8d002a074c0fd45b59d32189c21486910b4e40822d9c4431a9916c6084805a8b5f26c42388279165223620e1c58704f2128a063c0c711ea070a2d5c257061d16a612b824e8b4f185455c41018a6a1794080459785c626722c8c18f0155022604480471d81161634b8f2e8afb0b5c66041638d2e058a2bbc3351f1515ce2ae8b668a631a5c2984571866a23622b2c9dd1b8a05ac2fb45619a8e1494667454f941617043ba453f8ade01bc47f45318d223d82296c6970665148612b85870f32044222bc4571c621a4c71644ff9e5a1a4c79844578d22115a27cc1a31d99132e0bf8b9a8083097c02044a388e2215c4508a3313610d8e17682f5057e0a1c1b184dc88fb0a9410644578d2e38ba224c2790f6d10fe21e8f050d2e3c1a21ec6930d223c22214ce9b0d2e3a620d1c1a304f213f4589864288331a6421f440f89be206211dc01b0475042e0e7810a874718441d143f58d2a24221b3c45114b50c96228836686131c1c58d42478892091a183c9fd13f50ba63288b84857f41d453f414d8036053214dc4510b510a46366871683f70ef4006413d8c2204f2023c1cf008d07ce17d841883a7184c0e941a388e2068c4f88a7a8383155c19a88da834707f444d842682c71a44768412394f63a9a065c47108f902e615c8457057502c617180b88113011c75680891d420fbc23683e3108623d45cf8f97107e3efc48d8c350b221c1421e84d313da3b0c13a84230d220704128857d0cf902260238ead08da0ee4312804703de))))) (q (q (q (ReplayFast.packedGroup 6 0xf7c6bb85e71bc10f7e236881d10862e7c2118541107e3efc1f88183088221042a883df1d363b444c98de887bf2314584905484c7106c016829f149a098c68084791a0d098e23683f1103a20fc4218fbf173e23d421182631d8e37842138ec484c72c3c42085511d9a098c768437f88da066c19788430ff22ba440e84fd19f229f43eb432f9f2e2e7c211854112aa0cb41a0825104ea3a4c2a88e9a85b7000420d807b1d4216c403d8001065e3a3416d8ddb1d4211b44c983cf1d490816746820507690cbe03d800105b6376c13c846d005a0a7c526832f1d510b6e0cd80f79d1a3a8407b8751101e3aa419685510eed03de750846d0836151410282db1f9500ce5868ea0800303dc03d80010b623ada000c00100660dfc6808de11c760fc423a827907c62394421816916c50dfe019857307e204246e2847507c60c0c41f8e331f7e264c4208e3e8067376c23d803f1d1a2c94073820502b5000603680331d42340471d81491d26000401f82751d8e1acc3288277100e3b1444b85f7102623da0a4c3f105f62c944ca8ec51d861a9482687ab07ca00ee27e82fb0d0a2bfc0db81490076084c86e894106462b8c1434033821238d467283f10606010c719827504ee390428383df00662f0c71f4303964a1dbc72040f780f603dc74f8eb719fe0fc41bf83031bbd0dfe23a8a24860701ec07b8e9f19fe0fc475b830307ca20fc7df88411d76066c16c8995132e231417185f4860706c427e850706fe1f5c75e8e9105c60c0c13a894b08ce2b221bfc4fd0a0e0c1475e42778c3a0eec328906e81ef01ec09b827701ee11ec2f0848b00860dfc68084471bc10dfe25a81950c3a0af416c837f0dfe0fd468184471bc912d628084471a0e33e425a8d04888f09e41f88447103914066f48dd91bce09d428044b58a0e09ea245c06f0776287223dcea11d52376c34d847504f20cbc407834d865a243a07bc13708f60d342d78043091603dc6838cf9096a334207bc0f70699122e1dd84750ca21824245859a8b5f04dc23d834d164a166c23a827901ee341c68285018a0e0e2a23dcd7119f63aa46ed80df08ea09e405a832f01922c940788e8c84ef00a41dd81b1033604dc037807b0a02119c23d85f10a8a16bc17185f507ce207413b45f5908a212445e902f1ef63a4c74d81fb1d3117c60ca82ff1385178623a8de119a237a41f8869b0ede077c6f384d5032a0b646f2459b9bc233446f4859b1bcd16be01481b116da1f5a2a2ce8d1d5209d41974501805206c464986f505420a0419e8752888f206c42182530f72228c51e434d9a0235dc6f083f101be11d413c8a2a81ef0fc440e8f9d01ed0cbe102838b1d4d0b9e4a8881c84ef34042838d04840b3a842838ea683e711bc486419d80ce006c102415b865a200a058cde70d4a379203dc07b0f2e13ac058410788da108c4288f7f0eee27c47bd40e3931a23e45458aa081632754021407b869a11b403d815b020e02c402d80e11d2609d413b86af0c1a022476340e185f6009c14f815103e6200438585b881630b9c74983731bc209e461a8c39002a11b41df83b9004a0f346bb89690b8a02c405a80e101c60cbc0ce8ec4865f09e42368a7b0c8609ec223832f0a8a153428042e786e6378413c8015004e0a7c762846d175a29342e28ec7016e2ebc1c5410785ce041c2d8454b9f2e2e7c2d74107802a0ee40128ad708ee1bac74c81071bcd11de17f880f0ea20cb42f087770a1215446f442e78b620ee440a802711e201ac14f82fb08ee2674386880082b70d341738d010a963a4c3678ec10c1a09da058c15b1d8e025c86280b11bc117be30f88588bb71a4c487454b9a0211b45928ec50c2e3b0c3488a0f0c3e24ec7604547866a151a260cb250a950b9e1a6807b0bb616c41dc801f15ae1bac173880f0ea20cb42f087770aa213042f5c3b51bd117866ec85e11d350b9e236801f077e3a646828de704ea1b3c765882f0b8a02d406f82e71af9179e03385ae8bb7176c1a645e18aa22e322edc07b07a216c400f8bad164a00b423683b9149a110c2ed8d051bce172c6be45db88da121c6f48d070b9635fa1e8c19b0b610d3603d8eb700f6164c75d8695069a072c00f807b1d220ee456b881f1bbd0d360168b251d7a141c1e881cb164a3af40358a4d1bbe3afc23a82790715041e066834d020d172e13c80df016a17163dc902910862144459447999fe121c682421b80d22a020fec06d08f2260a0fdc50703f90756276864c80f7075459281d5083601ec02141d5803e0754306836510f607ec1fb861f2042086c71d8ec51bc2120476341fb90f607543068365003e0ee42e181fb1501170e7498e3b1d8a00fc763848104de37820eac41b03aa010a13dc47504f60e2a240c47516f110e623a848083ab13ac21c81d508720dd400f83f70436152a2c6c47518ad152e7628de11d863f7c352847504f21ee482683e7175e02da21cc06f005a0f4217ec06f003e0eec22981991206163443783a9095617f4567420b88ea2f9a0fdc06d03f5075617e8621053e082c15b82bb000e00ac32981d50efe1cf43b9843917a21212105c2fd053e2b8c10582ba85f309ac17c44eb975a0d921f6c007069d08f6228887513a608f21d0c425141d0c4e037804a85d71a5c3488ebf0f863aea137c06d1f6508fe76983351c8108f6189863880f3) (ReplayFast.packedGroup 6 0x15d2089c5dd02250406236810083f3042404541df81e6003c02c41c184ae04420d7c2fb030b0844107826b042615620c1cb6f10a505ae2aa83350931058e34c869b1e9d0586148896b0d263dba0adc61f04590526309885e8247048c5478a930cde1f12091c26b0f8a19d43398b18823728340fc41158f321aca013c02707c1044e2df857481d3155c14c40e5847a01ea058c4c3098a25ca044c3f1024101ee31c8493064a29d4242407987e22492021c2e90aba07da000c04308360224144846d000201ec03c813b01262a7c0b080b10506376413c89d901c705ac0b48b8c816304ec54f841b01da283c08986850c3e376c27e8de307de2b9482683a30161033630f85e280f3010c20d8089051211b400080e5050603b4282854f019a01e413c81a31546038c74c40cd9d360334595810680f3379c03c8dd881cb0224021846d000201ec07280e9141e0bec30f82bb065a04541858de309f23b2a08acea90246376a074c515035e186418283870291039620d828908da03b42828a0f05f643742a7861f0576045c209832d15fe13f44018ddb19a216d41f88b06811302a40218001077a00a4072811b01d204540b080890882305c4278fbf102e0d5474a4115883603b4236811481d30bec24480e882370004072804302c2046c4128cf88237283c30f811b024b0ef4414411b88da0a2c2a18d78822b141408a809302c23a6c0808e98822b01ac1de81b10052100c264811481cb010c000807b01c904063b386970aae151a072c0ed1d4e141426981611d1a11a450790dd1d4a187c15e89c91d4501e62368275020e2cac1c5407580560a7a021c00101ca01e40218ddf00ea3afc09d8a9f02263a441be83b480eb03b475e811b00ea0cb40738e90808701e40728025000203b475e848902023a44021812506aa058c75f81831f15040617d80e9845604e483a8b8680f3039400080e9020203b454f81850a9e056c09c82830382077c092818300f10616076818505f626720adca9f1bd2044c1be80cc82270bec34282bb09fa056a080c3bd062503a60728001077a0882072c0e9022633fc1f881011bbe11d413c881b11ca207442187b91f2e23d405a82510cfa037c0728169068e0db42dd81ab04b21f82080c0e9022633fc1f8800103f63a440768ebd040a0b4c8268a6f09fa0e8c2668ebb09a60402102c0ed1d7a0ef40d88ad700d604ec75f8697202e20ea0fdc0e9022633fc1f8800101da283c17d819b1d7a187c15d8eb9065a0bac1ea81e185f23e620bec4fd1201044e074800101da05f40dd81850225077e13a8a9f0ece01d42b241c19c6637642408e98830b00fc329856d136e222c6ec84fd0f3e2cdc4014113800203b40be81bb0ae2044c0c2818304ea094440387991efe3dec1718995173601e603c85db1bcd044e74d8de91da6264c0b181128377283c01682fb21ba109454f813f022e229409c417d877a01b401489cd085604e40be8183030a09d412888071efe3dec17182b705762b8c26c8728830b33e41f8842883070cb419a823f057638cc34b864682fb0ef474d8d07058e0b4c809904d03c2133209cc2fb21ba0aec57182cb06120d0a08fc56f00d20ef42218199030e04e45d4411b88ea29ea089cd071bd20fc423a87cc81d301ec74f800100f603a40768ea70d2e1a4475487c31d4903a603d800101da3a9c1de80e91d1a00fc75480751bb601b47d9842b1c6a0b1c2fb811f168903de08d84ce81d3283c17d90dd084a0aec571832d05960c244878343139a376a066c5eb1d3502266ec8b951add0006000807b019a3a8407b8e3b02263a4c13a80e91d6e11b43578ec7011206ec220812b1aed03a674983bb02a20044025812f0b86129c0748de08227033407b8e3b00020bec5928ec502263adc0e08ec705762b8c83a832d045e30041358f990d222654761411385f603340008011132a04bc26041018d22077a07bc0cd00f63a8400080f708360404749827502fa378408983cd1aee078c49a417d88da0cbc42187f915d211547bd410185f62c9452687031d8a3b1c760869707de17e439b904d1bc2284457240f7819a000401281831d6d03360be841b0b6201ec000817d020211b420d802501ee06141448477050607ec13a80cd11da11042218d7d095a35220fdc41b1bb23a6413c8113039a110c2208d6e830b05442368025036201ac0fd832f0cbe06144ce884309fa10541778ae5050e0fa42068a1681ef03dc6ed84770409040620d85b105f62c9401281510022066c400899d0e161c342dc8ab70bda1ebc08041fb82a206c432f844f133905f6000802500f605f474f82631d2207ec17f880f065a14246ef85b105fe26820fdc5b104c63a4475e8507076a377c021802503620d544ce8ebf05c607ec5b88f7a84c70bec59287031d7a0d4475c417d80020eec13182ff101e0044025812f02f9098e03d800104c6042418181051c8238cc283803f0022390c097827b1b890c0e17d8703020a38f41f7830285b72a5415b4263804a042471a8183802227920a4c87d045d0006000841b05b6060c02d826302920bec08489950981098e20d805b04c6106c02d846d103a042482682d31d25052613181090291098e0848d0083070b6c000837f04c6060c6808cd119f211b44c983cf1a05060e1bf826308da0fc440e8183108611043dc8f97173e)) (q (ReplayFast.packedGroup 6 0x5dc205408381b6020c1dc85ef0c3e1a6428385f9209a0f9c2368e1d005a05c2041c2510105036e34c85070df9031e0b981aa810f164c4b3407b8772021c30f860d204219442288af700f6000c003855b07b60d9c31f8689041e083417a8284810f031c2fd8601010e0a9422880ad05f64374545828f048e14ec20b40c78772184c3288606810f194c50785fb029a41d41528451015a039c17d90dd010e1ce4104843102ce41cc3334083818e020c671848719b1031e13d8e16806300c45928e0b04c63842043c02d139e2eb4228814914ea25dc21a8431038a1b940018a3510ba1a12018c0c7006209040d78f431e1a3ccc04380db04f21abc02d822b1e820a7c3708007057a06741488da10fda196a115c22b084e095c44f88a1052a36820d7cb25035d0afe5928f4084832c9406381af1e863d040bac2790d2e0c3c2f9825708ce05d20d7c0c70062187c0b180ef805a06ba018cb25018e09040188f151e161d9478640318482031c0188f431e66032c7a0403182c6161c2fc8fd900621e643b282790b561df46cf80ef00b500c679d85ab006236a40778e6c8483031c1208f151e1a3c4c34d82790b5617cc2bf8d90848309047a78f410d3616ac4f98da6848309047a186970b5627cc6d0424182c63e3c82b82bf015a0bec3a684510c261d9c39787310a820cb412082b500062a2c1ed42bf8b5627cc6d4429581923f643cc85e68373042402640c7852a031c7858f0d00be3c4434a82be818f031c0dc805f1e6506e6507862100be295448786991e71031e0dc8f3f1e6609e423883fd0c2618847a08691061e031c7ef41b9941e18840dc42bf96e6293402d429581b20eec15f8759052a18840568f0d1e260b4e13c8699058f29547cc42bf826e0afc72a81091e190afe1fe89f30c420afc79f8f411b421a442d542bf87fa18842288613018a0afc2c3825314a22e8c0df82a3060d0afe0628ba512f902b60a18a7501590a6e2508a1885231ee42a5428d80de1e52116c2530459092e12b824a851711bc205427b9c56121c70f425999b602246ff416984f211d440183e702d24192127c609062a199a0eac45103a9092e23a827915e221a2122c5fd06c908fe03486c2845721a45a6842682fb0f2c4668837057a1ec40088151088a02020aec0e30495017e308864f08e209e402f825310d221ac403843b112e0574517415b833e0a1a06dc4711c15033e16f88be81770e942d140b982fa133a030c3bd0ec1013e21d8a52806702e4102803300560a7c122822b017600cc02780b9040a0184019864f02b60914015829f019e3c947aa8f671ed634e41f7846d047e24ea067c02b141e180c59f8033048a193c0ad8bad019d02ee05c82050066013c05d8061a0ea039c86e833b00c102ee019864f02b6036c075802b053e36d412b80ba81b700cc122864f02b603ac30980cfa0ea033c32782fb21ba2e1c15e894101b61a3c15687f10fde19945d18fd911121d3421d8527182e3d4a067c0cf1ec9013e05c8205009e00cc015829f048a08ae7a08f3f019f1a440ec404f806641d405c83bb0bde08142a4806d0c9e039c86e80cf065a0cec15e87f100c2018c414804f076e365205dc0eb077200cc83a80e705f64374196833b057a02ec12788051fe6036a0dcc1d9018b1a6434a8f4a80c30bec015829f045608bc14382090646310c0a281b9018a0182067c06d21ba0af450780e7037e076c13e87a704a6310c4ac80cf0e72260a0f0c2bf06c62b8c4c040b9817200cc12880330242098c09b80e721ba0cb415e802b053e09640f042638d3207662c38a5101ce437419682bd03b1096634a81091d0d056e015829f0c3e056c1b189da83c3161c52881d983c20762128ca4d062102e6019800104a200ac14f8eb30c9e1a641228eb1141e187c7578887111202e41a08310848b00ac14f868302b60912128c137160108fe1f98632845b27b408684d3097907f635283dd0f22102c20e8b1083ef125c0bbc4c3098a3f2a090c9ed09e613dc0fb856903f9036e0ed82571b622c8466340ad8536036c0a1403b8d323cc2019c121033600cc01d805b015a00ac0bb8335053e08b46d08a59047e3d02116c335053e08b412c82510b5109660808db484a320347ec815e845b0a7c6d5835f123902b6015829f1e863d5c7b780ad02ef2cfc3018a0e815b11b46db822d02ee0e3c793832d088202b2116c291174a0a5a0c2c15f1a5904860198204807700cc0cd820507ee004400f802b07762cfc090829f045a0944015829f066a00ec6d081851e8100ee015829f00761a5c34990df1ed500ee015829f0a22161c6638db50f5a0fc401d833884a30a7c2ea85111ac908b672c8d951e4a0cd40c2c6df0b5104861fb8011003e00ac1dd8b3f00da3d0c69d8f271b6e0fc412b829f1ede0bec4ca8a5705221804090403387a200cc0cd802b07ee005c0088185045a042434d82510a223582128c69b053e14442fc8d6b06c232ea116c02b053e0fdc008810919ee39b41168e8a830b00045804033833616c4015819b07760fdc0368ad3003e004443f80330212061211fc5a90a5223420c2c69b053e33a472a8d5f1cbe095c283828d1cb6187c0b8c171030900ce0cd83f7003e00ca116c3f10edd0846035802b0886005c0cc86031606276c44182ed050e09f423e896c840b000475641fb836a) (q (ReplayFast.packedGroup 6 0x6e4104893d008a3d0c6d08693066508262c98209030107de4ad821703ed08267a18f3f06e2349a0dcc01f030607fc1048409003e0ee480881510a7a3e7c1b981b8841306040ff859303c60b5c1998cc2840b085c2e9900704e6353a0ffc2dd003e01040dc41fb87d21dba0fbc333198d078e34d86951e99077e6d986931b6d076656b81b883933d5c3498f528387007c4578b43146a07ea0dfc109072106be0d781bb043228e40d541bb9eca1a4c7b441af91022ad47f9858e835738843498e248127007c04941a381ca24a4273418388b610042ad418180be152402f801f07722b5c02d8109040901061dc8040829314c40a441758c9e28ba0b0c96702c1008e01181de82e30eec1374167802e1eba0a6c0331d2501ee0e7807a804f073c0134033806600c2038c48f07b1017e038805e81cf1a6c34f407180e2000475680e7006204660008e8e81cb184c07240e79326039a020c443065211840cc8067013e01041cc40e78002046475840e588be13d451b40d3821229b406940cb88de2fba049c42f080a0b0a042c4e3120d01c601880011d1e09e409a800100e23ad401f8eab02761f0c0f180f11c6e3ac4064816d0e8d01c62658eb300e2172475840718d26207a018c0270062017e0008ddc8063009c01882fb164a3acc4ca8eb10d22059a018c027000100b63498e0e804f009c32e8027005a04ec0ba807b074201c401880d921ba039415e84fd010a38a470d84d7078a017a042c2fb05760cb404283c5029a209434b8ce30de23562042c171029900c6018807180e2076202fcd570de23382018cdfd1c0a032c703402d82ea01ec013802d0062024c54f805f01b20bec34282bb15c613f483381bf0fd61fc47f98f9d1fb222040b8807102be2ab471540719c221a5c709405f830237ea016c027077a41d454f80850c9e00b417d8bad21ba039c3428c4318b6017c571850d0e720a1c195868b0cc6136422e8070810b009c54f8084830337f470281011c0d05c670d86971c3905267af86931ec5039617d82bb09a20604342407b829201ea02fc02d00bd038634881f281971a5c0594087847a1944072861308a2000c28d8a2714ea103a03dc02701c2021c0b880cb00f6106c23882790d5e024c32e83c5077a369c06c90dd079a3d1c15e8d291016070a070c08700f6009c1de847101b20bec86e82bb15c60af419680e1037e09ac1bd85f306863d240c183cd164234aa070cb630fd9021e013807b0cba106c09d808680bf017c26740cb804e032c07041718cba3d3a065c0cb00f6009c27581708307018c6d4417589d6009a0b8c1a31e29032e01380cb01c319742758f12819701ec013841b02761b34043d0750f3e024c071847104f211241e18541065a2f5203dc027019606ec0438f3b0d2e01ea065c02702762a7c0658085010d032e04282fb21ba039c3428513057a0cb4286814d0d221aa40318f3704a626e46cf4085869e2294003805f85f62bf2018c1bb004f00c4013808500be38540658b251c4611b40b88e25173603842f94171964a388c17d80e7065a053434886a9045a3882065c05f010a382a062c0f91479017e0a48085057e0214013805f1e66032c7a1405f810a009c79980e7065a243c348805f1e7d0216042817502e200c40c186eb018a2c942a8869b05f60f744ca8e2c830705c40138b2501ce386c1968699029902160b8802702ea3824709855105f62c940428e1082e30524169818302e2009c0c180e7149a0cb402d85531719060e1698027010d05d6013825082e32c943b28f4e810f2c9479c402782e2021c0138b251c45009e04381711c1600c41df802d05f605d471286970a223544034802704b218044ed4175810e05c45d682fb0ca6039c196814d0d221aa4710825313de27120a6c14d0b0d05c60a48087057e021c0b882fb01ce43740b3832d057a1a4435480631e7e094c6d0817388b204320b8c1751e8503165928e30810f2c94062803102e205cc04381d882e72c9423a817302122c3c06386990355031e13c84750bf21bf40c180c90a0602d405b8a4106da031a0d5c69b01b23dca0b8cb2502e105ce40184c3121d05c60628031029204dc32a81370a0e1a642fc904d14de04242888560818b2c940628e110d3200b428883d71a9d059e1a682ba818b03140b181d8829b3e64070ca51048503161698653175a039c86e832d057a243c3ee80c500c6094c3ac8a011b4d01ee52a890e806300c403d8171029a01ec01880e102ce37f424381091c0e29346e4414d80f600c40a68171829237fa0a6c07b01c205340b3cb251c09053634c83bb021200b46e485110b6503be5d58d9681c30524018403b8d3600ea03dc0e100f5020e69d86931a6d01ee041803100f605340b38cdb1c2a2c947128e230d2e24ec70f861f01dd059e592814d08ea09e40b38d391ede3d54357802d00b6292c6da80df81be092a0b3c28901b209e423a85f3058e34ec7ab8f69005a0bec2ef821d13b629e40ff8a28829b0ee430985ef0392052466d8e151c3e388c236893b12661a444e2823b1c41052613c847501ce0cb45d9408381c2020a06dc76f0ca9021e34d86991c61020e592803100f6020c04381f71c35021e06d8087077217bc30f8f6302121a6c02d802d05f6292c10782e51b5d021e06d8f5b1a6611d408485cf00b6293404340db88de) (ReplayFast.packedGroup 6 0x7a2038c18100be011c0f78e071bf601c46ff869b0236380413b8e050a0e2d7c1c5846711aa0ccc6a6411b8302017c0238e0700e237fc34d83170bf2353482688d508ce0f8c29287e480e3060402f80471c0e07bc328853f1b920cd40388b5f1f31044e33f820a812700ec01780931e1637f4089899302dd044e6fe818100be05fc45081130cba3c72089c04708723c7a049c18100be024c089811b028e3c320acc88303322c0c14383b10189051e08980470eca3c5208dc18100be024c0bf804702263c545cd81848227011c23780a70e123c9c4c989610815024e6fd818100be011c3848e0680e3060402f804702f60562028c65d08ad00ee102802f0432011c01d8f151e1a1a6c02883bb04ea0ccc6c88b9515563462028c03b1e1a011c78a81ef1e1615440288f13005209d42fb84991caa0cb403581b112aa1af4089859d0dea22642ba82a10b7a051c140405180763c34023872b1e2900ee03883bb0126046c414804700760ccc023803b0b0e40bc7c788f51b363674283876f04ea1d9c028895b0d720fa433c86ff04261dac6cb411b8776011c7938f250d2e09d42968d95172a2aac68e409380e201b41dd8047032a0bfc407802906ae13641044071808e07bc115817700e23c7c78e8507012609d408d802902d60e2c171800508ce1c7c3eb86f5113214d407a8519050216f419e8954812708ac0bb80711e3a141c0238f1f021200140498275023606c42cb409380e2011c1158d9302ee00ec2e88d1a80e308ac0bb807103ea011c0498f311b3a141c12b900b134e2ba2049c551090e366c12b809280e308ac0238177007608f403882d71a4501c62a880730b2a1e2c2358047007617e443282d71a422dec5bf80710edd08f6023803b0a2215f20bbc22b008e05dc3958f1e82ef08ac407832d02ee3e2a115cf17008e1c247934219805e090a104c4150e3e0d0a102c17b0409010e0368042840b03b41de820500da00bc28f81250486060401f81e906660862102c0ed077a00bc1218205172a011c0f4804704820ccc6c84205877a20a412180470456011c10c8ac1047907a627f81e90b0906f60de8f4d0d2e3d2a0e4c2050411070e0e181c88487060411d42418e36364c3848d9c8457346411582d6847b346c3848d228477000474e42198302330410c82d71ae108b61788883033212fa115cf110d263c5210ccd990d2636720fac46d04ea07d44038851049a259420f420f88de212442b87bb10e107d67bf8f9d07c60fac0fa418380ca22a20b7c16f0306161a0e3c6951c5d04be009812e815b186c22880ad07b616840e3420d8d2a1a6c6e042098a6637020f4c69d03d1081634986911b8507fe1678bf8828f0bdc0a341f784a6071a077c0ef198107a634884fe83770cfc0dd41d98a261e4a0e4cd430d2e35020e1c6910d2635120dec6910d263d3a0ddc2f7057506e63a58389031106d6328845106ed02e605c84d082b3381c3498e02805b00b4709408582b2179404241af85aa0adc2ff801d00ce068616288b4832301944148029036e0684302813f028e1d8c0a98517082219aa0c2c0ed1e2505be0b78f1682db05b446c40bf817e258c46a80c3072903fe07f8e16830705fc6fe41818c2a266208ec44104e1045613081e8817f23541ca8a690e39024e13a846d017d00be448802f008e045404981971d5a1a542c98eb08127024c0178047032e0454756802f008e3abc01f8587205e16c4023805f218a0dcc17189c119f9024e0178047032e017c01f8115003e3ab407281830126042402d8341036a15ac85e4115805e011c0cb800082170dcc2d841038f4a07a206dc9d3048a036a017c891005d036e2298a5f0751031e6d486931b49026e7a186931e7d02460e4869b0d2a3d82026c183012500be0cb802e808b17a4318402f808a164c0728613003e00bc228873f0c9a289c05689fd074a1d8a017c0450b26060402680c7005e06ec479825703bd00be1dc81f70b0e024404d802f06e61e64054831703221acc6db40c78b26031c34d86951ee22b146e040c7977e0ccc6d68dbd080e368a04dc5870f323da46d882570ba6044408583731cf102460d78257138a18d46d8404d808a164c0c080e5003e07bc230804d0082024404d81bb039206ac2388273131a23cc0de8c890c79026e2c38799013638942bb8dce813718d48248f69066a39e2026c57b09e21184194801f07722e54032804d0f0e12ac04f8199023a0ae453b8b8a81230ca41f480450b260604309801f0082031c04881bf0135031e0df809b0b0e05fc52c8dcb1c2617dc708409b903e0b5c04d8109199d02460b08091018e387c71081031c45031e31a8b811ea1024606d876f0c6a2e047ad404d972a105a022c04508a2164c13b8161003e1cfc1f486c70a920a3410d8795030201340fb81d301b5013636382050b0e34ac08a8cea808b01142c981810c26013406381610c3a06140e482750e1202446db880708e5061634d869502ee3d82063c04d030201140638f8f173e07dc363843b0666305c6d540c7803e031c204865712b5031e31283b903b2161c3cc895b042e0ccc13a8f8b199a32e43be80c6809b06042c9893d009a05841788185037e0e5c041418588c224f4309819d03860e6419e83b0809b060402281ff07723e3c5cf8829127a007c020804d05ae061469d40458302)))) (q (q (ReplayFast.packedGroup 6 0x282073c3bb0c0603240fc40d18012002c1c0838301a1032600580c8810f3b6477283ef1df1015e77e85f31dfd00de2ff860300ae00ca00ac1591bd600dc6f780151be2051c043814f1bf2039c6f6414f82b237ac00a8df1028e021c34a80371bde04246e387511bee07f46f64147806e37bc00a8df10212371c1c78a6d065a05546fc4037802a37c401b806f028d00de0b5805f002a37c40a78df90d36214c7ce81631bd637b40ab803704ee37da0b5c0151be2053c6fc89e71f7e058c6f5816b1bee265c13b80871be621041f78dec82d700546f8814f1bf21a6c7c78f9702d6214c7ce81631bd600dc6f6416b829e37e403780691b8e07046a54163803e058a0a7c015029e37c20b1c01502c637c20acc01f002a37c40ac8163851a051a0accdef02b200546f88ded0212371c3a884071bf105666fb80151be237b40fd801f0e7e37bc00a86eb1be1055e6f980151be2055c2fc8791090623240434157802a37c434a869902ae021a046c195011a203a0abc9971bed00de00a8df1047200dc6694155802a37c42a8899711b637da0a7c137028f04246e34145850e0c7c16d4115805a00540188991005a0bec00a4087827a00b46fa4015802a01760c0805e802b00543288ded0cba37dc0098df90d2e01744408deb1fe614fc03c8cd3004a14940a880bb1a9501760098087002b0054669814500ba37aa00ac1451bd6005408a8dc70c2624a422684df09ca07641614145802637e432e8df70d2e37b408a8dc7077a01e466983cd1bde19746fb80131bf21a5c1d68d4a822b004c6fc8def0aae37b432e8df7002637e434b829880bb004c6fc8ded138e27542768df51be61334349805c813b26dc289834f0352121424e829a80bb13f44824013827a04540a28013022a01744988dee80bb045402e8df300260ef40bc405d883604546f68543022a323a009c115002637d402e84ef1bdd017608a80131bea11a46f64013822a37dc6f68691002602740a740138026017c08a8deb1bee1a446f6892507d2161c528807919a602cc6f785830bae352a009c1151bd637dc3488ded028e24941f4807919a61a740098a8d046a02cc6f783ed0b0626dc3a7805c829f02cc6f74147822a37b46fb8df30f8637d408a8691131e05164488dea822b0604023805e819f185411885ef019e045209fc125006104f63838030826b00740194129833600c2055c7070065024e0a88011099e024c055411f873a00941778155028a27fc09f411b82123bfa089c10919cd041e0258cbe8207012c68740f182123bea01fc181007d03560dd8b86819f088c13082250eba2562047c615019e004c1138331011e053c12e823310c2089c009810302a20c040db8c5a819f185402b40c78ea2072a05dc25700e600445f581db04260af405d88ea818b01ac06a40b18d321a5478240a795ae339a051c46f1702173c00a8d0e81373bc46f980d71a21024e2ce8f94810704dc7274051886e299421a403d8096345a01dc4d3132a0b641c78379002e213401d8128805b00b4254403b833e0d0a016c03d005a00ec023805101063d0c4cb81628107011c02886970d36265c7a0405183c6026a01dc1811d5a1a6434a8eb3132e3ac2016c03b007a01440bd8047005a06f4092865c805b011c063825701060b240164083808e031c1e285c11e761a4c79b4051807a05ec0c08eb10d2204d201ec0930162024c0c080a7007e00ec02880a3010626541c7837906860e941ad8359018a03c403483d7002e033c01e878c81e3047c062c99505c60eec03680c4810701440c0803f01e2046c139898d02260af46338525010503c60368106814701441dd806f0146265416c80f1023e005c0d0411f9326060401f811f0d361c6c6ac411f8e363542078c99505c601bc1dd80c58a3e20a406287fd1ef503160c0803f01e21efc663869b1999028e441806f00a2060401f83bb02c20bc408f819916060a1c09e811b04e6263415e8c670146020c12980c4827b005c28f896d01ea020c129809f08762c9a08fc051030200fc0898107023706ac34d81c6820f060401f83bb0a3e020c10b810701e319441db4051830200fc08d811f00a226541c7835d0279014608d8215030200fc0a380f100a1051e08d8069030200fc1dd82cd01da012c0e1411b823605ec0c0803f00a2044e0c0803f02fe263445082bd0146094c12b82710ca2044c2d2411b830200fc0bd814707f6046a0a3c06d02f60eec28f8181007e0b3407681c2820f1ff41a540a78126029c05883a7008e02440768148814f00ec04983a7014d03ee03380c982b20b2c0ab88b4814f029c058c8531efe07c47bd40a7808e029c34d86950192083407d80b11c5d03ee023896700e206fa064c441066d029e0238147014e06ac139846f02fe03c442480c90d9621c405b84e10105029e02380a7078a1e7422b816b0582041c2828709104a0a241f4854109c613a47158ce30fb20b0c208868701f612ba0b5cd550d2635620a3c047028e05840b5801700ca01c47d9819505fe203c2ff82bd05a20cb41a187dd04a606420b5c047028e077c12b84411509051e02383bd078a20a408dc0ed0391020e041869b0d2a350a049c181000101c600b806503322c0c116403b8076024c0178071103e00ec049802f00e2046c0c0805f008e264c4b0411b8302017c02389930cba) (q (ReplayFast.packedGroup 6 0x25ca011c46d0b95006621d81f68017002c058800f0ca211641eb8525047d003e01680048017002c00c88b50332019c15b888316060c74143400b8032213404f843b07560e7c269802d01620664033801700462b4c063800b0a820ec44b68fc3001d008e00c82b7026222d200cc19900ce0b2c1688b03050e027c02081530032019c0cc81870366104200cc43b0a820154058802d057a00640cc801705ba017c2108851109e40a47f98023160a4222011c0150836037401182790169015620d80550a820e7c21d80b1005a0b6402c82cb0332005c1d88a3d12da037400a80230842214481480b516be09fc3e440558082045c00b80c117e9010616882cb0332019c0b3804109c62c0c143809f08222a742b381868083059c033805500820024025405585960664033859f07322c0c1d8404185a20b2c0cc8067002e131c0b382d9002e015402084fa80ab02c401682d900b2059c16882cb0332019c00b85ed09e214e429b886f08762c0c1d88287147a0aac157864b00aa3b646848edb0d2a24ec76a405582ce14e4297802d01620054269807300aa3f0c41b8b9f16c201f4772409f8332019c00b809f054e0e62063c51d056d030609984cc816300641088030814b118c02c408b84ae0adc15d82bd065a076c80d85a880fb15046c18b090e3a3bb42a8800480e3135434a88c680b30164078804f1d2e3ba404580711b1603b403e809787e20f1403c8005017215b421f40719dd2022c1de805900e23b7404b88290029025e0b4847509fa30443e7408b9dd20164689808b1b1602462928037000a0054236827902ba083a045cd13011601c476e804f1d2e0f1400289cd0139022e0278e9700b23c1c19a808b1b16095c2ec80ed087d022e04585250009022e02c8335009e3a5c0388edd077a155c3f38b8d1b162e5400a407180e23ba2041c3f1017101f60388edc80b3393c0418ee9009e3a5c0458edd1e0e01f46c580fb1a260fc40488f05087e2a643b782e7002a3bec236842b00b1024676e80ed101e3bec196869b121e0b9c00a846d00520f5c002407d809e3a5c7838091002a01f407685110d363bea03ec06b0052025c135820701ba013c74b8257087e161c2ec87b5065a01f40c786bc812f013c74b82570492093421f8f888123013c74b825704f22a641248f0481173c1c0278e97012e005413c808b000a02446c584730f32128c2c34091802a3ba423a80670522210c05283e281173ba404b8015009e3a5c1a48d1301be0bf46c540839c9e020c09d8751000a3bec05884971dd101c60ea87970009013e0e785a71331011603683bb0181001600280711d2100160228ed7000a01647774005800a011476b400581162cbc7488ee3009e0244084800501a20d0477b869b01f6031a068c08b165e3a44771838f009d031e3608b2f1d2224746c2408b818e022c74840c7818e024477140c781a21a6c34c8ef7018e3bd2068c0d11de23b8c23f85ac81a3013c7714093913a0a5a02ccee302f6013e779804f01260164777409381260424048800501f6095c6c24059931e016477840939de6013c0688a5103ae084c0ed82bd012600440a881e5124d0346779804f0b0d024e04980911ddd024e03c8d0c812334341f884b10ede3bd40638997012212cc77940719332183c0454059808a3b5c77180791a1a00440128151082a01641f489270df6220c16888bf01262ed415c405980e2011602288911ddd011602280d11de90116022889101c901162c98ef311223bbc34a81971d2234342888d8500b20112072c0e51dea0bfc0d140e59dde034677185070b263bcc34a801f077217e4826810907ce001456b80c980460052052c3e90651022e0cb808b09063bca045ced71de2013c0458eef01da3b8c77a807907de34344c3803881173b5c77884d5009e16b477140198032019c0cc82d5035e07ac45a81ed064e096c19e897b056901c676b89251dc5016677786950a223614084800500e20672022ce910d3a3bc410e8613065211841f480391dea03b477786950b0e0114528867f14ce2c8412982bd174619a415c80e50e49013e34a86911dea03b47774037972a00260c080088017002c5c8402388ea11c4771400f85060eec144801507723b5c5af847111d9002601683bb0c06032404583bd006e008c02f8015023e04241de803700120ee41dd800f1db23b94777846f02a21054027884f1fe63efc02c8a5307960fa426989270eae049a02cc00b001e10ec1d880a1014a03e40ad404f8012054420a83bd006e0eec7778ee508de002c0078423083e277c21d8b870762051a011c3bb0c060324045810900b203441d5839f009e008c07382b70762003c0878182809f0ef401b83bb1dde0ee476c83ab073e0e4c55d82370ce2119c043804e81cf0ef401b83bb1dde3b941dc8ed900462d441f480e7053a19c421d846d14a5039e0798009001604b2068c0d1056e039c18e831b0045039e1bc800f10460a1c1ac818281a303cc004800b06ae03443d38b6b050d03461918321004501661de80e7029a0ef401b8059002a0aec07980d1077a00dc15c82bd06320b441c782871df6203c0a88efd00460ecc109823707d20d4c77c4059877a00dc1dc8ed907763bbc77282b905760c64004800f08de0b441c78efb101e0bdc0a88efd050e1a4407c862700b208dc77c414781f2) (ReplayFast.packedGroup 6 0x45439b800e808f348454c8d22803b00741fb401391220604016801300c60462009c049008e004c031805f0c8206b449884d30a823264002405f8f86018c0098049008e01cc327800700b2017c44383ad111200142b689b7114a0f4c269874d06d21adc15e842d056d017e02380590e321a4477583c5012e0014068809d1a2901260098063008e095c3e1805901da3b7c348803981261762009c049008e018c01c8d810b06017c00980051daa07cc076817b1dbe1a4402c405f824a3602024c03900c6032a01cc02d0072017c03183bd105235ba01cc063000e011c03e8a910f86016401c84d1136e13342a0800509a601240648d8d104a024468a40c9808e0ef434880e100f216b400a8829197e0dbc6c44049808e00147758d830d2204940648bee807313f40318007008e01f438c8039000a03442c1801302d2360a01cc063008e14341c68a910f8601640248d831b1a1a9434880e10f2201e400a803906de32fa024c3bd105213f4023806300b2004c02484cf0a8225cc775869112fd012622e80630c9e01242fd80b90cce1a1c31140b984be0352024c4c908ba106c023806300b2178c06a825f0d1603f41448283095e0ac41f482130172012203ec05b0b063572031c03100ea41d43cf90750062273403e80cd0c9e0ef450785fb01b60e9413e80e50426328c10082e1045e0ab415e82d905762e8c3328413167e157c196843b09361d1426784d300c60374091406381be039c031823a81cf2b540008eb31d622b9c75740df81be2b540008cfc81cb00c406d80e384fa300206fc23b1a3e3484348829681bb03bc06e8cc9198a0a4c66140dd9756303206dd0750c9e0782021c5630085034600289cd004500d600e8035044e239c35a40cb805a3a3205dc3ff1c5102de01b81148017002c65f40ad80163602052c59300b1020e220807080cf1a4c0744055806e3632025c44b0d0e280c5e840418776391c025808919cd00f6725800b1b0d00965ad808680470034076802302f60162011c00d1dda3c240118ee1004a0014070843d002a0eb40208d8e80472244006c02307720094002800d1dd9008e7708eff007a3a6c7768025000a019c6c78441003a008c4718f0300aa2d6c68b405587e21dbc4c48f08807b3bfc05b8025000a002c6c78441007a345c12b80ac807b002c6c780551dd900961dd80a51b1e3bb40c08e9b004a3bfc0848e5300de012c68b803d1dc201561f8876f019500f60128eff0212394c037818100aa3a6a012c02503aa3b82012c1811d363bb40528d8f077600f40bd80ed087e01e44408d171fe6012c012815100da02ea01eceed077601bc2b780830079029677680a501a23b842928d1701da05ec21f807881a3034406d8efe81a312c4068806900ab095402a40d1817e3a6a056c0ad0f621fb441b81d70d920f1a056c17d09a616440404041806e010468b4021804202b2042c69500b100460088084819f18440ba407b815201ea05ac69503f902960338efe80ab0ee477680a5000a003608d800d00aa394a052ceff00ce345c6c780df0a920052020c3f10836029400a846f0081029603381251dfd019e084800b1ca5010605a8a52801b0104237800d1e06185c02c80c10c260132006c41b014a277c0058d8f1dfe033c74d81dd00ce0032067c1a50197022c78440a588de185c02c80c10195008e34a80a4801b00841dc800d1a2e3bb430d8265036a363c002802300520052033cd1700423bb430d806700d601bc6c780150046001205bc0cf1dfd02d600280d11dfe3bb413c800508de11046c7843b01ca094c1078203016a02dc06e80e31ca6019c84e80110522345c42186ca81cb09343cc820e81a33bb40848e530016363c2208071039a01644cb8f08819f042472940c780663a3a062c007158d030634a86931dfd02c677281090016391a057c0af02123b92057c71d0a8215b47768335024a197446d8eea81472a2c0c984ce80730efc6c68d8907de0f2426989ed00b21a4401c8079042616da04fc007021235740c0811900b60fec826808b1ca2163411c80150442339a045c2ff011501f6015803080ab052c00a404d8516028a024cee700723baa003c00707720ff40269075027600cc01080ce800f00b409d8341134600cc536800b118a0af402c80071d1a3b646c08695052d001e003813b0682268c0198a6d00b204dc00280550016231486282bd088204746c3807d0e9a0124295407d8c9e1d243a1807d0cc60e1415482f2809304ec1a089a3006629b402c800b026e001400384411b0e1a54024400782760d044d18033001629b402c8137000a231415e864f016200cc7468d810cb6095c04f87f10fda15043d98fd91f2e020403f841f08e6063c06e8467015e09ac0c58deb000e031202ac13b0682268c0198a6d0016231415e81370c9e10ec016800500b202c47468d810cb6095c04f87f10a821ecc3a5888b0102063c02a40b1806604dc00288c5057a0d0404f85410e961d2444580550e9a063c058814d1b0e095c58583fa816313543ed852a813f00cc210884f1fe6027c32d8d8704fe360204fc033029a09fc746407d8cd61994252859880ab0d040c485cd101e1dea026c3fd118a43141a0864f00aa1d6c3a8801f0c4601342b5874b03720e242e3810f0282001c0c6405589ba1bbc3a1404189da416426684fd0a82))) (q (ReplayFast.packedGroup 6 0x6ec0a2401f877605cc04f401d805a0604014800f003a0cb40c08033005a3b9434c880f1dd500760078181005a007c019802500423b942d480bd0f3200ac00e80051a160eec10e8ee70ca218242c386990c0e1874775402b801e06040198025004200b400f85a9101a1e440158ed504ae3b9422087e7079612e42ec402b801e060401680331dca164c0428181005a00a600f80250a220082012c02d001e060401980b08043003c0c08033005a360a00fc00f018d0076016801d006a001200ec00f005e0122006c00d006a003400f8019005a00741b981dd1155007600e802d000a007c0068037003200a40158021004a3b7a015c58100b202d45ad8eda8053360c76a80258b02020c02c401f801e003401b8019005a00740198005003e3bac6c1869902163b5422080551fa9007e006801d0032042c007801d005a00cc0028019003e3a646308c5d00423b7c220805300b9007e00e80190212016c0078033003200740168005000e121c011400d801e0064016801d004a00cc68a80051a16007c6848419016a00340698058803f003c019801f077204240534025803200b400e8025000a342c0158d09005209b403581128057345405a804e804b0064015810903360bec1148cf08033003c016801d0032011c6874019801e00dc00c80351dfa00147728d871db21104012814d04ae0114348869707f6016400687b31fb202045c9816514da392a022cb7d000900960078ed90b020164348802521a100d6007802f811e00ca00cc019005e0774047850a805f003c00c80331dfa0014772802f07fa188c363846d0ed100be1b9869106ea016200cc00f06e600641ba81608033003c1b98037005e3e3c7cb808f000a392c011871500320442017c00f0066053402d8d870a42008a00ec01d005a01b41dd802f025e125468a402f801e00cc28f8d14803b00bc00e802d00be00d4022800f0066141c34c806d0212018402c86a500e24134432843b07ce0ebc233843280c3003c019806d077604647c780d71f2e029c1c78017020e0cb42d44035801e035c01a8d0e80bf003c06b8d0b006b00cc17d8034805f00b403683bb0a3e003c03683bb0a92342424a8032803b007406b805f00c234840178d1480c300b46858d09001e343c34c85f9209a141c3b783e707d2119c0e2405f801e035c02f801d00c200b468583511a1d01860168d14803b003c00e803280bf00b420d80a902e2026c007813480bb20343f88beb0cb616a4239830d068a0dac10f4055801e00142a9855100b6001c00640538f223f641e584bb1725010e0078ed90212010a025c08b1df901260078ee5020a23a2023c00f0155010e0568e44806b00ac114403194a22232013c0270029003e0bd800e8043015468a4013802609a41ac849080270e6c36840118d261442007c0ed00260084016843f001e018c024400f802600b4010843f0062170400780010042010c008869700261a446e08149078a00d2021c013005a008409f843e8023004c0108011006b22440f44011801e0004009802d004210fc01880350022370a01ac00f0002004c0168021087e00c43498dbf00230f141fd81490ca215c403688ff076e010c00881c2804300d40258891004201d4016805d1b0100860258891004200b40078013008e01260098138808f008c02c800500ce391201ac021005a003c01a8265008e00140f982dd0229011e0758030806b0084016803500fa001201ac04b004200d40308114806b003c01a81f31e3900d6007801303e62a6478f4021809600b4007801303aa00842e08115006a024c0118a991dbd00d608a81d5001e004c6cd8a991b390086010804b0b82017c0138031105e2662010c6510092003c02983f90c4a012c009811500be00c40108035008d017e0ea805d8a2206040654053801e214c7ce85c100a60452025c00f131e017402580d9005a003c00983bd0046001403c8f8f03e60eb45cf811500be0a642a080f680bf017c01b815f19cd017e6c681011ab9012e304802d001e0ef432886070c3e01e47c78f97009601ec28889990231012e009802d077a182432886070c3e008c2b880690e3a1164025855d00be014404c803704a60444673407b802600b401185710ca2003c6c68d5d09021d9c19a8115106601b404a405d802601ec328857100ba02440498dbd1b76359c0c08335006201b446d80958a8223fa049c0bf027d024602e807b005a003c6c480790a4a344202ec02d00ba14440c0811880bb017403dc02d001e01ec0028f5b00f234bc0488511006a3ae2048c0131eba003c1de8a9901fd01ee016800f075a01ec6c4807903e602dc688407b875a003c00983bd03020004018807b00f202ec09f8dbd0202066c02d407d8166003e016800e80bf004c64487450571003e0c0800f027e003c86e800f01b2003c02f82fb15c5017e00790df00be41cc03e803101c609a203ed07304620984830837b1801017e02f841b141e004c05185fb0c0225642d2866b0d162254448846480eb04a4031c0630026185411881ff17760984112828703ce300450780a305460252031c33d20c1017e02e813d00263cec6cf80751e721a5c28881811d55017602f85c100b9017e2e08026809301b42c5400f81da004c7768eeb0d2e060474785111b06003c328853f015e391a007c0131dda1a5c2888d83024a) (q (ReplayFast.packedGroup 5 0x6001801d000e073c328800d0022002c34a869b00b20004011400b80d201cc00e80410112149400540118212001a006c003043601cc021400380060eec00e8007039e1a5434d80590046027c00f40038006161c52887990022223400e88531f3a001c6c08d8d047225bc006858d0029004600e85870006001c13b80111b12360456584b70b5900463cc803080072a0400e8007000601bc39f810907d235743b7808b1ca100260178022800f003c0038005001200646c3871d0ad2007403488d508b2004c02c80111db219441dd83d7002e02e405080c3049e021c77c8103101218cc3ff4019801e004c02c80770095004e007800900223b640e789ed09a600646c383fb0f220f2c21d810d019e0aa4009401980121d643088007000a02e404c4009801e004476c8007000a194401180091b0e235423380191dfa015c37980210f9100660078007000a00246c388d508ce007400c80111db209dc043803b0e090066007801d00223b64003800500b2030400c801b0a22361a00dc00f00b2030400e865108b2235438e8069140616fc044849f004a121200cc00f00223b6400380050ca218242888ef91b0e01a43ff401180220292004c023001e095c2888697001100460078007000a086c6c382570072003c12b869100131aa417f8efc800f003c0048ed9014a003c00e80091db2184c20d81cf0022361c00d832905ba0fa400a8b81127217140608843000e3e5c5cf827902da016a008c00f00123b641dc80191df201dc77e81790022008a00cc00f04ae00740048ed90c26023477e8691009a24ec00c80268013007400783bf0012008c01586971dfa00dc014402b801e0efc0048023005600d47c74037801e0efc004802300561a4c7c7801d006b00f45cf815e8057003c6288c5504ae11041fd87b30f223f64040807f0796288c5c9841f0b121234291854d105641f42c4801109b50026007841b039e00ac017800700b600246c3825708820fec3d98fd9010205945c94009805e00ac05c803f001e134c4f68059002e007406a803708760f0401a8ef90012019407a80a08013003c00a846f1272189c41f86a70d223fcc77e87c7101e0bfc00482b2806f003c00e8037002a11bc0e88579010e04ac6874037801e00dc0d38d0e807f00ac017801d017200fc21d846d143500fe007801d01aa00d4043850e806b18243448ba2805f073c20d8109000e016a015c00f018a3b62014c99700b1009601b8d0e803f003c00e8593006600fc00f8ed88043007403683b70031007e08480018ca6000400387590242009c00f8e4508a2050c0e98a7500a1007e1dd87590c22027c00f825f04ce) (ReplayFast.packedGroup 1 0x2d008e00040c0802d001e00cc08c4001800200140038009000e007400084070009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37695 : (runProg 6 (evenMask 217) (s37695,get4 s37695 0) p37695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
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
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h74 h75 h85 h89 h99 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s37695 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,Z5293,Z971,Z971⟩,⟨Z1856,(R Z6316 u99 99),Z1856,Z1856⟩,⟨(R u113 Z2511 113),Z7131,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3765,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5534,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z2026 u99 99) u119 119),(R Z6574 u99 99),(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R u55 Z2846 55),Z7476,(R u55 Z2846 55),(R u55 Z2846 55)⟩⟩,⟨⟨Z401,Z4754,Z401,Z401⟩,⟨(R u75 Z1403 75),Z5764,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2197,Z6799,Z2197,Z2197⟩,⟨Z3054,Z7620,Z3054,Z3054⟩⟩,⟨⟨Z660,Z5050,Z660,Z660⟩,⟨(R u96 Z1603 96),Z5992,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2348,Z6961,Z2348,Z2348⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1015,Z5337,Z1015,Z1015⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6346,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2616 113),Z7155,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z296,Z3825,Z296,Z296⟩,⟨(R u96 Z1235 96),Z5564,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),Z6632,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2949,Z7524,Z2949,Z2949⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4804,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1450 96),Z5795,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),Z6846,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3111,Z7748,Z3111,Z3111⟩⟩,⟨⟨(R u74 Z715 74),Z5109,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1646 96),Z6046,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),(R Z7002 u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3337⟩⟩,⟨⟨⟨Z174,Z3644,Z174,Z174⟩,⟨Z1039,Z5389,Z1039,Z1039⟩,⟨Z1931,Z6396,Z1931,Z1931⟩,⟨Z2674,Z7409,Z2674,Z2674⟩⟩,⟨⟨Z332,Z3859,Z332,Z332⟩,⟨Z1325,Z5631,Z1325,Z1325⟩,⟨(R u9 Z2096 9),Z6721,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2991,Z7546,Z2991,Z2991⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4856,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u89 Z1511 89),Z5846,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2295,Z6881,Z2295,Z2295⟩,⟨(R Z3152 u121 121),(R Z7780 u99 99),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5189,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,Z6100,Z1723,Z1723⟩,⟨(R u112 Z2430 112),Z7035,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3394⟩⟩,⟨⟨⟨Z192,Z3701,Z192,Z192⟩,⟨Z1138,Z5427,Z1138,Z1138⟩,⟨(R u118 Z1969 118),Z6443,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2780 118),Z7452,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z356,Z3877,Z356,Z356⟩,⟨(R u74 Z1353 74),Z5704,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2165,Z6746,Z2165,Z2165⟩,⟨(R Z3021 u51 51),Z7596,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z622,Z4902,Z622,Z622⟩,⟨(R u96 Z1557 96),(R Z5918 u99 99),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2329,(R Z6937 u99 99),Z2329,Z2329⟩,⟨(R u118 Z3202 118),Z7816,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z923,Z5248,Z923,Z923⟩,⟨(R (R Z1787 u3 3) u33 33),Z6148,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2475 112),Z7088,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z983 u81 81),Z5304,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1860,Z6320,Z1860,Z1860⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7137 u99 99),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z281,Z3773,Z281,Z281⟩,⟨(R (R Z1200 u85 85) u119 119),Z5540,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u48 Z2032 48),(R Z6592 u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2879 118),Z7487,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4769,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1419 32),Z5773,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2212 u11 11),Z6808,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3075,Z7632,Z3075,Z3075⟩⟩,⟨⟨(R Z667 u73 73),Z5058,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1608 96),Z6000,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z6965,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3616,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1019,Z5355,Z1019,Z1019⟩,⟨Z1905,Z6362,Z1905,Z1905⟩,⟨Z2646,Z7161,Z2646,Z2646⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨(R u96 Z1242 96),Z5576,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),Z6652,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2958,Z7530,Z2958,Z2958⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4815,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1457 96),Z5815,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),(R Z6854 u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3118,Z7756,Z3118,Z3118⟩⟩,⟨⟨Z739,Z5142,Z739,Z739⟩,⟨(R u96 Z1651 96),Z6062,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2390 112),(R Z7008 u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3352⟩⟩,⟨⟨⟨Z178,Z3651,Z178,Z178⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5403,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1951,(R Z6414 u99 99),Z1951,Z1951⟩,⟨Z2678,Z7415,Z2678,Z2678⟩⟩,⟨⟨Z340,Z3863,Z340,Z340⟩,⟨(R u89 Z1335 89),Z5649,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2110,Z6725,Z2110,Z2110⟩,⟨(R Z2996 u121 121),Z7554,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z565,Z4863,Z565,Z565⟩,⟨(R u32 Z1522 32),Z5859,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2307,Z6887,Z2307,Z2307⟩,⟨(R Z3156 u121 121),(R Z7786 u99 99),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5198,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6116,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z7072,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3710,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1142 u85 85),Z5484,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1978,(R Z6534 u99 99),Z1978,Z1978⟩,⟨(R u118 Z2784 118),(R Z7458 u99 99),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z372,Z3881,Z372,Z372⟩,⟨(R Z1382 u25 25),Z5724,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u74 Z2169 74),Z6783,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3032,(R Z7602 u99 99),Z3032,Z3032⟩⟩,⟨⟨(R u9 Z630 9),Z4932,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1561 96),Z5956,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2335,Z6943,Z2335,Z2335⟩,⟨Z3223,Z7822,Z3223,Z3223⟩⟩,⟨⟨(R Z932 u81 81),Z5263,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1818,Z6166,Z1818,Z1818⟩,⟨(R u112 Z2479 112),Z7094,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3528,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z988 u81 81),Z5311,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1866 u99 99),Z6324,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7143 u99 99),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z286,Z3797,Z286,Z286⟩,⟨(R u32 Z1210 32),Z5548,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2044 48),Z6602,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u49 Z2895 49),Z7493,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u74 Z498 74),Z4775,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1426 32),Z5777,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2227,Z6812,Z2227,Z2227⟩,⟨Z3099,(R Z7738 u99 99),Z3099,Z3099⟩⟩,⟨⟨Z680,Z5072,Z680,Z680⟩,⟨(R u32 Z1632 32),Z6020,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),(R Z6992 u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3320⟩⟩,⟨⟨⟨Z158,Z3620,Z158,Z158⟩,⟨Z1025,Z5372,Z1025,Z1025⟩,⟨Z1918,Z6370,Z1918,Z1918⟩,⟨(R (R Z2651 u50 50) u51 51),Z7172,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z3843,Z320,Z320⟩,⟨Z1250,Z5581,Z1250,Z1250⟩,⟨Z2083,Z6704,Z2083,Z2083⟩,⟨(R Z2967 u50 50),(R Z7536 u99 99),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u75 Z546 75),Z4820,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u21 Z1480 21),Z5830,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2273 112),Z6860,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3127 u53 53),Z7768,(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨(R u75 Z761 75),Z5160,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1655 96),Z6070,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),Z7016,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3375⟩⟩,⟨⟨⟨Z184,Z3663,Z184,Z184⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5412,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u118 Z1956 118),Z6421,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7421,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z347,Z3869,Z347,Z347⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5669,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6734,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3005,Z7565,Z3005,Z3005⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4875,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1532 32),Z5867,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2312,Z6894,Z2312,Z2312⟩,⟨Z3165,Z7797,Z3165,Z3165⟩⟩,⟨⟨Z894,Z5213,Z894,Z894⟩,⟨Z1755,Z6132,Z1755,Z1755⟩,⟨(R u48 Z2457 48),Z7076,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3437⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3756,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u21 Z1159 21),Z5508,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u55 Z1993 55),Z6544,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 Z2796 55),Z7462,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z379,Z4588,Z379,Z379⟩,⟨(R u89 Z1390 89),Z5731,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u74 Z2177 74),Z6787,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3044,Z7606,Z3044,Z3044⟩⟩,⟨⟨Z646,Z5001,Z646,Z646⟩,⟨(R u32 Z1577 32),Z5972,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2340,Z6949,Z2340,Z2340⟩,⟨Z3234,Z7841,Z3234,Z3234⟩⟩,⟨⟨Z941,Z5276,Z941,Z941⟩,⟨Z1822,Z6297,Z1822,Z1822⟩,⟨(R u112 Z2483 112),Z7100,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3569,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,Z5330,Z993,Z993⟩,⟨Z1870,Z6341,Z1870,Z1870⟩,⟨(R u113 Z2557 113),Z7149,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z3821,Z292,Z292⟩,⟨(R u32 Z1219 32),Z5560,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),Z6620,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 Z2907 49),Z7499,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u74 Z502 74),Z4784,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1440 96),Z5785,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2236 u99 99),(R Z6839 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3105,Z7742,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z702 74),Z5088,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1642 32),Z6028,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),Z6998,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3328⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3637,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1035,Z5378,Z1035,Z1035⟩,⟨Z1923,Z6375,Z1923,Z1923⟩,⟨Z2670,Z7403,Z2670,Z2670⟩⟩,⟨⟨Z328,Z3852,Z328,Z328⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5586,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2089,Z6713,Z2089,Z2089⟩,⟨Z2984,Z7540,Z2984,Z2984⟩⟩,⟨⟨(R u75 Z556 75),Z4839,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u89 Z1498 89),Z5834,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2280 112),Z6867,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3141,(R Z7774 u99 99),Z3141,Z3141⟩⟩,⟨⟨(R u75 Z768 75),Z5183,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6080,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2410 48),Z7024,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3385⟩⟩,⟨⟨⟨Z188,Z3672,Z188,Z188⟩,⟨(R Z1121 u54 54),Z5417,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1960 118),Z6428,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2774 118),Z7446,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z351,Z3873,Z351,Z351⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5692,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R Z2158 u10 10),Z6740,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3012,Z7590,Z3012,Z3012⟩⟩,⟨⟨(R u74 Z606 74),Z4888,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1547 96),Z5871,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2317,Z6900,Z2317,Z2317⟩,⟨(R u118 Z3189 118),Z7805,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5227,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1762,Z6140,Z1762,Z1762⟩,⟨(R u48 Z2469 48),Z7082,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3455⟩⟩,⟨⟨⟨Z263,Z3761,Z263,Z263⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5524,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z2007,Z6564,Z2007,Z2007⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z7468,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z391,Z4732,Z391,Z391⟩,⟨(R u89 Z1399 89),Z5749,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u74 Z2182 74),Z6793,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3048 u121 121),Z7612,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z653,Z5030,Z653,Z653⟩,⟨(R u96 Z1599 96),Z5980,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2344,Z6953,Z2344,Z2344⟩,(R Z3261 u119 119)⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5287,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z6312,Z1828,Z1828⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z7106,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3512,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z972,Z5297,Z972,Z972⟩,⟨Z1857,Z6317,Z1857,Z1857⟩,⟨(R u113 Z2513 113),Z7134,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z275,Z3767,Z275,Z275⟩,⟨(R (R Z1197 u85 85) u119 119),Z5536,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z2027 u119 119),(R Z6576 u99 99),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u55 Z2847 55),Z7477,(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨Z403,Z4757,Z403,Z403⟩,⟨(R u75 Z1405 75),Z5765,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2200,Z6803,Z2200,Z2200⟩,⟨Z3055,Z7622,Z3055,Z3055⟩⟩,⟨⟨Z664,Z5053,Z664,Z664⟩,⟨(R u96 Z1604 96),(R Z5994 u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),(R Z6962 u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1016,Z5338,Z1016,Z1016⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6348,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2626 u99 99) u119 119),Z7156,(R (R Z2626 u99 99) u119 119),(R (R Z2626 u99 99) u119 119)⟩⟩,⟨⟨Z297,Z3826,Z297,Z297⟩,⟨(R u96 Z1236 96),Z5565,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),Z6644,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2950,Z7525,Z2950,Z2950⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4805,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1451 96),Z5801,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),Z6847,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3112,Z7751,Z3112,Z3112⟩⟩,⟨⟨Z721,Z5111,Z721,Z721⟩,⟨(R u96 Z1647 96),Z6048,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),(R Z7003 u99 99),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3339⟩⟩,⟨⟨⟨Z175,Z3645,Z175,Z175⟩,⟨Z1040,Z5393,Z1040,Z1040⟩,⟨(R Z1945 u54 54),Z6400,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2675,Z7410,Z2675,Z2675⟩⟩,⟨⟨Z333,Z3860,Z333,Z333⟩,⟨(R (R Z1328 u10 10) u25 25),Z5637,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u9 Z2099 9),(R Z6722 u99 99),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z2993 u121 121),Z7549,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4857,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R Z1516 u85 85),Z5849,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2300,Z6882,Z2300,Z2300⟩,⟨(R Z3153 u121 121),(R Z7781 u99 99),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5191,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6110,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z7036,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3395⟩⟩,⟨⟨⟨Z193,Z3703,Z193,Z193⟩,⟨(R u118 Z1139 118),Z5430,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1970 118),Z6444,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2781 118),(R Z7453 u99 99),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z357,Z3878,Z357,Z357⟩,⟨Z1360,Z5706,Z1360,Z1360⟩,⟨(R u74 Z2166 74),Z6747,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3023 u51 51),(R Z7597 u99 99),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u9 Z624 9),Z4903,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1558 96),Z5922,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2332,Z6938,Z2332,Z2332⟩,⟨Z3207,Z7817,Z3207,Z3207⟩⟩,⟨⟨Z926,Z5253,Z926,Z926⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6160,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z7089,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3522,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z984 u81 81),Z5305,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1863,Z6321,Z1863,Z1863⟩,⟨(R u113 Z2550 113),(R Z7138 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z282,Z3774,Z282,Z282⟩,⟨(R u32 Z1203 32),Z5541,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2038 48),(R Z6596 u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2882 118),Z7488,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),Z4770,(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨(R u32 Z1420 32),Z5774,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2218,(R Z6809 u99 99),Z2218,Z2218⟩,⟨Z3077,(R Z7733 u99 99),Z3077,Z3077⟩⟩,⟨⟨(R Z669 u73 73),Z5062,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1627 32),Z6002,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2359 48),Z6968,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1021,Z5359,Z1021,Z1021⟩,⟨Z1906,Z6364,Z1906,Z1906⟩,⟨Z2647,Z7162,Z2647,Z2647⟩⟩,⟨⟨Z308,Z3830,Z308,Z308⟩,⟨(R u96 Z1244 96),Z5577,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),Z6664,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,(R Z7531 u99 99),Z2959,Z2959⟩⟩,⟨⟨(R u75 Z543 75),Z4816,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u96 Z1458 96),Z5816,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),(R Z6855 u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3121,Z7757,Z3121,Z3121⟩⟩,⟨⟨(R Z747 u11 11),Z5143,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1652 96),Z6064,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),Z7009,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3357⟩⟩,⟨⟨⟨Z179,Z3656,Z179,Z179⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5404,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u118 Z1953 118),(R Z6416 u99 99),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2679,Z7416,Z2679,Z2679⟩⟩,⟨⟨Z341,Z3866,Z341,Z341⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5651,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R Z2130 u121 121),Z6728,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z2997 u121 121),Z7555,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4867,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1523 32),Z5861,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2308,Z6888,Z2308,Z2308⟩,⟨(R Z3157 u121 121),(R Z7794 u99 99),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5203,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6118,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R Z7073 u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3713,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1148,Z5487,Z1148,Z1148⟩,⟨Z1988,(R Z6536 u99 99),Z1988,Z1988⟩,⟨(R u118 Z2785 118),(R Z7459 u99 99),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z374,Z3886,Z374,Z374⟩,⟨(R (R Z1383 u11 11) u25 25),Z5727,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2170,(R Z6784 u99 99),Z2170,Z2170⟩,⟨Z3035,(R Z7603 u99 99),Z3035,Z3035⟩⟩,⟨⟨(R u9 Z631 9),Z4942,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1574 32),Z5958,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2337,Z6944,Z2337,Z2337⟩,⟨(R u55 Z3225 55),Z7830,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R Z933 u81 81),Z5267,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1819,Z6168,Z1819,Z1819⟩,⟨(R u112 Z2480 112),Z7097,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3531,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,Z5313,Z989,Z989⟩,⟨(R Z1867 u99 99),Z6328,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7144 u99 99),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z287,Z3799,Z287,Z287⟩,⟨(R u32 Z1215 32),Z5550,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),Z6604,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u49 Z2898 49),Z7494,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u74 Z499 74),Z4776,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1430 32),Z5778,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2228 75),Z6815,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3101,(R Z7739 u99 99),Z3101,Z3101⟩⟩,⟨⟨(R Z694 u10 10),Z5073,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1634 32),Z6022,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2363 48),Z6993,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3322⟩⟩,⟨⟨⟨Z159,Z3632,Z159,Z159⟩,⟨Z1029,Z5374,Z1029,Z1029⟩,⟨Z1919,Z6372,Z1919,Z1919⟩,⟨(R (R Z2652 u50 50) u51 51),Z7398,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3847,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 Z1281 89),Z5582,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2084,Z6708,Z2084,Z2084⟩,⟨(R Z2968 u50 50),(R Z7537 u99 99),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u75 Z547 75),Z4824,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u21 Z1481 21),Z5831,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2274 112),Z6861,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3130 u53 53),(R Z7769 u99 99),(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨(R u75 Z763 75),Z5164,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1656 96),Z6072,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),Z7019,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3378⟩⟩,⟨⟨⟨Z185,Z3665,Z185,Z185⟩,⟨Z1095,Z5413,Z1095,Z1095⟩,⟨Z1957,Z6422,Z1957,Z1957⟩,⟨(R u113 Z2724 113),Z7422,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z348,Z3870,Z348,Z348⟩,⟨(R u89 Z1340 89),Z5671,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2136,Z6735,Z2136,Z2136⟩,⟨Z3006,Z7566,Z3006,Z3006⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4877,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1534 32),Z5868,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z6895,Z2313,Z2313⟩,⟨Z3181,Z7800,Z3181,Z3181⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5217,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1759,(R Z6134 u99 99),Z1759,Z1759⟩,⟨(R u48 Z2458 48),Z7079,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3451⟩⟩,⟨⟨⟨Z247,Z3758,Z247,Z247⟩,⟨(R u21 Z1160 21),Z5513,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u55 Z1994 55),Z6546,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u55 Z2797 55),Z7465,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z380,Z4620,Z380,Z380⟩,⟨(R u75 Z1396 75),Z5744,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u74 Z2178 74),Z6790,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3045,Z7609,Z3045,Z3045⟩⟩,⟨⟨Z647,Z5007,Z647,Z647⟩,⟨(R u32 Z1578 32),Z5974,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2341,(R Z6950 u99 99),Z2341,Z2341⟩,⟨Z3249,Z7842,Z3249,Z3249⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5277,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1824,Z6298,Z1824,Z1824⟩,⟨(R u112 Z2484 112),Z7101,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,Z5331,Z999,Z999⟩,⟨Z1871,Z6342,Z1871,Z1871⟩,⟨(R u113 Z2558 113),Z7150,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z293,Z3822,Z293,Z293⟩,⟨(R u32 Z1221 32),Z5561,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),Z6622,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u49 Z2910 49),Z7500,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R u74 Z503 74),Z4785,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1444 96),Z5786,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),Z6840,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3106,Z7745,Z3106,Z3106⟩⟩,⟨⟨(R u74 Z703 74),Z5093,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1643 96),Z6030,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),Z6999,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3331⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3639,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1036,Z5379,Z1036,Z1036⟩,⟨Z1924,Z6376,Z1924,Z1924⟩,⟨Z2671,Z7404,Z2671,Z2671⟩⟩,⟨⟨Z329,Z3854,Z329,Z329⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5597,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u9 Z2090 9),Z6716,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2985,Z7543,Z2985,Z2985⟩⟩,⟨⟨(R u75 Z557 75),Z4848,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u89 Z1499 89),Z5836,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2286 112),Z6868,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3146,(R Z7775 u99 99),Z3146,Z3146⟩⟩,⟨⟨Z774,Z5184,Z774,Z774⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6092,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2411 48),Z7025,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3388⟩⟩,⟨⟨⟨Z189,Z3675,Z189,Z189⟩,⟨Z1133,Z5422,Z1133,Z1133⟩,⟨(R u118 Z1962 118),Z6440,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2775 118),Z7447,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z352,Z3874,Z352,Z352⟩,⟨(R u74 Z1347 74),Z5700,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2159 u10 10),Z6741,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3015,Z7591,Z3015,Z3015⟩⟩,⟨⟨Z618,Z4896,Z618,Z618⟩,⟨(R u96 Z1548 96),Z5872,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2318,Z6932,Z2318,Z2318⟩,⟨(R u118 Z3192 118),Z7806,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5229,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1763,Z6142,Z1763,Z1763⟩,⟨(R u48 Z2471 48),Z7085,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3456⟩⟩,⟨⟨⟨Z267,Z3762,Z267,Z267⟩,⟨(R u55 Z1167 55),Z5526,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2018,Z6568,Z2018,Z2018⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z7471,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z392,Z4737,Z392,Z392⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5751,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2183,Z6796,Z2183,Z2183⟩,⟨(R Z3049 u121 121),Z7615,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z654,Z5035,Z654,Z654⟩,⟨(R u96 Z1600 96),Z5989,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2345,Z6956,Z2345,Z2345⟩,(R Z3262 u119 119)⟩,⟨⟨Z967,Z5288,Z967,Z967⟩,⟨Z1834,(R Z6313 u99 99),Z1834,Z1834⟩,⟨(R u113 Z2506 113),(R Z7128 u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,Z5298,Z980,Z980⟩,⟨Z1858,Z6318,Z1858,Z1858⟩,⟨(R u113 Z2516 113),Z7135,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z276,Z3769,Z276,Z276⟩,⟨(R (R Z1198 u85 85) u119 119),Z5537,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2028 u99 99) u119 119),(R Z6578 u99 99),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R Z2866 u54 54),Z7478,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z404,Z4760,Z404,Z404⟩,⟨(R u75 Z1406 75),Z5766,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2201,Z6804,Z2201,Z2201⟩,⟨Z3056,Z7630,Z3056,Z3056⟩⟩,⟨⟨(R Z665 u73 73),Z5055,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1605 96),(R Z5996 u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),Z6963,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3614,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1017,Z5339,Z1017,Z1017⟩,⟨Z1899,Z6350,Z1899,Z1899⟩,⟨Z2628,Z7157,Z2628,Z2628⟩⟩,⟨⟨Z298,Z3827,Z298,Z298⟩,⟨(R u96 Z1238 96),Z5573,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),Z6645,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2952,Z7528,Z2952,Z2952⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4807,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1452 96),Z5810,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R Z6848 u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3115,Z7752,Z3115,Z3115⟩⟩,⟨⟨Z724,Z5114,Z724,Z724⟩,⟨(R u96 Z1649 96),Z6050,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2388 112),(R Z7006 u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3341⟩⟩,⟨⟨⟨Z176,Z3647,Z176,Z176⟩,⟨Z1041,Z5394,Z1041,Z1041⟩,⟨(R Z1948 u54 54),Z6410,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2676,Z7413,Z2676,Z2676⟩⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨(R (R Z1330 u10 10) u25 25),Z5642,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u9 Z2102 9),Z6723,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z2994 u121 121),Z7550,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4858,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1520 32),Z5851,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2303,Z6883,Z2303,Z2303⟩,⟨(R Z3154 u121 121),(R Z7784 u99 99),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5192,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6112,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2432 112),Z7068,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3704,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u118 Z1140 118),Z5453,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1972,Z6446,Z1972,Z1972⟩,⟨(R u118 Z2782 118),(R Z7454 u99 99),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z359,Z3879,Z359,Z359⟩,⟨Z1369,Z5707,Z1369,Z1369⟩,⟨Z2167,Z6779,Z2167,Z2167⟩,⟨(R Z3025 u51 51),(R Z7598 u99 99),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u9 Z625 9),Z4916,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1559 96),Z5930,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2333,Z6939,Z2333,Z2333⟩,⟨Z3211,Z7820,Z3211,Z3211⟩⟩,⟨⟨Z927,Z5257,Z927,Z927⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6162,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),Z7092,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3524,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z985 u81 81),Z5306,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1864,Z6322,Z1864,Z1864⟩,⟨(R u113 Z2551 113),(R Z7139 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z283,Z3793,Z283,Z283⟩,⟨(R u32 Z1206 32),Z5543,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),(R Z6598 u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2885,Z7491,Z2885,Z2885⟩⟩,⟨⟨(R u74 Z496 74),Z4773,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1424 32),Z5775,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u75 Z2219 75),Z6810,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3078,(R Z7734 u99 99),Z3078,Z3078⟩⟩,⟨⟨(R Z670 u73 73),Z5065,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1628 32),Z6006,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),Z6969,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3618,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1022,Z5360,Z1022,Z1022⟩,⟨Z1911,(R Z6366 u99 99),Z1911,Z1911⟩,⟨Z2648,Z7170,Z2648,Z2648⟩⟩,⟨⟨Z309,Z3831,Z309,Z309⟩,⟨(R u96 Z1245 96),Z5579,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2076 112),Z6668,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,(R Z7532 u99 99),Z2962,Z2962⟩⟩,⟨⟨(R u75 Z544 75),Z4817,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1466,Z5824,Z1466,Z1466⟩,⟨(R u48 Z2261 48),Z6856,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3124,Z7766,Z3124,Z3124⟩⟩,⟨⟨Z748,Z5147,Z748,Z748⟩,⟨(R u96 Z1653 96),(R Z6066 u99 99),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),Z7010,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3359⟩⟩,⟨⟨⟨Z180,Z3658,Z180,Z180⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5405,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1954,Z6418,Z1954,Z1954⟩,⟨Z2680,Z7417,Z2680,Z2680⟩⟩,⟨⟨Z344,Z3867,Z344,Z344⟩,⟨(R u89 Z1337 89),Z5658,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6730,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2999,Z7556,Z2999,Z2999⟩⟩,⟨⟨(R Z590 u11 11),Z4868,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1530 32),Z5862,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2309,Z6891,Z2309,Z2309⟩,⟨Z3158,(R Z7795 u99 99),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5208,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1749,Z6120,Z1749,Z1749⟩,⟨(R u112 Z2437 112),Z7074,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3719,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u55 (R u21 Z1152 21) 55),Z5505,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u55 Z1989 55),Z6538,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u118 Z2786 118),(R Z7460 u99 99),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z377,Z4392,Z377,Z377⟩,⟨(R u89 Z1388 89),Z5728,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u74 Z2171 74),Z6785,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3042,(R Z7604 u99 99),Z3042,Z3042⟩⟩,⟨⟨Z634,Z4960,Z634,Z634⟩,⟨(R u32 Z1575 32),Z5960,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2338,Z6945,Z2338,Z2338⟩,⟨(R u55 Z3226 55),Z7831,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R Z934 u81 81),Z5269,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1820,Z6294,Z1820,Z1820⟩,⟨(R u112 Z2481 112),(R Z7098 u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3564,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,Z5318,Z990,Z990⟩,⟨(R Z1868 u99 99),Z6338,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7145,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z288,Z3800,Z288,Z288⟩,⟨(R u32 Z1216 32),Z5555,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2047 48),Z6606,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u49 Z2901 49),Z7495,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u74 Z500 74),Z4778,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1431 32),Z5779,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2231 75),Z6816,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3103,(R Z7740 u99 99),Z3103,Z3103⟩⟩,⟨⟨Z695,Z5078,Z695,Z695⟩,⟨(R u32 Z1636 32),Z6024,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),Z6994,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3324⟩⟩,⟨⟨⟨Z160,Z3633,Z160,Z160⟩,⟨Z1031,Z5376,Z1031,Z1031⟩,⟨Z1920,Z6373,Z1920,Z1920⟩,⟨Z2661,Z7401,Z2661,Z2661⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3848,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5583,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2086,Z6710,Z2086,Z2086⟩,⟨(R Z2970 u50 50),(R Z7538 u99 99),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u75 Z548 75),Z4825,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u21 Z1486 21),Z5832,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2275 112),Z6863,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3131 u53 53),(R Z7770 u99 99),(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨Z765,Z5177,Z765,Z765⟩,⟨(R u96 Z1657 96),Z6074,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),Z7020,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3380⟩⟩,⟨⟨⟨Z186,Z3668,Z186,Z186⟩,⟨(R u21 Z1100 21),Z5414,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u118 Z1958 118),Z6423,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2764 118),(R Z7444 u99 99),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z349,Z3871,Z349,Z349⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5679,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2144,Z6738,Z2144,Z2144⟩,⟨Z3009,(R Z7588 u99 99),Z3009,Z3009⟩⟩,⟨⟨(R u75 Z599 75),Z4880,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1535 32),Z5869,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,Z6898,Z2314,Z2314⟩,⟨(R Z3182 u54 54),Z7801,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5223,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1760,(R Z6136 u99 99),Z1760,Z1760⟩,⟨(R u48 Z2461 48),Z7080,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3452⟩⟩,⟨⟨⟨Z261,Z3759,Z261,Z261⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5520,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u55 Z1996 55),Z6548,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 Z2807 55),Z7466,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z382,Z4720,Z382,Z382⟩,⟨(R u89 Z1397 89),Z5745,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u74 Z2180 74),Z6791,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3046 u121 121),Z7610,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z648,Z5020,Z648,Z648⟩,⟨(R u32 Z1580 32),Z5976,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2342,Z6951,Z2342,Z2342⟩,⟨(R Z3258 u119 119),Z7852,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5280,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1826,Z6300,Z1826,Z1826⟩,⟨(R u112 Z2485 112),Z7104,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3575,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1005,Z5332,Z1005,Z1005⟩,⟨Z1873,Z6343,Z1873,Z1873⟩,⟨(R u113 Z2603 113),Z7151,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z294,Z3823,Z294,Z294⟩,⟨(R u96 Z1229 96),Z5562,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),Z6624,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2946,(R Z7522 u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z504 74),Z4789,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1445 96),Z5787,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),Z6841,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3108,Z7746,Z3108,Z3108⟩⟩,⟨⟨Z706,Z5106,Z706,Z706⟩,⟨(R u96 Z1644 96),Z6042,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),Z7000,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3333⟩⟩,⟨⟨⟨Z172,Z3641,Z172,Z172⟩,⟨Z1037,Z5380,Z1037,Z1037⟩,⟨Z1925,Z6380,Z1925,Z1925⟩,⟨Z2672,Z7405,Z2672,Z2672⟩⟩,⟨⟨Z330,Z3855,Z330,Z330⟩,⟨Z1307,Z5616,Z1307,Z1307⟩,⟨(R u9 Z2093 9),Z6717,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2986,Z7544,Z2986,Z2986⟩⟩,⟨⟨(R u75 Z558 75),Z4853,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u89 Z1504 89),Z5837,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2287 112),Z6871,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3147,(R Z7776 u99 99),Z3147,Z3147⟩⟩,⟨⟨Z777,Z5185,Z777,Z777⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6094,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2428 112),Z7026,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3390⟩⟩,⟨⟨⟨Z190,Z3697,Z190,Z190⟩,⟨(R u118 Z1134 118),Z5423,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1966 118),Z6441,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2776 118),Z7450,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,⟨(R u74 Z1349 74),Z5701,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2162 u10 10),Z6742,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3018,Z7594,Z3018,Z3018⟩⟩,⟨⟨(R u9 Z619 9),Z4897,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1549 96),Z5879,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2326,Z6933,Z2326,Z2326⟩,⟨(R u118 Z3193 118),Z7807,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z920,Z5234,Z920,Z920⟩,⟨Z1770,Z6144,Z1770,Z1770⟩,⟨(R u112 Z2472 112),(R Z7086 u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3458⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3763,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1180,Z5529,Z1180,Z1180⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z6570 u99 99),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z7472,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z395,Z4745,Z395,Z395⟩,⟨(R u89 Z1401 89),Z5757,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2189,(R Z6797 u99 99),Z2189,Z2189⟩,⟨(R Z3051 u121 121),Z7616,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z658,Z5041,Z658,Z658⟩,⟨(R u96 Z1601 96),Z5990,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2346,Z6957,Z2346,Z2346⟩,Z3264⟩,⟨⟨Z968,Z5289,Z968,Z968⟩,⟨Z1843,(R Z6314 u99 99),Z1843,Z1843⟩,⟨(R u113 Z2507 113),Z7129,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3519,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z982,Z5303,Z982,Z982⟩,⟨Z1859,Z6319,Z1859,Z1859⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7136,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z277,Z3771,Z277,Z277⟩,⟨(R Z1199 u119 119),Z5538,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2029 u99 99) u119 119),(R Z6580 u99 99),(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨(R u118 Z2878 118),Z7486,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z405,Z4762,Z405,Z405⟩,⟨(R u32 Z1414 32),Z5767,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2203,Z6805,Z2203,Z2203⟩,⟨Z3068,Z7631,Z3068,Z3068⟩⟩,⟨⟨(R Z666 u73 73),Z5056,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1606 96),Z5998,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),Z6964,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,Z5353,Z1018,Z1018⟩,⟨Z1901,Z6352,Z1901,Z1901⟩,⟨Z2645,Z7160,Z2645,Z2645⟩⟩,⟨⟨Z299,Z3828,Z299,Z299⟩,⟨(R u96 Z1241 96),Z5574,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),Z6648,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2956,Z7529,Z2956,Z2956⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4814,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1456 96),Z5813,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),(R Z6849 u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3117,Z7753,Z3117,Z3117⟩⟩,⟨⟨Z738,Z5137,Z738,Z738⟩,⟨(R u96 Z1650 96),Z6052,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2389 112),(R Z7007 u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3351⟩⟩,⟨⟨⟨Z177,Z3649,Z177,Z177⟩,⟨(R u21 Z1044 21),Z5396,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1950 u54 54),Z6412,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2677,(R Z7414 u99 99),Z2677,Z2677⟩⟩,⟨⟨Z336,Z3862,Z336,Z336⟩,⟨(R Z1333 u10 10),Z5646,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2104 u33 33),Z6724,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2995 u121 121),Z7551,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4860,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1521 32),Z5857,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2306,Z6886,Z2306,Z2306⟩,⟨Z3155,(R Z7785 u99 99),Z3155,Z3155⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5193,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6114,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z7069,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3708,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u118 Z1141 118),Z5472,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1977,Z6448,Z1977,Z1977⟩,⟨(R u118 Z2783 118),(R Z7455 u99 99),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,⟨Z1378,Z5720,Z1378,Z1378⟩,⟨Z2168,Z6780,Z2168,Z2168⟩,⟨Z3031,(R Z7599 u99 99),Z3031,Z3031⟩⟩,⟨⟨Z628,Z4931,Z628,Z628⟩,⟨(R u96 Z1560 96),Z5942,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2334,Z6940,Z2334,Z2334⟩,⟨(R u55 Z3222 55),Z7821,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R Z931 u81 81),Z5262,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6164,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),Z7093,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3525,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z986 u81 81),Z5309,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1865 u99 99),Z6323,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u113 Z2552 113),(R Z7142 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z285,Z3794,Z285,Z285⟩,⟨(R u32 Z1209 32),Z5547,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2041 48),(R Z6600 u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2891 u119 119),(R Z7492 u99 99),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R u74 Z497 74),Z4774,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1425 32),Z5776,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2225 75),Z6811,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3080,(R Z7735 u99 99),Z3080,Z3080⟩⟩,⟨⟨Z671,Z5068,Z671,Z671⟩,⟨(R u32 Z1629 32),Z6008,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),Z6970,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3318⟩⟩,⟨⟨⟨Z141,Z3619,Z141,Z141⟩,⟨Z1023,Z5362,Z1023,Z1023⟩,⟨Z1912,(R Z6368 u99 99),Z1912,Z1912⟩,⟨(R (R Z2649 u50 50) u51 51),Z7171,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z310,Z3842,Z310,Z310⟩,⟨(R u96 Z1247 96),Z5580,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2079,Z6672,Z2079,Z2079⟩,⟨Z2965,(R Z7533 u99 99),Z2965,Z2965⟩⟩,⟨⟨(R u75 Z545 75),Z4818,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u21 Z1475 21),Z5827,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2269 112),Z6857,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3126 u53 53),Z7767,(R Z3126 u53 53),(R Z3126 u53 53)⟩⟩,⟨⟨(R Z749 u11 11),Z5156,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1654 96),(R Z6068 u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),Z7014,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3372⟩⟩,⟨⟨⟨Z183,Z3661,Z183,Z183⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5409,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1955,Z6420,Z1955,Z1955⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7420,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z346,Z3868,Z346,Z346⟩,⟨(R u89 Z1338 89),Z5668,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6733,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3002,Z7564,Z3002,Z3002⟩⟩,⟨⟨(R Z591 u10 10),Z4870,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1531 32),Z5865,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2311,(R Z6892 u99 99),Z2311,Z2311⟩,⟨Z3164,(R Z7796 u99 99),Z3164,Z3164⟩⟩,⟨⟨Z883,Z5211,Z883,Z883⟩,⟨Z1751,Z6130,Z1751,Z1751⟩,⟨(R u48 Z2456 48),Z7075,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3741,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u55 Z1155 55),Z5507,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1990,Z6540,Z1990,Z1990⟩,⟨(R u55 Z2795 55),Z7461,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z378,Z4512,Z378,Z378⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5730,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u74 Z2172 74),Z6786,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3043,Z7605,Z3043,Z3043⟩⟩,⟨⟨(R u9 Z637 9),Z4971,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1576 32),Z5970,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2339,Z6946,Z2339,Z2339⟩,⟨(R u55 Z3228 55),Z7832,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z936,Z5272,Z936,Z936⟩,⟨Z1821,Z6296,Z1821,Z1821⟩,⟨(R u112 Z2482 112),Z7099,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3566,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z992,Z5322,Z992,Z992⟩,⟨(R Z1869 u99 99),Z6340,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2556 113),Z7146,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z289,Z3820,Z289,Z289⟩,⟨(R u32 Z1218 32),Z5558,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),Z6608,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u49 Z2904 49),Z7498,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u74 Z501 74),Z4779,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1432 32),Z5784,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2234 75),Z6817,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3104,Z7741,Z3104,Z3104⟩⟩,⟨⟨(R Z697 u10 10),Z5083,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1639 32),Z6026,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2375 112),Z6995,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3326⟩⟩,⟨⟨⟨Z161,Z3635,Z161,Z161⟩,⟨Z1034,Z5377,Z1034,Z1034⟩,⟨Z1922,Z6374,Z1922,Z1922⟩,⟨Z2664,(R Z7402 u99 99),Z2664,Z2664⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3850,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5585,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u9 Z2087 9),Z6712,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z2971 u50 50),Z7539,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u75 Z555 75),Z4837,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R Z1489 u25 25),Z5833,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2279 112),Z6866,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3139,(R Z7773 u99 99),Z3139,Z3139⟩⟩,⟨⟨(R u75 Z767 75),Z5182,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1658 96),Z6076,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),Z7021,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3384⟩⟩,⟨⟨⟨Z187,Z3670,Z187,Z187⟩,⟨(R u21 Z1101 21),Z5416,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1959,Z6424,Z1959,Z1959⟩,⟨(R u118 Z2770 118),Z7445,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z350,Z3872,Z350,Z350⟩,⟨(R u89 Z1342 89),Z5686,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2150,(R Z6739 u99 99),Z2150,Z2150⟩,⟨Z3011,Z7589,Z3011,Z3011⟩⟩,⟨⟨(R u74 Z605 74),Z4882,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1546 96),Z5870,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,Z6899,Z2315,Z2315⟩,⟨(R Z3184 u54 54),Z7802,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5225,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1761,Z6138,Z1761,Z1761⟩,⟨(R u48 Z2465 48),Z7081,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3454⟩⟩,⟨⟨⟨Z262,Z3760,Z262,Z262⟩,⟨(R u55 (R u21 Z1163 21) 55),Z5522,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u55 Z1997 55),Z6560,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z7467,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨Z385,Z4728,Z385,Z385⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5746,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u74 Z2181 74),Z6792,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3047 u121 121),Z7611,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z652,Z5028,Z652,Z652⟩,⟨(R u32 Z1582 32),Z5978,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2343,Z6952,Z2343,Z2343⟩,Z3260⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5284,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1827,Z6310,Z1827,Z1827⟩,⟨(R u112 Z2487 112),Z7105,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3589,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1014,Z5336,Z1014,Z1014⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6344,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2605 113),Z7152,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z295,Z3824,Z295,Z295⟩,⟨(R u96 Z1232 96),Z5563,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),Z6628,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2947,Z7523,Z2947,Z2947⟩⟩,⟨⟨(R u74 Z505 74),Z4799,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1446 96),Z5788,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),Z6845,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3109,Z7747,Z3109,Z3109⟩⟩,⟨⟨(R u74 Z714 74),Z5107,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1645 96),Z6044,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),(R Z7001 u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3335⟩⟩,⟨⟨⟨Z173,Z3642,Z173,Z173⟩,⟨Z1038,Z5381,Z1038,Z1038⟩,⟨Z1929,Z6392,Z1929,Z1929⟩,⟨Z2673,Z7408,Z2673,Z2673⟩⟩,⟨⟨Z331,Z3856,Z331,Z331⟩,⟨Z1322,Z5624,Z1322,Z1322⟩,⟨Z2095,Z6718,Z2095,Z2095⟩,⟨Z2988,Z7545,Z2988,Z2988⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4854,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u89 Z1505 89),Z5842,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2292,Z6872,Z2292,Z2292⟩,⟨Z3151,(R Z7779 u99 99),Z3151,Z3151⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5186,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,Z6098,Z1712,Z1712⟩,⟨(R u112 Z2429 112),Z7034,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3393⟩⟩,⟨⟨⟨Z191,Z3699,Z191,Z191⟩,⟨(R u118 Z1137 118),Z5425,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1967 118),Z6442,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2779 118),Z7451,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z354,Z3876,Z354,Z354⟩,⟨(R u74 Z1352 74),Z5702,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2164,Z6745,Z2164,Z2164⟩,⟨(R Z3020 u51 51),Z7595,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z621,Z4900,Z621,Z621⟩,⟨(R u96 Z1556 96),Z5895,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2327,Z6936,Z2327,Z2327⟩,⟨(R u118 Z3201 118),Z7815,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z921,Z5242,Z921,Z921⟩,⟨(R (R Z1786 u33 33) u51 51),Z6146,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z7087,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3460⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3764,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1195 u85 85),Z5531,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2025 u99 99),(R Z6572 u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2840,Z7473,Z2840,Z2840⟩⟩,⟨⟨Z398,Z4751,Z398,Z398⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5760,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2192,Z6798,Z2192,Z2192⟩,⟨Z3052,Z7617,Z3052,Z3052⟩⟩,⟨⟨Z659,Z5049,Z659,Z659⟩,⟨(R u96 Z1602 96),Z5991,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2347,Z6958,Z2347,Z2347⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z969,Z5291,Z969,Z969⟩,⟨Z1844,(R Z6315 u99 99),Z1844,Z1844⟩,⟨(R u113 Z2509 113),Z7130,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37695 ok37695)
