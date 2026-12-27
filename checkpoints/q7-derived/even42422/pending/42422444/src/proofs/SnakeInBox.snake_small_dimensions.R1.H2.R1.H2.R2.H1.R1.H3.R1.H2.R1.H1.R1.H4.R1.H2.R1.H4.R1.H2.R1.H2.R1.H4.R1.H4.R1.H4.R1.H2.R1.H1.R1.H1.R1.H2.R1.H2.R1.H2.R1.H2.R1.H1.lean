import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s23427 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7896044218846057807900) (lf 90117) (lf 90117)) (node (lf 12685058213) (lf 91268592222216) (lf 12685058213) (lf 12685058213)) (node (lf 135254830145734) (lf 16779165718) (lf 135254830145734) (lf 135254830145734)) (node (lf 3277083) (lf 16779116648) (lf 3277083) (lf 3277083))) (node (node (lf 26939175854089) (lf 9150368779262130241576) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107373) (lf 882782497342177292) (lf 12685107373) (lf 12685107373)) (node (lf 17114587295) (lf 137455463219226) (lf 17114587295) (lf 17114587295)) (lf 3162451)) (node (node (lf 52231030431771) (lf 76974471200780) (lf 52231030431771) (lf 52231030431771)) (node (lf 125358554284229) (lf 130851413344270) (lf 125358554284229) (lf 125358554284229)) (node (lf 132507192074417) (lf 137452510822438) (lf 132507192074417) (lf 132507192074417)) (lf 6862900443329807499280)) (node (node (lf 128104447385737) (lf 108862456250418) (lf 128104447385737) (lf 128104447385737)) (node (lf 1504253957957607438) (lf 9076842997451894620174) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 14020102025498824769596) (lf 13154009156) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 6715425574329711493144))) (node (node (node (lf 9740205152083120300036) (lf 6862945487022662680606) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 135802102669479) (lf 9002893888271801679880) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368537) (lf 130853024088090) (lf 14564368537) (lf 14564368537)) (lf 3162407)) (node (node (lf 1745053) (lf 9150512894450206359592) (lf 1745053) (lf 1745053)) (node (lf 8523341879) (lf 91268860657676) (lf 8523341879) (lf 8523341879)) (node (lf 2105565) (lf 9076680879959936892964) (lf 2105565) (lf 2105565)) (lf 3473761)) (node (node (lf 1319065) (lf 747686058359308302) (lf 1319065) (lf 1319065)) (node (lf 57729259987013) (lf 8560027918612425900046) (lf 57729259987013) (lf 57729259987013)) (node (lf 1675407238955171892) (lf 111063828299826) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 8043483061248158040088)) (node (node (lf 3020201997) (lf 130855172579398) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092566125297806) (lf 11006148630) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2105473) (lf 1126035159927144516) (lf 2105473) (lf 2105473)) (lf 7896044216647034552344))) (node (node (node (lf 1155085) (lf 7896017198347805163550) (lf 1155085) (lf 1155085)) (node (lf 12416639157) (lf 1107960283043348488) (lf 12416639157) (lf 12416639157)) (node (lf 6241820749) (lf 1098986069003108378) (lf 6241820749) (lf 6241820749)) (lf 3309875)) (node (node (lf 84628054252200188107210760) (lf 7896107283534492270646) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516145) (lf 9076680866765797359628) (lf 516145) (lf 516145)) (node (lf 1908841) (lf 1107975676206137380) (lf 1908841) (lf 1908841)) (lf 3342709)) (node (node (lf 125356406571173) (lf 15973228566) (lf 125356406571173) (lf 125356406571173)) (node (lf 114912455598217) (lf 130851413573646) (lf 114912455598217) (lf 114912455598217)) (node (lf 1684415537855774774) (lf 135253487173682) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 9297870665461944008728)) (node (node (lf 131404458746023) (lf 2105582) (lf 131404458746023) (lf 131404458746023)) (node (lf 1522266157846528083) (lf 891820483057057814) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3293443) (lf 135253218738246) (lf 3293443) (lf 3293443)) (lf 6346391615862070296604))) (node (node (node (lf 25840603766799) (lf 7600959365160463040542) (lf 25840603766799) (lf 25840603766799)) (node (lf 11584834534455804051482) (lf 7305550241306580729868) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6376087631) (lf 671770) (lf 6376087631) (lf 6376087631)) (lf 3195205)) (node (node (lf 10404369013426366930954) (lf 9298276023513268551766) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 2105529) (lf 1098955282677645324) (lf 2105529) (lf 2105529)) (node (lf 1117024664621449416) (lf 909834888008990758) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3473789)) (node (node (lf 57727112241189) (lf 127552006717466) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458639373) (lf 9076689875064563744782) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905775554793) (lf 137455328985138) (lf 136905775554793) (lf 136905775554793)) (lf 9371702677753190219800)) (node (node (lf 11879653521) (lf 9002650693891923230728) (lf 11879653521) (lf 11879653521)) (node (lf 14832804037) (lf 134153975529494) (lf 14832804037) (lf 14832804037)) (node (lf 3440913) (lf 135255903780982) (lf 3440913) (lf 3440913)) (lf 6862945485923151052828)))) (node (node (node (node (lf 4630585349) (lf 9297996768450533867548) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 891787497708077064) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 891802890870751258) (lf 8120901719) (lf 8120901719)) (node (lf 3391773) (lf 2048238) (lf 3391773) (lf 3391773))) (node (node (lf 82209907429036952849055752) (lf 7896017203845363302440) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058205) (lf 9395453964) (lf 12685058205) (lf 12685058205)) (node (lf 761945) (lf 91270471270436) (lf 761945) (lf 761945)) (lf 3293523)) (node (node (lf 86441664369572614550798350) (lf 747686058225090572) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179225630408775) (lf 891790796242763790) (lf 179225630408775) (lf 179225630408775)) (node (lf 1153054011328954544) (lf 127554489745446) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 8043492064049366286352)) (node (node (lf 8560118009301034107016) (lf 2105394) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912858300559) (lf 16778379278) (lf 114912858300559) (lf 114912858300559)) (node (lf 14093889002893308837950) (lf 127556503011396) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 6863008534118911098904))) (node (node (node (lf 110512261243017) (lf 8043537107742221467678) (lf 110512261243017) (lf 110512261243017)) (node (lf 135252682408119) (lf 9002902895471056437256) (lf 135252682408119) (lf 135252682408119)) (node (lf 1794139) (lf 107756703334426) (lf 1794139) (lf 1794139)) (lf 3309863)) (node (node (lf 14295670937) (lf 7896026213243641315372) (lf 14295670937) (lf 14295670937)) (node (lf 12819325111) (lf 76971317280780) (lf 12819325111) (lf 12819325111)) (node (lf 1777825) (lf 108862657576996) (lf 1777825) (lf 1777825)) (lf 3178857)) (node (node (lf 29139809902597) (lf 130852689395726) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933166964745) (lf 9076536752677232869390) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104933028021) (lf 130855037599794) (lf 139104933028021) (lf 139104933028021)) (lf 6420178589958019465240)) (node (node (lf 846773498580074636) (lf 127556906131560) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436416017) (lf 882796790993436694) (lf 5436416017) (lf 5436416017)) (node (lf 1056881) (lf 130855441317958) (lf 1056881) (lf 1056881)) (lf 9298059816646293913624))) (node (node (node (lf 24740957921293) (lf 8043600158137004769310) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622761) (lf 9076842994153359736840) (lf 12416622761) (lf 12416622761)) (node (lf 6241755165) (lf 13288128538) (lf 6241755165) (lf 6241755165)) (lf 3359031)) (node (node (lf 972878685320454280) (lf 7822320309438543102010) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 96718788214909369626001440) (lf 108861046964236) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1621361844068098088) (lf 15973253156) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3309943)) (node (node (lf 1324087980348211239) (lf 90170758299674) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107668906121) (lf 909834886398377998) (lf 128107668906121) (lf 128107668906121)) (node (lf 140204310421719) (lf 15972581426) (lf 140204310421719) (lf 140204310421719)) (lf 6641584554839210524696)) (node (node (lf 1071961176731410598) (lf 17248993398) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1744981) (lf 130855037599766) (lf 1744981) (lf 1744981)) (node (lf 3416479) (lf 1654866) (lf 3416479) (lf 3416479)) (lf 6862900449926877265948))) (node (node (node (lf 43433863667727) (lf 9150485867354883948574) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548349) (lf 1071934786035105804) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 130857453813786) (lf 8523604047) (lf 8523604047)) (lf 3162439)) (node (node (lf 51129237069837) (lf 88519813021704) (lf 51129237069837) (lf 51129237069837)) (node (lf 46734143692805) (lf 9076842996352382992396) (lf 46734143692805) (lf 46734143692805)) (node (lf 140203907735759) (lf 9076680881059448520742) (lf 140203907735759) (lf 140203907735759)) (lf 3383707)) (node (node (lf 89462576903014139050622984) (lf 141303753916442) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 114912724082829) (lf 13557153806) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445854496202495295672) (lf 108864805060676) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 6641611576436974796824)) (node (node (lf 168228903354419) (lf 1098953083653898248) (lf 168228903354419) (lf 168228903354419)) (node (lf 65426781003847) (lf 671766) (lf 65426781003847) (lf 65426781003847)) (node (lf 3211543) (lf 15570108498) (lf 3211543) (lf 3211543)) (lf 8043555121041219354652)))) (node (node (node (node (lf 1122313) (lf 8855419025868775440412) (lf 1122313) (lf 1122313)) (node (lf 34638307680295) (lf 9127215112) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 130852889853978) (lf 5973286937) (lf 5973286937)) (node (lf 3359007) (lf 1108019664724607092) (lf 3359007) (lf 3359007))) (node (node (lf 6493974569610265067656) (lf 8043600163634562908200) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16980091037) (lf 6125057699778824273932) (lf 16980091037) (lf 16980091037)) (node (lf 106390194915959185433296928) (lf 111061680668708) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473749)) (node (node (lf 122058542678175) (lf 88520081948684) (lf 122058542678175) (lf 122058542678175)) (node (lf 117661570236615) (lf 9529671694) (lf 117661570236615) (lf 117661570236615)) (node (lf 2007157) (lf 15973269542) (lf 2007157) (lf 2007157)) (lf 5829873772398985314328)) (node (node (lf 368651) (lf 1098986069003108385) (lf 368651) (lf 368651)) (node (lf 113813078204559) (lf 90162369609750) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204578889951) (lf 134153572876356) (lf 140204578889951) (lf 140204578889951)) (lf 7822239225953552613400))) (node (node (node (lf 109962438312073) (lf 7379472335485979164702) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825655861) (lf 13557104648) (lf 3825655861) (lf 3825655861)) (node (lf 138003542139083) (lf 409626) (lf 138003542139083) (lf 138003542139083)) (lf 3309867)) (node (node (lf 47832447000599) (lf 8043618181331607306286) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292335) (lf 1098955282677383180) (lf 12819292335) (lf 12819292335)) (node (lf 1982692) (lf 1044946175231066148) (lf 1982692) (lf 1982692)) (lf 3285391)) (node (node (lf 1315079681179164676) (lf 91270269943830) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 114912455614661) (lf 9002758783581515202574) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104664330421) (lf 111063962533938) (lf 139104664330421) (lf 139104664330421)) (lf 7379409281792660979736)) (node (node (lf 103365704188044) (lf 135253487526006) (lf 103365704188044) (lf 103365704188044)) (node (lf 16174948559) (lf 11140382742) (lf 16174948559) (lf 16174948559)) (node (lf 2105585) (lf 13288226886) (lf 2105585) (lf 2105585)) (lf 8043708241229526974488))) (node (node (node (lf 81000834017446539126980612) (lf 7822257243650597011486) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711622825) (lf 135249057988616) (lf 16711622825) (lf 16711622825)) (node (lf 16980353243) (lf 13556662298) (lf 16980353243) (lf 16980353243)) (lf 3375425)) (node (node (lf 50029725442059) (lf 8043699252721969889338) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564833) (lf 1044946173620453388) (lf 1564833) (lf 1564833)) (node (lf 132506789388489) (lf 1108016361223667748) (lf 132506789388489) (lf 132506789388489)) (lf 3449251)) (node (node (lf 100617059377319) (lf 107762944606234) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262142083443753096) (lf 1071964472983715854) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1144050661371592886) (lf 1099005860212703282) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 7527028270378879615000)) (node (node (lf 3288670225) (lf 76974940848136) (lf 3288670225) (lf 3288670225)) (node (lf 64327672045651) (lf 108857154650134) (lf 64327672045651) (lf 64327672045651)) (node (lf 3547567) (lf 16778870866) (lf 3547567) (lf 3547567)) (lf 7822131141761518780444))) (node (node (node (lf 9961593105864873598986) (lf 8043708244528061857822) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8389107771) (lf 891789696731103244) (lf 8389107771) (lf 8389107771)) (node (lf 14967070927) (lf 1949722) (lf 14967070927) (lf 14967070927)) (lf 3293511)) (node (node (lf 12684861581) (lf 1044923633363648520) (lf 12684861581) (lf 12684861581)) (node (lf 1459208065542299652) (lf 16778362892) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 139654084813006) (lf 1071965574105972774) (lf 139654084813006) (lf 139654084813006)) (lf 3539327)) (node (node (lf 92919941079177) (lf 130852890877988) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 1044913185855520782) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144052860663513274) (lf 111063828414532) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 7527055291976643887128)) (node (node (lf 31339638579237) (lf 9127018504) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 1099005860212703254) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326231) (lf 16509747282) (lf 3326231) (lf 3326231)) (lf 6862999529118679597084)))) (node (node (node (node (lf 40133852209157) (lf 6346436652957855711262) (lf 40133852209157) (lf 40133852209157)) (node (lf 65424633258007) (lf 909834885995724808) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711885015) (lf 891803990382395418) (lf 16711885015) (lf 16711885015)) (lf 3195173)) (node (node (lf 1286297) (lf 8043618178033072422952) (lf 1286297) (lf 1286297)) (node (lf 4228341791) (lf 90169349013516) (lf 4228341791) (lf 4228341791)) (node (lf 2105567) (lf 909834887874773028) (lf 2105567) (lf 2105567)) (lf 3318163)) (node (node (lf 270361) (lf 1107974028415385612) (lf 270361) (lf 270361)) (node (lf 14362984647) (lf 7231862345302922264590) (lf 14362984647) (lf 14362984647)) (node (lf 68727329169461) (lf 9076897053841562697766) (lf 68727329169461) (lf 68727329169461)) (lf 6862891440528599253016)) (node (node (lf 1342104577880981514) (lf 108862456348742) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 131406606491847) (lf 134148203429910) (lf 131406606491847) (lf 131406606491847)) (node (lf 140204310388959) (lf 1108016363371151428) (lf 140204310388959) (lf 140204310388959)) (lf 9297978751853001097240))) (node (node (node (lf 106507) (lf 7379481342685233922078) (lf 106507) (lf 106507)) (node (lf 8120639541) (lf 1044909887320637448) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 107757643005978) (lf 1810525) (lf 1810525)) (lf 3506479)) (node (node (lf 1252047979033067543) (lf 7896107282434980642868) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 17114325167) (lf 882782498282045452) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 137452510806052) (lf 16443547845) (lf 16443547845)) (lf 3506545)) (node (node (lf 125906229469349) (lf 13557309462) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107668906183) (lf 111060204273678) (lf 128107668906183) (lf 128107668906183)) (node (lf 69827109511255) (lf 13556662322) (lf 69827109511255) (lf 69827109511255)) (lf 7895918115857467949080)) (node (node (lf 3154436111) (lf 15973228626) (lf 3154436111) (lf 3154436111)) (node (lf 14027432081) (lf 13556400150) (lf 14027432081) (lf 14027432081)) (node (lf 3219847) (lf 127556637229126) (lf 3219847) (lf 3219847)) (lf 7896161310237346398232))) (node (node (node (lf 112160656195725) (lf 9150422816960100646942) (lf 112160656195725) (lf 112160656195725)) (node (lf 33539064487963) (lf 137454926495752) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832738461) (lf 134153975529498) (lf 14832738461) (lf 14832738461)) (lf 3506497)) (node (node (lf 50031738740763) (lf 9150566947541339553850) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548449) (lf 1107996568403755020) (lf 1548449) (lf 1548449)) (node (lf 136905372803273) (lf 1126035157779660836) (lf 136905372803273) (lf 136905372803273)) (lf 3219847)) (node (node (lf 12215238823) (lf 13557309466) (lf 12215238823) (lf 12215238823)) (node (lf 14631403723) (lf 909835985910022158) (lf 14631403723) (lf 14631403723)) (node (lf 66528440295481) (lf 16375513138) (lf 66528440295481) (lf 66528440295481)) (lf 8043537104443686584344)) (node (node (lf 16174686383) (lf 639585917232857096) (lf 16174686383) (lf 16174686383)) (node (lf 12544308438262711230532) (lf 13556662294) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 3244301) (lf 16376217716) (lf 3244301) (lf 3244301)) (lf 9150296715071022415900))) (node (node (node (lf 927837191354318991) (lf 9150566932148176764958) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094009373) (lf 1098955282677153804) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 135255903092762) (lf 17114587351) (lf 17114587351)) (lf 3490125)) (node (node (lf 17044242358287) (lf 137449759113224) (lf 17044242358287) (lf 17044242358287)) (node (lf 125907840344261) (lf 891790796242731022) (lf 125907840344261) (lf 125907840344261)) (node (lf 1657395039200477232) (lf 1044946175365283878) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 5829873768000938803216)) (node (node (lf 128104447402121) (lf 91268122820646) (lf 128104447402121) (lf 128104447402121)) (node (lf 990906280989720716) (lf 1107963581578231822) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2072701) (lf 1098989372907094084) (lf 2072701) (lf 2072701)) (lf 8043564126041450856472)) (node (node (lf 11363464596172608782372) (lf 8560027915313891016712) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122060287959238) (lf 16509747222) (lf 122060287959238) (lf 122060287959238)) (node (lf 3490073) (lf 1108019656671526994) (lf 3490073) (lf 3490073)) (lf 8043600157037493141532))))) (node (node (node (node (node (lf 17314168836) (lf 8043618171436002656284) (lf 17314168836) (lf 17314168836)) (node (lf 134702859460773) (lf 9002758780282980319240) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777753) (lf 1108019656671526934) (lf 1777753) (lf 1777753)) (node (lf 3293467) (lf 1108016365787070568) (lf 3293467) (lf 3293467))) (node (node (lf 44531361898505) (lf 6715425583125804515368) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685107357) (lf 891789696731136012) (lf 12685107357) (lf 12685107357)) (node (lf 9371950412022486253726) (lf 747687701452734500) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195219)) (node (node (lf 34636696838159) (lf 141296639623180) (lf 34636696838159) (lf 34636696838159)) (node (lf 125358554316997) (lf 1098956382188781582) (lf 125358554316997) (lf 125358554316997)) (node (lf 132507191877809) (lf 11140743206) (lf 132507191877809) (lf 132507191877809)) (lf 7379409277394614468624)) (node (node (lf 6789194545579406164104) (lf 10805198898) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12322848423588720590862) (lf 15973072910) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1153060609606779068) (lf 130855037714500) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 7379508360984463310872))) (node (node (node (lf 9740205152083657170948) (lf 7379454321087469649950) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 135802505322663) (lf 1126007668109508616) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 1098969576328445978) (lf 16711885001) (lf 16711885001)) (lf 3211559)) (node (node (lf 1745077) (lf 7896161319033439420456) (lf 1745077) (lf 1745077)) (node (lf 4228243487) (lf 882782497342373900) (lf 4228243487) (lf 4228243487)) (node (lf 1810593) (lf 1126007669988556836) (lf 1810593) (lf 1810593)) (lf 3490145)) (node (node (lf 1319057) (lf 891801246435426318) (lf 1319057) (lf 1319057)) (node (lf 40136939708425) (lf 90169483231246) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104664576213) (lf 107757643006002) (lf 139104664576213) (lf 139104664576213)) (lf 9371648634557661675544)) (node (node (lf 11068316686594672459788) (lf 1107994367903711265) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8781650092566125265038) (lf 130852889853974) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1056895) (lf 111063962632262) (lf 1056895) (lf 1056895)) (lf 8043618169236979400728))) (node (node (node (lf 15944059559941) (lf 8043591150937750011934) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416639145) (lf 127552476479496) (lf 12416639145) (lf 12416639145)) (node (lf 8389369941) (lf 1107993268392067098) (lf 8389369941) (lf 8389369941)) (lf 3326259)) (node (node (lf 10330573028833030774792) (lf 8043681236124437119030) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1056829) (lf 1126007668377944076) (lf 1056829) (lf 1056829)) (node (lf 66528037642313) (lf 127554355527716) (lf 66528037642313) (lf 66528037642313)) (lf 3211639)) (node (node (lf 1368103) (lf 134151224066070) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 1098956382189010958) (lf 128107668906181) (lf 128107668906181)) (node (lf 140204444672215) (lf 16778870834) (lf 140204444672215) (lf 140204444672215)) (lf 9371657641756916432920)) (node (node (lf 131403384938639) (lf 16375881844) (lf 131403384938639) (lf 131403384938639)) (node (lf 185823237144659) (lf 111063828299798) (lf 185823237144659) (lf 185823237144659)) (node (lf 3318163) (lf 16778838086) (lf 3318163) (lf 3318163)) (lf 6420178592157042720796))) (node (node (node (lf 43432789811215) (lf 7822320294045380313118) (lf 43432789811215) (lf 43432789811215)) (node (lf 12752224443) (lf 639588118403596300) (lf 12752224443) (lf 12752224443)) (node (lf 8523604059) (lf 15972581402) (lf 8523604059) (lf 8523604059)) (lf 3260741)) (node (node (lf 10404369013426501148682) (lf 88520216551438) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1450145) (lf 1107962482066604044) (lf 1450145) (lf 1450145)) (node (lf 1117024664621449384) (lf 107763280150566) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3506557)) (node (node (lf 26940786663433) (lf 1318938) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495245659191222284) (lf 1126008768023805966) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 9445854497302812360888) (lf 909835989533900868) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 6420241640352802766872)) (node (node (lf 16174686377) (lf 111059801391112) (lf 16174686377) (lf 16174686377)) (node (lf 16443416773) (lf 135253487173654) (lf 16443416773) (lf 16443416773)) (node (lf 3457297) (lf 16779165898) (lf 3457297) (lf 3457297)) (lf 7379454319987958022172)))) (node (node (node (node (lf 2483134469) (lf 9371783744745506291740) (lf 2483134469) (lf 2483134469)) (node (lf 31339772796967) (lf 111059801620488) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401625) (lf 111061680554010) (lf 5973401625) (lf 5973401625)) (node (lf 3440925) (lf 135256305746036) (lf 3440925) (lf 3440925))) (node (node (lf 79724190736521) (lf 7379517376979811090472) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091061) (lf 130851279159308) (lf 16980091061) (lf 16980091061)) (node (lf 1056861) (lf 9002758795676143108132) (lf 1056861) (lf 1056861)) (lf 3342675)) (node (node (lf 86441664369572614550765582) (lf 88520081686540) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 179226167279687) (lf 111060204077070) (lf 179226167279687) (lf 179226167279687)) (node (lf 16577896691) (lf 9003056034351061729318) (lf 16577896691) (lf 16577896691)) (lf 7896026197850478526480)) (node (node (lf 3959808045) (lf 135250735710258) (lf 3959808045) (lf 3959808045)) (node (lf 131405666967751) (lf 1099009160492515342) (lf 131405666967751) (lf 131405666967751)) (node (lf 1720445434923302974) (lf 1071984267817189444) (lf 1720445434923302974) (lf 1720445434923302974)) (lf 7379517368183718068248))) (node (node (node (lf 92369178460297) (lf 9150341752166807830558) (lf 92369178460297) (lf 92369178460297)) (node (lf 135252279746726) (lf 9076689871766028861448) (lf 135252279746726) (lf 135252279746726)) (node (lf 51133398278171) (lf 108856349179930) (lf 51133398278171) (lf 51133398278171)) (lf 3326247)) (node (node (lf 116560313417880) (lf 8043618180232095678508) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819325103) (lf 1044912086343630860) (lf 12819325103) (lf 12819325103)) (node (lf 1712289) (lf 9002902910864219226148) (lf 1712289) (lf 1712289)) (lf 3211625)) (node (node (lf 29140078338053) (lf 1107974028549603342) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259986953) (lf 7305658328797149446158) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905641074869) (lf 1098986069003108402) (lf 136905641074869) (lf 136905641074869)) (lf 6641539518842936737816)) (node (node (lf 103365905588388) (lf 1654817) (lf 103365905588388) (lf 103365905588388)) (node (lf 7583965201) (lf 111061814788118) (lf 7583965201) (lf 7583965201)) (node (lf 2105599) (lf 1098989373041311814) (lf 2105599) (lf 2105599)) (lf 9371846792941266337816))) (node (node (node (lf 42333143965709) (lf 7379535385880762466334) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622745) (lf 1126027459319103496) (lf 12416622745) (lf 12416622745)) (node (lf 8389369885) (lf 1098987168514752538) (lf 8389369885) (lf 8389369885)) (lf 3359035)) (node (node (lf 32437673631771) (lf 7896107285733515526202) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564861) (lf 9002902897670079692812) (lf 1564861) (lf 1564861)) (node (lf 1621357445551554600) (lf 134151425392676) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342711)) (node (node (lf 161631296618535) (lf 141298250317850) (lf 161631296618535) (lf 161631296618535)) (node (lf 8560262142083443769540) (lf 882783597793673230) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1144050661371822294) (lf 135247849734194) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 6715371531134182948888)) (node (node (lf 1071961176731410574) (lf 2048161) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 48933972369477) (lf 1098986069003108374) (lf 48933972369477) (lf 48933972369477)) (node (lf 3449251) (lf 15973564498) (lf 3449251) (lf 3449251)) (lf 7379409283991684235292))) (node (node (node (lf 9961448981879765196810) (lf 9298059819944828796958) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4094124085) (lf 9076437672385918910476) (lf 4094124085) (lf 4094124085)) (node (lf 6375989279) (lf 1099005860212703258) (lf 6375989279) (lf 6375989279)) (lf 3211591)) (node (node (lf 10478020867438799962124) (lf 738678858701897736) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 46734412128261) (lf 15973056524) (lf 46734412128261) (lf 46734412128261)) (node (lf 140203907735727) (lf 1126007670122774566) (lf 140203907735727) (lf 140203907735727)) (lf 3408255)) (node (node (lf 89464347826477860678565896) (lf 891802896977936420) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 121509793849541) (lf 1098989369283215374) (lf 121509793849541) (lf 121509793849541)) (node (lf 139105067229371) (lf 1071965576119238724) (lf 139105067229371) (lf 139105067229371)) (lf 6715398552731947221016)) (node (node (lf 168229171789875) (lf 747672307484540936) (lf 168229171789875) (lf 168229171789875)) (node (lf 47834326425623) (lf 15972581398) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227927) (lf 130857453813842) (lf 3227927) (lf 3227927)) (lf 9297933718055750565916)))) (node (node (node (node (lf 13745036271621) (lf 9150566931048665137180) (lf 13745036271621) (lf 13745036271621)) (node (lf 34638307680279) (lf 130851010920456) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901657) (lf 1107975676205760538) (lf 8120901657) (lf 8120901657)) (node (lf 3490079) (lf 137455464202358) (lf 3490079) (lf 3490079))) (node (node (lf 7674566190327676371080) (lf 9150404808059149271080) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1564735) (lf 738667308058443788) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 1044925280483164196) (lf 1827037) (lf 1827037)) (lf 3490133)) (node (node (lf 1318945) (lf 141296640081932) (lf 1318945) (lf 1318945)) (node (lf 117661570236615) (lf 1098956382188814350) (lf 117661570236615) (lf 117661570236615)) (node (lf 68727597867093) (lf 135251071254566) (lf 68727597867093) (lf 68727597867093)) (lf 6198808653873847435288)) (node (node (lf 483375) (lf 1098986069875916868) (lf 483375) (lf 483375)) (node (lf 131406606491851) (lf 127550328356886) (lf 131406606491851) (lf 131406606491851)) (node (lf 140204578824415) (lf 135253084520516) (lf 140204578824415) (lf 140204578824415)) (lf 7896026202248525037592))) (node (node (node (lf 900812294652559497) (lf 7895981169550786134046) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825655833) (lf 1098989368880562184) (lf 3825655833) (lf 3825655833)) (node (lf 138003676356811) (lf 134148203626522) (lf 138003676356811) (lf 138003676356811)) (lf 3326251)) (node (node (lf 47832447049751) (lf 7600959373956556062766) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 1107962482066341900) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 13557334052) (lf 16443580645) (lf 16443580645)) (lf 3408241)) (node (node (lf 1315079681447600132) (lf 10804936726) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 119310502125765) (lf 1125991175837499406) (lf 119310502125765) (lf 119310502125765)) (node (lf 9150688575524852891828) (lf 13288128562) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 7526983234382605828120)) (node (node (lf 846773498580074636) (lf 17249026250) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448465) (lf 130853024088086) (lf 14027448465) (lf 14027448465)) (node (lf 3162371) (lf 130855171932230) (lf 3162371) (lf 3162371)) (lf 9150512885654113337368))) (node (node (node (lf 112711552868493) (lf 7896044219945569435678) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622809) (lf 16778330120) (lf 16711622809) (lf 16711622809)) (node (lf 14832853149) (lf 127556905664538) (lf 14832853149) (lf 14832853149)) (lf 3408193)) (node (node (lf 50031738724379) (lf 8043708259921224646714) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105535) (lf 13557137420) (lf 2105535) (lf 2105535)) (node (lf 132506789388457) (lf 137454926725156) (lf 132506789388457) (lf 132506789388457)) (lf 3506553)) (node (node (lf 100067236446375) (lf 107760797122586) (lf 100067236446375) (lf 100067236446375)) (node (lf 120410416455883) (lf 9002893891570336563214) (lf 120410416455883) (lf 120410416455883)) (node (lf 1144050111280234678) (lf 1108013059601662002) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 7600815246673852039192)) (node (node (lf 7583703057) (lf 1071933686255026184) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158341) (lf 13288128534) (lf 64327135158341) (lf 64327135158341)) (node (lf 3383707) (lf 15570911336) (lf 3383707) (lf 3383707)) (lf 7895918118056491204636))) (node (node (node (lf 95668115996815) (lf 8043735266125826129950) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094074925) (lf 111060069826572) (lf 4094074925) (lf 4094074925)) (node (lf 17114587355) (lf 16375513114) (lf 17114587355) (lf 17114587355)) (lf 3342663)) (node (node (lf 14832345229) (lf 10805641224) (lf 14832345229) (lf 14832345229)) (node (lf 1459212463588810756) (lf 738668406630432782) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 139654084812974) (lf 9002902911963730853926) (lf 139654084812974) (lf 139654084812974)) (lf 5829855753602429288464)) (node (node (lf 128104447402149) (lf 882796797234806822) (lf 128104447402149) (lf 128104447402149)) (node (lf 121509793800333) (lf 9530130446) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144052860663316666) (lf 1044946177378549828) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 7600842268271616311320)) (node (node (lf 64325255864371) (lf 1098953083653931016) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415303) (lf 1108013059601661974) (lf 135804250415303) (lf 135804250415303)) (node (lf 3408153) (lf 2048082) (lf 3408153) (lf 3408153)) (lf 8043591149838238384156)))) (node (node (node (node (lf 22541666230281) (lf 6420223629252828135454) (lf 22541666230281) (lf 22541666230281)) (node (lf 65425170161687) (lf 882780299258789896) (lf 65425170161687) (lf 65425170161687)) (node (lf 14564384921) (lf 111061814788122) (lf 14564384921) (lf 14564384921)) (lf 3260709)) (node (node (lf 1482905) (lf 7822320299542938452008) (lf 1482905) (lf 1482905)) (node (lf 8523341883) (lf 9002749775282748817420) (lf 8523341883) (lf 8523341883)) (node (lf 1826977) (lf 107763145932836) (lf 1826977) (lf 1826977)) (lf 3375457)) (node (node (lf 270353) (lf 137449759145996) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 7305649321597894688782) (lf 1646665) (lf 1646665)) (node (lf 1675407239156768852) (lf 1126034058402234406) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 7379400274593406222360)) (node (node (lf 1417261) (lf 13288128545) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 135247849275414) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445881521099733975230) (lf 137454926987332) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 9371765728147973521432))) (node (node (node (lf 1812062219) (lf 8043564129339985739806) (lf 1812062219) (lf 1812062219)) (node (lf 3825541145) (lf 9127477256) (lf 3825541145) (lf 3825541145)) (node (lf 6241869909) (lf 1044942872669356058) (lf 6241869909) (lf 6241869909)) (lf 3162419)) (node (node (lf 1252047979033116695) (lf 8043681235024925491252) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 17114325151) (lf 107761535320076) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 11006525476) (lf 16443547813) (lf 16443547813)) (lf 3539313)) (node (node (lf 98967590600869) (lf 10805198870) (lf 98967590600869) (lf 98967590600869)) (node (lf 119310502125705) (lf 78070828908558) (lf 119310502125705) (lf 119310502125705)) (node (lf 69827109511223) (lf 127556905664562) (lf 69827109511223) (lf 69827109511223)) (lf 8043492068447412797464)) (node (node (lf 4228243471) (lf 135250735710290) (lf 4228243471) (lf 4228243471)) (node (lf 16174948553) (lf 5503336470) (lf 16174948553) (lf 16174948553)) (node (lf 3227907) (lf 9076843028238220197958) (lf 3227907) (lf 3227907)) (lf 9150548914451132366872))) (node (node (node (lf 112161729937549) (lf 9297996769550045495326) (lf 112161729937549) (lf 112161729937549)) (node (lf 34638576115739) (lf 9076897037348888281096) (lf 34638576115739) (lf 34638576115739)) (node (lf 16980353181) (lf 135253487173658) (lf 16980353181) (lf 16980353181)) (lf 3522881)) (node (node (lf 50031738707979) (lf 9298140900131284402234) (lf 50031738707979) (lf 50031738707979)) (node (lf 2105533) (lf 1044912086343893004) (lf 2105533) (lf 2105533)) (node (lf 136905372803241) (lf 882796790993535014) (lf 136905372803241) (lf 136905372803241)) (lf 3375485)) (node (node (lf 1384489) (lf 10805198874) (lf 1384489) (lf 1384489)) (node (lf 14631420107) (lf 891790797048430606) (lf 14631420107) (lf 14631420107)) (node (lf 113643749955258445950812216) (lf 16509747250) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8855193843688383250456)) (node (node (lf 11879686313) (lf 909805199181332488) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771141) (lf 127556905664534) (lf 134704738771141) (lf 134704738771141)) (node (lf 3211535) (lf 16510435446) (lf 3211535) (lf 3211535)) (lf 9297870667660967264284))) (node (node (node (lf 113261375897743) (lf 9298140884738121613342) (lf 113261375897743) (lf 113261375897743)) (node (lf 8389107757) (lf 738667307118837772) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 16779165722) (lf 14967038111) (lf 14967038111)) (lf 3359055)) (node (node (lf 34636696870935) (lf 725157614727577612) (lf 34636696870935) (lf 34636696870935)) (node (lf 125908377247941) (lf 111060204044302) (lf 125908377247941) (lf 125908377247941)) (node (lf 13577380161131920359472) (lf 13557350438) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 6862891436130552741904)) (node (node (lf 128104984289445) (lf 130853025095718) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695823) (lf 127552879132686) (lf 1695823) (lf 1695823)) (node (lf 1711438235534524476) (lf 1107996572161851460) (lf 1711438235534524476) (lf 1711438235534524476)) (lf 9150368770466037219352)) (node (node (lf 11363716799950966136868) (lf 90169080578056) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135254830153943) (lf 2048022) (lf 135254830153943) (lf 135254830153943)) (node (lf 3522841) (lf 15973810280) (lf 3522841) (lf 3522841)) (lf 7379535384781250838556))))) (node (node (node (node (node (lf 872488965) (lf 8855274910680699322396) (lf 872488965) (lf 872488965)) (node (lf 16443154597) (lf 9076545756577952743432) (lf 16443154597) (lf 16443154597)) (node (lf 5973401685) (lf 747687700647411738) (lf 5973401685) (lf 5973401685)) (node (lf 3326235) (lf 16376512628) (lf 3326235) (lf 3326235))) (node (node (lf 82209907429036952849072140) (lf 7379508369780556333096) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091067) (lf 76971317084172) (lf 16980091067) (lf 16980091067)) (node (lf 778329) (lf 7231871364596804927524) (lf 778329) (lf 778329)) (lf 3227987)) (node (node (lf 52228882882575) (lf 738678858970333196) (lf 52228882882575) (lf 52228882882575)) (node (lf 1630279) (lf 738668406630465550) (lf 1630279) (lf 1630279)) (node (lf 1153054011731607728) (lf 130853024448550) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 7526983229984559317008)) (node (node (lf 8560118009301034123428) (lf 127554154201138) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912858300615) (lf 134149948997646) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153060609204125884) (lf 1098986069003223108) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 7600869289869380583448))) (node (node (node (lf 110511187435657) (lf 7527028273677414498334) (lf 110511187435657) (lf 110511187435657)) (node (lf 104465954168998) (lf 909835985507368968) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564270233) (lf 1107976775717404698) (lf 14564270233) (lf 14564270233)) (lf 3227943)) (node (node (lf 12147990681) (lf 8043744278822639026216) (lf 12147990681) (lf 12147990681)) (node (lf 8523341871) (lf 891789696731332620) (lf 8523341871) (lf 8523341871)) (node (lf 1777873) (lf 909835987386417188) (lf 1777873) (lf 1777873)) (lf 3514795)) (node (node (lf 1351717) (lf 88520216166414) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 1071946880797409294) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104664576181) (lf 1044942872669356082) (lf 139104664576181) (lf 139104664576181)) (lf 6198817661073102192664)) (node (node (lf 97318390243469) (lf 1107994370789785670) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465225) (lf 1098968476816801814) (lf 5436465225) (lf 5436465225)) (node (lf 1056893) (lf 1044946177512767558) (lf 1056893) (lf 1056893)) (lf 7600959361861928157208))) (node (node (node (lf 24740152582149) (lf 6863008537417445982238) (lf 24740152582149) (lf 24740152582149)) (node (lf 12416639129) (lf 1071984263790657544) (lf 12416639129) (lf 12416639129)) (node (lf 6241820701) (lf 137452107366426) (lf 6241820701) (lf 6241820701)) (lf 3391797)) (node (node (lf 12416393353) (lf 7896125297933001785398) (lf 12416393353) (lf 12416393353)) (node (lf 1056825) (lf 891789697536802828) (lf 1056825) (lf 1056825)) (node (lf 66528037642281) (lf 9076843009546522525732) (lf 66528037642281) (lf 66528037642281)) (lf 3252619)) (node (node (lf 30239724216359) (lf 135250735710230) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 1107963581577969678) (lf 119310502109321) (lf 119310502109321)) (node (lf 140204444672183) (lf 127550328815666) (lf 140204444672183) (lf 140204444672183)) (lf 6346436649659320827928)) (node (node (lf 131404458745999) (lf 17248977012) (lf 131404458745999) (lf 131404458745999)) (node (lf 185823505580115) (lf 107757643005974) (lf 185823505580115) (lf 185823505580115)) (node (lf 3326211) (lf 9076897071433748742214) (lf 3326211) (lf 3326211)) (lf 6641539521041959993372))) (node (node (node (lf 43433863553039) (lf 7896107270340352737310) (lf 43433863553039) (lf 43433863553039)) (node (lf 137451705696443) (lf 8559928838321111941132) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087583) (lf 134148203888666) (lf 6376087583) (lf 6376087583)) (lf 3293509)) (node (node (lf 1286173) (lf 16778535041) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 127552744914956) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1117020815994978472) (lf 1071964474594328614) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3539325)) (node (node (lf 57727112241161) (lf 15973228570) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249052440094493409292) (lf 111060204535822) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9445854497302812229816) (lf 891820483862380612) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7600833261072361553944)) (node (node (lf 16174686353) (lf 9126985736) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269854716100) (lf 16778870806) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3490065) (lf 1108019662308687988) (lf 3490065) (lf 3490065)) (lf 8043537106642709839900)))) (node (node (node (node (lf 4630618117) (lf 8043699236229295472668) (lf 4630618117) (lf 4630618117)) (node (lf 31339772796951) (lf 74772294025224) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901717) (lf 90165456699418) (lf 8120901717) (lf 8120901717)) (node (lf 3473693) (lf 16779214964) (lf 3473693) (lf 3473693))) (node (node (lf 97316510998665) (lf 7600878305864728363048) (lf 97316510998665) (lf 97316510998665)) (node (lf 12684992669) (lf 1098955282677186572) (lf 12684992669) (lf 12684992669)) (node (lf 1056857) (lf 9076545771971115532324) (lf 1056857) (lf 1056857)) (lf 3375445)) (node (node (lf 104464343359630) (lf 891801246301208588) (lf 104464343359630) (lf 104464343359630)) (node (lf 179226167328839) (lf 78070828711950) (lf 179226167328839) (lf 179226167328839)) (node (lf 16846332147) (lf 9076843010646034153510) (lf 16846332147) (lf 16846332147)) (lf 8043618164838932889616)) (node (node (lf 385069) (lf 111063828799556) (lf 385069) (lf 385069)) (node (lf 122609439695047) (lf 137454926544910) (lf 122609439695047) (lf 122609439695047)) (node (lf 14093889002893308837950) (lf 9003056050843736145988) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 7527091320773662916632))) (node (node (node (lf 109961364504713) (lf 6420241643651337650206) (lf 109961364504713) (lf 109961364504713)) (node (lf 135252682399910) (lf 111059801882632) (lf 135252682399910) (lf 135252682399910)) (node (lf 52232909905947) (lf 13556400154) (lf 52232909905947) (lf 52232909905947)) (lf 3457321)) (node (node (lf 30238650343447) (lf 9150548925446248644652) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325087) (lf 9395650572) (lf 12819325087) (lf 12819325087)) (node (lf 9445732885817342951584) (lf 9076689887159191650340) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3309929)) (node (node (lf 1315079681447624741) (lf 10804740118) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259970569) (lf 91268994875406) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104664461525) (lf 1107993268392067122) (lf 139104664461525) (lf 139104664461525)) (lf 6715326495137909162008)) (node (node (lf 96768634421388) (lf 1654913) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027448525) (lf 91264968343574) (lf 14027448525) (lf 14027448525)) (node (lf 2105597) (lf 1107996572296069190) (lf 2105597) (lf 2105597)) (lf 7822347312344609701912))) (node (node (node (lf 42334217707533) (lf 7527109338470707314718) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622837) (lf 15973023752) (lf 16711622837) (lf 16711622837)) (node (lf 14832853205) (lf 1107994367903711258) (lf 14832853205) (lf 14832853205)) (lf 3391803)) (node (node (lf 50029859676187) (lf 8043681238323460374586) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564857) (lf 9076689873965052117004) (lf 1564857) (lf 1564857)) (node (lf 1621361843598065704) (lf 135250937036836) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3408249)) (node (node (lf 161631833489447) (lf 3355713562) (lf 161631833489447) (lf 161631833489447)) (node (lf 7969930299079227113608) (lf 8560172033800502018062) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1144050661371822262) (lf 15570108466) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 6862945483724127797272)) (node (node (lf 3288719377) (lf 2105594) (lf 3288719377) (lf 3288719377)) (node (lf 64327403610195) (lf 1107993268392067094) (lf 64327403610195) (lf 64327403610195)) (node (lf 3482023) (lf 134153975529554) (lf 3482023) (lf 3482023)) (lf 7526983236581629083676))) (node (node (node (lf 9961593097067841052682) (lf 7896125284738862252062) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4094124077) (lf 76969169567756) (lf 4094124077) (lf 4094124077)) (node (lf 8523603999) (lf 1108013059601661978) (lf 8523603999) (lf 8523603999)) (lf 3227975)) (node (node (lf 10478164982626875817996) (lf 88519813251080) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1459212463857270853) (lf 134149814779916) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 132507191861423) (lf 909835987520634918) (lf 132507191861423) (lf 132507191861423)) (lf 3473791)) (node (node (lf 97318121824421) (lf 90170758676516) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713566560397) (lf 1107996568537972750) (lf 112713566560397) (lf 112713566560397)) (node (lf 140204578857179) (lf 9002902928456405270596) (lf 140204578857179) (lf 140204578857179)) (lf 6862972505321892069400)) (node (node (lf 168229171806259) (lf 111059801423880) (lf 168229171806259) (lf 168229171806259)) (node (lf 65426781003799) (lf 135247849734166) (lf 65426781003799) (lf 65426781003799)) (node (lf 3277079) (lf 1949778) (lf 3277079) (lf 3277079)) (lf 6862972507520915324956)))) (node (node (node (node (lf 22541129293829) (lf 9298140883638609985564) (lf 22541129293829) (lf 22541129293829)) (node (lf 30239992635415) (lf 1098953083654127624) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384981) (lf 137449959620634) (lf 14564384981) (lf 14564384981)) (lf 3522847)) (node (node (lf 7674638256168252850316) (lf 7379535391378320605224) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341815) (lf 7231862344203410636812) (lf 4228341815) (lf 4228341815)) (node (lf 1827033) (lf 11006263332) (lf 1827033) (lf 1827033)) (lf 3539285)) (node (node (lf 270367) (lf 1044923633632083980) (lf 270367) (lf 270367)) (node (lf 13826064583) (lf 137448483143694) (lf 13826064583) (lf 13826064583)) (node (lf 68727597867061) (lf 16778575910) (lf 68727597867061) (lf 68727597867061)) (lf 6420169582758764707864)) (node (node (lf 385035) (lf 1107993271278157892) (lf 385035) (lf 385035)) (node (lf 122609439694991) (lf 213014) (lf 122609439694991) (lf 122609439694991)) (node (lf 140204578824383) (lf 16778821700) (lf 140204578824383) (lf 140204578824383)) (lf 8043600154838469885976))) (node (node (node (lf 1006739467) (lf 8043555122140730982430) (lf 1006739467) (lf 1006739467)) (node (lf 8120639543) (lf 1107996568135319560) (lf 8120639543) (lf 8120639543)) (node (lf 122060556427466) (lf 16777625626) (lf 122060556427466) (lf 122060556427466)) (lf 3457325)) (node (node (lf 1252030385236410391) (lf 8043618184630142189620) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 17114325175) (lf 137448349122572) (lf 17114325175) (lf 17114325175)) (node (lf 15638241477) (lf 1098989370759610404) (lf 15638241477) (lf 15638241477)) (lf 3457393)) (node (node (lf 99517413531813) (lf 107762944606230) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147973) (lf 882783596854001678) (lf 128106595147973) (lf 128106595147973)) (node (lf 9298276040562678857908) (lf 130855171833906) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 7600770210677578252312)) (node (node (lf 1433647) (lf 1318994) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 1098969576328445974) (lf 14027432137) (lf 14027432137)) (node (lf 3187075) (lf 1098987168514850886) (lf 3187075) (lf 3187075)) (lf 9298086838244058185752))) (node (node (node (lf 112711552966797) (lf 8043618172535514284062) (lf 112711552966797) (lf 112711552966797)) (node (lf 1531963) (lf 1099009160089862152) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 1654810) (lf 14832804045) (lf 14832804045)) (lf 3440961)) (node (node (lf 32437673615371) (lf 8043735281518988918842) (lf 32437673615371) (lf 32437673615371)) (node (lf 1548473) (lf 130855440842764) (lf 1548473) (lf 1548473)) (node (lf 136904835899561) (lf 9076897052742051069988) (lf 136904835899561) (lf 136904835899561)) (lf 3539321)) (node (node (lf 11678318759) (lf 141300398063642) (lf 11678318759) (lf 11678318759)) (node (lf 119860593524939) (lf 9076680867865308987406) (lf 119860593524939) (lf 119860593524939)) (node (lf 2039929) (lf 137454523580466) (lf 2039929) (lf 2039929)) (lf 7822176175558769311768)) (node (node (lf 11879702701) (lf 639585915353808904) (lf 11879702701) (lf 11879702701)) (node (lf 12544200349672429731908) (lf 1098987168514752534) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3178761) (lf 1108013065238921320) (lf 3178761) (lf 3178761)) (lf 8043492070646436053020))) (node (node (node (lf 113260302041231) (lf 8043744273325080887326) (lf 113260302041231) (lf 113260302041231)) (node (lf 4094074909) (lf 1044912086343401484) (lf 4094074909) (lf 4094074909)) (node (lf 14967070879) (lf 16509747226) (lf 14967070879) (lf 14967070879)) (lf 3457353)) (node (node (lf 990895282853224588) (lf 1098966828892192776) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1459212463857246212) (lf 78068681195534) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 131957436039342) (lf 9076689888258703278118) (lf 131957436039342) (lf 131957436039342)) (lf 6715299469142098378768)) (node (node (lf 97318121824393) (lf 891803996489564198) (lf 97318121824393) (lf 97318121824393)) (node (lf 990906280989769924) (lf 130851413835790) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1135045111048782010) (lf 13557596228) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 7822203197156533583896)) (node (node (lf 64325524299827) (lf 1107960283042889736) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804653068487) (lf 1949718) (lf 135804653068487) (lf 135804653068487)) (node (lf 3424537) (lf 134156391448658) (lf 3424537) (lf 3424537)) (lf 6863008536317934354460)))) (node (node (node (node (lf 40133852274697) (lf 6641584558137745408030) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633159703) (lf 107761266884616) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368585) (lf 1044926379994693658) (lf 14564368585) (lf 14564368585)) (lf 3309861)) (node (node (lf 1745049) (lf 9150485872852442087464) (lf 1745049) (lf 1745049)) (node (lf 4228309039) (lf 9076536751577721241612) (lf 4228309039) (lf 4228309039)) (node (lf 1810649) (lf 1071964474460110884) (lf 1810649) (lf 1810649)) (lf 3408225)) (node (node (lf 1319071) (lf 88520215674894) (lf 1319071) (lf 1319071)) (node (lf 44535120453701) (lf 909817294212071438) (lf 44535120453701) (lf 44535120453701)) (node (lf 1675407239156768820) (lf 1126035157913878566) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 7600761203478323494936)) (node (node (lf 3288703013) (lf 13288874054) (lf 3288703013) (lf 3288703013)) (node (lf 8781650092566125297862) (lf 16777429014) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445881521099197104318) (lf 9076897070334237114436) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 7379535382582227583000))) (node (node (node (lf 122891) (lf 6862999530218191224862) (lf 122891) (lf 122891)) (node (lf 8120639529) (lf 130851011182600) (lf 8120639529) (lf 8120639529)) (node (lf 8389369947) (lf 13153894426) (lf 8389369947) (lf 8389369947)) (lf 3195187)) (node (node (lf 1253401) (lf 8043618185729653817398) (lf 1253401) (lf 1253401)) (node (lf 9371806279240076607646) (lf 1071964472849498124) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15369543845) (lf 130852890230820) (lf 15369543845) (lf 15369543845)) (lf 3178869)) (node (node (lf 125355869667493) (lf 127554154201110) (lf 125355869667493) (lf 125355869667493)) (node (lf 128106595147913) (lf 1044913185855258638) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826975031351) (lf 1654834) (lf 69826975031351) (lf 69826975031351)) (lf 8855148807692109463576)) (node (node (lf 11142112670088899641358) (lf 15570575464) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027399313) (lf 127550328553494) (lf 14027399313) (lf 14027399313)) (node (lf 3252619) (lf 15973531718) (lf 3252619) (lf 3252619)) (lf 9371909843336049639448))) (node (node (node (lf 112161730035853) (lf 9371783745845017919518) (lf 112161730035853) (lf 112161730035853)) (node (lf 4228341787) (lf 639588116256112652) (lf 4228341787) (lf 4228341787)) (node (lf 1826911) (lf 16778870810) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 10404224882845128286218) (lf 9371927876426256826426) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1515697) (lf 9395912716) (lf 1515697) (lf 1515697)) (node (lf 132506789159081) (lf 1044926379994791974) (lf 132506789159081) (lf 132506789159081)) (lf 3391869)) (node (node (lf 26940786663461) (lf 8657715226) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 108861181181966) (lf 1679437) (lf 1679437)) (node (lf 113643749955258445145505848) (lf 2048050) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9150341748868272947224)) (node (node (lf 11879686289) (lf 639585919380340744) (lf 11879686289) (lf 11879686289)) (node (lf 14564368581) (lf 1654806) (lf 14564368581) (lf 14564368581)) (node (lf 3244303) (lf 2048202) (lf 3244303) (lf 3244303)) (lf 9371657643955939688476))) (node (node (node (lf 1187857) (lf 9371927861033094037534) (lf 1187857) (lf 1187857)) (node (lf 8389107741) (lf 747674506507796492) (lf 8389107741) (lf 8389107741)) (node (lf 17114587343) (lf 1108019656671526938) (lf 17114587343) (lf 17114587343)) (lf 3440975)) (node (node (lf 52228882915351) (lf 88520081457164) (lf 52228882915351) (lf 52228882915351)) (node (lf 116561924391109) (lf 1044913185855029262) (lf 116561924391109) (lf 116561924391109)) (node (lf 13577380161131920359472) (lf 1098989370893828134) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 8043483056850111528976)) (node (node (lf 101716168319113) (lf 1107976778603741222) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523106831) (lf 1071984264193310734) (lf 44535523106831) (lf 44535523106831)) (node (lf 14020102025498824769596) (lf 137452511068228) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 9297942723055982067736)) (node (node (lf 12416622757) (lf 9076536749378697986056) (lf 12416622757) (lf 12416622757)) (node (lf 135254427492550) (lf 134156391448598) (lf 135254427492550) (lf 135254427492550)) (node (lf 3195163) (lf 134155988795496) (lf 3195163) (lf 3195163)) (lf 7600896313666168111132))))) (node (node (node (node (node (lf 2483101701) (lf 9150422815860589019164) (lf 2483101701) (lf 2483101701)) (node (lf 1098981675520925860) (lf 882780298319118344) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401673) (lf 882795691481792538) (lf 5973401673) (lf 5973401673)) (node (lf 3375389) (lf 16510730358) (lf 3375389) (lf 3375389))) (node (node (lf 82209907429036952849072136) (lf 7600869298665473605672) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058221) (lf 1044912086343434252) (lf 12685058221) (lf 12685058221)) (node (lf 778321) (lf 7305658340891777351716) (lf 778321) (lf 778321)) (lf 3277139)) (node (node (lf 86441664369572614550798358) (lf 1157515273583230988) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1468220762757857351) (lf 78068681228302) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9445818464106941382832) (lf 1107976775717765158) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 7895918111459421437968)) (node (node (lf 8560118009301034123400) (lf 1318962) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 131405666967755) (lf 135249460641806) (lf 131405666967755) (lf 131405666967755)) (node (lf 2089087) (lf 1107993268392181828) (lf 2089087) (lf 2089087)) (lf 7896017195049270280216))) (node (node (node (lf 110512261177481) (lf 7822176178857304195102) (lf 110512261177481) (lf 110512261177481)) (node (lf 1107989974287311014) (lf 108860778528776) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711884953) (lf 137450093854746) (lf 16711884953) (lf 16711884953)) (lf 3260711)) (node (node (lf 14295474329) (lf 9150548923247225389096) (lf 14295474329) (lf 14295474329)) (node (lf 8523341855) (lf 111060070055948) (lf 8523341855) (lf 8523341855)) (node (lf 2105561) (lf 891802891676336164) (lf 2105561) (lf 2105561)) (lf 3539297)) (node (node (lf 29140078370853) (lf 10805690382) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745223) (lf 9002749776382260445198) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104933028053) (lf 13153894450) (lf 139104933028053) (lf 139104933028053)) (lf 6346391613663047041048)) (node (node (lf 103915460010125) (lf 1107994368642302022) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465169) (lf 1107975676205760534) (lf 5436465169) (lf 5436465169)) (node (lf 1056889) (lf 13557612614) (lf 1056889) (lf 1056889)) (lf 9150485864056349065240))) (node (node (node (lf 42332338626565) (lf 7896026205547059920926) (lf 42332338626565) (lf 42332338626565)) (node (lf 16711622839) (lf 9003056017858387312648) (lf 16711622839) (lf 16711622839)) (node (lf 8389369933) (lf 1044943972181000218) (lf 8389369933) (lf 8389369933)) (lf 3424565)) (node (node (lf 14563877001) (lf 9150548930943806783542) (lf 14563877001) (lf 14563877001)) (node (lf 401441) (lf 8560181039900245147660) (lf 401441) (lf 401441)) (node (lf 66527500509225) (lf 1126027461198151716) (lf 66527500509225) (lf 66527500509225)) (lf 3277175)) (node (node (lf 1324087980348211239) (lf 16778534934) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128106595131529) (lf 7305793436785970806798) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905775308983) (lf 671794) (lf 136905775308983) (lf 136905775308983)) (lf 6420223625954293252120)) (node (node (lf 855780697969049742) (lf 16510099574) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 185823505596499) (lf 13153894422) (lf 185823505596499) (lf 185823505596499)) (node (lf 3350935) (lf 127556905664594) (lf 3350935) (lf 3350935)) (lf 6715326497336932417564))) (node (node (node (lf 43432789794827) (lf 8043681222930297585694) (lf 43432789794827) (lf 43432789794827)) (node (lf 16778756283) (lf 78074720927756) (lf 16778756283) (lf 16778756283)) (node (lf 8523604055) (lf 15570108442) (lf 8523604055) (lf 8523604055)) (lf 3342661)) (node (node (lf 33537051025421) (lf 725156514947497992) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 9003056020057410568204) (lf 1613893) (lf 1613893)) (node (lf 1117024664621220008) (lf 9002893904764476096550) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3359103)) (node (node (lf 57727112224777) (lf 135250735710234) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 1044946173754671118) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445854497302006923448) (lf 8560181070686570725444) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 7895981166252251250712)) (node (node (lf 32439284441139) (lf 130851010691080) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 127550328815638) (lf 1761367) (lf 1761367)) (node (lf 3522833) (lf 137455463907446) (lf 3522833) (lf 3522833)) (lf 6862963500321660567580)))) (node (node (node (node (lf 4630814725) (lf 8043708243428550230044) (lf 4630814725) (lf 4630814725)) (node (lf 65424767508503) (lf 1044909887320375304) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973385241) (lf 11006148634) (lf 5973385241) (lf 5973385241)) (node (lf 3490077) (lf 16779231350) (lf 3490077) (lf 3490077))) (node (node (lf 114908697043081) (lf 7822239234749645635624) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980091053) (lf 1107962482066145292) (lf 16980091053) (lf 16980091053)) (node (lf 729121) (lf 1125991177313894436) (lf 729121) (lf 729121)) (lf 3391829)) (node (node (lf 122056529404046) (lf 111061480079372) (lf 122056529404046) (lf 122056529404046)) (node (lf 118211393167559) (lf 1044913185855062030) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846348531) (lf 1126027461332369446) (lf 16846348531) (lf 16846348531)) (lf 9150548910053085855760)) (node (node (lf 483373) (lf 13154656324) (lf 483373) (lf 483373)) (node (lf 131405532717255) (lf 9076897040647423164430) (lf 131405532717255) (lf 131405532717255)) (node (lf 140204578889967) (lf 15973515332) (lf 140204578889967) (lf 140204578889967)) (lf 7600878297068635340824))) (node (node (node (lf 109962438246537) (lf 6862963501421172195358) (lf 109962438246537) (lf 109962438246537)) (node (lf 1515577) (lf 1044946173352017928) (lf 1515577) (lf 1515577)) (node (lf 1558297154291458130) (lf 127550328553498) (lf 1558297154291458130) (lf 1558297154291458130)) (lf 3244331)) (node (node (lf 47830836387863) (lf 7896044228741662457902) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325179) (lf 130851279355916) (lf 17114325179) (lf 17114325179)) (node (lf 1990885) (lf 111061680930852) (lf 1990885) (lf 1990885)) (lf 3342697)) (node (node (lf 1315075283132653572) (lf 90170758299670) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 99135754527527676485877768) (lf 1071947980309053454) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104664461493) (lf 137452107366450) (lf 139104664461493) (lf 139104664461493)) (lf 6862900447727854010392)) (node (node (lf 103365905588364) (lf 134153975636084) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448521) (lf 1044926379994693654) (lf 14027448521) (lf 14027448521)) (node (lf 2105593) (lf 137452511084614) (lf 2105593) (lf 2105593)) (lf 7896134288639582126104))) (node (node (node (lf 42333143932933) (lf 7600896314765679738910) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416524441) (lf 134149546344456) (lf 12416524441) (lf 12416524441)) (node (lf 14832853197) (lf 137452241600538) (lf 14832853197) (lf 14832853197)) (lf 3350935)) (node (node (lf 32437539397643) (lf 9150485882748046737466) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564849) (lf 111060070318092) (lf 1564849) (lf 1564849)) (node (lf 136905372803301) (lf 16778559524) (lf 136905372803301) (lf 136905372803301)) (lf 3424633)) (node (node (lf 161631833538599) (lf 8657453082) (lf 161631833538599) (lf 161631833538599)) (node (lf 8560262142083443769480) (lf 107761669537806) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117028513516011702) (lf 130857453813810) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 7379454317788934766616)) (node (node (lf 3288702993) (lf 7305541231908302716936) (lf 3288702993) (lf 3288702993)) (node (lf 51132995625029) (lf 111063962533910) (lf 51132995625029) (lf 51132995625029)) (node (lf 3514795) (lf 135253487173714) (lf 3514795) (lf 3514795)) (lf 7600770212876601507868))) (node (node (node (lf 9961593105863934074890) (lf 8043699237328807100446) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4094124061) (lf 882782497342144524) (lf 4094124061) (lf 4094124061)) (node (lf 14967070935) (lf 137454523580442) (lf 14967070935) (lf 14967070935)) (lf 3260743)) (node (node (lf 10478164998020239958028) (lf 88519813513224) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 11953868503918762827780) (lf 135249326424076) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 140203773255855) (lf 108862791794726) (lf 140203773255855) (lf 140203773255855)) (lf 3506559)) (node (node (lf 101716168335525) (lf 11007172644) (lf 101716168335525) (lf 101716168335525)) (node (lf 121509793849485) (lf 137452510625806) (lf 121509793849485) (lf 121509793849485)) (node (lf 1144052860663513306) (lf 9076689904751377694788) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 7379481339386699038744)) (node (node (lf 1482805) (lf 74772293828616) (lf 1482805) (lf 1482805)) (node (lf 65427317907479) (lf 15570108438) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293463) (lf 16375513170) (lf 3293463) (lf 3293463)) (lf 8043564128240474112028)))) (node (node (node (node (lf 40133315338245) (lf 9371927859933582409756) (lf 40133315338245) (lf 40133315338245)) (node (lf 65424633258023) (lf 1107960283043086344) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384969) (lf 882796790993436698) (lf 14564384969) (lf 14564384969)) (lf 3178789)) (node (node (lf 7674638256168252850312) (lf 7600896320263237877800) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341807) (lf 909817294077853708) (lf 4228341807) (lf 4228341807)) (node (lf 1827025) (lf 137449959735332) (lf 1827025) (lf 1827025)) (lf 3359067)) (node (node (lf 270365) (lf 130852689379340) (lf 270365) (lf 270365)) (node (lf 14362935495) (lf 738668407570071566) (lf 14362935495) (lf 14362935495)) (node (lf 66528305913909) (lf 1108016361357885478) (lf 66528305913909) (lf 66528305913909)) (lf 6715317487938654404632)) (node (node (lf 483339) (lf 137452108128324) (lf 483339) (lf 483339)) (node (lf 131405532717199) (lf 15972122646) (lf 131405532717199) (lf 131405532717199)) (node (lf 140204578693311) (lf 1099009164116394052) (lf 140204578693311) (lf 140204578693311)) (lf 9150404799263056248856))) (node (node (node (lf 1812045835) (lf 6862972508620426952734) (lf 1812045835) (lf 1812045835)) (node (lf 3825639449) (lf 137452510576648) (lf 3825639449) (lf 3825639449)) (node (lf 137453853442267) (lf 891820483057057818) (lf 137453853442267) (lf 137453853442267)) (lf 3506477)) (node (node (lf 1252047977422454807) (lf 7822320306140008218676) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819226783) (lf 7305793435686459179020) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 1107996570014367780) (lf 15638241445) (lf 15638241445)) (lf 3482023)) (node (node (lf 125905692598437) (lf 108862456250390) (lf 125905692598437) (lf 125905692598437)) (node (lf 110514274869385) (lf 891790796242960398) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023543) (lf 1098987168514752562) (lf 2023543) (lf 2023543)) (lf 7822131139562495524888)) (node (node (lf 3288719375) (lf 2105426) (lf 3288719375) (lf 3288719375)) (node (lf 16174948557) (lf 107756703334422) (lf 16174948557) (lf 16174948557)) (node (lf 3195139) (lf 1107994367903809606) (lf 3195139) (lf 3195139)) (lf 9371873814539030609944))) (node (node (node (lf 94568470151309) (lf 8855274911780210950174) (lf 94568470151309) (lf 94568470151309)) (node (lf 4094124083) (lf 1108016359344619528) (lf 4094124083) (lf 4094124083)) (node (lf 14832803997) (lf 15973564442) (lf 14832803997) (lf 14832803997)) (lf 3473729)) (node (node (lf 50029859659787) (lf 8855419042361449857082) (lf 50029859659787) (lf 50029859659787)) (node (lf 1548465) (lf 1098989369148997644) (lf 1548465) (lf 1548465)) (node (lf 128108474212521) (lf 1126034058268016676) (lf 128108474212521) (lf 128108474212521)) (lf 3187075)) (node (node (lf 12215189671) (lf 108862456250394) (lf 12215189671) (lf 12215189671)) (node (lf 13826097355) (lf 1126007668512161806) (lf 13826097355) (lf 13826097355)) (node (lf 66528440393833) (lf 1949746) (lf 66528440393833) (lf 66528440393833)) (lf 7895963151853741735960)) (node (node (lf 11879702697) (lf 6051171642093026263048) (lf 11879702697) (lf 11879702697)) (node (lf 12544308438262711230546) (lf 1107994367903711254) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 3211529) (lf 1949898) (lf 3211529) (lf 3211529)) (lf 8855148809891132719132))) (node (node (node (lf 113261375783055) (lf 8855419026968287068190) (lf 113261375783055) (lf 113261375783055)) (node (lf 8389107765) (lf 9395421196) (lf 8389107765) (lf 8389107765)) (node (lf 14967038159) (lf 134156391448602) (lf 14967038159) (lf 14967038159)) (lf 3457357)) (node (node (lf 1302559) (lf 1107974028146950152) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 882783596853772302) (lf 117111747322053) (lf 117111747322053)) (node (lf 139654017433774) (lf 111061815148582) (lf 139654017433774) (lf 139654017433774)) (lf 7895891089861657165840)) (node (node (lf 101716168335497) (lf 91270270304294) (lf 101716168335497) (lf 101716168335497)) (node (lf 8117504253868195217548) (lf 1098956382189273102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144052310303523002) (lf 130855441301572) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 7895990173451506008088)) (node (node (lf 64324987412517) (lf 909817293809418248) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568621101254) (lf 16375513110) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3473689) (lf 135255903092818) (lf 3473689) (lf 3473689)) (lf 7896026204447548293148)))) (node (node (node (node (lf 9740205143287027277828) (lf 6715371534432717832222) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 93696104730989123407855638) (lf 1071964472581062664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 11140382746) (lf 16711885013) (lf 16711885013)) (lf 3326245)) (node (node (lf 1482909) (lf 9298059825442386935848) (lf 1482909) (lf 1482909)) (node (lf 4228309023) (lf 7231871351402665394188) (lf 4228309023) (lf 4228309023)) (node (lf 1810641) (lf 9002893903664964468772) (lf 1810641) (lf 1810641)) (lf 3440993)) (node (node (lf 1319069) (lf 738678859104550926) (lf 1319069) (lf 1319069)) (node (lf 48933166964805) (lf 738668409717555214) (lf 48933166964805) (lf 48933166964805)) (node (lf 1675405039931916340) (lf 891820483057057842) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 7895909108658213191704)) (node (node (lf 4094009381) (lf 17248600134) (lf 4094009381) (lf 4094009381)) (node (lf 8191291231262545068174) (lf 111061680554006) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445881518900173848766) (lf 1126034060415500356) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 7600896311467144855576))) (node (node (node (lf 221195) (lf 7379508364282998194206) (lf 221195) (lf 221195)) (node (lf 8120639513) (lf 1098953083654389768) (lf 8120639513) (lf 8120639513)) (node (lf 6241869853) (lf 130855037599770) (lf 6241869853) (lf 6241869853)) (lf 3277107)) (node (node (lf 10330573028833030774806) (lf 7822320307239519846454) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 516153) (lf 9002893890470824935436) (lf 516153) (lf 516153)) (node (lf 1099005867796758692) (lf 1098968476817178660) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3309941)) (node (node (lf 125356406538405) (lf 1318934) (lf 125356406538405) (lf 125356406538405)) (node (lf 128107132035269) (lf 9529868302) (lf 128107132035269) (lf 128107132035269)) (node (lf 1684412239320891446) (lf 134153975529522) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 9150296712871999160344)) (node (node (lf 131403519221927) (lf 1949857) (lf 131403519221927) (lf 131403519221927)) (node (lf 50033618231379) (lf 409622) (lf 50033618231379) (lf 50033618231379)) (node (lf 3260675) (lf 134153707094086) (lf 3260675) (lf 3260675)) (lf 6198817663272125448220))) (node (node (node (lf 1171471) (lf 7527172388865490616350) (lf 1171471) (lf 1171471)) (node (lf 3959840795) (lf 7231763265011608305676) (lf 3959840795) (lf 3959840795)) (node (lf 6376087639) (lf 127550328815642) (lf 6376087639) (lf 6376087639)) (lf 3178821)) (node (node (lf 10404368998033204142090) (lf 9150539933640156676168) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1515681) (lf 130851279618060) (lf 1515681) (lf 1515681)) (node (lf 136904835670185) (lf 11140481062) (lf 136904835670185) (lf 136904835670185)) (lf 3416479)) (node (node (lf 22542605918217) (lf 127550328414234) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 9002902898769591320590) (lf 44535388872717) (lf 44535388872717)) (node (lf 113643749955257345633878072) (lf 134156391448626) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9297915701458217795608)) (node (node (lf 16174686381) (lf 78074452492296) (lf 16174686381) (lf 16174686381)) (node (lf 134705007206597) (lf 15973564438) (lf 134705007206597) (lf 134705007206597)) (node (lf 3326223) (lf 134156392153204) (lf 3326223) (lf 3326223)) (lf 6420223628153316507676))) (node (node (node (lf 9346855575561) (lf 6641611585233067819048) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107381) (lf 76969169600524) (lf 12685107381) (lf 12685107381)) (node (lf 14966972575) (lf 137455328985114) (lf 14966972575) (lf 14966972575)) (lf 3539279)) (node (node (lf 34636696870927) (lf 88520081489932) (lf 34636696870927) (lf 34636696870927)) (node (lf 125358017413317) (lf 9529638926) (lf 125358017413317) (lf 125358017413317)) (node (lf 132507192074449) (lf 1107996570148585510) (lf 132507192074449) (lf 132507192074449)) (lf 6420178585559972954128)) (node (node (lf 128105521160357) (lf 137450094862374) (lf 128105521160357) (lf 128105521160357)) (node (lf 52232104501263) (lf 9003056021156922195982) (lf 52232104501263) (lf 52232104501263)) (node (lf 1711438235534327868) (lf 1044942872669470788) (lf 1711438235534327868) (lf 1711438235534327868)) (lf 9371729699350954491928)) (node (node (lf 134702591025317) (lf 7231871349203642138632) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568621101254) (lf 135255903092758) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3244315) (lf 135255500439656) (lf 3244315) (lf 3244315)) (lf 7822257242551085383708))))))
set_option maxRecDepth 524288 in
private def p23427 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43405087108cf30a4c15882b90e5a1d0c31bc5a30c1918d665683eb198103c607c80130022001c004811b0106020400a8017035202940868711013e03c20d1c441034514d624a839e85f3135c18140f181f2004c0088007000a002408d80830102005400b81a9014a043439587310e4a1c4431a826905ae0a3414880f10e4e1d041b28733076a111c31b82f705f21cdc0a0851903122a6c26f85348c6f2a541a884d70281111e20184170846107439c873f0e6e08e428b844307dd0d9622381a383460d9431b86a50cf118d608d8081002603e40d48011000e00140048083002a005c052810d0e5621ac388811f0e621c9403e82e503b6078c0eb87270e7a39e413985a900ca1cd40c58a9f01ea10e422b845b0e6e1d0428c81a30b0218d435b86e0953f047c0798a9e831716a4139800108ba11f423b87430e720a9474180b50bd216e42fe818b01b93a0e118853d1cc30b247368ac38ca22ad637486e6953f0ebc39584ad0806105c211841d0e721cfc39b82390a2e0fbc02d843b0e762a461a9843490d7001c00085a10b5616b42d787430e821cfc13b8515047207ec32285c90ca60b2414d82a101ba02d42fe88698db217a2432c5a10b5616b42d787430e821cfc152886384ee08e43d8c5150f61043600880070012046c0418081002a004c00b80f90352029402f811d021a043c15982b705763a34149847f03761c7441885a30c1a217e04f87148f4b1dbc03287a48c1b09ac11881e7059218340fc483f8dbe1912418c77f00ca1eda38ec76b00ca1e3a38ac76900ca1e120ddc71500ca1c72052c05f024239dc2018495093a129c2108425084e106c087882310ca218c43487cb0b4e029441f8517047206ec1f784410886217c435829105ca03d41498055106209cc3d8c1fb0592183632286df0ca50fbe2d383d90d1e172434e86cd09220fbc2ad41bb83b6075c4188e7904e607ec32285c90ca606ec164460b81c61a142ffc6c50bfd099e25a830083532ad407280f9002e004c00a80830236017c0048005000e099c0d482cd1d1e182c392873104921cac13a87b102de183454a47b18e5609d40728a9f0c1b1834055460b85ba0b54125824f048a06bc09d8157152106a61338ab501ca03e400b8013002a0204041811b0012001400380110f62182c392873103521c9c74182790146398439b41a9835203e430587310e5609d407280ab083a18345618a9f152a05cc09b8351093e12c428683e48c1b0bdc399844901de183474dc5cd0cee0d92741ca99028212f425b84bb015610741a8849f07c939fe26f8568920f12f40a0456b920e241417241a983b60a1c09a81a884cf2ad407c801700260054040811b00be00240028007002215ac133448b84ea122a133c07d01ca016402b811b00be1ec4741860b0e4a1cc416782cb01ca3a6c74b80e50e5602ac13384551cfe1cba74cc4b30961182e73b860b0136109413a883e9d27048473b84a705c93a0e0728e8304de034c30587250e621cec0ed844f1d3a39fc74c80aa9cff0ed420e82f706a239fc1f281731d253a760ed8e9b9d2a3a661438e97826a06aa74ac3b50156107417b83510c8f135c258460b9cee026c04e8425084e20fc43188690472111428b80ef03f6182c36886469d23143c25847b180be04743d8810c8ad708bc16682d51d1e098c743826f1d221c9412482430e56122c396426784ea0b2c1498267055215ac3968741046239aa3d8ce8d01a61ec2749c50d194539862228e609d2309bc117824b049e091440e881f0917079c14a848b03f13a2614381db05c93a0e7478e8305023a223d8c2d100be043c15b849508ea11fc73b877900ca1ec2747c11d02193a36168805f021e0ab415b849508fe39dc745c79f00ca1db2741c2631d060434744c72f0192212a743c821049e1cba742c60f0592173c32c4e83823a0484397489f8ebe032444f4e818b2a13ca73fc25f19b539f615482629cf707f40b7813e9cf320e406487289c87390c2f440c9824210940644e778242032273ac19b033139ce13e8e6a9ce31b142ee4e6f8b1e154a2c6c5a308d21632736c5a30b1939ae2d2844b059203bc3298e698dbe1822733c5a909f60b2435a86b70cad398e25d84b08cf71ba433d4ab581f2398c00a80130372397410e8215001200140038ab3156a2a4c5518e658a1e12f42584e63802a004c0dc8e5d042a039403e80091a7a01641b68d269cc303bc30685cd0c6a068a72fc2050281122e32286470b92172c329860b0592122c0774e5d828e02d472dc6270bdb1ac42f646718d3219c22ddc5bb000518ce71285fe8b8f171c31945c3800617062e185c09cb3171c3154e578c560c3472ac5c70ce5394e2dc866b0619176e36c85da9ca338d40a74e4f8ce21a643144e4d8b6216ac2784e4b87d239261868e47878e39163358e438db21a0a32fc2f50b6b197c2da85b38b66000a720c00f0265187e2e3861e9c7f0db41814e3d9c461a0270cc0031c3204ca344c6990d1138ee35886869c730f1c0f68e378d121a643204e358c4616e431e81ec9c67385431e4e3183d238be31e85b90c460532716c21703d938ae31d8e298dae185a713c1f703d518fe358863e9c4b1b142dd4e238dae197a710c25f03d9387e04580769c3b04c470dc0031c33185c36b85b29c2f1b64335462f8d8a18ba70ac6d90c45) (q (ReplayFast.packedGroup 6 0x43c0528013002a01f40048005002211741618a8114fe2a1405a85b90572051c3518186828f2a1426f8343066a051c23b83f88b7317a415e42c3859e0b2c161445d837607bc157810d014a004c00a800508ba29fc54280b50c4606d42dc46238e3a17a610a815914f9117616782cb00fa0b0e74b805685271cd4030877283eb194c16441bb855e0b4c1688293021a029400980150102046c0048005015610741618a81120229fc54283e107c62a3473f81bb075e12b422e847d08ee051c05a81f303ea0b2432886530ba61724373860901d61c7c39183ed0b1106ee0528005058604340558a7f120210741578013002a020400881bb036a0ac42dcc5b90d4629f2161c10d01561074003800900fa029415782d305a2004c00a801100b20ed417b84551d2a12b46038c2906a20d341f2850b02e60dd460b822b03720e342dc42af821a043c052801300fa001400385e90c460abc02b8a7b11fe29fc10082c305c9188e4a58831120517a6052800500fa0434055800700120f540ed813705ee0164544413792aa301c5408951026d16e610a8e5d00c61e3a0a3c5510f4a2a3a05ac20903d218f42dc85e90c4602e405a83ed00c22a3c0a3822314f91a8e0e08a8a8c9702cc3c741bb85a60b3c149811b03761c5413a80eb0c12172432982c9046208e438e87ab09be159c111818686270ebc41384ac8587075c0b68a7d044a085415ec72d00c21daa157c13512923a2209bc1a705c9043608780a5002e02040418009000a001c0088e77093a12942538421084a109c20d810d055e0b3c24582cb00fa04e41ea8137060230a45408c3900b20dd415e835305860aa462285770ae614342c242c38aa2310c10c83ed11810af63518313056230dc2a883eb1886086446042af802202940048005000e01f4325410d823601f4412864b05260b3c15a82af1cee1094210848b1cee106c21384250842129424e813907aa04dc1808a8112a601641ba8353057a04341614139827220c609a8056904b39dc212807d0d460ae432546a38d46019403188388d47218403088b28c9739dc212842101360f540ed8e930916069c09b83011501122e0c48267180d0f5602b8a7b120e2a0209cca7b150204e4180410f80be1a8c08742bb84d6398211acac30591043e08e805f021e08d441282bb056e0acc15683d50026020408d80070e3a20c474585a30436217a11ac82505760acc156829307aa029400980150102046c00282350e261d843a6864b0e9508d641283d5023a029400b80130102017c0028011091608d4087c47f021d08d615d82b705660ab416982cf052608d2325c5a304de03ac30386090ba6172432586530592083413047a587da08643c9423582361c743d288311d1606ec2d1826f01d618242e48653059208d43d584df0312108c1028e7e8f571ecc032877a8917209415b82b3055a0f54009808100be0014003848b08fe21aa3cec79d0f5521ae08e810e904f0ccc1cf448b82361c7474581bb0e2a08c4245482580be3a3a40cc5d10d4d1e762d186ce8e7b054411246cf8f161e0c10d879c87ab017c00883d50d470b34747460d82ae071a2fec5cb0d9d116e07684910c121b7c34e43d5823a39dc24a810e821b0f5421d810d1172183446043d59176183446142c391be22dc45f85a70c190af646785a71192232c46681a9887604320d1ce8501d5043622f83d4814b046c0418081002a004c07c81a9014a017c1668e8f021a1c94128873f0002001c124872b04861cb42d3821b01ba17f42dc85e9016e1024388822f034603c428b80a10e6d086e14a860c8347046c0418081002a004c07c81a9014a017c1668e8f021a1c94128873f04921cac38882d5045e0024000827304d61c9c06e818b0bfa1ccc2dc85e9016e102405087370a2e11041f7410d85aa08bc00480070002092c127824504a61efc40f881d1056029c4138517081a03c4139826b103203740c585fd104a16e422085e907de02da078c5a703f619142e486530d9a0b2410d855a814b03e40098011000e002408d80830102005400b81a9014a0434388809f01e1062e08f845900aa03d2078c011000e0014004811b0106020400a8013002e03e40d480a5021a1cc4078872b0a7a39e40328735075e0b4c16782cb0e22047c392807d057a1c9c13982c30e7a062c54f80f508ae116439b81a30e650b0e26e8508857b03c416580f90026004400380050012046c0418081002a005c0d480a5021a1c4408f886b0e6e0af407a843908b2116c39987410586169428c857d1d361b8215ec0f90026043400880070012046c0418081002a005c0d480a510d61cdc39880f10a7a39e40328735075e0b4c388811f000203cc02a873308820b0c351825515361d0c15e85a3041202d42f485b90bfa037c23183d50e72105c23b84ac87ab10141df849107aa330634e868f8dbe1a3a54dc3af05a60a4c15a847d0e5a12b430684230b4e1cfa351c29300021cbc06e82a9055e17f439687430b7208c42d185e9059202dc32c840508ce19e62e786a3092114f615586790e5d0b0e22080f10526043400880070012046c0418081002a004c00b80f90352029400082c304d61cbc06e82a9055e17f439687430b7217a405b840508ce14f454ac4910d36174c3738e6c90d703e40098011000e002408d80830102005400b81a9014a) (ReplayFast.packedGroup 6 0x11043af875105220d4c17283a1037e08921a6c755075e03d415c875903521d5a0ddc74f083a06ea134c5a704d21d7215cc3af023e11dc18784ad069e0d3422c84b5060509a61d785a30b521d843ad84ef03b2141a0ddc7490e9e0ebc08f8457095a11f423b87610eae168c059874b056206ec17281d502761d1413982690eba08e429c8e6084d3301c1f18c0d0ad20fac19a8c0883771d3c134828d052204ec3a2889f06ca1d4417b8c0681d7028c08780170026020408d805f000e0264075873100c2040c3b7809f03ae047c3c181bb05720b942d085ad0b5e1ea443187a6857306ec0eb828305221ea42d2857d0d9d03ae051809f01d5068e3c880b30f71051e059879103521e52086c49119820f6207ac11f077503ae00880070012020c0408013002e043c0518099014a046c02f80eb0206041403180f5021a100c25384170846107429e81a3088e075c08f81470f261eec3dc82310b4e145c10d80f10f4209a41ea414783ae047c05987970f22169c11c845b0a2e06a417283ef0f2a11040a3878c83471ebc223864a821b075c2c481a3021a0dd4223811f05721e4c3dd85a704361e8414182ab05ca16ac2a887bd0a7625a215cc0b30f2e116c15c85ab0f36154429c89688573047c17282b905561e6c3c4853905750eee22983ba88b708e42d3826905220b243cc86530a2a172432281fa8347075c08f84470f1e08c42c681a30f66169c10d879f05060b942d6845b0f69163615c82ab0f6e18dc3cf45898f0a0dd429ec78701661e04223c2b10b110dd623b830f07f104360eb85af09be39fc0d1829d0ace142c15c82b10aa503d6030811f0236017c0868769075e03d42018495093a129c20b8423083a1ddc3bd87750b4e08e428b81a907de1de4220877105f30d4c189837481eb0ebc03081050206046c02f80f50ef6169c11c84090eee02cc15e844705f216b43be845b84ee1ec217cc11f05f212b2223c45308ae1de40d4877485f308e42d3847d0efe14e415d876d08b6076c17c8762857708e42d382ba88130ebc23b830f053a0e8c2d585b109e503d61d78061020a040c08f811b00be16bc26f8e7f053a159c1a885110eee14dc25c80b3016a0af43bc85450efe168c0d487750a4e03d43be40eb8022001c00480830102004c00b810f01460264052811b00be1cac07581b503ae14f42c4872d08121cfc21181a28813028c08f810f0026020408d80070002169c11c821b088e1cbc03882830bba0b942de85ad0bd61d0405b82770a2a1024078458983ae15f60a881c6888f08e42d3811f04361cbc14182e50b5616b43a18741054214ec13b82350b19068e08f85af09be39fc172818909760a340a040eb823601f402f810d01d639e207ac277087a16242be86e70dd21b6a075c72b10ca047c075873f0472068c2018495093a105c20e84470e721cdc3a08517052203d41f78a9f091711040c5873283471cac432829d0345116e08f828305520b9217cc2731cc10a761d7811f08ee0c3c256834f069a115c22c82f883471cac08f886501d61cfc2d38239075e1ce420480a10e6e145c1f781a908720eec39d40eb875e108c26f8e7f06a20d3c25c83e3061e02d439b87390e760efc4ae81a88147043c052801700260054040811b000a028c11780eb03461d3c41187e30496094c081888508b622720d1c22f0492093c12887830e621c6c24587a681d7028c16e82cd045e043c0528013002a020408d805f000a03ac14e87250e26018408180630e8e1d4c2e981a304ea1d24120860c8ba70ebc17082dd0b46169c2d487610eba1d6c277850789b2141a14ec22f00be092c1228253053a0b74166860c8b7312dc09f450985aa0b34131429d82360a74030810310fe1f7c22d8880853b1efc40e882b103e206c13a85a7053a068a245c10308b709d42d381a288430194031872881d7028c127824304920b74166810f014a004c03e805f001200140038011015603ac02c8a7b14fe16e40b781c681d710741da82f7180e05fc1a840a3821e029400b8013002a020c08d80050022028c075874f10461f8c73b810508061084213889b113a11142d3845a81d7028c08780a50026005408d807d00be0024002800700220324392806102060414031874701d61d4a1eac2ab05c903b628684b081d70324389872501d603b209bc1d5035d03b647f890314f62a0448084bd027e04f405a820103aa1d641728a7f087e0ae415880ed0ec21d2c30382190ba61b9c2c440eb819203ac1d782d105a60ac43a580b30eae105c23b830f095a0d3c1a6839f096a0f8471f40eb875e032438983d509161d3413780eb0c0e174c373805700b2075409b828706da0abc1d084ed09de1d6c3b085a90b15122e13f826288bb0bdc1a643d581560f5402c81d505ee04da1ddc471095904360868292816b0ebc23880b5062612b41a9841d06050b0e2d883bb0a110abe24c849b05c9051e23883af05a60b442278353095a0e841cf83390382061a09cc5b10a11043603280631cf102d6226844f0605028e086810f014a005c0098081023601f40048005000e004405a873100c2040c3b781d7028e028c09c848a828f0f540dd87830e36051c05541bb85720aac158879c828f09d407586090b92194c0eb81370e7a0f841f1878b046239cc16487a90b420a3c2c240b5837607bc15782cf021a))) (q (ReplayFast.packedGroup 6 0x4e2350c1670d3f001c097469d8412056234dc1c302a91766147858480a301fc00285bb0bb2014234cc1f70d2f07a4349ce2b0265128628684a08d0f0a040d7467787a60f0a33ac6790ddd196612a86588cd712f418146658d120f0a32ec5b71c2e0c2a32dc50d1cc519662a083c70b0e10a42bb4657889e10da2e7c3a90b9d0dd608c83748c9f045c73545d1881e17422dec5a50b79162e2d78e7e8abf169c2af455d8b4e15722bdc5a30b15156e2d3855a823716942bd408982360222042c11b0109030e08c80c2817f046405f40c1823203022c0c5a50b0115fe2d2857e89f316a427c46138d4a184a001c64f0005190e32786428c0b193c30245f18c9e17c2301c6990c0517be34c85ee8cab1adc33b464d8dbe1932329c6e90d2d180635886008bb31b142ec46518db21aaa2ebc6d90bad192e36b86bc8c931b5c35444918d4e1242322c6a1092118de34f84908c671a74248462d8d361242164c6590591171632b82c88007171400145b78b6e000a083c115020d042608a8108810f046c043410b822a042a2e6c1230b99172609185c88afb046c2be41bb8b5206ea02ac41d00a9020e12480828127048c04940918246024204bc123012d025609180948223047408845058b6214122c2c5ad0b0915a62d785688b3f16ac2cf45678b5e159a2b2c5af0ac9158e2d785628b3b16ac2ce459b8b56166a2c1c5ad0b05062e146818a8c570b2424888190cb5179e2f386208c47194416446198592197432d46178116016a30ac39b0631174e01d85d28c230db40d9460f9c2e186222dc5ad0b56116a306ce170c79146628c88e08c1307dc09645df8c9e177a303c3f1061917ee2ab853e8bf314fc2fac66f0bd31ac436345e78dae185c09745e5829e170600185c10c51178e01f81028bc30c342eec0030cd61b642db45d580c6019441d45d381f201c40018e250bb9174608b823b0185173e00e81cf0092092a291c5230a5a12c22e6c1dd0129172e1da844f095913ee2d484fa8b930ef404a45bf8b5a093429485648b7b09f42bf42b9896a0ae2224c41708ee0ebc256437789220ddc08540ef8236012c22480ee88bb000c31980dc86eb08fc209849106ea02fa22dc50f0ae10296052814c847b116c22e416b847a05aa2d0c36d00b1163635c85898d4a17922bec1d3075602122a8c3e3060114f62858e988a2b0cdc17f45098d4a183a283c50b096113f616d82d304c5128625c84b088af115c40b880b01b21f7222bc45710ba033446e448b85ee0de222ec5ad0b5615ca22dc4a1093210d222cc5d10c29115e06980cb10f9114e19b802c888712f41804439822e03ba210c6b70c5909ee08c827a881b1b442fa44098caa0b22125c1190495100e2fa86d10bc10fbe2e7869287ab1ba432443bb8d4a17e21d0c5cf023217e40614377869a1a6a1bac5f50da21a7a1b2c5cd0bc50d36374861084f7030c13d80ee8627150417cc63d05c31b6436142dd8b7e000a15ec99f136e0fa44e442bb897604fa15cc34705fd0a7617a8147828e04c2149c5d10bcd07ee0fd883f0be50a4625d8e5e84f7182436f85f284e7173435a42698d6e19d2125c0890bc2172c2fa80c2845f0bcc10dce230cd106ee0e983ab09f906a636f86dc83470f5c34786cc828f1874087c6990cc904162e885fa82070f1c078c0030d0e1ac42df40eb8dae1752052c62b1caa0c2a051c2151ca1020e0ed813503050206040827104da1faa040c7e704f6202202ac3b508b9005600b8013002a0204041811b00be00240038011014a043c051811f01d608bc17081bb01e21c943a780610206041403187470ea6174c1d781470eaa0d342018495093a105c21187570eba02cc0d4874b0eb209043a4851707de11043a8835306260ddc02a813b180d051e1d782e1023e115c20e84ad08fa11dc3b0875701661d2c12382410eba1d2429c82bb0e9a0b5473e40f18376046c02f82490486094410d826900c603c43d385a70a121b3a078c25104860924170822f0142051c148829303461e4c3c387bb081a145c07882730ece0b7416a82cd04950a4e20b837485230944121824905ba0b54166822f0f0a1e3c3d987ad081a145c078827304961d920a3c11f07ce02cc0d1878f0f021e5c206851707de0ebc2d384390882051c3c6847105f109a602f82510486092416e82d5059a08bc08d872b0e5a1cfc0508737081a145c07882730e4e092e0e3816f0355086e12181bb00be108415e829304360184059876f0eee105c204421b837610841498243057a094412482e105aa08bc08d87310e561cfc2d380a10e6e103428b80f104e61c9c10d84170e72122c1f7421b875e0a7407a873903521cea0ddc11b0496093c1228253037604140318269110a222c44e85a70436142444a426984a60914127824b05c208bc21280a704d20ebc07a82910572222445388a3114a169c206851708760432148c0b31122220c44788930876103428b83ee84d32284443888d0b4e086c28488968377094c122824f0496207440f882b0b4e086c2848e8681d7028c08780a5002e004c00a80810106046c02f8009000a001c00880eb01321c940308103020a018c3a38753013e1d240dd85a10b5a16bc44f88630eb906ee3a4874f075e047c13481bb0eaa0d342018495082e108c3ab875d016606a411c85170e961d641f782b10886) (q (ReplayFast.packedGroup 6 0x252e4a58123023a047c01e8925007225a44ae805892d30b7c16c82e305a21df24aec35300e92566000869292ab048c08f80588d271a4c0f5495391d2057c497495185be048c1718121005600b43238184929700fc4ac4913817e1034204410988da0a9c084491184fa1602481c75703d91bde1bd8074882f00f447d4403879202aa124c2490482055a200c33d062906c638380ad0ded06b60d682d703610ef6018802b082e0ef416d40c1847e104c0608403010d0ff6200849507f9240620b83f682170184151810a8487090c0eb8151030d238611f855a8dbf19c436f41a785d20f0a0d2c1a5034e0b4a46fc3c31c7a0bca46ec09f00b9236e1c8835685cb0c3c17282ff08aa110a468c3150632105c1a848cf872e0d5a465c3eb078502463538090917f05c43de87850d4e04fc0e088bf047923260ab82b1048208f2461c4bd027d22fe45f8245848a055a45fc02b0b9213f245dc32105e122e61e9887e916f108c20f8442916715cc453c5770a1a1612452c4f1114713dc450c1d902710b9617284770886105416d489f897a19ac1ac82ff083a11c422683af05b5227618a8319089311bc22447ab8f5616020bec1fd02fa04fa44dc1711129225e0e18158912b04f4143813e912715342a984190ad1135612884d503111ab62ab86ad0999224619082f2911f05e40aa4449882e1122446c36b06660b6a445c47f090213da140c1db05020b4a444c92f11d2221e091812102e200aa43fc87f05e9221634583c291071a2c440c03d000521fe71e83c490fb0fac724474782be052c3a386208f7319a4711881c8f63048c090802a8f4f0c8426583090d5b19c435647a1800a16da3c7c0bb061a17c4339478188ee0b6a351c58f0a95172e27984f70d4605522d8c2150f4d16be2a38750891f1224246848f05361e3a2c5c2510b1508c614a823103e915fe0d4857e8b5b059426687b9029916ae09c85258b06146639f8584895b109c2b444a78a4a12c224cc0c7068a00b20eec05d00b2077404b445b86de0d5a110c22102ad08f611e8780889308f42e542e5847a112205ac23d016903d611e80f485b708f425642d3847a0b9215ec36d1b2108f64e089cd1c9a0dec24c823d094e116c2d883f7136e0b4c28685ad0b56267c4c482bd138a0c34724866f08521e8416d451781f2086442342db8b5e16b431f8e3b03d60f0c28b851885a727342d685ab05b60b4c3d8402f8f7a05c4029802e90df10a4432c37b06b5218e1ae886186f60d5a42fc0cd1011217601a85c2907338dc0f54147801e051c179483586da0ae2417c15b027d1f1e23682a7152914ee153857a8a7314e429d88c48e3f1f4c056871e8e2f1f1c0578716901b203443780cb11a11f063e0883501a620ba418c08b005920ae0b2814a904f0fc410e80a4904b08540f448238e9e1a7a40fc8db0196205240ec00f05e117f62fe863690370f4c17948198c7e07a23d4ce1b0f51205e01e806e901703dc0da807a8fd70db41ab44d78056135c01647e78356015a3f1c50f07f513f60b88030847b26cc27e823c8fbf003c17a47dd82c2052a3dec17102791eee71d83c48f73396435747b787da17ea3b9c15b0ee51ed61ae82f08f671adc186445b85b60b4c131845a8f63098c2b845b18b6216ac1c784f08e3b1c7433147af8076170a3aec689021e0f4c3d7875d05e51ebe1e983c08f5b0f9405547ab835218ca3d4c00f025d014601a80508f4f17040a647a5800a170a3d0c2550ae51e7e20680c287430e84164479d813201623cdc27d08961b8c2bf428d851a06ba3ccc1d90a091e5e2ee83088f2b155429f469d836a1a723c9c3e906191e460b9876502ae04fc12082b104511e3e2c081a903e91e3610481568f17085c0a64789843a05323c3c09700b51b1e0cd86c68f0b05c40aa4783843207b23c0c28703aa0b923bfc5770ae211443a9477d92262444172477b83823a02290c3d30a411de610b81e88eef0edc09c477583be14123b9c1ef027d1dc610b876f829a1d0e0ad87428edb060409f476b8bd2189a3a1c743027d1da659a832313b11cd61f687348ecf0fa4185476582e6055211ac2350af51d8e25e82c303c6077c09e476188520f122e6c3b90b991d7e1e1875d86360f9c18b475b87ce0c323acc34704cd134e0e1815509a613d23abc63f05b90e2e1c5872c8eab15dc2b782850b091d4e14585848ea3091c2b2474b8e9601623a7c7270c3908b619b8316845708b4166822a8e9b097c716474b851a06aa3a4c16502991d1e714869e8e8b16d4178474383de07a23a0c5870a811cfe2868e988e7b086436b473787920f1239ac21d01751cce19b83008e5b0cc418a472b866a0c5234fc15f0d3d1ca618d83068e4f001c2e14725843a053a391c86901751c7671d83c68e3702ec38ac37b01ee01ea389c6650d911ba60dc814e8dcf0cd418b46df8d120f0c2e182e906151b7621483c68db712d425846d9801e001c4ff46d783ee07a2368c31b07920c02263c53f098e0532322c31b0c8a0c02367c32106151b36195830a8d8f056c09e46c58412056c0ab46c385fe0c0c18d83c90d7b0c2c35bce4507851ad600485c28d63170c32081e88c8b0f241e1432f848608a20ffc1ff02de0aea134c64504d20cba355c20102811aa62c984f08d4f06fc0b6815486e70dcc18146a586460c2a351c3b103c6) (ReplayFast.packedGroup 6 0xb240748589077615f407c80be8203074c080416b83a6104c11f827d02d6040608080fd122507461dd80be82d709f422583ab03a6104c11f862b01f60dd2067c11b019604843d1811f1006048c386811d10aa12a416f811305b2128c0e880cf047608cc11b8899117a22d426d825d11ae115c1d5846d02d616142b2858b103e14dc466844b08221f1a0b5c1210f46047c401811d10aa044c288852b0a52235440f8445081e1eaa08dc0cb023a215408f82d90956128c17185a90b4a239446b881f0a3204e2067c0cb04da074406781210f46047c40181230e1a047442a811305b2128c16481f5077606a40b588990036174446a811b0b0a207c22585bc82d7032c13681d1019e048c38684db02d60eac46b426d823a215408f82a7053e115c12e88bc83a3047c0658803023a215416c84a304ea09f445a84eb103d05ae09087a3023e200c091870d023a21542548113059207d41dd81a902d623342c5811b11aa111420786230c5505ae1dd841105dd046e2888527103e112c2c040cf82461c340e881d31132136c46b40cb82460474089811f0bfa046c065826f0e12033c242848d0912103c2058411082621cc43a886710f205ac12c845704da0a6430c81d103a620a41d08876853312a408e823b046e20a4421852b0b1509b625482df023a1bc43728e6d0a6e1594288852704d90966254849b05be0b442a181b38ace2a2c2b2416b823a047c14a829b1092097422b40cf823a046c06581230e1209bc2fe8113023e033c414801b03a208ec14c8457057e21dc2d483ab04b20a54424825d10f21314125823b03a2006c08e811f05b20b8c02080490f82030c0d985f7024a10840b542598476096215fc123023a1c2408984ab05c61414274840310e201e441d83a70baa0a5c4718364853317f411d8123023a032c384826f0226168c14d8258819f047408d80cb02461c242fe8113023e0b642518299019e0afc119823f046e212443c884309b621dc1d5825d08ae137429b854710ea119c73686ef0cf21c84275c5290b09137608e80cb02461c2413784a905be16fc2b387510e4221ec26085110b021b8413981ba84bb12a424d82df05a215142b38a8b0ea1033e12e80ce844f0b7c168822688130b8c16881c8880712ac17184eb0a09033e08d80cb0532048c08e87090226047c16c84ab09460b8c06781cd03a620ec43b8505074213b4275886710e2115c45983a908d2160c2bd87210ce909b62c0887a819f046c065811d04da210c2fe81230e12044c14c826f0812103416482ef0a12186434a86e5019e0b6425184030b0a14442988873088a03ba136c1130236032c14c826f081210342fe826d018503be06180ef07b2004c3a244038236032c08e87210b7a21ea1d0c4ab05c6137409c42ef803a030a14cc11d0b52169c43b84db10f109b608e811b01960b6425584a305c609b42d485a510ee16ac43d426d8236047406585fd02461c2406780130006199c00e8867002207bc13784a90226047c25584a305921424077880d043e21cc17782f7132e0d4439f83e4843f047c09084028237047c16c84a30242046c40a8585043e14a429380aa84b3006c0e883a0843f047c08d8815023a1f5414c85fd09560b8c409821f027220442bc826d04d609643f487f30cfe1f9426289848cff0b641718e968af3047c09186fd0756074c11f85a70226186435d84f88abb229c2c1421f89460b642c185850a1a15dc0e7c49b05a214f4545411b823a047c3ea829902461bf42fe84ab0af209c410f8813139615cc08d84c10aba073c0e681d30fd21fbc40884eb0ee915762bc8573082608fc2d2811f02461bf408e87d50936044c16886190daa19fc35d855d0a6e167c39d8e67102213a4407846b00c60e0208dc23f1396169408f81230dfa044c25582e3027220440e983ab0c32399c37285790236155c4e387f98a1e15d2311c0fd017d087e2bc821f07ab15cc4e5421f8af212a424d82df05a2087c2cd85650a1a15d210fc2710b4a047408f87d50532048c37e85fd022612ac17185370a8a1fe40568233128e163c282881103a6097c31183d5043d2166091811d0e02074c42b4807823a047c42c80cd100d1cbe08e811f10bd1c6608e811f02421c64066872e8e77048c08f86fd03760e9c40884e9101d1c86065844b10f517f608e811f02421cec06587208b8b169c11f84130bfa157226dc4ab05c6136c09c4365810e0d942e2485f90be216a54fc36d0fd60d6446d80b505fd2a6e17686610cc6385c71d830910de0f123f3c2e305b2047c09187e691bf0c5418c831b07ce237a54acc0f01f22c8a547c1a1025d046623783f8822b046408a83eb016d2a362ff80de95171cfc2cd447b88f60442126c24d0a5615a21efc03b00050f6e1ed83df05b52a0601f800294fb0c5c1d7831894f717fc07149ff86b20eb41ad49c981a607aa4dbc3330601105e251849b086a27041a9811f0246016420b47bb86121eec33749559ca61a0a4a5c30d1c8a0f0220bc41713820dec4a584291c920fac4db4417939227041a988db12aa105a4e4c9c106a625544e449cd8b1e13c24e4c03912192706091811d00ea27024e2c123024200b24e0c03d124d26de01c88fc93670fb471c44178072105a45cc0011171267e1f582151c712626091811d00e925a6091811d072201d24aec31b0059)))) (q (q (ReplayFast.packedGroup 6 0xb6425185830a1a018c29784b080c7047c090852301550076065806101b2047c08e80d30242126c16c84a305a2117c23187d308ae00742cf859d0a9212c42ba85850a5a14bc055401d823e032c03080d301b2047416c84a3003a09c413587db0f8a161429784a6803b018406580d901a6047408f846308ae11843e784ef0f860a5c090871108be1f4c12c87d9047e121409186f900361f5c1d581d30b5212a408984ab1cce0b2426084c307761f2c187834f0022030a00dc0cb00c2034c06c811d023e12ac17185050036118c230845709d21f3a00dc0cb00c20364069806500c6047408f84ab05c6141409c80e90fb609c421e85a502461be4090871109520b7c089867909221b8c08285810a22006c3e5801d00f21f6426d8565006623e42c7857280f30474090811f0e2208fc061401b80ca047408f81230df20484388807907421f643df823f0036030a032c11d0242047c388841108261f2c03c87d880c7018408e80cb01b2034c08f84ab05c6141409c80e90fb609c42d281230df204843888113090e0e9c1d487cf0f96021c276807908ae1f0c3ec829b039a08fc11a40618196048c08e8113023e0b6425584a305c61c6403087c90e0203040318807047e019424383ab074e215c4278505010e13b42d58457106e1cbc15281cd04fa08d2032c11d00c2032c38c811f0f92018c4038413018210fc089806508ae118c33c82d9094615743cd872e80cb0304065871900c6201c209811d023e01843e4843f022602242488105052619e4369823f02461c0425582e301a2213c06781390806130407488370abe1cbc0e680650a260bbc0428851015a212a067c11d00c20304065871900c6201c209811f0f9210fc08980890cf21ae406740d18182032c38c8063100e104c08e811f00c21f2421f8113011219e435c8087019f215c42c84f88113032c0318807023a047c03087c9087e1c6422f842d08c2214c427808710ae022406780ef1396163c06840ef823a0c3c1c7884b098626a2068c4a909360fda067c413023a126c16c84a305a2167c2ce85370a9215d425885850a2214b447081a310a10226030811d0196118442780870982018408e88570196047c3e4843f02461c0407481bb0e5e1acc0d485bc810f12ac17184e90a09018e060811d00c2032c08f80870112018c22f846310a6096422b40c1823a018408f82d90956128c17185a90b46169442b845710b604e40e7858481130474030811f0f92032c38c84a905be103c205841110a2214c425825908ae01e442c80ad0112159c2b4824d0a8e149c41e88450e5e09dc11b82a10c9d022603c8859023a215c04381230e02130426f8821003602242c486b909f502b608e81230e02047c3e484ab09460104025848b109901e625582e300f1021e08e81230e0212ac17183ab0752215c425807989b204e2031c0cb023a047c03087c9087e044c33c863309221b8c734868f020a032c08e811f00c21f24068843f0e320b6425180630a2216142de872e80c704740918701023e1f2416c84a31222216c2c285270a52214441e823704ea0bbc07740618246047c06580cd0df6018c40283ab03a6047403084570b460304232871909520b7c08982d9094615ec37686ef04e613ec26080810b061cbc21e86790826201c03c856881030b6425188b280f3144437581a90dde044c08f843d0b0219e413b840f0fe214ac3ff406380c212ac171813901d20f52030c123023e032c06686fb023a12ac1718063100a141420184e90fda01e4030892680c7030408f80cb019a1c64254849b05be0b440318081010e201c12e87f5015a251c2c781b2810f048c08f80cd0df61fb403083ab03a616a406b84650e32044c20980ff0cf218b424886390d720d3414981bd09f6042c04384c5015a053400985c08103032c066849b05a20202031c0c10196033424d82d100c602062cf8537019e201c07f80cb0e32104c11f8123023e033437d83ab03a616a4060846502260b6425182e30b8a18ac33c84c50da61f842ad85110b0a1cbc04082771d2e1fc2067c11f019a1c6412e87f5015a24fa031c123023e033437d83ab0b52119438c811309de1ff403180ff019e201c12e82590fea2004056840b06ed033e20980ce81ff047c16c84a3087a10ec40487ff01cf148c2c240cf8246047c37d83ab03a616a42548113095619e431684910d7219ec14984fb0706021c26084c3060a00441a787fa8183048c08f80cb019a1bec06b8719023a0b0415380ff01f60a8c14f84570fda1fd4201825d100a201c1d580c10036004c2e187e10c5205440a4840912fe163c11340cb823a047c065885501ce235c06782a70546115c20188b0819f047c0658803023a215425582e301ce235c282813901d2207c13e844b02421e8c06788d9082608fc08d81230e1a044c0b5845708da15ec37786f10cf218641d381cd11a613b4458416b89560b8c28281230e1a047442a8113080613a445888d3039a11ac1d3862a820311b429d40e985b2128c29240e78242032c3d180cf11b2104c11f811b023e200c091870d023a215408982d909460b8c0e983ab02d6207c2c2810101d209d413c80e7116a22ac125801b1d2e2262080c1210f46048c386811d10aa047c15380ff01f60a8c14f8457018222c445e81cf0022006c121889881d304041d581d30c56) (q (ReplayFast.packedGroup 6 0x38a432581310a3e057c4f04147828e09c4597429d96460b9c25f84af12a209f41b283e7074e118c34083c316e506ae0d583a908b509de13b8b2c8107003c0f7815b053a020a232c0f303b907960ef81e500b5020e04181e100b510461ad835708de195a1dcc38d04850a1e19e8030811b023414381aa851310440b54057823e048c02b40e181ca038204bc289050e0ee416b8289050e025c02b441184ba2da45ae8485001e104204fc09b013e121c16b828704fe017402b846506d20dbc219809705b612261a483d4890f0924103441188222dca242cb1f03de2bcc58b8b051196097c41c447b826211b63078308881312bc204429d86ba0a72233ce370785119625783590aea0dbc3a94463801e07bc7148e2302661f7c0cd835d11b905ae12e816a88c30c8c3a2445f86b20d5c214837b078e39141834223844607040ac445b83561e1a1dcc05d0772015a22cc2a905a5090e1b48242865f0564197815488af05e40ab444584c639f4222444d84be07aa224c35b13fe1e02222c2ab02b110f60e08159056a13da1f2c58f0add0dde12f875703d5073e18781cf061e139c1d884ed0a09076609888190c35073e0ec84e68213042422c86d482d705ac21e81cf16ca24941b28b74839f2e1459182e7097e2da400781cf0d02388c22281f7167d0ce60fb83a0839f0b9c1e283c308520f9c1ac831706ee0dbc19c83e5039d111600787df05e60d7418d835906ae10a41c783850eba187435f81310a3e056c2aa81550f32139a21ecb7316462da45ae800f082308d457f41a983520f12204c58f0a99100e30e8641074304c40ad878d03d106f61ad89ff074206f21eac17900610f0621483bb8b1e06f2150c2a1164d0ea61d9805a874f2e2c1e98b74874311f41d1416b82d62e0a1c3c44d08aa0d621bbc27d11be0c5c53e838d06720b6c1b7835901ea0772188c161054905ae0b58b68854b08740a6821f8ed617ea0b5c2a502d60a9c1c7835b06ae087c44e42a796be0f4c5ad416b854a2c8c0b582e7054e0f9c188837707070e3c18c437796b60fb457c437583ee1de2188c34d12562d841c7845b06b60c4425f833909a20b6c23984f0854f0dd4153837716b624941b2437786ee0f0c3408e230fbe0d741ab838f15f10dde00783c30d061a2c70a8003032a1c92153cb6116f20e3c1ad835708520d7415383c086eb24845958365871e0d461ad889d06ad0a96591816b054a097612e8b72869b0e1c1b48356865b10a472442ef8ce20b9634482c1861a0afe1bd82b38dba0d6a152cb73054a2da2153c6811c461f7a152cb8707d20a8c1ae87df0cc2198c70b8e3b061a21bc1e042a386b20d5c214837b12950a861e98b1e853f1f7414dc18d025d0a660b0800f052e06340ca87a8852f05843ee86290c42170c7148191025d0a4e714863b1c4d09f619e831684f307dc412416b82d62da213bc00f053a09c60af89de82d705ac5bb8b1f1676003c586826d807e097c3ab8e26839f048408f80aa837712bc27884cf0a9905ae0b58b890b1e06f421481bb039e09761e98b84839f073c1e286810d16388c32187df06ba0d5c1c78b5f1612096612f8e26839f003c5a18b37071e0d5c1ad835d08521f7c45c85b482d72e242c78b2d037a10a40b583d316862c9c589800f007e097c2e181030c820f9c0f6820901cd05ae2c781bd08522c8c007816b078a0f9c341868b01ce38540018209039d093601f8796837b12bc0de835884870dbc16d423b886e006a11ac3eb02d508c6224835a844f00fc58641cf832a053a0dec36f0ea906ee17381bb098212fa0ddcb1b16422c9c1c783d306ae0d6c200835d0852275c1e288b9001203c20d4c429035106ce1f58a81110906a61ae835883470d7418d874482d70f0c34186811c2e388c17a88630619020620780808123024444388be82a312f4172414984d608c208dc3311119044e44f8356821710442e7406183a6018207fc00b151d03be01a87a081d312e42a840e78a1e39ba069c50f0d450346159847a819f094c25640cb883216ba060c4bd05fd02b61ae83568113002419682f2810b0c8440e4061875602142c68060810f0fc4185408181860f6403cc68f0be501961f486c280c70e5c1ad406183a613e200dc01b12c500760c0813c803712a416f8123023a044c08f82d909460484065806101b2034c38886f900361f5c2d481d307560074031845701020a6c2c1857b0fb61bac3768ab5087a09c40d482730c5a160427d84130a2213042b487d880c7007408f80cb00c20364091811d01a61be400d87d7075616a408982d90946019403181bb0d72022433c40638196018406c80d300c6007408f811d00361f5c03c858f139501e62608065023e047409087110952126c16f82d909460b442cd85670fb208fc26187cb00f2021c044c43d08761f6c07387d0810f019408f8123023a1be41d585a902421c44089879f0c6d01e608f8123023a1be41d585a90952044c16c84ab094600441a884a10b0a1f6c21e82710afe18ca031c2d90946018c2c283d509460b642c2849b05a2167c3fc859c80cb047c08e81210e22102c20987d304b21f62031c01d023e032c03080d90246047406986f900361f5c1d581d30b52048438881130a22018c3ed843d04e216043718679081e102c20987d10fa61f6429582590f8a115c11b848e80c7) (ReplayFast.packedGroup 6 0xd6c18d831f08520cb407c80bb016e037c07180bd046609bc061827b0be6112c41f81f9148e354427e82151a150cb625b8c66860f0f4c6fe41a787d6018425d84b7034e0dec1ad842911060f1a0d3c23507a60fac24385e110fa19a401d84291c4631ac1ac83210f6902661f586730d16069c183406180c20cb45d04061865a0f3c007809906b210a41828061172a00ec001868b099e0f1226bc58f09e50f3e19684b3001e02641ab837b060a01841e7803b0b6e385c184832117dd0f3e1828061001e12cc196809906ae0dec5c9832109ae0c22196c09906ae0dec1968358813302641828061079e2e841f5830500c202641e7835d0082136c01d80f919960f4c36f823508b60f0c54d86bf00120dec3418685063e0d6c43485ff085202dc05d80e301be08cc13780c304f617cc225883f03f314840f381f889b70c140308099079e303a26cc21502990f3e1e7800f06ba2e5401d80030cce1f7c267c3d317ed0f3e00783eb007a130a18ec86f02050bc62ed8869099d026604c832109660c1403082f117de003c190831d06460c7c11a83cf07d613444af896109ae121c1bd837f06b618dc214840d078e040c341806710d202dc05d82330185135e440867289a300ec261c00308db19cc34582c085e312cc236809985e20264182806109863252183c2bf060d133e038869d01750bc604c830500c2017c26182f10002133c1f5827708ea19b42148e7106b60dec54a878f00e2082410a81b502b23222267c30500c202642618ba0891b085c05242f1860a018404c836906ba123417844c386d20d74007881d091b1d14330803b1c2e09dc185830907d20dec5cd848d17390266259830500c20264664447587d6391c13b409986ba0264190800f09860dec5f783eb08ea1782261c35b08522fbc1f5810308eb00ec6344099801e20743a286610076385c13b8b9680c301640418099098612cc030847506b6133c24784d6899f0d7440e86611c2e09dc5fa447589660d741bd847509ae133a23ac37b06ba133c1ca831b10622714063824280c312cc1b48041072e0a241ad847509b20d7440e86611c2e09dc3318e3b0ca2175c1ad8429001e0f1c1f489e509a2059c03044d98966135e1918321148513462598bf3091a195a261c099001e01641ae8083011a11bc26184d1094e135c40e86611c2e09dc5fe44d78646293a268c4c306ba0dec5268323099f1ee418444c3801e0d741cb84d3094e130c191881d0cc2385c13b8bf689870e5c253835b0852280c50a89e9133e097c4f944a787a60b9204cc05906ba020c04c84a70966130c267800913f5133e17886611c2e09dc5d044c386460c844fc44bf9c2e1d9a253c289199111ee0ad802a88db0c846614289872e130c1ad409980b20d7404689fb0646002417886611c2e09dc184847b06f60b9202cc08306ae0e5c24f84a70972360c25984bf001e01640078357072e0dec51d8323061219a40758e291bd6059c144405986ae0dec045861700b2066c04c883100560c6c0ad846d025d12fe1ab83971991129e24f808306ae0e5c04684a7097e32ec2678df506ae0e5c1bd8d4903ee13446f544cf86ae0e5c25a8d82894f0d5c1bd84a7001e12fc19183090ce60d5c1cb8a8118c512fe1ab83971499129e1ab83971979127e0418357072e0dec1ac842910fa2fd2242ca1f096a291223dc3d317490a2601084850d41020e5ae8b73010612e45a7808316460a241ae84a709662dea06ac6831c7221a406a80ba85130d641ab842906f621f457f4083811a0a245bb808316762c7c4ee81f7096a1fac0038b7106f6059c195847a85130a2404684bf099e127c1b68b4e893f0d641ab842906f6127c43e8b0315fa27540fb84d182ce0cac003847a898b0bf418d845e893f12d4262446586b20d5c2388437093e1192267cb35055e2bd225fc4d11631129e19080850cc2385c13b8afe81eb023c3ce84d8811b023407a808b08de130c26b835b0242031c25340f581160d641ab80590712026407a84d7093212fa046c08d12460a245a387eb06da12b4012835909b211c416d843116c50236046836d05122d3a046c35906ae10a41bd84cf011a009604c809d0b42009417e408d86b210a41ab837b099e12b426c808c895b0f7425644d9811e0ebc016408d86ae0d64238842906f6133c3f382db01ea0f8402ec5a100ba023405544d1855e2bca267c0830512131643e8af689870d4c247408381062d2a256c34505f9129e1ca82428377163c0dd421b86460f4c10d449186460c2223ac47508e601ec45084f0891f022c15b847500e91236259848b8b1e228c4e6448787d60c32242c19b00fa016a237c36d097d0cb61f5832c88c71fac25f445b87d6255446543a987a608d21d3c5b501110ade0458e1f00ea0adc08842e586b60d5c214835d10fd0abe1f587eb06da0dec196835885470fac151429d81e2232a10dc2f3043609de1f5830a84e3385c17241e5892612741fc41ab87f2046423b835a82d70b4c15784a907f1020e0b582890356020a0e7c40102f205540ab80cb039d06ae17384bf0356026c19e83d48357025c243406180420184265408382d6020c144414784860b6c1c2835681072da412e829d1646003c17384bf03de025c13b835d06b20d5c0d581e508520e3c041814706362cb4273855504e21a041e28b7284e3))) (q (ReplayFast.packedGroup 6 0x10a471181f38f6a0d62087c1df027102b632f800306ba1a2c3b0835880bb009402e800f001602b40878641013e29da087ca8904b22bb2056c4b915750176012805d013e02b4259810e815b017404f8025015a043e5fb8b9514ee07dc12f81a10d2502b608784b9172a2fbc5e387af11762bfc1ae8357072e2fd2046c39701590176012861d00ba12cc25a808d034200e4099805903ee2fda046caed15760ea453b405d8c821874046803901fe01640ad8bef00ba2e5412f81ed0412055c5d8408d804a2a2401f805914ed018601f805880bb0a5c0b0829a80b30fac261404187a62242012c041097a017465d805d008212f425c84b500b2017c04687eb00c20db41ac84710fce001c012843105b612b451d41b784f238cc138408d80ba351c02084b9097a12d402c805d007a170c3208c6104be07ac6f781f719750106020805d1b010166182846f00b10106020805d1a8d0106020808d00ba06dc0048ded16e628ec1cb8168836f12dc02e8de90642020c6304169891e0d6a041c03f1502020a08bc30910c622ea07ac3f104321e3a020c08d00ba05a40fc8001001209ec12f8be901f228ec07a82bf0c0a190c06e81eb04ea07cc02e8be901ea097c02e804101f20afc2ef86050c86038c06e81ed085210fc08b8439042608541ad8e6906f601c40da81b70f0a25e40fa42bf896e19cc6f68de91be60c84184808706f6122c6f8427b80ba318207ac36901ea0d5a0fcc08d096e017401e88810b76199c2ff8c6104be07e41ae83590852038c07c8be883f322ec6f4416983f201746f7408d83f20c140b4805906ba023402e827b19760afc3208e2704be318215fc00f021e170c40e803f064627ba13dccbf147e003c1918745007e31920b4c1f900ba37bc0b4827a856706e40514169801e07dc0b4861d0c8204cc0c78e2685130fc405d41f9897607e413dc05d197507e625d830503f2016413d835d00ba360400780850cce2a04630427b896601746f441f98976017465d84b300ba37a46c0800f110201b20b4c03d0b8503ce1f8851681430c8401d83df01071d14339835d10c20c22036c3210ce6199c1848863010901861b6808280bb017403084bd02d10186030805d097a2f1c030805d097a0c1404f8641187a09ec693405d860a017403687eb06da0d6424f847100be0e8c041c3af07660bf405085a080db05a402ec06d00c20c1402e808300b20e5c1b6828906b610a45e384750656287202ec1f90fd60dec1b68359085239241f483e707260abc3f3805f069a009421882db07ba0bf421180d317f100961b6835908ca10dc012838701e601720fcc2b303f10af6177862885670184693809f0c82018418282a3987a09ee6ca825f0f0607b46c981ab8412039c2048419035509c60b084d8813f0fac338868901330afc243406d80c202640368061060a020c02c836d04f61444046846f1b1e01841cb809f06b610a413883eb078e1a2c32182a31a4e097c4cf42a3980e09e4614427b80da0c1402c836d00c2362425982bc813f01841cb835b09a610a45d48c850db20fac2f18c1680db01840368099896e12f46c4406d8132018404f84b500da2f1a138c4b503f301845e341a78c7a09c4320406d80da12d40b4c0611b1d01b625a80611a4e0fac25a806102d2069c07c806d042a07e2036c0f907d612d40308c8500da1cf410c826f8e4618f20d3cc1700d2301a0b4c3eb00c2050c0b480f900da08640fc406d81f200ec1f5806d06b610a41e386850bfe097c0714169896a30f206fce5b0e6901a61f58279042a18f470b88691c2a121c05d8069029d027e04c851108c611bc1bd8359085221f45f7406d86f603e41f5803b096a1444030806d19b634b41788683078e0f04697406d80be0e4c435834d06f603e41f5803b096a1444030830501be027c4b98ce9190a1b6467583bb08520d4c21883c708be0b6c341831b018e176c016807d00d9027e07c803b096a144402f82f10c7a1a0c1e3842902d226546d08ca107fa027c0fb884082d312d428883bb04b2328a06fc0f90076040c2db842905e233ac1dd8ce88133018404c84b7097612f46c6409980c202641e4816901be0fac15788cb193e36346958c410d06134407c8869000e02ec0d38a2084bb03e4178409980c205a406f83eb055e026464f8d2b1882134407c80071442069c0fcc0bb0bda21a433786830581069e104821508ae339a0b4c061096612e46c440df979612d45f840999b1a11bc26240618132037c0b4835706ba0c8403081a7039b12ec5fb41a787a62a6a0b4c0df06420264030837b061219a43378e231c7612ec5fb83d303520bb206fc09900c212dc5f7409987d6037c19082770cde38ec15980df064209dc3378e3b01320fac03084bb07860f4c70284bb072e097206fc09907d6018425d84b702d2000400486df0d92069c1ad835706d2037c25b88a50b0e11cc32b858f039a123c52141cd97022cf410c8540834f0dec183845a82d3018425b84bb060e08d206fca45091e2df204cc1a7001200041f58061024a010404c85df0be2037c190827708ea19bc2148e3b06b60f0c1bd83d3079607e407c878f016e01c40368233039a030c12585f7075610843d3814502d107e625d8c7281bf0fac0d380010dbe1afc04c86050be2002403084bb096e049402083070546116c1ae837b1536) (q (ReplayFast.packedGroup 6 0xb9c1618c7081cb12ec25b80e4822302f4004800d000212ec0128dbf1592289c1e9811116ba0fcc0b44111804a12ec6df84b71b7234cc19d8dc11892017c07c825f05ea10a40de8dc2817b02f40cf8111058e0a645408b10853302f41e68111817a12ec25b83d301cb0c7470240bd804a12ec6df83d305363122041c1110106003c659800f07a102b61b28c108107044405680bd0106112c1e982c71502302a041c111015a02f45b48d3d05320b1c30f8e590c86020c0fb8279026207a43628cfa8107020c13880e519f50a661e9808301ca0a6467d40e581a2375a05ec19f05ce084c5c140ad822202b405e844b07a60f3205ec3cd007a315407c83d318aa020c14c85b710d216ec2ff85c3079234f467d825f0806117407181ef01ca0efc05580bd016d02b608880ad07a30b9c1098cc8815b04441e6811107a20f4c17382131aae02b42598e04815b37ec05682991a210f46173821318e1044601283ef07a204440128da6822304440128b5d05ca0fce1cb8dbc822300941e98b5d195236fc25980251b720a6467781111b790f461e8802507df003c65443d1804a369c0128c490076170c32080251a66097c05681ed042a33ba1e7c62902990c9e1928326879b220416342ed87ce10a418b835906360d7417641bd877606f21dcc61507360fd415b4147864e10cc2188146839f073c13e40278736070c34d8077004e0c521d2c60101c50e061cd8e1e86770fb410c87130bf50c9e1ad83b906b10c961f9833b062d0b0e25b838f06ca0b3418a82d105c625a416181c709e90bd630583c4835306a417a431d871e0d941ad835706320c54171849b0952195c16189cd07f5067e4b4819e859b0e3c1b284ab110e2342163c68b0cce0b163af82f2856706a43ef40d18c2a070c44b839b01a201ea139c25f056508c60dc8e50815b03e412f803f015a16dc2dd8231077e29ea118c03b063a0972088c1c3072e172c21e807b09020442109c38f06ca0d5c25184ab0fce0de2106c3f3062d067e46d8391062a08c418c406991160442012c069004a34f20cec2470ad102662c784af0aee15bc142858504c639f424e82cd0ad21022034c025013201a408acd75097a32ca034c439004a37240128c5507d609cc12f8e270c7a385c434811519f608547288069090e02ec5b481b50e2904560128c5507d609cc12f8e270c821a241e3842d11960f341e8863d10d2045470b826d000e067405d80b901f2067c243830b064a0e0433e867b081a18b416280c2833f389c31e886907d602e405e8e1703ee009404c82f1033e2da418581c3063612144188ad4833f389c31e886907d602ec07b8e17004a2da4243837b00f506761048213041a055c0ad81f707d6097c713863d0c8218ec70b88690d1238a4325811511960f1c30483d1079a10b40cf819d090e0c2c1d2843f0c5509ce012809918aa020c12f827308c6085471a827084e7009404c8083079e31546eb825f07d609cc5b48897038608240f6863d1c2e21a438d848684e7097c1f580f908be026412f8209043208340ac8157036a056c1398643058e07aa139c3eb0ce6121c18583a506fe0c9c13942c784be00fc2e383df02560662139c3eb0d161abc46583c708760f6434883ef0d1e09cc36986330ab60b1c27c84c888c733f425c8ce088bf09bc0f6443f8b4a169c28e43cf931a12e44d74099879e10fc04c8be8889732cc25d8dd8887f10fc1908025089609ec6e4444b889612ec0128dd888970f3c0128cb2887f0f3c01283b2879f0f3c0128dc8879f0f3c21cc02517b90f3e007802508720f3c1368c5488730c841b48421807e31521e7c02501050f061908276839b07345d04099804a026465943a987522fba1d9cdd3096e32ca1d4c4b317ed0da62ee82768133009425b84bb1ba6376419083d303562f72041cdd30966376202ec039007e29fa012c05d004a020c01c8adc8107017404c8083097a3602041c05d010632ea04cc05d004a02640068adc8133020c02e80991bd212dc65d428981f20a2204cc00301310d4e01d8a84822f17e40434099864219cc33381168107026404181f706a60bc600582f086a701740128adc85e300e40d08e188107017404182ef9b0212e46f7408380ba003c041803900060bc40368de88107003c02e802505de0c840418a84865b11fc088430786f61d6a178c4b31bdd0bbe57084b315b502666a3805d813201745df42c18b1e15da14bc16101fd026614b805d0132325425e8d2681330fac1608039001616dc0018e170d160262160c05d004a2ab215fc1610bce1f7214bc05d177e01740128297096e12cc15f800d0752356215fcab114fe2a4c1e982a3801e06ca14bc05d004a0afc1518aab052e2ac215fc05d004a12ec1518aab152629fc190800f01050a8e0068d4d064209dc3398003006e30c213ac3d3119507d601b800281430c840fa405d80ba12f40508bc700ba028425e8305013e19041518d8e8143017425d84b704ea00e4006805917ea2fbc5ca8bf70142129c1cb8afe84eb017425e84bb096e009413a8ae5052e2bb20d5c2771c8a232a02ec05d17420174182809f0c8233246678c0f04be1e0c0f681ab19990a6e01f80ac852f0c8413dc3eb07a61adc13b4275804a29bc53a8a7906420f4c54d835d06b20d5c214837b0f7507e601585c9006107d613b84750cd2) (ReplayFast.packedGroup 6 0x20c63c83ef18b5022605680270112127c1438217031e0a845ef819f077d0a860c78083063212c412f82a108c9063e0078083173a03b45cc82a1031e1a62143c027093e0fcc5f140ad804e022424f8083050e1144056802707da022404184b1091e32e42868484891f08541e6819f164a097c1184485996a0f4c240c4670e9902b604480ac88a3050c66883ef196d0a1e1438b9e84bb0fb41e984670e79068e1f6821905ba040c2f6863f017603643c1402788a2068c12e8027001e097c150848104320fb422584851a02067c5994485810612140cf80ed166112160768cfc890309740d1825f05421144013849f010634640768d1c8543003c24740278872003c041803f04be0a8410c83ed0f06112c32087270902009c1e6819f1719009e51b8de3004e2dba240c08309020f34258819f0a1a2e2a240c083090203440768dde890303b45b542a18872127c1508e13010612c42868e10877303b46f242a1893e020c1e68de501da379a12ec1a308a2022424f808304ba323412f83ed0f061904647868901da0f0c1e98c8a84bb022424f80830772022424f8083007e097c668821907da1e0c71c863d0c8210a434483c307a6120466980830962067c1ad850d05420dec12e4481997203b465a43b9879a034412f8cb707722c720d1c4510112127c04181a3180a30942408c2301da309a240c00f07a6121439e41a3811202b40d18439010611fe63b80ed18f5068e21c80830962068c62c850d18b9068e00781a288c71d5c3c144518112114418c8bb301120c640418c0109622e8c286843917f90c661c7828706b60d5c214835d063111465d58089010612c45cf84650873003c1e9829b058d0efe5ff8b01037b097c23f4089837a0efc166819f093e022410a843904be39440dc8b828873020c63c8c7b08ba196c231408988a2097c0448d17165e0ee610c83ed0f0603e4137408984be00fc04183f508721344345866701120fb43c183c30c820f4c35a8a550cb62962044c0831c260ee4701865b01120f4c7084451810631e46108c7b0872196c634843f18ed0b3624f808305ce0fbc3c882cc877f0efc0de83f38286020c258819f093e0fcc12f845117fe2c0423fc217046111461b2838f05a20b8c4a3835b038e15b427b43bf837a127c04183bf07de2eca1dfc08307ea0b9c3c882cd172e30044f384d10cb600242408bfc8773295c1fa8d16837b2f7424f8083037a08541dc83ed08ba0f4c1e583bf0e9a00fc31e845110d20b8439a80b90a7e15040808105847e04121dfcc590cb631721dcc21518b600fc12f831d1ca2003400481b503722b6451a83b91c3e2db20dec4d307da0efc23f8d0104be196c3c18cfd037a190223fc08307ea0fb4268803f04be1a2c3c183c30c820f4c35a8a330cb628da1dfc08318360fd43c889ed18a63174004865b077e11fc62c44d3810626c462d8cff076613441fa8dd50cce28d46f380890cb60f4c6f244d18c86171c01f825f03da07ac10481ef02b205040da8e74899f18fc3a185b088bb0fb41e1821508b9114610b80830012170c314864108a1132621a801a898b05cc09e44a798c60d9462840e381f2038a24fc083093e0f3404184b10a1e382224fc0830962143c6ee448f87a6389c242c643058d12061e982c688ff0f4c1d3446387a631da1dfc03d18b2118c1df42c587a60b1223ccbb5174a0fd44f4423b85a2128c16c8265047511ce0418e9088df085410c8d06889700ec07c844b05b911965f0850d17c9118e62b839b16150e9601d80f9074a0b7218cc31506320c6c1f3871d1039041606181050de11176341868b1c2a190c228c14d0ee61de2225c5ed017510fe1e9833a88730ecc3b282d105c6072a208c3ed08ce1e0a1fac88704910f4628583d087e72e5c1f7c38f06ca0c6425882d105c6126c2548969038e0fec2a484f687a3158429943cd871e0d9418c84b10822126c25487e2877f0f4c46f43b99bc20e6c5b64287974624bc1b241bd87a6199204dc1810b72026c14341a3871e06f418a81a306ad01be738806e8493226c3c281710f7a055c09f81d50562092416943b38eca05cc09f88c902790bb6417814c8587092411e42138f2a14ca0e6c2150bc9020e012808317a607340418bbe839b07340418b94815b25240568c0a839b0ecc0e683d304260bb4321808305ce097c7138ba105862fd2109c08317b907360418bdd039a0494173821317e90ece0418be885db1a2c33383c505da0f0a193c97706ca341218ec21512050a660dc85d282232294245847907f5020e14c8111010637b2088c11101060b9c1618dc88223044404182f592da32bc1b28cbc8537187c3218338837b0d941c789c08223020c6a381110532003c0418dc9037a00ec07c82dd0c02097c071842906b60e3c6f64299804a020c6d841bd9b92067c5b9411181063182072c451086902f60dc87dc81330fd41cc8318810700940418125017a369c22583b307a60394000800d00122b4c5188d3d0676376c04c8b690772375a04cc12508960ecc69e833b1bb6315425d84b701f2097c17a84291bba02646eb40e58106049405e844b07a600946d382c71502315205ec111033e02f44938365170502f608882e70586355c05e8111001a03941e981bd05ce0b0c25b8dfb06762bac07c80090002097c17a8429149a26fc1938e06837b))))) (q (q (q (ReplayFast.packedGroup 6 0x35408281f30492020c0b880a307a6033412d826f801212c42868cd507ea296a12dc0610145092604180a307a6033412d8249064e18a43208cb7090233fa124c25b01460fac0418249196e33fc6f28321040a04fc10a815b0149096e0b880a300c20c9c320825f03da085468c865b191909261438cf8820b028c01780cd01aa0f4c0b880831d2204143c8873f19a9041604181711d22028c01780cd01aa0f4c0828cb70cb63792066c3eb0199041601780a307d60414066c219019a0ba4193847504ee19043378783043717b406c80ba820b05c405180831d220414214835b06f6121c337863f04be07b410a8d12820b028c01783eb078e11d434582e91501035601783d301460fac0b8800f01aa041410d8d3b045f0c8401f83688437028c1f580fb801e03ea082c73f1a7e03ee01f84c281ab003c01783d301460fac0b88083019a3a4401f84c3077103361f582190346021c06d80d704de1e0a043c3eb01aa0f1a017c25b0012020c07d80cd0146232c3418e17078200bc231808302e23a443c88c94805f028c46586831c2e0f04345864304b60024006808302e203ec74880cd04be021c0f6845b035608241bd831b020a37545748a49198a00bc1ab41058f22055c0bc89fc810f232c3418e17010e0c7c004821a81fb0c8411783c081f70334051808311961a0c70b886905c20f04124825b001207cc0d5831f1ab603ec641846519b903ee1f5821d0e6a150429f80b901fa03ec082425b8366028a124c0a30366028c46586831c2e0f043458643019a05c4041800904be1e0c0f681eb042a07bc74884508437116c465868305c221a41f584110432096c2a0853f017211a4082c1050af5033615180a3819a028c0b8818f010607cc10d800f0012092415380ed04be10441e983b719550a9e041818f001e0024124821907da0ff40b882e70456321c12f841107920f4c17482eb19e62304462850d0e7e08141da834b084614ca124ccf5134a32b41248a2a843707cc0b8818f0106086c1e980ed1b8a00fc0d1421b854e063c05181f30436020c17689a5195a0ecc1fa803f1b760e9c51542a7831e07cc0b8808305f203b41c083d31b8a097c1f68219059a112c21482a700c636aa1c0c08302e2063c05181f3043603b4176818f1b8a0e046d642f9831e36f217ac2f90a7d0bb612f8410843733d412f83ed04320b342258429165633b40318cf083e711cc0b840a3814603360c78d32814707cc0a18171031e020c10a8e9107fa08ac12f81ed014618f40c6886905c237041f68411059a1cd42a0853f11520bac066853903161fda0f9c1f307a605c40c78083050e03b469b41f3807e000c345865f06ba05c40c780831d220f0c1e283ed08520d646d6417182e207cc5ce41fb88ce0f0c341868b1c2a190c176877883e705c461a8171091e305424283eb010607cc00483270c5219043648481184e0f4419083c104f606ac3378c7f079617b42838c81043214fc3c180b903d2156413580c383f6030a0f9c171091e305424282f5184e086c19083c108ea19a42148e2303e6317210dc171010631bc3c883d10a7a086c63f42f582e2123c60a821501120bd2247c171001e1214041848f07a631fc2838c8104320fac63d8c5d0986065c01e8e39162a10a4031449f86420584052448f801e12140b8823518b90f461fa88f907a112160c78171189d120610a876e85db07bc0f382ec88cf0fa42338e2c88ff04fc0a0816f034911963c88cde88c7283c1fa8c9288a33234502876d1a190ede1fa8a2883c70edc0f1429b853630921f9cc05183a1db44f5429b98da1e44609427584ea0a6c34543ef98321e4462341e383c614121e8c3b307ea292a1e6c3e909010efe1f483c282e32fec6ae83d1077e00241f783cd0106097c193864103d607bc667813f02e2294a1e8cd5d077e0f3412f83270c8207b410a8d14877f0fbc1e6808303662a041e9867307820f441df8d61192e35541028173027d0efe1e683eb15021a2c1e38429010606cc1e9867307820f4401f82dd0c7e0fbc12f81a303d60da42f081ef06460dec1df835b027e05c451b43ef879a003c1f58a810d160f1c214803f0bc20dec1ad8ddc87a30fac540868b078e10a401f82dd0c7e06cc1e483d11a8621942f043d1807e097c14381a303d6346c6878d1d03de0f421e6c18f1b850efe66b8cc70a7a33621c0c3d305360aca193c6710d1209dc17488ca8567199c34582b285eb085417a41f5801a07d2166c21913650a961f682a4831f063c0138d568543390c1e1418f804e02b64c383651a7902260cb81951ca1009e0c78027001e022401f825f08c602b2013c02712b6129a0c7c0ad031e022410c80890286009c04182a1059a097c7288dcb0372067c5ba42cd8286009c04183ef05990c660f7815b1c610bd604184cf05b90b3612f82871ca2003400481b503722b3c516838116c90a8663183ef18a1063e0568027054232f401382cd1b960c9c013808901060fd401f825f0f06063c51e42cd804e318a150c0ad004e0bd4044802701060b346288cf7007e097c1fa8783145a063e35a8640815b009c24f80831bee0f346e74089804e020c5f583cd17b1009e056800f004e02241438083004e02b4044818f04ba050c23f83ef18ba03b462c418f804e0224056800f031e0a1e01f825f0639063e0138143093e) (q (ReplayFast.packedGroup 6 0x24544738453138a1df41fc838106360fac13b86690cde19242f680730e0e02ec39c823308f6132c26683ab03a6104c12540738242081c091829b0016001c473845305be0b8c08e87b1030a0bb403a8073072e245a176c00d11f603e447f429b840e0034254849b05be048c16c82e305a204842b5800511d6114c4b683f907020fac14682df05c61ec414d8185040e04840918453023a01d4039839712e10a6e006891f01f22522146c123023a047c38380430fa509760dc837284b700e447f42078536263a06ec21501c9036600682dd0c0203e406e828d01b105ae1f5810281b303e454685ba801b003449a802f1275003600682ed1285015e3228766801b003447e8123023e0a6c06c8934801b24e4006891d13120e5c4a0400d801a081c01a805703de24ec00185c30d1619041e28429003609540f58932801b081c288812302420034002800b126a23a4444892f08a624c44a08933126e12f425482df05b20b8c168893b02d608ec07e82471289081e01a805703de144425482df02460b6417182d102420f2449d83d3126a24cc1038125088608ec18d825b000a23a4444875908a600ac4988569126e05ac0ad825d1282034c4a2425b86ee24b20cdc00b1c31015e02b8511076903c618d844280af047c16c82d1024202ac1e4892d127604b447e8057006e03c41e28429050d015e0908057025a23f425e88c302b60494499893b0476048c00288e91112114c0168931126e0c6c12e8e91128904b6091811f01b3168415d40579266048408f80ab127624b41e4892f03ee0ee406c812d0262066c005805711f9036608e811f0c3a186c344863f078a096c0f580d90f890ee649782df02460b44090815b005623a44a98167126224f425a8157076f0be411443b58952047c25181210f590ece287854e8033048c08e81210e06006437942c7858e25f21d3c92d07e2259a1cec3eb08d90e660b0812c80430084075c0eb0b650e06486800b12d50dce2e0814a86970d1c4e2432d8cde17a42fd43278d961d0218fc4b709890c76003815f1c390c66003875685f33a4411d41d1882608fc2ad81d10da50bb6250823b893608ea164c123024200ac016834705910bae1f583f113750ba62ab85ac85930b7c09182e30242056c0c3895d01490b1e10a898a8577126c16c84a305a20aea15fc1b9057d0aee13184c885670b641718610854f143c1f242a38372052a14dc02f136901ce24d8123023a12ac039807503860e72146c42904aa006a143c26300350a0613d8373136e0b6a13dc3dd07c20b6a128c25103b6061a13ac4b70b720a040a041d782ae075c0ac401d896e0072137c4bd0279095e42e83ce8483076c146421182ca0cac413420b848211620fdc2e11c2a385c1f48217098e1d9a0b1c74d007e1d5a083c1b9007a001403f85c30b7607ec31486311ce21ba40a58199102e01ac105821102c6097c12b846b0592184c083425d87d21232071c03b01c5096e4e483c480ef01cc196807684930e64354424781a63a440738247096a15a211cc32b0f2d08d61b682fe81470f4c051422f840a0aea10dc215011207ee18e8193039903960a083190279036e0728570809b0134010406983860e5c034807a81af0cf4272408787d608540fd808701b6035c22f41fb842a0fac16e810304360c720b8c171039f12cc0e741a9896e0eca0b8c40104fa0cf40bc847709ca10641fd415387a6000c16340fb9c361a7a06ac6431c41028e34586670351027e0c085b880cf085c374402f805e2e54033802f177d019e033802f17b9019e0b881530cb6054c07d806701aa0fa404f802f03f608bc19080a301062ed426884790ce61a92117c02f01062fc45d783d30786134434541fb82a603ec06a853701061e440178bb083e70dec3d94153813e00bc5d040fb80ce03ec06a41098cde19cc31f81059cb21dc207ec3e903f503ee1f4803f079a1d3426182e9097e18f206ac171005e020c7488bf8819b0d6c2b684f081470f4c35e409f80ce027c1f480fa813f00bc0b8808304be028c076809e81470f4c7138643056502861048152813f3a446014067831e2f4c017c02f186200bc0b880830146019c190827b01da31ca033c02f18ce020c0178067001e028c0f983270c52190404f8009053608640f481ef07e61e44607409f842a053c0c981ec80cf019c0178c2d00ce028c0178171046a02841e98c2f0e7e30ca033c0a303e60fac0178171013e316c10c806707a63164117850d078219bc31f8e3b0bd20332033c1f3005e028c04f8c5b01aa306c1f5808308b606ac465829d01fa041418f86830d161e4443482e10c86302c13a8066813f07cc05183eb005e05c411a80a10986027c1e986410212065c3c1410998da1cfc63e40d581460fac01781710106085406a810907a608bc1e0849f0cde19cc605863f1cb21202117cc530e7e3162084c21501120a72082c0a3005e03f462940d5814608541f580890985019e10c85410a7e07a405d823900ce04242af40a3805e063c61580a3005e05c40c7808318123a4406a865b189503560c7802f189a020c1e9843f08ba0fba051c171010603b40b880831d22028a066c6590f05028e017818f189a0974625402f814600bc1e98171010603b46ac40a381aa00bc1e980a302e2020c066810503e6092412d826f014608bc6ea425b805e) (ReplayFast.packedGroup 6 0x522155c00f0435098e5f682171775071e15581c704c502c620580b084cf2d240178b648153113c2388a90813f0d1c3ac809f030202a20eac8a509ee027c00e81d5040206ba11bc30305fe0ebc0a340a9815200ca045c497058501de045807682eb0e341c28075828e099c03a8302817f0d1424c80c7012a05d40184079846e0f5c03c80be85870e4c45242c182be058452242bb892e12941fc42b586ce0122159c433028d03763f582351c7e0ebc06e42b1870a1cb2128c205052208bc128853280d301a41cb843c841b0dac1b3838d00ea083402442a187120d5a143c4b5050d0a6e1f682a10e690a06116828106290a3e10c80f9051b17ec05d85f10d9500362578157027e0554006813c84c300bc0048a3a82b307042e582b502b1045e2ab83f10432045a119c4a50a69033e00986db019d052613581e70292193413040b1846602c405f412d84fe04b20d1c4b504fa1d6428a8401082a115423b81a300910a2e25b84b081bb037417b843306b1005e1a380170eb1071e16582d7038d03c61e480f0850f1b9c3958335050311dc133427b8c0e18343c1427783ee002c0d0869684eb085c3a4426f8b1e273445285030eed061e127818684cf0bfc18083ad028d02be18a8317075a02ba132c21705d1096e65381f71b69094e19b831484970d0c133418385aa060a121c42704a6159211ecca904770684564418385ae0a2c1478141030508960aa8157118609bc006c2b10019083e1b68072841708741f880b8840f051c18041f382be001c1b941d988620d620e9c1a11511072e01284b0839308540d8c14f1cb602ea02bc3e9004a18f43208e170d12015a0d5ce3f0fd60f240f941a99bb207dc659417782ea05dc02341a58a1e0b020d1c3ad067e0bfa0c4c41507ed061672b814a82a30d342188048801b00341614147801a09ea09cc00d050104d60068448825b00341054123801a09d2090c00d08fd047e00681a8823b00341a8411b801a051a089c00d0485042e006836481bb00341ed40d9801a2a7a05ac00d034902ce00683bc815f00340a84075801a046a039c00d0225013e006823c8097003405a4049801a0b6a023c00d05a5010e1f385fa80331cd44058724802f02741ea40138972141a006c00d0032005c4ab83a7040e047c09182bb0b42010c00984c312b5003600c82bb008e0034103811f024616840218013023a012417586f70bc1012600b899c808f0064254849b002e0ffc15d8207023e048c2d08043008e0124025800d002626640d189808097003407c8207023e048c2d0801307e2036432e844b041e0474091870702421ce416c82e3021606bc4194049801a011c07c8207023e048c15d85a100860064254849b002e0ffc009811d134a246406c82eb08961c1c025807f009221b447b88330566221c1634047801a081c08f8123057616840218019002e004c491892b07e2000c2368924808700fc12d401785b20b44143849b094610d424d84a900320fec1c1801912d2081c08f81230b420b4416f822905b20b8c0e581af02b2245c4b2897b002e24a200dc73705f9006600d801905c612ac10382f9096a04e425c84a90936128c11d8435139a091c1c783f88037006416c84a3040e0be425c858505a2006c15382648033006417c8207096a12f409181210086055c0158209009e011c4c3404f840e12e44e1404792de004c0fb81d911e6059c4de4043804a081c25a84bd05be048c17181210312114c4d0401985a20b64131801b0032105c214820705f212d425482df097215a425782250a9e0f9c00981031371006617c8207096a12a416f84b90ad20b44112849b0946102421b401785c60b440e4800d0246047408f80f903721bfc3e180491059004e103812d0026081c00b8019001600141a588ea8033005c1038905000e0d2c473401785a20b7c10382d905c6005c3be890b096a003447f823b04c6006c12f84291d220b3448c4017802e081c25a82f9000a23bc476800d0952126c16f82d104520fec47b83ed0432011a00bc207024604841a381810065004e0398013002e0034254849b05be048c08e811f05a20484021822907f60062021c207097a0be200cc019008e02bc38b80430de9011e091811f0fee010c3854019801a048c08e811f024202cc38f80430361005e00b890d040e01cc25e84a9093612c448b891b121e143c1fd8382802f081c039800d05be0b6417182d112161df41f58017110e242410a82c8802f24541828207001a12a425588e7069e0cac22183c90355004e03980470026081c22183c9097a00344e288f107c623bc47688f506760be447b4013823a048400c8013002e1cc2023c20700e612f400682df05b20b8c1688075008e1df41f682f91231011e10384a90956001402382f7009e06141a78887023e048405587b1026a081c25e800d03a60fac4bb80dd1305074e10384bd001a25d406e8980830b0f9c103800d09520b7c091811f0242114c05588ef040a0fb411d8569076623da027c207097a0b7c16883b6808f048c08e811f009e1be402387cc809f048c08e804f00861c1203ac07300ea0614146407580e601d40c2c207097a12a424d82f907f501d600682df0246047416881210e0e1ce400988e7110e242c1128909042a211a039c207001a12a424d82df0246047416c82e305a2048414d800b000e))) (q (ReplayFast.packedGroup 6 0x2e2c0dc87dd15ce068404743738a1a01dc258431786ca016c54086670d16042c39f8317063b365c1368d28862f1cfc0cf810b058a0bee5c582e58e7e01dc7488e11037a357a116c281062e0bec11642c18b8618741608161052e093c53442c18582093c5be40eb801e03aa0f0c2c71b161f7431485c301d7002c55e40a7801e00fc2e1861d012604ba047c19904be353a02dc0eb000e002c007805b1592289c03b84b10a1a023c11e8372811f20d46b4405b81d6001c51380eb001e0b946b4803386da0d640ec843305da0bf4019808f028d00ce1b682fd0b42016c05381e100650b96075800b14c20e1403b8e91159909660fb831c81d70d9412c80eb005e35a411ec36d03eb0a840d240eb83ea09641b280eb047a208c03b84b10a1a0e245138ac905ca36f41c182b3919e018c159831485270a4c09943899a6e086c5ea425983ea2d7412c824e833707dc0cd438780ee3a4212cc1611b7107d60fa873f06ca36fc01f838704b20e246b481f7106a0c7451343899a3e036c69a4387807e09646b482ff86da1fac1ac84b500960bfa12cc003014507d639f84c106ca096428786db01d608f44118dbf1ad207d4564425981d61cfc1b2823d04b236fc1728823070e1a6410b821517ad0e1e69a8d1f1412233c031875905670d9c15942e581460f4c30f82e51c820e5c0fb8d3484b303ac39f82591a6609a60fb8e1884b30e1c69b41f587a607d434586670d8219dc1e287df10360964216842b06be101c4cd8268870f37140de8b5e870b06f45524383861a359a17cc2ed05f10e060078d2286ef351455482bf16750dce6b38d1f1ada06dc5e0437182c216c21b2cdb106a3042c6f6434b843a112a081c3e902050d0e2e1840282f307dc0038727080505260f3894f129a052206bc17901ad0d0610c86b0860f385470b858f029a052c10481b501ce0c1c27b433b863603a219bc31b0485062e0c58906815f02bc060433587d21a92014c205052203a4014818a82131ab43b340f1897a0424078432d87d20cac35686cc83170f8c0c5866a81e312f407e80f10ecd0a561918294848700c412184e4862f01dc3994315886610c417582ed868a0bb2069c58f01a6107c0ce42bf8342002c15f430f83422ab2186ce1b052d00661f68e1710d23854186837b003106762a5819d0aa5094e0d283a30fd504c61c48130845b094c116838d070a0c3c0a382fc85f301dc17f42f795ba068465d42f583b61a1a177c37101810bb61a0804885d701dc18040dd89720372174c21d03610ad61b582b485c7062c0a042e1866e03a216fc13d112a048216dcd4718c20b660b18df0844f08743c4876b0a81080e01e8226826f2cd40dc8cda81f7001c07d4121826e06bc0ef84f4812f01dc0238097024105b60b6816f097604841018046836303e40dc81b085a308741f8832d0d9d0a9e321874c80870b8402142858f5e18a2141c1b9105509fe555806704fe097c543427f8c4e18fc7168aaa84bb0fa423640bb87d602ea12cc5a50b4e146a07dc1a101f5014e02985cc849f00f412e4245895e1d52106c4b9096a122c252824681b301dc06c41a580ee38fc11a87eb070e1074098c395009101de03b81a5097a33240d28077097a0094654810b196503ae01f80391505036e1b688ce80ef036c03b80251a65038e445886a804703ac01140db80ee34f4067c10b1aad0266127824480ef01dc0d284b9004a36fc03b8098815317bc16c4099834a12e40678dd880ef069425a802500ee36e404c8077034a12d40858dd2813301dc0d284b51bf5020e2ab83ed04320bd439e407780ee07dc04180db02160264054825f03d618f41708dc917ba0b446ed40db98e201dc0fb81a5007e0b346eb8a4d056204741c68337028e0bf4178836d15d501de03b80db03ee069425c8025189236c45ae825f01f207ac178863d0c8236f456488690c060b640718dc10852369c1dd8dc280ef07dc04181a5096a0094624803f059a289c6de81c302b2225c03b820904ee2b2206dc02517a5020e04181a5097237640d284b9004a36fc067c10b1c09020e06780db183e096404180cf01b606945d88c1f004a33bc0fb863d0c8218ec43486891c5204c45008337045a0c541f383c7085233ec0cf8359165a083407c82d91a25036e0fb81b701b60e6413f81eb0c7a38540c687dc84ff097c5ca40db836e2e5430d863f04b1033e0d284b51a122fbc0d284b5004a36e413c82150c7a19044348c6701b61c9c521822d07ce02ec07c80ce81b7069425a80da8107069425a8d03010637a206dc03b019f0b6c6e94083819e020c17740cf836e2fa2054c10b18a902660858ddd034a0e2c04c8147021612d425780db0916111413f8283050a02ac15380cf0152034c18782fc85b7069425a80251b72067c5bd4197832e06444ac42c9842e0b2216cc3ed043202ea16bc25f01c50b4e2e087dc85a308643db42cd8e9e04c206dc4af01b50b2671786d6834b06940418d8f021635d20d2c083004a35a206dc0990b1e036c0d2418b831602aa0f1c4e503c61382163cb5103723392098c167000e04c205fc4a5017d01e62078078858700242304281866e0a020a8c43302a10a5600782f283c306b40ed874a80f7070c03d409396460684533402d812600b2059c3b109ed02562c788928127012420d8095012607840594149852a) (q (ReplayFast.packedGroup 6 0x23c1ee824a811f09b40b18d850a7a361a030c08f026e09b40b1806081d700dc026801b00b603ac0078007029a05a650d80db14790536019838081d701c40758d8106da1fac1ee837b05fa0c6c12640eb81d60532036c06d147105366a2806d950201b2075c0eb1a92036c69140eb81d604de01f812b86460b0c431879681d701c451d808f86920216063883080e301c41ab835b0866044a038c3950262044c0ec4061947e14f4520404d80b600dc00d804d00c2003c003825f00e22d2c01989dc80e308c410a8be880c3018410185c30c3a18a40388b7102c20a7a038c20300060184042807117d102361bd8238810b01b41398be680c30bfc030800f169609cc5e24061870e09b40b1873f1bf1013600d803700b601345dd80611676348c0388033000e2832038c2030b8618a414c81b906f61f743f58d7e80c3003c101800300da3512026c01b006e0bfc691801b00b6003c03b8bbb1d222cec0758d4a803700dc02d8305009a018400d8071011a021c030802f179a02145e4408d810e0184046800f070e2f32046c4c1010e018413683a91d2200bc5e64087854e0972030c087042a0fac2368e590c86053409481e88037013401b805b00c20db43f582ff06b20dec25084291c96006c12f8007011a29445278a43149a389c0b083070c7902361b68359095a05445fa4061805e2f1a026c03700b60234157805b011a00dc0268061001e001c5038169072e34a2046c037009a016c182808d00e30db43f580db05420e54129404d806e016c026836d0fd60d642198025046d006e01f836d0fd60d64214837b15021e5c345831b0035013602d814300e2023c1f58061001e04ac6968d25026e05840c2837b009a34a2095c3eb02560ba40b08b4c811f023c038805b176e2a040368bbc80e3016c0468061034e018400783eb073a177c6c98e91169e00fc07c81b9036201c41048d8f06f606ea0d3c00f07d60ba459a408f801e2eda046c02f176d01361378356806f00dc56e8037011e016c02681ad011a2bbc18283fd028608ac12e83e90c861d341878a6d043a22a2026c05b009a00dc25a8e9115de0974321874d155902360428aea806f02340d380370016170c30e82971bd1069e026808d096a3a4400582d91a8d0236026808f00b6023400580370b86187414b800304ba37fc0428dfa811b002c01b800304ba12d4748800b1ab6021c5fc4085919e0e5c137404d809a069c55c808f009a069c02d800f1502199c554826d02c602145708ae30a7a2b6a042c085011a2b7a0d3c04d00b600bc551825f14de08541f581a703d90136047805b045a09fc02681a1006e002c2e1861d0c62190415f404d834200dc00585c3009a18743188641057a283213fc0370016170c30e86310c8209fc0d082bf9a460af60a280fe84ff00dc00585c30c8218c430e81a1052e03fc0ad81451a8a09fc15e414584be051215ec3871a9509fe29b81631a92233c39f835d0e8a01dc19b422d80b600bc00580370006097403b8e91179a021c696404d801616dc2eb815f0646208c02682c283c30fac15e82708257097472c8788811f023c02d822d025609fc0f08a6502c2298c52e8077058a3a4453541e1807e002c2e1800b0c3a0a5c59e81e104da004c5bf427f807e2d3452f82970016386a095c22d007e09fc0dc82bf15b605843ee86250c4e18bc31f81b9007e093c0958376857f068415f800b03722174318819904be351213fc22d007e016c0dc82d304fe1f7472c807704ba3a44577412b84be066409581ea84ff0e1c13f42d38372002c15f81a110ba18c40cc825f1a990b163c58e5904b909fe13f8ae885830efc3688766845b08b4533808f045a002c16084b51d221cfc59f816304da2e3a160ca5f166a002c0b1826d16aa14f45a9422d845a0b0416284b51d222b8c0de8aa8858b002c25a8e9105b50b0611684b51d220b0455681bd15dd0b0602d81b9007e08b400581a110ba18c40cc825f096a3a44151c1cd1ab508b6047803f045a2a8c0de8387158108b60dc800b03422174318819904be349a0e6c00304b9072e1e983be81d70fc41a5408f80b6023c053c50f0395023e047800f014e2cec0b18b78814f023c0dc803f001e170c31486e904c607343928d4a811f00fc00785c30c3a18c4320808f01d608b40b080a6845b2cf4532825f01fe06840a2c1ed028a06620f0cb3d02c62e02075c387011e00fc00785c30c6218a415181b902c203ac0de8d4c81d7354c574825f03420662047c08f0e7e003c59f80d984da2e12047c05b007e1cfc1c3800f00061a2c047826d07a60efc6ad408f9ab206f4705405b80b6023c08d81e1001e001c06c810b02ea287a06cc10b064a03ac06c8b511b3206f469441e180b6067c0f0805b011e0d94085814301b200bc163822d007e0b4c5a6422d849e05846c541e180b6023c0858365033e0bfc0f0873f06390786540873f01460bea0bac36d06660f7417e40eb8722125415b408f80b6042c0cf808f001e002c00380eb02ea08b44e94175807e050c0f040eb821603ac25a81750e55023e047805b033e00fc08582c100b6067c01f808f02161cfc1628b8b04da2d02162c2e504da2abc07d8a12811f016c116805b033e00fc2e186290216050c18b808f058e1f746c5408f86ca016c0cf803f0b8618c43148a810cce1a2c08582c506e6) (ReplayFast.packedGroup 6 0x2ec46580f7079201ec175837b0e5105c66f180d780d23822015c1770055032e1f483350d9a362204cc0d704fa1cfc0658456805700ac04c804682d3086414440a1836a0282098c13106b504d6002813482c30584648416382ca0cb20b0cc830036325a0afc68b058105761f18e3e823703e408d413586561972021c04318a900b620d849d0059038e25e82808087010c03b82808087372402180e28137095c3b986b0808701dc0ae8027026a00646bb8c991d22196c04d8d7b1af235cc10b81bd0e9a2d2431e80430c29057603b8dc9004e33840ae84b1026a14342878d791af605c46b980831785057667083f5193104163218104829f11bc1318bac829b0fb414741499b2e2f246cc80831b1504d609a8d7c828b04dc6ee413f803232ca06bc1cf01ad04de0858e08826b042c6cd412b9692003c58e412986620bba093cb29001e2d52092cb17001e2cd2080cca3000e288a07dca0f000a2aaa075c07707e9034e363824e818704fc1208140817307f42dc409d83ee0b3202dc03500b5023e28780d2805300a41174019824a0062030c4bb04a100c600c801b195e00c4652801b003200bc64c80771d220dcc65b8cb5050227dc5cf8165054900c600d8019195e01dc03080311d2232da018c02f193201dc10b81fb07d21a0c16086731cb22e7c3a4803080c3006c00c8c90806307ec341821500ee018402b8e2d04d60b0433785ed0bd2082c2fd853f047e104c0614019811e00c400d8019013a04a410a82710c4e18fc0f6825f18a9027600c801b1ba500c6075802f00ee006c5dc803102c208741f68789044e02741888629020217bc34486eb01720f0c1e3868f081e10ec1ec40eb8032006c69d40d5801600e418640198032023e00d8dc88033006c00c80771d22376a00cc0190e7e006c0388c55050e00bc04780570e99023e6d5803f04b2023a038c02f1ae9006603b801b003200c67488d408033006c69c80eb050e00c400d8d31003203540388c5480331d641e483bf0d0600645dc40eb803634e4071c02f1a4103560038a0a8153035405440df807203ea06ac19503221d1a054c823031a07ca052c1f7052501c625a803f00061a2c33984a11d2201c2042c3e907d62f32033c3ed13c500c600d803118a900de10b821f00cd00c6018801b010a00dc0548b6504ce2d9c59c816115f608541f580a4815301dc05480d51b8e3a445ec8dcf042a03aa06ac0a9001e051409b807717b605847488be301aa1e2c72782c0815301dc69d8d3917723a440b080f901bd021601b800f000e02140548b5904ce2d9c4ed82e115f606dc5b540a9801e001c0718077025203e40938e9101da04ac13881b70c5202a46f2412b945e0a046b94127824e3a4431480a91b5904a603b8bdb1d2205845f180ed05922f82071cdc71b4635c451682e117b206dc6e640df9a82027606f8788810b01dc6988d210502282a01bc085025201dc01d85c30c823a440768036810b021459c4031803604ac0188b6880c3015c3bc403180c2001c00780e31a7235c451683470eb22f64074809d042a3734018827902b638ba071c061000e003c1828077028604d40a281490e7e3a440a680f907d608541fe822b0392211c0da80e2829b2f845f1805706e9052609b8bde828b2f0c09bc3eb042a06c209ac0771a42282c5dc87591d2203e41e4829b1a8104ae00d812b026a2d241438b58826b04ac03b803b026a057c3938629026e0a1c698878b1d2236b209bc0771a423a443c58d7a826b04d41438da6826b04ac03b8a191ac6348419e873f1d2235e46bd824302b60b22095c02f1b46009c69c4129807e2bec5b38371167102ce2c780b309ad049e5e782711b490216142808482370fc410e828c814b06dc052833b16d503d607c80f481d709c472d828881cf3a4400982470466083206ac68b0c861a0c70a878b02521de205ec00f1ae9023e6d38a31034635d2042c0bd1a7501c603884b51a820b04038cd411a7e072c69040618f5e1904318803b049e34f40a2825f024e07aa01bc74d04da379200dc01b006e32ea02dc00500fe0cac0b28020803700dc00d8c60806f01c401b806100b630240178c0706da1fac1ac837b085221f45c8404b86da1fac1ac80770095016e01b806100e2016c0178c0680c301c4042836d03ea0182025c04b04690186038808506da0d6421981d900c200dc4f8815f000e093c5884071806e303c042803700e22a240478c67186207845ca408f896a3a440058039000611b41f48c7480e301c40cf80371891021601b802f187901c60388037151101c604280370016068401c80710b86187414b8b0f0e7e066c5894087896a3a42042c037160e002c01c85c30c6218a40d081b9049e1ba40cc815d02920bc2038c039034221740dc86290c62053c0cc81e71c31013661b810b187d00de01b804d010e006c1c38ccc809b013400d819f19510136026803700e2006c579821507d603542364071806e097c1188215037a006c1c38ba680db3a440738409083205441ac836f026901861b682f880b705d408d404d803633240858ca8806f006c64a4033801204aa00dc0eb006e0134038801b00b60184007800702d200dc026805b003601c40758061001e125401982b7072e360a030c4a500c206946c0406180c2021409b806c810b125404282b706360dec126406180c2)))) (q (q (ReplayFast.packedGroup 6 0x4e0098023167d00ee00180508047004c01d80131a7a004c000802300ea351c6ae804b007a005c182800301020a8c016c58f010e022c24e84a5068a00b4122808f062902066ae8e9100a2356a011cd570027004c011806d80962da2011c0131622024c12f80a5171212845c240138026012c62a87af0c3a19041d081a909423772009c013030a170c30e82f7026607dc0118dee802701b400082e7002201d401e85c30c3a190419c83a103e2004c62a808117b9004e00b803d0b86187432083a103e20ce405f830502b202340e9812f02b6055c0aa81bf03f203141148013010e31fa046c0170b86190430e833900060b9c0088081011a12e4283805117f102362e186410c3a0ce470685c30c82187419c8305039a382c043c24705760fe423b811080db37b40008075007a170c30e864118e20e840f8833905ce0044036808109423002036c3391c090146339815e804712846f940018002008c0038a10804700046188001167e00046ae80750002008c01d8a1107be19cc39f805100ee141a028cd5b0196351a01dc4a11ab9008e01180011a79008e01f800100ea00ec0288b4316761da40118b3480a3000401d80751a8e0f7c3338a111a4e01b46ac403b80022cfc0008d4700ea284401f83df04ba356c01d830f05fe1fac0468d4c807700fc0988d4d010e3572011c5b5103500060008023000e27c2000c0230002001c51840018002001c005800f0076040425c815d13a100ee50e80dd13a10006003800b001e000450e825f13a2293c526836d1c4e0d341ac864103ba10a430180e08047008c588803b00462e240288079805e2dca028c4a1169d00ee06c8023804600ec028802f1b9101466ee84a11ae900ee0118c550f5e190412f81a903d5008e01d8c6100ea014401d89f1005e00f444086af0ce605e4620807918760cac0b38767004501e639f8c4480db0f4c14a403b80ea00ec2db85d70f5e19041ef86670ce6014405b806d04da097c6c08323052a0b0c248865d08820dfc1be8405089a0f5c34686910ca619541b1807f003e10bc1d2807880db00ec3d7864107be1a2c339826d04be07b410480a100da00bc1b98d9480db00bc4c88d97132603dc6cf8abf00da367205bca3b00a200bc50e405180ea02dc07f80ed07c612e471f830306ba074c0288a8881db03b40fb8c7281ff0f7c3d7867301fe03a41f184b9063638fc181835d02060bdc0288adc820700ec3b3825f0142004c57740ff81fe09b46f740ff87be09b412e80770962382c2878e0c80470cac266802306d2074207bc03b02061e4c3b383bf085610b41be8329021903b601e8342816f02dc4f7803d05ba16dc2d9863f1c2e38a419c89f301d212e4283831b0ece27d205bc2e7016e28ec28887af0c820b9c22681f113ca020601d82dd0bda03e40b58081053902de1368a3f00760b7430085ed0f5e190422681f703e227a407c82d7036602061f5842b010202da056cb4b04ba2d5203ac075015a370a05dc425069d02b603a8ddd00ea04da010c0350041027625080e680eb027403a8d32813b01d40568d5700eb01d404e80bb1949039e2c7850f0db6039c25881e5057609142458233023102ee04e807516b2027403a83731b4602ec01780ed002e358a076c0771b4a36ac74881951b5902ee01e81711b55027603a8b5d00ea32a41b98075013a012c051803d01da003c6b240a3805e35a204ec075013a01dc74880bb014600f4076c0771d22096c0cd8db68177028c01e802f1ada35bc0fb83411781027603a80bb002e027205dc0771d22064405d8c48812b143c04a40bb84da36fa010c07f0041028e007800b156d02860d0861d0c62190407f819903da056c050409d807a0bfc07b823b04d236fa04cc881014501d603a8099163a01d45b2837300ea01dc0bb82871d222db45b58b6701062bea04cc075013232bc05d807501320a1c1b98caf00ee32d47488cb1196e2e7c0a68c54813301d404c8373004e00f40218a1902f235e204cc37300ea00f41438043013a01dc7488dd902f2063203ac027021601d45a880750216009c64e8d8300ee03b474880750216009c04c803d01da042c08e8a1e813302640a4411d82f2365a03ac077056204741c6807483370d045e8419581062f3a0c8c00b158e2b145668acb010629c20c6ca35146628bc04189e2830b00d41a9417796d62d2421c8b6482e305e4512409d9b8e373404e8a2c80f701ec068819f1bad04c670d86a081ef002c00389ce80f703dc03d813100d234e203dc0f7026201a46d180f7026205c403b807b1d220dcc34d815b112e01a40e1817704be08240f6863b1c52373c6e68bd90c120fc40c683fd065e0aa4457417180d232ba098cded01ef03dc09880691a7904c607b813100d2369a098c07b030a225c10480771d2201a40e18c5502e204c42c3888f0b9506160348cb282ef01a462a40f79aae05dc6d4817701ee00bc6bb40f780ee01ec7488bdf18aa097c07b8de082ef01ec664802f1b1e01dc748823d0942381c7028aeb04ee08645fa417594761e9456e417184be376c0f683e9062504c6210825f14620c640f640d7886604c203dc07b01ae374203dc07b01a205c207bc0570f0501ee06b807b005e35f205dc02f193101ee06b8daf02e2035c62a8d43112e082412f81ed0c7a385c43486410d122f9444b820907d6) (q (ReplayFast.packedGroup 6 0x10c0298143005212f402d805d13b628cc5168067006d01760a18013005209d40b286290b86001456b8acf054a29ca02dcb67145e01c456840558056010c041805480a70a1c015c05d002600ac029806d0926016a029c0530056020c0a18013005212f40be8563000636b410b8da31b5636942ab83fd04562f3c1f688c68057017404180530286004c0148003005601cc1b5836700b6051c221831b1b8236fc6dc8265144d017600980030056083c02e809b1b790176015820f0006020c25e805d042e02245138ac900e22d7202ec9a713462d845158acd000a034c08340538106004c001802b001e124c02d802d9b822d740de8c488057369c001c0130032000c015814302c1000e0418013097a00ac001802d00e60dac02d800f00a6356c5088bbf0422353202dc49501ad00b669e802b80260144016820f0055015651a8be315b2001410d402d802600b4028c01b027d00b60018083005600b404e8143029e004c01f825f03da0204320809b02e900b604e80f104be02040318bf90852267a015c083005500a6286802d07c600a403040038026006400b80510006083c69e40518026006400b800300d60144107808680a3083c03e402b9b9203c46ed4003802601d400c8017000600a4036809b01260202001c0030026015400c8017097a050c0158e9100ba023404884bd00ba02340288a0d00b62aa2028c4bd011e014472c82831421000e00980750032005c03c80030102026e03684970726164c0ea40038286004c00c801700aa00ac03c809b013e02844ee800316f102860098019002e03c45c3409f8032005c5b880f11701026e0098019002e01e404d809d98ea03c4630409b8026006400b805500f2026c0de8a5100b62bba04dcdff01e206f462f406d897a01b2049c50f092610cc2c88754810739940094075810601d2048cb3b168627640b18b44811f2acc02d8a16811b35146a980fb007501d602a80130032005c25e8c551a762ce403a80291a7e3a446a0811b1771020e0098019002e12f4041807900fb01f462a400380062dda041cb651d22020a03acd3b14162a9c02d8b3880ab01e402a84210026006400b801d097a315403a807d010f2d94041c0f116d901f60de8dda80f7056c01040759a72282c55380751a8101e6009806b8032399400b40558286004c00c801700d6003c219849300f2007401284bd060a01ec0a088c300fa176417a80550ae611f41aa407b8286004c00c801700d60c6c03c8025097a3a4400784950aca10cc24981ef040201ec1678597035e22cc09e8255055a056c041866f0ce618fc72c814b03d606e459f408386160c241f3837b090502066f68e0701e2355a03ec0c3019202aa035c079004a12f4748800f092a1594219801d018201ac219849300f6165c45981c703c60e4c27b407b808e05ec09e81df09c501ae1658201112a060c03585730b26078a03cc50d005b03a4323822e8027004c03c8ddd199e00b425c83e31c7e2bc406a8e00805b333c6ee802d00f501e603c834701d2377441a8ccf00f738346ae8af117f6085413b4079896a3774667807907c638fc57880df14a501e66678e0d1aba07dc529819704b1004e03c8ddd028a12f46e18e091be635745fd8e01041e03c410a83eb15e2383c04486c3026a004c0298a5280f3377400784bd1c1235745fd820f0726086c57882df000a0604529400f801e0304335833f028d01d6002803a80e3001404d402b852208bc01581db030d01b602980c106060f84176405386d60d9c1768206803b0ae400e8053013d0086002802080d70094091404981220002016c23d009500ae102818a804b05fc05c402380f6000200bc0170002322200bcccf003632ca009c5990115003e1b3836b028e092c024400386560992000c001192a000459180010006326c0178cba8007000466780011966003c00b807500020c146648013009600f40ac8e8f00062e846078cc9065e06fc0da830507fa06b407c80230bd639c4035807d00560b5411480f3153a18d40228832800716dc00188691742008c606825d1825008e0b48ccc8027012c2508017005a3a42007c00f00960004659400f801e000400980051531004e00089fa801f003c0008cce801f01d40008cc9060a12840078caf152e00d400980e7196d004e17381150075003e03a8001007a32ec6078cc90b86190412f81ed041207340ab81d7199a3a4426a84088003003c0008013024a002c52e804b1671003e000801300ea008c095800f16ae003c57b8387024e02b4321873d06e62d4a011c001002601b40058a668003004c00780011a4e0004009800b155a012c69e4001804600046ee40238026000405e8075060a000401184a1013a01d46e48c551bb6097c6ec80571c4d008e6eb80018002004c0078d950002004c025800b15e1000603a80a70026000403a802300e2003c012808100ee12c41a680c7091201e2040c15106b20d6c1c9811280f3056419788a1019a0dec6c98c3d01ea2f1a038c0130046003c6c740258016003c55d40238002005c009800b0096128453b8aef15ba2b940418aec8027004c01180788027008c0098b4e8047008c0098d47005e349a011c013004601c46e44023807a008c2e1861d0c8237cc19c83731bdd008e03a8013007a00bc2e1861d0c820ce4001846d004a0fac04285071795) (ReplayFast.packedGroup 5 0x6a005c00b002601440058d5d0026333c01882ab17f5002e0058017003a3824034800101d6294c00ec05b1476005c02b810b00b6289c005801d00020104007810b000212f47488055006e083c024865b149e277c4e88a51148600f41f485570d8600ec1b382b51cf6051c45b83010e1e0c6c3b180bb008a04243bd82e3115a056c02781548083005c02b810b00b6289c005801d0002196c000805d149e287433382610082047c521405d93be2874130888080b7002c00e80eb0001015e005801d000203ac526401d802e002c03480771d22381c00b800b00d2355c6f6819f1b7a31c40178bf51b1e086402b8e20802f002c51880eb0045002e67d8c1f1a0600bc6888d0319c6280468a82b31a2a280401f800b070e344a005cd1500ee042c67783e90356019401d8aa106d60d9c005805b002e0c040a3801d00a9016e1a382ed00ab164c045400f897a083c0b9831f112a04841c9800e80a736c46df809916b901360a28dc2808f3a446c94043807e00f4588403792020624180403180063652009c031002637ca018c013000600b60178d94802700b40098d46805b00bc00980031a4d00ae1a88dc88027004c013802b0026067c001814302160c141638bc9042a394412f804c8057004c00180271ae900a605a813c8033111c04a4013800600ac014822f02b6081425d850d0026000c016850700320c840178df1104e2fa200ccde9003237fa016c4bb0a0e364c6c0801989760062014c003005200ae0518db08053004c1c38029005e37c46f78de905a22fa2014c387000635d46c08077005500962c7850f016613dc119839f08ee067200cc21701fa0fa408283c90d96084a009c025096e000c00980290032233c1cb8063096210c42b680cd09ee140427f81c506f2011c05a86aa803300646d34029803212dc748802c8033004c01284b70006050c01480311b92233c1cb80631d2212c4066844f0ada0062018c029096e3a446f88b73037a3182014c02f0006360425b800300623a440144031800635d200cc14f09fe13dc0728379038a02d2009c0131b6600bc0018d6a802700646f684b71bae004c703402b800600a6042846d1cb2190c08284811799006625b8e908027041412e40038052004c001801b003200c4658400380260064014801b00060a1c6524029805600a40678003005234ca015cd3d005300ac014819f0106376c10b8287097a375c30a839b07160f9c4528105064d00a60158083097a00a4107810b01c6381c10b808915d62e0c0388a4c8053010c10b80130056014c01484bd025200dc09c40438106376a01bc0e51bae043c124402980aa085c01584210026))) (q (q (ReplayFast.packedGroup 4 0x67c0118b830cb6006401e8e050052363a00ec011021636c4026801719de01a4000865b1b7e002c5ae801d1ad2083c25e8ac91d22012403f800f1b8236e402a8557006e39ec2b1870f07da2f4a00ec0110216013400b8cef00d2000432d800b0012014a00ccb830022002c0118225015e012c0ad831b00422baa008c019004600646eb801116d21a6c0b98dd31bba375c00c801116d2070c34d81730b96163c6ed8587001603446d3889704120cac6e483e90ece17d42a04019803a33ea008c05f003e34f400c8da715a600046eb80250d4e002c00880271aea025c0b78224805300240a9402583821d940ac401980be000400f8d3d1bae002c6ee8305007a2b4c00c8ddb004a07042ca84f717ba0dec1f886070bc209ec3368015032601ba012cddb1a7a009408f8dd2804b00a46ec800b00622f7200cc0010a1e0a2c1118029004a06fc01a800102de006201ac50f0516088c01482210b1e143c04a80b5027604b43bf4029897607fc0b6802880630cac08b401f98aa002c03f8035000a34f41ef80ef0b8619cc33385d70c8200c46ba818f1b4e0c8c16184910cba007c179836106be0dfc4d689ab081e097c31b81ed081a02c2018c0350016001402f80011bba12f47488dc91bb600ec6d38225015e0c6c03d401d9bba004c09f40178026) (ReplayFast.packedGroup 3 0x7400a800b003200cc6c0401d8022005c0348042802b004400b8069000200340058019003a002400f83eb073a17c400a8b4f00ee011c693816918790056008801700d2000400f800b000a003432d8019060a083c25e8a6715da3a440248e7b002a003c1fe8aef0ac62b942ab870e803f002c0028009002229dc1078bc6803b004400c800b00b2003400b8069000200cc0e68bc71cca2fe2006cdf3005a004400b80691712000400c800b041e12f408f8af109623804006832b00f5005e0088e09002e344400580191bda008c0178d8f041e12f45758e91000a00e401d8e0680330044005804d002e00746de8d110056)) (q (ReplayFast.packedGroup 2 0x2c00380a9000a000400b80190022002c55080db0fd60bfc021837b04723422003c0010022003c006400580020044005800700120014007800d19c5003e00880130036333a006cc89041e2a82000c01d0022005c0348001001a196c00c800b002a2fa46f7801f097a3a440078df11a8e00c46f4401f8022) (ReplayFast.packedGroup 1 0xb000202a400740018002006400580110006338c60f803f0065000e00080030022340c00c8005000e00e402c8bb0800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23427 : (runProg 6 (evenMask 217) (s23427,get4 s23427 0) p23427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h67 h73 h74 h85 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s23427 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5142,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u74 Z1350 74),(R (R Z6813 u54 54) u118 118),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2241 u75 75) u105 105),(R (R (R Z7394 u55 55) u61 61) u75 75),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3446,(R (R (R Z7836 u54 54) u61 61) u118 118),Z3446,Z3446⟩⟩,⟨⟨Z359,Z5337,Z359,Z359⟩,⟨(R u96 Z1547 96),(R Z6936 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2437 112),(R (R Z7488 u61 61) u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3697⟩,⟨⟨Z740,(R Z6043 u77 77),Z740,Z740⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z7064 u55 55) u75 75),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2873,(R (R Z7611 u37 37) u61 61),Z2873,Z2873⟩,Z4773⟩,⟨⟨Z1031,(R Z6498 u89 89),Z1031,Z1031⟩,⟨(R (R Z2001 u37 37) u55 55),Z7161,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R Z3184 u54 54),(R (R (R Z7749 u54 54) u105 105) u118 118),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z4979⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5197,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1395,Z6845,Z1395,Z1395⟩,⟨(R u112 Z2281 112),(R (R Z7419 u55 55) u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3498⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z5394,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨(R u32 Z1579 32),(R (R Z6966 u54 54) u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2479 112),Z7529,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3761⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6118,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1821,Z7089,Z1821,Z1821⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7689 u37 37) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4916⟩,⟨⟨(R u21 Z1101 21),(R Z6586 u55 55),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2027,(R (R (R Z7315 u54 54) u75 75) u118 118),Z2027,Z2027⟩,⟨Z3264,(R Z7768 u61 61),Z3264,Z3264⟩,Z5006⟩⟩,⟨⟨⟨Z247,Z5241,Z247,Z247⟩,⟨(R u96 Z1440 96),(R Z6867 u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2359 48),(R Z7450 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3560⟩,⟨⟨Z590,Z5666,Z590,Z590⟩,⟨(R u32 Z1629 32),Z6999,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2628,(R Z7550 u105 105),Z2628,Z2628⟩,Z3849⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R (R Z6278 u55 55) u75 75),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1857,(R (R Z7124 u55 55) u89 89),Z1857,Z1857⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7710 u37 37) u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4935⟩,⟨⟨Z1192,(R (R (R Z6676 u54 54) u55 55) u118 118),Z1192,Z1192⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7353 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3325,(R (R Z7789 u54 54) u118 118),Z3325,Z3325⟩,Z5058⟩⟩,⟨⟨⟨Z308,Z5269,Z308,Z308⟩,⟨(R Z1489 u61 61),Z6892,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2403 48),(R (R (R (R Z7469 u54 54) u77 77) u105 105) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3633⟩,⟨⟨(R Z643 u9 9),Z5860,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1654 96),(R Z7019 u105 105),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2675 u115 115),(R Z7589 u37 37),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3877⟩,⟨⟨Z993,(R Z6327 u77 77),Z993,Z993⟩,⟨Z1942,Z7143,Z1942,Z1942⟩,⟨Z3080,(R (R Z7731 u61 61) u89 89),Z3080,Z3080⟩,Z4951⟩,⟨⟨(R u96 Z1244 96),Z6745,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2180 74),(R (R Z7374 u37 37) u75 75),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3394,(R (R Z7813 u37 37) u55 55),Z3394,Z3394⟩,Z5077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5146,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1360,(R Z6830 u89 89),Z1360,Z1360⟩,⟨(R u48 Z2248 48),(R Z7402 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3452,(R (R (R (R Z7845 u54 54) u55 55) u61 61) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z379,Z5346,Z379,Z379⟩,⟨(R u96 Z1557 96),(R (R (R Z6941 u54 54) u77 77) u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2461 48),(R (R Z7496 u54 54) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3704⟩,⟨⟨Z748,Z6050,Z748,Z748⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7073 u77 77),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z2892 u118 118),(R (R Z7618 u54 54) u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z4779⟩,⟨⟨Z1041,(R (R (R Z6516 u54 54) u89 89) u118 118),Z1041,Z1041⟩,⟨Z2007,(R (R (R Z7166 u54 54) u61 61) u118 118),Z2007,Z2007⟩,⟨(R Z3234 u61 61),(R (R Z7754 u54 54) u118 118),(R Z3234 u61 61),(R Z3234 u61 61)⟩,Z4991⟩⟩,⟨⟨⟨Z187,Z5203,Z187,Z187⟩,⟨(R (R Z1409 u75 75) u89 89),Z6853,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2295,(R (R Z7434 u77 77) u89 89),Z2295,Z2295⟩,Z3505⟩,⟨⟨(R u74 Z501 74),Z5448,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1599 96),(R (R Z6985 u89 89) u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2483 112),(R (R Z7534 u54 54) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3793⟩,⟨⟨Z897,(R Z6154 u55 55),Z897,Z897⟩,⟨Z1827,Z7093,Z1827,Z1827⟩,⟨Z2985,(R (R Z7693 u55 55) u89 89),Z2985,Z2985⟩,Z4923⟩,⟨⟨(R Z1142 u85 85),(R Z6606 u37 37),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2048 48),(R Z7322 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7772 u37 37) u55 55),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5019⟩⟩,⟨⟨⟨Z261,Z5253,Z261,Z261⟩,⟨(R u96 Z1450 96),Z6872,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z7456 u54 54) u77 77) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3572⟩,⟨⟨(R Z616 u75 75),Z5710,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1642 32),(R (R Z7004 u54 54) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7557 u54 54) u55 55) u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3856⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6294 u77 77),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1864,(R Z7129 u37 37),Z1864,Z1864⟩,⟨Z3037,(R (R (R Z7714 u55 55) u89 89) u105 105),Z3037,Z3037⟩,Z4939⟩,⟨⟨(R Z1196 u85 85),(R (R Z6684 u54 54) u118 118),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2136,(R (R Z7358 u55 55) u75 75),Z2136,Z2136⟩,⟨Z3331,(R (R (R (R Z7798 u37 37) u54 54) u105 105) u118 118),Z3331,Z3331⟩,Z5062⟩⟩,⟨⟨⟨Z320,Z5274,Z320,Z320⟩,⟨Z1519,(R Z6897 u55 55),Z1519,Z1519⟩,⟨(R u48 Z2409 48),(R (R Z7475 u55 55) u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3642⟩,⟨⟨Z680,(R Z5966 u75 75),Z680,Z680⟩,⟨Z1727,Z7025,Z1727,Z1727⟩,⟨Z2821,Z7595,Z2821,Z2821⟩,Z3881⟩,⟨⟨Z1010,(R Z6344 u77 77),Z1010,Z1010⟩,⟨Z1954,(R (R (R Z7147 u37 37) u54 54) u118 118),Z1954,Z1954⟩,⟨Z3104,(R (R Z7736 u54 54) u118 118),Z3104,Z3104⟩,Z4966⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6776 u75 75),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2203,(R (R (R (R Z7378 u54 54) u75 75) u105 105) u118 118),Z2203,Z2203⟩,⟨Z3424,(R (R (R Z7818 u54 54) u105 105) u118 118),Z3424,Z3424⟩,Z5097⟩⟩⟩,⟨⟨⟨⟨Z141,Z5183,Z141,Z141⟩,⟨Z1371,(R (R (R Z6834 u54 54) u89 89) u118 118),Z1371,Z1371⟩,⟨(R u48 Z2260 48),(R (R Z7407 u55 55) u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3460,(R Z7849 u55 55),Z3460,Z3460⟩⟩,⟨⟨Z400,Z5358,Z400,Z400⟩,⟨(R u96 Z1561 96),Z6946,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2471 48),(R (R Z7514 u37 37) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3712⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R Z6074 u105 105),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R (R Z7077 u54 54) u77 77) u118 118),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2946,(R (R (R Z7623 u54 54) u55 55) u118 118),Z2946,Z2946⟩,Z4904⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),Z6557,(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨Z2016,(R (R Z7293 u75 75) u77 77),Z2016,Z2016⟩,⟨Z3249,(R (R Z7760 u54 54) u118 118),Z3249,Z3249⟩,Z4995⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5212,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1414 32),(R (R (R Z6858 u37 37) u54 54) u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2329,(R (R (R (R Z7439 u54 54) u77 77) u89 89) u118 118),Z2329,Z2329⟩,Z3524⟩,⟨⟨Z522,Z5537,Z522,Z522⟩,⟨(R u96 Z1603 96),(R Z6989 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z7540 u37 37),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,Z3823⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6242 u75 75),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1845,Z7104,Z1845,Z1845⟩,⟨Z2991,(R (R Z7697 u37 37) u89 89),Z2991,Z2991⟩,Z4927⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R Z6622 u37 37),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u112 Z2064 112),(R (R (R Z7327 u54 54) u75 75) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7777 u54 54) u105 105) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5031⟩⟩,⟨⟨⟨Z270,Z5261,Z270,Z270⟩,⟨(R u96 Z1457 96),(R (R Z6876 u54 54) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z7461 u37 37) u77 77) u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3614⟩,⟨⟨Z627,Z5720,Z627,Z627⟩,⟨(R u96 Z1646 96),(R Z7010 u37 37),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2666,(R Z7562 u55 55),Z2666,Z2666⟩,Z3861⟩,⟨⟨Z967,(R Z6310 u77 77),Z967,Z967⟩,⟨Z1870,(R Z7133 u55 55),Z1870,Z1870⟩,⟨(R Z3050 u115 115),(R Z7720 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4943⟩,⟨⟨(R u32 Z1218 32),(R (R Z6726 u54 54) u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2142,(R (R Z7363 u75 75) u105 105),Z2142,Z2142⟩,⟨Z3339,(R (R (R Z7802 u37 37) u61 61) u105 105),Z3339,Z3339⟩,Z5066⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5287,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1523 32),(R Z6923 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2429 112),(R (R (R (R Z7479 u54 54) u55 55) u77 77) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3649⟩,⟨⟨(R u74 Z714 74),Z6006,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R (R Z7030 u54 54) u61 61) u118 118),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7601 u55 55),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3886⟩,⟨⟨Z1018,(R Z6386 u55 55),Z1018,Z1018⟩,⟨Z1963,(R Z7152 u105 105),Z1963,Z1963⟩,⟨(R Z3153 u117 117),(R (R Z7741 u37 37) u105 105),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4970⟩,⟨⟨Z1309,(R (R (R Z6788 u54 54) u77 77) u118 118),Z1309,Z1309⟩,⟨Z2209,(R Z7385 u75 75),Z2209,Z2209⟩,⟨Z3430,(R (R (R Z7825 u54 54) u105 105) u118 118),Z3430,Z3430⟩,Z5116⟩⟩⟩,⟨⟨⟨⟨Z156,Z5193,Z156,Z156⟩,⟨Z1376,(R Z6840 u37 37),Z1376,Z1376⟩,⟨(R u112 Z2274 112),(R Z7414 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3489⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z5368,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u32 Z1575 32),(R (R Z6954 u54 54) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2475 112),(R Z7523 u37 37),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3756⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6094,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7085,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2965,Z7630,Z2965,Z2965⟩,Z4910⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z6574 u105 105),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2020,(R (R Z7304 u75 75) u77 77),Z2020,Z2020⟩,⟨Z3254,(R Z7764 u55 55),Z3254,Z3254⟩,Z5000⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5225,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1426 32),(R Z6863 u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2348,(R (R Z7446 u77 77) u105 105),Z2348,Z2348⟩,Z3542⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5611,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1607 96),(R Z6994 u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2556 113),(R (R Z7545 u37 37) u61 61),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3831⟩,⟨⟨Z924,(R (R Z6262 u37 37) u75 75),Z924,Z924⟩,⟨Z1852,(R (R Z7120 u37 37) u89 89),Z1852,Z1852⟩,⟨Z3005,(R (R (R Z7705 u37 37) u89 89) u105 105),Z3005,Z3005⟩,Z4931⟩,⟨⟨(R u21 Z1160 21),(R (R Z6638 u55 55) u105 105),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2071 112),(R (R (R Z7345 u37 37) u75 75) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3320,(R (R Z7782 u54 54) u118 118),Z3320,Z3320⟩,Z5036⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5265,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1472,(R (R Z6880 u55 55) u61 61),Z1472,Z1472⟩,⟨(R u112 Z2389 112),(R (R Z7465 u37 37) u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3618⟩,⟨⟨Z634,Z5744,Z634,Z634⟩,⟨(R u96 Z1650 96),(R Z7014 u37 37),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2671,(R Z7566 u61 61),Z2671,Z2671⟩,Z3868⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z6318 u37 37) u77 77),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7137 u37 37),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z3061,(R (R (R Z7724 u54 54) u89 89) u118 118),Z3061,Z3061⟩,Z4947⟩,⟨⟨(R u96 Z1236 96),(R Z6737 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2162 u10 10),(R (R (R Z7370 u37 37) u75 75) u105 105),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3375,(R (R (R Z7809 u37 37) u54 54) u118 118),Z3375,Z3375⟩,Z5070⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5304,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1533 32),(R Z6929 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2433 112),(R (R Z7484 u55 55) u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3677⟩,⟨⟨Z735,(R Z6026 u61 61),Z735,Z735⟩,⟨Z1750,(R Z7059 u75 75),Z1750,Z1750⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z7606 u37 37),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z4751⟩,⟨⟨Z1025,(R Z6423 u105 105),Z1025,Z1025⟩,⟨(R Z1976 u118 118),(R Z7156 u105 105),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3158,(R Z7745 u37 37),Z3158,Z3158⟩,Z4974⟩,⟨⟨(R Z1328 u10 10),Z6800,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R (R Z2237 u75 75) u105 105),(R (R (R Z7390 u54 54) u75 75) u118 118),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3437,(R Z7830 u105 105),Z3437,Z3437⟩,Z5133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z5143,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1351,Z6815,Z1351,Z1351⟩,⟨Z2242,(R Z7395 u75 75),Z2242,Z2242⟩,⟨Z3447,(R Z7838 u55 55),Z3447,Z3447⟩⟩,⟨⟨Z360,Z5340,Z360,Z360⟩,⟨(R u96 Z1548 96),(R Z6937 u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2453,(R Z7490 u89 89),Z2453,Z2453⟩,Z3699⟩,⟨⟨Z741,(R Z6044 u77 77),Z741,Z741⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z7065 u75 75),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2876,(R (R (R Z7613 u54 54) u105 105) u118 118),Z2876,Z2876⟩,Z4774⟩,⟨⟨Z1036,(R (R Z6506 u89 89) u105 105),Z1036,Z1036⟩,⟨(R Z2002 u55 55),(R (R (R Z7163 u54 54) u55 55) u118 118),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z3208 u118 118),(R (R Z7750 u55 55) u105 105),(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z4981⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5198,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1404,(R Z6847 u61 61),Z1404,Z1404⟩,⟨(R u112 Z2285 112),(R Z7420 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3500⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z5397,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨(R u32 Z1580 32),(R Z6982 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2480 112),(R Z7530 u61 61),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3762⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6134,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1822,(R (R Z7090 u54 54) u118 118),Z1822,Z1822⟩,⟨Z2978,(R (R Z7690 u89 89) u105 105),Z2978,Z2978⟩,Z4920⟩,⟨⟨(R Z1121 u54 54),Z6593,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2028,(R (R Z7316 u55 55) u75 75),Z2028,Z2028⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7769 u37 37) u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5007⟩⟩,⟨⟨⟨Z258,Z5242,Z258,Z258⟩,⟨(R u96 Z1444 96),(R (R Z6869 u54 54) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2360 48),(R Z7451 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3561⟩,⟨⟨(R Z591 u10 10),Z5667,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1635 32),(R Z7000 u61 61),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2645,(R (R Z7552 u54 54) u118 118),Z2645,Z2645⟩,Z3852⟩,⟨⟨Z936,(R Z6282 u75 75),Z936,Z936⟩,⟨Z1858,(R Z7125 u89 89),Z1858,Z1858⟩,⟨Z3031,(R (R (R Z7711 u37 37) u61 61) u89 89),Z3031,Z3031⟩,Z4936⟩,⟨⟨Z1193,(R (R Z6678 u54 54) u118 118),Z1193,Z1193⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7354 u37 37) u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3326,(R (R (R Z7790 u54 54) u61 61) u118 118),Z3326,Z3326⟩,Z5059⟩⟩,⟨⟨⟨Z309,Z5270,Z309,Z309⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z6894 u105 105),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2404 48),(R (R (R Z7470 u55 55) u77 77) u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3637⟩,⟨⟨(R Z644 u9 9),Z5883,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1655 96),(R Z7020 u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2676 u115 115),(R (R Z7592 u54 54) u118 118),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3878⟩,⟨⟨Z995,(R (R (R Z6330 u54 54) u77 77) u118 118),Z995,Z995⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z7144 u61 61),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z3100,(R Z7733 u37 37),Z3100,Z3100⟩,Z4952⟩,⟨⟨(R u96 Z1245 96),(R (R Z6771 u37 37) u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2182 74),(R (R Z7375 u37 37) u75 75),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3395,(R (R (R Z7814 u37 37) u55 55) u61 61),Z3395,Z3395⟩,Z5078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5147,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1362,(R (R Z6831 u37 37) u89 89),Z1362,Z1362⟩,⟨(R u48 Z2249 48),(R (R Z7403 u37 37) u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3454,(R (R Z7846 u54 54) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z380,Z5353,Z380,Z380⟩,⟨(R u96 Z1558 96),(R (R Z6942 u55 55) u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2463 48),Z7498,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3706⟩,⟨⟨Z749,(R Z6058 u89 89),Z749,Z749⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7074 u37 37) u77 77),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2921 113),Z7620,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4843⟩,⟨⟨(R u21 Z1044 21),(R Z6526 u89 89),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2009,(R Z7167 u55 55),Z2009,Z2009⟩,⟨(R (R Z3235 u55 55) u61 61),(R Z7755 u55 55),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩,Z4992⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5205,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1410 u75 75) u89 89),Z6854,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2302,(R (R Z7435 u77 77) u89 89),Z2302,Z2302⟩,Z3506⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5459,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1600 96),(R Z6986 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2485 112),Z7536,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3794⟩,⟨⟨Z900,Z6162,Z900,Z900⟩,⟨Z1828,Z7098,Z1828,Z1828⟩,⟨Z2988,(R Z7694 u89 89),Z2988,Z2988⟩,Z4924⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R (R Z6609 u37 37) u54 54) u118 118),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u48 Z2050 48),(R (R Z7324 u37 37) u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7773 u37 37),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5020⟩⟩,⟨⟨⟨Z262,Z5258,Z262,Z262⟩,⟨(R u96 Z1451 96),(R Z6873 u61 61),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2364 48),(R Z7458 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3589⟩,⟨⟨Z621,Z5711,Z621,Z621⟩,⟨(R u96 Z1643 96),Z7006,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7558 u54 54) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3857⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6296 u77 77),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1865,(R Z7130 u105 105),Z1865,Z1865⟩,⟨(R Z3046 u115 115),(R (R Z7716 u89 89) u105 105),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4940⟩,⟨⟨(R Z1198 u85 85),(R (R (R Z6686 u54 54) u61 61) u118 118),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2138,(R Z7359 u75 75),Z2138,Z2138⟩,⟨Z3333,(R (R (R Z7799 u37 37) u55 55) u105 105),Z3333,Z3333⟩,Z5063⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5275,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1520 32),Z6899,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2410 48),(R Z7476 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3644⟩,⟨⟨(R Z692 u10 10),Z5974,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1730,(R (R (R Z7027 u54 54) u55 55) u118 118),Z1730,Z1730⟩,⟨Z2822,(R Z7596 u61 61),Z2822,Z2822⟩,Z3882⟩,⟨⟨Z1015,Z6366,Z1015,Z1015⟩,⟨Z1955,(R Z7149 u37 37),Z1955,Z1955⟩,⟨Z3138,(R Z7737 u55 55),Z3138,Z3138⟩,Z4967⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6780 u77 77),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2204,(R (R (R Z7379 u55 55) u75 75) u105 105),Z2204,Z2204⟩,⟨Z3425,(R (R Z7819 u55 55) u105 105),Z3425,Z3425⟩,Z5100⟩⟩⟩,⟨⟨⟨⟨Z152,Z5184,Z152,Z152⟩,⟨Z1372,(R (R Z6835 u55 55) u89 89),Z1372,Z1372⟩,⟨(R u48 Z2261 48),(R Z7409 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3465,(R (R Z7851 u55 55) u61 61),Z3465,Z3465⟩⟩,⟨⟨Z401,Z5360,Z401,Z401⟩,⟨Z1572,(R Z6948 u89 89),Z1572,Z1572⟩,⟨(R u112 Z2472 112),(R Z7516 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3713⟩,⟨⟨Z777,(R Z6076 u105 105),Z777,Z777⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7079 u77 77),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2958,(R (R Z7625 u54 54) u118 118),Z2958,Z2958⟩,Z4905⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),Z6559,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨Z2017,(R (R Z7301 u75 75) u77 77),Z2017,Z2017⟩,⟨Z3251,(R (R Z7761 u54 54) u118 118),Z3251,Z3251⟩,Z4996⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5216,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1419 32),(R Z6860 u37 37),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2335,(R (R Z7441 u77 77) u89 89),Z2335,Z2335⟩,Z3525⟩,⟨⟨Z531,Z5543,Z531,Z531⟩,⟨(R u96 Z1604 96),(R Z6990 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2550 113),(R (R (R Z7541 u37 37) u54 54) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3827⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R Z6250 u75 75) u89 89),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1846,(R Z7106 u61 61),Z1846,Z1846⟩,⟨Z2996,(R (R (R Z7700 u54 54) u89 89) u118 118),Z2996,Z2996⟩,Z4928⟩,⟨⟨(R Z1147 u118 118),(R (R Z6628 u37 37) u61 61),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2065 112),(R (R Z7328 u55 55) u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3317,(R (R Z7778 u55 55) u105 105),Z3317,Z3317⟩,Z5033⟩⟩,⟨⟨⟨Z289,Z5262,Z289,Z289⟩,⟨(R u96 Z1458 96),(R (R (R Z6877 u54 54) u61 61) u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2378 112),(R (R Z7462 u37 37) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3615⟩,⟨⟨Z628,Z5727,Z628,Z628⟩,⟨(R u96 Z1647 96),(R (R (R Z7011 u37 37) u54 54) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2667,(R (R Z7563 u55 55) u61 61),Z2667,Z2667⟩,Z3863⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6311 u77 77),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1899,Z7134,Z1899,Z1899⟩,⟨(R Z3051 u115 115),(R Z7721 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4944⟩,⟨⟨(R u32 Z1221 32),(R Z6727 u55 55),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2144,(R (R (R Z7365 u54 54) u75 75) u118 118),Z2144,Z2144⟩,⟨Z3341,(R (R (R Z7803 u37 37) u54 54) u118 118),Z3341,Z3341⟩,Z5067⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5293,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1530 32),(R (R Z6924 u37 37) u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2430 112),(R (R (R Z7480 u54 54) u77 77) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3651⟩,⟨⟨(R u74 Z715 74),(R (R Z6010 u54 54) u118 118),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7054 u75 75),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R (R Z2835 u115 115) u117 117),Z7602,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z4734⟩,⟨⟨Z1019,Z6410,Z1019,Z1019⟩,⟨Z1968,(R (R (R Z7153 u54 54) u105 105) u118 118),Z1968,Z1968⟩,⟨(R Z3155 u117 117),(R Z7742 u37 37),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4971⟩,⟨⟨Z1311,(R Z6790 u77 77),Z1311,Z1311⟩,⟨Z2223,(R Z7386 u75 75),Z2223,Z2223⟩,⟨Z3433,(R (R (R (R Z7826 u54 54) u61 61) u105 105) u118 118),Z3433,Z3433⟩,Z5122⟩⟩⟩,⟨⟨⟨⟨Z158,Z5194,Z158,Z158⟩,⟨Z1379,(R Z6841 u105 105),Z1379,Z1379⟩,⟨(R u112 Z2275 112),(R (R Z7415 u37 37) u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3493⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5375,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u32 Z1576 32),Z6956,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2476 112),(R (R Z7526 u54 54) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3758⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6098 u61 61),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,Z7086,Z1818,Z1818⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7631 u61 61),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4911⟩,⟨⟨Z1095,(R (R Z6581 u54 54) u118 118),Z1095,Z1095⟩,⟨Z2022,(R (R Z7305 u75 75) u77 77),Z2022,Z2022⟩,⟨Z3260,(R (R Z7765 u55 55) u61 61),Z3260,Z3260⟩,Z5001⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5230,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1430 32),(R (R (R Z6864 u54 54) u105 105) u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2349 48),(R Z7447 u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3553⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5612,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1608 96),(R (R Z6996 u54 54) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2557 113),(R (R (R Z7547 u54 54) u105 105) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3832⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z6266 u75 75) u105 105),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1853,(R (R Z7121 u89 89) u105 105),Z1853,Z1853⟩,⟨Z3006,(R (R Z7706 u37 37) u89 89),Z3006,Z3006⟩,Z4932⟩,⟨⟨(R u21 Z1162 21),(R Z6646 u105 105),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u112 Z2073 112),(R (R (R Z7346 u75 75) u89 89) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3321,Z7785,Z3321,Z3321⟩,Z5044⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5266,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1478,Z6881,Z1478,Z1478⟩,⟨(R u112 Z2390 112),(R (R Z7466 u37 37) u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3619⟩,⟨⟨Z638,Z5745,Z638,Z638⟩,⟨(R u96 Z1651 96),(R Z7016 u105 105),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2672,(R Z7578 u89 89),Z2672,Z2672⟩,Z3873⟩,⟨⟨Z989,(R (R Z6322 u77 77) u105 105),Z989,Z989⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z7138 u105 105),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z3075,(R (R (R Z7725 u54 54) u89 89) u118 118),Z3075,Z3075⟩,Z4948⟩,⟨⟨(R u96 Z1238 96),(R Z6740 u37 37),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2176,(R (R Z7371 u37 37) u75 75),Z2176,Z2176⟩,⟨Z3384,(R (R (R Z7810 u37 37) u54 54) u118 118),Z3384,Z3384⟩,Z5071⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5305,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1534 32),(R Z6932 u77 77),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2434 112),(R (R (R Z7485 u55 55) u61 61) u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3680⟩,⟨⟨Z736,Z6030,Z736,Z736⟩,⟨Z1755,(R (R Z7060 u37 37) u75 75),Z1755,Z1755⟩,⟨(R Z2865 u55 55),(R (R (R Z7607 u37 37) u54 54) u118 118),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4757⟩,⟨⟨Z1028,(R Z6434 u55 55),Z1028,Z1028⟩,⟨Z1977,(R (R Z7158 u54 54) u118 118),Z1977,Z1977⟩,⟨(R (R Z3180 u54 54) u61 61),(R Z7746 u37 37),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩,Z4976⟩,⟨⟨(R Z1333 u10 10),(R (R Z6801 u54 54) u118 118),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R (R (R Z7391 u54 54) u61 61) u75 75) u118 118),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3439,(R (R (R Z7833 u54 54) u55 55) u118 118),Z3439,Z3439⟩,Z5138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5144,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u74 Z1353 74),Z6816,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2243 48),(R Z7398 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3449,(R (R (R Z7843 u54 54) u55 55) u118 118),Z3449,Z3449⟩⟩,⟨⟨Z377,Z5342,Z377,Z377⟩,⟨(R u96 Z1549 96),(R (R Z6939 u77 77) u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2457 48),Z7491,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3701⟩,⟨⟨Z742,Z6046,Z742,Z742⟩,⟨Z1765,(R Z7068 u77 77),Z1765,Z1765⟩,⟨(R Z2890 u118 118),(R (R Z7614 u55 55) u105 105),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z4775⟩,⟨⟨Z1037,(R Z6510 u89 89),Z1037,Z1037⟩,⟨Z2004,(R (R Z7164 u54 54) u118 118),Z2004,Z2004⟩,⟨(R Z3210 u118 118),(R Z7751 u105 105),(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z4983⟩⟩,⟨⟨⟨Z185,Z5199,Z185,Z185⟩,⟨(R (R Z1407 u75 75) u89 89),(R Z6848 u37 37),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2286 112),(R Z7421 u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3501⟩,⟨⟨(R u74 Z497 74),Z5403,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1581 32),(R Z6983 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2481 112),(R Z7531 u37 37),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3763⟩,⟨⟨Z883,(R Z6142 u105 105),Z883,Z883⟩,⟨Z1824,(R Z7091 u55 55),Z1824,Z1824⟩,⟨Z2979,(R Z7691 u89 89),Z2979,Z2979⟩,Z4921⟩,⟨⟨Z1133,Z6594,Z1133,Z1133⟩,⟨(R u48 Z2035 48),(R Z7317 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7770 u37 37),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5013⟩⟩,⟨⟨⟨Z259,Z5247,Z259,Z259⟩,⟨(R u96 Z1445 96),(R Z6870 u55 55),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2361 48),(R (R Z7452 u61 61) u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3564⟩,⟨⟨(R u74 Z605 74),Z5674,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1638 32),(R Z7002 u105 105),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2646,Z7555,Z2646,Z2646⟩,Z3854⟩,⟨⟨Z941,(R Z6286 u75 75),Z941,Z941⟩,⟨Z1859,(R Z7126 u89 89),Z1859,Z1859⟩,⟨Z3032,(R (R Z7712 u89 89) u105 105),Z3032,Z3032⟩,Z4937⟩,⟨⟨Z1194,(R (R Z6680 u54 54) u118 118),Z1194,Z1194⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7355 u75 75) u105 105),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3327,Z7794,Z3327,Z3327⟩,Z5060⟩⟩,⟨⟨⟨Z310,Z5271,Z310,Z310⟩,⟨(R (R Z1515 u77 77) u89 89),Z6895,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2405 48),(R (R Z7471 u77 77) u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3639⟩,⟨⟨Z671,(R Z5951 u61 61),Z671,Z671⟩,⟨(R u96 Z1658 96),(R (R Z7022 u54 54) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2678 u115 115),(R Z7593 u55 55),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3879⟩,⟨⟨Z999,(R (R Z6334 u55 55) u77 77),Z999,Z999⟩,⟨(R Z1950 u54 54),(R (R Z7145 u37 37) u105 105),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3101,(R Z7734 u105 105),Z3101,Z3101⟩,Z4958⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z6774 u54 54) u75 75) u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2183 u105 105),(R (R (R Z7376 u37 37) u61 61) u75 75),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3397,(R Z7815 u37 37),Z3397,Z3397⟩,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5160,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1363,(R (R Z6832 u89 89) u105 105),Z1363,Z1363⟩,⟨(R u48 Z2254 48),(R (R Z7404 u77 77) u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3455,(R (R (R Z7847 u54 54) u61 61) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z391,Z5355,Z391,Z391⟩,⟨(R u96 Z1559 96),(R Z6943 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2466 48),Z7499,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3707⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z6066,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7075 u77 77) u105 105),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2924 113),Z7621,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4854⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),(R Z6539 u37 37),(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨Z2014,(R (R Z7169 u55 55) u61 61),Z2014,Z2014⟩,⟨(R Z3236 u55 55),Z7756,(R Z3236 u55 55),(R Z3236 u55 55)⟩,Z4993⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5208,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1412 u75 75) u89 89),(R (R Z6856 u37 37) u105 105),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2308,(R (R (R Z7436 u37 37) u77 77) u89 89),Z2308,Z2308⟩,Z3512⟩,⟨⟨Z518,Z5496,Z518,Z518⟩,⟨(R u96 Z1601 96),(R (R (R Z6987 u54 54) u89 89) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2487 112),Z7537,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3799⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6234 u75 75) u77 77),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1834,(R (R Z7102 u54 54) u118 118),Z1834,Z1834⟩,⟨Z2989,(R Z7695 u89 89),Z2989,Z2989⟩,Z4925⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R (R (R Z6611 u37 37) u54 54) u118 118),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u112 Z2058 112),(R (R Z7325 u75 75) u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7774 u37 37),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5029⟩⟩,⟨⟨⟨Z263,Z5259,Z263,Z263⟩,⟨(R u96 Z1452 96),(R (R (R Z6874 u54 54) u55 55) u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2375 112),(R Z7459 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3591⟩,⟨⟨Z622,Z5712,Z622,Z622⟩,⟨(R u96 Z1644 96),Z7007,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7559 u54 54) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3859⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6305 u77 77) u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1866,Z7131,Z1866,Z1866⟩,⟨(R Z3047 u115 115),(R (R (R Z7718 u54 54) u89 89) u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4941⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z6688 u54 54) u61 61) u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2139,(R Z7360 u75 75),Z2139,Z2139⟩,⟨Z3335,(R (R Z7800 u37 37) u105 105),Z3335,Z3335⟩,Z5064⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5279,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1521 32),(R (R Z6921 u75 75) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2411 48),(R Z7477 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3645⟩,⟨⟨(R Z693 u10 10),(R Z5986 u89 89),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7028 u54 54) u118 118),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2823,(R Z7597 u37 37),Z2823,Z2823⟩,Z3884⟩,⟨⟨Z1016,(R Z6374 u105 105),Z1016,Z1016⟩,⟨Z1957,(R Z7150 u37 37),Z1957,Z1957⟩,⟨Z3143,Z7738,Z3143,Z3143⟩,Z4968⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6785 u37 37) u77 77),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2205,(R (R Z7381 u75 75) u105 105),Z2205,Z2205⟩,⟨Z3427,(R (R (R (R Z7823 u54 54) u55 55) u105 105) u118 118),Z3427,Z3427⟩,Z5104⟩⟩⟩,⟨⟨⟨⟨Z153,Z5185,Z153,Z153⟩,⟨Z1374,(R Z6836 u89 89),Z1374,Z1374⟩,⟨(R u112 Z2269 112),(R (R Z7410 u61 61) u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3467⟩,⟨⟨Z403,Z5363,Z403,Z403⟩,⟨(R u32 Z1573 32),Z6949,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2473 112),(R (R (R Z7517 u54 54) u89 89) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3715⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6078,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7081 u61 61) u77 77),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2959,(R (R (R Z7626 u54 54) u61 61) u118 118),Z2959,Z2959⟩,Z4907⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),Z6562,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨Z2018,(R (R (R (R Z7302 u54 54) u75 75) u77 77) u118 118),Z2018,Z2018⟩,⟨Z3252,(R (R (R Z7762 u54 54) u61 61) u118 118),Z3252,Z3252⟩,Z4997⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5217,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1420 32),(R Z6861 u37 37),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2343 u77 77) u105 105),(R (R (R Z7443 u61 61) u77 77) u89 89),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3531⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5603,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1605 96),(R (R Z6991 u61 61) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2551 113),(R Z7543 u37 37),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3829⟩,⟨⟨Z920,(R Z6254 u75 75),Z920,Z920⟩,⟨Z1847,(R Z7118 u89 89),Z1847,Z1847⟩,⟨Z2998,(R (R Z7701 u55 55) u89 89),Z2998,Z2998⟩,Z4929⟩,⟨⟨Z1148,(R (R (R Z6634 u54 54) u105 105) u118 118),Z1148,Z1148⟩,⟨(R u112 Z2067 112),(R Z7329 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3318,(R Z7779 u105 105),Z3318,Z3318⟩,Z5034⟩⟩,⟨⟨⟨Z293,Z5263,Z293,Z293⟩,⟨Z1466,(R Z6878 u55 55),Z1466,Z1466⟩,⟨(R u112 Z2385 112),(R (R (R (R Z7463 u37 37) u54 54) u77 77) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3616⟩,⟨⟨Z632,Z5733,Z632,Z632⟩,⟨(R u96 Z1648 96),(R (R Z7012 u37 37) u55 55),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2669,Z7564,Z2669,Z2669⟩,Z3864⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6312 u77 77),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1918 u97 97) u117 117),Z7135,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z3052,(R (R Z7722 u61 61) u89 89),Z3052,Z3052⟩,Z4945⟩,⟨⟨(R u96 Z1229 96),(R Z6732 u75 75),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2158 u10 10),(R Z7367 u75 75),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3351,(R Z7806 u37 37),Z3351,Z3351⟩,Z5068⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5298,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1531 32),(R Z6926 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z7481 u54 54) u77 77) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3656⟩,⟨⟨(R Z721 u77 77),Z6018,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z7057 u75 75) u89 89),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R (R Z2836 u115 115) u117 117),Z7603,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z4739⟩,⟨⟨Z1021,Z6414,Z1021,Z1021⟩,⟨(R Z1971 u118 118),(R (R Z7154 u55 55) u105 105),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z3156 u117 117),(R (R (R Z7743 u37 37) u54 54) u118 118),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4972⟩,⟨⟨Z1314,(R Z6791 u77 77),Z1314,Z1314⟩,⟨Z2232,(R (R (R (R Z7388 u54 54) u55 55) u75 75) u118 118),Z2232,Z2232⟩,⟨Z3434,(R (R Z7827 u55 55) u105 105),Z3434,Z3434⟩,Z5127⟩⟩⟩,⟨⟨⟨⟨Z159,Z5195,Z159,Z159⟩,⟨Z1380,(R (R Z6843 u54 54) u118 118),Z1380,Z1380⟩,⟨(R u112 Z2279 112),(R Z7417 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3495⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z5379,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u32 Z1577 32),Z6957,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2477 112),(R Z7527 u55 55),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3759⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6106 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1819,(R Z7087 u37 37),Z1819,Z1819⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7632 u61 61),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4913⟩,⟨⟨(R u21 Z1096 21),(R (R Z6582 u54 54) u118 118),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2024,(R (R (R Z7306 u61 61) u75 75) u77 77),Z2024,Z2024⟩,⟨Z3261,Z7766,Z3261,Z3261⟩,Z5002⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5236,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1431 32),(R (R Z6865 u55 55) u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z7448 u54 54) u77 77) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3555⟩,⟨⟨Z565,Z5658,Z565,Z565⟩,⟨Z1624,(R Z6997 u55 55),Z1624,Z1624⟩,⟨(R u113 Z2558 113),(R (R Z7548 u55 55) u105 105),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3842⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6270 u75 75),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1854,(R Z7122 u89 89),Z1854,Z1854⟩,⟨Z3018,(R (R (R (R Z7707 u37 37) u54 54) u89 89) u118 118),Z3018,Z3018⟩,Z4933⟩,⟨⟨(R Z1173 u55 55),(R (R Z6654 u54 54) u118 118),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2074 112),(R (R Z7347 u75 75) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3322,(R (R (R Z7787 u54 54) u55 55) u118 118),Z3322,Z3322⟩,Z5046⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5267,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u21 Z1480 21),(R Z6890 u89 89),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2401,(R (R (R Z7467 u37 37) u61 61) u77 77),Z2401,Z2401⟩,Z3620⟩,⟨⟨(R Z639 u9 9),Z5746,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1652 96),(R (R (R Z7017 u54 54) u105 105) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2673,(R Z7582 u89 89),Z2673,Z2673⟩,Z3874⟩,⟨⟨Z990,(R (R Z6323 u77 77) u105 105),Z990,Z990⟩,⟨Z1924,(R (R Z7140 u54 54) u118 118),Z1924,Z1924⟩,⟨Z3077,(R (R (R (R Z7726 u54 54) u61 61) u89 89) u118 118),Z3077,Z3077⟩,Z4949⟩,⟨⟨(R u96 Z1241 96),(R Z6741 u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2177 74),(R (R (R (R Z7372 u37 37) u54 54) u75 75) u118 118),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3385,(R (R (R (R Z7811 u37 37) u54 54) u61 61) u118 118),Z3385,Z3385⟩,Z5072⟩⟩,⟨⟨⟨Z353,Z5306,Z353,Z353⟩,⟨(R u32 Z1535 32),(R Z6933 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2435 112),(R Z7486 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3683⟩,⟨⟨Z737,(R Z6038 u75 75),Z737,Z737⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7062 u75 75),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R Z2866 u54 54),(R Z7609 u37 37),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z4763⟩,⟨⟨Z1029,Z6442,Z1029,Z1029⟩,⟨Z1984,(R Z7159 u55 55),Z1984,Z1984⟩,⟨(R Z3181 u61 61),(R (R Z7747 u37 37) u61 61),(R Z3181 u61 61),(R Z3181 u61 61)⟩,Z4977⟩,⟨⟨(R u74 Z1347 74),Z6804,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2239 u75 75) u105 105),(R (R Z7392 u55 55) u75 75),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3443,(R (R Z7834 u54 54) u118 118),Z3443,Z3443⟩,Z5140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5145,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1355 u89 89),(R Z6829 u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2247 48),(R Z7401 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3451,(R (R (R Z7844 u54 54) u55 55) u118 118),Z3451,Z3451⟩⟩,⟨⟨Z378,Z5344,Z378,Z378⟩,⟨(R u96 Z1556 96),(R Z6940 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2458 48),Z7492,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3703⟩,⟨⟨Z747,Z6048,Z747,Z747⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7071 u77 77) u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2891,(R Z7616 u105 105),Z2891,Z2891⟩,Z4778⟩,⟨⟨Z1040,(R (R (R Z6514 u54 54) u89 89) u118 118),Z1040,Z1040⟩,⟨Z2006,(R (R Z7165 u54 54) u118 118),Z2006,Z2006⟩,⟨Z3211,(R Z7752 u105 105),Z3211,Z3211⟩,Z4985⟩⟩,⟨⟨⟨Z186,Z5201,Z186,Z186⟩,⟨(R Z1408 u89 89),(R (R Z6851 u54 54) u118 118),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2287 112),(R (R Z7422 u61 61) u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3503⟩,⟨⟨(R u74 Z498 74),Z5405,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1582 32),(R (R Z6984 u37 37) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2482 112),(R Z7532 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3764⟩,⟨⟨Z894,(R (R Z6150 u54 54) u118 118),Z894,Z894⟩,⟨Z1826,Z7092,Z1826,Z1826⟩,⟨Z2984,(R (R (R Z7692 u54 54) u89 89) u118 118),Z2984,Z2984⟩,Z4922⟩,⟨⟨Z1138,Z6595,Z1138,Z1138⟩,⟨(R u48 Z2039 48),(R Z7318 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7771 u37 37) u54 54) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5018⟩⟩,⟨⟨⟨Z260,Z5252,Z260,Z260⟩,⟨(R u96 Z1446 96),Z6871,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2362 48),(R Z7455 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3566⟩,⟨⟨(R u74 Z606 74),Z5695,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1639 32),Z7003,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2648,(R Z7556 u61 61),Z2648,Z2648⟩,Z3855⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z6290 u61 61) u75 75),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1860,Z7128,Z1860,Z1860⟩,⟨Z3035,(R (R (R (R Z7713 u54 54) u89 89) u105 105) u118 118),Z3035,Z3035⟩,Z4938⟩,⟨⟨(R Z1195 u85 85),(R (R Z6682 u54 54) u118 118),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7357 u54 54) u75 75) u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3328,(R (R Z7797 u37 37) u105 105),Z3328,Z3328⟩,Z5061⟩⟩,⟨⟨⟨Z315,Z5272,Z315,Z315⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R Z6896 u54 54) u118 118),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2407 48),(R (R (R Z7474 u54 54) u77 77) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3641⟩,⟨⟨Z679,Z5954,Z679,Z679⟩,⟨Z1712,Z7024,Z1712,Z1712⟩,⟨(R Z2679 u115 115),Z7594,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3880⟩,⟨⟨Z1005,(R Z6342 u77 77),Z1005,Z1005⟩,⟨Z1951,(R Z7146 u37 37),Z1951,Z1951⟩,⟨Z3103,Z7735,Z3103,Z3103⟩,Z4960⟩,⟨⟨Z1255,(R (R Z6775 u55 55) u75 75),Z1255,Z1255⟩,⟨Z2189,(R (R Z7377 u75 75) u105 105),Z2189,Z2189⟩,⟨Z3399,(R (R Z7817 u37 37) u61 61),Z3399,Z3399⟩,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5167,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1370,(R Z6833 u89 89),Z1370,Z1370⟩,⟨(R u48 Z2255 48),(R (R (R Z7406 u54 54) u77 77) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3456,(R (R (R Z7848 u54 54) u61 61) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z392,Z5356,Z392,Z392⟩,⟨(R u96 Z1560 96),(R Z6944 u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2467 48),(R Z7500 u61 61),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3708⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R Z6070 u37 37),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1796,(R Z7076 u77 77),Z1796,Z1796⟩,⟨(R u113 Z2930 113),(R Z7622 u61 61),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4891⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),(R (R Z6550 u54 54) u118 118),(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨Z2015,Z7170,Z2015,Z2015⟩,⟨Z3248,(R (R (R Z7759 u54 54) u55 55) u118 118),Z3248,Z3248⟩,Z4994⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5211,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1413,(R Z6857 u37 37),Z1413,Z1413⟩,⟨(R (R Z2316 u37 37) u61 61),(R (R Z7438 u77 77) u89 89),(R (R Z2316 u37 37) u61 61),(R (R Z2316 u37 37) u61 61)⟩,Z3521⟩,⟨⟨Z519,Z5536,Z519,Z519⟩,⟨(R u96 Z1602 96),(R (R Z6988 u55 55) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2508 113),(R (R Z7539 u37 37) u105 105),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3800⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6238 u75 75),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1843,(R Z7103 u55 55),Z1843,Z1843⟩,⟨Z2990,(R (R Z7696 u61 61) u89 89),Z2990,Z2990⟩,Z4926⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6619 u37 37),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2061 112),(R Z7326 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7775 u37 37) u61 61),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5030⟩⟩,⟨⟨⟨Z265,Z5260,Z265,Z265⟩,⟨(R u96 Z1456 96),(R (R Z6875 u54 54) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2376 112),(R (R Z7460 u61 61) u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3613⟩,⟨⟨Z626,Z5714,Z626,Z626⟩,⟨(R u96 Z1645 96),(R (R Z7009 u37 37) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2665,(R (R (R Z7560 u54 54) u61 61) u118 118),Z2665,Z2665⟩,Z3860⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6307 u77 77) u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1869,(R (R Z7132 u54 54) u118 118),Z1869,Z1869⟩,⟨(R Z3049 u115 115),(R (R Z7719 u55 55) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4942⟩,⟨⟨(R u32 Z1215 32),Z6722,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2141,(R (R Z7362 u37 37) u75 75),Z2141,Z2141⟩,⟨Z3337,(R (R Z7801 u37 37) u105 105),Z3337,Z3337⟩,Z5065⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5280,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1522 32),(R Z6922 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2428 112),(R (R Z7478 u61 61) u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3647⟩,⟨⟨(R Z697 u10 10),(R Z6002 u105 105),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1734 u33 33),(R (R Z7029 u54 54) u118 118),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2833,(R (R Z7600 u54 54) u118 118),Z2833,Z2833⟩,Z3885⟩,⟨⟨Z1017,(R (R Z6382 u54 54) u118 118),Z1017,Z1017⟩,⟨Z1959,(R (R Z7151 u37 37) u61 61),Z1959,Z1959⟩,⟨(R Z3152 u117 117),Z7739,(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4969⟩,⟨⟨Z1307,(R (R Z6786 u77 77) u105 105),Z1307,Z1307⟩,⟨Z2208,(R (R (R Z7383 u54 54) u75 75) u118 118),Z2208,Z2208⟩,⟨Z3428,(R (R (R Z7824 u54 54) u105 105) u118 118),Z3428,Z3428⟩,Z5110⟩⟩⟩,⟨⟨⟨⟨Z154,Z5186,Z154,Z154⟩,⟨Z1375,(R Z6837 u89 89),Z1375,Z1375⟩,⟨(R u112 Z2273 112),(R Z7413 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3488⟩,⟨⟨Z404,Z5365,Z404,Z404⟩,⟨(R u32 Z1574 32),(R Z6951 u37 37),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2474 112),(R (R Z7521 u61 61) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3733⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6086 u55 55),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7084 u89 89),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2962,(R Z7628 u55 55),Z2962,Z2962⟩,Z4909⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),(R Z6566 u61 61),(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨Z2019,(R (R (R Z7303 u55 55) u75 75) u77 77),Z2019,Z2019⟩,⟨Z3253,(R Z7763 u55 55),Z3253,Z3253⟩,Z4999⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5224,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1425 32),(R (R Z6862 u37 37) u61 61),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z7444 u77 77),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3533⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5610,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1606 96),Z6992,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2552 113),(R Z7544 u37 37),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3830⟩,⟨⟨Z922,(R Z6258 u75 75),Z922,Z922⟩,⟨Z1848,(R Z7119 u89 89),Z1848,Z1848⟩,⟨Z2999,(R Z7702 u89 89),Z2999,Z2999⟩,Z4930⟩,⟨⟨(R u21 Z1151 21),(R (R (R Z6636 u54 54) u105 105) u118 118),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 Z2070 112),(R (R Z7343 u75 75) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3319,(R Z7780 u105 105),Z3319,Z3319⟩,Z5035⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5264,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u21 Z1471 21),(R Z6879 u55 55),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2387 112),(R (R (R Z7464 u37 37) u55 55) u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3617⟩,⟨⟨Z633,Z5743,Z633,Z633⟩,⟨(R u96 Z1649 96),(R Z7013 u37 37),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2670,(R Z7565 u61 61),Z2670,Z2670⟩,Z3866⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6314 u77 77),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7136 u61 61),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z3054,(R (R (R (R Z7723 u54 54) u55 55) u89 89) u118 118),Z3054,Z3054⟩,Z4946⟩,⟨⟨(R u96 Z1232 96),Z6734,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2159 u10 10),(R Z7368 u75 75),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3352,(R (R (R (R Z7808 u37 37) u54 54) u55 55) u118 118),Z3352,Z3352⟩,Z5069⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5303,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1532 32),(R (R (R Z6927 u54 54) u75 75) u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2432 112),(R (R Z7483 u55 55) u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3675⟩,⟨⟨Z724,Z6022,Z724,Z724⟩,⟨Z1749,(R Z7058 u75 75),Z1749,Z1749⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7605 u37 37) u105 105),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z4745⟩,⟨⟨Z1023,(R Z6422 u105 105),Z1023,Z1023⟩,⟨Z1972,(R Z7155 u105 105),Z1972,Z1972⟩,⟨(R Z3157 u117 117),(R (R Z7744 u37 37) u55 55),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4973⟩,⟨⟨Z1316,(R Z6798 u37 37),Z1316,Z1316⟩,⟨(R Z2236 u105 105),(R (R (R Z7389 u54 54) u75 75) u118 118),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3436,(R (R Z7828 u55 55) u105 105),Z3436,Z3436⟩,Z5132⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),Z5196,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1383,(R Z6844 u55 55),Z1383,Z1383⟩,⟨(R u112 Z2280 112),(R (R (R Z7418 u54 54) u77 77) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3496⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z5380,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u32 Z1578 32),Z6961,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2478 112),Z7528,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3760⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6114,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1820,(R Z7088 u105 105),Z1820,Z1820⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7688 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4915⟩,⟨⟨(R u21 Z1100 21),(R (R Z6584 u54 54) u118 118),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2025,(R (R Z7312 u37 37) u75 75),Z2025,Z2025⟩,⟨Z3262,(R Z7767 u61 61),Z3262,Z3262⟩,Z5004⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5237,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1432 32),(R Z6866 u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2352 48),(R (R Z7449 u55 55) u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3559⟩,⟨⟨(R Z588 u10 10),Z5665,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1628 32),Z6998,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2574 u118 118),(R Z7549 u105 105),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3848⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R (R Z6274 u54 54) u75 75) u118 118),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1856,(R (R (R Z7123 u54 54) u89 89) u118 118),Z1856,Z1856⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7709 u37 37) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4934⟩,⟨⟨Z1181,(R (R (R Z6674 u54 54) u55 55) u118 118),Z1181,Z1181⟩,⟨Z2084,(R (R (R (R Z7348 u54 54) u75 75) u89 89) u118 118),Z2084,Z2084⟩,⟨Z3323,(R (R Z7788 u54 54) u118 118),Z3323,Z3323⟩,Z5057⟩⟩,⟨⟨⟨Z300,Z5268,Z300,Z300⟩,⟨(R u21 Z1483 21),Z6891,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2402 48),(R (R Z7468 u77 77) u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3632⟩,⟨⟨(R Z640 u9 9),Z5771,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1653 96),(R (R Z7018 u55 55) u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2674,(R (R (R Z7583 u54 54) u89 89) u118 118),Z2674,Z2674⟩,Z3875⟩,⟨⟨Z992,(R Z6325 u77 77),Z992,Z992⟩,⟨Z1937,Z7142,Z1937,Z1937⟩,⟨Z3078,(R (R Z7727 u55 55) u89 89),Z3078,Z3078⟩,Z4950⟩,⟨⟨(R u96 Z1242 96),(R (R Z6743 u54 54) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2179,(R (R (R Z7373 u37 37) u55 55) u75 75),Z2179,Z2179⟩,⟨Z3390,(R (R Z7812 u37 37) u55 55),Z3390,Z3390⟩,Z5074⟩⟩,⟨⟨⟨Z354,Z5327,Z354,Z354⟩,⟨(R u96 Z1546 96),(R (R Z6935 u77 77) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2436 112),(R (R Z7487 u61 61) u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3688⟩,⟨⟨Z738,(R Z6042 u77 77),Z738,Z738⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R (R Z7063 u54 54) u75 75) u118 118),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2872,(R Z7610 u37 37),Z2872,Z2872⟩,Z4770⟩,⟨⟨Z1030,(R Z6446 u61 61),Z1030,Z1030⟩,⟨Z1995,Z7160,Z1995,Z1995⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z7748 u105 105),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩,Z4978⟩,⟨⟨Z1348,Z6808,Z1348,Z1348⟩,⟨(R Z2240 u75 75),(R (R Z7393 u55 55) u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3445,(R (R Z7835 u54 54) u118 118),Z3445,Z3445⟩,Z5141⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23427 ok23427)
