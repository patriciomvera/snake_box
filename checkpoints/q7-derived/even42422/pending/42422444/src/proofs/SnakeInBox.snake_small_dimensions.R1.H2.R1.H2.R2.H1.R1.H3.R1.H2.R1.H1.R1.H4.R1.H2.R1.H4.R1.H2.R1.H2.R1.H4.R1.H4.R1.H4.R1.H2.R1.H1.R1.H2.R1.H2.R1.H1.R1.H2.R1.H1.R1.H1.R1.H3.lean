import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s24805 : Store4 := (node (node (node (node (node (node (lf 17314168838) (lf 6862891436130552741904) (lf 17314168838) (lf 17314168838)) (node (lf 134153036538004) (lf 7527091324072197799966) (lf 134153036538004) (lf 134153036538004)) (node (lf 134704470319253) (lf 9372062984415078187066) (lf 134704470319253) (lf 134704470319253)) (node (lf 135805995245751) (lf 129751768203276) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 81605370723245044522893318) (lf 8855139800492854706200) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12684992669) (lf 8043744278822639026216) (lf 12684992669) (lf 12684992669)) (node (lf 52232909905995) (lf 1157554855733985288) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445881521099733975230) (lf 91269531746326) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119307280507029) (lf 7600896311467144855576) (lf 119307280507029) (lf 119307280507029)) (node (lf 1630279) (lf 9372062976718496792620) (lf 1630279) (lf 1630279)) (node (lf 761945) (lf 13557309514) (lf 761945) (lf 761945)) (node (lf 3391789) (lf 134153975529546) (lf 3391789) (lf 3391789))) (node (node (lf 3959808045) (lf 6862999529118679597084) (lf 3959808045) (lf 3959808045)) (node (lf 8707854109071898132620) (lf 9371909858729212428340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114456239) (lf 1157554859894734918) (lf 17114456239) (lf 17114456239)) (lf 3440993))) (node (node (node (lf 40133852209159) (lf 8043492064049366286352) (lf 40133852209159) (lf 40133852209159)) (node (lf 3825655849) (lf 8855419026968287068190) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907479) (lf 9371900864724097204300) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302812229816) (lf 111060204470286) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 82209907429036952849072140) (lf 6346436649659320827928) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325087) (lf 7896017206044386557996) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967331868874) (lf 76972793536524) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326211) (lf 11140382756) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615890572) (lf 9298077831044803428376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729259986953) (lf 9371783754641110941742) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777873) (lf 3355738145) (lf 1777873) (lf 1777873)) (node (lf 3522875) (lf 137455463252086) (lf 3522875) (lf 3522875))) (node (node (lf 129754184654988) (lf 7822257242551085383708) (lf 129754184654988) (lf 129754184654988)) (node (lf 14966972559) (lf 9371846809433940754486) (lf 14966972559) (lf 14966972559)) (node (lf 16443662547) (lf 1098993765584617505) (lf 16443662547) (lf 16443662547)) (lf 3539313))) (node (node (node (lf 1006739467) (lf 7379508356586416799760) (lf 1006739467) (lf 1006739467)) (node (lf 16711622809) (lf 6862999535715749363752) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068439) (lf 9371927890719907987540) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144052860663316666) (lf 135249863294996) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12147957909) (lf 7895981166252251250712) (lf 12147957909) (lf 12147957909)) (node (lf 401441) (lf 8043618180232095678508) (lf 401441) (lf 401441)) (node (lf 14832804045) (lf 9933168660) (lf 14832804045) (lf 14832804045)) (node (lf 3326229) (lf 11140923430) (lf 3326229) (lf 3326229))) (node (node (lf 270365) (lf 9372080980121890029592) (lf 270365) (lf 270365)) (node (lf 1663051) (lf 7822239241346715402292) (lf 1663051) (lf 1663051)) (node (lf 974887) (lf 137449758998564) (lf 974887) (lf 974887)) (node (lf 3457353) (lf 891820485338775620) (lf 3457353) (lf 3457353))) (node (node (lf 7583703087) (lf 9298122869240100470812) (lf 7583703087) (lf 7583703087)) (node (lf 14027448465) (lf 9371927874227233570870) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576181) (lf 666607514997129224) (lf 139104664576181) (lf 139104664576181)) (lf 3309947))) (node (node (node (lf 112710479126669) (lf 7896161305839299887120) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094124077) (lf 8855274917277769089064) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 725156514947497992) (lf 8120901705) (lf 8120901705)) (node (lf 139104127525053) (lf 7748515297854340235284) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 118209782210711) (lf 7822230218754297856024) (lf 118209782210711) (lf 118209782210711)) (node (lf 2105505) (lf 8043708252224643252268) (lf 2105505) (lf 2105505)) (node (lf 8523603999) (lf 88520752775190) (lf 8523603999) (lf 8523603999)) (node (lf 3473695) (lf 115461874925636) (lf 3473695) (lf 3473695))) (node (node (lf 12215238823) (lf 8043537106642709839900) (lf 12215238823) (lf 12215238823)) (node (lf 59928551710733) (lf 9371846808334429126708) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639378441399271468) (lf 891820489163980868) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3293523)) (node (node (lf 168228903354419) (lf 7600842271570151194654) (lf 168228903354419) (lf 168228903354419)) (node (lf 133055538430163) (lf 9371864826031473524794) (lf 133055538430163) (lf 133055538430163)) (node (lf 2023543) (lf 74770146426888) (lf 2023543) (lf 2023543)) (lf 5756068777307456864272)))) (node (node (node (node (lf 1220749) (lf 9150287701274697891856) (lf 1220749) (lf 1220749)) (node (lf 65424633258023) (lf 9371765731446508404766) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834406036) (lf 7896161336625625464904) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1117028513516011702) (lf 76972793561100) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 113811198828687) (lf 6346391613663047041048) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228341815) (lf 9150666016837537234984) (lf 4228341815) (lf 4228341815)) (node (lf 12765696389844770185298) (lf 725162012774154252) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1056889) (lf 111060741341206) (lf 1056889) (lf 1056889))) (node (node (lf 7969822190145161560200) (lf 9297996766251510611992) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 5839052807) (lf 7527082325669036064814) (lf 5839052807) (lf 5839052807)) (node (lf 729121) (lf 17248698450) (lf 729121) (lf 729121)) (node (lf 3522863) (lf 129756465823826) (lf 3522863) (lf 3522863))) (node (node (lf 163831125213194) (lf 7896017197248293535772) (lf 163831125213194) (lf 163831125213194)) (node (lf 43435743043599) (lf 9372080995515052818484) (lf 43435743043599) (lf 43435743043599)) (node (lf 17047339182) (lf 1157560357452955718) (lf 17047339182) (lf 17047339182)) (lf 3539297))) (node (node (node (lf 40134926082057) (lf 6641602564839673528336) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825639449) (lf 9372026940224896368670) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151126) (lf 9371927886321861476428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979483) (lf 134149948997646) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 97316511015049) (lf 7379454317788934766616) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819226783) (lf 9297969755648862617644) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 1157554856002420748) (lf 8389369947) (lf 8389369947)) (node (lf 3482023) (lf 13556596772) (lf 3482023) (lf 3482023))) (node (node (lf 10551816850933027094542) (lf 9298086838244058185752) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 99135754527527676485877828) (lf 9298077843139431333934) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1712289) (lf 108856349065249) (lf 1712289) (lf 1712289)) (node (lf 3440961) (lf 945863679390810148) (lf 3440961) (lf 3440961))) (node (node (lf 1433647) (lf 7896107269240841109532) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 8043699250522946633782) (lf 5436465225) (lf 5436465225)) (node (lf 1126035163149394130) (lf 141303619682408) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3252619))) (node (node (node (lf 5033287691) (lf 7527091316375616405520) (lf 5033287691) (lf 5033287691)) (node (lf 67624193450035) (lf 7896017203845363302440) (lf 67624193450035) (lf 67624193450035)) (node (lf 9076798002144061571222) (lf 9372026971011221946454) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732084845) (lf 81370840072212) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 954862087519273109) (lf 6641611576436974796824) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1564857) (lf 9371783753541599313964) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 882786895388745748) (lf 14832738461) (lf 14832738461)) (node (lf 3473689) (lf 137450094542886) (lf 3473689) (lf 3473689))) (node (node (lf 1319069) (lf 7379409283991684235292) (lf 1319069) (lf 1319069)) (node (lf 1486237360290619402) (lf 7379535397975390371892) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 8121032777) (lf 1157536166049300518) (lf 8121032777) (lf 8121032777)) (node (lf 3244363) (lf 9002956971651933814852) (lf 3244363) (lf 3244363))) (node (node (lf 7583703081) (lf 9372080982320913285148) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 7527172404258653405242) (lf 16174948553) (lf 16174948553)) (node (lf 136905641205973) (lf 9127100424) (lf 136905641205973) (lf 136905641205973)) (lf 3416479))) (node (node (node (lf 13758734477) (lf 5829873772398985314328) (lf 13758734477) (lf 13758734477)) (node (lf 4094074909) (lf 7822320299542938452008) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 725160912994074632) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513899808129212) (lf 7748524305053594992660) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 963870386419859607) (lf 9371756720948718764056) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1459212463857270853) (lf 9371900847131911159852) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 294945) (lf 14967070879) (lf 14967070879)) (node (lf 3227941) (lf 135253084520516) (lf 3227941) (lf 3227941))) (node (node (lf 57727112241161) (lf 6862963500321660567580) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344237589254090412032012) (lf 9298077846437966217268) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091597) (lf 141300398358596) (lf 139104396091597) (lf 139104396091597)) (lf 3490133)) (node (node (lf 29140480991253) (lf 9150368773764572102686) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 9298113878533520130106) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800663) (lf 7748524298456525225992) (lf 8523800663) (lf 8523800663)) (lf 6420151563962208682000)))) (node (node (node (node (lf 1543577607) (lf 6420178585559972954128) (lf 1543577607) (lf 1543577607)) (node (lf 135802102669463) (lf 9297996769550045495326) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254355) (lf 9298140907827865796680) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440393833) (lf 945832894541742092) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 927837191354318991) (lf 7526983234382605828120) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228309039) (lf 7600842279266732589100) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066955) (lf 76968230133772) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105593) (lf 134150485868566) (lf 2105593) (lf 2105593))) (node (node (lf 10478164998020239958036) (lf 7896107267041817853976) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 13826064583) (lf 9297969756748374245422) (lf 13826064583) (lf 13826064583)) (node (lf 1827033) (lf 15839010924) (lf 1827033) (lf 1827033)) (node (lf 3309875) (lf 15838576744) (lf 3309875) (lf 3309875))) (node (node (lf 7315234853) (lf 6863008536317934354460) (lf 7315234853) (lf 7315234853)) (node (lf 14027448519) (lf 7896044233139708969014) (lf 14027448519) (lf 14027448519)) (node (lf 13577380161131920359472) (lf 141300801011786) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3342701))) (node (node (node (lf 11342651529) (lf 7822194185559232315408) (lf 11342651529) (lf 11342651529)) (node (lf 8120639513) (lf 6715389554328785485864) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415303) (lf 7896161339924160348238) (lf 135804250415303) (lf 135804250415303)) (node (lf 1702428837122097210) (lf 7748308132271480815636) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1220629) (lf 9371702677753190219800) (lf 1220629) (lf 1220629)) (node (lf 516145) (lf 7527091331768779194412) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 88520215789582) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 16375513124) (lf 3178765) (lf 3178765))) (node (node (lf 86441664369572614550765582) (lf 9298113859841822457880) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912455614661) (lf 9371900848231422787630) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 10805379108) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 7748515307749944885286) (lf 3547567) (lf 3547567))) (node (node (lf 11879702695) (lf 7896125283639350624284) (lf 11879702695) (lf 11879702695)) (node (lf 7583965261) (lf 9298086854736732602422) (lf 7583965261) (lf 7583965261)) (node (lf 66528305913909) (lf 1157562559026380908) (lf 66528305913909) (lf 66528305913909)) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 8043618164838932889616) (lf 24740957921293) (lf 24740957921293)) (node (lf 12752224443) (lf 7379517376979811090472) (lf 12752224443) (lf 12752224443)) (node (lf 1777753) (lf 9298276025712291807322) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672121417788) (lf 7748380189865518874644) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 47830836387863) (lf 7822203197156533583896) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548465) (lf 8855337969871575646252) (lf 1548465) (lf 1548465)) (node (lf 6376087631) (lf 945837291111456788) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 14093533234) (lf 3391773) (lf 3391773))) (node (node (lf 1315079681447624741) (lf 9150296715071022415900) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13826097355) (lf 7896044232040197341236) (lf 13826097355) (lf 13826097355)) (node (lf 62129453998121) (lf 141300800766002) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391821) (lf 8707809067571555745862) (lf 3391821) (lf 3391821))) (node (node (lf 16174686383) (lf 6641602572536254922782) (lf 16174686383) (lf 16174686383)) (node (lf 50033618231379) (lf 8855337977568157040698) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664330421) (lf 108860778528776) (lf 139104664330421) (lf 139104664330421)) (lf 3539325))) (node (node (node (lf 17043571204103) (lf 6715317487938654404632) (lf 17043571204103) (lf 17043571204103)) (node (lf 8389107741) (lf 7600977385056530694184) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 88519813251080) (lf 16711885013) (lf 16711885013)) (node (lf 14093889002893577470046) (lf 9224263830953043476500) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 31337759301653) (lf 7600878297068635340824) (lf 31337759301653) (lf 31337759301653)) (node (lf 117111747322053) (lf 9371909854331165917228) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 1318962) (lf 17114587343) (lf 17114587343)) (node (lf 3408169) (lf 13288407110) (lf 3408169) (lf 3408169))) (node (node (lf 89464347826477860678582280) (lf 7895981168451274506268) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912724082829) (lf 9298086853637220974644) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399366860) (lf 1126007667169984545) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3473751)) (node (node (lf 64324987297813) (lf 7379508364282998194206) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 8855419042361449857082) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204444672243) (lf 7231790286609372577804) (lf 140204444672243) (lf 140204444672243)) (lf 7526956208386795044880)))) (node (node (node (node (lf 4764852231) (lf 7526983229984559317008) (lf 4764852231) (lf 4764852231)) (node (lf 1107989974287311014) (lf 7896161313535881281566) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426781003847) (lf 9372081006510169096264) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955257345633878072) (lf 9529753614) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 26939175854089) (lf 8043492068447412797464) (lf 26939175854089) (lf 26939175854089)) (node (lf 8523341871) (lf 7379508371979579588652) (lf 8523341871) (lf 8523341871)) (node (lf 999920078253867210) (lf 882782497342234636) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3252619) (lf 882787994900512790) (lf 3252619) (lf 3252619))) (node (node (lf 846764701413179532) (lf 7600977376260437671960) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 44535120453701) (lf 8043618181331607306286) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810649) (lf 16510099574) (lf 1810649) (lf 1810649)) (node (lf 3506485) (lf 135255768875116) (lf 3506485) (lf 3506485))) (node (node (lf 130304007577741) (lf 9297978754052024352796) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893197967) (lf 7822320307239519846454) (lf 13893197967) (lf 13893197967)) (node (lf 16174948529) (lf 1157562556744679498) (lf 16174948529) (lf 16174948529)) (lf 3441009))) (node (node (node (lf 110511187435657) (lf 9150359758868735950864) (lf 110511187435657) (lf 110511187435657)) (node (lf 16711622839) (lf 7895981175048344272936) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 8043744303011894837332) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067229403) (lf 111060607123476) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 46732801187861) (lf 7379472332187444281368) (lf 46732801187861) (lf 46732801187861)) (node (lf 499745) (lf 9371765739143089799212) (lf 499745) (lf 499745)) (node (lf 14832853205) (lf 1157536164438687758) (lf 14832853205) (lf 14832853205)) (node (lf 3440913) (lf 107763280150566) (lf 3440913) (lf 3440913))) (node (node (lf 999903581619609742) (lf 9371909843336049639448) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 972891882211819716) (lf 6863008549512073887796) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 974953) (lf 141303619682340) (lf 974953) (lf 974953)) (node (lf 3342661) (lf 945863679390810162) (lf 3342661) (lf 3342661))) (node (node (lf 855780697969049742) (lf 7896161312436369653788) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965201) (lf 8043744286519220420662) (lf 7583965201) (lf 7583965201)) (node (lf 1675407238955171892) (lf 76974940848136) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3187075))) (node (node (node (lf 9887797121270329483274) (lf 7822320286348798918672) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16778756283) (lf 9371765736944066543656) (lf 16778756283) (lf 16778756283)) (node (lf 5973401625) (lf 9372063014101892137072) (lf 5973401625) (lf 5973401625)) (node (lf 139105067180253) (lf 945837291111596052) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 47832447049751) (lf 6715425574329711493144) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515681) (lf 7822338316140471222316) (lf 1515681) (lf 1515681)) (node (lf 8523604055) (lf 1098959680723755028) (lf 8523604055) (lf 8523604055)) (node (lf 3522845) (lf 16509747250) (lf 3522845) (lf 3522845))) (node (node (lf 1368103) (lf 7379454319987958022172) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 7822320306140008218676) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930605) (lf 134151224066098) (lf 68727060930605) (lf 68727060930605)) (lf 3457359)) (node (node (lf 16174686377) (lf 8043555122140730982430) (lf 16174686377) (lf 16174686377)) (node (lf 185823505596499) (lf 7822338323837052616762) (lf 185823505596499) (lf 185823505596499)) (node (lf 9298276040563618382004) (lf 129751499767816) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3441023))) (node (node (node (lf 43433863553039) (lf 7600761203478323494936) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091067) (lf 9371864816135868874792) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 909815644542287880) (lf 16711884953) (lf 16711884953)) (node (lf 14093889002893308837950) (lf 1107966880113295380) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 84628054252200188107210760) (lf 9297978751853001097240) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 125908377247941) (lf 9150666019036560490540) (lf 125908377247941) (lf 125908377247941)) (node (lf 778329) (lf 17248583748) (lf 778329) (lf 778329)) (node (lf 3244331) (lf 137452242026566) (lf 3244331) (lf 3244331))) (node (node (lf 96768366002312) (lf 6862972507520915324956) (lf 96768366002312) (lf 96768366002312)) (node (lf 130306155323533) (lf 9298113875234985246772) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413527748780) (lf 945864784204152902) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3539291)) (node (node (lf 103366442524820) (lf 7896017198347805163550) (lf 103366442524820) (lf 103366442524820)) (node (lf 119311307530437) (lf 9150666026733141884986) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672183) (lf 108861046964236) (lf 140204444672183) (lf 140204444672183)) (lf 9297843639466133225488))))) (node (node (node (node (node (lf 1155209) (lf 7379400270195359711248) (lf 1155209) (lf 1155209)) (node (lf 1098981675520925844) (lf 7822239229252087496734) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704470204565) (lf 9372080998813587701818) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310192311) (lf 134149814779916) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 96217938927759) (lf 9297861658262689251352) (lf 96217938927759) (lf 96217938927759)) (node (lf 16980091053) (lf 9371909852132142661672) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 1157559253780561928) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105473) (lf 10066739222) (lf 2105473) (lf 2105473))) (node (node (lf 6789122479188201341064) (lf 7822257240352062128152) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 47834058006599) (lf 9372080991117006307372) (lf 47834058006599) (lf 47834058006599)) (node (lf 761937) (lf 13557047370) (lf 761937) (lf 761937)) (node (lf 3506477) (lf 135253487173706) (lf 3506477) (lf 3506477))) (node (node (lf 1342104577880981514) (lf 7379508363183486566428) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 8707854109071898083468) (lf 9298140896832749518900) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17047617742) (lf 1098987168514752545) (lf 17047617742) (lf 17047617742)) (lf 3473761))) (node (node (node (lf 22541666230281) (lf 8855148803294062952464) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825655833) (lf 9298140884738121613342) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 9298122895628379537484) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410315055288) (lf 115458251046926) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 82209907429036952849072136) (lf 6641584554839210524696) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819292335) (lf 8043591158634331406380) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 88520082128908) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 409636) (lf 3350935) (lf 3350935))) (node (node (lf 34636696838159) (lf 9371864807339775852568) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729796874309) (lf 7822320302841473335342) (lf 57729796874309) (lf 57729796874309)) (node (lf 2105561) (lf 10804936740) (lf 2105561) (lf 2105561)) (node (lf 3350935) (lf 107756703334436) (lf 3350935) (lf 3350935))) (node (node (lf 1062952877965025420) (lf 8043618171436002656284) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8191291231262545068174) (lf 7600977392753112088630) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846348531) (lf 1108000967859552338) (lf 16846348531) (lf 16846348531)) (lf 3277173))) (node (node (node (lf 106507) (lf 7822230214356251344912) (lf 106507) (lf 106507)) (node (lf 1531963) (lf 7379508369780556333096) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 9372026969911710318676) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135045111048782010) (lf 137448886583316) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 14295441557) (lf 8043555118842196099096) (lf 14295441557) (lf 14295441557)) (node (lf 1056817) (lf 8855274919476792344620) (lf 1056817) (lf 1056817)) (node (lf 16980353237) (lf 141297176576020) (lf 16980353237) (lf 16980353237)) (node (lf 3375385) (lf 129753513033766) (lf 3375385) (lf 3375385))) (node (node (lf 270361) (lf 6346391615862070296604) (lf 270361) (lf 270361)) (node (lf 50033081294923) (lf 7896026217641687826484) (lf 50033081294923) (lf 50033081294923)) (node (lf 581671) (lf 141304022384676) (lf 581671) (lf 581671)) (node (lf 3490121) (lf 8707755023276515573828) (lf 3490121) (lf 3490121))) (node (node (lf 3288703017) (lf 9371909845535072895004) (lf 3288703017) (lf 3288703017)) (node (lf 14027432137) (lf 9372026953419035902006) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028069) (lf 7305577260705321746440) (lf 139104933028069) (lf 139104933028069)) (lf 3342715))) (node (node (node (lf 112711552868493) (lf 9298113855443775946768) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094124061) (lf 9150422822457658785832) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 630578723279699976) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345131228) (lf 9002893894868871446548) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100066162573463) (lf 7896017195049270280216) (lf 100066162573463) (lf 100066162573463)) (node (lf 9445588753034933305504) (lf 7896161321232462676012) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070935) (lf 882787998994300950) (lf 14967070935) (lf 14967070935)) (node (lf 3490079) (lf 13154189380) (lf 3490079) (lf 3490079))) (node (node (lf 1384489) (lf 9371702679952213475356) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 7822338320538517733428) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 1157533969039278148) (lf 139104396091621) (lf 139104396091621)) (lf 3342675)) (node (node (lf 168229171789875) (lf 7822203200455068467230) (lf 168229171789875) (lf 168229171789875)) (node (lf 133055538446547) (lf 8043708259921224646714) (lf 133055538446547) (lf 133055538446547)) (node (lf 69827109511255) (lf 1098953083654012936) (lf 69827109511255) (lf 69827109511255)) (lf 5829855753602429288464)))) (node (node (node (node (lf 1613965) (lf 9371648630159615164432) (lf 1613965) (lf 1613965)) (node (lf 65424633258007) (lf 7600896314765679738910) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834291348) (lf 9298113886230101524552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144050661371592886) (lf 76972793675788) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 95668115996815) (lf 6420178589958019465240) (lf 95668115996815) (lf 95668115996815)) (node (lf 4228341807) (lf 9372026945722454507560) (lf 4228341807) (lf 4228341807)) (node (lf 12765696389844770185290) (lf 1157507577001721868) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1056881) (lf 115458787917846) (lf 1056881) (lf 1056881))) (node (node (lf 1286173) (lf 9371783742546483036184) (lf 1286173) (lf 1286173)) (node (lf 12027664488512367419398) (lf 7822230230848925761582) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 663585) (lf 852001) (lf 663585) (lf 663585)) (node (lf 3162419) (lf 134154512400466) (lf 3162419) (lf 3162419))) (node (node (lf 163831125229578) (lf 8043591149838238384156) (lf 163831125229578) (lf 163831125229578)) (node (lf 12322848423588720623686) (lf 7379535399074901999670) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1974385) (lf 1157562556476244038) (lf 1974385) (lf 1974385)) (lf 3178861))) (node (node (node (lf 10268844169) (lf 6862963493724590800912) (lf 10268844169) (lf 10268844169)) (node (lf 8120639541) (lf 9298275992726942973982) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215052822) (lf 9372026965513663807564) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827377979451) (lf 135249460641806) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7674638256168252850316) (lf 7527028270378879615000) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325151) (lf 9371756731943835041836) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 1157559254048997388) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 14093533220) (lf 3514795) (lf 3514795))) (node (node (lf 10551960966121102950414) (lf 9371873814539030609944) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 99135164195684672269221896) (lf 7896161322331974303790) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9445732885817342951584) (lf 108862456250404) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473729) (lf 1098986069003108388) (lf 3473729) (lf 3473729))) (node (node (lf 3288719375) (lf 9298059818845317169180) (lf 3288719375) (lf 3288719375)) (node (lf 7583965263) (lf 9298077847537477845046) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 141303753916520) (lf 2007157) (lf 2007157)) (lf 3375481))) (node (node (node (lf 614411) (lf 9371765723749927010320) (lf 614411) (lf 614411)) (node (lf 8254906427) (lf 8043591156435308150824) (lf 8254906427) (lf 8254906427)) (node (lf 9076770979996205891734) (lf 9372081014206750490710) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732084829) (lf 1098959680723779604) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1237015) (lf 6862972505321892069400) (lf 1237015) (lf 1237015)) (node (lf 1564833) (lf 7822320301741961707564) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 882786899482673172) (lf 16980353181) (lf 16980353181)) (node (lf 3490073) (lf 13153894450) (lf 3490073) (lf 3490073))) (node (node (lf 1319065) (lf 7526983236581629083676) (lf 1319065) (lf 1319065)) (node (lf 120410416455883) (lf 7527109350565335220276) (lf 120410416455883) (lf 120410416455883)) (node (lf 7047028777) (lf 91270270484518) (lf 7047028777) (lf 7047028777)) (node (lf 3260747) (lf 9076743947946906239044) (lf 3260747) (lf 3260747))) (node (node (lf 7583703057) (lf 6715371534432717832222) (lf 7583703057) (lf 7583703057)) (node (lf 14027399313) (lf 7822320309438543102010) (lf 14027399313) (lf 14027399313)) (node (lf 136905641074869) (lf 91268592222216) (lf 136905641074869) (lf 136905641074869)) (lf 3441021))) (node (node (node (lf 112711552966797) (lf 6198808653873847435288) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107765) (lf 7896107275837910876200) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 666607520298729480) (lf 16711885015) (lf 16711885015)) (node (lf 9445872510601273245884) (lf 891794097059708948) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 117659959279767) (lf 6863008534118911098904) (lf 117659959279767) (lf 117659959279767)) (node (lf 178125984563269) (lf 8043744281021662281772) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967038159) (lf 1318948) (lf 14967038159) (lf 14967038159)) (node (lf 3260709) (lf 137452107808836) (lf 3260709) (lf 3260709))) (node (node (lf 57727649128485) (lf 7379472334386467536924) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947084) (lf 9371864822732938641460) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 1157554859760517188) (lf 139104396091565) (lf 139104396091565)) (lf 3539285)) (node (node (lf 64324987412517) (lf 9297942726354516951070) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 9371900854828492554298) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523800631) (lf 9002902895471056437256) (lf 8523800631) (lf 8523800631)) (lf 6641512492847125954576)))) (node (node (node (node (lf 4764803079) (lf 6641539514444890226704) (lf 4764803079) (lf 4764803079)) (node (lf 135802505322663) (lf 9371783745845017919518) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 9371927884122838220872) (lf 65426915254295) (lf 65426915254295)) (node (lf 113643749955258445950943320) (lf 1098955282677825548) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1187857) (lf 7600770210677578252312) (lf 1187857) (lf 1187857)) (node (lf 4228309023) (lf 9297942734051098345516) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356819) (lf 88520081571852) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105585) (lf 135249997512726) (lf 2105585) (lf 2105585))) (node (node (lf 10478164998020239958028) (lf 8043681219631762702360) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14362935495) (lf 9371756733043346669614) (lf 14362935495) (lf 14362935495)) (node (lf 1827025) (lf 17248911468) (lf 1827025) (lf 1827025)) (node (lf 3326259) (lf 16375513192) (lf 3326259) (lf 3326259))) (node (node (lf 7315234829) (lf 7379517370382741323804) (lf 7315234829) (lf 7315234829)) (node (lf 13893198023) (lf 8043618185729653817398) (lf 13893198023) (lf 13893198023)) (node (lf 111225898279994892218925104) (lf 1098989367538040865) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3285391))) (node (node (node (lf 13490135177) (lf 7895981161854204739600) (lf 13490135177) (lf 13490135177)) (node (lf 12416639157) (lf 6862963506918730334248) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415255) (lf 9371900865823608832078) (lf 135804250415255) (lf 135804250415255)) (node (lf 1702429936633724986) (lf 9932406804) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 29139004497941) (lf 6641602569237720039448) (lf 29139004497941) (lf 29139004497941)) (node (lf 516129) (lf 7822239236948668891180) (lf 516129) (lf 516129)) (node (lf 8389369933) (lf 88520215904270) (lf 8389369933) (lf 8389369933)) (node (lf 3293453) (lf 16509747236) (lf 3293453) (lf 3293453))) (node (node (lf 855771900802154638) (lf 9371900836136794882072) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 119310502125765) (lf 9298122879135705120814) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 17247830052) (lf 15906676933) (lf 15906676933)) (node (lf 3178821) (lf 9002893904764476096550) (lf 3178821) (lf 3178821))) (node (node (lf 105015105872015) (lf 8043699236229295472668) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448785) (lf 7896161326730020814902) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 1108019656671526945) (lf 68727329169461) (lf 68727329169461)) (lf 3473785))) (node (node (node (lf 42333143965709) (lf 8855274904083629555728) (lf 42333143965709) (lf 42333143965709)) (node (lf 137451705696443) (lf 7527091329569755938856) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401685) (lf 9372063002007264231514) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792886373586534460) (lf 747678908983590932) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 47832447000599) (lf 7895990173451506008088) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548449) (lf 9150485875051465343020) (lf 1548449) (lf 1548449)) (node (lf 8523604059) (lf 945837294265974804) (lf 8523604059) (lf 8523604059)) (node (lf 3440925) (lf 852018) (lf 3440925) (lf 3440925))) (node (node (lf 160531650773029) (lf 9297870667660967264284) (lf 160531650773029) (lf 160531650773029)) (node (lf 14631403723) (lf 9150422829054728552500) (lf 14631403723) (lf 14631403723)) (node (lf 66527500509225) (lf 141301337702450) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457357) (lf 9076743949046417866822) (lf 3457357) (lf 3457357))) (node (node (lf 11879686313) (lf 6862963501421172195358) (lf 11879686313) (lf 11879686313)) (node (lf 1522266157846528083) (lf 9150485882748046737466) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 134705544077493) (lf 111059801817096) (lf 134705544077493) (lf 134705544077493)) (lf 3359103))) (node (node (node (lf 43431850270727) (lf 6862891440528599253016) (lf 43431850270727) (lf 43431850270727)) (node (lf 12685107381) (lf 7822338313941447966760) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 1157532865501102088) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893577470014) (lf 945837292588253204) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 48932092846101) (lf 7822239225953552613400) (lf 48932092846101) (lf 48932092846101)) (node (lf 125907840344261) (lf 8855419034664868462636) (lf 125907840344261) (lf 125907840344261)) (node (lf 14966972575) (lf 2105394) (lf 14966972575) (lf 14966972575)) (node (lf 3522857) (lf 129755660517446) (lf 3522857) (lf 3522857))) (node (node (lf 89464347826477860678565896) (lf 8043555121041219354652) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 121509793849541) (lf 9371873829932193398836) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135039063399366828) (lf 909835981346619425) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3359067)) (node (node (lf 93089501971846011145191444) (lf 7527082316872943042590) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762089264516544363790356) (lf 9150566947541339553850) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775538391) (lf 9395535884) (lf 136905775538391) (lf 136905775538391)) (lf 7822104113566684741648)))) (node (node (node (node (lf 2617434119) (lf 7600770206279531741200) (lf 2617434119) (lf 2617434119)) (node (lf 1107989974287310998) (lf 9298113863140357341214) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 47834326425623) (lf 7896161338824648720460) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554777) (lf 9529868302) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 44531361898505) (lf 8855148807692109463576) (lf 44531361898505) (lf 44531361898505)) (node (lf 8523341855) (lf 7527082324569524437036) (lf 8523341855) (lf 8523341855)) (node (lf 1126021967399051474) (lf 882782501436162060) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3260675) (lf 9002893895968383074326) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489035404) (lf 7822338305145354944536) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57729259987013) (lf 8855274920576303972398) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810641) (lf 17248993398) (lf 1810641) (lf 1810641)) (node (lf 3359031) (lf 137454792163436) (lf 3359031) (lf 3359031))) (node (node (lf 130304812884109) (lf 9371765730346996776988) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972615) (lf 7896107283534492270646) (lf 14966972615) (lf 14966972615)) (node (lf 1153054011597390000) (lf 115455700910113) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3457393))) (node (node (node (lf 110512261177481) (lf 9297933711458680799248) (lf 110512261177481) (lf 110512261177481)) (node (lf 16711622837) (lf 9371720700947792756776) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 9298122900026426048596) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067229371) (lf 9932963860) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1243039680132481045) (lf 7527046284777389129752) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 466993) (lf 7379535393577343860780) (lf 466993) (lf 466993)) (node (lf 14832853197) (lf 141296774479886) (lf 14832853197) (lf 14832853197)) (node (lf 3457297) (lf 108862791794726) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627843072142) (lf 9298140881439586730008) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7969930299079227113608) (lf 7379517383576880857140) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 860231) (lf 135247849357345) (lf 860231) (lf 860231)) (node (lf 3342663) (lf 945864778902454322) (lf 3342663) (lf 3342663))) (node (node (lf 3288719405) (lf 8043735265026314502172) (lf 3288719405) (lf 3288719405)) (node (lf 14027448525) (lf 9298122883533751631926) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028083) (lf 78074452492296) (lf 139104933028083) (lf 139104933028083)) (lf 3219847))) (node (node (node (lf 9887797121271134789642) (lf 9150485859658302554128) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16778772667) (lf 7379535391378320605224) (lf 16778772667) (lf 16778772667)) (node (lf 5973385289) (lf 9372081028500401651824) (lf 5973385289) (lf 5973385289)) (node (lf 139105067180221) (lf 81370840186900) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 100615985504407) (lf 6862999526919656341528) (lf 100615985504407) (lf 100615985504407)) (node (lf 2105529) (lf 7896125292435443646508) (lf 2105529) (lf 2105529)) (node (lf 6376054815) (lf 1157559254585868308) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 16778215474) (lf 3359007) (lf 3359007))) (node (node (lf 100617059377319) (lf 7527028272577902870556) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458688581) (lf 7896107282434980642868) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722466349) (lf 141303619682354) (lf 62129722466349) (lf 62129722466349)) (lf 3162451)) (node (node (lf 16174686353) (lf 9297933719155262193694) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 7896125300132025040954) (lf 120410953392339) (lf 120410953392339)) (node (lf 9150688575524852891828) (lf 134149546344456) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3473791))) (node (node (node (lf 43433863536647) (lf 7822122132363240767512) (lf 43433863536647) (lf 43433863536647)) (node (lf 12685058221) (lf 7896161319033439420456) (lf 12685058221) (lf 12685058221)) (node (lf 9150562459341049888920) (lf 1157540562082611208) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 17114816759) (lf 1125981278891212820) (lf 17114816759) (lf 17114816759))) (node (node (lf 84628054252200188107194376) (lf 9371765728147973521432) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 14295867589) (lf 9298239971626505338924) (lf 14295867589) (lf 14295867589)) (node (lf 778321) (lf 13288128545) (lf 778321) (lf 778321)) (node (lf 3260715) (lf 115462277578826) (lf 3260715) (lf 3260715))) (node (node (lf 101166412513416) (lf 7379481341585722294300) (lf 101166412513416) (lf 101166412513416)) (node (lf 130306960629901) (lf 9371900851529957670964) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114734799) (lf 1157540566243360838) (lf 17114734799) (lf 17114734799)) (lf 3318163)) (node (node (lf 134153036562613) (lf 8855247890182446678046) (lf 134153036562613) (lf 134153036562613)) (node (lf 121510330785989) (lf 9298239979323086733370) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775308983) (lf 111060070252556) (lf 136905775308983) (lf 136905775308983)) (lf 5829873768000938803216))))) (node (node (node (node (node (lf 1220745) (lf 7822122127965194256400) (lf 1220745) (lf 1220745)) (node (lf 1499191) (lf 8855256897381701435422) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 9298077857433082495048) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050661371822294) (lf 135249326424076) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 113810124972175) (lf 9371648634557661675544) (lf 113810124972175) (lf 113810124972175)) (node (lf 16980091037) (lf 9298140890235679752232) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357961290) (lf 725157614727577612) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056895) (lf 107762206408726) (lf 1056895) (lf 1056895))) (node (node (lf 7969822190145161576596) (lf 7896044216647034552344) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5839069255) (lf 6862999539014284247086) (lf 5839069255) (lf 5839069255)) (node (lf 761889) (lf 17248632906) (lf 761889) (lf 761889)) (node (lf 3359023) (lf 137452510462026) (lf 3359023) (lf 3359023))) (node (node (lf 163831125229612) (lf 7527082315773431414812) (lf 163831125229612) (lf 163831125229612)) (node (lf 1695823) (lf 9371927873127721943092) (lf 1695823) (lf 1695823)) (node (lf 17047617710) (lf 1157559257941311558) (lf 17047617710) (lf 17047617710)) (lf 3490145))) (node (node (node (lf 40133852274697) (lf 9150296708473952649232) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639543) (lf 9150666011339979096094) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151174) (lf 9371909871923351961676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410180837560) (lf 9530310670) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 82209907429036952849055752) (lf 6715371531134182948888) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819292319) (lf 8855247897879028072492) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 141296640262156) (lf 6241869909) (lf 6241869909)) (node (lf 3416479) (lf 13153894436) (lf 3416479) (lf 3416479))) (node (node (lf 52228882882575) (lf 7822347312344609701912) (lf 52228882882575) (lf 52228882882575)) (node (lf 44535120437257) (lf 7822338317239982850094) (lf 44535120437257) (lf 44535120437257)) (node (lf 1777825) (lf 8657453092) (lf 1777825) (lf 1777825)) (node (lf 3375425) (lf 115454224252964) (lf 3375425) (lf 3375425))) (node (node (lf 129754989961356) (lf 9371783744745506291740) (lf 129754989961356) (lf 129754989961356)) (node (lf 1712209) (lf 7822338321638029361206) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 1126015363751493665) (lf 16577880275) (lf 16577880275)) (lf 3309941))) (node (node (node (lf 5033271307) (lf 8043591143241168617488) (lf 5033271307) (lf 5033271307)) (node (lf 8254890043) (lf 7527082322370501181480) (lf 8254890043) (lf 8254890043)) (node (lf 9076798002144061571270) (lf 9372081013107238862932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144052310303523002) (lf 882786895388770324) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 117110136316053) (lf 9297933715856727310360) (lf 117110136316053) (lf 117110136316053)) (node (lf 96718788214909369626001440) (lf 9150422824656682041388) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 88520618557460) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 134151559610406) (lf 3408153) (lf 3408153))) (node (node (lf 270353) (lf 6641539521041959993372) (lf 270353) (lf 270353)) (node (lf 1486230763086635018) (lf 9297978767246163886132) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 8121098345) (lf 891803996489564198) (lf 8121098345) (lf 8121098345)) (node (lf 3539273) (lf 9002902928456405270596) (lf 3539273) (lf 3539273))) (node (node (lf 3288702993) (lf 9371927859933582409756) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 9372062982216054931510) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028053) (lf 9002677715489687502856) (lf 139104933028053) (lf 139104933028053)) (lf 3375485))) (node (node (node (lf 11611119757) (lf 9372026932528314974224) (lf 11611119757) (lf 11611119757)) (node (lf 8389107771) (lf 9297996775047603634216) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 1157502079175065608) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345131196) (lf 9076680871163843870740) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 117658348617879) (lf 8043591147639215128600) (lf 117658348617879) (lf 117658348617879)) (node (lf 1613893) (lf 8043735273822407524396) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 88520753217558) (lf 14967070927) (lf 14967070927)) (node (lf 3522847) (lf 129755526299716) (lf 3522847) (lf 3522847))) (node (node (lf 22542605918217) (lf 6641602571436743295004) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 7896125296833490157620) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 945863679390810145) (lf 132507057823949) (lf 132507057823949)) (lf 3391829)) (node (node (lf 168229171806259) (lf 8043564129339985739806) (lf 168229171806259) (lf 168229171806259)) (node (lf 1744981) (lf 7896161328929044070458) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 1098953083654127624) (lf 69827109511223) (lf 69827109511223)) (lf 6198790635077291409424)))) (node (node (node (node (lf 1613973) (lf 6198817656675055681552) (lf 1613973) (lf 1613973)) (node (lf 93696104730989123407855638) (lf 8043618172535514284062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 9371900862525073948744) (lf 1761367) (lf 1761367)) (node (lf 1144050111280234678) (lf 891789699013197836) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 113260302041231) (lf 6641539518842936737816) (lf 113260302041231) (lf 113260302041231)) (node (lf 4228341791) (lf 9372080988917983051816) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439179) (lf 10805673996) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105599) (lf 10067181590) (lf 2105599) (lf 2105599))) (node (node (lf 10478020867438799912972) (lf 7527172385566955733016) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 118211393167559) (lf 7896017207143898185774) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 1319016) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227955) (lf 135254024044626) (lf 3227955) (lf 3227955))) (node (node (lf 1417261) (lf 9297969746852769595420) (lf 1417261) (lf 1417261)) (node (lf 12322848423588720590862) (lf 7527109351664846848054) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161132188991568) (lf 1157540566511796298) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3244397))) (node (node (node (lf 11342585993) (lf 7379472327789397770256) (lf 11342585993) (lf 11342585993)) (node (lf 3825541145) (lf 9372080983420424912926) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748167) (lf 9372062994310682837068) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727731871803) (lf 7231799298206673846292) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7674638256168252850312) (lf 7822176175558769311768) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 516157) (lf 6863008545114027376684) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 10805690382) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 852004) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613844549654) (lf 7896161310237346398232) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 99135754527527676485877768) (lf 8043735274921919152174) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990885) (lf 141300532297764) (lf 1990885) (lf 1990885)) (node (lf 3506497) (lf 1098993765584617508) (lf 3506497) (lf 3506497))) (node (node (lf 3154436111) (lf 9371846795140289593372) (lf 3154436111) (lf 3154436111)) (node (lf 5436465169) (lf 9371864823832450269238) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 141304022384744) (lf 68727597867093) (lf 68727597867093)) (lf 3408249))) (node (node (node (lf 1155085) (lf 7527109330774125920272) (lf 1155085) (lf 1155085)) (node (lf 8254873651) (lf 9371756729744811786280) (lf 8254873651) (lf 8254873651)) (node (lf 9076798002144061472918) (lf 9298239996915272777818) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084797) (lf 1125981278890655764) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 17044108140551) (lf 7379481339386699038744) (lf 17044108140551) (lf 17044108140551)) (node (lf 2105535) (lf 7896107278036934131756) (lf 2105535) (lf 2105535)) (node (lf 1826911) (lf 891801246838079508) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 13288128562) (lf 3522841) (lf 3522841))) (node (node (lf 1319057) (lf 7822131141761518780444) (lf 1319057) (lf 1319057)) (node (lf 119860593524939) (lf 7600896326860307644468) (lf 119860593524939) (lf 119860593524939)) (node (lf 66528037642313) (lf 141298385092646) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293515) (lf 1062957271447568452) (lf 3293515) (lf 3293515))) (node (node (lf 11879702697) (lf 7895963155152276619294) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 7896107285733515526202) (lf 16174948497) (lf 16174948497)) (node (lf 139104664461525) (lf 9127215112) (lf 139104664461525) (lf 139104664461525)) (lf 3473789))) (node (node (node (lf 918828892453732493) (lf 6346382606463792283672) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094009373) (lf 8043681228427855724584) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 10805641224) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 8707754996888236507156) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 7379517368183718068248) (lf 1253401) (lf 1253401)) (node (lf 178126521434181) (lf 8855401020266358947884) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587351) (lf 2105380) (lf 17114587351) (lf 17114587351)) (node (lf 3309861) (lf 111063962566726) (lf 3309861) (lf 3309861))) (node (node (lf 57727112224777) (lf 7527046286976412385308) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114897932) (lf 7822347327737772490804) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 1098986069003108385) (lf 132507057627309) (lf 132507057627309)) (lf 3359063)) (node (node (lf 64324987412501) (lf 6715425577628246376478) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995510293) (lf 8043744288718243676218) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826975031351) (lf 9224263824355973709832) (lf 69826975031351) (lf 69826975031351)) (lf 6862873421732043227152)))) (node (node (node (node (lf 1543626759) (lf 6862900443329807499280) (lf 1543626759) (lf 1543626759)) (node (lf 135801968320663) (lf 8855364983772758523934) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470535) (lf 9372026963314640552008) (lf 52232641470535) (lf 52232641470535)) (node (lf 113643749955258445950812216) (lf 666610817155891214) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 26939175854093) (lf 7822131139562495524888) (lf 26939175854093) (lf 26939175854093)) (node (lf 8523341879) (lf 6715425585324827770924) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855819) (lf 141296639705100) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162371) (lf 137449020801046) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736230924) (lf 9298059816646293913624) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14362984647) (lf 7600896323561772761134) (lf 14362984647) (lf 14362984647)) (node (lf 2105567) (lf 16375881844) (lf 2105567) (lf 2105567)) (node (lf 3391797) (lf 16509747304) (lf 3391797) (lf 3391797))) (node (node (lf 26941055082509) (lf 7527091322972686172188) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 9371783759039157452854) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177937) (lf 1157559258209747018) (lf 16175177937) (lf 16175177937)) (lf 3375473))) (node (node (node (lf 13490266249) (lf 8043555114444149587984) (lf 13490266249) (lf 13490266249)) (node (lf 12416639145) (lf 7527046293573482151976) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 9298122896727891165262) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204713140467) (lf 107762072190996) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 46731190542357) (lf 6715389545532692463640) (lf 46731190542357) (lf 46731190542357)) (node (lf 499769) (lf 7896026213243641315372) (lf 499769) (lf 499769)) (node (lf 6241755165) (lf 882794047180668942) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 16778215460) (lf 3211535) (lf 3211535))) (node (node (lf 999887088878010510) (lf 8043744270026546003992) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 110514274869385) (lf 9298140893534214635566) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 129749620129825) (lf 16443547845) (lf 16443547845)) (node (lf 3227973) (lf 9002956955159259398182) (lf 3227973) (lf 3227973))) (node (node (lf 12819226791) (lf 9298077833243826683932) (lf 12819226791) (lf 12819226791)) (node (lf 7583965257) (lf 9298113876334496874550) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768852) (lf 1157562559563251828) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3506553))) (node (node (node (lf 42334217707533) (lf 9297996761853464100880) (lf 42334217707533) (lf 42334217707533)) (node (lf 137451705696443) (lf 7822239234749645635624) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401673) (lf 9372081016405773746266) (lf 5973401673) (lf 5973401673)) (node (lf 139105067245805) (lf 9002758786880050085908) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 30238650327047) (lf 8043564126041450856472) (lf 30238650327047) (lf 30238650327047)) (node (lf 2105533) (lf 9298059827641410191404) (lf 2105533) (lf 2105533)) (node (lf 6376087583) (lf 88520618999828) (lf 6376087583) (lf 6376087583)) (node (lf 3473693) (lf 15838576690) (lf 3473693) (lf 3473693))) (node (node (lf 160532187643941) (lf 6346436651858344083484) (lf 160532187643941) (lf 160532187643941)) (node (lf 14631420107) (lf 9297996781644673400884) (lf 14631420107) (lf 14631420107)) (node (lf 1941613) (lf 10805379122) (lf 1941613) (lf 1941613)) (node (lf 3539277) (lf 9224317901636362715206) (lf 3539277) (lf 3539277))) (node (node (lf 11879686289) (lf 7527046288075924013086) (lf 11879686289) (lf 11879686289)) (node (lf 185823237144659) (lf 9298059835337991585850) (lf 185823237144659) (lf 185823237144659)) (node (lf 9298276040563618513108) (lf 115457848393736) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3383707))) (node (node (node (lf 25840603766799) (lf 7379400274593406222360) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107373) (lf 7896125290236420390952) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 891801246032773128) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186634616894) (lf 9002956945263654748180) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 84628054144109948558278664) (lf 7896026202248525037592) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 14295834821) (lf 9298140892434703007788) (lf 14295834821) (lf 14295834821)) (node (lf 17114587295) (lf 13154656324) (lf 17114587295) (lf 17114587295)) (node (lf 3162411) (lf 134153707094086) (lf 3162411) (lf 3162411))) (node (node (lf 828759099802173576) (lf 9371720694350722990108) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 130305886871749) (lf 7896161325630509187124) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994217999302828) (lf 1157536168196784198) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3391835)) (node (node (lf 93091568025198314593337364) (lf 7600869293167915466782) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 9298140900131284402234) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775538359) (lf 9395650572) (lf 136905775538359) (lf 136905775538359)) (lf 7895891089861657165840)))) (node (node (node (node (lf 4764917767) (lf 7822131135164449013776) (lf 4764917767) (lf 4764917767)) (node (lf 1515577) (lf 9371900839435329765406) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 8043735291414593568844) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410315284696) (lf 107761669537806) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 26939175837705) (lf 9150296712871999160344) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819325111) (lf 7600869300864496861228) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967399051466) (lf 1157533965281181708) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3293443) (lf 9002902903167637831702) (lf 3293443) (lf 3293443))) (node (node (lf 990895282853224596) (lf 7896125281440327368728) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 40136939708425) (lf 9150422825756193669166) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105565) (lf 16778535034) (lf 2105565) (lf 2105565)) (node (lf 3424567) (lf 135256305746036) (lf 3424567) (lf 3424567))) (node (node (lf 103365905588364) (lf 7379535384781250838556) (lf 103365905588364) (lf 103365905588364)) (node (lf 122609439662223) (lf 8043681236124437119030) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577896691) (lf 115459526295634) (lf 16577896691) (lf 16577896691)) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 9371720687753653223440) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416524441) (lf 7527055300772736909352) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164759) (lf 9371909876321398472788) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144052860663513306) (lf 129752305074196) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 99516339658901) (lf 7600833261072361553944) (lf 99516339658901) (lf 99516339658901)) (node (lf 466977) (lf 7527109346167288709164) (lf 466977) (lf 466977)) (node (lf 16980353243) (lf 1157560353694859278) (lf 16980353243) (lf 16980353243)) (node (lf 3490065) (lf 111061815083046) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 9371927857734559154200) (lf 1318945) (lf 1318945)) (node (lf 972891882211819656) (lf 7527091336166825705524) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 860199) (lf 135250735710244) (lf 860199) (lf 860199)) (node (lf 3408201) (lf 1108000964973576242) (lf 3408201) (lf 3408201))) (node (node (lf 3288719401) (lf 9298113862040845713436) (lf 3288719401) (lf 3288719401)) (node (lf 14027448521) (lf 9371909859828724056118) (lf 14027448521) (lf 14027448521)) (node (lf 136905641320661) (lf 81372987424776) (lf 136905641320661) (lf 136905641320661)) (lf 3244411))) (node (node (node (lf 13758505101) (lf 9298059812248247402512) (lf 13758505101) (lf 13758505101)) (node (lf 1548349) (lf 7896044225443127574568) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 9372081032898448162936) (lf 8120901717) (lf 8120901717)) (node (lf 139104664527037) (lf 1098959680723894292) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 118208171548823) (lf 7379508360984463310872) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450145) (lf 8043699245025388494892) (lf 1450145) (lf 1450145)) (node (lf 8523604047) (lf 10805755926) (lf 8523604047) (lf 8523604047)) (node (lf 3408159) (lf 108864805060676) (lf 3408159) (lf 3408159))) (node (node (lf 11678318759) (lf 7822176177757792567324) (lf 11678318759) (lf 11678318759)) (node (lf 59928551710789) (lf 8043681235024925491252) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 135247849472033) (lf 68726792233005) (lf 68726792233005)) (lf 3227987)) (node (node (lf 32439284441139) (lf 6641611579735509680158) (lf 32439284441139) (lf 32439284441139)) (node (lf 119861130461395) (lf 8043699252721969889338) (lf 119861130461395) (lf 119861130461395)) (node (lf 9298262528114529304756) (lf 135249057988616) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3506559))) (node (node (node (lf 43433863667727) (lf 7895909108658213191704) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058205) (lf 8043735271623384268840) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 88519813693448) (lf 1794139) (lf 1794139)) (node (lf 17114816703) (lf 9224480003735157653524) (lf 17114816703) (lf 17114816703))) (node (node (lf 84122774184073) (lf 7379535382582227583000) (lf 84122774184073) (lf 84122774184073)) (node (lf 15369674949) (lf 9372026947921477763116) (lf 15369674949) (lf 15369674949)) (node (lf 1056863) (lf 13288874054) (lf 1056863) (lf 1056863)) (node (lf 3309867) (lf 13556842570) (lf 3309867) (lf 3309867))) (node (node (lf 828759099802173576) (lf 9297942725255005323292) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8707854109071898132676) (lf 8043744285419708792884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114734767) (lf 108862456528966) (lf 17114734767) (lf 17114734767)) (lf 3375457)) (node (node (lf 1098981675520925844) (lf 9297969747952281223198) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134705007206611) (lf 9372026955618059157562) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204310421719) (lf 115458116829196) (lf 140204310421719) (lf 140204310421719)) (lf 6198808649475800924176))))) (node (node (node (node (node (lf 1613961) (lf 8043483056850111528976) (lf 1613961) (lf 1613961)) (node (lf 30239992635415) (lf 9297978755151535980574) (lf 30239992635415) (lf 30239992635415)) (node (lf 8117540287063797563540) (lf 9371864833728054919240) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144050661371822262) (lf 747674506507878412) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 113811198713999) (lf 6198817661073102192664) (lf 113811198713999) (lf 113811198713999)) (node (lf 1564735) (lf 9371927866530652176424) (lf 1564735) (lf 1564735)) (node (lf 12765570287955625001034) (lf 725160913262510092) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1056893) (lf 108861718052886) (lf 1056893) (lf 1056893))) (node (node (lf 7969822190145161576584) (lf 8043618169236979400728) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4899528711) (lf 7379508373079091216430) (lf 4899528711) (lf 4899528711)) (node (lf 729169) (lf 14094180434) (lf 729169) (lf 729169)) (node (lf 3506479) (lf 14093713490) (lf 3506479) (lf 3506479))) (node (node (lf 163830319906826) (lf 7822230220953321111580) (lf 163830319906826) (lf 163830319906826)) (node (lf 52232104534087) (lf 9372026952319524274228) (lf 52232104534087) (lf 52232104534087)) (node (lf 16107815086) (lf 1107994370789785670) (lf 16107815086) (lf 16107815086)) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 9297870661063897497616) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825639465) (lf 9298239963929923944478) (lf 3825639465) (lf 3825639465)) (node (lf 103366625961301253300994070) (lf 9298140910026889052236) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056315) (lf 129751902421006) (lf 2056315) (lf 2056315))) (node (node (lf 79724190736521) (lf 6862945483724127797272) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325175) (lf 9150395803058917769260) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 1062926485121409036) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 13288128548) (lf 3449251) (lf 3449251))) (node (node (lf 52231030431767) (lf 7896134288639582126104) (lf 52231030431767) (lf 52231030431767)) (node (lf 57729259970569) (lf 8043699246124900122670) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105553) (lf 107756703219745) (lf 2105553) (lf 2105553)) (node (lf 3408193) (lf 134148203626532) (lf 3408193) (lf 3408193))) (node (node (lf 1062952877965025420) (lf 7822320292945868685340) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436465229) (lf 7896125297933001785398) (lf 5436465229) (lf 5436465229)) (node (lf 16846315731) (lf 141303082745960) (lf 16846315731) (lf 16846315731)) (lf 3342709))) (node (node (node (lf 122891) (lf 9371756716550672252944) (lf 122891) (lf 122891)) (node (lf 4228341811) (lf 7822230227550390878248) (lf 4228341811) (lf 4228341811)) (node (lf 8191327264458147414166) (lf 9298140915524447191126) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 945837291111481364) (lf 2072701) (lf 2072701))) (node (node (lf 117110136348821) (lf 9371720692151699734552) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564861) (lf 9297996777246626889772) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 141297176690708) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 135251071254566) (lf 3424537) (lf 3424537))) (node (node (lf 1319071) (lf 6862900449926877265948) (lf 1319071) (lf 1319071)) (node (lf 1486237360156401674) (lf 9371765743541136310324) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 7584161865) (lf 1157533967026012198) (lf 7584161865) (lf 7584161865)) (node (lf 3162443) (lf 9224263857341322543172) (lf 3162443) (lf 3162443))) (node (node (lf 3288670225) (lf 9372026939125384740892) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 9372080996614564446262) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 82472499068936) (lf 139104933028021) (lf 139104933028021)) (lf 3391869))) (node (node (node (lf 13758603405) (lf 9372080975723843518480) (lf 13758603405) (lf 13758603405)) (node (lf 4094074925) (lf 9371783751342576058408) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 725157614459142152) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513900345000124) (lf 9224254823753788719124) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 117659959230615) (lf 9297969744653746339864) (lf 117659959230615) (lf 117659959230615)) (node (lf 46734412161093) (lf 9298113870836938735660) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 141297311350806) (lf 17114587355) (lf 17114587355)) (node (lf 3178789) (lf 134153572876356) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241189) (lf 6715389547731715719196) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947140) (lf 8043699249423435006004) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 945863682545041476) (lf 132507057823917) (lf 132507057823917)) (lf 3424597)) (node (node (lf 1482805) (lf 8855220868584682405918) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 8043735281518988918842) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440148023) (lf 7305793433487435923464) (lf 66528440148023) (lf 66528440148023)) (lf 6346364587667236257808)))) (node (node (node (node (lf 1006706695) (lf 6346391609265000529936) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407757334) (lf 8855274911780210950174) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 9298122893429356281928) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 9002902897670079692812) (lf 2039929) (lf 2039929))) (node (node (lf 113261375783055) (lf 6862900447727854010392) (lf 113261375783055) (lf 113261375783055)) (node (lf 8523341883) (lf 6641611587432091074604) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139091) (lf 17248124940) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105597) (lf 129752439291926) (lf 2105597) (lf 2105597))) (node (node (lf 10478164982626875768844) (lf 7822320290746845429784) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 117661570236615) (lf 8043591159733843034158) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827037) (lf 2105448) (lf 1827037) (lf 1827037)) (node (lf 3277107) (lf 137453047332946) (lf 3277107) (lf 3277107))) (node (node (lf 3020201997) (lf 9371756723147742019612) (lf 3020201997) (lf 3020201997)) (node (lf 14027448523) (lf 7822257256844736544822) (lf 14027448523) (lf 14027448523)) (node (lf 13577380161132188794928) (lf 111061479784522) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3309933))) (node (node (node (lf 13490069641) (lf 7527046280379342618640) (lf 13490069641) (lf 13490069641)) (node (lf 8120639529) (lf 6641602578033813061672) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415315) (lf 9372081008709192351820) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827243499579) (lf 7305586274501646270484) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7674638256168252833928) (lf 7895963151853741735960) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 516153) (lf 7379517379178834346028) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 17248141326) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 15838576676) (lf 3383707) (lf 3383707))) (node (node (lf 10551960982613844549646) (lf 8043735262827291246616) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 99135754527527676485861384) (lf 9298113871936450363438) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1982692) (lf 115454224138273) (lf 1982692) (lf 1982692)) (node (lf 3522881) (lf 1108000964973576228) (lf 3522881) (lf 3522881))) (node (node (lf 11142112670088899641358) (lf 7822338307344378200092) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436448841) (lf 7822347328837284118582) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867061) (lf 1157560360003092588) (lf 68727597867061) (lf 68727597867061)) (lf 3424633))) (node (node (node (lf 15944059559947) (lf 7822257235954015617040) (lf 15944059559947) (lf 15944059559947)) (node (lf 11585104751533025091634) (lf 6863008542915004121128) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9076798001593970114710) (lf 9372026973210245202010) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 7231871355800711905300) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 30238650343447) (lf 7527055291976643887128) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548473) (lf 8043681230626878980140) (lf 1548473) (lf 1548473)) (node (lf 6376087639) (lf 909808493555621908) (lf 6376087639) (lf 6376087639)) (node (lf 3375389) (lf 13556596786) (lf 3375389) (lf 3375389))) (node (node (lf 29140078370853) (lf 8043492070646436053020) (lf 29140078370853) (lf 29140078370853)) (node (lf 119860593524939) (lf 7822257255745224917044) (lf 119860593524939) (lf 119860593524939)) (node (lf 66528037642281) (lf 141300532297778) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342667) (lf 945864780378947654) (lf 3342667) (lf 3342667))) (node (node (lf 11879702673) (lf 6420241643651337650206) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 8043681238323460374586) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 107761266884616) (lf 139104664461493) (lf 139104664461493)) (lf 3506557))) (node (node (node (lf 1171471) (lf 6641530511643681980440) (lf 1171471) (lf 1171471)) (node (lf 8389107757) (lf 9371846801737359360040) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 88519813136392) (lf 14564368585) (lf 14564368585)) (node (lf 69827243728991) (lf 9076689878363098628116) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 13745439023113) (lf 7527091320773662916632) (lf 13745439023113) (lf 13745439023113)) (node (lf 178126521466949) (lf 9298122878036193493036) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967038111) (lf 11141390374) (lf 14967038111) (lf 14967038111)) (node (lf 3326245) (lf 115462009143366) (lf 3326245) (lf 3326245))) (node (node (lf 89462576903014139050622984) (lf 7822194192156302082076) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 130306155323595) (lf 7896134304032744914996) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 1107993268392067105) (lf 139104127393965) (lf 139104127393965)) (lf 3424599)) (node (node (lf 31339638464533) (lf 6862999530218191224862) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 9371909862027747311674) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 81373255860236) (lf 7986667575) (lf 7986667575)) (lf 7379382255796850196496)))) (node (node (node (node (lf 2617368583) (lf 7379409277394614468624) (lf 2617368583) (lf 2617368583)) (node (lf 855785096552431766) (lf 9150512888952648220702) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65427317907539) (lf 9372062992111659581512) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955258445145505848) (lf 82472901722126) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 44531361898509) (lf 7895918115857467949080) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228243487) (lf 6862999537914772619308) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675210) (lf 88520081686540) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 882787994900398102) (lf 3227907) (lf 3227907))) (node (node (lf 121508719730837) (lf 9371846792941266337816) (lf 121508719730837) (lf 121508719730837)) (node (lf 1646665) (lf 7822257252446690033710) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 17248977012) (lf 1826977) (lf 1826977)) (node (lf 3424565) (lf 16778215528) (lf 3424565) (lf 3424565))) (node (node (lf 90673421238059478307602444) (lf 7822239228152575868956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972619) (lf 7527172402059630149686) (lf 14966972619) (lf 14966972619)) (node (lf 16175177905) (lf 1157560357721391178) (lf 16175177905) (lf 16175177905)) (lf 3408241))) (node (node (node (lf 92919001391241) (lf 8855211853688846254096) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416639129) (lf 7822194198753371848744) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 9372081009808703979598) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204713140443) (lf 108861583835156) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 46732801155093) (lf 6862963498122637312024) (lf 46732801155093) (lf 46732801155093)) (node (lf 499761) (lf 8043600165833586163756) (lf 499761) (lf 499761)) (node (lf 8389369885) (lf 1157532865903755278) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 11140481062) (lf 3408145) (lf 3408145))) (node (node (lf 999903581619609750) (lf 9298122867041077215256) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 119310502125705) (lf 9372080992216517935150) (lf 119310502125705) (lf 119310502125705)) (node (lf 134156258156740) (lf 141303082745892) (lf 134156258156740) (lf 134156258156740)) (node (lf 3293509) (lf 891820483057057842) (lf 3293509) (lf 3293509))) (node (node (lf 11745419407) (lf 9371864809538799108124) (lf 11745419407) (lf 11745419407)) (node (lf 5436416017) (lf 9371900852629469298742) (lf 5436416017) (lf 5436416017)) (node (lf 1675405039931916340) (lf 1157562559697469558) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3539321))) (node (node (node (lf 42334217805837) (lf 9371783738148436525072) (lf 42334217805837) (lf 42334217805837)) (node (lf 137451705696443) (lf 7896026211044618059816) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901719) (lf 9298276037806919712880) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245757) (lf 882786895388885012) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 47830836371463) (lf 9297942723055982067736) (lf 47830836371463) (lf 47830836371463)) (node (lf 1515697) (lf 9371846803936382615596) (lf 1515697) (lf 1515697)) (node (lf 6376054863) (lf 141297177133076) (lf 6376054863) (lf 6376054863)) (node (lf 3490077) (lf 16375513138) (lf 3490077) (lf 3490077))) (node (node (lf 160532187676709) (lf 6641584557038233780252) (lf 160532187676709) (lf 160532187676709)) (node (lf 1679437) (lf 9371783757939645825076) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 17247830066) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359055) (lf 1098987168515031110) (lf 3359055) (lf 3359055))) (node (node (lf 11879653521) (lf 7600833264370896437278) (lf 11879653521) (lf 11879653521)) (node (lf 185823505580115) (lf 9371846811632964010042) (lf 185823505580115) (lf 185823505580115)) (node (lf 9298276040563618513076) (lf 9127657480) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3408255))) (node (node (node (lf 43432789811215) (lf 7526974227183351070744) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107357) (lf 8043699242826365239336) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 1157533965012746248) (lf 14564270233) (lf 14564270233)) (node (lf 14093889002893577273406) (lf 1098959680724336660) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 84628054252200188107210772) (lf 8043600154838469885976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 15369576645) (lf 9371927868729675431980) (lf 15369576645) (lf 15369576645)) (node (lf 778333) (lf 13154394180) (lf 778333) (lf 778333)) (node (lf 3195179) (lf 135253218738246) (lf 3195179) (lf 3195179))) (node (node (lf 101166882300070) (lf 6641611578635998052380) (lf 101166882300070) (lf 101166882300070)) (node (lf 130305886871693) (lf 8043735278220454035508) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399170220) (lf 945864778902454305) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3490139)) (node (node (lf 93091568025198314593222676) (lf 7822230222052832739358) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 9371927876426256826426) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204444672215) (lf 107761535320076) (lf 140204444672215) (lf 140204444672215)) (lf 8043465042451602014224)))) (node (node (node (node (lf 1122313) (lf 7895918111459421437968) (lf 1122313) (lf 1122313)) (node (lf 3825655861) (lf 9298122870339612098590) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907527) (lf 9298113888429124780108) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153058410315284664) (lf 108861181181966) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 44531361882121) (lf 9297870665461944008728) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819325103) (lf 7822230229749414133804) (lf 12819325103) (lf 12819325103)) (node (lf 1126020867820241098) (lf 1157540562351046668) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3318163) (lf 9224263832052555104278) (lf 3318163) (lf 3318163))) (node (node (lf 990895282853224588) (lf 8043699234030272217112) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 57729796874311) (lf 9297996778346138517550) (lf 57729796874311) (lf 57729796874311)) (node (lf 1810593) (lf 17249026170) (lf 1810593) (lf 1810593)) (node (lf 3522871) (lf 137455329034356) (lf 3522871) (lf 3522871))) (node (node (lf 129754989985965) (lf 7527109337371195686940) (lf 129754989985965) (lf 129754989985965)) (node (lf 13893165199) (lf 9298059833138968330294) (lf 13893165199) (lf 13893165199)) (node (lf 16846332147) (lf 141301337882706) (lf 16846332147) (lf 16846332147)) (lf 3506545))) (node (node (node (lf 900812294652559497) (lf 6862999522521609830416) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16711622825) (lf 6715425583125804515368) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068487) (lf 9298140914424935563348) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144052860663513274) (lf 134150351650836) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 117108525703317) (lf 7822194189957278826520) (lf 117108525703317) (lf 117108525703317)) (node (lf 1056825) (lf 7896044227642150830124) (lf 1056825) (lf 1056825)) (node (lf 14832853149) (lf 10805739540) (lf 14832853149) (lf 14832853149)) (node (lf 3293461) (lf 115459861659686) (lf 3293461) (lf 3293461))) (node (node (lf 270367) (lf 9372026936926361485336) (lf 270367) (lf 270367)) (node (lf 972891882211803272) (lf 7600878312461798129716) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 974919) (lf 141303753916452) (lf 974919) (lf 974919)) (node (lf 3424585) (lf 134148204068914) (lf 3424585) (lf 3424585))) (node (node (lf 3288719377) (lf 9371900838335818137628) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 9298140897932261146678) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576213) (lf 666607514057605128) (lf 139104664576213) (lf 139104664576213)) (lf 3277179))) (node (node (node (lf 95118293082253) (lf 9371864802941729341456) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094124085) (lf 8043618178033072422952) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 1319041) (lf 5973385241) (lf 5973385241)) (node (lf 139104664395965) (lf 1107966880112853012) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 118209782161559) (lf 7527082313574408159256) (lf 118209782161559) (lf 118209782161559)) (node (lf 2105521) (lf 9371864818334892130348) (lf 2105521) (lf 2105521)) (node (lf 6375989279) (lf 88520752660502) (lf 6375989279) (lf 6375989279)) (node (lf 3440927) (lf 111063828348996) (lf 3440927) (lf 3440927))) (node (node (lf 12215189671) (lf 7895963154052764991516) (lf 12215189671) (lf 12215189671)) (node (lf 42336231399437) (lf 9298059832039456702516) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639371844329504812) (lf 141304022384690) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3277139)) (node (node (lf 1378133375436881971) (lf 6862972508620426952734) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 133055269994707) (lf 9298077849736501100602) (lf 133055269994707) (lf 133055269994707)) (node (lf 9298276040562678857908) (lf 137448081276936) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3539327))) (node (node (node (lf 81605370723237347941498886) (lf 8043483061248158040088) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16980091061) (lf 9371900844932887904296) (lf 16980091061) (lf 16980091061)) (node (lf 67626206978131) (lf 141296371826696) (lf 67626206978131) (lf 67626206978131)) (node (lf 17114783935) (lf 10066624534) (lf 17114783935) (lf 17114783935))) (node (node (lf 101715094462613) (lf 7527109335172172431384) (lf 101715094462613) (lf 101715094462613)) (node (lf 1026937276964864197) (lf 9298276000423524368428) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 778273) (lf 13288611910) (lf 778273) (lf 778273)) (node (lf 3326251) (lf 129755928952906) (lf 3326251) (lf 3326251))) (node (node (lf 101166882300040) (lf 6715425576528734748700) (lf 101166882300040) (lf 101166882300040)) (node (lf 8117504253868195217548) (lf 9298122882434240004148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16174932143) (lf 141300532576326) (lf 16174932143) (lf 16174932143)) (lf 3408225)) (node (node (lf 134152768102548) (lf 9371756724247253647390) (lf 134152768102548) (lf 134152768102548)) (node (lf 134704470319301) (lf 9298276008120105762874) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310421687) (lf 9396092940) (lf 140204310421687) (lf 140204310421687)) (lf 6346382602065745772560))))))
set_option maxRecDepth 524288 in
private def p24805 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf447d8b950f32147417082d50182049c1948ab900a23ff2194c0c705be0b540d341278d1e1a345e380c70d262f0c16f82d5195215640d38ab881831a343498bc307721a445e284650286147417082d5009a029435c86bb0d4e1aa4363872b0f0603ec07c80b1018204744cd40c181961a3c3468bc70d06145417082cd096e09c428682c5024e04dc504406b818e1a343498bc30d1e2f1c293851d1b6a15642ab8ab9175a03043d7879707060134031806b1096266c0a281cb096e09c419486b70d4a1b4408940c18d1a1a445e2852305c20b6c118822b172a23ec5a380c102111ebe63f868d0d222f145db845d0d1e2f1c2d686830c321ebc35386b90d262f0c6da8557175a156455c80c705be0b543cc81a706530134031884b028a0ca26dac0c71b4d2e56117823114b200f447d47998392072c52c803b10951e5e063868d0d262f0c3478bc705e22eb42ab8da686530ee405240c78d1a1a445e2868f178e0b6c16a8db5018e14c46d485af03f62d1a063cdb50aaa1a343488bc50d262f0c3478bc70d06148c28e85150ae615c45ca80c70a02141c22b845d08c211945de8bb7174223ec1788405080e16ac05f80c51336175c138859d0ca611243e380fd0d4a3e943cb884b0396164a063cb950d261a3c2b88db50d1a1a445e28bc70a46147480480b10f3216ac2d685af176e2d1c20280c5018e0b9417888fb13362e840a184b704e20ca435286d102210ca6346869317860ed43488bc50462050c34185230a2a1b1439e87ad01ee0ca430b80cb084617842248bbc8f3340240588db50aaa1a343488bc50d262f0c3478bc70d06149c17082df0f32266c0a084b704e2401c32982bb045e08c43e387cf14b223ec35286ab0f2e1b5c2c98115076a0ee40268ba1109600f40574799a01202c4349868f0ae215cc6da85550d1a1a445e28bc30d06402c30c87ad0f5e1ed435286a70d561f1c3cc86cb201e23ec0a180fb003e3e9442581cb0772164a807c68f0d1a2f1c34180bf017a2edc5a384af201b09ac329500b846208ac47d80bd168d40265ca86930d1e15c42b9868d0a3a0b8416a90092016266c0358120a01736d42aa868d0d222f143498bc30d1e2f1c341852305c20b6c25b82710ca6401c3e382bb045e08c43528a5911f61e5c0848593007a0ed45d050098d1a1a445e2868f178e148c28e85ab0b5a10245db500784e212dc30c8653200b1eb4801c7c90f8d3e9629382e105be018c0574d5b8dda1cde3bd8736972b1a4c34785730d1a1a445e28bc705b60b5416690030a5e169c7d28b470b5e356c5ca50038b4214ba800c6ad0d9936d63468691178a1a4c2a28bc2972b094c5ca4d5b9b6a09346ad4d379952063c69b4fff8a3a0b8416a811e9ffb047c4cd4ffb849a3de27fcc6930d1e15c27fbc3d90ebf00043af87930d353fd629385230016000c19f4ff388760c527f8c48307ad13c634684f10a553fbe25f811e9fdb12ac2678fea8523115c34482250522179c16286171f7e1ca27ebc3c31fad3fae7de81149fd31a342c24fe7859a145409c4fe582b606e27dcc50d1f720fda7f0c685094a18bc2868fe10ce93f8e2868f8d1fc31c543be47d38d5e1f4c7c64fdf839a056c0be4fdd8fa61f543e24fdb829204727ecc14904ee0a741714fd785e20cea7eac46f08113eae3498faa9fa7168c10d4fd185e213041bf459b8d26166a7e7c34b07453f3634884750c493f2e39382c49f9307340bf4faf9f5e0b1209ac14702693f1e38a86ce9f8b09340f24fc388ae3ef27e0c6ad0f113ece14a8fb29f7f1a9c3d74fbd8a1a1b443e4877e9f7712947dd4fa19f420432380c7c90e013eee2678fba83e70a240f94fbb88a60f4428683f31f731dfc7dbc7c90ec91e1635587850a193ed628883a29f67087c2f68fb1858a3e347d7c7250e2b1f543e941f384be087c0ee82c503e61c543e487269f5b11d43114fab8792166a6a1c40303f5227644f85af1139324e64a8c9305c509ee0e9827b033935066a08d4305c53ea60a58f990a460b8a38bc7b10e2d3e9e2d1852e9f4b09ec0fd41038296040a099c14702653e8e178833e9f431b5c16286ab0e593e7e14e82509f3b1e4c37d4f6b9ed606227cdc5330a5d041e0a58477020d3e660a581069f2f1be43ae46798d0a136433c4f958cf618327c9c67b0b053e463a9879d0da93e3e34284dd0cf13e3634286789f171f243684f898d1616447c3c2c50f361e7439547bd8eba1ee63d487bc8edb1f543b647578faa1d5a3c5c7b90f153e16293851d000e000c1c14a6385be0b5400581a694c31a4c3488a6314b615345304f758b4a3dd234bc69700011eee025874986923dac0c546a38d461bfa34fc6fd0d3b000434f869c8d6b1eec35a46f98f521d2234cc6f902a61a6437446ef8d461bba7bdc6930d1e3dea7c1c6e70de93e06399875a9ec700047b181569eff078c7bb83d68ec31dec3b04f7d8f261d7a7bdc3750ae13de61ec81e51eef1d843bd87109eeb1a4434682db059a1814303843d042d1b9e3dc86e69ee707ac0f146b18f721ac27b8c7930e1d3dbe1a380010e921ea434b4f6d80960d1a7b4cf6905d53dae37e874d8ef61d327b4c7470e671ee43994f678d221a3421c86049ecb00047b1c6e70f721a527b0c7a90df13d7e1da81c90aa216427aec2df05b63d6e0ad81769eb3149c291830d0671) (q (ReplayFast.packedGroup 6 0x10146158b8684f709c425b864f200a1852095c6a50bc21eb430a40c184e212dc341851d0a2a16ac29a901720150266347868d0d26316c25b80990d4a1a0c3488c590f8e03042aa8741170e09c432985ab1411030663b86930d1a0b7c16d82d5059a069c57e812b0182064464940c182561a343498c7705aa0b7c0d380c082571a343498c7705aa0b7c0d38d3715f904a61c08b950f31030e16d82d503f903060c98afc81331a34349814118ee1a4462c852705c20b7c3628099127e119411880f9003e02bc432809b8046030204cc52305c20b7c16d82d5059a0264810810481331eb463b868d0d221a4c62c86830a4e0b8416f81291892115c04c8865015e320401b8a8b045e3294095861681331a34348869318b204a4624845701322e1c3bf86dd0d1e316c25b814118ee1a0c0618293055e08bc1128a8b00d609ec06d80fd1452136c28681310136025c63242938f5a1a343498099170e1a4462c81291892115c06187270d1e316c13881410d060b5416682c50526031430a85e700d6036c514828d201d0a4e34686930d061eb43488c5908ae148c17082db05aa042481182030b56186213dc2e105b6148c084801f0d1a1a443498c5908ae1dfc35b868f18b612dc0a08683007a30541db850d0146136c0378fe7145104a634686930e4e1a3c62d827102821a4462c868301ba037c514806b044a0a4c09482c48183030454541298d1a1a4c04c8b870dba050463b852705c20b7c0618865015601bc09440c398ee1a4c34681c7038a2a2c13d8afc81331c9c36e86c50d1e1a343498c5b04e2050463b869118b21a0c29382e105be08ac80e893f203e13e422b845d08c231246218c150186037406f8a2900d60a4c162813100de02ac43282b10131030e29182e105b6030c08242b18d261a3429182db0562071c04a8a8b026200f451480dd1f31026634686930d22316480f8461182a115c62484f90d8a407449f822b0e4e1b743478c5b04e2050463b86831916037406f8a2900d60a4c1628131038e0264545803d18c9320601b8039190104ae3bf86dd0d1e1a343498c5b096e050463b869118b21a0c29382e105be179c03580db1452136c286812b00de025c0558864a03f1a34348869318b208ac3478c5b0b5e1a0c3d686190d8a407449f852305c20b6c80f8109204700cc0188c80a03f0b7c16d82d5059a407c810c0051f51407e34686910d26316416f82db01fa407c0bf8c80a03f149c291800d067d4076115814108ca02cc07b4c2d828630b280dc01f02fd406616d82d503f1405e348868f07fe16842ea4729858a03e439486c78f621b1a63bd00d05be0b6c0018ff502fe31da80ac7290589404e1cf8582a0231a4c7f446b9828603ec05286c70f621ae23b4c3f50d561da2062c68f0d1a1a4c62d869118b216b42d78c43018a2e1a38fc6ad0e3d2ff612b8bfc8e371f5438d500f84a22ff2806c52305c20b6c00480030211402e24d86270c9d3ef67de8112a01315541c150078462185407d87b51ffb1e1c3654c7f8aa231fa7fdc6930d1a06dc2c24fa58d261a342c14c1784e204523a0c5af20190c8660b87411ac60c846b44fa38d261a3c298857299031a4c3468fa30a9a32027d1c6930d1a3e8c60a4f778db61df26c2c50d1ad71b1c3d887808d531aa435d46db8faa1b6a6adc6190a7218526a1cd850a7636a2616c0fb0f5e04522adc3d51eee0782063c0c7000a156a60bc741064e350a5cac6930d1e1a346168d5b18b51d962418ffa8ab71e645ca80c1182e1a3c3468d6b0aae156c3b28b029ad71a4c347868d18b61d946164c178a4e148c19f86930d221a3460b8da718b23054640c553151531ce546854d18e5305e2938523067e1a443468da71ad632041938c171f47153c5374c7f804e31fa6dac4470c09356e2ad8b02985b1a4c3468c2c9a870c746bf4c778d261a443468c59127e2a2c60a855318e700a463f4c2d8aae157457e40c78806031a615c2db05aa350c0fc4c079ab605523ccc7990eca1e643468691185a1a3c617869318560b7c16d8adf0ab2369c2a6854f180e29e401a817e978b1a4434785230a3a175c2ec85a1080d2f0e34786930f2e15da5cac5311ff1282616d82d503f51ebe36887c90d891e6e354879a8f331a3c34985770aaa1a443468c2d185e1a0c29182e105b60b543cb8065001226dc3d7800302121e644918b6b08ca08c4803884b8b56080a3d7c6910d1a30b43498c2b0a9a3fd460347998d221a34616822b0d1e30bc2d785550d06148c17082db0f2e019400489b70212401c23289228f2f0b7c16a819c8ecb0b7c16a819e8e8331dc639831b18fd177e3ce87408bb3177c29685d88e57001c0bf46f38d5a1bca035c68d0d262f0c3488bc500d62e84194c54d1a1d031e348868f05b60b5429a85df001a07e2035c68d0d262f0c3478bc700d62eb42ab80c71a2501ae035801f0a4e148c7d1868d0d262f0c3488bc5065229642a7822f00d6007c063868f178e1a0c29385230a3a0b8416d8bb70b5a117425786190f5a1a943b2872b0ab22ae47d2884b004623ec08480b107ee0b9403483828e571a343488bc50d262f0c1948a590a9e36d2194c06b003e030616f82db02fd01ae3468691178a1a4c5e182df05b601ac2a78a59018205fa093c6ab0f3e163a060c68d0d262f0c3488bc500d6153c52c803b1096) (ReplayFast.packedGroup 6 0xec01e801f0d7a219c4a081450772028c11886bb0f3a1b2407d80b10da10bd617a8329801a1b9217ac68f0d1a1a4462e806b0a9a0bd460c420386520cd4347868d0d22317403582df05b605fc546854f10c9049e0ce837f0aed018e1948741023a1a3c346869118ba01ac291851d05be0b6c16a806304061b945c4854f151a05fc19a803d0e4e102c4a080b71889018e194868f0d1a1a4462e806b10ca153c546806b05be0b6c0bf8741066a1a34347803b10ce02c435e8063003e1a4462e803d1282119411886b910961a0c0a280fb024e1b2a432c11d1b5234cc347868d05b60b540fd8d5703d62e22372c11d1b5234cc347868d05b60b54372484b809a1a3c34685270a3a15547ff83831392014c617483d8b4a3d9a405c52306760c8460c47c78e621d123a0c741065301ac347868d0d2231741948c188e83149c3a0852306791d06035868d0d1e1a4462e8d0f0a9a30642a7803515191c9e08e868f0d1a0b6c16a8cdb0406330c5c481eb198d0ac605a84b11859018e00f811d0d1e1a343488c5d00d60b8429385230a3a0b7c283850307720ec44338c2f015600ec01c806300c20134546894116062724117826d185a02d415846e599ae080c0f88b888d7b01ac347868d0392072c546803b10cd1a9e08e868f0d1a1a4462e85230a3a0b6c16a820308162e242d88c44856302c42058c44834f1e1c35e40a183960ee4050411d85620b8428e82d5023a1a3434781a717120ac480c41a78d1e1a344e481e70d4e25040d382b1178a0b8416d8523000e0422353c6910d1e0ac43468c5d00d602cc2a28cd6834f1b5c29a82b10d1e1a34170851d05aa069c3538121160630bc062805713911b5e347868d0d22317403582df05b63fd48068003183225040bf8c728d5f1abc69946d1816a04744e446af8322369a158c00905611ab625b8c170c2a194a355c43b01c90316349868f018a1e62353c5270a3a3e8c1c146a5896e09c432981110c2b1f3c300c7870dad179e2ce852e85f70bec1c142b1856216b616a82cd04a1108629a852e834f0b7c16a8531034d0ac6210812905611086347868d0b3e18fa158c2d505be0674035868f0d1a300c56485591f4634da149c68f0d1a147428a849d0932169c31f427b8d5a1b92094cd1f049a33ca04dc6930d1e1e642bb8b950135031e2a7822f1f0e164a061c06b0d221a34600854f14cd026e34682df05aa32a40d1809b1016015c41e409b80a601544ba40999a9a36ac1048d5680d71a4c346851d05c20b5463b806b023e271a035cc770d1a1a4c29382e105be0b6c16a82cd0132032c06180af1f52219449f806b0f32014c04d8c64818b15dc5ca8ca880d71a34348869318b20b7c16682d505b6026406580c31f5224fc11884650a4e0b8463b80af10ca01ac3478c5b04e212dc06280c70b5a16bc6218b871fa2305401280c10162080a063c0c50a4e31dc346869305be0b3416a82db0132032c0618fa9127e0b8405788650136320a062c52718ee01ac28e837f070214cc2aa868d0d221a4c62c82df059a0b5416d80990196030c7d4893f0462119417080af10ca1a3c62d8271096e050434185230a2a16ac80b86530f8e1a943bf87ad0c2a17842248c49083a108464f8c7b013e1432061c06b0132032c347868d0d26316c13884b718ee1a4462c86830a4e148c28e8515003e031c62180c5127e119411880c30b5604a43cc8fd107020dfc2aa83ff0ca61f1c35287ad0c2a17842248c49083a108c1898d7a82530504347868d0d26316c25b82710252044c63b82df05aa015c57e81a318ee0d5c5e140c38d1e1a343498c5b096e09c400f80c5127e1a4462c84650462030405880b301862e1a094c68d0d26007c062893f0d1e316c25b82710d2231642328231018202cc5c380b105b60b5442586d10d4a1eb43468693018a24fc3488c5908ca08c43418d5a8183050406040c580d60264065868f0d1a1a4c62d8271096e050463b86830a4e148c28e82e105be0b6c16a8105018a02c408886d70d561f3c3298555034e04a2063c68d0d221a4c62c845d0d1e316c2d6806b0132032c13884b7028231dc34185270a46147417082db025624fc08280b102221b4c36b86a70d561d9c3e783f70ca60b941bf8799018e0d94655412b88ba050411880b5018303ec3d7811080d70d0404c80cb0d261a3c346851505c20b6c166813714520304627827b127e033c035812b1a3e3f4c31e412b8d1e1a343498c5b05aa0b34095427b8d1a1a4c16685150132032c1708137145213543478c5b04e212dc0a0852305b60b5408280b102221b3c3578773091604ae313862d17f9030604c80cb0d1e1a343498c5b04e212dc0a08c770d06149c291851d05c20b6c095893f020a02c406281111a2e1b5c06386ab0f9e194c060900882571a3434982cd0a2a026406582e1026e28a43478c5b0d223164291851d01a2033c624806b04f604ac62183db09361124300863e825708c42328271096e050434182db059a16b405a81110da204ac10d427b81321a3434982cd0a2a032c17081371452033c068869118b2119423e868f18b609c425b8141048609ec62185ad016a04443698cf30d4e3de43b383f484f71a3434982cd0a2a026406582e1026e28a43478c5b0d22316434185230a3a119411880d118920f6c224849b0bc2189c13d85ab0b5e))) (q (ReplayFast.packedGroup 6 0xb8a81ac35d05de0d1c1f2847d07c140ce102815e9a131a7c0c44d079a12341c17150318b3e1744321502f8d3e061a7ffc3c50b35395622280e48e6b0f9c72a42e985d21cd437c8345070a3ffc18a502d88e60412815c31d1bad40a61df8310a04f3ebc33b42e985d20c5c1898fff881a3ffa812c3d5062e10341894fd39fa61d3a811c35d05dd124e34b8fef0df2124a810c1e5203f3dc434d501d8a723ab280cc3911f9d405e11c8620a01f082c0f2500b8a723c1a804c3350625401e7d082ee99871cdc3a682eb0927330c1a2448f891e124c295500587fe0f7a621c5a707c51e8e62187a29fff0f543ae875b0df21ccc1a28cc305d13fd618b83109fdf3e841754fed86923e5c1eb4feb801e1d7a7f3c20b1f513f863af83d49faf0f941eb4fd38d46061a7e8c2310e5d3f3e19883109f831b8c1624fad9f06061a7d4c1eb03c13e8639980008f4715043d14f9d8322055a0d6c1ad030d3e1e3d486769eef0c9c6e84f67801e1a727afc69d0e22078233ec59f0c8a190c33e865705c536d60c88d6a9b530efc0ec859a9ad705b40a94d5b840a05826a6c349081a0e1418a4c43988634e629c8ed299f30c443ae83850df20d2266dc0110d39335e0db815c998f003471d4cab873e0c42654c1e91095310e29c853f18863bc264fc205191705840af81a902c632aa621c53900963ab40c88c431dc60d7464f838506220c5c65482ea98873ab4210804b0322322c102816102be06a40b181870dea1b9c6218f1299870c5c1c2831099571a640c34ca98e6a3d843c081870abe06a42c585869917322c7894c9f8322012c1ae87470689322e0c88c1783d6212e0f087d58e161b9c0ab47478e8e1d3c37387c98d461f1e0a981870f63058c0d4815c8843167c21047a98f0a1f723d1c5391d811b362c7879b0efd072623186cc818f0724063479d82823faa3c9c1411f411e360a08fec8f130a3c7f046b9876e1ae2356c1410d591e1e34490068563117c158412b896204aa352c1410d491dee22f87c68eef1a2c42546cb875e1b2a35dc1430d750db6256836c8e831a1c3a047318282305a30cc6890c31185e34486168c271a2430941138282044a088c141022104360a0810c821f050408741158282045233ac6850ce919de34286768ce31a1433846738d0a19ca052c14501491636345858c8b271a2c2c940fb828603ea07ac14301e903de0a180f681f3050c07c464f8d0e193a329c6870ca5194634386508b1f1a2c2c747218e621c82384c7310e111b6639886d88e871e1c3bb47238f0e1d0a371c7870dc51a8639186a08e271c8c38946c18e461b0235fc77b0d7d1ace3bd86b28eb31e743ac47538f3a1d4a3b7c7b10edd1d9e3d887668e7f1ec439f471d8f621c723bac7c90ee91d463e487508ee71f543b947838f261e8a3c0c7a90f1914363c4850c8eff1e0c286477d8f021432396c77f0a191a563be850c858b1cb416240018d2a0002350c6a1000104b609f812c825f04fc09740a3828a028a546c3b5151924fe277893e941305245044a2989ca28a2405c68f1015320e3488fac951705345454865829a219208ec14b02390ca613583288143051405046bd89561af2640c46f1fad31ee0a48fee98ef0f0c7e840af829a02ba056c14d015902ae0a680aa8237052408d41198292046208fc149023d04ee0a3813a826f051c09b4c738d163d7a084c14b021104160a581048cd71a3c33546258d221892311c6910c45188634886208c3f1a4430f461d8d22187209cc14702711a0634686808cd31a3c33446678d1e199a332c68f0cc9198e34786628e4f052c393470f83ca1c3c0c4472f858a14347e0872e8e4b1c941624c65858a1cc43974c5b83ca062c387cf9d0e1d31661cf83148e0b1f543824c4f8c0e08546da4c4d8a7e36da624c339067b001c19e469b8d360002062c68f0d1a0312621c1eb02a10b86170852705be02b400180aa978b1a3c34684950c791efe3c987be94c31a445e28a60985735fc6d584191b3d305668484831a092ff6348868d00d6314c2a78a8697bf147428a849c97a71a4c347806b189a18ac5f842fb8a4e147417d4bc58a9e2f4a3dec6330f7a0f6237fc6ff0c661c8c3e147498c5618a43a44bc38c5e18b40314b958d1e1e645ef862917b92e1e1ae8cf895fb2af44b480531055279603b807913c91f1e0a080b5045a03ea366c0fb065a1f1c36646b9804a071402886b88b7f16fc2e6852e951b1a2c0e485510b252a2e0ea80aa94530eec7e74a098006001408d49c7878612ec29545918d16164249fc14b01ba04ea432c3cb0155212e0e0858e90171744261866682430524090474184e21942393c0df046e0472372c50f0a260e0236bc46909d60ef4295436d85ce0ebc1b641318a1a3ddc09846d18c5a077476d46cb88b60b9c19546bd8282098c08846bb88b2034407b46a7828a014c25a811486531a1c25785b30ca50bd62d0840107c1080e2868d6b01ed0476236810480c71b5c101811d0d1e1a3416f82d500c600140ce86a7160634e40c78caa818b168c31f40638d1e1a34170852705be0b54057886700c60674346868f185e2c0c02a80c480c7149c10180630a3a0dfc17a83951f490bd6346868f0a4e202c101c06300de1a3c346869118ba01ac17085270a46147416a820305ea311422e83290a9a153c60c8a8d067a) (q (ReplayFast.packedGroup 6 0x105465e80470032061c37b86b501020bec17b806a85f7019c348868d05ee2c042a28c2a85ef0a6c7c687dd0dc604b2170c68d0d26160c296868f15da2bc4170855715b60d2c31e8aeb0c523132170c0c300ff14fc6d740638d261a342c2868f0d260b8457d869115fe018c033852d0d1a148c28a81a9194a0b6c2228aef0bc6160c1cc8cbd070a01fa170c53b01890b6e348868d0a46145462740c581861aba04cc0671a8635ec29d8d9e80ff018c00c80470d221a3c0c38aff0dee1ad4040807f0a7e151414d84e103960ee4824859080cf02647d280670732030c28e82df05aa00241708fdb0137067c036409980ce2f1416a82cd0132095c09482df05aa030c0d1852700de02ac28e811f1a26323c0c98afc80cf2f1429686930d221a340338607040a04a404c8fe90352011c62d8cf281333e941cc8cae80cf350c03385151f4a0d2c2968523089a0f8a033c0671f4901a62ab8abc80cf026421d82d5059a2f1421e825301861a4c34786830a46147416d809b018a0f6c1a982fb1f0a32040348067009a4034004840b03f204a42d5832117a22f545a48abb133a23f42ac826f01661ab2062c09b178a14b41f0834b01861a4434782db05aa3d640628321000a07e42ec8536818b04a416a82cd04a6030c349868f17a22f545e485571976369a04dc2d5059a2f1412980c30d26149c16f800b05ee03145318007015e15cc0948abb158620ac63f8a32813314b41ef82fd0a4e148c28a82cd0f2e02641ca831302720cfc01980e4813314b41ef84010ba616ac1f1868d0d2218141a58bc501861a4c16f82db05aa0b347bd8257033e04a404d81770432039c8068573155a2b0c55d8a330aa2026204dc2d505be030c0cf8f7b0a3a3f6c3498515059a026c7f4813905c21e1a04dc2d505be030c0cf851d1fb61a4c28a809b207a021c3c3c0eb00da056c2b98a3315862aec2a88d0e81370b5416f80c3033e1a4416d815d02fe4104016801f006215cc04d8a9712d22afc45b8ac51576050405984550bc61e1a3cbc0c30a6d1d2629d8fa50a4e14541d18ffb0a7a351a395c5a70a5d16c606182df05b60b541668db1032235022b9cd370322064c64a454980a63ef2149cb871a09049e096827b0a19031616f82db0e55030e3cb80c51b22030c80886930d221a3429c85490a8e152c29e81271b2e2a242d88d48824f14b43cb80c51b22030c34986910a92151c2a58d57151216746a78d510ae63652062cd0f024e0a4c1c280c5202206a429685ad150a030c34986910d1e1a3429c85490a8e152c0358a8918ae056c3a486071b6d16b6347868d0c7a18fc23e82430f750a4e7fa80c2824f030c06285330642000c09340c5a02206a4349868f1f4a2ff47fc40c39a1e36243cb85270a46147428a8dab052616b40628d531b32365412685730186298424b883d0b4a3e6c19c45738f2e4044348868d0ae636342d28f750b63056c3034573818a1e5c6cc824d202206a434986910d1e1a346af86070c1614b42068573031a061437e86fb0ec23dc41ea81e30b6616c45ff4d5f8f2e40440ad853d1a91354e6c48293202206a47ae8d53040a357a6a9c6930d221a3c34686070a5a15cc2b8818d06ae40440d4804b030e1bf43a68d5306893d766c485ad018a04a2530c69314c22f426afc04b18b50a4e6c482d5059a0a4c6af82569aeb35d42a18d489abf1a3c34685a30c7a11f41218797202206a46a8804b03161bf43a683491aa70e147d24d4fa0221a4434682d5059a094c2d18f5d0c0d0a4e6c480c51abe0a4c3cb90110d221a3428e85151f4a353c542883d02b6125c6a9860b1aa2120c1868bce9a9f14ec6a742938f2e0a4c0614f7b8a4e148c6244dab8b3a358a5fdc04b17f5362629c8d1a9ac714c42974d578f2e40440d486930d1e1a3429c85831ff2365c5fec573070a0d5c025818d17f73f4c1a24a6597a615146ab40c394ca030a542d0110d261a3416f82cd202606e2061c0c317862ff2532c6930d221a3c5428bc30c522fec5ff854f14c92a163478bd31aae153c542862b14bd355e348868f18a331443158bf29a670b541668256824f1e5c0934bcf8d1e1a345e78c130c56304265dc5390a763622399c73305d93296349868d05be0b340dc83990b05305e1028fa88f2f350c3cb8bf985aa0b3460b8d7f1b5a14fc5fc8daa982f0b5416685390a7636246c58bf984a203123cbc7971a861a4c348868f0d1a2fe42bb8571031a14b465285390a7636246968607040a305c6a74ca58d221a346bf8d330a7e36ac3038205182e355a5fccd431ac640440d486930d1a0d5c1bb8bf91afe32942c18399008632ec00c8d571ad3093464ec69f03152fe631386930d220b54166853b193a010c1298d4f049a062c37e873705d615242a38bf89ac73dec6a18d630a7635a25e2c5a717893e8e0b181529a871a4c34683930b051e5e7d283930f2e350a37fc6ff03151e5e34786930a6215c41bb87971f451d260258748a0a7400c396505189060f62827c04b068941361a58496a097010c38750498fa61e52823c79b0fb5049e349868f0a4e147416f82d5024d41160218186a087010c126870e9ef714cc7bd504185be0b6c001817ea07f08e4311503da07202241a8503b811240e61548138996f00f411e8108996b32d465b852aa06f1d841ec4ce78352356a672cce719ca) (ReplayFast.packedGroup 6 0xd2e0a68147029201b41a5808c8fab1f540f146ab828e052c35546c1809634022e8c111025a1b6c36743a38a7e34620bac525029a052428f814b11523234004800302ea200c3f786c1016a02cc42c88410816172c2e885ab10b62174118846504e212dc0898cf518da33ac36983a31f7e05b430c497b864204524a4c4e1053604ba360cc8d001232fa35fc2d30596095a0bacc8d001205d465f464f84e2193a0bac8a919ea33ac0ba814b029221d4646800905b20b4c35f82ed0e721b0405d81e919e11afe05c81f911b905d635f8c8d0012000c0ba802318d905d64f882d9028e052416982dd02960e8c4a4895902ea25ec0ad80e31326033c0fc8149130607a4670497b8292051c4a489f105b20534169808b12f601d465981f903d2260a4f8c2d9029a051c0a482dd029631bc077802319be038c4f8894912b205d40ad808b179e25ea4f8c14b028e31bc0778cdf01c6008c16c814d05ba02cc5e48a4313e205d40ad808b160e2f3e03a8cb097930b6416981f8978b0a2c16243a3816a02cc1d14a63887a0862454c2d9029a051c0a482dd0296001c005800d190e31844548803129221d4077802319122564071817502b6022c5e2897a9153001c0058c6114c6058c4544a63800e002c630800d190e0b640a6814705a60b740a58a6301de02cc64480e303f221044f88a4302ea056c0458b07178b01d46424a638016003453148a980160b2c16e82d905a6324c00688a902da328a531cc8705960b7416c82d31926052c0fc8c9703d22372454cc8705b20b4c0a588a9016607e452146bf99ea002c64641a58782298a010c6bf0e6e1a7405d802105d906860d082d10349113e0e583b90b21112e227851108952f0e1ac835b0ef92e5611a8fde970f11bc23383129643127c24e84e5160310d418a4aff8c1a181c218862495fb0f547c082ec95f70e541a84aed9f5640a42cd4ac5a0061bc2561c39906a12afe20d83d4955b1b0439c4a89846e057a542c33f0625299625e866894c7073c04380aa8deb0f9c37a4a618c8219142cf866a854f0a9c3404a338b0628a62c481d10b35271e18883150f17138c3c5496989de40e245bc4831fd920f60db81608f33181c306846b0c491e5e11f817e8f0f120c3c3478b88d208023c3c3491f2e0f623a4c239207e18942fa8d628def0a9407084ef027509d627a858883a7074c13a80c48deb1ad417746d7808e1a8235acf8107ad1abe27781348d47119c27581288d2719ec30246918b0a16246d4815c8d1f0a84346c4e9026d1a0e11c86248cfb17ec80b464988d6188a301c46707b611222e9c43d0b4a0f7a2e0c23f0c4916c6059845901ed16b67c581128ae7036c082452b89da14aa2abc0910a6f13bc07082a5026d14ae15386030d01149e1ba8350898311e4236860a897711e4082448f88860c52190c7af01ed0b8e23c862485bf228c52380b512ad0b562e0852e859b12541a9425b897613041f0406380c619f212cc063091d080603189c683ff018c36b418580c63f62094c0630a55031603182e280d30964163825a80cf080416781fe80c7018c034862700cd030e0238191191501a609480631a86030c0348d810a76369a034c0631a86030c16f82d5033e01a40c880c50a7634b2034c6930d1a16140d480631f4a0e646a1832105aa0b340c286f50df61e2c3df806906ae28a42b08253159218a4560406980c60c8434982d5059a0d4c23e863104a601a45614523881a40da28ecb7911ce02d44c64515963e2c843148b18889b1d843d243a3980e0bb2190c3211b16350c03143218a7636b217ec29b0ced01ae38a867680c7018c28e851500d60bf4395849885fb1a3c34682d5059a0944320406b80d6347a17dc07700ea2fea050c11301421aa436a42f78462119430b859105c31e6c3d9406b80d63054687853905c220f468d406b8c4e147428a849d00d6343c31382d5059a095c532406b9a1e1a44346806b0a8a314a170c7491a1d0a4e0c8815280c70a4c031868d0d1e14b4170863f1b320bdc6cb82fb0d26160c1cf8cb90d22181c10285850352011c6a8824d18b50bee03182930d261a342c185270a2a0bf41d142e185261a4c346858300c60c8403182931a661a3434985830a4e145403783a305c20bea17bc06305260bda190ccb9073e0bf67fd8d7485f7365c17bc5391b210bce21d83e285271a4c34685850352160c1c2852d0b5a012c149835705e62fec82782fd0b621d3c06286a30316090c5e18bd30a8e2f3a149c04b0d1a1a4c2c183850a5a16140d485ad05262fec82785b10e9e1a8c0c582fd05f50a4e34686930b060e142968585035216b468f806305ee14d414980c31a250bde34982d505be030c0cf86910d1e344c6768d171a1e064432482f685f7090c5e182fa85fb018c5ef42fb8d1e1e64613862b17290bde57d854515fd0bce03180c30a4e1474179837c85c31a34347852d0c7e090c31e847d00c61a443028607107a10341028d8d1ef2354216dcfbf0ef902661f382ec81033dc40f0407f80963dac7b640679a862fe2031c06305aa0b7c061819e80c7350c031852d00ce1a4c3468585194a0b6c65d8d7e80c71a4c34685850a5a019c65282db018601fc03180670a5a329416d81910a7e34fa031c5150a46019c2968ca505b611140d4806301321a4c346858307320e1417084190836)))) (q (q (ReplayFast.packedGroup 6 0x3dc46d5856f9a2a33c47b98cea889334546788cef05b20b4c16e8d0d19d607ec0bb81eb02ce29021c0c1b719de14f4686419f8136051c68e80790aaa052c2d5810f19e20934506890717ee067c14d84e117e20ee41c085850f2a06a436d812f025a011c0678c5a8703072c2c7419f8292268c03c8555033e2b042b5856d17ea2f7425b827100a60e020cfc149134601e42aa819f04da01442b48bf5096e0e06329861502250dae58d8b1d08ca072c1dc86cc841311947e841a386ee0d4a087cd1d021e358c03c419f831a05340a4806d191a0154028899e821f01e40a482d9029a0b4c16e82cb0b3a16846788d0709063404087818d034601b40cf41a386ee067e646818f19d5043e0a38d1900f2149428b814b06a60d541bb8c8d208608141058cdd01d20e4c222409b85a6147c68e814d0136068c3338209021e33c40a681a300f215540a3814905b20b4c16e82cb0296093440a882b0fda200442b883f09aa15bc2b584ab053602cc134819f10a632fc2e8811107620bd406786d51a0e412c3a9848306d5043e1698147029234740a6809b0346082462f8079027a0b740a5880b19e2093440a882b0fda200442784d50ade15ac255845f016a067c42983b10e5a06747c5804d021d026e04d8d1c841306340a48d1d00f20b640a682d30a3e0b7416581a30cce33ac0c78c8d00da0ddc68084831a0e0bd465f8cf103f209340f4883e833f2134317885e80f3344410482d305ba067c03c41a3834618b4314885683472154317886681370534428808d849a33c203cc1a3009a02340a480790a4a145c0a6814b0fce20ac41a87ff051a135404d84ab04c6044c31386cf0db61dcc0968489019603441e7883314c219ec22441a3811a34440a682d30a52147c16e8c8d0346064c2e5838118ae20ba2e5c149011a0b7416981a31a2232340c9814d105620d404d86270ffe098c255807909aa052c3f382d90682122c3bc86d9022202c405980b5105220c481881fc81370534169851f0cd23474316883a811b023404d82fb1a0116be29d8cfc85f70d5c1a9409b86ae05340a482d305ba0d0404d8c56811b34440468209832233aa046c14700f205340468d0105f60824656408d811a01e22a2c025157502362a28c8d0b5e0e6404645af808632b403a80710ab31a7c8224545829a051c026800b00060b5442e8cad00ea011c038902e85ab33d429285290fde0cec0ba4209811a0e144a38bfa80f3082403c867b0433346429c8d0c8413298403cc1471a3a344410480790ab20b4c16e82190c5a067c4ec4219828e344410480790ab20b4c16e819f13a508260a38d1d0a3e0b4c3348079128a317c5118a11095618bc1318a2d0412092c0a3814d104e0ee40e5814b113e149409e8f89058a180408880b50166286c4fe85cb0a8a28aa104c14b028e227c1118231140e321451541ab835205340a38385043101e616e8529028e147c16980790cd234742cd8a0f144218b45134079828e01e453081ab0afa160450a41ab94c201e40a381ab13c215ec4f341ab94c201e44a2814702920b4c28f814b0412318444d8a27035619aa104c67b028e317c29282d9029a04f4169814b0c8e12dc13886430b3e188468a82d50af6282c449881b142e0a2c0df82310b5e0b1410489f485ab09c425b82d9029a051c09e82d30296226c5078823144a0a2c0df82310b5e0b144fd82098c02209203cc94500f214a416e859b04110866048894c8413147c1698147144e19ac0a5889b029206ae16a85bf13f603240598cbe80f3191c3208385028e149416c814d0cf63464321859f19e2188403c8cad012215f40db8cef043208245024079828e34544a28c5f029a20440d58815141e01e42be89de902305340a38821144215f44f241ab84e212dc16c8147027a0b4c0a584d1035620441d689510afa222c4f484650b5e1cb44a789dc92a309c425b82d9028e04f4169814b1136289423285af0e5a27ec4a7cf8b104b07f40588110902305340a388110afa208a0d5c27105b205340a3813d05a6052c1458079104a1f8c11885af102607f405886bd0c0206ac16249478352022a4a2c149028e251c4a28952929b01e465649458a3e0b4c3358149028e052c43482d50b7e25144a680c9016e32fa4a3c1470292253c4a3852505b2191c3168d1d0c8219ec3218d190b3e188468a8951191f184468645cfa006194216ac5cf05a932263da861894c30b4c28f8a6085fb138417e4c878f36113a642c52505b217e4311421985b20b2c10c471b8e360832640c77d18ff1dbc21442db8d1208c423282db0c2d318629482dd0b35315e6808c8d06c23442627c0b905dd31361888315062e103457e4c439856392c1f48f2a98570f9c1f58e44982b063c0a94a8597be2a120d6c0470359301e6ae81eb1a752ff622a84d70a19172e11d85cb0c491f560c887d497f3085441e4bdf86260ef418a46458b4619125eac59f0caa190a5e9c93f08da037416481048d4713d4340425b8776169c12d85a718861a8c1f04bd187d20f5a5e7cbc91afa14f46a24bc98a76150c6a54afb8a3e14a428b8525196a0134001833f18ce0c9c0ba49f1991a0104656408d829a051c04648a9829a051c42ec39501190d2e3608047195a010c646852505a614a416e800b0696067c1bb8afb00060cec0ba885b99ea1fbe67e831d18d9) (q (ReplayFast.packedGroup 6 0x9348104cef890609343dd4ced89060f9c0f58ce1849a3dfa66fc04b06912096165851f05a609544124733862e1cca3c0c483070a3fb20a9c78102a532f600a901f1fcd325e0258c96802f011c00b4cbba0021f7a65cc5391d8d32de12a80788b0f0e7c0db85868bab17742ea823b0c9132d629c8eb2996714e47814cb18c8e079c2ee4caf87d20ba20d6c44318b1005e00b81ac995314b42218608994b1d4c3644ca387d227b21bdc32700223fba1bcc37906f5325e6478a28992b06440c34c938dde1c4c42f4a4182da2902647c35d1985288634e8a20990b0e4c18a443f887e31861ce831498bb14f47834c578a7a3ab232cc4bd093118f60c78df8873710fc1cd8314872314b433d85830c7a0e6c1c8865902512bfe1028afe98a7052c169814905b207ec0644c519de614c477a47c783221f1a601c0431bf506b634e81ac9803006c8034a159d42155e62c839f036e20f466b8bff142a155a5ffcc59073e06dc41e8cd70aae00ec1884bfd8a7a3af20dcc2a303710bee17d82ee97f73bc429e8eba93db1d8c39c89e085f70bec1eb4431802a1b5a19bc431066d16667c989ed0b323eaa5fac7530efd2fce29d8ec097e3327c6544be3849a062a5eec53b1df92d4e73c8bf91ca52d363b383f4966f0c6c7f744a18e6e128258ec5351d492c6e29d8f109633010c0c78f62957f13cc09b43079e2614c4788430587d20c1c350830486130f9c55f430786120c1c57e4b15836e1a4257dd0010fa11e8637987a0958301047f74aad8a763b4a530c019144a215a520c1e902a928ae29d8f069453064437686fd0f8d289e37e8188944b011c34e41ad8dfa06b2511c5311e9928860f48856942f07a47ce4a1583ae05740b0823502fd1e063c0855e942708540af4a1183d220c23e1c7130f85283e29d8ee2941714ec7464a058a7638ea4fec53b1bad27ee29d8eac817707c41f780bb155a0bba4fac01113df3d946da49ed8cf628a47c949e98f8200447d049e78a1e1464223437b86f604a24f2c7370ec2278681282ec93bf10ec18949dd809609344ee87111ee5277600e869c8f031e04374485d8a5a21724e9d01f03c5271e18e8fee934706d40b0499f853a031207fc52d01fd0cde19b831281ff10b45c383de81bf03f407f80df02be3f240b04953969a0c0c5a4429f9f3e094414f816092a3143c288840a929f146c290840a929b19ec31e45838a5a160c2b1863c8c2318445a94947968627b406888d89137226c4fc80cf11c5251611b810491370364069888c8dd70e442ca85868103055404086ea833712f433141998336066406248678dde1c4c428485f83d6214242ec67b0c0d215e37688558e222146428815490a714ec712485182c640cc0f0484f8a5a085433d874102be181c21985c0860b1d8c39c83d5060a0bb21b8c38f06e20d4212dc495059a096c1aa484d897204a241fc6e70e163dca418c24d0fa920be20682050c1e1822412c49b00f10bee23e82fa90470e4c1a889c706a9206e1ab83171fdd1d7e3af83d68413050c10448118d0a3eca0e4c1430391031e34480c68f13134c3c442db82860b6a405c3a917f91ae60058afa80c701e403146ad88c61ae2352c2710d5916c611485b08c8b1a1c35245c78b8e1912327c23f0c751456232851482f712dc327417982f60b5c0bc4573846e15ca301c4e30c051d062d18f948d27168c3494731896e1d02351c4b70e610aae15586a2900311d42e042e384820b8a33ec46b0cf912ee12084ba8fff11dc65b47c1864e0bb2366c3c10155128618d82ea893f1284287849e836306c40b046c1842a058234fc2cf05a23d6a326c4610a9a185a322c27f0476190e33385190c49190625e86668c7711c4312461584f218ec33345af838216422b7c1cd05463f9228ac2310c2d11267db86c487031784311436b88860c4a04dc62f013509166c280f88357158c297419f896e194a087c76707ed026e147867480f301e404682188123051c0a580e4811b19ec322407980f2145c165808d048a067a046c0911a3a149428b82d905a6147c16586671a2a023468c86810c4234343088c5118a502362f08d1505a6147c33380911a3a0e0462f852505b2043c0d5809b037e18940468147027a052c506890717ea2fdc5f9829b09c219347c682311f5d06ae0a3814d0cda33c41268a0d0c66214403a87c1035632b43a68be3073234043608348821f023458c409185a6147c0878667012109166d58680812334740488cf1049a33c468a82d9029a0b4c67581fb03d620fa048c3811a3a01e4122844906d60244656436b98be155429282d90c4a02340a3813d0292052c4ef88cb12f2135403b84ab162a15ec1b54449828e345416c82d319d60244656807519e207ec12681eb13dd02460a38d0d029a02441cf85ae848b112468a8c5f0a4a0b642b78625037e051c09e814b0c2a092c122862d128228b462e84d500ea14540974615837e051c09e814b1426242c6018c0109aa01d414b812f0c9a14561188fc08893051c68a852505b219b431784d30c521454508829900ea04bc37187dd1f1a178431084488b97169421c83e28adf14543168b368893323c5ff43819a3a33c41268381033e15bc224458f87320d522b7c1a9036e32b4023818b0df63dc42b743818352347403c851705961a041c08cad008e33c4126818b0df6) (ReplayFast.packedGroup 6 0x19a20d0c27904ad05c6236847307bd05be0eb80ae82370934751411988ce130c0944063854a039c09a403389ba1a140e58fb08063120c77c402f8686129c3968775091500ae017823702320a9406d8217005e046406d8237028a050415e82c10a12018c0ac82a50436178400f8005006200cc01584bb0ffa200c404855302e2185a08cc063133d045e181838c817f16448238676805f018c05f8141028604fc43486f710fa05040a181450fc2142c284801f000600b401781db10d621d44408551023221b40fb8117031e328208cc1db110215440ea81a10d9a155443c8a8d06061e7c391832c817f05040a18063028a1f8409f8869010a21e405f80e110fa00bc43a830f060633ea05fc1410286018c09f8869054a04dc0a08143027e21a40a287e1010a020c13a406380c6000c13e8dac80c71214001850505820af415c8143028a007c25f811b02b21bcc13b82850372018c3f587e70fda1f943fc81f7029e36c40b787f70de218b42e74063837202fc3798277059e018c15280831ada038408c41b98de609dc08d84bf090a050c0a2815b005a13fa05fc6f3050a09dc16884bf02360564242800300c60a940a18145017e15bc2bb40bf80c61bdc24280030a0a0b0415e82b90286051400f8db1039e1fac3f387ed0fee1f943fc81f7029e18b405f411b800636b40dc855d097e12140018063054a09dc142821701c204646d88005000e282426283dd0bb1046625f84850006018c0418085000e00b4504802f098a132418781191b620d3c08d41198286046411988ca837312fc242800300c60a940a181450de60b4413b81b90aef13fc05585130271073e0ed80ab10ca1b341e3834f061e15dc0e7811a8de7000c6d645d9828605143fb87e70fda1fd43f987f9039e0f44664862d17aa36922aec003059e36b2119c1430466060446788cd05ce234227fc7e90fce06043f644bf800636ba0b8c1710de61eda242c063054a036c09b850f1411073e0fb8d35031e329a0b9c0831ad9046e0a188c3117a230445d88b906860c0c6b941198286060447e88a711b62414480814f060634a208bc2c1057a154454687a102e502fe0b78ac50ca102f61e8848881530b9c6b24063800602f40318005028a04fc08c82810056203a031c0bd00c6050c0a2813f0fc6222402f80a9039d02f60318143028a04fc05f827d017a1f8c0538dac817b09f405e8003023102fe0018a090236121408b802b017d1216262811b028a04fc3938cd10056207440f80070066336440b411b80c6050c0a2813f0fc622340548da7111e060444582a3034a176408d84c50992225424288908237001408d4485827e050c142889f0aba0ca43e287cd0ee61d4c5048357027e050c142889f1126142c28284ff022e12fc1a78899068618b4667848507d20d9a2ecc13f0286224c0a287e3027a365463d811f018a22441a78899098a132c11c83430bb222746c942339932063c69341f78322064c64840bf8a12141415e82b9028a04fc08c811f016202f405f84c90996204c40e8819104e15742d983290f961c5c3b381f707ee053c173880d007a205a0e7c2810339018e0e7802b039e08dc0a2813f0006001439381190236207c1688277050a09f426284bf102a209c409881d19a220842d983d10c5a36940318da0839f050c0a2813f0fc6073c140805f1b6e146c08f41cf828a04fc0a187e3027a22246d3888f0302222c2b782a3039e221c11980c504fa33a2119c13f028622241198ce9911a053c6744db780be2a2a6cac0611b2936c625f8a089b5f0a046d6c005023136a61738d989adb057410b41db879a076a66cc145027e132425f881910420b9c1e88d6499a31c9c08d84bf07b933266648d6519a20fbc6d04cc999b233241f58d6c99b30f9c1f48cd89b4f09dc7cf489d828604fc44e888c87fb0ff46c6499f828605040a2813f10d200ac3fd49478466267a44dc89b128d367e25c84e7025136667758ee109063b7a6cbceb51d56120c75447358e6a3cc479983eb1c9d1cd66cb87351ca1365e1f783e91e692afe0458abf011d364612f8d908e3f1c7c3ef4d958992047a6c8c2270e491c2638487de83b7076c0554d8d8b420f820e8c2a303a203126c5c4750c3915c62ba85710506130c3334d898d261a0c3a04d818972119c27181289aff0a147ed4d7b897a12726bac04506be0d1a6afc4790482188a6aec2050101355e1f382fa9023136440846a58d0e1a92511c5351445354e2d090048cb3196431f46eb8b0e335c3758aed83b22bb26a8c59f1ac5353e1c983109a9b0e141a6482f87ce07ac2db83d5105e078217dc7630e720bea6a5c3af0f39195632a85789a9314ec78a4d478a7614fc78a4d439df2350629d8f169a7f1a745144d3b955a3b320d9c2130366058235ac4830d6901fe0c8848306ba01fa69bcef71a6714e477846b58d6a408a696d0030ca5347e7e38f8c8f8717bc2f487c303c932c62ce8bff9ee21efc0f18cb10c611e061f387808dd70e7c62c81b717fe0c4423486eb067d1f0e3e186329a3714e478b4d198a723c4a649d01d1d6527b61f38c9313d932e632a85dc8a8332e476085411e2932e629e8cb89a2f126403c4d1383d2219a629c1e903c21c4c6514c4d8a4a147c2028c528f031e046264d0f8d423fdc3a78d4c9a0b0d7c0c7807e93c30f9c4f04cf38096))) (q (ReplayFast.packedGroup 6 0x2a1423a85810c1507fe07e80e483fb132c6bf41fb83f637846f181ed1b7d07ee0fd8de503e237020fdc1eb03d237120fcc699031107de787824d1da107be29e8f1683cb2ff477e411980920e243c34021804204620e8c02103a107560108d9e83a700846c041b98042251a0ccc02106f1064e0108390830f008412d4175804206620a6c0210f15052e01081d28293008412c41478042080209ec02103fd04a601084f0824b008409440c58042031207fc021062a13945ef83df01fe2132091c21502be182411f85c90c7503be010882281771a1414a9014811730fc620862b17cd01e60728237021101c619a89de80a31a8439d830a807f1c448074021843200fc03c8021000e014201fc07905ba14a4010803f0a66166c29a80710a4a145c28f848509323e4c6c48393088d01e6169851f004200fc29985350cd60b2c03c82c104a901460288021007e0b6416e817f19ae05d429a808b0a4a1894296834b01761824102869d0e22061c67840bb804200fc29a83db01de10e402882d905ba05fc05d40ef85b20b740bf82d303f605240a58c711a4635546ac838d198902ee67e903303c9014603882d90596085c010803f0a4a14d431282d310ba014465b408b801a0082028c03f0042149416c85350c4a14b403882cb042e182428b851f10ba126c21c8bce807f022c2d2852e804333d4028802103720ddc64681f901de22a4656801518be02ec1ab814d028e04f40a4814b0d421a7439c86ed032631b40ea803f02c600146758cbf05d60bbc0aa831708b60fb413381ef016e313c0ca88690fc2049409183b70e5d075667a8051004207e407788a9195a005405d881a832733d40fc802106ae02ec0c941b98176008467a835703f214a428f8383000631b40c9c37b1a1903be05d8cf500420d5c0fc8cfd003a2cdc68640bb80a20d2c05d858f13e102ee028804d00060b54454825680a3064c65f805118da33d401081b906ae07e407780bb19d506e613a8d1504fa00820c9c51f0a520084004837e82eb07f40fc40518042147c294800306fd008667a819300420b3401081f902ea0054028804105b20b4c16e82cb1a0e07540dc847d03ed07560fc840d0836321467e41b985960b4c16c82dd1fee341a0bac051032600840fc82d905a60b741658cad11520d4c02182cd19fa11f468380cd883600747fb4051991a008400183510a4a14a419f817507261fba010c14d029200841288c8c80430df40fc82d3059600840dc83a300a20334350874f1a0207547b643a386be34021bec0451a0106e61be81b880a305240a58877029a052c45d80510fe10df60a6814702920df44a5805110310df60a681470292015c02a87fa84a714c432a41fd8022005463341b9829a051c0a489d51286014c40741938a4a0b64169851f0596094c0c98cf1074607f42058cf51a2a0df40dc8cbe874733c40c98d1505a60b2c129807906960df41d1800518d90e8e0fc8011012233aa0dcc3ef03da2d3a0c9c48505a60b2c129819319e207e403c834b029a05241be8c8d00da000c0c68c6d19b6289a0c9c2d30596094c67885a105a60df467a81931ac606e20c9c04d05a60b740ce81931a2214c42bc419386ca064c55e437d849a34721a4c0190d3909f62cf85290a3e14bc210853106f907e666e807180e233c203dc96510da02dc4b7407184fa01c43558147029607e4071821500f507e603882d9028e0b2c0a581f901c909f603881470296039421e83a283cb0794388818684a3008403641f994c6038a0f2c34b0d3a004c636418783c233ac0f48cbe8123407c7b9408b9f4e1212038c071060207940a3814b01c608545e48071828e052c0718091030e3334038808b05b2051c169814b03ca167407285fb03f234ac0f4825107ca0fa42ed85351ac107962928517028e052c72a4187811602440a3814b01c6061c072840d040a09f403c847d07b21d8c38981e1197e07a469e85391a610246038808b0a4a051c294814b0122038c0728205081a0ff41f2840307aa1d8c389800503ca090c1a4833f1a9d0ff60a482d30596052c06481e703c21c443b081d507b102462928517028e05240a58d2b07fa0324048800503ce038c2228c75040a085404081651a890ff6038808b07ca100c6b08091000a103442d8afc80e301c40068c4c84a3051c0a580e301ca0814206855a80e332fc16982d903fa147c2928409011605340a38cfd1a2a07b41f5884313ee0b4c16583fd04a222a403c8257195a11f4038875e83ab11f40ea408b9af2061c04544858a2e20921a4c5170a3e345a0c3c1470296110c072408b9b4614e46ce407b9b0e14e46be402185a60b740ce800b05ba0b4c0ce8009000633d4026818d0a4a14a419f817500420c9c6378c7918d201ec0f48c7080f7012c0a6814702ae1bb4374874d1ec206240c38243035201e4045847d0d720d2403d8f6280431fbc16c82dd031a0b4c1658d311b1e31f466a804b093a055c01086ed07d2336c242449d99aa07a46aa402182ae0084376448599ca1aac6ce43fd8a2e147c24c81f684eb145c28f849d04e90e360f8816d05bd0c5e0a6814b1fde000418b86e71f4600fa160c5a3129909f616982cb04a109d635f807884af011c65642338026271a0fbc2d30596075612880788243132c090417182e204120e7c47107bd06e63328a6507fa) (q (ReplayFast.packedGroup 6 0xf141dd8a9910522a9454e854d00ee04bc64386e0812b0e94141827904fe0a144b2868902820b3c12e8647021a025436e86db1f161a54088846108ae11940588a99154222cc1e1811d08062a6a04ac3a50a362a5c1468689028204bc04a8f8b0e5a118422b8a99154204f41e58a9d00ee20a204aca97051a04bc0968015074a04341f2868904ba044c0888041016201d434e88b30f4a082423280f107b202543da8829079a0f2c5528a990a9a16e430c410d8d12050412e8a9f08ba1cb42868f8b04f6044405880750939040e141827904fe2a5c146828512ca1a240a0825d05a20434550813102061b3c7c587150db604bc0378077105202b400f83ab153e1174095872d11660ea401c8a9887570a0c13c827f152e0a340e98021154613b4555822f8c5e19da098c27f05060434550828512ca12c42788467153d040e13f8283021a2a8413c8a97051a0a144b2868902820b3c12e8111016208bc54f849d08ba047403a80cb020604c4414422f84fe0a0c0868aa104f22a5c146828512ca1a24167825d0986074c2338021154613b4555822f08ca22cc08e80cb086e12fa117c28304f209fc54b862f051a0a144b2825d05a2131433b410d850609e413f8a97051a0a144b2868902820b3c12e82d108ae043436d84ff0d2a0eac1d3822e834b069454d44ff85a20974167827f05060a144b28279152e0a3408686df0ede115c16384b109562a7c55184f10a2211cc23788b315320344181842b0bc2178c55586370d0113c6141827f050a25942558aa3094613c4092410d88ae1a240a0812f025a01bc03b80cb01a220a445980ab015a00dc026801f007228bc54c855307520c0c196873d0bbe3e2c3bf810d096202c48168a9e898b05043eb87dd1f161b8c3c28113025e0eb4026806f098913c6141827904fe2a5c146828512ca097416884e309ce2a8455585e31f1e1f5c3ee8f8b0dc604bc096806f00ee032c06c80d110522a5445980ab128a0134058810c897f04b436e8f8b0db61a240a085d1022602c420384bf0d2a11842328a9911660bc40848a9b0072014c41444bf87520e9c54c82f1153512ee2e286208807032c141827904fe2a5c146812d0dba3e2c13d86db0a420e9428d828512ca050412e84b50ba2044c058805310520f341e583c1154a2a6454e868b10161a54550846108c62a9c45985c5080610f4204410384ba1b747c58113009a09ec36d828304fe02e41f2849d01620b3c1688103021200e454c845b097614343458aa5079a12fc2638569000e0e0a25dc28304fe0b441d783b5045f2a6c0decaa5034b15a47ff41038a4211e423b846d015e2a9c54c8aa1006e1a24517880b045e2a7439281a5037a2a3a03aca97051a04fc167825d05a204b409780cb00de041408184bb023a14842288477154e2a8454c868901b22a5403a8829006e02ac517804d045e154c08986d30c021b647df82c51016185c0de8a9d0bc62a3c2c08aaa80eb1a240378a97051a04fc12e8075076e2a3c3968f8b02260254397822f0ade28ba264c3af0e5a3e2c089804d00a613160558828897f127405c8a9b0dba1b6c7c58113009a02bc01c800715320ebc173845b19ee1a5224ec485116602d454f4485817202cc45f444780ea06fc0514445888a111c4d784a51365111e25384ad1375111625884b509563072211c0cf044603e2098c13f075a01dc098441f87a2133c640413189be04c206dc0db09ea04da201c479048218821fec5ed0ce90fb61f683fd115e036445243fd819e034452b43ed939a221c06989ca822f135c08b43d9828611943c243b989720e8e1ed849a87270c0c069842a872317dc324410f865202dc25785b3021e1f2a10bc3b9042d092e114824a871b034407c437d8952194a1bdcf711efa1efc0f183d70b6618c21bcc633031619b40d48588869703442e84317816a0302185c26304da09a454b42dd94f612b453a42d9831e156216ac3d11ace3eea169c7570715018e03181388597310c7948f2d07de391a13ec1eb1c7e07a476b41f184fa07a40f88f3e84fb09f473b424b816e03ea123c24704950afe7c581108497092c76d427d83d6396a12cc2590f9d09d66fb83e71bf9096e16282598c02044212bcf011e16120c78f4255899e0f442298b4d0ef9094626883a7005d086622c872c840308bc2a78616810f02b41008085010e273a100c9d701062a420e4c1c1178903b622885210286103407680b3016a2a8c54f8a99154a133c238868b0a1a1df455386d920023efc39f82310a9a044c326804d040203e4211832c81db114429081c904a2007c0768af304321a2c05680af009a1e7426d84d713b2021457040ed803e11442908143099e03b43c6850d009a1b6405786bd0a8a20aa076c0ed0d162be423880c919810946228814304a2133c12a850d057e030212ac6d920021af407d8229152d09462288aa3046f08a406042178396028a0e4c45102861a24118821701f63ff436387b50efa133c5678af30a9a193420f81c8842f1a24307840d08a2148400f8201009a1e743c684db09ae276410c8ae1010a02b2100c143003e02bc1008217043212ac26782370d121cb47c5811101662a640128828846f2b4c012883884332b3c0128834842f085c56883b91059085e01283b5106d08065668025106500d610a8443062a0c4c0b0815f006a) (ReplayFast.packedGroup 6 0x1a14555812909da2a745508303061e33fa02cc511099a0a0c13c827f152e0b3c22d846108aa2a7c5538aa10976138c27685e115462aac3178674809f097416886d904f6044c083804d00de02aa01ec4cd028213a427a84f309de2a8c5558a9d154218bc342828f0752202c22a87850e421b643ee824f02260ff402181e100b21ac4385403984fe0a0c13c8a97050a2594266802315320504167825d076e00e401e88b308c6013c4e884e909ea13cc2778aa315562a74550862f0d0a0a3c181877d0f0a1cfc3ee832d0a7219d2027c511099a143c146804f00ee2a7409484eb15562a8434280d1024d013e09786e10db61aa434a82c3014500f612e8285050609fc4b28279152e008c54c803d022202c41678039076e13340a082d100e6274403a804f01121b82039c511099a13a427a84ef0ae62a8c5558aa1152a18bc342828f08aa1ea41fe404f876e1444266850f028201dc03a8a9d0db604a42758aab15421a1422a8694807b0edc54b89650a22133428781410d9e1b6404e8715013e274403b8a9d025213ac5558aa10d0a11542864039952e259428884cd003e00944598f990212032c05881110d9e1c5436d809f13a20a340964023850a0a0c13f896504f20b3c12e803d007220a40118125015a044408980b1009a014c54d804f003e042424e82f112a219741c1404f84ba09fc1418279152e0a144b28141007a00e44148023024a02b4089804f00a62a6c03984cd012e2aac27a812913a22a74146812f075a1b843548217088e2a942be8a8e812f097413f828304f22a5c1428965028200f401c8829004604940568113009e014c54d8073099a1a1404b84e909ca05344e88a9d1542252408183ad0db62a9c34a845308b22a7c08ec8b30b8a0b8a04bc25d04fe0a0c13c8a97050a259401e80391052008c09280ad0222044c0298a9b009a1334551862f012e122424583410dca31dc32e865b153e0fac78f4097850609e413f8a97051e1d0c3ee867680e7013409284cd012e04cc4e884e909ea13cc2778aa315562a74550828f0c5e01cc08e87790e861c843ee824f07fa3d7a099c125099a0a3403b8a9d027a04a42728aa115562a8c342862f023a1de43b9874304f61a543ee812d082619d208ec48909160f441a08c77153d02b654b8125099a1b3c38a86db0ee6027404f89d1051a01dc0968a9d027a04a42728aa115562a8c3178675083a122204fc4cd09d213d45518aab051e08ba04ec6cf0ee61b6c38a86d9152e25942668141028e2a8408389d109d213d42798aa315562a74342828f0c5e19d41d6848908221432011c27f050600e4414828512ca097416882c70a22114423a846908ee04745538aa1116608c401d806f004630b407d80530d922a6c044c6a9042e2a94041c5690b3500ee08886d30d8e03dc35d80cb02762742011c27f050611dc4598475154e08c4344846915420a144b2811d08a2050413c8a97059e0974168806f0046027404f81110da618047c586c7058a1cb435d828b09ae274454780891539008e23b88b3004628bc00f8475154e08c42348aa1023a114408a86cf0da61c1436380f701a62a545ca817d151e056414581bf035d00e6142828304fe25940a08279152e09741688039116600ec228847508d204745538aa10d1208c4099801f015e02b402681150da6180436c86c70d7627440418085151e2a740e484d7154a14341d381a4826708c4060403b84fe0a0c01c88b3007a0a144b2827904ba0b44092813310ca02bc037801f007628bc1168275016205cc24e427592ca030408884590d9e2a8436d814682e70a0c13f82d1026602bc01d8a2f003e219401e8125007222cc13c8285059e0b1c13a833908160bc454d8625154e1a24232833b145e08b403784cd12ca050434a850d0db640040a380f91542032c06980d1152a05cc4e84339807a04941ff833886770e9c1d08a9c86730ce41ce8b0084eb08b401e8125099a0a0c13f82d1080e3f5417885ab0cba171454d859b154e2a94344854f08ca0ec41ec8c88826700f4092827f050600e4459804d04ea007c01d80a7145e08b4141827f04ba0a144b282b1153e0b1c08986cf0da61c5436d86c70676274427781331542032c22c80f886771334141827904fe2a5c146812d01a20eac5504275807a09fc141828504f20b3c12e82d1015a0024037812512ca002c02e833b04ea2a6c21a8147080e1b747c5813084eb318419d4147899a2a5c27789d1020f0a340974039859e0b4423b8038807b0a14141827f12ca0b3c12e82d10a32131c261865f0cc212f454d81310da61b5436386a9028e00f40838039807202bc0048108820f259454f8a9b019222cc08380af015a002c71a833b1c7a0d7471c8395069d041e00f803b0ef628ba01ec9651536051c036882900a60ecc01e80c91bdd00f654f803d020e0424006833b1c0609d40e3c43b07b900f600f803d014a071c51741478162127408487ff003e00e4517882900a60ecc0e380a48263044c0888053016212744148039021104762378477093903c6141827f012a040c54e8279152e0a34142896505a2128c28084b1096a12ac54f8a9b154613940e98125154211cc23788b315320344118812d0dbe1b1c1c6801f004a20a402e80ae812b0a0c13c827f152e0a3414289650a26148404a84b509562a6c5518147078e))))) (q (q (q (ReplayFast.packedGroup 6 0x115c08886d30daa3efc3cd82010eee28bc7ad8a8e8047008429082cf0079008613f8283050a2594167802109622a7c0118aa708e200f2011c28304f209fc0118aab050a259401084ab154612c454f81d3096a2a6c27b84a305a203c44e884e9024a11bc23988b3037a08c454c8aa10bc62a5c147864d0fa61eaa011c28304fe0a144b2802109562a8c25a8a9b09622a7c16881d508de11c42398a99154e22cc0de8231058e0a0c13f828512ca12ac55184e70c6e1a042f084b1153e140c2a6864d0f661e6c2c685550b7e066a010c285050609fc4b28279152e0b3c12e8023153200bc02c804f154a008409284c30cbe12f43128aa3154e153404f807315390086141827f012e2aac0118a99009e2a941da802f050a259413c82cf04ba0b4416384510042021c2358479154222cc24e80ed0c6e1a042fc8a9501a6088c07b803b0d9220f43cd817718e628ba043c28304fe008454f8451012e2aac0118a99009e2a941da802f00b20a144b28141058e2a9c2a680870f0a143434a87b50f3e1b643b98089154202f434085e10b220aec30b40bd850609fc3138637017a2a8a044c285050609fc4b28279152e0974163846d1166127435e80db0c6e2a8a043c28304fe008c54c804f154a2a9c2a68021012e2aac0178059050a259413c825d05a20b1c0448aa108da22cc24e80db0c6e2a8c268808681b71a042f0812881130a0c13f8a99154e1534142896502820974163840d09ae136c23d8a9d13a2160454781c10522036c54a4021850609fc04b8aab00462a640278aa5076a00bc163802108e202242398aa1154e18dc459854d0d02178417b82db0382135c54785811539025e141827f009e2a9401780231532025c092810708e22a9c2a68102820f00bc04b812508a20a0c13f80231532013c55283b500b20a144b2825d025a2a9c2a681070aaa196c09784d9154211b4459849d019239ec337851505c21632097c55502821e143cf858c825b11440a0846b08f22a8424e84d902571434086c6d90221025e02c828304fe008c54c828512ca09e454b825d05a2131c26184bd15362a7c551845b012d041e141827f00462a64230802f00b20a144b28279152e09741688107024a131c25e8a9b012e2a8a083c28304fe040c13c8a97051e008c54c8461009e2a941da8059050a25940a0825d05a214640838aa108da22cc24e810d09c2274429b8a950bca04a628a8127857e1eb2086c23102821df4104879d0d8e072c02680fb1052007c057410789b2178c3c287dd0f6a19d430986270b56198a081c28304fe008c54c804f154a0ed401784c300420494550847309b2178c16d88b2815b0a3c26c85e31fc5027e141827f00462a640278aa5076a00bc02c828512ca09e454b82cf04ba0b4409284c709862a6c54f82e708b6025c5558581151e16bc3cf86010e461af419780b1093a007c0844087953e114454b896515462a6455283b5028222cc24e80ed0d7a2a8436a8f8b08d61e6c3968aa7089e16bc26a812b1052007c0434089850609fc0118a99009e2a941da802f050a259413c825d05a20084550847301da22ca039ca9f08b60ed40a084d10f0a14343cf86d918e6113c35e8113145e20a424e804d006e05ba027c02f050609fc01182d100e62aac2bd804f0b360a0c13f8a9f153a2a6413c8a97058e196c2b485630d022a6c17f852f05ce17f4550830f06063cdc041c24d1e8d013e141827f00462a640398aab005e15ec54e83a9009e2a9c2308059050a25940a082d1058e130c0108125154211cc459859b09ae196c2b1877d0d0214bc3b785e10bfe0e4c54a4073850609fc168807301062a6a039c02f01120494039828304fe013c553802315320a144b282d106ae027c27084d913a22a84010846d153e127406482e70a6e2a542f28e6500720bfa04fc28304fe008c54c83af005e09e454b828f009e2a9c2308059050a25940a086950e2a3e342f185e515422a54010810d0a6e274204ec2e71ccd025e1d781410c5e094426984c9153a143403786d904f6041c08989d100a602144144089850609e413f8a97051e008c54c804f154e118402c828512ca050426384bd15362a8c1d7862f00ef134c7c34073850609fc0118a99009e2a9c230802f050a25940a08279152e178403b8125098e130c25e807280ef14642f0828304f209fc54b828f00462a640278aa708c200bc02c828512ca050416882c70b36196c2b485630a5e2a6c2d283af1fc6138426e84d309b2274454e8aa31542125c21983990275013e02c828304fe008c54c828512ca050416782d10072166c027865d0ad22aac31282e30c3e2a6c228847108d622cc24e852f0bea0ebc5508a9509b2088c069820280e72a6c54f8aa3075e1e2202cc27f05061a2c3428689154a2aac553804f85a200e4167859b0cba14bc2f8861e8073158c2cd402f850609fc0118a99050a259413c8a9704ba0b44287851100722a6c027802f0d0a2aac09484e7153a2a8c1a1834d1a05013e288828304fe0b3c22d8461153e2a9c01ec5c50c4900be1d784cd02821324286806f04f6041c4e884e909ea13cc5518aab153a18bc017403984fe0a0c13c8a97050a259428884cd0a1e008c54c814104ba0d5c01c8829007a2744146804f0fbe0164039850d07522a7409484e5155608bc551407384fe0a0c288850f1532) (q (ReplayFast.packedGroup 6 0xde2d0840107bd00ce138819e805f1374013c3a90f0900960a084b720a61cc2011c45b05ce3ee2010c28304fe09e414282cf04ba2a5c4b2814100420e942908023153e12c4013802510520f341e583c1078e2a9454c8a9d15361a2c173802f0162127408281090066007c01b877f145e177c2a8832e805f0a0c13f8021004a20a40118a9f079a2a94345825d059e09e454b828512ca009c25883a5028204ac141827f0042009441483c1153a0f2c54c83cd154a0a144b28023153e12c428982cf04ba0b1c26e84d709a22aac5508aa30c6e0e442958681154e2a542f08225024e1932012c023004209fc141828512ca09e454b82cf04ba00bc01284fd00762a641e183bd07922a6c54e8aa500a6137426b84d103962aac5508aa30c6e0e442958aa7152a0894144879280770974142827f050609e40108023005e259454f84b1074a044436a879b00762a940e585470b2100ee12e8285050609fc4b28023153e12c413c8021005e2a5c08886d50ea61b4c3b382cf004a009c1df83c5153a2a6c26e84d100a60b9c5558aa306da0fdc31b85550b56066a012c965004e2a7c25883a50282009401e809312ca2a7c25883a507920f1454c8a9b00da0b9c029879d001a326a012c965004e2a7c258852100760424459804f0d1631ac552802507922a62027c3a5028204aa01dc965153e12c41d28141007600f6552868b025500ee0498a9f12ca0f241e28a99000e2a6c03682e700a637c2017c09304ba0b3c54b8965004e2a7c2588521074a0504058849d020a04240178aa507920efc1e28a99000e2a7454d806d05ce00cc0298c9b1f7900be24e82cf0a4202c4084801f020a032c12e8a97004e2a7c25883a502821a2c017805315360f0c1dd8a99153a00cc34a877f0db61db42ef807513a20374550830306560fa4213403389ae137c55080dd13a100be0e58a9f09620e9405285ad0d6d009e54f84b10a4213e422d845d08a62a645538aa107860e4454d8aab051e04c4367871507023e32011c021050609fc0118aa507922a64013846108c604745534027850a0a0c13f89650042008c55283c5153612d41df8a9d079a20a41e48a990a260e940a0825d005e02c435386d50db21aa4013850d101613742688aa115562a8c31b83b8804f0a14141827f12ca00840118aa5078a2a6c1e6882900a60f2454c83a50d120b0c55380a50b8a193c0138a2e805f0a14141827f12ca00840118aa5078a2a6c25a83cd1052014c1df8a9d00da0f2454c8521074a0504167825d007600bc3aa80330e8a0b941958369070e14340038c628067097413f8283050a259401083a500462a941e68829078a2a6c02984b50a420f2454c802f077e2a7428d8141129e101c2e28aa70d12143440584d115420f6c551402f8db2044a011c0210a420e94142828304fe25940a08279152e0b3c345802f154612ac01183c707860eec4148a99153a13440198aa11016115418186d90efa1af439f80b100760cac19682e50a9a253c2e28aa68077007c0128109116500ce141827f005e2a8c010802307762a7426883c315320f1c414828512ca12ac34583a5028200cc55384610a9a1e143cf844e80670a0c13c827f152e0a144b2802f154600ec35e80b10042008c1dd8a9d09a20f1c41484ab0d1614841d2851b02820b3c12e85c509760e4420485e10be62aac21e828f02e200cc7f180f3116500ee141827f005e2a8c010802307762a7426883c315320a144b284ab0d1614841d2814104f22a5c16786cf1f161c543968461154e12ec1c885e101362aaa011c28304fe0a144b2802f154612ac01083a504ba0b1c54d8023099e134426a8aa1153a27441e083bd10522a6402981cb0226028436a806f0d5224fc05280251165008e141827f153609e454b828512ca00bc55184ab0d16008428983a5028209741638023154e02544e8803b009e20a4029803d02263f0c550404f858e09fc1418279152e0a144b28021074a144c290868b005e2a8c04a89d1007612ac28d814107960f0454c8a9d08c20d0c34a8773090e0f3c2df8408807b1a2c0a08053022602847c5806f0e5a2f4c23288b2807712ac0a080b10d7a3e2c396845708ca2a8445980dd026d00be34583e50042148428d8285050609fc4b28279152e191c23e8023154e00bc31386570c6e2aac147803d153612d401d8aa107b61024058804f09ba2a741e083bd105201b454c80530a9a384c70885b9089a0f4a027c28304f209fc54b828f00420a144b2825d012a274402786750bc2179430180e11529013e25a83a502821f5c3ee8f8b0f0a1a9c230882907962a6201ec3a5078e0f0c1dd882915322a740e5854d09ba02fa017c28304fe008c55380210a260e9428d82c7005e0f1c1e183bb10522a6454e81cb08c215342df86630aaa0dbc2c984970f2a0f3c1ed876d15420c0c26b84250bc2178c3408aaa805f0a0c13f80230042144c28d828512ca2a6c25a802f0b9a0e8c141827f154e008428982c7154200ec55585e70d0100ee22b868b00420e94142828304fe25940a08279015a2a5a017c285050609fc4b28023154e162c0108513074a146c0a08279152e0b3c12e82d1058e198c2aa802f0d022aac14780c7145e15d4299817f000a253a017c555153612d4553858b0a420e9428d85e10ae214b4299894f080a02c41ed8aa10c12) (ReplayFast.packedGroup 6 0x29344ab8a49147e291c16f88a30d0a09b402b84d908a6034c0b7409b813625844af895d10d60f4405b80ed9c8e39d40f58e588137099c2aa8057013602e408a86cf0da61b5438a86c70ea60db407688a5115e22c4089c2950cf103b622f80f701960fb409d8c59189229ac08e8a508137050453e8a5514f629fc45684d3052a034c22c86850166026c7f1403b824215a42b586410cce128c26184cb017608740648555038605ac34280ed04ce053c01d814100ae065c38187010c023f2c08a8295017202cc479403b829e099c0e1803b0596265c43d8173137100ee0a785190076002c077815f18b2001c0ed816900aa365c40340ed8bc2044c4c58989130e21bc4bf84d308a60f4414a80d31f1a03b42144113828209b402b81130d0a08741648601058a06840d2416b819205ac5c28b7b1702263c4748b4708a60f44267826d00ae02d40698cd302df026c3ce416b8386053c0b589c5137e270c44283d1016e391a0b5c26700ae065c3818601022a02e405989328177032405d8c2514f226dc5b58adf185230840a781be8177087405d816a82d3053c0fd8e0902d2381a0b5c0c9153625b456c8add146a121456d8ab1028209a41e888111c8e05ac73940bb819205bc0de80bb130a26c443b899504ce05ca05dc14104da07045b28b3d16c6237c05d8453016a0726363811c838309b40a08685029e07045d38c1b052a02e412d41c1828220445d48ba5037f02e41e88e46837b29d45228a5312b6099c0a0881082df0adc0e18a7514a629cc4ad88ab0113034c2298088829b0b4416b864280ef01dc0d581218b360b4433240778b8614ba035c14d00d6187c2dd852e80d70534323860f05ae0b3c10e8241047608fc11c859b0aaa15a42b5852f0b76362c30e851908a211ac23886670c2a0bfc31386350b4e18e4090806b00ee05bc5ab8a4d16c22dac5c28b4716f62e04130828903860ebc25382e7099e0f446b3872e82df06f40b78ba1175a2f045db88fb03362ef20deca79150e29fc5378a831162066e1d782e7016e0b520b7c1c3029e05bc0cd8beb17ae2fdc5f78be107a20b9c794419b83ba34947918f2703e60fbc05880b303fa26fa0b7c9171246242c49981dd05ce3c8a03bc14311f623a4458890b029e0774690406b82de01dc0cd806b037a17b46038db2837b050c45288f311ee053c1e88d2e80d7099c26c8685037a070c408806b17262e345c788eb075e0b9c05b8fba80d71a14147806b1b2106f6342819f0cee1f743ef8c65037606f40df84a7095a29f20dfca77094a29ca0dec6850f0a00bc1d78a710afe28f20cfc28f052a293a0cdc4d90d0a069433b87dd0336067c5258a45094e06e61d787848337050c282850b11b2237c47082e70335067e0e184d9034a19dc3ef868518ca098446d8029033d069614782951671067e26c86850cee1f643ef86c718ca03e413080d3167101de34280770386067c5be8b6511c62d4426984a7075e050c14782610e5d01de3428a5714ea0b744578a81052a0ebc0a18076833f099c0e1814f033e2e445dc88f5051e134c0a1806c833f1a1414a819f17da2f6c48284d3094e0ebc0a1872e833f07747918f271e4a0f9c1ea844d0b6905be342816f17362d6c6048911179a29ac0a180b70386053c0f9416f8d0a13640b78b3b1692290c46e829504c2070c0a1902682df05bc52d8a5114d2067c536416f84ce070c0a781a502de2e640b9890e834b2e744898173828620420b7c4d907a23cbc69785ed17160a3c0364121837a0484222816f02e612741858141034a230451c80290181069634284d9034a0ebc0dc877d117e28dc363802901f506f655c8aab15ee2bc456f8ac915ae2ba40ee83d105ce3ce2090c12102e72abc5658a99159a2aec0cf8ace82431a1409088c115c628e456d8aeb1542050c01484ad075e134c6c2824a82431a1426c81a5075e0484058817303730ebc34282e7095a066c45a8ab702863eea0cdc4d90d0a0a542f68d6f1fc50486090804d0335069656c8add15622af454d819f87a217b40ee8f3c8337136434283af02e205ce55988bf15ca0a542f68143094e3f8a0b8c3af19920db42568bf482df259c4b6896b019225d4222897112de0a541d78cc90d0a13642f68fe2829b170c01c82d70c3d051e2cf8531197104c63498dab0a5e04c43a041338b4a049a098c52d0cfa073c3a4412f86ba3da41a3412d8b2a0522095c04b180504a62908fb4824f10e41f1812387be0c545ef84e509722e1c092411d8446034c07b411782860862084c2730371041e1d98548820b135c22c814307520c0c34a876d084d040e05982690b621ebc08840ff8a763aea01fccdb007d03ce2d283e107be1234217812481e307ac0c7884a81db1dbc3ec40e5862607fc0728101067d038610a86c1207203aa06ec0dd063640aa06ecf771de1036e3768154814b1cdc05240c78886085407382e30c1102fe18d83271bd102f62a1853f0a762d4c70a40ad8a5a10f409185d2814b1d3481a40a18a5a03fc1f1409f892a0f8204dc5070a0625ea04bc7af022902560ec82350189024e131834a811302d425883210221021e33d858480eb0a9434640738752045a036c68504be18bc81340599f1a1c240d7404f83d207b4758403d87f6013c1ee851b0a320c3401d83fb0079013e17f803d8a5a0f8201dc33d05fd))) (q (ReplayFast.packedGroup 6 0x400c314865082cf129c2598c3e820704fc0a18894811307642cd856d0a32144424d817f003e159c17f8555088a0324081808902960a84143816702ea060e4d789b9137e01ec4d3417582d2068426c81951f1a1f6436380ed075e265443b8423129503b643a8077130502260648175199205a40d080ed011226141d7898282eb05f443d89af137226fc4d3814300f5040e06481d90b3615b42b382ff02060a1c0a5817702c215fc1a8817502fb05f4144828f176d05f65f58295171d05d6143817702c206a40ba818d02c60b2c123812b0d32060a081c1d90b361464288849b0206041c545883d0135051646f88dd00f623a2088c269046d041e0ba89a302ed040e2b6844503b205fc00f81450ada07640bf801f0aaa06ac0818269017206f408884d91a3d040e083810302fa237a083c141033e06545c28b89108e133c3438271020d06f60cb8269017208dc4a0419f875e067a0d5c1ab16fe2d0c471827104460c5a0d5c19704d202e411b8936834326244d889c110fa043c4d44169936e22144d6898f1392043e173810e828b05cc0a28169135e26e44df8171032905a60b9816918762dd44968271035505a60a2816904d206840d5c229016603020d0c9330fe6243c1db8194828b05140a08804829b0ebc0a6419f96c221041d98194813b2e045a8898911c62d6c31580b50139065e2d980b90c89065626c80ba82fb09c405a8645022216cc3698b6503922cf2081cb691242308c4da8bab01a6040a0b9c17302fa12bc25889b482fb05cc4d784b7183d05ce25684b3096a26f20b8c3af076621620b7c921075e24520b3c13f0286332444a414d85ce0d9a090c23f0bf215f40b0809a81771a147f1409b83b205da04bc68509ba143203bc45f0495008e1d784ad004501ae3428299202900ee3429026807308fc0bb4029895a116c3bf875306d9008603580210b4600a416882d70072189428c81ab0cd500e6010806b0b863e9a014c02100d600e47d3402180d6178430785c700ee14b42ce85a50be617c42fa82e3024215542b4856b029a00ec163825d059e09e414286610c4a1444228847108ea032417f80290136008404b80bb017202dc43e40bb817605bc0ee8bcd02ce2f6a0b7cba702ce2e6a05dce591cba0f9c72b4097999203b405c80bb012e059e1738e571cc639840f58c2a812f12c40b38ad7122e2e8402b80970239059e25884d902ce2abc5c58057051e347c08a41678962044c3eb87d91f161b1c08a817300ae22e205dc0b902de059c48680bb172d05be4918bad17c208a408e80d30512077438d86c282cf12c405c868509b2059c55888ef171a08a414786ad1f1a3f8c04988490fae0ea45008f8b1746021408a804d03b5059e34284b10172044c40887d70fb21f747c586c7005e05cc48c88bb11fe15fc24d81bb0d7a2c9a076c0ed02ce26dc43b8995016e02ea076c9ad13262674076887482cf12b41d782e7011222144cd89a5016e077472b40898d0a13647f1828f052a2642010ccc9050a09e412e802102ce02240b88b6b11d22d1c5b0805702e632941b6416796ca26244718b5b095a015c05a836d1f22045204dc0c9013605a45ba409b8136265c4dc89bf10f62684076c21f02260a5406981dd0fb21c74106409b8136053c05980ed02dd053e0a0890f1266246c48183af0d0a136425a828f1fc503b605980ed184202ec5d240ed816608a425a8057022a30b4369801f0d8e05f42d8811d0d7620f4065813b1405026e5718c1b125a30245d98be5096a015c11480b303ba30b472d83271cad00a617f828501920974323809b00522b8c5ba8a7b137224b4113814f01d900a614282790052059c53a8a5712be297453580b9032900a6142825d00422d945248b431312238c0148b5a81370a14064827904ba191c04d802102d233240cb8089931e26144c1868509b20694044419782e22dac52688e9168e2d84014c057044200a4158417189621a1426c81a51f1a1f5c3ec8f8b0d8e05c405a8173022a015c59e417191be237402b817082e702d408e416991c22d8c4c38b4116f62d640a184b5052a01ee34284d900f5026e064809b02d2265c4df895d10f6268408982950d0a050c38a896f038636420b4ccc902ce256c4b18959095a1a1426c819f00f5026e064809b02d202e416584b102ce065c0b9821f045222920cbca7914ce2964537819583ba0b9c72b417382821a1426c819f1f1a1f5c3ef8f8b18ca065408a416982d229cc53f88ad14d212d402b868509b202cc6a541698282070c113814f01da24cc40888f281db02cc0768e4d1c92392c72285b50f4a1cdc3b087c107ae11fc060409b828203240b4849d013605bc0b3c2cb03e2059c0af8734813722d446388bb117e22e434284d9052a0226256807b875e3f8a01dc1210ad60b8c2e385e10cce190425185190986132c2e086250192087401d807b10da22cc46088bf118612740b9407b80f62bc44b88aa115d62ad414a8269093a134c7c682bf0fad01ee22c807b1556259454a8113093a026a03dc0c9011225bc4b9807b02e70f44076408988b209a424e80ed011205be55980bb15d105ae65d8112811302241e88ab682d328bc51d8a31147225544508a37090a114c05dc113013732ec08e403b824215a42b586410cce128c28c84c3099602ec10e82c90192143c2f0803b0136) (q (ReplayFast.packedGroup 6 0x15b42b38555047e008402f85ab004602a42ee81470b3a168431186490a3214446af8065016a03240b9802516f22d8c4708b5916ea261c34382710ca6050c1d787cf0f0a136426b8b7b0af62db2012c1d90b3615b42aa807b013a01344998931121e21ec496891b12061a1431584d9075e0092026c1d90b3615b40b9856705fe155405e825f0182307c6058c45137a30ec1d78685051e17b426c80b30f3a2ed4049804d00a6066c50d88630b12021405540c184be08a432987c50f961c5436380c1187a26e4604862b016639ec733832701f5030606089bf051e18ac26c8676818302cc32240bd82e626845f58bd917ca2fa45e582690d0a136432983af2006045a04ec1d90afa0a9c04e407b8ada01ec2bd82a701f2125c72080bd0166265c4de89a10da226ea05ec931120623cc368892e80f715b403d887b029e24b203dc56d02e6159c17f8555028602f40598e651cfa39e472f80c100f61914622407b8166050c03d862b18160c9c088407b97b22f9403d8bca818305f4124819b17d60a6458b40bd937e060c14789a0816b02a40a38068815316f4297408996f22d8c4fb8b5916f612cc27083af0175008e02f85ab03b2166c2b685670aaa08fc01083e50bba0bfc0a3859d0b42357c31186490a321444044806500d2008a04ec16102ed01961408065023d008e1f281d9019205cc0548023013a02d40cb8920816b008c1f280c902e6027405a80b904d208a408380bd180a0304193831d062639aa05ac91d020e308a04ec0b904d2027408380b5181e0b9c08683f6816b02e41348141016a042c1fa810d821a1daa085c3d10936304205ec0b907ee39843b5841d200216c205ac3af0169027605c8141013a05bc48a8937016b0b9c6658fb9082e398204ec0b902821a1c01986a50f96126c3b383f705ce0d8c48882551225008e0a083e502e6008c46f88e711ba238c3438033075e0b9c3e587cf0f0a1d9c20b83f080470f9406480b5004602743228b68813b19145c48b5f05560a9c17380e9113638b2011c0b502820f940b98685013a2da45af8b7f09b2008a04ec6850cda02d41f280c900661a943e590030ece126c1fb83f5017a02741b184d9022d02f65b383d116c902a61f2817303b2068405482a702d21a1426c80bd130a26344c1886f13020ebc1328d2d022d02f634280bd028602dc08389b5004626aa083d01b02cd02f634283e502e621dc43a888310e60ebc17383290c5635c482940a983420f9406480a90bda05a42bd82ab061e03e4074849702d602f443f88830da221ca05ec0d3016e38bc20c8e30815326544c988711332043c4bf4089847e017c01081d90b36159c1f285dd0b3a188c28885190c92357c2d081470ada0bfc0448287018a05dc14080a902c215fc07c8497021502a61f281d9050e031414080c90b360c4c2888681029615b42aa819b015202f405c80b511920a6447440bd82d20a3c14c8978811308fc02f802103b2166c2b383e50bba16743118511028e022415380bd0502067205ec02103b2166c2b3805f07ca17742ce823f0c92022418981470c46144428c85a11abe126c2b68353020e01bc05e819c8217042c0b8419d82fe000c0ce40bd87ca03242aa82c7043605fc07680bd1cdd066e34f81d0820f04a42b7858881db0f940b9801f005603b405c80b5028a238a076c3e502e605a40d084d9032a3e343ec86c701da0ebc4c280b710ed022611f805f004207642cd856707ca17742ce86230a2214643248d5f0b42051c2b682ff01121a042bd82c701f2125c085823f0c46146428884971abe05c4083811e82e30f940648e4102d602dc43f88771b5221d20b5c985131636a44c1410b87ca042c0648e41017202d446f88e51b52237207cc49b06990226288851903b2166c2b6856707ca0bfc24d8088815339bc29d8e78811315540bf801f037a03e404480a9033605c40d540a982d602a426983291fba3e320b5c1ab02ce2e040b58b60835724e448b816b87a20b9c7a54089837a03e4044816b127a2e140878c1282d702a419487c50f961c543638f8d00ee06aa044c1bd0336315202fc1d90b3615b42b38555047e0084171861f0c4a193c2f085190a2211ac17f852f0b4616942f885f5093605fc00f808905020314143805f02d606f625284af095a309a0b5c0f902d6066c05483290f8a1f2c38a86c70ce63e3403b86290357136449a40a98356238c47288dd07a202a40a241ab8286067c27d83af1f1a2d6c59d8b5d0fb20f440698c7e833f1a140ca8fe309a62df20cdc1751f1a1f64363819b028601dc05d83af16bd066e49b816f127624541e880a9032905d626984d9188d05ae0b58c55128205c65c48c191896050c0cd416b8d0e05ac4748b8517022d845a38143075e034c20f416b865216cc3e586c700ee24e449e891707a20b9c7a440f981f22dac4918167185d03e607c8b69184624845d5816b00ed03e607c8b67123e059e03b8afb065103e626986291f1a1f5c3ec90030d8e194419482b516ca237c59e80d301f1017e14080c5050e155402f8c1d1842307c5b184a909a618a47c6826b1fba194202fc281018a0a1c00f855502ce05d40b8805f023d05d60ba8c3b187230f4496868709a6050c7f1417582ea31046228933176e2dec26786870286087c069824482eb13640ca8f8d02860ae43eb892f1262) (ReplayFast.packedGroup 6 0x13847c687d90fbe1b1c632807701ee06ec00f80cf16662e545dd404d845202dc34281d9009a2ccc2bf82a9186a3e3c3ec86c701ee032c09b404d84522bbc133814303760b147fe901b00ed00ce2aa80250a321444228846b08e211e423a802f02861a1433685e103b2013403081a900da024c5718b75015206ec11487250e2a3e3433984e10c4e18ac50c803317c901b60ec802508d611c402681430bc2114428885190aaa08fc2578107154209bc0dd806d09f613840cf89f9012e19447ee8672812f189c315803316a101b6012847508d62d6c0a186850bc211447c68fe30fbe0ebc6328b65044615945a185f50a5d01860a186850aaa076411f8061095e041c5ad8b0d0afe2dbc26e83a91fc501860a1868503b2024c5718b7518122cac114857f186213741d48f8f01761f7c25984b718ca306c4dc81c510c200e403081b703b501362aa823f050e0a5414c80c5009a041c5d9869f165501365a1869f161900be342892d11c6244449b8329095e1f143e78715009a0acc14c802f11a615fc493404d8bc23e3433984e109a6189c3158897126a2414019c68f0ba6126a013c1d90b36009423a847908e211ac22885110046155411f80210a62186c2ee8147007215e42d0804d0066009c01d809711c6244449b8329095e1f143e78715015615fc04e88d300da24d2055c6850b12249c0db802f027e40e444b409783b215542d5803b0a6215e422885110a3202ac5778b7f181e099c05b80bf0b1230d40ad8bbb012e129424d8c46812f0a541d484dd0452050c342802f012e3f8c38c900103ea082c07b40bf845202dc13381430d0a11442bf809d1666311c0ba82990376129463282c50e5e1dac7fe83f7064a01da055c1430d0a11440ec84af020e2a845ad826f017e1f143e78715005e2dbc2bf809d161a2df4036c29909a618a433b403b98962e040838938804f008411f802303b2166c012846b08e211e423a861b0a6200e40198511028e1774026831302b216842d584510a32155401d857f02b606d40db80c504ba01b405c80c10192009c60c8c55171230dc24b80b709ae0d04069811c804f050c34384af017e041c05587cf16e6135c01340c9968e041c5e340c1818a097426c80bd018203245a280b517622efc05b8229092e03dc1a080d38d861d5c03240c98d0a050c25780bf020e1f3c0178b3e81832e7c0838b3a817b17b414a822301a6022c38f820e817302e405e88ed122a022c7ee80be817b136405e87c5017e23e449d808b092e1f6c1a0875900ca24a205fc4af0ca502f626c87150eae022c47888f706060ea424b8341071502e649e8941015624ac24b84af0ca6135c18183a906820b4c3e2408b8bda044a036c0c504ba12941e8806b00da1a14045891511f224a42f683031ea5022e05a808b16be04145b840b581960344069813b140d01b65e38b891282034c045406b899e0f44252868706fa1f143e587cf20061c543b383f100da02ac05a8785022e35dc181892a807715e40ac84510a2215542c48161013a00ec25283d1099e017c035868706fa1f143e587cf0e2a1d9c1f8806d015602d43c2802b017e366a05ac31906463d3a055cb61020e245a036c4cf0c5217a4338406b87a212940358b5f1712239c342814300da0614064851d018101b65888aa903022d52035c05f07a2129403680ab04360a7415280b5028602dc114808b07ea03443b38a2d13d606ec03540ab80be0f4425280cb0116250448a88d70d0a02f415e80b9030a02aa05cc3d1094a032444180b901830954739831f1cd102f625280cb0116235c0dd82990d0a02d40c28883028202e43b482c4816b235c055c1811211022e05b822907ea112407b406d87a212944628b0315aa050c05b82290d0a09541fa83b70ed620ec80086bb01ee276c06582a5010a04ea02fc25d018a0a7402f806d04ce097c563406d80be2aa41308b5480bf09bc1358265152d00ee01d805f04de09ac551405f95ea099c5c1403b80762cd449d8c5515ea2e0c14c81bb028608a434284d90e4a1c542f48f8c807711442aa8687095e194c3e290030e2a1c1401d8b5d11ca2c3c5c28aa302860a640dd84d90e5a06bc1db806f108a04a41bb80aa8077041c46a893d0532136433b862b00d2241a019c1d90a22166c29881470bba01342d085790b5614642aa805f02b6162404e80a9012601b4572892f187e2ddc6208b2d02861a1c11484d9053206ec632803b0fa2022c01981851375024e0498ae704ce2de2049c26f04d62a7a036c093028601b2049c933016a24c2036c1d90b3616ac2aa806d15d231145bd8b310d0e0df411481bb0fa2319414b8093143901b626781d90d0a02d45738b79165e08a414c81bb058a01b47fe8be9053a061410d89bd019616c205ac4cf03b2166c2d585550c520df43e2871505fa19dc14c809313c502a661d8ae316ea30f44968b2b187209bc0a18229053206ec26986290075027628885192099024e0ec859b0a6216242bc817f054a146404983990006001c1bf40938a2204e203dc68515ce24c45978229053206ec394405f83b2166c2bc81610afe05fc001800700bd019618183a90715017e1bf849b06a9014e06880d3140501362be82a702c1009611f85c11b56188a011c1d90b3608fc2b38025004611442e085e70c45009611f8c830bce2002011c1d90b36)))) (q (q (ReplayFast.packedGroup 6 0x3d9402640b5831e010c37787c88167120c12687c3049a120c3b285eb0f7902ae2cf86570bad02a677480a78a723b8a051c19102a102861f383d70eb61ccc67c409f83d620c204ec4390141026e098867b1f2610bc0968582812f025c1ac8bc30e5a3efc801809b0c2e0ad411586510b71026e2db85b504d6194204bc6870d1216d2049c6970d421be439c9034811b20fc02b404d809a1ec460a408b866610b41894089872e0492042c6af026a13cc18a407b847a2a2203bc00f00e500ae2968443073632a40d6860d05c619fc015407599663bf2039c0010d3a1b9c42a406f99560e7c2cc405380a6336c376406d80a63d9c37640618a5a0182035cd5b1f890196121847d011901861cd867b0cb2023202fc04b17c501661b28ac080af07ac02940558886123c0ff80fd09e6018a029c16d02a9013602182d8805f09c401740458096325201dc3ff1b1900e62d3809e80670d8402284831edd00be0bd84b704b100a629e8ee2804f1cdc3b089e0804b029c55f4023808e3252010c84f1f4d007e010823f03b2166c2aa8023004a1464288845108d611c423c8475004e187c2f08121005e00e426c804d02b20c4c01d801f0afe056c0da81b70f321d042d2802b027600a4081803311e62494487889501160c0c06c87d90ede10aa019c0bd00a62ebc5018b9905360ea418181951d3a192c74f4029818a097401481070b6601ac05c4029895e00ac09d825d09b200a47c687d70fb2400c3b786510c56226c215806912a500ae09c80e8805301a40d2401f807601340ac823f0c3e00bc01c84d90d0a04842f0802508ea11e4238846b08a214442aa81d900661b042fa805f042614bc06285650f2e007c0158055095e0164030806505320a3c5478b0716122c141d7802904ee015c4bb4065895e00ac00f84d91f1a02ec3eb87d920063e2c36386510c5218ac0328b4b16ce09dc34780ed13e6034407a4065875e2d2454c8277130603b402b86a280c3232414c814480b312bc342810706521f143e787150f0a3e3414c88cd075e233a02ac4d90d0a01544688b2316162c9411484b3075e143408b81952002400c14d828f01f619444f18b17016618a434782771375015634282991f1a1f743ef80610376319402c806f02760154114808880ab246c02a890e80c32b645658055896606e201dc02508d611d4026831302b208fc30f802f0072136409085e108f211c422885110aaa076402a858900661b042fa805f042614bc2b28797003e00ac032806f00da00ec5738061165d01b65548b1100c30a640dd805880770094228847108f211d411f861f0bc200bc01c8511009a01540ec80330bea14bc2b287970056018400f80b7007601da032c45100c21364288812902760d0403680651f1a0a6c14c89ea80db2de403d80d1143501963ec86c70fae1d4403b8b5f16d212b40a640619262248446b816f095a0a640ca405582b213642bf815b036a06dc02a8295011602f43ec88e70e3a087c10780cb01b204ec44f4055976a23e45a28bb1173e02d411480b7060603dc215876d0d85013611f809a807708fc0ec861f0bc200e401784d90d861c547c68287018a0a3c14c82ad0d8a3e2c0198a93163e17d413b852f12fa1594258811500ae2ca201cc23f0c3e00bc09085e1004a11d423c847108a214440ec8039128230645c48c45028602dc01d80330bea14bc29985650f2e05dc617801f0d820ebc17380770d8a1b243638fb70bbe1b2c25683f308361054671877c807715fc61b84d7060600ec36187570eda01cc1c9842b00de2f1c06580d1054604ec516403b816e01dc08e801f172a2f1a01cc23f0c3e00bc090802508ea11e4238846b08a2155434380391266245c47484af0b660ca43e587cf0e7e1d9c01d857f061e24ac26b83030752360c3c2403b847e187c090802508f211d448b8471126611440ec80330bea14bc29985650f2e05dc491801f0d820b9c36583f108363a6a01cc687047e187c0178121004a11d4238845103b200ec0498ae9181a2dec01c8033166217d40dd852f0aca1e5c0bb8c21003e1b0410984b3075e031402684cf09b6310403a8a1c809b08a40a1850d0e5e400414580fb17d602cc13b89be8073009423a8471024230342f084510a2214642aa81d90afe30cc26b804d188201542598c210aca00e42978fa702b616945db849707260d043b8875900c901561d4830309ae050c34381170d2a400c3ab876d0ca20194212862706820f3c24b404d87520c0c26b81430d0e12a408b869520061d5c3b6865100ca120c212403b82861a1c11f861f02421784012847508a2144428c855503b212bc0838aab16c209bc01d857f16e6135c18183a9022e1a5480187570eda194403284250c4e0d041e783d1092e2e1201dc23f0c3e04840ec8555020e2aac137802508ea2d8428881630b122c4c0dd8033040a17d429785330aca1e5c0bb8b6b003e05643608213075e031402689ff027600ec04282af0516211c5ab805504ee0ac44c7404d85ce034474b80811d3100ee09d806f010a06bc4238707034e028a019c161007100be090802508f211c4235855503b208fc017803b187900be2f0802508ea11e4238846b08a2144428c855503b208fc017803318762dfc0268287052a0a640628bbb0d3e2cca026caef00c2013450f40618452099c05b81430d0a) (q (ReplayFast.packedGroup 6 0x5c0568027009202342d280930b4a2ab46b1853b1e2e3a344ee8f12811b02342d280270266026a046c5a502663bc40658ecd1ac63bd40f5808d1ee61c2c3738157031e03d2024cead0266012204ec04b19e6339c64e4055806e01547718073826614ec76e4055804e005c02a80ad00e602742d2809b012714ec7888e8d003a024a04dcef300960292039c0551b56026c29d8e8d1e263b4c00e804b03d601ca04dcfa70aaa02747788ecd1d0e314402581eb00a6215c3a6809b01ea0e141af8344814f007400c8e1680ab3ab404e8048806f00dc8058f0c806f030c0538f15020e009c75980170056005c0138f211d663b6403181eb03d23c7472085a10a62100417a803700aa1752053c0a701f6009c00b80c902024072064c0fb002e030c80e8539004e3b4c78b80630aaa07ac0f48f13060e38ec01b8401086a0322061c017004e03cc7598ee91e2a3b64061802b020d044e0258a288187169c6a88f1d03d6041c06188571d26012c6618cdb06be37740018e04820f14ec77b40f381e6041a052c0a51451041e013801701f602ec05381018a7203fe64b8f1081e703cc07dc53f1a6503ce00b80271aa2169c061901d0096155c29c8f131d1a389465e8ed280df285c7214063849a018c10281df0e161c343738f6102aa1ec402f406382be05840b181a902aa3e0c02f4055897a2c82015cee9192e3c6200bc0270a82005c750802b1d9201540318ec91d8a001c6e58ec11d6e0934046406380963a8476080071b563b0c6e5816d032207e41268eb680ab009c00b802b1d923a842a08eb900aa018c0378ec50a763aec025878080df167475c84830096358c761835d032204bc2a5854702a5018e07f81331d7d00ae00b805501fe018c00b85411d4200ac2108ec50b463e6c76183cf1d6e07ac3ea824300c23e9a015c063002e3a8402a8541004e3ae407f85a300de3b0c6d5852f01e600ac74040f39b563b141f385a30a5e012c05089e908fa372c072c337032501be025835d0322323c37e878f008a157c0d4858b010d018e00b8ebf002e01542a085a3024e03fa02acec1002f1504013801700aa0f3c29e81071d5a01bc24f800702f2018a037c4211f4e3c4c0158e8d1da607ac07980071bad018e0348ead1bae3c5c76981650906093452f4055802e150429e81071d5a3c1c2d28439018603148048e8d1e26375c07d8ed2806710e40458bdf0292172a014cef91de63b3400dca111c6d005e00b806f003600a40138c570a7a3c5c7898ced1da5006e014854100de005c01381ef020e167429e8d631e221ad41f48e3b00aa3a3400d8033001237fa02ac443035a01545ef839b0202018c072410583d60f9c7bf409782363db43a58f7d1fae2ffa037c541020e04cc62e40178052041c04b8541002e315a02ac443035a015454240178a7a3c440c8801700de389204bc541020a009c04b810682233c4c77883091d1900ae221836b00561a4c1088fcc812f168c2978dab0a7a342c789867b0096025c746844306d6034423a8692812f0f9c2aa86270bc2006c60080a10d360d6c23e84810f06064c2288096821f11f4160410d9d9a20bc77a410b87ce3544758410598ba0414083c53d0a863bc204dc5a3013504162a0809d813a1caa081c04f1ebd03e60038ddc818b03146a940f59ba2000c6fc40e78f463c42071c0491d5903863d18ed481b737340018df4818710ec09182f28127012c04940bb8f463aba03ac0e312d2039a013cea9004e3bf476780bb1e0207ac03a85331dfe030c0038dd2818705b46ae80c280eb3aa476780bb1e0207ac77e853b1dda07942ab8e2100ea009c0038fa71ba63c140b6800f0102081408140bb9dfa14ec77681e50aae38847678ea900ea009c2108dab000e3c1477f8dd30322093402380ba812309340238090807f093401f40279d5201d407c8edf01b6009c77f81e505261bac1cd86ed1c42038474480151449038622180e081b703e407a81e502c6057c1028ecf18a638e477e816d000a374a013c02702c636ac78080f901ea036c7674027820a3c0407c80f503ca009c376871110be3b3a082c0f901ea07946a8815d02be3c140d482051d9e314c1268e3918b6002409540c383ca20f40618e2081b70f9c0f589e501b5040e0f281610352011c6b440fb83d603ca07ac0f501f32f7477640ad8b4a02b429740f7863a0bb2064c5a10baa0f846a88d7a818b10e421a842d0a6a0ffc06480c5024903d677e8efb0a7204cc78140f382ca081c040405987122fe470c40419d5a0104024c53b1d4d010602080ef1d5101062988eaf163a0d7402c8e1900920104756852d0a723acc0938eab05d20fa40048e3280b33ab429e8a14808314c47578df3163a3ab40208dc9001e0c9c02c40418a623abc0778ea91be6010458e83651d5a03cc7558005195e38ca079c09d196903b60258d0e803f0efc00f40eb849a274a074c1e907ed036620683850f0d034e025818a81a31814341860c819f110c07540af8b4a03cc24883e081130d341c7808880f314d41ff8d53027a0bfa01ec48d007a0d3202ec07901d500b60eb83c700ba00b405740cb9d9a093477c40c98a6a16842ea84bd0075031619882ff07763f3a060c47d1a9902fe2d08d62817b3a1400a8e1c817706247c18d6a81733bac1268eca814706447d680a2816f012c4f7404d8086) (ReplayFast.packedGroup 6 0x7c00b803f1a76009c1e78034807f3b4400e801f006634ea011c021003e007400b80271cfe012c75180231d6a01247558d97007e3a9c029802b1b91014e01f8ea7002203b201fc41b0eca0464102883d1c31008e0718027002e007400f8023006b168c7cd867b1f4e018480c8a330d22090c14f8279070a06a408787ba804700cc0714021803e178400e82e5002e009c10a86c1015a06a4011804b0042127c01a8069007e01040188d410906093402f8cef0dfe2e4c37e86fb070e0a547c6874d0ec23dc41bd87d71eda41447f881e31f6e103c25680e880633be4065803100be1bf437d876106f63fc477a83e50a6a32c2020ca2b1ddd00fe0118d3a806b008c36081a91d6a3aac7538ea300b233ba010c4210041008e3608215091e033c279903a803f007400b8027003e01a401a803f1d663b647908e9300460f3c24f805308963bdc20d804080a7012c027802b1bb9013e126808c8047008c76c8e931e42093402580371e3a3dcc3888cdb01f10106126848317d900fe00f8027006a012c00e8d39000e14e47468f17007e375a01bc0c5000e3c3c74581f7011a375201ac035004603ec01ac027003e007401a8ed91e4209340258eb3000e377478a816d03f2063c0058e04806b00d400f80b3004d00d600f8027003a005c01b8041009e3c3c76885a91e16027c01a404f804e012c21d8071001a3fcc0458bdf00ba0e14279812507f6002c0e3847d19be14e43a3818f1bfd01060138017003a007c01b80691d563a8c75a8eb113be003408d8d8b00ce38cc756804f0c2100de06280071e1e07dc7688dd5013a003c04940359f363c22015c33520120364188401f803e03ec011401f803e3acc013804b1db2005c00e8f1508423c740f580f91d6601b42ab8e2a803f009c01a801d000e005c6a8801f004e00ac0258d190a723b4c71d8dd70aae0fac712800f020617bc7f0402b801a0072011cd491ded007e6a3801f003a009c77b8eef0b4e3e6c3d18ef2803f009c00b801d003e008c0158035004e3c640258191001a2fc472040358a72039a015c0e11db1008e00f8f9b1aa2001c2d38f0b1baa3b440f5804b0aae01dc711401f9d663aac2d38f9b0175007600e801f141e3b7200fc037003a3b2c013802b079e005c00f849f1b323bac03480b9006a012c01180bd1a1d008e01a8e85009606cc21f8137141a01f4687401f802e00dc00e8ecb004e012c752802b079e007c77281911f4e0184121829f04f21c3c0c482c1040a1bf423e85230e81007e01585a3003a005c01a8e85006e3b2c013804b1d4a3544773852f1dc607ac0298dcf066e155c0c980bd08fa343a00ec027003e00dc020802b002e00740258305004614ec78b8e251d1a106c08c4023942608543608075039a01ec0bf80fd1409007641e8bf9009608145568023003a282a011c69d0a761c447e28f16803f0154020802b006e005c013801f00ca19ec025869103520c14039807f014e1a7437e853b1c4a008c788407f842a01d406f874080e738ec04d8e3c80cb007c33d8b14803f168c1808027003e012c33d8d5100ca0854360807500f61e62032c0a70d363df429d8110803f168c18083cf036619ec41e8bf9036e335c2c485850742165c04a865b0c7e0b040848499003e279c349405593f6010601b80270082019403980551de63be4065807e80ab009c0398017006e00ac02a804080e7005c01b802b00ca0104013807300623b3406581051b563bd2039c027079e00d403989ed1b563c7c7488257009609346878d050022380c0018dda80fb035406b876480e73b6c74184830096343c00880db016a1d3c6ba4065808200dc0158017004e01f402a8ecd1de60d740c8804b0226322c3a68205068e01943874055806a029402a804b00e60054350849319460d741af8e3d0012380203ec017006e0104015802700fa3b3402585a3010a3a1c0408e1f002a10c434e87630f4e1c446a8810c810319ec2aa81b3107a06dc66b8205010e16240b180950102079c0f5801f1dea31440554085802e00dc020802b004e01f402585a3042a1b04645818d031e37e45fc807500f619ec3a08607098211040cc82530c4901f62d183cf004e00d46a8852f009601f44f68e910aae38a400a8d0f08fa0184160865b053d01f67418ed71da60f9c05089e908fa03946e64041806e00ac1e78017004e3a9c01a80a9093e3ad46cb8ea300fa3abc1ae86f51d621674020809680fb3a8c75a80690096046c2ab8e19010a28346d58eb107ce0dec45b86fb00fa034a054c0370056009c0548eaf06ba012c17483e71d6201047d340a98056168c75680171f4e00dc0858dab1d4600d473f83cf004e012c4f48dc9066e19ec0c9806101a211f4121829f081a3de41678afe8057351c6498d37005602a2031c00f013900ae01b802b002e009c0598ed91e42093403184831a0a07a470280091c8102ce68d853901663b4a052cc971d1d01ce64b8e2680ab161c5768cd6805700dc00b802700aa03fc29c802a80ab354402a8d1913da34e202acf1d13da3b6201bc03700aa3b8400b8f07004e01cc29d8eee8137012c1ae84a1145101ce0258eab192e3c2404d8f0f1da201cc031409b9d56168c6a88f0b018e3b4474581eb10ae1a7400a80938aae388a039c1eb1b563c2a02ac0551dc601cc01b408d8022027202ac03700aa))) (q (ReplayFast.packedGroup 5 0xe400780bf0046009c77c8a111de5003e01a8003006a008c013800b001e005400480171b8500be00a80091cda370c023824d032200f200ac0091ce1003e0f4802f034611f40188015007e37a4007804701d500fe0f483e919c100560f480831bce011c00a81e280633d547a38ded17a2011c7f5402f83d202c401780311a260fa417d403d801e342201cc027004600d477c8ef50006007c6e84035804e008c77c80211bf1005e00780471ece005a013c023004e3b32014c0231d4d009e00380231c3e008c7538027004600a2009c72b092a004c01c4029830e3bba013c0230c4e009c2d58035000610846a88edd1bf200a477940358b3e16ac023852f1ba23d9c3768c511b6a3bc2013c023006a000c0238026806b008c0238035007a003c7b386d70dda00fc6ab8ef4807b37ac01e8de6806b3744005800f008e00d40f5806d1632383201ac0471eae37ac707816d1ece00d2013cdf9004e3bd201fcde71e82015c7a2403d83d6219c6ab4025849a009201bc53b009a382a01ac6ed182900b6016800680373be400d8ef280673c6c0378eda804b010c012402d873206dc0168ac280633d1c4188f42805f3cec7aa8e6914223d42016c08f005a0572015c0dd05d5004610a86c1142606c40088074802f1bf4126818b002e1a6a00ec375003a01e42934027831e009a014c18f008602d451483650e721e44359856100b60bbc1f4802e804f327c0784025831e0622010c0430041008e07780068043063c64582052085007e007809080270fe4009401d86e600f200bc1a91ee201aa00acf670e21004e17c83fb0111004603d817e800f007400b8027003e008401180130096001c01580290066350c12684830022106c82887870eba0e147b087b906f1004602580331a86093401881a9006a004400a815d02c2374470f81630426009431e81f8806b093404e40299a8601042d280290a763e6c7888a11198d00a62d28f9b001a00a2015cd3b000f009c02580130046008400f801d002e00d401b802b007e155c0038ddf1b76120c00a8d0e807f013c00880491e2e02dc6d58f1a8057012c74a85571c2e00fc0158dc6807f09340314037806e00fc00380450093012c0278cdb1e3e3c5c3768056808b04cc6ea403f82663a2a01acedb1d0600d424185571c360054076403582663b42019ca0b1d0d004e01f801d003e008c0108017004e168c7cd8033002600d400389fc806b168c7cd804b006a108433d8ef50d2207ac0d4804501461bec0b18f71182e057a01ac5a31f3600d2009c04b006a06440248013016e3d8c0f48cc680933a1c4fa8ef0806b2c6c7794033804e00cc01a403f803a) (q (ReplayFast.packedGroup 4 0x11c1a486ed0dfa000c02687c71c01002600080050006006401b400790a60012000c001155a0012000c00510a6001c0028009001616842d5804700320c0436b80010e721b9c006800f00220934684853b03220c1c29740119bbe02fc78d8db51e2d003e01583570599003600c804700021b9c2d0800f001a0934684853b0322288c297400d9dd6003400e8032801f125417a803b1dc638d45208dce80170024002800b008e006436b869b00021ce47b886e710be011c6ed823301ee0d5c1f282cd1e3e008429f8e031e3a0dc4057400b808e006400086e7001e002c77380571dc5002e00c804700021b9c009800b003e015c78b400b8d2e3d8478f80250016380a007cdcf1bb607ac58c800b1b7100260028a2b000a00540078019008e1a5c7b080010dce1a6c7b886d70e721a74507831d046614fc07b809906ae0fa45148851002e006c01380111e3239046a880091e42009470240279d1e36ac749401b883603340608050802f006413e8009009a380a007c019008e0004373869b1ee2217c69f8a211bb637646de8d51001e00846ef4015801a001400a8535000a29840f485e70a7e390200ac27d14c1003e0048db8800b00a40118ecd0046387c00380390046009c0078015000a02fc00d4015806a00e400780270046005405f802e802b) (ReplayFast.packedGroup 1 0x8c00180010a862fca001cbfb000300b400289fb000e0024000800b000a011c1a487110dda217c29d8f131aa2000c6ff80211e2d002e00280010032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24805 : (runProg 6 (evenMask 217) (s24805,get4 s24805 0) p24805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  intro h9 h13 h21 h50 h51 h57 h66 h67 h77 h82 h85 h89 h116 h117 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s24805 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z4757,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1358 u82 82) u89 89),Z5249,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2172,Z5751,Z2172,Z2172⟩,⟨Z3041,(R (R Z6941 u13 13) u77 77),Z3041,Z3041⟩⟩,⟨⟨Z326,Z4917,Z326,Z326⟩,⟨(R u96 Z1559 96),Z5403,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2306,Z6012,Z2306,Z2306⟩,⟨Z3260,(R (R Z7294 u13 13) u77 77),Z3260,Z3260⟩⟩,⟨⟨Z595,Z5004,Z595,Z595⟩,⟨Z1765,Z5507,Z1765,Z1765⟩,⟨(R u48 Z2461 48),(R (R Z6318 u13 13) u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3528,(R (R Z7465 u13 13) u77 77),Z3528,Z3528⟩⟩,⟨⟨(R u21 Z1044 21),Z5116,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1974,Z5642,Z1974,Z1974⟩,⟨(R u119 Z2833 119),Z6584,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3760⟩⟩,⟨⟨⟨Z150,Z4779,Z150,Z150⟩,⟨(R u32 Z1418 32),Z5303,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2208,Z5801,Z2208,Z2208⟩,⟨Z3101,(R (R Z7074 u13 13) u77 77),Z3101,Z3101⟩⟩,⟨⟨Z377,Z4937,Z377,Z377⟩,⟨(R u96 Z1601 96),Z5437,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2347 u77 77),(R Z6077 u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3327,(R (R (R Z7398 u13 13) u77 77) u82 82),Z3327,Z3327⟩⟩,⟨⟨Z723,Z5027,Z723,Z723⟩,⟨Z1828,Z5541,Z1828,Z1828⟩,⟨(R u112 Z2481 112),(R (R Z6357 u82 82) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3596,(R (R Z7488 u13 13) u77 77),Z3596,Z3596⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5141,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u119 Z2023 119),Z5671,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2927 113),Z6641,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4828,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1458 96),Z5341,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2234,Z5846,Z2234,Z2234⟩,⟨(R Z3155 u117 117),(R (R Z7200 u13 13) u77 77),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u66 Z499 66),Z4960,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨(R u32 Z1639 32),Z5459,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2385 112),(R (R Z6175 u13 13) u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3420,(R (R (R Z7417 u13 13) u77 77) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5056,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1871,Z5591,Z1871,Z1871⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6398 u82 82),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3656,(R Z7735 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u32 Z1210 32),Z5181,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2065 112),Z5701,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2979,(R Z6753 u89 89),Z2979,Z2979⟩,Z3871⟩⟩,⟨⟨⟨Z288,Z4883,Z288,Z288⟩,⟨(R u32 Z1521 32),Z5369,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z5954,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3204,Z7250,Z3204,Z3204⟩⟩,⟨⟨Z557,Z4984,Z557,Z557⟩,⟨(R u96 Z1657 96),Z5483,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2411 48),(R Z6250 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3464,(R (R Z7446 u13 13) u77 77),Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5083,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1934,Z5616,Z1934,Z1934⟩,⟨(R (R Z2759 u50 50) u53 53),Z6534,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3704⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5227,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5724,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2999,(R (R Z6795 u82 82) u89 89),Z2999,Z2999⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4765,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1375,Z5257,Z1375,Z1375⟩,⟨Z2185,Z5768,Z2185,Z2185⟩,⟨(R Z3049 u115 115),(R (R Z6953 u82 82) u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z346,Z4922,Z346,Z346⟩,⟨(R u32 Z1573 32),Z5412,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2318 u13 13),Z6038,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7299 u13 13) u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z617,Z5010,Z617,Z617⟩,⟨(R u51 Z1785 51),Z5512,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2467 48),(R (R Z6324 u13 13) u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3543,(R (R Z7469 u13 13) u77 77),Z3543,Z3543⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5121,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1990,Z5652,Z1990,Z1990⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6596,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,Z3764⟩⟩,⟨⟨⟨Z161,Z4800,Z161,Z161⟩,⟨(R u32 Z1425 32),Z5309,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2212,Z5810,Z2212,Z2212⟩,⟨Z3108,(R (R Z7079 u13 13) u77 77),Z3108,Z3108⟩⟩,⟨⟨Z385,Z4942,Z385,Z385⟩,⟨(R u96 Z1606 96),Z5441,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),Z6084,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3335,(R (R (R Z7403 u13 13) u77 77) u82 82),Z3335,Z3335⟩⟩,⟨⟨(R Z745 u13 13),Z5034,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1839,Z5557,Z1839,Z1839⟩,⟨(R u112 Z2485 112),(R Z6365 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3616,(R Z7524 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z1148,Z5151,Z1148,Z1148⟩,⟨(R u48 Z2035 48),Z5675,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2942 u89 89),(R Z6664 u116 116),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4840,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1479,Z5346,Z1479,Z1479⟩,⟨Z2238,Z5859,Z2238,Z2238⟩,⟨Z3163,(R (R Z7209 u82 82) u116 116),Z3163,Z3163⟩⟩,⟨⟨(R Z508 u73 73),Z4966,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1644 96),Z5463,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),Z6193,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3436,(R (R Z7422 u13 13) u77 77),Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5063,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5598,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u51 Z2636 51),Z6420,(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3665,Z7751,Z3665,Z3665⟩⟩,⟨⟨(R u32 Z1219 32),Z5192,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2073 112),Z5708,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2986,(R (R (R Z6779 u13 13) u77 77) u82 82),Z2986,Z2986⟩,Z3875⟩⟩,⟨⟨⟨(R u66 Z292 66),Z4904,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u32 Z1531 32),Z5375,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),Z5962,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3208,Z7258,Z3208,Z3208⟩⟩,⟨⟨(R Z563 u67 67),Z4990,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5493,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R (R (R Z6293 u13 13) u77 77) u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3491,(R (R Z7451 u13 13) u77 77),Z3491,Z3491⟩⟩,⟨⟨Z999,Z5091,Z999,Z999⟩,⟨Z1946,Z5623,Z1946,Z1946⟩,⟨Z2774,(R Z6548 u116 116),Z2774,Z2774⟩,Z3713⟩,⟨⟨Z1315,Z5232,Z1315,Z1315⟩,⟨Z2145,Z5736,Z2145,Z2145⟩,⟨(R u51 Z3016 51),Z6849,(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4770,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1396,Z5266,Z1396,Z1396⟩,⟨Z2192,Z5781,Z2192,Z2192⟩,⟨Z3054,(R Z7016 u116 116),Z3054,Z3054⟩⟩,⟨⟨(R Z351 u67 67),Z4928,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1577 32),Z5423,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2332,(R Z6045 u82 82),Z2332,Z2332⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7304 u13 13) u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z694 u13 13),Z5015,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5519,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2473 112),(R (R Z6330 u13 13) u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3560,(R (R (R Z7474 u13 13) u77 77) u116 116),Z3560,Z3560⟩⟩,⟨⟨(R u21 Z1102 21),Z5127,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u119 Z2009 119),Z5657,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2865 u55 55),(R Z6608 u116 116),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3817⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4806,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u32 Z1432 32),Z5315,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2223,Z5817,Z2223,Z2223⟩,⟨(R (R Z3130 u53 53) u57 57),Z7181,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z459,Z4951,Z459,Z459⟩,⟨(R u32 Z1629 32),Z5445,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),(R Z6114 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3372,(R (R (R Z7408 u13 13) u77 77) u82 82),Z3372,Z3372⟩⟩,⟨⟨Z749,Z5040,Z749,Z749⟩,⟨Z1845,Z5571,Z1845,Z1845⟩,⟨(R u113 Z2553 113),(R (R Z6378 u82 82) u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3620,Z7590,Z3620,Z3620⟩⟩,⟨⟨(R u119 Z1181 119),Z5159,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2044 48),Z5685,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2962,Z6688,Z2962,Z2962⟩,Z3861⟩⟩,⟨⟨⟨Z261,Z4854,Z261,Z261⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5353,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2242,Z5866,Z2242,Z2242⟩,⟨Z3182,Z7220,Z3182,Z3182⟩⟩,⟨⟨Z519,Z4972,Z519,Z519⟩,⟨(R u96 Z1649 96),Z5469,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),Z6205,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3452,(R (R (R Z7437 u13 13) u77 77) u89 89),Z3452,Z3452⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5070,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5602,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2647,(R Z6504 u89 89),Z2647,Z2647⟩,⟨Z3672,Z7777,Z3672,Z3672⟩⟩,⟨⟨(R u96 Z1236 96),Z5209,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2084,Z5713,Z2084,Z2084⟩,⟨Z2991,(R (R Z6784 u13 13) u77 77),Z2991,Z2991⟩,Z3879⟩⟩,⟨⟨⟨Z305,Z4909,Z305,Z305⟩,⟨(R u32 Z1535 32),Z5382,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),(R Z5986 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3232 u55 55),Z7264,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z568,Z4994,Z568,Z568⟩,⟨Z1749,Z5498,Z1749,Z1749⟩,⟨(R u112 Z2435 112),(R (R (R Z6306 u13 13) u77 77) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3509,(R (R (R Z7455 u13 13) u77 77) u116 116),Z3509,Z3509⟩⟩,⟨⟨Z1014,Z5096,Z1014,Z1014⟩,⟨Z1954,Z5630,Z1954,Z1954⟩,⟨(R Z2781 u117 117),Z6565,(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3721⟩,⟨⟨Z1327,Z5237,Z1327,Z1327⟩,⟨Z2157,Z5743,Z2157,Z2157⟩,⟨Z3026,Z6907,Z3026,Z3026⟩,Z4742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4775,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1408 u89 89),Z5292,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2203,Z5788,Z2203,Z2203⟩,⟨Z3078,(R (R (R Z7068 u13 13) u77 77) u82 82),Z3078,Z3078⟩⟩,⟨⟨Z359,Z4932,Z359,Z359⟩,⟨(R u32 Z1581 32),Z5433,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2343 u77 77),Z6061,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3322,(R Z7343 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R Z718 u77 77),Z5021,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1819,Z5537,Z1819,Z1819⟩,⟨(R u112 Z2477 112),(R (R Z6342 u13 13) u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3569,(R (R Z7481 u13 13) u77 77),Z3569,Z3569⟩⟩,⟨⟨Z1137,Z5136,Z1137,Z1137⟩,⟨(R u119 Z2019 119),Z5665,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2876 119),Z6628,(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3828⟩⟩,⟨⟨⟨Z185,Z4810,Z185,Z185⟩,⟨(R u96 Z1446 96),Z5321,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,Z5838,Z2229,Z2229⟩,⟨Z3137,(R (R Z7194 u13 13) u77 77),Z3137,Z3137⟩⟩,⟨⟨Z478,Z4956,Z478,Z478⟩,⟨(R u32 Z1634 32),Z5453,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2375 112),Z6140,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3394,(R (R Z7413 u13 13) u77 77),Z3394,Z3394⟩⟩,⟨⟨(R Z774 u77 77),Z5046,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1865 u116 116),Z5587,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z6392 u82 82),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3641,(R Z7690 u89 89),Z3641,Z3641⟩⟩,⟨⟨(R Z1195 u85 85),Z5172,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2050 48),Z5693,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6716 u13 13) u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3866⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4861,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5362,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2249 48),Z5870,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3192,(R Z7241 u89 89),Z3192,Z3192⟩⟩,⟨⟨Z531,Z4979,Z531,Z531⟩,⟨(R u96 Z1653 96),Z5474,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2407 48),Z6221,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3458,(R (R (R Z7442 u13 13) u77 77) u89 89),Z3458,Z3458⟩⟩,⟨⟨Z936,Z5078,Z936,Z936⟩,⟨Z1925,Z5610,Z1925,Z1925⟩,⟨Z2749,(R Z6522 u89 89),Z2749,Z2749⟩,Z3684⟩,⟨⟨(R u96 Z1245 96),Z5217,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5718,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2995,(R (R Z6788 u13 13) u77 77),Z2995,Z2995⟩,Z3883⟩⟩,⟨⟨⟨Z310,Z4913,Z310,Z310⟩,⟨(R u96 Z1549 96),Z5389,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),Z5998,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3236 u55 55),(R Z7281 u116 116),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z590,Z5000,Z590,Z590⟩,⟨Z1755,Z5503,Z1755,Z1755⟩,⟨(R u48 Z2457 48),(R (R Z6312 u13 13) u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3521,(R (R Z7460 u13 13) u77 77),Z3521,Z3521⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5104,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1966,Z5636,Z1966,Z1966⟩,⟨(R Z2785 u117 117),Z6574,(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3741⟩,⟨⟨(R (R Z1354 u82 82) u89 89),Z5241,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2164,Z5747,Z2164,Z2164⟩,⟨Z3032,(R (R Z6937 u13 13) u77 77),Z3032,Z3032⟩,Z4749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4758,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R Z1359 u82 82),Z5251,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2182,Z5752,Z2182,Z2182⟩,⟨Z3044,(R (R Z6943 u13 13) u77 77),Z3044,Z3044⟩⟩,⟨⟨Z334,Z4919,Z334,Z334⟩,⟨(R u96 Z1560 96),Z5407,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,Z6020,Z2312,Z2312⟩,⟨Z3264,(R (R (R Z7296 u13 13) u77 77) u89 89),Z3264,Z3264⟩⟩,⟨⟨Z612,Z5005,Z612,Z612⟩,⟨Z1770,Z5508,Z1770,Z1770⟩,⟨(R u48 Z2462 48),(R (R Z6319 u13 13) u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3533,(R (R Z7466 u13 13) u77 77),Z3533,Z3533⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5117,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1976,Z5645,Z1976,Z1976⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z6589,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z3761⟩⟩,⟨⟨⟨Z158,Z4780,Z158,Z158⟩,⟨(R u32 Z1419 32),Z5305,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2209,Z5805,Z2209,Z2209⟩,⟨(R Z3103 u116 116),(R (R Z7075 u13 13) u77 77),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z378,Z4939,Z378,Z378⟩,⟨(R u96 Z1603 96),Z5438,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2348,(R Z6078 u116 116),Z2348,Z2348⟩,⟨Z3328,(R (R (R (R Z7400 u13 13) u77 77) u82 82) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z741,Z5028,Z741,Z741⟩,⟨Z1830,Z5544,Z1830,Z1830⟩,⟨(R u112 Z2482 112),(R (R Z6358 u82 82) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3613,(R (R Z7512 u82 82) u89 89),Z3613,Z3613⟩⟩,⟨⟨(R Z1145 u85 85),Z5143,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2025,Z5672,Z2025,Z2025⟩,⟨(R u113 Z2930 113),Z6646,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4831,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1466,Z5342,Z1466,Z1466⟩,⟨Z2235,Z5849,Z2235,Z2235⟩,⟨(R Z3156 u117 117),(R (R Z7201 u13 13) u77 77),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u66 Z500 66),Z4961,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨(R u32 Z1640 32),Z5460,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2386 112),(R Z6180 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3432,(R (R Z7418 u13 13) u77 77),Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5058,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1873,Z5592,Z1873,Z1873⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6400 u82 82),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3658,Z7736,Z3658,Z3658⟩⟩,⟨⟨(R u32 Z1212 32),Z5182,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2067 112),Z5704,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2983,Z6755,Z2983,Z2983⟩,Z3872⟩⟩,⟨⟨⟨Z289,Z4887,Z289,Z289⟩,⟨(R u32 Z1522 32),Z5370,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),Z5955,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3205,Z7254,Z3205,Z3205⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4985,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1658 96),Z5488,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2428 112),Z6255,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3465,(R (R (R Z7447 u13 13) u77 77) u116 116),Z3465,Z3465⟩⟩,⟨⟨Z989,Z5087,Z989,Z989⟩,⟨Z1937,Z5618,Z1937,Z1937⟩,⟨Z2771,Z6536,Z2771,Z2771⟩,Z3706⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5228,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5727,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3005,(R Z6803 u82 82),Z3005,Z3005⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4767,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1376,Z5260,Z1376,Z1376⟩,⟨Z2188,Z5772,Z2188,Z2188⟩,⟨(R Z3050 u115 115),(R (R Z6986 u89 89) u116 116),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4923,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1574 32),Z5414,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2319 u13 13),Z6040,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7300 u13 13) u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z671,Z5011,Z671,Z671⟩,⟨(R Z1787 u33 33),Z5514,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2469 48),(R (R (R Z6325 u13 13) u77 77) u116 116),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3553,(R (R Z7471 u13 13) u77 77),Z3553,Z3553⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5122,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R Z1998 u55 55),Z5653,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2840,Z6600,Z2840,Z2840⟩,Z3810⟩⟩,⟨⟨⟨(R u66 Z178 66),Z4802,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R u32 Z1426 32),Z5310,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2214,Z5813,Z2214,Z2214⟩,⟨Z3109,(R (R Z7080 u13 13) u77 77),Z3109,Z3109⟩⟩,⟨⟨Z403,Z4943,Z403,Z403⟩,⟨(R u96 Z1608 96),Z5442,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z6092,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3337,(R (R (R Z7404 u13 13) u77 77) u82 82),Z3337,Z3337⟩⟩,⟨⟨(R Z746 u13 13),Z5035,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1840,Z5566,Z1840,Z1840⟩,⟨(R u112 Z2487 112),(R Z6366 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3617,(R Z7528 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u21 Z1151 21),Z5155,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2038 48),Z5678,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2946,(R Z6668 u116 116),Z2946,Z2946⟩,Z3858⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4848,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u21 Z1481 21),Z5347,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2239,Z5862,Z2239,Z2239⟩,⟨Z3164,(R Z7212 u82 82),Z3164,Z3164⟩⟩,⟨⟨Z512,Z4968,Z512,Z512⟩,⟨(R u96 Z1646 96),Z5466,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),Z6195,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3437,(R (R (R Z7434 u13 13) u77 77) u89 89),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5064,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1899,Z5599,Z1899,Z1899⟩,⟨(R u51 Z2638 51),(R Z6426 u116 116),(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3666,Z7752,Z3666,Z3666⟩⟩,⟨⟨(R u32 Z1221 32),Z5196,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),Z5710,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2988,(R (R Z6780 u13 13) u77 77),Z2988,Z2988⟩,Z3876⟩⟩,⟨⟨⟨Z293,Z4905,Z293,Z293⟩,⟨(R u32 Z1532 32),Z5376,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),Z5963,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3210,(R Z7259 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4991,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5494,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R (R (R Z6294 u13 13) u77 77) u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3493,(R (R Z7452 u13 13) u77 77),Z3493,Z3493⟩⟩,⟨⟨Z1002,Z5092,Z1002,Z1002⟩,⟨Z1948,Z5624,Z1948,Z1948⟩,⟨Z2775,Z6552,Z2775,Z2775⟩,Z3715⟩,⟨⟨Z1316,Z5233,Z1316,Z1316⟩,⟨Z2146,Z5737,Z2146,Z2146⟩,⟨(R u51 Z3017 51),Z6853,(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z4738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4771,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1404,Z5267,Z1404,Z1404⟩,⟨Z2199,Z5782,Z2199,Z2199⟩,⟨Z3073,(R Z7024 u116 116),Z3073,Z3073⟩⟩,⟨⟨Z353,Z4929,Z353,Z353⟩,⟨(R u32 Z1578 32),Z5429,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2333,(R Z6046 u82 82),Z2333,Z2333⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7305 u13 13) u77 77),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z695 u13 13),Z5016,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5520,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2474 112),(R (R Z6332 u13 13) u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3561,(R (R (R Z7476 u13 13) u77 77) u116 116),Z3561,Z3561⟩⟩,⟨⟨(R u21 Z1105 21),Z5128,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u119 Z2015 119),Z5658,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2866,Z6617,Z2866,Z2866⟩,Z3823⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4807,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R u96 Z1440 96),Z5316,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2225,Z5822,Z2225,Z2225⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z7188 u13 13) u77 77) u82 82),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z471,Z4953,Z471,Z471⟩,⟨(R u32 Z1630 32),Z5447,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2362 48),(R Z6126 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3378,(R (R (R Z7409 u13 13) u77 77) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R Z771 u77 77),Z5041,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1846,Z5575,Z1846,Z1846⟩,⟨(R u113 Z2554 113),(R (R Z6380 u82 82) u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3632,Z7594,Z3632,Z3632⟩⟩,⟨⟨Z1191,Z5160,Z1191,Z1191⟩,⟨(R u48 Z2045 48),Z5687,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2965,Z6701,Z2965,Z2965⟩,Z3862⟩⟩,⟨⟨⟨Z262,Z4855,Z262,Z262⟩,⟨(R (R Z1514 u85 85) u89 89),Z5354,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2243 48),Z5867,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3184,(R Z7221 u116 116),Z3184,Z3184⟩⟩,⟨⟨Z522,Z4973,Z522,Z522⟩,⟨(R u96 Z1650 96),Z5470,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2404 48),Z6207,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3454,(R (R (R (R Z7438 u13 13) u77 77) u89 89) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5071,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5605,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2648,(R Z6508 u89 89),Z2648,Z2648⟩,⟨Z3675,Z7780,Z3675,Z3675⟩⟩,⟨⟨(R u96 Z1238 96),Z5211,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5714,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2992,(R (R Z6785 u13 13) u77 77),Z2992,Z2992⟩,Z3880⟩⟩,⟨⟨⟨Z307,Z4910,Z307,Z307⟩,⟨(R u96 Z1546 96),Z5383,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),Z5992,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3233 u55 55),(R Z7272 u116 116),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z581,Z4995,Z581,Z581⟩,⟨Z1750,Z5499,Z1750,Z1750⟩,⟨(R u112 Z2436 112),(R (R (R Z6308 u13 13) u77 77) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3515,(R (R Z7456 u13 13) u77 77),Z3515,Z3515⟩⟩,⟨⟨Z1015,Z5097,Z1015,Z1015⟩,⟨Z1955,Z5631,Z1955,Z1955⟩,⟨(R Z2782 u117 117),Z6569,(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3733⟩,⟨⟨Z1328,Z5238,Z1328,Z1328⟩,⟨Z2158,Z5744,Z2158,Z2158⟩,⟨Z3028,(R (R (R Z6932 u13 13) u77 77) u82 82),Z3028,Z3028⟩,Z4744⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4776,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1409 u89 89),Z5296,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2204,Z5796,Z2204,Z2204⟩,⟨Z3081,(R (R (R Z7071 u13 13) u77 77) u89 89),Z3081,Z3081⟩⟩,⟨⟨Z360,Z4933,Z360,Z360⟩,⟨(R u32 Z1582 32),Z5434,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2344 u77 77),Z6063,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3323,Z7359,Z3323,Z3323⟩⟩,⟨⟨(R Z719 u77 77),Z5022,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1821,Z5538,Z1821,Z1821⟩,⟨(R u112 Z2478 112),(R (R Z6344 u13 13) u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3572,(R (R Z7482 u13 13) u77 77),Z3572,Z3572⟩⟩,⟨⟨Z1141,Z5137,Z1141,Z1141⟩,⟨(R u119 Z2020 119),Z5666,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2892 u116 116),(R Z6629 u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3829⟩⟩,⟨⟨⟨Z186,Z4811,Z186,Z186⟩,⟨(R u96 Z1452 96),Z5326,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2230,Z5841,Z2230,Z2230⟩,⟨Z3138,(R (R (R Z7196 u13 13) u77 77) u116 116),Z3138,Z3138⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4957,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1636 32),Z5454,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2376 112),(R Z6148 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3395,(R (R Z7414 u13 13) u77 77),Z3395,Z3395⟩⟩,⟨⟨Z775,Z5049,Z775,Z775⟩,⟨Z1866,Z5588,Z1866,Z1866⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z6393 u82 82),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3651,(R Z7698 u89 89),Z3651,Z3651⟩⟩,⟨⟨(R u32 Z1203 32),Z5173,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2058 112),Z5696,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2973,(R (R Z6733 u13 13) u77 77),Z2973,Z2973⟩,Z3868⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4865,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5363,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2253 48),Z5871,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3193,(R (R Z7242 u89 89) u116 116),Z3193,Z3193⟩⟩,⟨⟨Z544,Z4980,Z544,Z544⟩,⟨(R u96 Z1654 96),Z5475,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2408 48),Z6224,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3460,(R (R (R Z7443 u13 13) u77 77) u89 89),Z3460,Z3460⟩⟩,⟨⟨Z967,Z5079,Z967,Z967⟩,⟨Z1929,Z5611,Z1929,Z1929⟩,⟨Z2750,(R Z6524 u89 89),Z2750,Z2750⟩,Z3697⟩,⟨⟨(R u96 Z1247 96),Z5220,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,Z5719,Z2110,Z2110⟩,⟨Z2996,(R (R Z6790 u13 13) u77 77),Z2996,Z2996⟩,Z3884⟩⟩,⟨⟨⟨Z319,Z4914,Z319,Z319⟩,⟨(R u96 Z1556 96),Z5397,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2292,Z6004,Z2292,Z2292⟩,⟨(R u119 Z3248 119),(R Z7282 u116 116),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z591,Z5001,Z591,Z591⟩,⟨(R u66 Z1756 66),Z5504,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u48 Z2458 48),(R (R Z6313 u13 13) u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3522,(R (R Z7461 u13 13) u77 77),Z3522,Z3522⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z5105,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1970,Z5637,Z1970,Z1970⟩,⟨(R u119 Z2821 119),Z6576,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3756⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5243,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2167,Z5748,Z2167,Z2167⟩,⟨Z3035,(R (R Z6938 u13 13) u77 77),Z3035,Z3035⟩,Z4751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4761,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1360,Z5254,Z1360,Z1360⟩,⟨Z2183,Z5759,Z2183,Z2183⟩,⟨(R Z3046 u115 115),(R (R Z6944 u13 13) u77 77),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z335,Z4920,Z335,Z335⟩,⟨(R u96 Z1561 96),Z5410,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2316,Z6030,Z2316,Z2316⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7297 u13 13) u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z614,Z5006,Z614,Z614⟩,⟨(R u51 Z1773 51),Z5510,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2464 48),(R (R Z6320 u13 13) u77 77),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3536,(R (R Z7467 u13 13) u77 77),Z3536,Z3536⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5118,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1977,Z5646,Z1977,Z1977⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6592,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z3762⟩⟩,⟨⟨⟨Z159,Z4781,Z159,Z159⟩,⟨(R u32 Z1420 32),Z5307,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2210,Z5806,Z2210,Z2210⟩,⟨(R Z3104 u116 116),(R (R (R Z7076 u13 13) u77 77) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z379,Z4940,Z379,Z379⟩,⟨(R u96 Z1604 96),Z5439,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),(R Z6080 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3331,(R (R (R Z7401 u13 13) u77 77) u82 82),Z3331,Z3331⟩⟩,⟨⟨Z742,Z5029,Z742,Z742⟩,⟨Z1831,Z5552,Z1831,Z1831⟩,⟨(R u112 Z2483 112),(R (R Z6359 u82 82) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3614,(R (R Z7515 u82 82) u89 89),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5147,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2030,Z5673,Z2030,Z2030⟩,⟨(R u113 Z2933 113),Z6649,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4833,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u21 Z1475 21),Z5343,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2236,Z5852,Z2236,Z2236⟩,⟨(R Z3157 u117 117),(R Z7205 u82 82),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z501,Z4964,Z501,Z501⟩,⟨(R u32 Z1642 32),Z5461,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),(R Z6190 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3433,(R (R Z7420 u13 13) u77 77),Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5060,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5596,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u51 Z2633 51),Z6414,(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3660,Z7738,Z3660,Z3660⟩⟩,⟨⟨(R u32 Z1215 32),Z5186,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),Z5706,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2984,Z6761,Z2984,Z2984⟩,Z3873⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4900,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R u32 Z1523 32),Z5371,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),Z5956,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3206,Z7255,Z3206,Z3206⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4986,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1712,Z5489,Z1712,Z1712⟩,⟨(R u112 Z2429 112),(R Z6270 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3467,(R (R Z7448 u13 13) u77 77),Z3467,Z3467⟩⟩,⟨⟨Z992,Z5089,Z992,Z992⟩,⟨Z1943,Z5619,Z1943,Z1943⟩,⟨Z2772,Z6541,Z2772,Z2772⟩,Z3708⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5230,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z5732,Z2136,Z2136⟩,⟨Z3006,(R Z6836 u89 89),Z3006,Z3006⟩,Z4735⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4768,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1383,Z5263,Z1383,Z1383⟩,⟨Z2189,Z5773,Z2189,Z2189⟩,⟨(R Z3051 u115 115),(R Z7003 u116 116),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4924,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1575 32),Z5417,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2326,(R (R Z6042 u13 13) u77 77),Z2326,Z2326⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7301 u13 13) u77 77) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z692 u13 13),Z5012,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨Z1796,Z5515,Z1796,Z1796⟩,⟨(R u48 Z2471 48),(R (R (R Z6326 u13 13) u77 77) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3557,(R (R Z7472 u13 13) u77 77),Z3557,Z3557⟩⟩,⟨⟨Z1095,Z5125,Z1095,Z1095⟩,⟨(R Z2002 u55 55),Z5654,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2861 u55 55),Z6604,(R Z2861 u55 55),(R Z2861 u55 55)⟩,Z3813⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4803,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u32 Z1430 32),Z5312,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2217,Z5815,Z2217,Z2217⟩,⟨Z3115,Z7178,Z3115,Z3115⟩⟩,⟨⟨Z404,Z4945,Z404,Z404⟩,⟨(R u32 Z1627 32),Z5443,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2359 48),(R (R Z6110 u13 13) u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3339,(R (R (R (R Z7405 u13 13) u77 77) u82 82) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z747 u13 13),Z5036,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1843,Z5567,Z1843,Z1843⟩,⟨(R u113 Z2508 113),(R Z6368 u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3618,(R Z7549 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u21 Z1160 21),Z5156,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2039 48),Z5679,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2958,(R Z6672 u116 116),Z2958,Z2958⟩,Z3859⟩⟩,⟨⟨⟨Z247,Z4850,Z247,Z247⟩,⟨(R u21 Z1484 21),Z5351,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2240,Z5864,Z2240,Z2240⟩,⟨Z3165,(R Z7214 u82 82),Z3165,Z3165⟩⟩,⟨⟨Z517,Z4969,Z517,Z517⟩,⟨(R u96 Z1647 96),Z5467,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2401,Z6198,Z2401,Z2401⟩,⟨Z3439,(R (R (R Z7435 u13 13) u77 77) u89 89),Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5066,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5600,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2645,(R Z6428 u116 116),Z2645,Z2645⟩,⟨Z3668,(R Z7754 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u96 Z1232 96),Z5202,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),Z5711,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2989,(R (R (R Z6782 u13 13) u77 77) u89 89),Z2989,Z2989⟩,Z3877⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4906,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1533 32),Z5377,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),(R (R Z5970 u13 13) u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3211,Z7260,Z3211,Z3211⟩⟩,⟨⟨Z565,Z4992,Z565,Z565⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5495,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R (R (R Z6296 u13 13) u77 77) u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3495,(R (R Z7453 u13 13) u77 77),Z3495,Z3495⟩⟩,⟨⟨Z1005,Z5093,Z1005,Z1005⟩,⟨Z1950,Z5625,Z1950,Z1950⟩,⟨Z2776,Z6557,Z2776,Z2776⟩,Z3716⟩,⟨⟨Z1317,Z5235,Z1317,Z1317⟩,⟨Z2154,Z5738,Z2154,Z2154⟩,⟨Z3018,Z6855,Z3018,Z3018⟩,Z4740⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4773,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1406,Z5288,Z1406,Z1406⟩,⟨Z2200,Z5785,Z2200,Z2200⟩,⟨Z3075,(R Z7047 u116 116),Z3075,Z3075⟩⟩,⟨⟨Z356,Z4930,Z356,Z356⟩,⟨(R u32 Z1579 32),Z5431,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2338,(R Z6048 u82 82),Z2338,Z2338⟩,⟨Z3317,(R (R Z7306 u13 13) u77 77),Z3317,Z3317⟩⟩,⟨⟨Z697,Z5019,Z697,Z697⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5534,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2475 112),(R (R Z6338 u13 13) u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3564,(R (R (R Z7477 u13 13) u77 77) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z1107,Z5129,Z1107,Z1107⟩,⟨Z2016,Z5662,Z2016,Z2016⟩,⟨(R u119 Z2869 119),Z6620,(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3826⟩⟩,⟨⟨⟨(R u66 Z183 66),Z4808,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u96 Z1444 96),Z5318,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,Z5826,Z2226,Z2226⟩,⟨Z3132,(R (R Z7192 u13 13) u77 77),Z3132,Z3132⟩⟩,⟨⟨Z472,Z4954,Z472,Z472⟩,⟨(R u32 Z1632 32),Z5448,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2363 48),Z6130,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3384,(R (R (R Z7410 u13 13) u77 77) u82 82),Z3384,Z3384⟩⟩,⟨⟨(R Z772 u77 77),Z5042,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1848,Z5579,Z1848,Z1848⟩,⟨(R u113 Z2556 113),(R Z6381 u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3635,Z7615,Z3635,Z3635⟩⟩,⟨⟨(R u119 Z1192 119),Z5163,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2047 48),Z5691,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6708,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3863⟩⟩,⟨⟨⟨Z263,Z4857,Z263,Z263⟩,⟨(R (R Z1515 u77 77) u89 89),Z5356,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2247 48),Z5868,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3189,Z7224,Z3189,Z3189⟩⟩,⟨⟨Z529,Z4974,Z529,Z529⟩,⟨(R u96 Z1651 96),Z5471,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2405 48),(R Z6210 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3455,(R (R (R Z7439 u13 13) u77 77) u89 89),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5073,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5606,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2734,(R (R Z6510 u89 89) u116 116),Z2734,Z2734⟩,⟨Z3679,Z7781,Z3679,Z3679⟩⟩,⟨⟨(R u96 Z1241 96),Z5213,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5715,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2993,(R (R Z6786 u13 13) u77 77),Z2993,Z2993⟩,Z3881⟩⟩,⟨⟨⟨Z308,Z4911,Z308,Z308⟩,⟨(R u96 Z1547 96),Z5384,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),Z5994,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3234,Z7275,Z3234,Z3234⟩⟩,⟨⟨Z587,Z4996,Z587,Z587⟩,⟨(R u66 Z1753 66),Z5501,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u112 Z2437 112),(R (R Z6310 u13 13) u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3517,(R (R Z7458 u13 13) u77 77),Z3517,Z3517⟩⟩,⟨⟨(R Z1036 u82 82),Z5101,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1956,Z5632,Z1956,Z1956⟩,⟨(R Z2783 u117 117),Z6572,(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3735⟩,⟨⟨Z1330,Z5239,Z1330,Z1330⟩,⟨Z2159,Z5745,Z2159,Z2159⟩,⟨Z3029,(R (R (R Z6935 u13 13) u77 77) u89 89),Z3029,Z3029⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4777,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1413,Z5297,Z1413,Z1413⟩,⟨Z2205,Z5797,Z2205,Z2205⟩,⟨(R Z3099 u116 116),(R (R Z7072 u13 13) u77 77),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z365,Z4934,Z365,Z365⟩,⟨(R u96 Z1599 96),Z5435,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2345 u77 77),Z6068,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3325,Z7367,Z3325,Z3325⟩⟩,⟨⟨(R Z720 u77 77),Z5023,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1822,Z5539,Z1822,Z1822⟩,⟨(R u112 Z2479 112),(R (R Z6346 u13 13) u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3575,(R (R Z7486 u13 13) u77 77),Z3575,Z3575⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5138,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2021,Z5667,Z2021,Z2021⟩,⟨(R u113 Z2921 113),(R Z6630 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3830⟩⟩,⟨⟨⟨Z187,Z4812,Z187,Z187⟩,⟨(R u96 Z1456 96),Z5331,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2231,Z5842,Z2231,Z2231⟩,⟨(R Z3152 u117 117),(R (R Z7197 u13 13) u77 77),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z497,Z4958,Z497,Z497⟩,⟨(R u32 Z1637 32),Z5455,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2377 112),Z6164,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3397,(R (R Z7415 u13 13) u77 77),Z3397,Z3397⟩⟩,⟨⟨Z777,Z5050,Z777,Z777⟩,⟨(R Z1869 u116 116),Z5589,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z6394 u82 82),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3653,(R Z7716 u89 89),Z3653,Z3653⟩⟩,⟨⟨(R u32 Z1206 32),Z5176,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2061 112),Z5697,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2975,(R (R Z6749 u13 13) u77 77),Z2975,Z2975⟩,Z3869⟩⟩,⟨⟨⟨(R u66 Z286 66),Z4866,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1519,Z5367,Z1519,Z1519⟩,⟨(R u48 Z2254 48),Z5872,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3202,(R Z7245 u89 89),Z3202,Z3202⟩⟩,⟨⟨Z545,Z4981,Z545,Z545⟩,⟨(R u96 Z1655 96),Z5476,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2409 48),(R (R Z6234 u13 13) u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3462,(R (R Z7444 u13 13) u77 77),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5081,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1930,Z5612,Z1930,Z1930⟩,⟨Z2754,(R Z6525 u89 89),Z2754,Z2754⟩,Z3701⟩,⟨⟨Z1255,Z5222,Z1255,Z1255⟩,⟨(R (R Z2131 u73 73) u97 97),Z5720,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2997,(R (R Z6791 u13 13) u77 77),Z2997,Z2997⟩,Z3885⟩⟩,⟨⟨⟨Z320,Z4915,Z320,Z320⟩,⟨(R u96 Z1557 96),Z5398,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,(R Z6006 u116 116),Z2295,Z2295⟩,⟨(R u119 Z3252 119),Z7292,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z593,Z5002,Z593,Z593⟩,⟨(R u66 Z1758 66),Z5505,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨(R u48 Z2459 48),(R (R Z6314 u13 13) u77 77),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3524,(R (R (R Z7462 u13 13) u77 77) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R Z1040 u116 116),Z5113,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1971,Z5638,Z1971,Z1971⟩,⟨(R u119 Z2822 119),(R Z6578 u116 116),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3758⟩,⟨⟨(R Z1356 u89 89),Z5245,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2168,Z5749,Z2168,Z2168⟩,⟨Z3037,(R (R Z6939 u13 13) u77 77),Z3037,Z3037⟩,Z4752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4763,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1374,Z5256,Z1374,Z1374⟩,⟨Z2184,Z5760,Z2184,Z2184⟩,⟨(R Z3047 u115 115),(R Z6946 u82 82),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z336,Z4921,Z336,Z336⟩,⟨Z1572,Z5411,Z1572,Z1572⟩,⟨(R Z2317 u13 13),Z6034,(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7298 u13 13) u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z616,Z5007,Z616,Z616⟩,⟨(R u51 Z1775 51),Z5511,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2465 48),(R (R Z6322 u13 13) u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3542,(R (R (R Z7468 u13 13) u77 77) u116 116),Z3542,Z3542⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5120,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1988,Z5649,Z1988,Z1988⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6594,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z3763⟩⟩,⟨⟨⟨Z160,Z4782,Z160,Z160⟩,⟨(R u32 Z1424 32),Z5308,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2211,Z5809,Z2211,Z2211⟩,⟨Z3105,(R (R Z7077 u13 13) u77 77),Z3105,Z3105⟩⟩,⟨⟨Z380,Z4941,Z380,Z380⟩,⟨(R u96 Z1605 96),Z5440,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),Z6081,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3333,(R (R (R Z7402 u13 13) u77 77) u82 82),Z3333,Z3333⟩⟩,⟨⟨Z743,Z5030,Z743,Z743⟩,⟨Z1834,Z5554,Z1834,Z1834⟩,⟨(R u112 Z2484 112),(R Z6361 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3615,(R (R Z7519 u82 82) u89 89),Z3615,Z3615⟩⟩,⟨⟨(R Z1147 u82 82),Z5150,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u48 Z2032 48),Z5674,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2936 113),(R Z6656 u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4837,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1477 21),Z5345,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2237,Z5855,Z2237,Z2237⟩,⟨Z3158,(R Z7208 u82 82),Z3158,Z3158⟩⟩,⟨⟨Z504,Z4965,Z504,Z504⟩,⟨(R u96 Z1643 96),Z5462,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),(R Z6192 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3434,(R (R Z7421 u13 13) u77 77),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5062,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5597,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u51 Z2634 51),Z6416,(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3661,Z7740,Z3661,Z3661⟩⟩,⟨⟨(R u32 Z1218 32),Z5189,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),Z5707,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,(R (R Z6764 u13 13) u77 77),Z2985,Z2985⟩,Z3874⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4903,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u32 Z1530 32),Z5372,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),Z5958,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3207,Z7256,Z3207,Z3207⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4989,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1723,Z5492,Z1723,Z1723⟩,⟨(R u112 Z2430 112),(R Z6272 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3488,(R (R Z7450 u13 13) u77 77),Z3488,Z3488⟩⟩,⟨⟨Z993,Z5090,Z993,Z993⟩,⟨Z1945,Z5620,Z1945,Z1945⟩,⟨Z2773,Z6543,Z2773,Z2773⟩,Z3710⟩,⟨⟨Z1307,Z5231,Z1307,Z1307⟩,⟨Z2144,Z5733,Z2144,Z2144⟩,⟨Z3009,Z6839,Z3009,Z3009⟩,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4769,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1385,Z5264,Z1385,Z1385⟩,⟨Z2191,Z5777,Z2191,Z2191⟩,⟨Z3052,Z7006,Z3052,Z3052⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4926,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1576 32),Z5418,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2327,(R (R Z6044 u13 13) u77 77),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7302 u13 13) u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z693 u13 13),Z5014,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5516,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2472 112),(R (R (R Z6328 u13 13) u77 77) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3559,(R (R Z7473 u13 13) u77 77),Z3559,Z3559⟩⟩,⟨⟨(R u21 Z1101 21),Z5126,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u119 Z2006 119),Z5656,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2864 u55 55),(R Z6606 u116 116),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3816⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4804,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R u32 Z1431 32),Z5314,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2218,Z5816,Z2218,Z2218⟩,⟨Z3121,Z7179,Z3121,Z3121⟩⟩,⟨⟨Z405,Z4946,Z405,Z405⟩,⟨(R u32 Z1628 32),Z5444,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),(R (R Z6112 u13 13) u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3341,(R (R (R Z7406 u13 13) u77 77) u82 82),Z3341,Z3341⟩⟩,⟨⟨(R Z748 u13 13),Z5037,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1844,Z5570,Z1844,Z1844⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z6373 u82 82),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3619,(R Z7550 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R Z1173 u55 55),Z5158,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2041 48),Z5680,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2959,Z6684,Z2959,Z2959⟩,Z3860⟩⟩,⟨⟨⟨Z249,Z4852,Z249,Z249⟩,⟨(R Z1489 u13 13),Z5352,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2241,Z5865,Z2241,Z2241⟩,⟨Z3181,Z7217,Z3181,Z3181⟩⟩,⟨⟨Z518,Z4970,Z518,Z518⟩,⟨(R u96 Z1648 96),Z5468,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2402 48),Z6201,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3451,(R (R (R Z7436 u13 13) u77 77) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z894,Z5068,Z894,Z894⟩,⟨(R (R Z1919 u69 69) u97 97),Z5601,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2646,(R Z6500 u89 89),Z2646,Z2646⟩,⟨Z3670,(R Z7776 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u96 Z1235 96),Z5208,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2083,Z5712,Z2083,Z2083⟩,⟨Z2990,(R (R Z6783 u13 13) u77 77),Z2990,Z2990⟩,Z3878⟩⟩,⟨⟨⟨Z300,Z4908,Z300,Z300⟩,⟨(R u32 Z1534 32),Z5381,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),(R Z5974 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3223,Z7263,Z3223,Z3223⟩⟩,⟨⟨Z567,Z4993,Z567,Z567⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5497,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R (R Z6298 u13 13) u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3496,(R (R Z7454 u13 13) u77 77),Z3496,Z3496⟩⟩,⟨⟨Z1010,Z5095,Z1010,Z1010⟩,⟨Z1953,Z5626,Z1953,Z1953⟩,⟨Z2780,Z6561,Z2780,Z2780⟩,Z3719⟩,⟨⟨Z1321,Z5236,Z1321,Z1321⟩,⟨Z2156,Z5742,Z2156,Z2156⟩,⟨(R u51 Z3019 51),(R (R Z6902 u13 13) u77 77),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4774,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1407 u89 89),Z5289,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2201,Z5787,Z2201,Z2201⟩,⟨Z3077,(R (R Z7053 u13 13) u77 77),Z3077,Z3077⟩⟩,⟨⟨Z357,Z4931,Z357,Z357⟩,⟨(R u32 Z1580 32),Z5432,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2342,(R Z6058 u89 89),Z2342,Z2342⟩,⟨Z3321,(R Z7310 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z716,Z5020,Z716,Z716⟩,⟨Z1818,Z5535,Z1818,Z1818⟩,⟨(R u112 Z2476 112),(R (R Z6340 u13 13) u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3566,(R (R (R Z7478 u13 13) u77 77) u116 116),Z3566,Z3566⟩⟩,⟨⟨Z1121,Z5131,Z1121,Z1121⟩,⟨(R u119 Z2017 119),Z5663,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2870 119),Z6624,(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z3827⟩⟩,⟨⟨⟨Z184,Z4809,Z184,Z184⟩,⟨(R u96 Z1445 96),Z5320,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2228,Z5837,Z2228,Z2228⟩,⟨Z3134,(R (R Z7193 u13 13) u77 77),Z3134,Z3134⟩⟩,⟨⟨Z475,Z4955,Z475,Z475⟩,⟨(R u32 Z1633 32),Z5449,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2364 48),Z6132,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3393,(R (R (R Z7412 u13 13) u77 77) u89 89),Z3393,Z3393⟩⟩,⟨⟨(R Z773 u77 77),Z5045,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1853,Z5586,Z1853,Z1853⟩,⟨(R (R Z2574 u82 82) u116 116),(R Z6384 u82 82),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,⟨Z3639,(R Z7688 u89 89),Z3639,Z3639⟩⟩,⟨⟨(R u119 Z1193 119),Z5164,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2048 48),Z5692,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6712,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3864⟩⟩,⟨⟨⟨Z267,Z4858,Z267,Z267⟩,⟨(R (R Z1516 u77 77) u85 85),Z5357,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2248 48),Z5869,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3191,(R Z7238 u89 89),Z3191,Z3191⟩⟩,⟨⟨Z530,Z4977,Z530,Z530⟩,⟨(R u96 Z1652 96),Z5472,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2406 48),(R Z6212 u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3456,(R (R (R Z7441 u13 13) u77 77) u89 89),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5075,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1924,Z5607,Z1924,Z1924⟩,⟨Z2748,(R (R Z6512 u89 89) u116 116),Z2748,Z2748⟩,⟨Z3680,(R Z7784 u116 116),Z3680,Z3680⟩⟩,⟨⟨(R u96 Z1244 96),Z5214,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5716,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2994,(R (R (R Z6787 u13 13) u77 77) u116 116),Z2994,Z2994⟩,Z3882⟩⟩,⟨⟨⟨Z309,Z4912,Z309,Z309⟩,⟨(R u96 Z1548 96),Z5385,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),Z5996,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3235 u55 55),(R Z7280 u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z588,Z4997,Z588,Z588⟩,⟨(R u66 Z1754 66),Z5502,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R u48 Z2456 48),(R (R Z6311 u13 13) u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3519,(R (R Z7459 u13 13) u77 77),Z3519,Z3519⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5102,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1960,Z5633,Z1960,Z1960⟩,⟨(R Z2784 u117 117),Z6573,(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3739⟩,⟨⟨Z1333,Z5240,Z1333,Z1333⟩,⟨Z2162,Z5746,Z2162,Z2162⟩,⟨Z3031,(R (R Z6936 u13 13) u77 77),Z3031,Z3031⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨Z141,Z4778,Z141,Z141⟩,⟨(R u32 Z1414 32),Z5301,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2206,Z5800,Z2206,Z2206⟩,⟨(R Z3100 u116 116),(R (R Z7073 u13 13) u77 77),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z366,Z4935,Z366,Z366⟩,⟨(R u96 Z1600 96),Z5436,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2346 u77 77),Z6076,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3326,Z7369,Z3326,Z3326⟩⟩,⟨⟨(R Z721 u77 77),Z5024,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1824,Z5540,Z1824,Z1824⟩,⟨(R u112 Z2480 112),(R (R Z6348 u13 13) u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3579,(R (R Z7487 u13 13) u77 77),Z3579,Z3579⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5139,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u119 Z2022 119),Z5670,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2924 113),(R Z6632 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3831⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4827,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1457 96),Z5340,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2232,Z5845,Z2232,Z2232⟩,⟨(R Z3153 u117 117),(R (R Z7199 u13 13) u77 77),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z498,Z4959,Z498,Z498⟩,⟨(R u32 Z1638 32),Z5458,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2378 112),(R (R Z6174 u13 13) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3418,(R (R Z7416 u13 13) u77 77),Z3418,Z3418⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5053,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1870 u116 116),Z5590,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6396 u82 82),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3654,(R (R Z7720 u89 89) u116 116),Z3654,Z3654⟩⟩,⟨⟨(R u32 Z1209 32),Z5177,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),Z5700,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2978,(R Z6750 u82 82),Z2978,Z2978⟩,Z3870⟩⟩,⟨⟨⟨Z287,Z4875,Z287,Z287⟩,⟨(R u32 Z1520 32),Z5368,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),(R (R Z5895 u13 13) u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3203,(R Z7246 u89 89),Z3203,Z3203⟩⟩,⟨⟨Z548,Z4982,Z548,Z548⟩,⟨(R u96 Z1656 96),Z5480,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2410 48),(R Z6238 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3463,(R (R Z7445 u13 13) u77 77),Z3463,Z3463⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5082,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1931,Z5615,Z1931,Z1931⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6532 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3703⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5224,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5723,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2998,(R (R Z6792 u13 13) u77 77),Z2998,Z2998⟩,Z3886⟩⟩,⟨⟨⟨Z323,Z4916,Z323,Z323⟩,⟨(R u96 Z1558 96),Z5402,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2301,(R Z6008 u116 116),Z2301,Z2301⟩,⟨(R u119 Z3255 119),(R (R (R Z7293 u13 13) u77 77) u82 82),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z594,Z5003,Z594,Z594⟩,⟨(R Z1759 u97 97),Z5506,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2460 48),(R (R Z6315 u13 13) u77 77),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3525,(R (R Z7463 u13 13) u77 77),Z3525,Z3525⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5115,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1972,Z5641,Z1972,Z1972⟩,⟨(R u119 Z2823 119),(R Z6580 u116 116),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3759⟩,⟨⟨(R (R Z1357 u82 82) u89 89),Z5246,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2170,Z5750,Z2170,Z2170⟩,⟨Z3038,(R (R (R Z6940 u13 13) u77 77) u116 116),Z3038,Z3038⟩,Z4753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24805 ok24805)
