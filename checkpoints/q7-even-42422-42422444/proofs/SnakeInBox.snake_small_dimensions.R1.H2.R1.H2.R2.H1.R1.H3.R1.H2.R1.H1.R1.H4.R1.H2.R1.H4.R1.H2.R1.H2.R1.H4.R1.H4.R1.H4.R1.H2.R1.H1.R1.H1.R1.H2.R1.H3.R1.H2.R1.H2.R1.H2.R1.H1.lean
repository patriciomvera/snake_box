import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s39341 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375377) (lf 9224254819355742208012) (lf 90117)) (node (lf 99517413531813) (lf 1144050657881211000) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172896167502018) (lf 9371927861033094037534) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587351) (lf 1157552656710696968) (lf 17114587351) (lf 17114587351))) (node (node (lf 7379454317793767399558) (lf 3293509) (lf 1107970178647539734) (lf 7379454317793767399558)) (node (lf 11879686309) (lf 6715371531134182948888) (lf 11879686309) (lf 11879686309)) (node (lf 181425459003402) (lf 9298239969427482083368) (lf 181425459003402) (lf 181425459003402)) (node (lf 132506789404841) (lf 127554154201110) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 114908697059469) (lf 3277173) (lf 9224480007033692536858) (lf 114908697059469)) (node (lf 135802505322663) (lf 9371909843336049639448) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 9298239976024551850036) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 17248977012) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10404369013426501148682) (lf 878304192522305566) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341791) (lf 9371909845535072895004) (lf 4228341791) (lf 4228341791)) (node (lf 16711885001) (lf 9371927884122838220872) (lf 16711885001) (lf 16711885001)) (node (lf 138005018534075) (lf 9076491713382424199176) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 4630618117) (lf 3522841) (lf 7748326143371455447054) (lf 4630618117)) (node (lf 127005338443943) (lf 7526983229984559317008) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023109831) (lf 9371729708147047514152) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827033) (lf 1157516373094875148) (lf 1827033) (lf 1827033))) (node (node (lf 42333143932933) (lf 3293515) (lf 16375513110) (lf 42333143932933)) (node (lf 11142112670088899641358) (lf 6641611576436974796824) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 647239) (lf 9372080991117006307372) (lf 647239) (lf 647239)) (node (lf 16980517037) (lf 882794047985975322) (lf 16980517037) (lf 16980517037))) (node (node (lf 14295474323) (lf 3277179) (lf 9002893903664964468772) (lf 14295474323)) (node (lf 8120639513) (lf 7822131141761518780444) (lf 8120639513) (lf 8120639513)) (node (lf 14295916741) (lf 7896134305132256542774) (lf 14295916741) (lf 14295916741)) (node (lf 140204444672215) (lf 1157540566243360838) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 51129237069837) (lf 1080956277062172707) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325167) (lf 7527028273677414498334) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139035) (lf 9298239990318203011150) (lf 138003542139035) (lf 138003542139035)) (node (lf 8523833463) (lf 7748515291257270468616) (lf 8523833463) (lf 8523833463)))) (node (node (node (lf 13355835527) (lf 3211559) (lf 7748380186566983991310) (lf 13355835527)) (node (lf 89462576903014139050622984) (lf 9371900831738748370960) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729796874249) (lf 8855256902879259574312) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990885) (lf 88520215674894) (lf 1990885) (lf 1990885))) (node (node (lf 43432789811215) (lf 3375457) (lf 9002749782979330211866) (lf 43432789811215)) (node (lf 7583703057) (lf 6863008534118911098904) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 9298059828740921819182) (lf 7583965261) (lf 7583965261)) (node (lf 201218144714798) (lf 1157532867380150308) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 954862087519223940) (lf 711647908310794256) (lf 137450094542886) (lf 954862087519223940)) (node (lf 11585104751533025091610) (lf 9150341751067296202780) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65426780905495) (lf 7822320309438543102010) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 1157560360539963508) (lf 2039929) (lf 2039929))) (node (node (lf 34636696870927) (lf 963870381587218467) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564833) (lf 7379517371482252951582) (lf 1564833) (lf 1564833)) (node (lf 6241820749) (lf 9298239996915272777818) (lf 6241820749) (lf 6241820749)) (node (lf 2105599) (lf 6051225687487578062860) (lf 2105599) (lf 2105599)))) (node (node (node (lf 92918464454791) (lf 3424565) (lf 7748524301755060109326) (lf 92918464454791)) (node (lf 8560118009301034123428) (lf 6641539518842936737816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595131529) (lf 9150485872852442087464) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 1157552657113350158) (lf 16577798375) (lf 16577798375))) (node (node (lf 927828394321764486) (lf 3309929) (lf 137449289236506) (lf 927828394321764486)) (node (lf 11363716799950966136868) (lf 8043681219631762702360) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 50033618231379) (lf 9298276001523035996206) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 1157540564095877158) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14564139161) (lf 927825091356811288) (lf 134154512400466) (lf 14564139161)) (node (lf 4094009373) (lf 7600896313666168111132) (lf 4094009373) (lf 4094009373)) (node (lf 5973401685) (lf 9371927876426256826426) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302006923448) (lf 7231763262812585050120) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270367) (lf 963883575726948387) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 7896107270340352737310) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 725156514947497992) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 9076536751577721241612) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 8560235083095773691916) (lf 1106053)) (node (lf 125906229502117) (lf 6198790635077291409424) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 9372080983420424912926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587295) (lf 1157560353292206088) (lf 17114587295) (lf 17114587295))) (node (node (lf 106507) (lf 3227975) (lf 1044925280483049494) (lf 106507)) (node (lf 11611185293) (lf 7600815246673852039192) (lf 11611185293) (lf 11611185293)) (node (lf 12249052440094493409292) (lf 9372080988917983051816) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803273) (lf 141303753916438) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114910844559497) (lf 3277175) (lf 7748380198661611896868) (lf 114910844559497)) (node (lf 135252279746726) (lf 9372026936926361485336) (lf 135252279746726) (lf 135252279746726)) (node (lf 64327135158341) (lf 9372080995515052818484) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511255) (lf 17249026170) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102814874558611) (lf 963857187447529502) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341879) (lf 9371927859933582409756) (lf 8523341879) (lf 8523341879)) (node (lf 51133398278171) (lf 9372062992111659581512) (lf 51133398278171) (lf 51133398278171)) (node (lf 1135045111048782010) (lf 7305649318299359805448) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 11074084997) (lf 3375389) (lf 9224065669270903930894) (lf 11074084997)) (node (lf 100617059360903) (lf 7379454313390888255504) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466157489772093634) (lf 7600869298665473605672) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1810649) (lf 17248124940) (lf 1810649) (lf 1810649))) (node (node (lf 95118293082253) (lf 3490125) (lf 945863679390810134) (lf 95118293082253)) (node (lf 11745419407) (lf 7527055291976643887128) (lf 11745419407) (lf 11745419407)) (node (lf 6375989263) (lf 7896026214343152943150) (lf 6375989263) (lf 6375989263)) (node (lf 15369609389) (lf 1157552657918656538) (lf 15369609389) (lf 15369609389))) (node (node (lf 14295474329) (lf 3416479) (lf 9076689887159191650340) (lf 14295474329)) (node (lf 16711622839) (lf 9150296715071022415900) (lf 16711622839) (lf 16711622839)) (node (lf 14832804037) (lf 9371900852629469298742) (lf 14832804037) (lf 14832804037)) (node (lf 136905775308983) (lf 1157560357452955718) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10478164998020239958028) (lf 927836086473162787) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516153) (lf 8043537107742221467678) (lf 516153) (lf 516153)) (node (lf 138003407855771) (lf 9371909876321398472788) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578889951) (lf 5682236762817187397644) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 13745036271621) (lf 3326247) (lf 107761669537806) (lf 13745036271621)) (node (lf 101716168335525) (lf 5829873772398985314328) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 7600896320263237877800) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990851) (lf 738678859104550926) (lf 1990851) (lf 1990851))) (node (node (lf 9961593097067841052682) (lf 3490145) (lf 7231871359099246788634) (lf 9961593097067841052682)) (node (lf 16174686383) (lf 7896026202248525037592) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 8855364992568851546158) (lf 7583965201) (lf 7583965201)) (node (lf 16175145137) (lf 1157552658589745188) (lf 16175145137) (lf 16175145137))) (node (node (lf 47832447000599) (lf 927820693310300176) (lf 108864805060676) (lf 47832447000599)) (node (lf 16845889723) (lf 8043555121041219354652) (lf 16845889723) (lf 16845889723)) (node (lf 135804250415303) (lf 9150485882748046737466) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950943320) (lf 5239505895649074839560) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 52228882882575) (lf 1116992771199516707) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548449) (lf 7379535385880762466334) (lf 1548449) (lf 1548449)) (node (lf 6241755165) (lf 9372081016405773746266) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 7305604284502109274124) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261111943) (lf 3350935) (lf 8560235084195285319694) (lf 110512261111943)) (node (lf 8560118009301034107016) (lf 7526983234382605828120) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7969930299079227113608) (lf 9298077839840896450600) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 88521021014038) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3244399) (lf 9076680874462378754074) (lf 1187857)) (node (lf 16443154597) (lf 9371846792941266337816) (lf 16443154597) (lf 16443154597)) (node (lf 185823505596499) (lf 8855256909476329340980) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641320629) (lf 1157560355305472038) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 17044376608779) (lf 1116976278524944408) (lf 135255500439656) (lf 17044376608779)) (node (lf 12685107373) (lf 9150422815860589019164) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 9298276008120105762874) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979451) (lf 693629111150755848) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319071) (lf 1144027563506122787) (lf 1319071) (lf 1319071)) (node (lf 46734412128261) (lf 9371846796239801221150) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376087583) (lf 141296371154952) (lf 6376087583) (lf 6376087583)) (node (lf 3547567) (lf 107761535320076) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 1044913185855029262) (lf 1597575)) (node (lf 1026919682631049348) (lf 6715317483540607893520) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 179225630408775) (lf 9297933724652820332584) (lf 179225630408775) (lf 179225630408775)) (node (lf 761937) (lf 88520081457164) (lf 761937) (lf 761937))) (node (node (lf 1155085) (lf 3408201) (lf 891803990382395414) (lf 1155085)) (node (lf 1417357) (lf 8855193843688383250456) (lf 1417357) (lf 1417357)) (node (lf 14832738501) (lf 7896107278036934131756) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052579048063176) (lf 738675009941438490) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7674638256168252833928) (lf 3424633) (lf 108862657576996) (lf 7674638256168252833928)) (node (lf 3825655861) (lf 6346391615862070296604) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262711230546) (lf 9371783759039157452854) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1684415537923154006) (lf 945863684692525124) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 120409073901723) (lf 1116979577059827742) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 9372062967922403770396) (lf 12819325111) (lf 12819325111)) (node (lf 67626341195803) (lf 9371900864724097204300) (lf 67626341195803) (lf 67626341195803)) (node (lf 14020102025499227619388) (lf 107761266884616) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 13221601413) (lf 3490077) (lf 7305649321597894688782) (lf 13221601413)) (node (lf 1035923583082487942) (lf 9371765723749927010320) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489704943750) (lf 9150395800859894513704) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1777873) (lf 945844441829752844) (lf 1777873) (lf 1777873))) (node (node (lf 774704907479523460) (lf 3277139) (lf 1108000964973576214) (lf 774704907479523460)) (node (lf 3288719405) (lf 8043564126041450856472) (lf 3288719405) (lf 3288719405)) (node (lf 999913480378695822) (lf 8043618181331607306286) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 131956697825452) (lf 747687708901818404) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 12147990661) (lf 3539325) (lf 9076843009546522525732) (lf 12147990661)) (node (lf 12416524441) (lf 6420223628153316507676) (lf 12416524441) (lf 12416524441)) (node (lf 48934106587159) (lf 9150566945342316298294) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310192311) (lf 1157559258746617938) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 103914386186381) (lf 927837185984806947) (lf 103914386186381) (lf 103914386186381)) (node (lf 499745) (lf 8043555122140730982430) (lf 499745) (lf 499745)) (node (lf 1126021967399051418) (lf 9372081013107238862932) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 9445881521099733975230) (lf 7305550241306580729868) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 22541666230281) (lf 3522857) (lf 134149948997646) (lf 22541666230281)) (node (lf 101716168335497) (lf 6862891440528599253016) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035271) (lf 8855274917277769089064) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 9530515470) (lf 15638241477) (lf 15638241477))) (node (node (lf 96216999387271) (lf 3195235) (lf 9076545766473557393434) (lf 96216999387271)) (node (lf 11879653521) (lf 9371765728147973521432) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 8855401021365870575662) (lf 14027448465) (lf 14027448465)) (node (lf 16443662547) (lf 1157560355171254308) (lf 16443662547) (lf 16443662547))) (node (node (lf 1252047979033067543) (lf 878288798956634136) (lf 135253084520516) (lf 1252047979033067543)) (node (lf 1548349) (lf 8043591149838238384156) (lf 1548349) (lf 1548349)) (node (lf 135804653068487) (lf 8043708259921224646714) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955257345633878072) (lf 6124949611188743929864) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 122606218076303) (lf 963872580610506787) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105529) (lf 8043618172535514284062) (lf 2105529) (lf 2105529)) (node (lf 16980353243) (lf 9372081032898448162936) (lf 16980353243) (lf 16980353243)) (node (lf 3227907) (lf 9076491715581447454732) (lf 3227907) (lf 3227907)))) (node (node (node (lf 92919001391241) (lf 3473729) (lf 738675003700232214) (lf 92919001391241)) (node (lf 1523884) (lf 8043492068447412797464) (lf 1523884) (lf 1523884)) (node (lf 8560262142083443753096) (lf 9371873823335123632168) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 91270269943830) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44531361882121) (lf 3375473) (lf 9076689881661633511450) (lf 44531361882121)) (node (lf 65424767508519) (lf 8043708241229526974488) (lf 65424767508519) (lf 65424767508519)) (node (lf 133605361377491) (lf 7896107282434980642868) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028053) (lf 13288874054) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50031738724379) (lf 878304192388087836) (lf 137455463252086) (lf 50031738724379)) (node (lf 12685058205) (lf 8043681221830785957916) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 9150512912042392404040) (lf 8120901657) (lf 8120901657)) (node (lf 1702429936701104186) (lf 1125974681820774408) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 303139) (lf 1135024762163740707) (lf 303139) (lf 303139)) (node (lf 1459212463588810756) (lf 8855364983772758523934) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523604047) (lf 1157516372826439688) (lf 8523604047) (lf 8523604047)) (node (lf 3326217) (lf 134149814779916) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 872488965) (lf 3408153) (lf 6125012664882062114830) (lf 872488965)) (node (lf 1324087979945549858) (lf 6198817656675055681552) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 127007486189767) (lf 7600842277067709333544) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056849) (lf 738678858970333196) (lf 1056849) (lf 1056849))) (node (node (lf 42332338626565) (lf 3162443) (lf 13153894422) (lf 42332338626565)) (node (lf 12684992653) (lf 6420241640352802766872) (lf 12684992653) (lf 12684992653)) (node (lf 990906280989720716) (lf 9298239971626505338924) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9150666052579047833768) (lf 10335035418) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10537345171) (lf 3539321) (lf 135250937036836) (lf 10537345171)) (node (lf 3825639449) (lf 6862900449926877265948) (lf 3825639449) (lf 3825639449)) (node (lf 14564368595) (lf 8855337975369133785142) (lf 14564368595) (lf 14564368595)) (node (lf 140204444672243) (lf 1157560357318737988) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 981886983818403986) (lf 837761893560287267) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819292335) (lf 6641584558137745408030) (lf 12819292335) (lf 12819292335)) (node (lf 8255135771) (lf 8855401038958056620110) (lf 8255135771) (lf 8255135771)) (node (lf 16980599029) (lf 134149546344456) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 9076536752677232869390) (lf 9597689991)) (node (lf 22542605918217) (lf 9371846788543219826704) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 7600878305864728363048) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712289) (lf 1157559254048997388) (lf 1712289) (lf 1712289))) (node (node (lf 918828892453707908) (lf 3424597) (lf 7231862351899992031258) (lf 918828892453707908)) (node (lf 3288702993) (lf 6715425574329711493144) (lf 3288702993) (lf 3288702993)) (node (lf 122059683840142) (lf 7896107279136445759534) (lf 122059683840142) (lf 122059683840142)) (node (lf 8523751471) (lf 11006910500) (lf 8523751471) (lf 8523751471))) (node (node (lf 810733705035399300) (lf 3539327) (lf 115459861659686) (lf 810733705035399300)) (node (lf 1531963) (lf 7379454319987958022172) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 9298239977124063477814) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957968232630) (lf 1157562557281550418) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1302559) (lf 981891933230809140) (lf 1302559) (lf 1302559)) (node (lf 96718788214909369626001440) (lf 8043564129339985739806) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869909) (lf 9372026971011221946454) (lf 6241869909) (lf 6241869909)) (node (lf 1056895) (lf 747674506507763724) (lf 1056895) (lf 1056895)))) (node (node (node (lf 9740061028098951421956) (lf 3506477) (lf 7748515294555805351950) (lf 9740061028098951421956)) (node (lf 128105521160357) (lf 8043483061248158040088) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 7600959370658021179432) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876133) (lf 891801246435426318) (lf 1876133) (lf 1876133))) (node (node (lf 96217938911367) (lf 3342691) (lf 115459056353306) (lf 96217938911367)) (node (lf 64325255864357) (lf 8043618169236979400728) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948553) (lf 9150566940944269787182) (lf 16174948553) (lf 16174948553)) (node (lf 1126035163149394130) (lf 17248337958) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 10330573028833030774806) (lf 878300893584719896) (lf 134153707094086) (lf 10330573028833030774806)) (node (lf 8389107771) (lf 8043600157037493141532) (lf 8389107771) (lf 8389107771)) (node (lf 1108004270019068102) (lf 9371909862027747311674) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905775325369) (lf 5682236760618164142088) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 999903581619609754) (lf 1144024264971190307) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 9445588753034933305504) (lf 9371783745845017919518) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832803997) (lf 141302814277665) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 7305649320498383061004) (lf 3293443) (lf 3293443)))) (node (node (node (lf 6198790635083801870468) (lf 3178821) (lf 891797393312530454) (lf 6198790635083801870468)) (node (lf 1351112876781576228) (lf 9371657641756916432920) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 6107553803) (lf 9150548923247225389096) (lf 6107553803) (lf 6107553803)) (node (lf 1621361844068098120) (lf 107762944606230) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 82209907429036952849072136) (lf 3482023) (lf 9003056027753991962650) (lf 82209907429036952849072136)) (node (lf 65425170161687) (lf 7896161310237346398232) (lf 65425170161687) (lf 65425170161687)) (node (lf 8043744303020015894674) (lf 9371864822732938641460) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664330421) (lf 14093918290) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50031738707979) (lf 981891931620196380) (lf 9224317900536851087428) (lf 50031738707979)) (node (lf 16980091037) (lf 8043708243428550230044) (lf 16980091037) (lf 16980091037)) (node (lf 14564384921) (lf 8855401035659521736776) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140411) (lf 7231817306008113594376) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10773132750418941878306) (lf 1117024657037197347) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 112713432342661) (lf 8043744273325080887326) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070927) (lf 1157533965012746248) (lf 14967070927) (lf 14967070927)) (node (lf 3162383) (lf 7748515293456293724172) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 286725) (lf 3408145) (lf 7748524300655548481548) (lf 286725)) (node (lf 95119098552453) (lf 1144052852273938467) (lf 95119098552453) (lf 95119098552453)) (node (lf 7822338331541218279556) (lf 9372026940224896368670) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038111) (lf 1098966828892192776) (lf 14967038111) (lf 14967038111))) (node (node (lf 7379454317793767399556) (lf 3342661) (lf 747687700647411734) (lf 7379454317793767399556)) (node (lf 11879686285) (lf 6862945483724127797272) (lf 11879686285) (lf 11879686285)) (node (lf 181425459019786) (lf 9372026945722454507560) (lf 181425459019786) (lf 181425459019786)) (node (lf 128108608430249) (lf 141302814277654) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 97316511015049) (lf 3162487) (lf 91270471270436) (lf 97316511015049)) (node (lf 104465954168998) (lf 8855419023669752184856) (lf 104465954168998) (lf 104465954168998)) (node (lf 48933972369477) (lf 9372026952319524274228) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298262528114529304756) (lf 16510099574) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 87421711769747) (lf 900827138461597726) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341883) (lf 8855419025868775440412) (lf 8523341883) (lf 8523341883)) (node (lf 14564270233) (lf 9298239987019668127816) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663513306) (lf 6125057697579801018376) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 4630814725) (lf 3195163) (lf 8559982882616152113166) (lf 4630814725)) (node (lf 100616656707719) (lf 7895918111459421437968) (lf 100616656707719) (lf 100616656707719)) (node (lf 118211393151111) (lf 6715425583125804515368) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827025) (lf 9395511308) (lf 1827025) (lf 1827025))) (node (node (lf 42334217805837) (lf 3342667) (lf 16509747222) (lf 42334217805837)) (node (lf 11879702695) (lf 6715398552731947221016) (lf 11879702695) (lf 11879702695)) (node (lf 5302181903) (lf 7379508373079091216430) (lf 5302181903) (lf 5302181903)) (node (lf 16174915757) (lf 1157532866709061658) (lf 16174915757) (lf 16174915757))) (node (node (lf 14295670931) (lf 3309947) (lf 9076680879959936892964) (lf 14295670931)) (node (lf 12416639157) (lf 7895918118056491204636) (lf 12416639157) (lf 12416639157)) (node (lf 16443416787) (lf 8855364996966898057270) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672183) (lf 1157552660871446598) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10478020867438799962124) (lf 1116985074618007587) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 17114325151) (lf 7600815249972386922526) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356819) (lf 9372026966613175435342) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243728991) (lf 9224254817156718952456) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 13356032135) (lf 3227943) (lf 8560036925811680657422) (lf 13356032135)) (node (lf 89464347826477860678582280) (lf 9372026932528314974224) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485877828) (lf 9150404808059149271080) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876163) (lf 141296773808142) (lf 1876163) (lf 1876163))) (node (node (lf 43433863553039) (lf 3408225) (lf 9076536759274302636058) (lf 43433863553039)) (node (lf 11879702701) (lf 7379517368183718068248) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 9371846805035894243374) (lf 5436448785) (lf 5436448785)) (node (lf 201219084238894) (lf 891802896977936420) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 954862087519273092) (lf 774698303698001936) (lf 7305793449980110340134) (lf 954862087519273092)) (node (lf 12685107355) (lf 9297915703657241051164) (lf 12685107355) (lf 12685107355)) (node (lf 103367511432038939215052822) (lf 7896107285733515526202) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393833) (lf 1157562559563251828) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 52228882915343) (lf 963877534855512118) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105535) (lf 7600878300367170224158) (lf 2105535) (lf 2105535)) (node (lf 8389369941) (lf 9372026973210245202010) (lf 8389369941) (lf 8389369941)) (node (lf 2105597) (lf 6125012663782550487052) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110510650499207) (lf 3424567) (lf 8560181040999756775438) (lf 110510650499207)) (node (lf 8560081976655523119240) (lf 6715326495137909162008) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035209) (lf 9298059825442386935848) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 1157559254183215118) (lf 15638257863) (lf 15638257863))) (node (node (lf 927837190414786694) (lf 3342697) (lf 7305793443383040573466) (lf 927837190414786694)) (node (lf 12416622757) (lf 8855337958876459368472) (lf 12416622757) (lf 12416622757)) (node (lf 1522266157846528083) (lf 9372062977818008420398) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727329169461) (lf 1044926383820439590) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119309428007049) (lf 927848735823216664) (lf 135254024044626) (lf 119309428007049)) (node (lf 8389107757) (lf 7822257242551085383708) (lf 8389107757) (lf 8389107757)) (node (lf 5973401673) (lf 9150666026733141884986) (lf 5973401673) (lf 5973401673)) (node (lf 9445854496202495295672) (lf 7305550239107557474312) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270365) (lf 981897974504865827) (lf 270365) (lf 270365)) (node (lf 46734412161093) (lf 8043681222930297585694) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087639) (lf 1157502079175065608) (lf 6376087639) (lf 6376087639)) (node (lf 3449251) (lf 9224110704167666089996) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 738668406630432782) (lf 1204357)) (node (lf 810742502202318980) (lf 6715299469142098378768) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1630279) (lf 7379472340983537303592) (lf 1630279) (lf 1630279)) (node (lf 778333) (lf 1125988426656464904) (lf 778333) (lf 778333))) (node (node (lf 1812062219) (lf 3260743) (lf 1107975676205760534) (lf 1812062219)) (node (lf 1417381) (lf 7822176175558769311768) (lf 1417381) (lf 1417381)) (node (lf 14027432133) (lf 7379535393577343860780) (lf 14027432133) (lf 14027432133)) (node (lf 136905372803241) (lf 137449758998550) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 6493974569610265067656) (lf 3309943) (lf 8560036937906308562980) (lf 6493974569610265067656)) (node (lf 1107989974287311014) (lf 9372062965723380514840) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327403610181) (lf 7379535399074901999670) (lf 64327403610181) (lf 64327403610181)) (node (lf 69827109511223) (lf 891820483057057825) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120407060603027) (lf 981871586225446942) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228243487) (lf 9298239962830412316700) (lf 4228243487) (lf 4228243487)) (node (lf 67626206978075) (lf 9372081006510169096264) (lf 67626206978075) (lf 67626206978075)) (node (lf 1144052310303523002) (lf 9076536749378697986056) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 13221568645) (lf 3391773) (lf 6125057700878335901710) (lf 13221568645)) (node (lf 127005875364007) (lf 7895963147455695224848) (lf 127005875364007) (lf 127005875364007)) (node (lf 7896134315035445444742) (lf 7822230227550390878248) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810641) (lf 882794047046451212) (lf 1810641) (lf 1810641))) (node (node (lf 112710479126669) (lf 3162451) (lf 1107993268392067094) (lf 112710479126669)) (node (lf 12819226767) (lf 7600842268271616311320) (lf 12819226767) (lf 12819226767)) (node (lf 114912858267791) (lf 9150404811357684154414) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980222125) (lf 1157559254988521498) (lf 16980222125) (lf 16980222125))) (node (node (lf 12147957893) (lf 3441021) (lf 9224263839749136498724) (lf 12147957893)) (node (lf 12416622761) (lf 9297870667660967264284) (lf 12416622761) (lf 12416622761)) (node (lf 16443416773) (lf 8855401025763917086774) (lf 16443416773) (lf 16443416773)) (node (lf 135805995245751) (lf 1126008769299300422) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10537361549) (lf 963864884028997667) (lf 10537361549) (lf 10537361549)) (node (lf 516145) (lf 9150341752166807830558) (lf 516145) (lf 516145)) (node (lf 1126021967399051474) (lf 9371927890719907987540) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204578889919) (lf 6051171644292049518604) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 22541129293829) (lf 3424553) (lf 108861181181966) (lf 22541129293829)) (node (lf 92919941079177) (lf 6198808653873847435288) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125765) (lf 7822257249148155150376) (lf 119310502125765) (lf 119310502125765)) (node (lf 133056343867586) (lf 1157515273717448718) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 9961593105863934074890) (lf 3514795) (lf 7305658335394219212826) (lf 9961593105863934074890)) (node (lf 11879686313) (lf 8043600154838469885976) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 9150512897748741242926) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011328954544) (lf 1098968479837356068) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 47832447049751) (lf 963849490866135056) (lf 115461874925636) (lf 47832447049751)) (node (lf 138001528610971) (lf 9297933718055750565916) (lf 138001528610971) (lf 138001528610971)) (node (lf 122609976631495) (lf 9298059835337991585850) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950943288) (lf 630578716099051528) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86441664369572614550798350) (lf 1144014369366392867) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105533) (lf 7527109338470707314718) (lf 2105533) (lf 2105533)) (node (lf 8389369885) (lf 9298276037806919712880) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 7748326142271943819276) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92918464454789) (lf 3375425) (lf 9224317870850037137422) (lf 92918464454789)) (node (lf 12550791341) (lf 7600770210677578252312) (lf 12550791341) (lf 12550791341)) (node (lf 8560226109437932765320) (lf 7822347321140702724136) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 141297579147286) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 3260783) (lf 7748524308352129875994) (lf 9346855575561)) (node (lf 1098981675520925860) (lf 7600977376260437671960) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 120410953392339) (lf 9371765743541136310324) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576213) (lf 1157562554328760358) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 32437673631771) (lf 1143997876691820568) (lf 137454523727976) (lf 32437673631771)) (node (lf 12685107357) (lf 9297996768450533867548) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 9372062984415078187066) (lf 5973385241) (lf 5973385241)) (node (lf 68727731871803) (lf 738665108095549448) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319069) (lf 981902379597906006) (lf 1319069) (lf 1319069)) (node (lf 1459212463857270853) (lf 8043699237328807100446) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054863) (lf 738678858701897736) (lf 6376054863) (lf 6376054863)) (node (lf 3383707) (lf 108861046964236) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597587) (lf 3293463) (lf 1107963581577740302) (lf 1597587)) (node (lf 1368103) (lf 6862891436130552741904) (lf 1368103) (lf 1368103)) (node (lf 179226167279687) (lf 6641611585233067819048) (lf 179226167279687) (lf 179226167279687)) (node (lf 1056861) (lf 141296639590412) (lf 1056861) (lf 1056861))) (node (node (lf 15944059559947) (lf 3424585) (lf 945847186716147734) (lf 15944059559947)) (node (lf 11879686285) (lf 9150341748868272947224) (lf 11879686285) (lf 11879686285)) (node (lf 121509793800333) (lf 9150485875051465343020) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052579048063144) (lf 1157515274522755098) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1269907) (lf 3449251) (lf 115459727441956) (lf 1269907)) (node (lf 3825655833) (lf 6420178592157042720796) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262509879364) (lf 7822320307239519846454) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1684415537923153974) (lf 1044942876494856260) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 837756402579759250) (lf 1134993975837745182) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325103) (lf 9372080982320913285148) (lf 12819325103) (lf 12819325103)) (node (lf 8255135827) (lf 9372026965513663807564) (lf 8255135827) (lf 8255135827)) (node (lf 114852675792889672658288700) (lf 108860778528776) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1351813) (lf 3359007) (lf 7748371179367729233934) (lf 1351813)) (node (lf 1035927981128999046) (lf 8043618164838932889616) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1646665) (lf 9297969753449839362088) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 1157540562351046668) (lf 2105561) (lf 2105561))) (node (node (lf 918820095555379332) (lf 3293523) (lf 1126035154961088534) (lf 918820095555379332)) (node (lf 3288719377) (lf 9150368770466037219352) (lf 3288719377) (lf 3288719377)) (node (lf 114363102445710) (lf 7527172397661583638574) (lf 114363102445710) (lf 114363102445710)) (node (lf 138554572898476) (lf 1157516374705487908) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 14295474309) (lf 3359103) (lf 9224471005331995918372) (lf 14295474309)) (node (lf 16711622825) (lf 6641584557038233780252) (lf 16711622825) (lf 16711622825)) (node (lf 65427317907539) (lf 9298140897932261146678) (lf 65427317907539) (lf 65427317907539)) (node (lf 135805189939383) (lf 1108000967859552338) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12684861581) (lf 963865983540641827) (lf 12684861581) (lf 12684861581)) (node (lf 1056829) (lf 6862972508620426952734) (lf 1056829) (lf 1056829)) (node (lf 1126020867820241050) (lf 9298140915524447191126) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1153061709118423230) (lf 7748272099076415275020) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 40133852274697) (lf 3391789) (lf 135249460641806) (lf 40133852274697)) (node (lf 128105521160359) (lf 7379400274593406222360) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906183) (lf 9150422822457658785832) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241445) (lf 17248141326) (lf 15638241445) (lf 15638241445))) (node (node (lf 113809185431687) (lf 3228003) (lf 9224119719063502241818) (lf 113809185431687)) (node (lf 16174686377) (lf 7379535382582227583000) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 9150548926545760272430) (lf 14027432137) (lf 14027432137)) (node (lf 16846348531) (lf 1125990077601628196) (lf 16846348531) (lf 16846348531))) (node (node (lf 1252047979033116695) (lf 878294296514854936) (lf 137452107808836) (lf 1252047979033116695)) (node (lf 4094124085) (lf 6863008536317934354460) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061571270) (lf 8043735281518988918842) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554793) (lf 76974940848136) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 122608365592731) (lf 981891933633462330) (lf 122608365592731) (lf 122608365592731)) (node (lf 1450145) (lf 8855274911780210950174) (lf 1450145) (lf 1450145)) (node (lf 14832853149) (lf 88520082333708) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 6125057699778824273932) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110511187435657) (lf 3506497) (lf 747682203089190934) (lf 110511187435657)) (node (lf 1523886) (lf 8855148807692109463576) (lf 1523886) (lf 1523886)) (node (lf 6107553869) (lf 7896161319033439420456) (lf 6107553869) (lf 6107553869)) (node (lf 66528037642281) (lf 141298384551958) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82208726765350394861289480) (lf 3408241) (lf 9224263834251578359834) (lf 82208726765350394861289480)) (node (lf 65424767508503) (lf 9150512885654113337368) (lf 65424767508503) (lf 65424767508503)) (node (lf 120410953375891) (lf 8043681235024925491252) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028021) (lf 17248600134) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 32437673615371) (lf 900827138327379996) (lf 7748524331441874059332) (lf 32437673615371)) (node (lf 16980091061) (lf 9150485866255372320796) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 9371873840927309676616) (lf 14564384981) (lf 14564384981)) (node (lf 1702428837122097210) (lf 6051225685288554807304) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 319523) (lf 1144031961552699427) (lf 319523) (lf 319523)) (node (lf 1459212463857246212) (lf 9150512888952648220702) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6375989279) (lf 10805641224) (lf 6375989279) (lf 6375989279)) (node (lf 3178765) (lf 135249326424076) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 2483101701) (lf 3424537) (lf 84671925010446) (lf 2483101701)) (node (lf 1324087980348203042) (lf 6715326490739862650896) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 113812943986823) (lf 7895990182247599030312) (lf 113812943986823) (lf 113812943986823)) (node (lf 663585) (lf 738667313360044044) (lf 663585) (lf 663585))) (node (node (lf 24740957921293) (lf 3195211) (lf 13288128534) (lf 24740957921293)) (node (lf 1433647) (lf 7379472332187444281368) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 9372026947921477763116) (lf 1695823) (lf 1695823)) (node (lf 9150666052578913616040) (lf 10805788698) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12147957907) (lf 3187075) (lf 137449960325156) (lf 12147957907)) (node (lf 8120639541) (lf 7379409283991684235292) (lf 8120639541) (lf 8120639541)) (node (lf 121510330785989) (lf 9150485880549023481910) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775538391) (lf 1126007669787672644) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 981886983952621714) (lf 927833887449874467) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819292319) (lf 6715371534432717832222) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357961242) (lf 9150548944137946316878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549821) (lf 135249057988616) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 9224110705267177717774) (lf 11208302727)) (node (lf 57727112241189) (lf 8855364976076177129488) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 7822239234749645635624) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445732885817342951584) (lf 1107974028415385612) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7527046286980976582788) (lf 3359063) (lf 7305649328194964455450) (lf 7527046286980976582788)) (node (lf 7583703085) (lf 7379508360984463310872) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 8043681231726390607918) (lf 5436465229) (lf 5436465229)) (node (lf 7583948847) (lf 17248321572) (lf 7583948847) (lf 7583948847))) (node (node (lf 954848893111255172) (lf 107212987195422) (lf 127554489745446) (lf 954848893111255172)) (node (lf 67624059232283) (lf 7600815248872875294748) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426781003799) (lf 9372026953419035902006) (lf 65426781003799) (lf 65426781003799)) (node (lf 9150697582724241866934) (lf 1157559260223012968) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 17044242358287) (lf 900819985864507427) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564861) (lf 7379508364282998194206) (lf 1564861) (lf 1564861)) (node (lf 6241869901) (lf 9372062999808240975958) (lf 6241869901) (lf 6241869901)) (node (lf 1056893) (lf 9395421196) (lf 1056893) (lf 1056893)))) (node (node (node (lf 9740205152083120300036) (lf 3522861) (lf 8560172033800502018062) (lf 9740205152083120300036)) (node (lf 128104447385737) (lf 6198817661073102192664) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 7822320299542938452008) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 1157533965415399438) (lf 16443547845) (lf 16443547845))) (node (node (lf 113810124955783) (lf 3178857) (lf 127553684439066) (lf 113810124955783)) (node (lf 64325524299813) (lf 7600959361861928157208) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027399313) (lf 9150666020136072118318) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 882796797234806822) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107210760) (lf 878301993096364056) (lf 135253218738246) (lf 84628054252200188107210760)) (node (lf 4094074925) (lf 9371765730346996776988) (lf 4094074925) (lf 4094074925)) (node (lf 1108007568621101254) (lf 8855419042361449857082) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136905641238745) (lf 6051171642093026263048) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8191210140627843104910) (lf 1144024269602144328) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1614019) (lf 7527172388865490616350) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 141303619682337) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 7748371178268217606156) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7379382255801213173892) (lf 3195205) (lf 945840589646282774) (lf 7379382255801213173892)) (node (lf 1351112876781576204) (lf 6346436649659320827928) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 181425459019852) (lf 9150566937645734903848) (lf 181425459019852) (lf 181425459019852)) (node (lf 1621357445551554600) (lf 141300532297750) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 82209907429036952849055752) (lf 3506545) (lf 9076843004048964386842) (lf 82209907429036952849055752)) (node (lf 65424633159703) (lf 9371900836136794882072) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 9371873829932193398836) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 17248698450) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10404224882845128286218) (lf 756691601501478942) (lf 8560235114981610897478) (lf 10404224882845128286218)) (node (lf 1564735) (lf 8043735265026314502172) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 9150548940839411433544) (lf 14564368585) (lf 14564368585)) (node (lf 139105067229371) (lf 7305604282303086018568) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 10773096719422698307588) (lf 1144046255204073507) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 125908377215173) (lf 8855419026968287068190) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587355) (lf 945844441561317384) (lf 17114587355) (lf 17114587355)) (node (lf 3211535) (lf 8560172032700990390284) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 286731) (lf 3440913) (lf 8560181039900245147660) (lf 286731)) (node (lf 125905692598437) (lf 1144052856904466556) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 9298275992726942973982) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587343) (lf 1157559253780561928) (lf 17114587343) (lf 17114587343))) (node (node (lf 1006739467) (lf 3162439) (lf 11006148630) (lf 1006739467)) (node (lf 1450157) (lf 7379454317788934766616) (lf 1450157) (lf 1450157)) (node (lf 1679437) (lf 9298275998224501112872) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 141303619682326) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 97316510998665) (lf 3211639) (lf 7231871364596804927524) (lf 97316510998665)) (node (lf 1107989974287311014) (lf 9150566928849641881624) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 51132995625029) (lf 9298276004821570879540) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040562678857908) (lf 17248993398) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 102815008792731) (lf 918821190502735902) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309039) (lf 9150566931048665137180) (lf 4228309039) (lf 4228309039)) (node (lf 16711884953) (lf 9372026963314640552008) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663513274) (lf 90169080578056) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 9463472261) (lf 3244315) (lf 9002704740385986658318) (lf 9463472261)) (node (lf 127005875314855) (lf 8043492064049366286352) (lf 127005875314855) (lf 127005875314855)) (node (lf 127007486173319) (lf 7379508369780556333096) (lf 127007486173319) (lf 127007486173319)) (node (lf 2105567) (lf 10805673996) (lf 2105567) (lf 2105567))) (node (node (lf 81000833945388945089052676) (lf 3391821) (lf 16778215446) (lf 81000833945388945089052676)) (node (lf 11879702671) (lf 6862972505321892069400) (lf 11879702671) (lf 11879702671)) (node (lf 647183) (lf 7600878309163263246382) (lf 647183) (lf 647183)) (node (lf 16980418765) (lf 891801247240732698) (lf 16980418765) (lf 16980418765))) (node (node (lf 10537345157) (lf 3375485) (lf 9224254832549881741348) (lf 10537345157)) (node (lf 12416639145) (lf 8043492070646436053020) (lf 12416639145) (lf 12416639145)) (node (lf 14564368581) (lf 9150512902146787754038) (lf 14564368581) (lf 14564368581)) (node (lf 136905775440087) (lf 1157559257941311558) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10478164982626875817996) (lf 1144006672784883747) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9371806279240076607646) (lf 7822176178857304195102) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245066907) (lf 9372062995410194464846) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800671) (lf 7748524298456525225992) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 891803995215036551) (lf 3260711) (lf 9002758783581515202574) (lf 891803995215036551)) (node (lf 89464347826477860678565896) (lf 9372062961325334003728) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485877768) (lf 9371765736944066543656) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990887) (lf 725164211931660302) (lf 1990887) (lf 1990887))) (node (node (lf 43433863667727) (lf 3440993) (lf 9224110711864247484442) (lf 43433863667727)) (node (lf 11879702697) (lf 7600878297068635340824) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 7896134300734210031662) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 945846092506480676) (lf 1974385) (lf 1974385))) (node (node (lf 30238650343447) (lf 819734300642795536) (lf 9002902911963730853926) (lf 30238650343447)) (node (lf 16845873339) (lf 6862963500321660567580) (lf 16845873339) (lf 16845873339)) (node (lf 119311441748167) (lf 8043681238323460374586) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393817) (lf 1126035157578367094) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 52231030431771) (lf 981891933365026870) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548473) (lf 8043600158137004769310) (lf 1548473) (lf 1548473)) (node (lf 6241820701) (lf 9298276025712291807322) (lf 6241820701) (lf 6241820701)) (node (lf 2105593) (lf 84671790792716) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92919001325703) (lf 3359035) (lf 9002902898769591320590) (lf 92919001325703)) (node (lf 8560118005452542083208) (lf 6862900447727854010392) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906121) (lf 9371846801737359360040) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 1157560353694859278) (lf 15638257831) (lf 15638257831))) (node (node (lf 927837191354318991) (lf 3162479) (lf 7748515301152875118618) (lf 927837191354318991)) (node (lf 16443187381) (lf 9150485864056349065240) (lf 16443187381) (lf 16443187381)) (node (lf 185823237144659) (lf 9372080992216517935150) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675407239156768852) (lf 1157552658723962918) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 972878685320454280) (lf 963853888912646168) (lf 137453047332946) (lf 972878685320454280)) (node (lf 8389107741) (lf 8043618171436002656284) (lf 8389107741) (lf 8389107741)) (node (lf 8120901719) (lf 9298239979323086733370) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 7748272096877392019464) (lf 2056315) (lf 2056315))) (node (node (lf 270361) (lf 1080977167783411747) (lf 270361) (lf 270361)) (node (lf 42336097181701) (lf 9150485867354883948574) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376087631) (lf 1157503178686709768) (lf 6376087631) (lf 6376087631)) (node (lf 3482023) (lf 91268860657676) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3211543) (lf 747675606019391502) (lf 1597573)) (node (lf 1026915284316102788) (lf 7895891089861657165840) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1468220762757857351) (lf 7600833269868454576168) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778329) (lf 725157614727577612) (lf 778329) (lf 778329))) (node (node (lf 122891) (lf 3293511) (lf 11140382742) (lf 122891)) (node (lf 12684992653) (lf 7895963151853741735960) (lf 12684992653) (lf 12684992653)) (node (lf 114912724033677) (lf 8043618180232095678508) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789159081) (lf 141304022384662) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7674638256168252850316) (lf 3375481) (lf 9002758795676143108132) (lf 7674638256168252850316)) (node (lf 135252682399910) (lf 9372080980121890029592) (lf 135252682399910) (lf 135252682399910)) (node (lf 64327672045637) (lf 8043618185729653817398) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440148023) (lf 891820487016497220) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120409073885339) (lf 981891931754414110) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341871) (lf 9372026939125384740892) (lf 8523341871) (lf 8523341871)) (node (lf 67626341195859) (lf 7896134317226884448332) (lf 67626341195859) (lf 67626341195859)) (node (lf 2072701) (lf 9224110701968642834440) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1155205) (lf 3440925) (lf 90169483231246) (lf 1155205)) (node (lf 819750800968704134) (lf 7379517363785671557136) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8486430125394151096454) (lf 7896017203845363302440) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105565) (lf 1157532865769537548) (lf 2105565) (lf 2105565))) (node (node (lf 112711552868493) (lf 3195219) (lf 1107994367903711254) (lf 112711552868493)) (node (lf 105015105872015) (lf 7822203197156533583896) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 9297978763947629002798) (lf 122609439662223) (lf 122609439662223)) (node (lf 138554573095116) (lf 1107974029354909722) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 14295441541) (lf 3473789) (lf 9076743930354720194596) (lf 14295441541)) (node (lf 12416622745) (lf 9371657643955939688476) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 9150548930943806783542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310323415) (lf 1157562556476244038) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12684861595) (lf 981891932693938220) (lf 12684861595) (lf 12684861595)) (node (lf 499769) (lf 6862963501421172195358) (lf 499769) (lf 499769)) (node (lf 999920078253867162) (lf 9372026969911710318676) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 140204578693311) (lf 78074720927756) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 40133315338245) (lf 3457321) (lf 115458251046926) (lf 40133315338245)) (node (lf 128104447402149) (lf 6420169582758764707864) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 7896044225443127574568) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908965) (lf 1157516373229092878) (lf 1908965) (lf 1908965))) (node (node (lf 9961593105864873598986) (lf 3539297) (lf 7748380193164053757978) (lf 9961593105864873598986)) (node (lf 11879686289) (lf 9150404799263056248856) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 9298086850338686091310) (lf 14027448521) (lf 14027448521)) (node (lf 16577896691) (lf 1157559255659610148) (lf 16577896691) (lf 16577896691))) (node (node (lf 1252030385236410391) (lf 1116971880478433296) (lf 127556503011396) (lf 1252030385236410391)) (node (lf 16845856923) (lf 8043564128240474112028) (lf 16845856923) (lf 16845856923)) (node (lf 135804653068499) (lf 9371846811632964010042) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445950812216) (lf 5682227753418909384712) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86441664369572614550765582) (lf 1144021519950659638) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515697) (lf 7600896314765679738910) (lf 1515697) (lf 1515697)) (node (lf 14832853205) (lf 9372063014101892137072) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 8559982881516640485388) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110510650499205) (lf 3408193) (lf 9003056021156922195982) (lf 110510650499205)) (node (lf 12483674284) (lf 7822131139562495524888) (lf 12483674284) (lf 12483674284)) (node (lf 8560262138234951729288) (lf 8855364989270316662824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1108013067185733798) (lf 90170758299670) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 26939175854089) (lf 3285391) (lf 8560181047596826542106) (lf 26939175854089)) (node (lf 1499191) (lf 7822347312344609701912) (lf 1499191) (lf 1499191)) (node (lf 133605092925651) (lf 8043618184630142189620) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664576181) (lf 13154656324) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 50029859676187) (lf 878288799225069596) (lf 135256305746036) (lf 50029859676187)) (node (lf 16980091067) (lf 9371783744745506291740) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 9371864833728054919240) (lf 8120901705) (lf 8120901705)) (node (lf 69827243499579) (lf 9126985736) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319065) (lf 1080981565829988387) (lf 1319065) (lf 1319065)) (node (lf 11953868503918762827780) (lf 7896134291938117009438) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8523604055) (lf 1157515273314795528) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 115458116829196) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 106662426886276) (lf 3326231) (lf 1125977980355657742) (lf 106662426886276)) (node (lf 30239724216359) (lf 7895909104260166680592) (lf 30239724216359) (lf 30239724216359)) (node (lf 179226167328839) (lf 6715398561528040243240) (lf 179226167328839) (lf 179226167328839)) (node (lf 729169) (lf 725164211797442572) (lf 729169) (lf 729169))) (node (node (lf 24740152582155) (lf 3457353) (lf 1098969576328445974) (lf 24740152582155)) (node (lf 103915460010125) (lf 9297915701458217795608) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758931085) (lf 8855419034664868462636) (lf 13758931085) (lf 13758931085)) (node (lf 8855486620552901755048) (lf 747686059164614682) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1728659) (lf 3473785) (lf 127554355527716) (lf 1728659)) (node (lf 8120639543) (lf 6641539521041959993372) (lf 8120639543) (lf 8120639543)) (node (lf 12544308438262711230532) (lf 7896107283534492270646) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1684412239320891446) (lf 1157552660737228868) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 981871590655615122) (lf 1144001175226703902) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325087) (lf 6346436652957855711262) (lf 12819325087) (lf 12819325087)) (node (lf 6107586587) (lf 9372062994310682837068) (lf 6107586587) (lf 6107586587)) (node (lf 14020102025499227422780) (lf 115457848393736) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1613957) (lf 3490079) (lf 8560027918612425900046) (lf 1613957)) (node (lf 1035927981531652230) (lf 7600959357463881646096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453701) (lf 9371756729744811786280) (lf 44535120453701) (lf 44535120453701)) (node (lf 1777825) (lf 1044923633632083980) (lf 1777825) (lf 1777825))) (node (node (lf 918828891648401540) (lf 3342675) (lf 6125057707475405668378) (lf 918828891648401540)) (node (lf 7583703087) (lf 9297942723055982067736) (lf 7583703087) (lf 7583703087)) (node (lf 122059751022734) (lf 7600959373956556062766) (lf 122059751022734) (lf 122059751022734)) (node (lf 138553767592108) (lf 11006148641) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 14295670941) (lf 3383707) (lf 107763280150566) (lf 14295670941)) (node (lf 16711622809) (lf 6715371533333206204444) (lf 16711622809) (lf 16711622809)) (node (lf 52232641470487) (lf 9371927874227233570870) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372063017957968363734) (lf 1157560358258262098) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14832345229) (lf 927840484519739427) (lf 14832345229) (lf 14832345229)) (node (lf 466993) (lf 7379481342685233922078) (lf 466993) (lf 466993)) (node (lf 1126021967331868826) (lf 9371927891819419615318) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153061708849987774) (lf 9224011624975863758860) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 40134926016521) (lf 3440941) (lf 137448483930126) (lf 40134926016521)) (node (lf 128104447402121) (lf 7600761203478323494936) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125705) (lf 9297996775047603634216) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007269) (lf 882794047180668942) (lf 2007269) (lf 2007269))) (node (node (lf 96217938927759) (lf 3260771) (lf 107762474844186) (lf 96217938927759)) (node (lf 16174686353) (lf 7600896311467144855576) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 9371909855430677545006) (lf 16174948557) (lf 16174948557)) (node (lf 16577880275) (lf 1157562554194542628) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 783709901133471768) (lf 115462009143366) (lf 1253401)) (node (lf 4094124077) (lf 7379517370382741323804) (lf 4094124077) (lf 4094124077)) (node (lf 999917878962176198) (lf 8043744288718243676218) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 136905775456473) (lf 7231754255613330292744) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 855771900802187406) (lf 927851479636181027) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 2105521) (lf 9150422816960100646942) (lf 2105521) (lf 2105521)) (node (lf 14832804045) (lf 10805583894) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 90169349013516) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110512261177481) (lf 3522881) (lf 10334978070) (lf 110512261177481)) (node (lf 1417261) (lf 9150296712871999160344) (lf 1417261) (lf 1417261)) (node (lf 5302231051) (lf 8043744278822639026216) (lf 5302231051) (lf 5302231051)) (node (lf 62129453998121) (lf 1318934) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82209907356971112272592904) (lf 3441009) (lf 8560235090792355086362) (lf 82209907356971112272592904)) (node (lf 34638307581975) (lf 9298086838244058185752) (lf 34638307581975) (lf 34638307581975)) (node (lf 133605092909203) (lf 9150485879449511854132) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641205941) (lf 14093533217) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 50029859659787) (lf 918820090991108124) (lf 8560181070686570725444) (lf 50029859659787)) (node (lf 12684992669) (lf 9371846795140289593372) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 9150539933640156676168) (lf 14564384969) (lf 14564384969)) (node (lf 1702429936633724986) (lf 6125012661583527231496) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1351717) (lf 1080983764853276707) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 9371873817837565493278) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 882794046778015752) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 137448349712396) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 4630585349) (lf 3473689) (lf 7231817309306648477710) (lf 4630585349)) (node (lf 100617059377319) (lf 6862900443329807499280) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023060679) (lf 8855220874082240544808) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194915959185433296928) (lf 1157515273583230988) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 42333143965709) (lf 3244363) (lf 14093533206) (lf 42333143965709)) (node (lf 3288719399) (lf 7600833261072361553944) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 9298276000423524368428) (lf 5436465223) (lf 5436465223)) (node (lf 16980517093) (lf 10335821850) (lf 16980517093) (lf 16980517093))) (node (node (lf 14295441555) (lf 3219847) (lf 7305793448880598712356) (lf 14295441555)) (node (lf 3825541145) (lf 7526983236581629083676) (lf 3825541145) (lf 3825541145)) (node (lf 14832804051) (lf 9371846809433940754486) (lf 14832804051) (lf 14832804051)) (node (lf 136905775538359) (lf 1157562556342026308) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1286173) (lf 963862685005709347) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 6862945487022662680606) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139091) (lf 9371909873022863589454) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345000124) (lf 137448081276936) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 91268994875406) (lf 13355786375)) (node (lf 57727112241161) (lf 9150512881256066826256) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 7896026211044618059816) (lf 57729259986953) (lf 57729259986953)) (node (lf 2900002) (lf 1157560353560641548) (lf 2900002) (lf 2900002))) (node (node (lf 1171471) (lf 3359067) (lf 7748371185964799000602) (lf 1171471)) (node (lf 3288670225) (lf 7600869289869380583448) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 8855337970971087274030) (lf 7583965263) (lf 7583965263)) (node (lf 8523472943) (lf 882795697723179044) (lf 8523472943) (lf 8523472943))) (node (node (lf 954862087519273106) (lf 113262784528419) (lf 134151559610406) (lf 954862087519273106)) (node (lf 67624193450011) (lf 7895963154052764991516) (lf 67624193450011) (lf 67624193450011)) (node (lf 65427317907527) (lf 9372062982216054931510) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372063017957162926262) (lf 1157560359734657128) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 34636696870935) (lf 918834384642424867) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564857) (lf 8043591150937750011934) (lf 1564857) (lf 1564857)) (node (lf 8389369947) (lf 9372081014206750490710) (lf 8389369947) (lf 8389369947)) (node (lf 1056889) (lf 1044912086343401484) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9740205152083657170948) (lf 3359023) (lf 9076680867865308987406) (lf 9740205152083657170948)) (node (lf 128105521160329) (lf 6346391613663047041048) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906181) (lf 7896107275837910876200) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 945844441963970574) (lf 16443547813) (lf 16443547813))) (node (node (lf 113811198828687) (lf 3211625) (lf 134150754304026) (lf 113811198828687)) (node (lf 1387141674337476644) (lf 7822320290746845429784) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 16174948497) (lf 9298239972726016966702) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 1157532867514368038) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573028833030774792) (lf 900827138058944536) (lf 137452242026566) (lf 10330573028833030774792)) (node (lf 4094074909) (lf 7379535384781250838556) (lf 4094074909) (lf 4094074909)) (node (lf 1108007568553951430) (lf 9150566947541339553850) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302812360920) (lf 6124958618387998687240) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 999903581619609742) (lf 927853678659469347) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1630403) (lf 7600959365160463040542) (lf 1630403) (lf 1630403)) (node (lf 14832738461) (lf 134151224172660) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 8560027917512914272268) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7379454313395251101828) (lf 3227973) (lf 1044919782924828694) (lf 7379454313395251101828)) (node (lf 1351112876580175884) (lf 6420223625954293252120) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1486237360290627594) (lf 9298140890235679752232) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 1621361843598065704) (lf 115459526115350) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 79724190736521) (lf 3539313) (lf 9076897047244492931098) (lf 79724190736521)) (node (lf 11437512781245968597014) (lf 8043744270026546003992) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8929206032956583854226) (lf 9371900851529957670964) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513076) (lf 15570575464) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10404368998033204142090) (lf 878294296917508126) (lf 9224317901636362715206) (lf 10404368998033204142090)) (node (lf 4228341815) (lf 9371900838335818137628) (lf 4228341815) (lf 4228341815)) (node (lf 16711885013) (lf 9371909869724328706120) (lf 16711885013) (lf 16711885013)) (node (lf 139105067032763) (lf 7748326140072920563720) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10773132748219717271556) (lf 1144046259834699888) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 117111478853765) (lf 9150566932148176764958) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070879) (lf 1157540562082611208) (lf 14967070879) (lf 14967070879)) (node (lf 3244303) (lf 9002893890470824935436) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 141839281766404) (lf 3457297) (lf 9224263826554996965388) (lf 141839281766404)) (node (lf 125906229469349) (lf 5829855753602429288464) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 9372062969021915398174) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14966972575) (lf 1107974028146950152) (lf 14966972575) (lf 14966972575))) (node (node (lf 1812045835) (lf 3211591) (lf 882795691481792534) (lf 1812045835)) (node (lf 12684992677) (lf 7527028270378879615000) (lf 12684992677) (lf 12684992677)) (node (lf 5167947789) (lf 9372062974519473537064) (lf 5167947789) (lf 5167947789)) (node (lf 128108474212521) (lf 135250735710230) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114908697043081) (lf 3252619) (lf 7305658340891777351716) (lf 114908697043081)) (node (lf 135252682408119) (lf 9298239960631389061144) (lf 135252682408119) (lf 135252682408119)) (node (lf 64327672045651) (lf 9372062981116543303732) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 16778535034) (lf 2023543) (lf 2023543))) (node (node (lf 120407194837147) (lf 927828389891694622) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309023) (lf 9298140883638609985564) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 9298276015816687157320) (lf 1794139) (lf 1794139)) (node (lf 1144052860663316666) (lf 7231862342004387381256) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 1122437) (lf 3277083) (lf 9076491716680959082510) (lf 1122437)) (node (lf 127004935774343) (lf 6715371526736136437776) (lf 127004935774343) (lf 127004935774343)) (node (lf 127008023044231) (lf 7527082322370501181480) (lf 127008023044231) (lf 127008023044231)) (node (lf 1826977) (lf 9396297740) (lf 1826977) (lf 1826977))) (node (node (lf 81000834017446539126980612) (lf 3457357) (lf 891820483057057814) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 7379481339386699038744) (lf 12819226791) (lf 12819226791)) (node (lf 5302181903) (lf 7822239238048180518958) (lf 5302181903) (lf 5302181903)) (node (lf 16980418733) (lf 945840592800858138) (lf 16980418733) (lf 16980418733))) (node (node (lf 12147990681) (lf 3391869) (lf 7748524313849688014884) (lf 12147990681)) (node (lf 12416639129) (lf 8855148809891132719132) (lf 12416639129) (lf 12416639129)) (node (lf 16443449557) (lf 8855392018564662329398) (lf 16443449557) (lf 16443449557)) (node (lf 136905775440055) (lf 1107994370789785670) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10478164998020239958042) (lf 918828887084204067) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516157) (lf 7895963155152276619294) (lf 516157) (lf 516157)) (node (lf 138003676356763) (lf 9372081009808703979598) (lf 138003676356763) (lf 138003676356763)) (node (lf 115457138711704186634616894) (lf 8560181037701221892104) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1122313) (lf 3309863) (lf 9076545759876487626766) (lf 1122313)) (node (lf 97318121824421) (lf 9372080975723843518480) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 7379535391378320605224) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892547) (lf 1157509776159227918) (lf 1892547) (lf 1892547))) (node (node (lf 9961448981879765196810) (lf 3473761) (lf 91269800181786) (lf 9961448981879765196810)) (node (lf 11879702673) (lf 7822239225953552613400) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 8043708253324154880046) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161131920359472) (lf 1044925284308811812) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 47830836387863) (lf 918813493921341456) (lf 9224317884044176670758) (lf 47830836387863)) (node (lf 12819325083) (lf 7379472334386467536924) (lf 12819325083) (lf 12819325083)) (node (lf 135804250415315) (lf 8855337977568157040698) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393785) (lf 1157562559697469558) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 34636696838159) (lf 1080963973643681827) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548465) (lf 9371765731446508404766) (lf 1548465) (lf 1548465)) (node (lf 8389369933) (lf 9372063002007264231514) (lf 8389369933) (lf 8389369933)) (node (lf 2105585) (lf 7231817308207136849932) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110511187370119) (lf 3391803) (lf 9224263827654508593166) (lf 110511187370119)) (node (lf 8560118009301034123400) (lf 7379409281792660979736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769540) (lf 9150503887250951602216) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781959) (lf 1157562552718147598) (lf 16577781959) (lf 16577781959))) (node (node (lf 927837191354310790) (lf 3211631) (lf 8560172040397571784730) (lf 927837191354310790)) (node (lf 12685058213) (lf 9298059816646293913624) (lf 12685058213) (lf 12685058213)) (node (lf 185823505580115) (lf 7379517383576880857140) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675405039931916340) (lf 1157559255793827878) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1269787) (lf 963877532842246168) (lf 134155988795496) (lf 1269787)) (node (lf 12685107381) (lf 8855274910680699322396) (lf 12685107381) (lf 12685107381)) (node (lf 5973401625) (lf 9372026955618059157562) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979483) (lf 8559928836122088685576) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270353) (lf 1117005965339246627) (lf 270353) (lf 270353)) (node (lf 46734143692805) (lf 9298059819944828796958) (lf 46734143692805) (lf 46734143692805)) (node (lf 8523604059) (lf 88519813021704) (lf 8523604059) (lf 8523604059)) (node (lf 3514795) (lf 7231871351402665394188) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3227927) (lf 9529638926) (lf 1204359)) (node (lf 1026919682362613892) (lf 5829873768000938803216) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1468220762757857351) (lf 8043555127638289121320) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761945) (lf 1157503178955145228) (lf 761945) (lf 761945))) (node (node (lf 221195) (lf 3342663) (lf 882796790993436694) (lf 221195)) (node (lf 1548461) (lf 8043537104443686584344) (lf 1548461) (lf 1548461)) (node (lf 14027432077) (lf 7822320301741961707564) (lf 14027432077) (lf 14027432077)) (node (lf 136904835670185) (lf 738678859909857306) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7674638256168252850312) (lf 3408249) (lf 107763145932836) (lf 7674638256168252850312)) (node (lf 1515577) (lf 6198817663272125448220) (lf 1515577) (lf 1515577)) (node (lf 12544200349672429731908) (lf 9297996782744185028662) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69826975031351) (lf 1157533969039278148) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 102815008776339) (lf 1080950779503992862) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341855) (lf 9298275991627431346204) (lf 8523341855) (lf 8523341855)) (node (lf 6376087579) (lf 8043708269816829296716) (lf 6376087579) (lf 6376087579)) (node (lf 14020102025499227619420) (lf 91268592222216) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 11074117765) (lf 3473693) (lf 7231862345302922264590) (lf 11074117765)) (node (lf 1035927981531660455) (lf 7896026197850478526480) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8486466154191170060422) (lf 8043591156435308150824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1810593) (lf 891801246301208588) (lf 1810593) (lf 1810593))) (node (node (lf 112711552966797) (lf 3227987) (lf 1126008766681628694) (lf 112711552966797)) (node (lf 855780697969049742) (lf 7895990173451506008088) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122059751022790) (lf 9371765740242601426990) (lf 122059751022790) (lf 122059751022790)) (node (lf 138554573095084) (lf 1157560354500165658) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 14295670937) (lf 3506557) (lf 9224317882944665042980) (lf 14295670937)) (node (lf 16711622837) (lf 6346436651858344083484) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 9371909859828724056118) (lf 1761367) (lf 1761367)) (node (lf 140204310323383) (lf 1157552661676752978) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14832345243) (lf 900827139535339566) (lf 14832345243) (lf 14832345243)) (node (lf 499761) (lf 7379472335485979164702) (lf 499761) (lf 499761)) (node (lf 9224371956933029675162) (lf 9372062998708729348180) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153061709118619838) (lf 7231763265011608305676) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 40133852209157) (lf 3506473) (lf 127552879132686) (lf 40133852209157)) (node (lf 97318121824393) (lf 6715317487938654404632) (lf 97318121824393) (lf 97318121824393)) (node (lf 110514274869385) (lf 8043618178033072422952) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 10805690382) (lf 16443580645) (lf 16443580645))) (node (node (lf 87420906365063) (lf 3162467) (lf 9002758790178584969242) (lf 87420906365063)) (node (lf 16174686381) (lf 9297978751853001097240) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 9371873826633658515502) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 1107975679092113444) (lf 16846332147) (lf 16846332147))) (node (node (lf 1252047977422454807) (lf 1143993478645309456) (lf 134153572876356) (lf 1252047977422454807)) (node (lf 1126004373065261210) (lf 6862999529118679597084) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804116164807) (lf 8043699252721969889338) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 6051162634893771505672) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 105014032031887) (lf 927843783054671907) (lf 105014032031887) (lf 105014032031887)) (node (lf 1515681) (lf 7896044219945569435678) (lf 1515681) (lf 1515681)) (node (lf 14832853197) (lf 9372081028500401651824) (lf 14832853197) (lf 14832853197)) (node (lf 3219847) (lf 9002704739286475030540) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261111941) (lf 3440961) (lf 9076842997451894620174) (lf 110512261111941)) (node (lf 1425580) (lf 7895918115857467949080) (lf 1425580) (lf 1425580)) (node (lf 8560262142083443769480) (lf 9150512894450206359592) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 141298250317846) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898505) (lf 3309935) (lf 9002902905366661087258) (lf 44531361898505)) (node (lf 31339772698647) (lf 7896134288639582126104) (lf 31339772698647) (lf 31339772698647)) (node (lf 133605361361107) (lf 7822320306140008218676) (lf 133605361361107) (lf 133605361361107)) (node (lf 134706483601589) (lf 17248583748) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 50029725442059) (lf 774704900767768604) (lf 137455329034356) (lf 50029725442059)) (node (lf 12685058221) (lf 7896107269240841109532) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 8855365006862502707272) (lf 5973286937) (lf 5973286937)) (node (lf 1702429936701104218) (lf 891787497707847688) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1319057) (lf 1117010363385823267) (lf 1319057) (lf 1319057)) (node (lf 1459208065542299652) (lf 8043708244528061857822) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6376054815) (lf 747686057956655112) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 127552744914956) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1089541) (lf 3375385) (lf 6051225688587089690638) (lf 1089541)) (node (lf 1324083581899038754) (lf 8043483056850111528976) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 118211393167559) (lf 7379481348182792060968) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 1157509776025010188) (lf 1056857) (lf 1056857))) (node (node (lf 15944059559941) (lf 3490121) (lf 1125991174495322134) (lf 15944059559941)) (node (lf 11611185293) (lf 9371702677753190219800) (lf 11611185293) (lf 11611185293)) (node (lf 14832738445) (lf 9150566939844758159404) (lf 14832738445) (lf 14832738445)) (node (lf 9150634525732254580904) (lf 1157516374034399258) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14161240211) (lf 3506553) (lf 134151425392676) (lf 14161240211)) (node (lf 3825639465) (lf 6715326497336932417564) (lf 3825639465) (lf 3825639465)) (node (lf 119311307530437) (lf 8043681236124437119030) (lf 119311307530437) (lf 119311307530437)) (node (lf 1684415537855774774) (lf 1157559257807093828) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 981886983952629915) (lf 878297596123529256) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325179) (lf 6420223629252828135454) (lf 17114325179) (lf 17114325179)) (node (lf 67626072694811) (lf 9372081008709192351820) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025498824769596) (lf 127552476479496) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 9002749776382260445198) (lf 13221798021)) (node (lf 1384489) (lf 8043681215233716191248) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 7379517376979811090472) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105553) (lf 1157552656979132428) (lf 2105553) (lf 2105553))) (node (node (lf 918828892453732493) (lf 3391829) (lf 90170288537626) (lf 918828892453732493)) (node (lf 3288703017) (lf 9371729699350954491928) (lf 3288703017) (lf 3288703017)) (node (lf 999913480378695822) (lf 7822320302841473335342) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8523751503) (lf 11007172644) (lf 8523751503) (lf 8523751503))) (node (node (lf 14295670917) (lf 3473791) (lf 108862791794726) (lf 14295670917)) (node (lf 9150418326558640242840) (lf 6862945485923151052828) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 65426781003847) (lf 9150666024534118629430) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968363702) (lf 1126015366369067090) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8117414157133615939724) (lf 963869282075574307) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1056825) (lf 7600842271570151194654) (lf 1056825) (lf 1056825)) (node (lf 1810525) (lf 9150666042126304673878) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 738667307118805004) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40134926082057) (lf 3457325) (lf 7305793436785970806798) (lf 40134926082057)) (node (lf 128104984289445) (lf 7895909108658213191704) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 9371783751342576058408) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876165) (lf 1157532865903755278) (lf 1876165) (lf 1876165))) (node (node (lf 113811198713999) (lf 3309923) (lf 108861986488346) (lf 113811198713999)) (node (lf 1482805) (lf 7896044216647034552344) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 8855419035764380090414) (lf 14027432081) (lf 14027432081)) (node (lf 16846315731) (lf 11141390374) (lf 16846315731) (lf 16846315731))) (node (node (lf 10330428900450345598984) (lf 878297595049787416) (lf 127556637229126) (lf 10330428900450345598984)) (node (lf 4094124061) (lf 7896026204447548293148) (lf 4094124061) (lf 4094124061)) (node (lf 1108007568621101266) (lf 9298122885732774887482) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905775456441) (lf 7305541231908302716936) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 999887088878043278) (lf 1117002666804314147) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 2105505) (lf 9297996769550045495326) (lf 2105505) (lf 2105505)) (node (lf 16980353237) (lf 141300398063649) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 7231862344203410636812) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 882790193923571734) (lf 110512261243017)) (node (lf 11068316686594672459788) (lf 9297870665461944008728) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107537419) (lf 8855401018067335692328) (lf 6107537419) (lf 6107537419)) (node (lf 66527500509225) (lf 2105366) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907429036952849072140) (lf 3457393) (lf 9076743924857162055706) (lf 82209907429036952849072140)) (node (lf 65425170161703) (lf 9371873814539030609944) (lf 65425170161703) (lf 65425170161703)) (node (lf 8929206034056162730178) (lf 9371846808334429126708) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641074869) (lf 14094180434) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50031738740763) (lf 927827290380066844) (lf 9224263857341322543172) (lf 50031738740763)) (node (lf 16980091053) (lf 8043699236229295472668) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 9371900862525073948744) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140467) (lf 84671522357256) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 29140078370853) (lf 1144034160575987747) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840344261) (lf 8043735266125826129950) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070935) (lf 1157532865501102088) (lf 14967070935) (lf 14967070935)) (node (lf 3326221) (lf 7305793435686459179020) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 2483134469) (lf 3490073) (lf 7305604285601620901902) (lf 2483134469)) (node (lf 96218610196615) (lf 7379409277394614468624) (lf 96218610196615) (lf 96218610196615)) (node (lf 118210990497927) (lf 9150368779262130241576) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827037) (lf 747686058225090572) (lf 1827037) (lf 1827037))) (node (node (lf 42334217707533) (lf 3260747) (lf 15570108438) (lf 42334217707533)) (node (lf 3154436111) (lf 7895981166252251250712) (lf 3154436111) (lf 3154436111)) (node (lf 6375989319) (lf 9372062976718496792620) (lf 6375989319) (lf 6375989319)) (node (lf 16980517069) (lf 17248239642) (lf 16980517069) (lf 16980517069))) (node (node (lf 12147990675) (lf 3244411) (lf 7748515306650433257508) (lf 12147990675)) (node (lf 8120639529) (lf 7600770212876601507868) (lf 8120639529) (lf 8120639529)) (node (lf 134704470319301) (lf 9371864823832450269238) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672231) (lf 945864784204152902) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 33537051025421) (lf 981891932425502760) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819226783) (lf 7379454321087469649950) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439131) (lf 9150666037728258162766) (lf 121510733439131) (lf 121510733439131)) (node (lf 2089087) (lf 7305793433487435923464) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3162407) (lf 7305658328797149446158) (lf 11208351879)) (node (lf 57727112224777) (lf 9371873810140984098832) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 8043600163634562908200) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 1157562552583929868) (lf 1892581) (lf 1892581))) (node (node (lf 25840603766799) (lf 3318163) (lf 8560027925209495666714) (lf 25840603766799)) (node (lf 7583703081) (lf 7896017195049270280216) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 9150485876150976970798) (lf 5436465169) (lf 5436465169)) (node (lf 201219084517422) (lf 882795695575695396) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 954862087250788484) (lf 702640709056036880) (lf 135251071254566) (lf 954862087250788484)) (node (lf 1414164371881811994) (lf 8043537106642709839900) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 65427317907479) (lf 9372080996614564446262) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372058511608756486326) (lf 1157562558757945448) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 52228882915351) (lf 927841584031383587) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564849) (lf 6863008537417445982238) (lf 1564849) (lf 1564849)) (node (lf 6241869853) (lf 9150666044325327929434) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 1125976880844029964) (lf 1056881) (lf 1056881)))) (node (node (node (lf 84122371432583) (lf 3391797) (lf 9224254820455253835790) (lf 84122371432583)) (node (lf 6789194545579406164104) (lf 6420178589958019465240) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502109321) (lf 8855337967672552390696) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 1157540562485264398) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206245908614) (lf 3260777) (lf 135250265948186) (lf 783713206245908614)) (node (lf 1387172460931514421) (lf 7896107267041817853976) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1728595) (lf 9372026949020989390894) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 1157533967026012198) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12416393353) (lf 918817891967852568) (lf 127557442535506) (lf 12416393353)) (node (lf 8389107765) (lf 7527109337371195686940) (lf 8389107765) (lf 8389107765)) (node (lf 1777753) (lf 9298140900131284402234) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 78074452492296) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1318945) (lf 1144026463994478627) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 7822320294045380313118) (lf 1728707) (lf 1728707)) (node (lf 16980353181) (lf 137449759055994) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 9002749775282748817420) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7379454317793297612932) (lf 3260741) (lf 1098962979258581014) (lf 7379454317793297612932)) (node (lf 11068316686594672459788) (lf 6641584554839210524696) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 181424653697034) (lf 9371927866530652176424) (lf 181424653697034) (lf 181424653697034)) (node (lf 136905372803303) (lf 141301337702422) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 97316511015053) (lf 3178869) (lf 9224470999834437779482) (lf 97316511015053)) (node (lf 135802102669479) (lf 9150548914451132366872) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929206034056095482002) (lf 9150566944242804670516) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618382004) (lf 17248878696) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10404369013426366930954) (lf 819741997224189982) (lf 9224416987425234813010) (lf 10404369013426366930954)) (node (lf 4228341807) (lf 8043744272225569259548) (lf 4228341807) (lf 4228341807)) (node (lf 14564368537) (lf 9298140907827865796680) (lf 14564368537) (lf 14564368537)) (node (lf 140204578660539) (lf 8559982879317617229832) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10773132750418740527108) (lf 1144050653250650147) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289221) (lf 9298140884738121613342) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038159) (lf 1044923633363648520) (lf 14967038159) (lf 14967038159)) (node (lf 3293455) (lf 9076680866765797359628) (lf 3293455) (lf 3293455)))))))
set_option maxRecDepth 524288 in
private def p39341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf1c946837314ee172c948c1a9251f20bc3f2885704ed4a369448fd704d2050c1fd928b87ea1a3435852898422197c329865d022a050c2bd84710c5614b2123c36114ce09dc42b87e5105e06a42e285c90b9629b45348a7707ea1f0c7eb8e2b048e3f9a941d27114ce067493e8a6106ba4a0c942837714ee1eec2e581a910621f9c49787930db61b8c36f8a6d14ea15ec943c68f0ec54a1693e928305960f641458e18a50729843e187c51c5a29dc53a81430dbe14ac71c527f833a497c52d927f14ba0d84533819d027615ec13b88570fca20bc0d485c914d2134c1fa8fd708e209347f352818cbe084293fc13924fb0b2c1b782011c3b387470c83d8a4bf067491d925f0abe15fc2c185850af22ebc5f08bdf17ca0d842e287bd24f706a4415882d0fc21f8c46188b90a62143a309c35d0c2549e61c88272a4ef134c0a1857b07ea11a4238866324eb1a1c3255271a47649c408d858306ba2eea769ced31daa0f62939c1ed247618cc1ec5271a476046c08e85830b0a2eec5ef8be50636171437081a905c220b4937c91310c149b6369864aa4d71b3c325525982ce02f40f481d502ce494c0b89258a4d30804933c36f05d549961958138a4c70d5c187832d06620c9c5cc8b9b0c270df430982dca4c31934325525f83da48ec319857f0b0605045cf925d86de0b2c1ec525b8cb2084292cc3c1017a075c1cf86210bfa181c91d8ab101862bc292bc1e903a949561fa8470a4a70f0405e81d7072a0e7c31086072476494656a80c31549493e5ce833114c9493641883b90fce21ca631ca95247e318a925c1e903da296a924c0430029491e1718249041d471609c9241238949165da923f14bd48861ed9220a48719ac11a52418afe48ea123c24707b148fe0f6858302c948ee0f681648ff71fec48e889aa46f191c3348667246b011400a481183760134024804b0032006c408921b246a3fcc7ea923724760a6c145826ea47700644088ff3003a3fa41ed801b1faa197c32586d51fda165c91d4d319a62210291ec89d115d48ee0018001042e21043e7882303020ce41458270a46f000491d5235a436012c02481bb1022013400c9237246a004c00e8019003600047f98fd51fd2197c325923b8cce3fac253923988220a7c066922d111148de0dd88111fe61b4c7fa5235a436012c02481bb1022084c05e801d0032006c02380171fe63f547f4865f07b600543258667008948ce1b29226a4630334917c843245b241c3fe45318a6a14c430e522b822a0052408c00305f62042914c667086110a61ee8428a44f1eec2e583b9035221b4912c9291055488e1dc88f711f221c2910c52109f91f5e0008181104e1f5c44f84829023053440887d7108a086290fc8af243b241c48f521b833a03a400b9219852202c290bc2890161485632e864aa427472410b521191a218f2907c6670e75184e42f88610fc21f8c436882d0772184c0d4520d91da20426d0c7c70f861f046d386b91b41314e31b83d707aa02b40864c518f8e1f146298c470ce23142633c6d518cd47d68fa8410a41722fc44651b1a362120a3e8c7d1000d482601c80e0a40f46f441f51ed8f8e1f148f65205800e1f663ed87d8a407120c900d19908211f7e3ef8848a3ff212420a91fd8fbe223a8fdc7cf110e10528fcc1bb0302033441191f7923a1fea8fac88d117e211a8f9c53b1cf547c60158014a3df1f1c3e286750cee34da8f6c6750cee36da8f5c62d0c4a16b28f4c53723cf10548f2c4e923c7221c698c91d11592276483889c984f1f0c3e08c270f06190436986d71a6147861f991df90f21f2c3e4c7c9000d47761448210a3b7008c0ff4d319a623bea8d3c01f03fd34c669888af0fa6227474f87c70f861ab424291db234d34c669887c50f823c148ed84e90e1a1c3c6e34d318786084c1e883051e0a34c427491db8b2a3a7a698ce9f0f8a476c2ca8d30a3b71f0438485951a6920f63ef883ca3b3465c45551cd8f8e1f0c8e64c278c5a189461385ac9a471af435c8d22a36f07cc8db48b3917e22ca46ac8d50c79475e37191d58c7a139c46ac8d523a723b445851d184d61aba8e7c0330421473614586aea397113434851c98c7a210448e88d0a36f0a7c10d4c278dae46dc61351c784760862613c3df0c96161c74f808f184d31a6018801498cf1f143e083d107860c0c39b4c27842607cc3e387c307aa0f441e586550cae19643268f0105d63aec77f82610476309c14891c70d65309e77787c50f8618dc31684991c52121c6348c670dbe309a8e3c485234146de36b91b6a38b00cc0a051c38c7e1f1c3e286370c66198c234869aa38300cc00a51bf91aa18f28ddc115237546f648d8836a36f46f48db47f392361fca8dec63f0f8e1f0c31b862d07ae0f441e5811523661abc145829105d606dc24c91bb806a14840a051b9a31222728dbc63f236b1f1c3e186aca3671f143e185230df546c6003889d235f241c3e851ad81fa00e407151ab8e1e338a8d4c70d1b49469e0478480a34b467424151a38906228645f88a0a3434674240519f808200528ced18d1139466e20a9199a31e226a44cc899232f246c43c51958f8a1f042a78734a32700e400a519191a2463e48e8886a31b1f4c469c8d30c79462e2aa8734a313241c4695187923a21028c2c1f30435460e3348736a3030f541e8821d04c1) (ReplayFast.packedGroup 6 0x170c1b186dd0ad2145413f88b91226215294dc371059649f410080af1d7a09a4944c68708113f7e0dd8049008e006c00c801d03ce03bc076804b009a059c1238baf03aa29845338a5b1492005c9448351078e0dd41bc81b314ba29dc94b8a6909a64a6494d83f507ee29b410886e304d23f7c3478704a5373f5c238868704214a662af85750b0215ec5378a7514da0c6c37085c31c354a5e2e388a984fe122442c88cb11514a260f380ed009206ec12380470036006400e80ef009601340b38baf03aa29849448a4903d6299c52d801707b20b2c16982c514ba29cc922835b0f7e030c5359295251a06dc2db85d90bbe29b453b86e304fe1e5c42b88f912594a360f581b525194a5630286b914f14a4e4359291926a24ca946c4cd14c218ec2af85750b0215ec5378a75027e29b418d81150dc2386c2dc85ad14e14a2600d80010f6e1f043e187c514f229dc53a835f0dbe0c6c170885f0fc221b41dc8383071205ec0a68823250b247440652838f6e1f043e187c514f229dc53a838d24f70d7c18d92538dbe44820eac0470036006400e81e701de03b40258049009a059c0dd8247175e02f40f481d503ae0e541cd839f0746494c1bd83bb0c3e18843118607149a06dc92c925f0f723b0452a927f24f629f40618a88a4ff2a9c0618adaa4f704d41df8047002e498c12f82690d061a1c11a8011008611a420480af04d949de385870f15fd44be2ca912ea4c708041364ec186a60c441dc8ec105b9497e55b80c315ed496655180c3158948d61ed801517b62f9e133804308dd2f6e12683db089a48d252acaa101862af2526ca4d018629525d7c0bd03da48ec2af86210c5218cc2bf85830b0a15e40eb8b9f17c22f7c5f28b1b0f7a049c5dd86e106361d2470d85c10b862f6c5f3837907b206dc1bd80af175e0d6c890c2e11ffb0ee4760c85f125221b270dc7bd0a2a22dc3f088c3121e187429f874c8e930b2c5d7835b05c221843f1885504ed091e0dd81670092012c07681e7017a006400d8ffd0eca091c18783bd078a495c3a48a5b06560c945308a630c260d3c927481184d629723a4c3c5077a0cc4931834f17391bae1358b94848f3ff440881bb009a012402580ed01de079c074801d0032006c023801724b21d2452d86eb048d165e2c08760848f299c3b2801d0032006c0238017048e0eec1df85972242386c7eb82691d8219bc3478a6d14ea49dc921c6db05d544862cb8765033a080452e929102763b047f449838086490a2cbc765033a059c09c8143251a04542bd8ec11fae3fe4126859708e229c4311862b0b5d091e00e80190036260c12382e71fa9091e93e82469307299c0ce801d0032006c02380170272260c8908fd4904b241c4125121850e4a224c1c19d250a091e1238a5c8dd7011c02492590376013400b801b0032007407481e701de012c7fe874914ce296c0768983077e0dec0ce86eb2242097c134866f0d1a1a3c5398a750f7e497c0918a6d24ee02c436d9268a4ef15a42e28515116e22e43f087e3121e20b43a883ad0351497e4a88765033a04ec2bd8ec101660054269804308d13b061e183bb0a5214ac941879d06ca29da375c951033a298409c814306ba04542bd9283016649dc26985d508e214b434786eb14ea29dc18d92269307011c0249259009a299c0258a5b033a03a400e801b002e260c890819d1d820dbc0584ec18eca067476082cb01613b064a8819d02ce09a43438ebd24f604ec204811509260d3c92f4ebd9d823af41ec527b833a49c61fa80b2a4bf16cc532817114e144860ce9216930701240268a6701d2007400d8017242e050c05983f5221d1d263b2819d247649c42af86290c6615fc2c185850af2497c0a08983173e2f845ef8be507760efc93d85c50f7a4004134866f2436448436d8515116e1f84461890f0c3a14fc3a451218f3a448436e8be6a43719442035001840202c27fec811033a06ec0b3804d0092012c07680ef03ce02f400e80190036005c90d8ffd077a495c8008a5b14ce0cac530835d251a092493f8fd6a51b29841ae819d1fce49fe9418142a0030cb4198832724c62e74800820b1fa940067ea820f0c7e197c7f3826b045d3ff690d8811033a06ec0268049009603b407781e7003a006400d8047002e496493f83bf1ffa49c452d8a6720022974946929186c2048c53685c52521400680082011fc64a4c7e95001837649c48008a66a5270d241538272a00329841ae8013033a04540a1857b250640047f38fd7049a081423684710cd618ac32586cf0a594a0e1fa8a690b9206a441787e5114e12227fec017008e006c00c801d03ce03bc076804b00920134408921b24b249fc1e183bf077606ec93d8a5b14ce4a0c0ce813902763ff47eb928b8a560baa7fec57b14ba254410382e9251609343b18a7525263ff423684711ff6010c335862b099a1d0c29684310a9e3ffa949c36107ea29a42e49290a5173f9c9458266a507012402392590376012c00b801b003200740f380ef009a486c93d8a5b033a4a0c1008fd7027614ac9345283808e012492c81bb002e006c00c801d03ce03bc025804d243649ec0ce8138a4f7067491d855f0afe160c2c285790282260c5cf8be117be2f942e287bd25062ebc1b0927aa50708047eb84070d52100a93fc19d037649fc9388a5b14ce4a0c52e8361048e)) (q (ReplayFast.packedGroup 6 0xcb41988327066a495c0ee85e10c3e17f430186070c12044c3e782dd030a04a44308b2f172a30fc61e897318752cbe6268c4f12e6312a430cc2f185625cc61642dd80961f3c16e81988f9f1ee43de8c8685bb053402580ed01de079c00c801b0f9e2cbc16e81a3167a2ccc59a8b410aca075436f86db16860d343ce42dd803620ac41687e10fc621b443083b905ba30d41c48c22965f2e84599835b04d62cba618c7e312212e861ae8c2f186230b42df856516e706945a3c61d105624a446147cf83ce1f3c5a38b6f86ba068c41687e310c20b725a3cb3b01862cc23e7cc13018630a2123c1e92476157c310857f0b0616142bc81d703ba044c1bd839507360e7c1d187cf030e049c5a38b55048e1ee43de8d88848f2dbc2dc824719e23b0468a4b6f99e63b0468b4b559aea33bc68987bd1d812d1e6a487bd1a82350c6a289738b72091a3e7c37b0f9e311c6308c3716720d5c3de8315101b49340d147cf82820efc1bd87cf12e62d545ba8b6f16e62d7438687b9062a20341008b4706aa09de1dc827710af21b4411c92910a5203612f82690cca486c39e91228f9f0efc1bd87cf034620ac416882f0fc21f8c3f2886d118622e442b880d0402208c2e2850f04ee22a66488c930f7a14c2411c277191d203612f82690cca08d439e80110086486c88e91231d7e15041dc8d7b062a34523e7c3bb075a0d5c1b08d411a86352464585c51c36080492143a58b6e174c2ec8a7114da091e2f192a6829b079c07780ed0096012402681bb048e053405e8167077a495c1d28a5b066629d4000801b065629841928a630f7a2e540bd88230f9e20340a785650a5e493c533895114920f441e783c5061e03a400b88a903aa1b6c37086df14da29dc2ec857b02421e740db877b0efa13fc296829107ea02d25cac37d1d8122a60f380ef01da012c024804d0376091c0a680bd02ce0ef492b83a514b60ccc53a832b14c2299c52483c5061e0074023801700020d6c1a98a5d249e05ec1d9882314d21f3c406814f0aca144c53686e10b82386a289c951017a15ec090801504d6297c0618a6b099a106c94f825308dd0e961e2830f02ce007400d8001065a0cc41938335161e2e6c5cc8bab02522e94370856903aa0d6c1a98b9502f60ecc4118ba10f9e17044068e1b029d07563de82e110be1f84436890f07720be43a6414d829a3f7c1df83bb03760124023801b003200740f380ef01da012c0268167048e2ebc0ea8a4903d6296c00b813514da144c52e83a514d222a41b1912914ee177c0db512981d20e9400b80470036006400e8049009a079c07780ed0096059c0dd8247175e07545248a5b1fbe0eec1df814d0a2602d21d2c1bb0092011c00d8019003a079c07780ed009601340b38247175e075400b8a4914b63f7c0a6813514da047c5338951017a134c00a929514d6106c94f8223043e44a419c83a50c0a12da894c01d000229940bd8397104629e43e787b9101a44a40a75295877e299c06192450742087c53c82670d1a496e35b8a72a25317b489485f914e216e4953512989a612c2289c135023e06ec533895102ce080412f82690d061a1c1d98409002a010c10f911d248a030c53584cd08d215d453785390a82192c88f86d522450ece0f585dd015e06da0a6c0470036006400e81e701de03b40258049009a059c0dd8247175e07545338fdf14c21f5c92280c314d60f0c1df83bb149207ac52d8017029a29741ad83b314e64a5494681b70bb2177453688a914d10ece346925b04d105367ef83bb03760124023801b003200740f380ef01da012c0268167048e2ebc0ea8a4903d644a4536814d036e16dc2e985dd0bbe29c45348a7707661eec371929d0ed61e4c49587e311721654289414d837601240ea80470036006400e81e701de03b4025804d02ce091c5d7912914da299c7ef87d7248a030c53584cd078629240f58001036a02bc53485c107664a7419c92a114f20e943dc82ed029a20343e7882302fa179c9538a6f0aea17fc31d52a78ac2138430e850f254b230c951c929116d4a8626683c306f60e743028a630c763b042c087bd14e94a761bd800114ca05ec1c883971046298c53c87cf06221ee440683b9029e21cc2b085ed11931f9c464861c8faf0e4c94e8a64876717047ef837b03aa011c00d8019003a079c07780ed0096012402681670376091c5d7800107660d4c532817b07220e5c1c9882314c629e492287cf018620340a785610bda1c3c30e88c10fd624cc3d385990fad44a67ef83c303760124023801b003200740f380ef01da012c0268167048e2ebc0ea8a4903d6299c52d8951017a005c2ec857b024200548948339253a49140618a6b099a4a7c31d82230c0a0e9294ec37b07320e845318a79225b1ee47605129808e006c00c801d03ce03bc076804b009201340b381bb048e2ebc0ea8a670af63f7c52d80bd000229940bd8391072e0e4c4118a6314f249143e780c3101a29ac0a784cd08364a7c297870f08de11a4113868f049a148439e91290a7244b27efc1bb0092011c00d8019003a079c07780ed009601340b38247175e07545248fdf14ce296c4a88017026a29b494d8a5d04fe4a72454c5c111514a7e20d8044a53b011c024804d0096296c524837103d60f6416280170036006400e895114ce04d494d826e84ff1f0c3e28a7714ea) (q (ReplayFast.packedGroup 6 0x5c05d81388fd71334647863a817703a409d80bb1f89095e53180bf154502ee05d87eb1d2502ee14a825701751fae751820107ea02ea12bc57b09a60fd485c84711d420b9c12b83d8852b0804747925c840f0a541ec42058306053402680e9017a007400c801b008e005c91d86210c6215fc2c18207077e081408981410fd622f400a8a551fd2486c203865f04d12956058820104be010c25847eb822620a41c981928c2713e427d86d70b6108161df853101d20812103c0472476160c2bf86330c6218840f68183029a013407480bd003a006400d80170c26044c0a0925d01621fac1628829040e22f61ee84b0840f007400c801b002e081c7eb886b8cae101a103c01d0032005c10384071fd11fae91d857f0226050443592728c2748ec2c1857f0c6607b40748612840b075c8e282470026081420382971f8d075e80081d68c271fac309486b86ce064a414c829018603045da482997ba02fc65a4531a1720f6c29847eba476160c2bf80130236091c16592730a620a5410284071f8d184e0a0925d0162075a298c269243642e2136c25f04d2199411a424781623f049408fc683af3f047e3820703a70f6c2034183829a0134024804b01da03bc0f380bd003a006400d8047002e07a412381d3061e0ef492b81dd0bc217f430186070c12075c0c2818304da2a5c5478a8d15061ee41c1876d0a620ca41918a9314fe1c241a9859b8f4e4a4c1dc4531952e1ee4546897315162a045ca813514fd09b61e683bd03ce02f4195832506662cd4615826d0a620d0400a45318c4618841ed83dd08d10d0610f82ae84db079c52a9259172a49420ebc0bd03d20ef40ee86090c0617f430f85e107a20f140f381d714962a5c5478a8d0f7216fc4b981a5151620a441587eb0fc222f4461861d0a6215942cd8a930eca1d9c59e8a9483af02f41de9257022649920e9c24703d20134024804b017a005c136839f0682074c5428a7d01862a2430384cd03ae060c30941d3868209b41d1839f07360e541e1837b048e07a4026804901da03bc0f380bd003a006c00b81d30c0e075c0c1818719262ba45698aa715862cd457087b90eda179c0d78d130c76157c68b8ae50e160c543d389330fd621ac48683b90e9a0d5436d92691535345e2be857715ba25cc56f4d13899e1ae45714cef840209a2649c4cd0c2730d425841d3868209b41d1839f07360e541e183bf048e0534026804901da079c05e801d0036011c00b925924fe497c92887b9172a295430986210c46180c0e98c8b24ee1ce408f8865a1d248d486146138092091c136839f0036079c076839524a20e6c92c83a324be1ee45ca8a55009a49fc02383bf06820f0c0f480bd003a006400b81d70306061c30985750b0249dc39c81ab24c63f82309d25f24b202f4309886519263244269870b1499324639c92370e6e192436a8015083e1552526c13503563ffc7f083db192121960d7863a8c271a3c94382670ec21bdc3748669046a1cfc008841f09fa15521a0c26d07460e7c1cd839507860dec12381e9029a0134024804b01da079c00c8613150a292c54b8a83150229f43dc83570186068c54488291056181c26687eb0fc2219443683b9062a2a4c1a085810eda1da431d8a8f0ba22a52309c26d07460e6c1ca83c307760dec12381e9029a013402480ed03ce02f400c80470c2633cc526860719de075a526c3a3073e0e6c1ca83c3077e0dec5264cf394a62ba45698ac30f720d5c0d1882910561fac3f0886510da0ee418a8ae506821d943b6876915c22b9c37985d10f3933be67781130af6005c09d4cef899a18ec00b81130332173409d4a4d83ce496493f925f24a229343dc8357034620ac3f0886d07720c54649868f04d21604174928699272bcc0618ab28c2709b41cf839b072a091c02480ed017a006400d86130c0e324a59acb3515d1324e0f48b4103ad323e22584b0986b0f7420d80149683005c3e7c1130271184e0f3925924a2293452a83110c2509b612381e9009a012402580ed01de079c05e801d0036011c00b925703ba188431186250bfa180c30386091682060c0c287cf04da2a5c5478a8d0f7225cc09a8a8a84db0dc41ec925d058a09b239ec3dd08dd1ce639c86450e791f3e0f387cf12a629fc54b8a89150600543dc80c3172a29f4540822906051f3e61a87b918561f3c5744c3583ce30d493f8b3305b930d60f387cf186a0b1452a9251172a496418383030cd2088c39a8649002930d60d683d88f9f1a3c943846f0ec21b341ee86670e7e1f3c0218302968302f40f481dd0c12180c2fe86250c3e1784123814d0092012c07781e7003a00645a08c3514962a5c5478a8d0f7216fc4b981a5151620a441587eb0fc222f4461861d0a6215942cd8a930eca1db43b386f715062a541b3879c986b006c00c80ed009205341238b41186a02f492b81e903ba17f46474c91840e1022647c1130331322e347928708de1d843748c4d8cce1cfa61ac0bd03d20774303862503ce0d9c1ec82cb058a293461a8c4b86c24a3c0d14c359532030c54e4b41817a495c0898b4098571ee43de8b0a97431fa44664b41802e091c09c4b3d8de21e7259ac7b905b92cce10e83028f9f1a3c23792290ec10b765618abb172a2b4a123c1e9029a013402580ed01de079c05e801d0032006c0238017048e0c3c1de83c507a2) (ReplayFast.packedGroup 6 0x3bc076804b009201340c180bb048e05340f380bd14c2096414d82c50fae297c53187d314ea160449947d3817607ac0c1804901da079c00d80010f7a0c6c5ca8a5314ca03341b587fd07b21f4c3e1880f14ee053c1af86df0aca075252fc2c5043a0aba529c7bd03d62e54532836b07b2292e3e087c724b629e2499c1eb0f8a1a3c94383d904d219741ba821084b3079c05e853104b249123a4c35f0b7a1d9c2dbc7a70f2624cc49a892484b3298494181eb04b21884314857b253204fc53b811306f24a340db43a5876629a212cc1eb14c24a0c12c8a750f7a13344a8861314de16dc3a483a50c751d2618d87bd0bc217e43028a7114f21c241c68749135e29942cdc3530eda166a4d7c1eb06d60e441ec4613899a07ac2ff84170c7611bc23485d90bba4a222dbca6103d64a0c12c8a750f7a0c6c2668a6f0aca184c53686e11c3625cc2db8b3d14e1184e53a8a6314de1c3426681eb0bb218ec3028a790e72184c3a4c2d30d7229ca309c12110ca06ac7f092351ffd096626689510b021a3c943847108de1d8432d852b082e1b3414a813f14da29bc27b8a71022613847538972848f079c91d923f024e04a408c855f0c4218a431885850af2091c05f81c704b20b1452589af0c261d24188831b1a3526be1cc8b328e93184c3a489af0f7a35ec0a58d1a94970dac1c99272935f3b045aa83531a361b8489047499a16052c6a1461399ce052c678425983ce32dc65c89af194632fc370831b0f7a386c4b985c1197632cc12c81ab10d6126212cc6130b59091e91d85790b0a04a4093923f033a2f845ef8baf17762f9437081ad06361ef43a4897324e62f8c1bd818d17920d4c89040bb830605340268049009603b40f3801901760c3c1238259150a2e7c59c832d066a071c6128a5f18c10966187832b06620ccc55d8a6714a62dcc572424781760c3c0c1814d0092012c07680ef03ce007400c801b008e005c12c824714b6292c05f81c7018229f45448b31101a0d5c1b08a8304d629ea598c4cd07a20f343de87bf15262a44597c6890d95091e1e883cf061e079c07480bd0b060cb4193833516622dbc0e380c1167613341238113186a065423784690ca20a52123c2471f823f1c430c65f041d091e1e883cf048e02cc2668861217211c4329820e90c313341fb83f50926083c14a81410c763a4408a86050bfe42f439c8b2f10c2430c760853b1879091e1358246967730a46378a5f16752dbe5878b6f17312cc60f38bb5017e071c6098b3114be307a5dacb0f17322eac5cd8b9706ba1ef41c2880c96e7071c52fc35d0f7a20323e7c0c30182297a12cc0bb06620cac0a680e9003a006400d8047002e1f3c0a18247040a02cc1458fc0840b15ec26983f52172096423840bb830605340268049009603bc0f38019008e02ec1028a85173e2ce491d81c90abe15fc2c28c5b18c217143de8b72840b02ec0c1814d0092012c07480bd003a006400d8047002e48fc52d80bf018229f41028a88966b0e4c1ec4205a47e296c1028fc5022604ec2bd84cd12a6296c00a8c35032a4a7c11484690bf22a04290814b0aaa2a32102d23f176a08140898b34976b13341cc8a8102962a345a0c5ff082e12c2102c4cd247e081405882c306de344c25a4b35827615ec2668c350166081e1fa8468840b050c12380b305860fd410340bb83060534026804901da079c07480190036005c10280bb166a299c05f81c7154e294c08987cf16822ed41dd83c307420e4c1cc8cf2976b312c93e8a9a968302c41358192967b17e431d4b35840a005c05d8183166a011c024804d022602f40c9819507262d04298c53115550a561ed85f9052a1faa59acb35017608140c1804d009203a405e801d0036011c00b811302762cf45da8d17032535062fb863a9a2f011c16280190226007400b83671a2e2a8e1ed82c51546005410f825e976b14c455580bd1769345e7158e2d07b1344e312862707b1323e1fa85d509312ed60898195168317e46494b3d816202cc165820106de0fd475e4b35817608145a04ae38bf2295626684b48a63030c0609244852b17342e7840883af134c61a85f9096102ee1028183029a013402480ed03ce03a400e80190036011c00b80bb052a299c05f81c7154e0b1452a812303ae14c252ac24715c22aec52a8a5295c30e841c98399166929561ae81a310561f844368b3315860c4491983b915ce1efc3508ae2852b295414a814d01d202f400e80190036011c00b8ae11f8a13341df80b1040209a485c844d09652b8652a8295040a060c0a68049003a006400d8047002e3f141df80e90162080412f82692172113485d84a3054e2aae53580bf15552b4e43683b894ab053400c8fc5002e08140a1801b003a03a40a68a54852b053407480190036005c5698ae1052a02c47e24ae19d26400470b4ad38036006400e814d002e03a412382cb040e08140a183f50166385470b8fc1050e0f62103cea321723f1c7508206817708140c1814d009a012407681e70032006c05d837b07760f0c5698a67017e2a9c1d08393073233cc59a4ad3840a0534074801d0032006c00b8fc5027629569388a5495470f6c5ed8015043e099a52ad217217122f60a58ac4817708140a6804d009203b40f380190036005c05d8a530272312c54d82011d260a5205dc205029a007400c801b008e)))) (q (q (ReplayFast.packedGroup 6 0x7541ad86ea848f091c5cf80bf182d091e12381e70b0604a413f80bf182a265c0a587d7183509fe26686f512fa2eac5d28ba90fae1ef44b98ba6848f091c05f80c11831091e5cb80c31745088e05d8183029a0134024804b01da03bc0f380bd003a006400d8047002e088c1238a5b150a02fc0e381c9018229f4544827f05c21edc3e187c518c62a4c09a85f115150b864a982e1026a21942ba8a8d02962a0408f8015126708a494f427f94fe09fc3db87c30f8a318c93d8a9284ff2a1426682e104fe219445ec6210969219654584cd12a61bd43eb8a8f12e62a3213fca850af609fa170c7bd05c22a4a3ebc4cd03d617fc20b863b08de11a42ee873d8ca21022170c4cd0f7e2a441648b2e84ff29fc54284cd03d6176431d86050bfe2a5c54687b902962a041cc827f07b20b0c1058a7b06b60b84549831b04ed0b8617081ab1fae14ac29087631fb6113429c8fd885c342e4290852b217a1d8c29c844d217509fe542835106ea0de41058a7b18c64a5c54383f5035a42e2123c0bd247648fc3108631173e030425a8c58844702ec0f58183009a012402580ed01de079c05e801d0032006c0238017048e088c4ae8a67017e071c0e480c1154e2b6c162827f06e20b841ec83991586052c56f811f002a16de2118531843e0112170c7b70f861f145738ae5026a17c456e427f858a07ac55d8ae104fe0f643db87c30f8a2b9c93d8ae484ff0dac12cc37504e1088e00b80470036006400e80ef01da012c024804d030602ec12381eb029a079c05e825906e209fc0e381c901820b842af86330aea16042bd8223058a1cf41ec83a107260e643a4853115922c0456b9277117a2b8c57e453187420e646158ae30dd1088e05f80bd0a62255c557814b04ae047c11142e1818207240e381e7017a0b842db87b70f861f1409a87d7135e2bcc57a8aed0be315a42f847d7858a297c3e287c10e721f5c5648b0124ee29ca3ebc7c50f8218dc0a58ad1159a047c3848a5310c91d26563814b15f116de162837103d60f641d08393073216dc6158749135e2bdc56a8ac515e61c2c09a8aed0ad222f457885d30bee18ec2698aeb0b82187446187e1114a12223a4c37103d60b141ec83a107260e642db8c2b0e7a133437a81350dd22b2457f8b0115ae2be457e856924ee22f2374c14b158e25cc56545b78d1e4a1c37b86e90ec21b6c37989af0e0e2bd457b8ad515da1eec2db42e1839202fc0f380bd0a621f4c5578135155a158417087b70f861f1455a8ab30be31b742e1837b8c3a4a9428a42e1899a1bd455889730f761ef455a8ab30de64a1a13fc37103d6079c05e827f058a297c53182e10c6615d42c083d914de29d41d0870d0e72047c1bd8aa303563ffa1bdcaa321d10b864a88a5f14c60dec53589af14de0b8453a870d0fae1d24537437b9496297c53182c506e207ac1ec837b07420e4c53c8a650be225645268a750e1604d45368569126622f453885d31a8122f63dc85b90eda187445e87a6949b1ee434792870dee1d8436d86f314da1c1c53b85b786b21da42e185b692b30dc40f582c507b20e8453c87b914be298c537870f0dd21ce409a8a6d12e629c42e9811f126621945268aa303561262499c4d924b522f694888c08dd30b1434792870dd21d8413382210e7d09fe0f380bd0a6209fc310811f192509fe26689510fa629bc45e8a750f7a04d4536897314e21bd41e1827f25362972111cc35002a088c02248bd899a1f1494386f70dea1bcc5368a7114ee1eec4b947d78f821ce4539474994ea1ef426686f514e225cc09a8a6c8deb07ac3eb42e1899a07ac3e2868f250e322c37b86f508e2181420485dd0c75096600b80470036006400e80ef01da012c024804d030602ec123814d03ce02f412c81c7039203043a482e10abe18cc2ba85810af629a439e8a5f058a07ac45e8ac915fe2be418887bd0dc22e540ea8ad706a22cd245ec14b159a2b1c3de897315c62b2a39ecaef14be22f2170c2c512b224cc266873d135e297c17049af8bfe105c4d7886d87be1552170c1eb05c22b2457f87bd172a2b5c1b5839307b21f0439c8b010e1629ca170c14b159a0b8443687c115a21ce43848a739d5e294e0d58e3c90db07ac1ec83a107262b4456087090b362b2c3ebc5d316790b8618d87bd06a20de41dc8acf10da1b7c3f0885f05c11cf6266868f0e7a1f5a499c2c503d6297c562831114e624cc57987bd172a2b541b583d90f86294c57a4a7387420e4c57b912d15a925664ac8abd135e29a655f814b1572297e1cc8a5e935f13342ff84170aaa156c23786d50cc249d23ebc4cd058a1f1434792871266184c3b0846f0d9a0e841cc8c4c8e9302fc0f581e7017a14c455084cd0e92157c31086290c6615d42c0857b155e2acc55687bd06361b844b98e1b1562170c2e08ab515521fac24c80af0d4a075c108818b831642e23a4c4cd017e07240e381e7017a1d2455987bd06361f4c557814b04ae26bc3eb87c3156a294e1af92528faf07ac3eb863a935f174c2ec8ab112e62ab23ebc31b0f7a17e43028ab1156e1c242cd8aa5135e0b2c54c835b04ed166e18d87bd0b351f4e2668b408e93133405f89570392071c0f581e7017a1f1434792870c261d8423886db155e1c1c32d814b052a095c5588723156e1ee44b98aad0de21d2455a4259802e011c00d8019003a) (q (ReplayFast.packedGroup 6 0x19c468e8673188a19bc31b86330cae11c42afc06900de04542af46eb922624aa299c5330f821f1c69d87c51a7a19c468e8673188a19bc3e18d3f0f6e18dc319862d07a20f2c37586570cb214b423882eb1a52011c03b8ceb0dba15a42e18ad106be0c6c6ed8797126205743e7c7e910411bae29987c10f8e34ec3e28d3d0ce234743398c450f8634fc3db83d10d5e1ab49348ceb0dbe0d7c37583e107ea34a42b485c30f2e24ac3f188b90a291bae3e087c51a7a1f1c69d86711a3a19cc622866f0c6e18cc316852d08e201bc03b8143027e02bc2cd45338f821f1c69d87c51a7a19c468e8673188a19bc4e687c30c6e18cc32a86af0d5a121437584670a661d263e287c307aa0f4432586fd0cd6080413045338f821f1469e87c71a7619c468e8673188a18dc337863308e201dc5688571064201d451881e7008e1b6c3e18d3f0a661bbc675835f02ba206437ac7e110be0b7a299c7c10f8a34f42b883210f8e34ec26482c103ce1b6c33887c31a7e1edc69485c302ba206440d881f0fc21f8c3f388b7100a231448b85150a2203ec30e874d00420fbc299871710f2246c48146eb8f8e1f0c32a86ad0d5e1f0469d87c51a7a19c468e8673188a19bc3db86330c5a18941ea83d107c20fd437d87051a521b3436782010b5609a469a8075089e28c42a981e7099225cc69746e985d21bf2309c47104d2347402b8c448be33c5c76685df80460fbc2dbc63d10f2144e48d88ce84db09b42898f250f82273431b8633002a009c01a8e051e2e11a421c8d1c8a270454289459b8c5a0f5c1e585b684db1f0431683d7079609b42cd8b5b0b6f044c0db459b8f8218941eb83c30b3634440898eab02d607645e3459b8f8218941eb83c302263aac1d28e8503b23b9c5e3866b037608d41548e6284db1f044e6801504da38e43e0862d07960f5c0db8b5b0c6e0f540138035022228c404e84991a3d09b60b387c10f8634fc6ed87b704da2d6c2e583650b07069c298c8310fce24bc3cb426d8f8206ac71c85310abe04941368ad08abf1f044e6801484db38e43e0863707ae0f541e880270066381408883fb14620144622825f055209b2298c03d00820fea289ce851e621f0431986251e4a155429c8d2e87f7398c3e0863707ae0f54702810f01d628c21d2c3cb0786309c1a742578dae095a1c2c08d08fd0c3e11d8c8285c3001c45888ed0fa90b7648d87ec8437472410d427f8266065212bc7c30f821e0c2d48c26848f21248fe84128447045c00a420b8d161d8a103c2cb0402097a0ebc1d706b20d545a541d7968a0d8c5b541d58f7a15942f1861c831715943de8315070a1c341dc874f186221ba0c1c3dd08610536269820681df2d1c0d440ed8c4a12da05dc3c30c4a076a025c04d0092012c07680ef03ce02f400e80190036011c00b814d030602ec0f58223061e0f4412381d514b62a1405f80c114fa2a2459884cd04ae2a2c432855f0c4218a42ba8581151a2a4c0a5897315022a3c1918a7f0dc2386c2e08a870fd61264057820b0316075a12bc4cd12a60f440f585d90af618ec2ff8a8d02962a044998205824200520eac247078a0c3c0f380e9017a0cac192833304ae0b840e381c9018208144ae8ac315b62aec572814b0f7a2b7c16e85b703120e9456e85690dc207541ad835f15362b9c1d985df04fd0e962ff83d103d617642b9827f099618ea0c4c189002909fe1e281eb04fe06da102c333064a0cac1878205074a0fec289874915922afc57f85690dc207541ad8a9f06a609ac56b45138aea26ba1fdc333064a0cac1878abd158a2bcc57687bd0ad21b845ca81d515aa0d6c1358a9c874b052c5628acd099a1ef437482498bf212d2102c333064a0cac1e881eb0bb215ec12483a5099a26bc31d896715922afc57f86050f7a1ce45808b950e16081456b43a592c62bbc09083a5002909262bd85d906660c9419583d103d614bc0a58ac512b62ae456684cd0dea18ec56586050e722b44384859b15820816090820503563f8461a801504920112170c333064a0cac18781e714ce29845318a750f7a2e5492782e114da15a437081d506b62042170c33314ea254405e812105c2159400a8a6f074b107c29842e18bb20ccc53a832514c60cac53083d1078a0c3c0f380e9040a144c52e835b069a075436d86df0f3a29da102c5d9078a07ac0db820504ff09ac05a4257864a091c05e87cf04ae2aac13f80bf02962a9c3e98aae84ff091c3e78aab064a095c199832b07a20f1418781e714ce298453a87bd172a493c13f8a6d0ad21b840ea835b14ba0b842ba8a6f12e6386c53885c1031a0e92170c4cd12a2184c37a8a6f12e629c213fc7cf155613344a8832504ae0ccc1e881eb017a17642bd863b0c2618145378a790e721c3c090827f03563ffc7f08c3517b611ba13fc32b21d2430c1fd85130421091e1e8830f03ce0cb41988327066a091c13f81c901820b846128c3718c21ef45ca8c470252316c2b486e103aa0d6c1358c0a85c30cd41938331065a0f44187858302520b8426686f50be21bac2ff841710da1f5a375cc2d18f231cc63a87bd0ad21b842dc837a8be3052c61f8c231876310c2dc85690dc2386a170c30f18de30a461c8c6b0f7a15a43708b9503aa31241ad826b181909fe19a832706620cb41878b9917362eac3de8b950252493c5d285690dc2) (ReplayFast.packedGroup 6 0x1f0c3e087c51ba21f1c6e786370c6611a44ef8a7b1b152a1e3868db895071f143e187c11ba21c346de4a7f8f8a1f0c37e81350df529f61ea83d107960f0c01d927294f719c43828f1514f310e47914a778f8e1f14319863708d21a643e08d891616321c02b870494eb1f1c3e286990f8237345848c831b0a19dc02b8e0082431f143e18121023e1bfa4efc64f0f8e1f143e188b10d2204d44ef4a738f8e1f1431b863307aa0f4412f84690cca1a42448c52b112129b61e883c3060d29a61a7827294c30f441e5928a94bf11842024a5d8f8e1f1433282550d25202e15482308fd31fa44054a5380a23802526c3210a6510362068a4ba32218f2518c1230029277e32286fc939b15c40ae49af8c6e18cc1ea83d100d22f9a4bec65d05d2473a4acc6530f8e1f14332824d0d25233e467863c8fdb02243f5c63d237211fa104c963135e0b5c4ac87c30f8e1acc13a87c113be1f146ca8d971b2618dc319862d04121b746c8897d236a18fc320864d0cae14b43f587430ce235b423391951e321fb476847eb9c6e3b2478a801f0fd525f63e187c705161aca104c9af12b21f0c3e386b30f82277c3e28d951b2625f410486ac935f25643e187c70d661f044ef87c51b2a365c6c98cf912c61b7c145897c932f044c00a497d9c721f0c3e386b304ea3b348da801f0c9a195c79d8f170ce219cc1f789678fa607ea4b1c7c70f861954356495d905624a440c495b8fca23da4acc7c30f8e0a44359469b8f8e1f1434980770d211a6634d863f0d311c166fc8df7086e380237fc7050c821bfa4abc3d507a2098413389538052464a4a8c7c70f8a0824100869a9267046c00a48b18f8e1f143e1864f0df6191434848918cb6212601a84088e8b047400a453d81f614ce40287e310360572221d197110909b63e087c51a7a1f0c69f89cd0c6e18cc299826d0cae193432a8f3b0dba1b7c6948ceb024604dc2218e010a7a34742338613807a005229ec7c30f8234fc13686570c66195431687c51a7a19342998f3b0dba34a436f8ceb026a2d6c2e583650f6e190431f87371e7a1d143a38dd9025e2b44221815d10321f8449387951056069c40e87e5112a206c3f188c50a5a1f1c69d84c5088a187429e85911a5e13ac69a44438f821f0c69f87c51a7a09b432685330caa3cec36e8d290dbe33ac32b8633025e2b4432c863707aa0f44023861284db1f043e28d3d0f8e1f0c319862d0c4a1ab413684430aca15a42b685711a5e34a468e8ad107ea14b409786fd0d9a155a221c26d0f8e1f0c35685330f821f1469e8d3f0f6e18cc316862510921b6c36e86df1a5233ac296812f026a0f841fa8ad116b634740f285cb06ca110c3f0882b124e069c3ca81670b5a166469a44438f821f1c69d84c50f8a34f419081e50f6e18cc31288191122243c0ac84430e9e150438385571a5d212629987c10f8a34f43e38d3b0f8634fc3db863707ae0f544248b5b03c6172c1b288110f2e0ed418f8321124e24bc6228ad10fc21f9c47988310d8e06a426284c9012234745188077022121263e387c30d5a1abc29987c10f8a34f469d87b710921d444878911122e1f843f187e7124e23d440f88b115a207940ae8047104228c448ac2c109921b1a458c7c30f8234fc3db8129024e34a467585c310cb0d7c3cb484986420c6c568812719d520461b285cb0ea21e5c30dc90f0be324a4493426d8f821f1469e826d188a0c7c26f87c70f861ab435785331a7e1edc4088d290be2212443287510dbe33ac30d88b1104228c4028812f15a1208631b83d707aa2082458c7c70f8a380429091c30d25186e3e087c71a760afc3e28d3d063e14cc3db8047048a212c42687e30fca23d440e86c70c361314264815d1a3a28c40398ad090cb1edc3e187c11a7e1f1469e853309be09b4622831f102217c469487c71a760afc35689cd0c6e18cc30a85650ada1b1c6978d1d11ea13b41fa87e30c96212c20e8245008e11a2424c7c10f8e34ec15f87c51a7a0c7c3e186ad0d5e14cc3db863707ae0f5448889150fc61f9447a884d0d8e0914264804714622086056811090231b742b485c30ea21444951890e8be309b43e387c30d5a121435782750a661f044e587c51a7a34fc69485f10a46148479d8f150dbe008c3f5c7eb07e517c63e08d2903ea1f1469e8c45063e12144e587c31a7e1f1c31986930cc2198c34d864508660fd40a6804710220b5c36f86fd0be120463e08d2913961f1469e87c31a7e33ac3f68f191bae46cc09781351e2e2b445ad874502ba172c1b288190c7a1f84467882b0f9606a441b91a68fdb0fac01187eb910620f40ff426d84da1f5e36891b28fa720ec1fdc8bf110109b63e083fb0f8e1f0c35783d10fae1f043e28d3d1a3a15b43e38d3b098a1f0c35686af0a6634fc3db83d507861b7c1af831b1e761d443488665121e244477387e10fc6249c47a87970d8e172c14e82c116b632bc51880af055e034413643fb8f8e1f0c35686af0f821f1469e8d3f139a0f443e9926919d61b7c3e387c30d5e0f541e891cd052209b471c806907f600fc12f47d7a4d233aa3e9c7c50f8618dc31986d10df6192c1fa86830e92119a299c7c10f8e34ec3e28d3d0ce6311433783d507a21f4c299855fa39a09a2299c7c10f8a34f43e38d3b0ce6311429986710abe34723e9c5330f821f1c69d87c51a7a))) (q (ReplayFast.packedGroup 6 0x1bec45886450a2b01a4349412b8c6e18cc233812b11523bfa095c03b001e00241ea83d100ca098409f82e91e0103b609581250dba036c3e086370c6618941eb83d507a20f0c234810f0a2a0ec445b8e051e76398c78b843f115228e4133821f01da077441448b78f8e1f0c32a86ae8a2b18dc1ea83d70256043c06d8633024a2abc28083d10d5248ec28a48a98f8e1f044548671153522a63e387c11532361228ac6330c6e11a400780090f8e1f1409f85150d32254453945158c6618dc23487c1152612f453a8a7b1472127463244bd87aa0f44677449d8ce6294a095c00f0012049436e80db155e14043e387c50f8218dc31983d707aa0f441e583c3017a00e401f846924e604ec09f812b022212741038a750d3229ec51c8c650ce638040288a92893b18cc31b84690f8e1f0c3e083d507a20ec435782670caa196453a8e051dce3b3453d823918c904ae1ea83c307960f4493986330c6e11a43e08091015e02ac1d88a9304ce29d453d8a39099204aa1d8c7c70f860ec2095c1e70ad21b743e387c1064204ac07a80f700a60b046c2412b83ce170c3e287b70c6618944018805100e1f843f187e5116e249c40d88c70a221e5c0ae815909be0d8c02985551151049606d8aaf0b8614043e387c50f82373428a8125161615ac0958009001e04ec09f849d1582024405780ab0356327c52282bb097a1f143e087b70c6e18941eb80bb0962301c6d285f30182280630e80f7157e231a25ec00f0f8a1f0450087c70f860f4401c803f14ee255c10383b18c9a1aba095c7c10f8a1f1c6e68aaf0c6e18941d88ac1025612f42648da5148a03f42584ac18c6e18b424c49738c3a1bae40d891311890ec63e087c516161f1c6e685010f8618dc31983d707aa11a453b8d89098a04ac0888a4500a61c1432688b10d5e29cc7028951076104ae3e287c114020244016812b002a047c0908d070dc61baa095c7c10f8a2c2c2b585150b8614043db862d0c4a2e4409d8365022604540c380ef0b5a36ec2f18dc6824b1f143e08a01024a1b8c683811b025625cc00a4abf8fca201a4b9c3d507a20f2c1e192730f821f1455e8c070c6e189401c89730962369255ec6330c4a0f5c1e883c324762aee01c81dc92e71f043e287c71b9a017c01c806700ca29146c48c870d32030433a8e608bcb18941eb83c303b104963e287c101b604945c883650a2a28042e185010f861edc316862507960f0c3cb892f0fce20c40d3816712e6046c09580150bca195437d86cf0da20d3c2d78d6b02e2371a4b9c7c50f861f0431b86330dfe3c5c79286eb0282009c2348e0508723622375cf250f8a1f0408a81871e623a1429c8dba824b1f143e08a010232049454b81271a0e1b8c00a85e59e4a3c5c31b86330bca019c23445e58f8e1f143e08d89087210dc7028f3b00ca1a6228ac7c50f82078c0f28b9116162a5c0938ddb07631b8c68340db955e14043e287c10c6e0f5c1ea83db006a195c24a84070762036c0f281e716162914039811081b71f143e083b1006a0f6c2808657080e18cc1e880db0ac215ac6dd8b0b030e48ec287c0670029061e3198625022a155206dc7c50f820ec43e38dcd155e00d41f083db0b861edc31b86250a2a25cc06d8abb0c39036e55783db07c200d41d885150a02195c203850f0f8a1f0431b86250226036c6e38187180e17cc55c4187822618cc1e88187002a04ec033923a81b71f143e086370c4a17942f48da5180e12c406d80148a1f170c3e287c10f6e18b43128abd1b8e16b42d884df0eca143c3ca86eb11712af63e287c10c4a0f5c1e185e903b2301a55dc4bd157312bc6d24ab5822a0d3c2d6878292e7170c3e287c10f6e18cc316862511861f8445b89270a1e1e5426f87650b56371c27085551b7514563e287c10b861edc319862507960d941ac8363172235ac64f83b3031a06140c48dc7180e17a424e861d12e6230c6dd87e1116e143c26f8554893b1f043e287c71b9a18dc31284bd0992369452280d309610ec601a83db0a02195c2038433155e12541f084850b861f143e187b70c6e18cc31283d107861b742b48515116e22e43f087e31032230c487892b0f2e0eb41d883650ea21d34337870708de011c0ae849d0df61b442a98ab50e1a0c1c1364ab58f822e0454b8b00893b1edc7928e390112127424fd20108fd127624e849f0c392abe2808aaf15670f6c5584aaf95661f0c3e386b312c608248da864d155e1b7455a8f16956f3c943e086330c4a045479885551d0a14e46be4ab58f861f1c3598291090e38e2557c6370c66119c3e287c107a22abc6c48f171e2a19d43718c8724d2341a559c963041214043e387c50f8218dc31989fd1b9a1b745588f1707c63614233864d23692ac632b88488e7b00d439e4aaf8f8a1f0431b863307c20f8c2338d88955b05744ae81a8920b24744824aab8f8a1f0c32186490df52aa60f88eba8fab1f540034aa78f8a1f043338736954b009c00a4aa387a20f0c181489187b6224253cc705087e29e2374c6330c6e11a43e387c50f86193c34c869114e619143744aa18dfa1bec54fc13714612a760958014953719dc6414a998ce6319254bc7c50f8604a409386fe952718dc31984710f8e1f143e08b09161629ec5744a9180aa3802545c7c30f821f146e887c71b9e18dc31984711b1619c40298e009513) (q (ReplayFast.packedGroup 6 0x207c0c58159171a06ac4edc1d9180605144a8c30304d924ce6d681351a05220631b863307aa0f44133846f14e91f2e3e387c10c6618941e883c30ab60c2c6dc814904d9036e3e087c702322c24319862507ae0f0c0ee8c031102051c6dc84230ab61c1c3e087c50f8e373408c8b09064215c40f280910f86373c3db80ed01b6011c3e58dac916319548d948818f821f143e38dcd02322c24190857103ca02443e18dcf0f6e18b4312815910ca206436d87e11056249c0c58793171a1d940d585b11cd621e62cc8dc28f9705741f688190dbe1f2a211c7c70f8218dc1eb83d5084600f420f8da3021e3614521805301823792432c7c10f8a1f1c6e6811916120c842b881e501221f0c6e78e8502b21b7436f88191b5a1f2e68187e1026a20ac0c58b8c8e971f0c3e087c71b9e1f146e686dd0dbe36b40978d0282330f541e883cb078649cc01280910f8e1f043e18dcf13fa1f146e68119002a01940338abd00be00e464186991152300c521831f1bb23a0c73082bd038e06ec9198ea903562e3208cc3d70f861f043e38dcf0f8a37343db862d0c4a0f0c0898115023a046c08c81d91b5a340c37f8b8d1806170c36e835f1bb6062c755883102da1f9c6e1892f0b5e1d943c947058f6e249c3cb43ed86421d340ae8137922e04ae465881e81db1f1c3e286370c6604ac23480ed0c9a1a641d8828b14e503b63198637025611a407680db0f8e1f143e0862d07ae0f5409289db1b0a36246bb852d022a0fb46ec8f3b0dbe33dc09a812f026e2dd454983210e0a319415f849d1472044408780912466005406780d117d20e2c661470582560494319863708d21f043e28d8901da0fb479d86df19ee1f1c3e183d507a209a425e85158cb21aba1f6c62d025603b431987c101b618dc23481251aee14b408a87c51b12276c3e387c307aa0f44454826904ce00cc32c83ed0d5a1abc41084bd052e28e467b86df1c7203ac2af8e6287db19643e287c11b1222a43e387c30a2a3812095c7c70f8a1f0431b863307ae0f541e883db006a195c095846f080a101c24a811107da37346c48a450d36321c13387051bf21f143e086370c4a128455c47058f8a1f040298b0b023a29f400a469b8cea2a421f6c6370c4a12bc076812b0c6e18cc2378657006a0f6c20383d507ae101424a81110d361f1c3e187c107a20fb413487050e96128479285158dbe145467b474b8f8e1f043388a4309421f1c3e08f251bf21b7c0298d03025e2c22382c4a11e451a6e3e387c11ae6368c51f86711c023cec02986df15ee04bc67d43ed8c6e18cc23787c111523c8c70084a11ae631c402a8a3e8257195c3e387c507aa0f4409586910d3219948e6825e8257195c06d87c50f8218cc09583ed1b5d157e01f8014825719bc06d87c70f821edc31b863307ae0f541e8812b0abe082424a814d022236b46d48a4109920b0436388f50fc62444382874b06421a6a3a5c7b70c6618943a787070ab51c163e0863307a215c434dd23b15f5157e32b84852369062e1b281a88257036c076818b0cde195c319812b07db05348da412b8a5e0f6c3e387c30f821edc31b862d0c4a0f5c1ea8dad156212540888a4103ce132416086c711e623dc3f087e51056231c0958dab062a16ac2d6878502ce06345be85cb06ca069a18ac11509f5062e33786570f8e1f143e187c10f6e18cc32286930d5a1abc0a688211b5a290426482c10d8e23cc47a87e10fc6249c4888315031636a218ac7c10f6e18cc31283d107da154c383872b24d209b467e83150dbe1d2a1f6c7c10f6e0f442788dab24d216f467e81d58dbe21920c5c7c10f6e0f442b2926919fa1b7c18d8750825716f40ea40ed81b61f1c3e287c30f821edc31b86330c5a18941eb83d512c6195407683db006a14ac24a84071b5a36bc37d811108de1b3436786d1148219bc2a985ab03ce132416086c71b5236ac47b85bd0fca231c0ea40ed8f8a1f0431b863308d21ba409280ed1b11049653c87051e1e10f478a40ed8dd2195406d83d507a2157c3e086330c6e11a46bb85230dd2258c24286db0f6e22a46328f231e2a3804797831f003a0fb443c87cb115613942b2853710223cf45ba86cd14fd036e3e287c30f8218dc31986250a02036c09286dd01da04ac234818b0caa1bfc37d86e9116e1b3436884bd0aa622a47918f151c023cf479784390a6e35f20c5c6330c6e11a43e387c107aa0f447028f171e4a10e46c28ab703161a6c632826910531934539469b8f8e1f1411b86730d323cea0c5c7c113b64702095c0ed024a15a436e80db155e14043e086370c66009c095846703163cec78b8f25086e276c55b80148a2b0804357418b804e1f143e183d507a2195437f8aab0df60ba445b86450d9a062c130851500f6314c1548a6d0469145601389328317009c499807e8257011c3e287c30f821edc319862507a20f0c337864d14ba04ac37d86450d9a1b4434d83050aa609b418a8f050ea21c3448b8b010fce079440f815c8257193452e84851e2e3c940958661116104ae52e8ee703e6376c33787c70f8a1a443498433046e096c766802307de21e444087cb0fb620fc442883b0432085c20981fd03f60ac41af818a81db049436e80db0a021f1c3e280ed007604ac32688291162198428a869091633b9c74283d107860c2c7a082fb04d920a63e387c50f86) (ReplayFast.packedGroup 6 0x27f43e28dcd07aa0f441e583c324e6046c013812f1b5a15a408c831f1906019400a411987a21d2c742896301b6384c1ea83c3079649cc3e087c50f8e37343db87510e9a09dc3838a43060e026c1368c9b13b61b4435491b281e720643e087c70f8a37340798b09023215a42b68dad1b0a04743e387c113fa0f541e883cb078649cc096850e84ef01c403988a882331f043e287c71b9a0c6c3e18dcf0dbe1edc487874d0e0e20640798119161104866dc870d04d904663e187c10f8e373c3e28dcd0dbe0b5c4fe83d507a20f2c1e192731d0a009c37f8523023a276c00a826d14fa0c0a079c31b03c615c40ac40db8f861f043e38dcf0f8a37340488119161207942b8832104ee0c3c13b87c30f821f1c6e787c51b9a03cc68186df005a036c4fe801502423a1213bc7c10f8a1f1c6e6811916120c842b887b70f86373c0798d030dbe1f6c601814504da0f441e183070e0e1d3448787e110be0d7c16f411f9d521d0c75740f381e61f1c3e283d10796047c13b89590cca215c1754277823e00b41e883cb0e0a09dc175865f109909de06d80f30f8e1f0408f863704ee18cc15b846f0cd608cc38287db18061f146e6811916120c842b881e50f86373c3db83d107861b6c32d83070e0e1b3439a874d0df6105c48883f51b461f8c10485f30976231421142b78e0a011c15b8a390cb6047c432c02d109b0a241064705823e09dc07980db0c6e18cc2388467008e19ac11982b70db61c123f2c1e515591c163e087c50f8e373408c8b090ae207943db83d107860fb43838306856f1f043e3811f190603cc10987c51b9a046458483210ae207941e883cb05d607d40ae881d05121f9464d884d056e090213bc02d01b6046403f8a74823f1f043e383d10e0a49a464d83cb05d607d43ed8c0302322c243e18dcf146236b42e1886504ee047a518c7c10f8e00b406d89fd14611c163e087c70fb6300c3e28dcd02322c24190857103ca1f0c6e787b707aa0f441e186db05d239dc0a2826d060e1c1c366874d07da243c02387e104d2193c53f8b8d0b960d943824a398f821f1c3ed8c0302322c243e287c307a20f0c32d8a6112a21bec366830704da05144edc7c10f8a1f1c6e686330c4a3a242ab8a8692a31f143e1851f0da21bea13bc7c30f821f1c6e783630fb6300c07987c51b9a0464584832103ca02443db821d19be0e2c15882769103244c40d48578c9e1a4a429c02d132d1f6e06d87c10f8e27f40168015022617923e5c02d00290c3e5c685cb031625740ac427d90de0ee2079c02d01b61f043e38119161227f407980150f8e1f0431283d707a20f0c08989da823f051413640f587a20f2c17540f38f821f1c08c8b090f8a373407987cb04fa214c494885681e70f0c07980db0f8e1f0431283d703ba300c3e28dcd02322c24190857103ca27f43db8047004a056c00a881910361f843f1885310de09f4187811f07720a4407a43b18ca21a4208fc7c30f821f1c6e7836506be2e3408f8d02861f0f441e1838712a103d63e087c719360f541e882b719060ec413040f381b603d43e087c50f8e373408c8b09064215c40f2809107aa0f4405e830f008e009407e815b148601e403d881b08ae1f8c1308805051203cc15c8c9a861f1f2c3ed830e90af0c842b881e510320562187cde91ce61f1c3e083d507a23a0c133830e8fcf215c1dc430f847a320a07ac0db0f821f143e38dcd02322c24190857103ca1f0c6e789fd0f6e03d4023802502b6005440f87e7122e0c3c33787510dba1b7c6d681231a050c3e3e087c50f8e373408c8b09064215c40f280f5008e056c40c87e110a639cc1ea83d11d0609f4130830f1cdd09f63e087c701221f0c6e781f50512326c1b1827c81eb0f0c07a83d5055e28e207ace731cf60464520829b01ea22043e587db8ca6473207ac0bd01b61f043e287c71b9a046458483210ae2079404889fb008e009407e815b148601e403d881b046e10cc3f18217100a211c07a87db097e22342084a418f821f1c66f8a39017a1f043e287c71b9a046458483210ae20794048804701fa056c521881b05661f8c40280f294731f2c4d7c28904dd1f2e6f48e730f8e1f041ea83d104be39bc11c8c828847171c30e414d801e00243e387c10f8a18941eb83d507a20f0c020804303ba099c12f8c030cc6194c21186911b7230d40a38da30182390a09ac00f00121f1c3e0862507ae0f0c61a80411b4637940ee80c11805036e3e087c50f8e373408c8b09064215c404887c31b9e27f41e883cb01b60ebc1b2835f06c62e346818c9b035604d41d980a90412290c261853d008e014c0288d85190626bc10382010e7a1a1c0218a7281b71f043e287c71b9a046458483210ae202443e18dcf0f6e0f5c06d86110b96170c2e38b8d1b5a08240d58135015e02ac6818c9b14861b7c15c814d0176300c3e587510cde14f402980511b0a26bc641453d83ca14f24efc81b122620123e5c1e51222245c3f187e7100a21bc40f80f70772071c0ac414d8f861f043e38dcf0f8a373409a8d030dbe2c243198041007200fc0a688811b0a277c0298e0481b71f043e287c71b9a046458483210ae21edc06d8041007200fc440866f14721d3c3a887070db61f2c4324a398f821f143e38dcd02322c24190857103ca02443e18dcf0c4a0f5c1e883c3121e245c3f087e71056))))) (q (q (q (ReplayFast.packedGroup 6 0x29f4114803b00862c3469f8c910d351bbe3e387c507ae18dc1ea810f00c6018434c46e98582132407b46a98f8a1f043308734884f1f0c3e083d10786109a34dc55b056d186e523849d1911160e18f8321191201dc5864427860e186a187cf2f1d06072e29c8dbc815f22dc3e287c30f820f5c31283c30caa02bc0e586fb0da21b342c187c30f8218cc31283d10786154c29f8307181234fc55e830e839702bc32a87c30f821f14502852303961bf4325812f161a109c3e287c30f8218cc3128555080e1a0e69f8739056d109e3e187c10086199c55184270c370adc69f41cb8a4602bc3e187c107ae18941e186cd0396160e020853f0c35072e37786cd0a56148c05787c30f82072c29f8c088397003c00483d70c4a0f0c55e813915762a22057c6550f861f0450287c507ae18941e186830a462a84366853f1812160c3e187c50f822814057865512c61a0c5508135025a009c58688210396291a341c0af026a1f1432a87c30df61b4436683cb0dfe1b3c4b187c1140a0f0c08d8b0d0a7e072c6048a4718a6208406a802704e600542f9c113069d046e08d8a9c8397189436886cd0f861f0450283d7078614fc60481cb0b07005408981d8839700d401386e915150696366864f0cc2192a0d1c6830c9502be03287c10f86258c0568a4709920b040578b93005a024450283d70c4a0f0c14b81a502ce214c0898583039617cc6d381a30c37077460445f38c6e189425a41cb87ae18cc1e8803900820594374852b0275068e0f380c10be603dc4008807126a23e4419882f03960e9c0d145838f861f043e28dd100ca0f5c31b862507aa0f441e185830bca00ec01c8261096207746448da7181219cc0608e60834b1f0c3e0861b1b920f5c31283c3034a0764604461b8c5a18942d885ad0d9e22c20d2c06509920b040f387c30f8218dc31285bf02da06944158929100603dc25280bd096a369a2f2c0650f861f0431b863307aa0f44134846f19121a6c6c545838f861f043e28dd100ca0f5c31983d507a2010c01e826102ca322424e8b0c8a7f1f0c3e087c51ba218cc31283d10786155c1838dbd04da1c340a58e888a630aa4073418b8b9614c40c5451187ba00ac22784048a1f196c4a842b78f861f0454182b71b79082608991c0826b04d41ee86370c5a258c0898209002904de0f283210ae2056409b8750897b232c41844318d9a192a1f6c3dd0c6e18cc218842b06bf198c238430f950636f458682b782923a2209ac3cb078604d41a786cf0f8a1f0c32a86fb0dfa0f7454f41a78cb6192a0a6c6550c9504d631683cb07ae06dc3e0814d026a179474f80db81b62e245b681771659036e06d8bd902da35820a6c7c30f821b3c3c241358caa18b431287d70b5d04c63e187c10f0d048691186c681e3113c03e40ed80ca1f143e08d6b0ce6315a06dc17102d63002032c7c70f8227f406d8065171a166c07680270c26036c3e087c700ca2e3407680270b3627f400a87c10f8a1f1c6e68065171a03c40d38a971612079407680470f6e15c41f687070c6618941e883c300760c2c2ad812081db069c3e087c700ca2e3406d8131152e166c4fe80ed002a1f043e38b090c6e0f541eb80db0222290c0a68c8314ea014409a40ed8f8e1f043e180ed1b9d04c63e287c3026204cc37f4209806a12620d3cf0101e31f043e38065171a1f0c6e787c51b9a1b7436f893280cb036c3e187c10f8e373c3e28dcd0c6e0f5c1ea83d107960f0c187811124e6290c5848065041202746f1805300a2361464189631c721b7c68186b3097a1a1c8da40658f821f143e38dcd07aa0f0c1e583d1061e49cc58483210ae218dc1eb80db0222290c3e18dcf06ca172c03286dd1b5a0adc6478d8500a6069a032c0650c6e036c3168499006a1f043e287c71b9a0f541e183cb07a20c3c9398b09064215c41eb8111148606743e18dcf0f6e38144088e3900a60144337809b1b0a320c64d8c8f097a050a032c63701b618b424c86570f821f143e38dcd07aa0f0c1e583d100ca0c3c9398b09064215c41eb811114861f0c6e783650b96078c3db86330c4a1b6c4a88797124e1f84461890f0e9a1c1c2ab8db90a7614fc7198dfd01e21872187c7c30f821f1c6e783650b961f146e68047061e36b415b835f161215c428741a783c6069a1afc2b70f861f043e3835e856f036c3e387c10c6e18b431283d70786059c0ec8c0302d605b46b38dc30b6216b43c082b716121d2c45885211c723c5c24c848704110c3e3e187c10f8e373c1b285cb0f8a37343db862d0c4a0f5c1e186dd0ad214440b381d9180605b46e185b10b5a1d9426f879312561f8c18745118f821f143e38dcd0f86373c36e83650b96078c3db85828a1f078c19081a782ba25740d34423806a0052203c3d107860c0c334830686bf373c1b285cb03c61edc3a58582861f22e428842b78f821f1c1e1862500ca0f5c0ec8c030f86373c4fe87c51b9a1edc319862d0ae20c840a381451b7209b427585570b5e1c1c399872b0eca192c15b86db0dbe14b4681865f14c10ade1b285cb0f26186c3a640658f861f043e38dcf06ca172c0f187b700ca1f8441589270f2a069c0b387650f8e1f0431686250b6221e213bc6592399046632f840681e7078c0d440658f821f1c0f187c51b9a20640328b090ae20c840ac40658f821f1c0798d03121e) (ReplayFast.packedGroup 6 0x291c087804708ae1d1a0edc66703b504b60e48115040a1f5c2808277024e392c72b80230f861f045018027005a04b40998de51c1e2c345c9805300a2026c4b383f0840b02bc0938e6304ee1f0c3e087c51ba20f441e58db10dc20bac68441c9824e395c0578e630f861f04319862d040a397a09bc52d0489049e05583d70c660f4409381c908ae059405581270392113413b80af0c6618b41e883cb056e14b41758136856f1f0c3e08b0d0f821f0c31b83d507ae02ac09381c908ae043c523862507a20f0c0ee8c09017e03046728da7082e36f42c18147056e37a469f80510616087464441378f821f0c6848b0d0156049c0e484570c6e0f541eb810f148e19bc05787c51ba21edc31283c31b621b84702813701d638e40ee802d181204fc0dd81131d550726093827701561f0c3e087c51ba201941eb862507aa0f441e181c90ce63224134807500ee291c58681dd181202fc0608ce51b4e460420b86828393049c3e187c107ae18cc1e881c9161a0d040b241c98f861f043e28dd10ae207221a0c12701561f0c3e083d70c4a0f0c0138073148e07747418c09037603047548da7022630d20e4c341008e18540e4434184ee1f0c3e087c51ba201941eb863707aa0f4408782690c3507263e187c10f8a37441908dd900ca1edc700815d0fc2207c46588fb0d8d049e055840b0f861f043e28dd100ca362c26286710ada1ccc222889511f220743a38dd9024e2c34190815c824f1f043e183411a1201943e28dd11b1619c439987471bb213142b680ab081611144498913118a1edc1eb8625078604bc09381dd1d0636c45c98c090392171430e43418e6601943e187c10f8a37446c586710e8e38040138dd9015e3cec262856d0156102c222889511f220741a08a0506361b840ae8db10e8a2c323a3c7c50f8e02ac33186910ca219041a087c30f822814217869900ca362c2628dd10ada102c3388445112a23e440e80af07ae18cc31283d10786077460481e10e9604542a787811c0a05947048b0d0e8e05723c0c7c30f820d045028aa48e9702ac319862507a20f0c2ab841b154e095418147338f861f046c583d70c6e18cc1ea83d1008e043c52380530d37059458645e59cc639843a18e648a871f0c3e087c51ba215c419080af07a20f0c6de81470bde3a140ac8817126a22ec2a187070e862a0c7418d3f12b20c2a2c1c6d50d51106e6fb80af1c0a1f0c3e086330c5a37f4102c52d0a1236c20edc6d5232902ae3e387c10f8618dc1ea83d70156043c52381db0bca160c32887c50836199434986330c4a0f4425b869b043a08140c381650e72109c58642058f821f0c39983410f01076e39987c10f8618dc1eb80ab068228143198625078608142378959002a08240ed874a840b08143e087c30c6e0f541eb80ab021e291c3e28dd100ca362c33887db1cc238040758e368b071f043e1863707aa0f5c055810f148e18cc23485831b1604943edc95908351cce3e087c30c6e0f541eb80ab021e291c01a80330b0718cc31b84690f8e1f142f288290d3108161a087c30f8228141eb86250786160c1028c088b071f0c3e0863707aa0f5c055810f148e18942588da70182128472d420590a6076a055c7c30f821f146e88065008e02ac33886731b1632243f0807700ea2c3452383210ae2132429e87c10f8601943e28dd1015619cc64482050496106a102c09100ca1f043e187c51ba202ac3388d8b0ce6322403a8a4700ee01bc31b86330cde119c1a080af040a03d4122c13f0b36050a102c7c30f8228141fa8d97013a08145c940ab8f861f043e28dd10fb6160c3ed87e10c2a1f043e180ab148e079c023824511961f8c47e887710a2207c3e28dd10e66322403b89cd16191f8e03287b70d8d1cce1218213083509163e087c30fb61ccc3f080470f8a3744427841b04260954644831f048502ae3ed873308c21f840238341015e1f0c3e087c51ba20f5c31b83d500da043403a807301223224586831f03ca15c405588071b62202465080a917261f8c0ae835d103e342446580f5109e07d412248098f861f1c13a86b2900f1f043e180af140a18cc316922b0a5902ae3e187c10f8a37442b88091015e2814319862d015a02ac00a8ca117260d843f18db1022a14b23f1c5c50fc9185602387c30f821f146e8806507ae18dc1ea86150c2213242608a471b2e043403a8073015a02ac0488c89161a32845c9831f06c21f92399c6370c661f6c233802b0e651f8603287c30f820afc1608c8900ea291a20dc6370c4a0f541e1841a8e971d2c60447db8f861f0431283c307ae07746048341140a1f1c3e280270e661a6412a874b00291f5e1a087c30f821e0650280148e971f143e083d1078604540c383030e7214fa399c7c30f8218941e183d703ba30241a08a051cc23a0c0dd89971d510d0631283c3068200ec01e863707aa106e25b82af0d350d063e187c10836362c1eb86370c6618941ea83d10786043c5238341008605940ee8b0d1812014c6f280bf055e33921a0c0650f861f043e28dd10836362c33886370c4a0d047308f230962128c6d343418c6e0f5420d87c70f8a18941e18699096e0d0434dc7c30f82369c03286bb19c9106e31b86250d36106c258469b8f861f0434d8da68e0b232c404469b801e00243e187c100ca1f14319862507aa0f0c35d8ce5055e)) (q (ReplayFast.packedGroup 6 0x3b641e1862507ae076429783cb069e09c43e387c31e123bfc42f8879111a359442e876709e6356a446c6470f8e1f0c05587691b8213cc4ab861b0d0521e60f982750d6e105444282770522246c75d8e29106e08ec00f81fa90bf3bfc74f82710c7e1f1c3e187c107aa0f441e586ad04ee0ecc13080db0e8a13cc30d485d8c8e1f144ab861b18a2207433a86731a91215e45f888d10a3128420a484d87860f44182878104da3c143d08f0890431e8448388e90d85207e31e80070fb2235a40dc81b10423ca240dc81f103520ce6d28ccb0d72367a37cc7c70f821be46624831880e155439c482b9a421c2c6cd48298f8e1f146db870b1a5520868f98f20903f14dc2a08e7e902f1f1c40b47818f023b6240ec7450f8e1f14341876918a2358c33b8d468d071f1c3e287c30d05206e79a85391d11205e63b91ed1af11d163e287c100ca22a43a286751b1120263398675197d201e66d8c1d0cee32f23fec4070e711f8e0ec80e68fc310543edc007110e24743e647d791aa13a23a7c7c70f8a1d3c8f78d190ce6346a3c0cf0505f639da3a7c7c70f8a31046218671186d1d2e8e482188e8f31b4637867118b11d163e287c11152321a399c7a10d8512763e287c109391c4e3e387c5199633243388cb48df3367435c8d98893b127437c870b0e1232a237cc7c10f8a1274136870d19a91bae44d86c30d7f247447346bd8ce231e2354cdb30ed236d234dc8d90c791a0e6e58c810cee360a30dc6470c6e18cc233846f0c2b00e48f845e58f8609b468687671a1d02ae3b6876b0155175e31b86250cd612ba2c1c6bd0d7601922b6c1f3242515a63e387c117ea2fc435c8bb6810706ec0668007235e1ff2040c083001202022a1c0530572026c29e453f8f7e0afc33a86c68a670b3408645318d8211fc45088ee893b32ac8d58cd288db1afc339871288d7057c09f442789ba0b54087441b88d618c423643b189a6173c31d430f8df2175c3ce42b58f860cbc379875e854303440c441a986ca1e520a1c02b0ca2297a09ec143001604f20b2c657080904b632b8408824b079c04e85c90351046e0f18361013606a2057c6d107be045429184fc815b0c842b8861d0dd60562055c7c10f86049458680ab015a00e405787c51ba22814013811b002a342408e8db10dc23c02092c0ab015a00e402380bd0f861f043e28dd1140a01943db83d70c4a0f0c0f283210ae2057440f881b1196244c48b8805004e005408a811303b2302429f87070e9e19c43398d8b19121f8403a8a47099203e2056c7c10f8618dc1ea83d7024a044452381e70f8a374431983d102ca2c341908571025a244c40d80ad1b16014c0ae40ad8f821f0c1eb83d10c660594586812d1226206c31b83d5024a044452387c51ba215c419081e7015a3224028815c815b1f043e1863707aa0f5c0928111148e02b41e8863302ca2c3454586870c6e18b40e5c499236904b63e087c30c6e0f541eb81250222291c0568a8b0cde01943db88f51229049605580ad0f861f043e28dd1140a1edc1eb86370c6618941e883c3005a04944298015022a05940ec841b161a30240f283210ae214fc38381cb1b1611a4238866f0e9e245c465881f02b205140a38d3f1b7a04b418141cb8f861f043e28dd10ae20c840f280ab017a01943db83d1078619c402b874f1912243448b89351196217440f8159028a34fc599830319ca084c15a838b0541049605680ab0f861f043e387c507ae18dc319862507aa0f44020803f08d205946c58b0d024a1a6412f86530d2219842ad8426830f1b4c3c240ad806a1f0c3e08a05030e00543e087c307ae0f44055863300720594586803f015a081431283c3060634fc73b81491b7a15542ad866118cd061e05682050ca21f0c3e087c70f8a0f5c31283d107960f0c08a8113030e0764604853f0cc21aa439c86930da62ccc53440ad815602f43e187c10f8a374403286370c6602b40e58db10ad20c3c33886731b163224237807500ee011c3f08a47161a079c2648a4d01f10c3e05687c30f822814791803507620c3c00a43b181561f0c3e083d70c6e18cc1ea83d1007200fc700846f04ce05946c58c8900ae2c320e5c0ad07623c8c3e187c10c6618942908f2f1d0615540e5430f822a061c18743b1815a02ac05e87c30f821f146e880650c6e18cc33886731b16322423783f500ea011c3f080771b2e291c58684c10683079c19085710a6603e2056c0650f861f043e28dd1015a362c15bc6711dfd049e1548272815b1f0c3e087c51ba201942278127015a19cc64480ab00821f0c3e08a0504120f441ea82670156010420587c30f820f5c3198625078607640b28c09161a07842a1812d882e14c2056c0ab0082113c09387c30f8202b464480ab00820f446ec87c30f8228141eb86330c4a0f0c10481d91d061a6c3e187c1181202ac020840b07a20f0c0a285431a7e105c59980e6815b049c32f80370f861f043e28dd1140a01941eb863707aa08dc107820d025a2c3424e8a47022202b46348123081104b63e187c1140a046a093c7c30f821f146e8806507aa0f441348c890ce63bfa055c7c30f821f146e8806507aa0f440558277024e04b41028e610ce219cc6c58c89048b113c13442058f8e1f1433181c9889a0ec2096c127015602bc3e187c10f8a37441eb863707aa07240ed85e5025a) (q (ReplayFast.packedGroup 6 0xf5415782570f8e1f143e083d70c6e201c377825b021e1d3a377c3c307a219841828215017a0f54157880704ae1f1c3e287c104be1bbc3a7c81d10361c2c69146ef84ae085405e86470dde01ac00a43a587860f443fe8661060a085405e83d5055e09cc3128637096e0e9476f8ee90e9e20248cd456987ae02f405d856910123abc0dd8e888ffb0f543fe8256905320a405f8a350ce228ea414cbf10ce22f7240ecbf5017e28fa40dcbf3017e28f2404c7c50f8220248d4826c90131c243878d248d530f5c31b83d5021e0094086425784ae19943548efe880f199433586250c6e085405e84b7080e0f5c05d88088d53095c33586250c6e085405e84b70d52095c03b8115102d1aa625286a8902f19ac33286470c6e18cc233846f0fc700ec8f84257842a02f41ea83c3055e095a35ec7430e291aa63e386bd0d5219dc3398d6e8d531f1c3e28d9f0cea35c212bc2150fc6095c33186671dd23cf414f874708321a6625280c484af1f8c10a80bd0c6e189435482571dd2198425b881d018a3b9212bc6a90fc601dc10a80bd0f8e1f143e187c10c6e189412b84b7094a333c0628ccd102e198434c8f291e8e10cc3b3808d2405205e10a84a500ee095c3e287c10cda3c8c79f8767011a120c44d891d110e210420a91b70a5e0bb439c48099d5215a40dd8e828fc701dc35487e30cc6205c24e8809083a095c3a38ee4902f1c1c1e883c306152026331849d083a1d1c4738f3e900f32943e287c1199e1c2c66547e38d521c1c1e883c306161c1c31986250ab61272354c6a91db11d3e10a86450f861f041e583c3069e3a5c3c1808b0e93161c24146a9853e08522a9c4150e2a222c210c8ed1211086e0f891da826f23b449040c58f8e1f1460c8ccb0ce6332203bc4210a5e085405e80c50cd60f0c1ea82af0cc6191c322863f0c6618b41e8826f0436154c13082670e920a241008203007a10ac03b844f026d154e10a80bd018a19ac1e183d5055e09cc32287c30f8220dc0628667078619ac1e883050436085405e83d5055e10842978663084a127478244258f8a1f042c1829f1dca3ba477587a100ca36943398c708437085405e80c50cd60f0c1ea82af04e6198c32287c30f820f441e58419084a086c130855310520d3a10dc215017a031433583c307aa0abc210852f0cce198c35481f3053e1d1c79e849d05da086a354c3d107863b9477487450e1e0c143a745d787ae18941e181dc8843031433386330c4a155c2108215017a031433583c307aa0abc3e387c10b06205a210c0c50cd60f5433183d10c3610822a9c6470411108610a80bd018a19ac1e183d5055e199c31986250842155c37c4421842a02f433583c307aa0abc333866307a2106421085d71dca3cf414f83050939031631286450f861f0431680c50f0a1e0c1a685ac880f129c79140c5880e19a440d8407018a09cc11586330c4a19a42a9862d0b56189431b8215017a12dc3e287c10d5212947a385f390563672062c4070cd2206c31f87c70f8647443198625080e19a42a9863710120852061c0c3018a288a203c4070be51d1e3e288068d7b1f1c3e287468be7085405e83c307aa0abc3128637096e1f0c3e0862d0d7a3bcc45887e30be6129c14f8ccf199a1d9c2d58cc68d7b085405e83c307aa0abc139834d0d7a0e9440e48b1817a0f0c1ea82af0c4a18dc25b86330aa63bcc25386f88be73cb42f98f468fc71f8c774485d852209c235ec6450f861f043c1834d0b0e0e9476f86bd1dd120762538ede902f334435b8cd4901302f425b84a50df1201e4038809183e19c460b47e39dbe14dc77045d78f8a175c40e46bda3d23b822f9c5371e71175e3e2881723da1af210ace53042a00fc15485f30f8219143e18785069a0f5c31283c30bae1f8a41bc34d105347ac3c145f38786085433483d1060e085472982a904de191c2f9803f002a19941ea83d1045a080c01382688be708541e583c3055217cc139481d902e35ec3398c5c8a2707fc1f6c63d0a2620da10ac6450f861f0445882150cce198c32386451052394c0208957002a207448784fb07da0ff61e183d1060a21721f6c41907fa0fb2487c66707860f441828663083a21763c0885c921b0f0c1e883050f0209b247ac02708e10fb601383ec91cf1e843a28efe91b31f143e080651b8e19cc63f48299052085245dc62d0c4a16c408b85aa9053045440e45e58bca02ac45d481d8cce198c1e183d1060a1e0413686250c66155c3e288d91e7e3d1c79c8e8d0a7620a46968673103a30f246cc26d0f423c1245dc7c304da17943b48d3291731f1c3e180651b821da46ad4215842a1f0432287c311631e141a68c271db122a620a86c11126222244ad1ff23091aa63e187c10d5202ac6ac87671aad224e48388e8911b16548f4487ba30e21ea43cc08f109b166424146a98f861f043548d5490631dd48c6891e842b394c4268215080d20761ea87fd87a2186e13b8260880f1f143e086330c4a20c210acef30cc2191c3e287c10ffa045c4ab861b080e1ce4784885d042a3b62403c7c70f8a201a10ac52f022e186c32389570c7e1f1c3e18eff0e8a085440e91d10e8a1f1c3e2826f10f2201a40ec74504e221e440e42158f8e18dc3128583042a1ae42578c6c90bb1d3c77f47fd8f8a1f0442e87fc90bf07cc10d47d9800e1f64423485d8cc2) (ReplayFast.packedGroup 6 0x290a568c53708252b3e267842c959b09341184acb920e2312563c113219d2b062728abd886614bc2174abb808601048154ab9803a3e0a55bc02500292ac62c38a750a5e214251cc46114712abe36b84fd09f615145414aad907a07ea555c5b907e52a8e194875e950f1b5c27e84fb0806168c54348d18dae0c52186c4a311a10c2618683bd06112346468841095431e343724a9d8e860bec38a4a9b847a086254cc1150a3a13f254bc6d7022a148418a84fd080615142248a8291bb10cc46e4a9385f6403a548c5870a5e29d2545c52110552a26199875e94ef29dc27e4a878aea156a541c59d0b4618ea53fc031080929f617d871294f746f44844a798a3e13ec53bc00b081129d636b84fe81ff03fc0584a7385ca1c02534d1df07dd29862418a5fa47a139a52ec3bf079a0c1a529d20b08252936318855694971b3c327864a91ff165447f4a47881214042734a45808627f2521c2fb02a5226644c83ee948300ac22781d2947f11242164a3d8cc6113421649098472242251dca4b10a128e6015882a946b132c20249fd8cc627f2518c01b2409281617d9184906b20d41dc4a03806a10124fec44d085d27c6525841293b712142808408939b15dc3af486790ce2b4a4b3c3db0ca2192a4acc4330a02074a4abc2390ad9254621b8412926b10f4209493385da08dc1194929887e3dea46dc8db0c79249e251919b08fd24868f184e4923f0c9418348d78cbe235a48ec4d7021d246e2c2813e85cf0b9c10849158eee192a249c4930811244e88888c3205924467b5801d210d237646e842c921f08fc484c01b03f5241e297849b030524062ca842d085e126c29788ff890648f446248f9913a120a3fac0eb00321f443fa80a691ef007c0fd41a787b61b3c0d348ed8a121392474c65f0811239e0d580b891bb126c23f48db9166139246bc0370421234623f8433090a1012466c7cd231e104a465c6cf2429201e0898806918f113c01e807a918b165427448c389461052289c95b10e1078e0f8851281df078c077480d83c620322a1c4c70a8521ae1ed886a815b0794056418b83c6062a408c7bb102123060f19226917f078c919446b804e11aa078c02b01e106a63dd81a883ab1ef40ea420b8f8a082a44bc325166521de3e292868ea31ef43a847a78f721e9a3a6c7bd0e991e463dd879083f707c40fd41ff83e207fa0fec1f103f907e60f881f881f7079c07d40f783ce03da363c7bf0d8d05760f2815c82b307940ac415783ca055a0adc1e502b51e4e3dd87928f2f1eec3cb478f8f761e3a3cac7bb0f29216e43b885a90d3232c44b4835919620d2003c869000d205643488148fef21a43fb47f190d21fc2409c8bf10251fbe45f87ee914f23e445348639226218a452c9291149219e4948866916323b4480482791da209a3fac9070fe9221e48e88dc90eb246c47f48739236236a31ec8d70c791876466861c90e3231c30e486f918a1872425c8c30c392126460861c877321cc1dc47dd90e20ee2003c7dd000d1f363e680068a7f0f6c63440f983ce03e210cc1f30431085e0f98216839b07840e644c5898a14fa187c7c3061d165e3e285968a6707bc2994119806e04620b2c3db02c904b61ed812c8dd3079c37448418f7e245241bc3db10911cf61ed873c862b0f7c18a42078656081a418c02f242d20ae1ed921a90530cac934481d8066491a40dc5831b4104460f78110821707bc085410f83de043a202c3db080904360f7810c836f07ac0db41dd83d207720ecc1e903b11b2e3e386ca88070f6c201440987b6102227dc3df09f513e61ef84f889ef0f7c27b440187b61002217c3dd085d10ae1ee842a885b0f7421644fd87be13f227fc3df09fd1d8e3e287628f6b1f043da47618f8a1d823afc7c50ebd1d763e2875c8f671f043d947b18f821ec23d7c7c10f5d1e763e1879c884f07bc213414387b6050a1d9c3750765205e1dc886f1226212a404c3b90c3a2e8443a4807835606623ffc3b910ee21d23fec0fd01691d3e089819a8e2707cc8e345698a6e15a225cc63d231223a2259c4b90c4612ca041c08b01051be636b92608ddf1b4432546a980722a9230dc411231e20e22f9c4c90c3a231c47c88f7122917963268690880f101c77944f3855200fc073440789e6101c36a80770f8a1f0439a852f09421054443891d11a209dc554863c89e7101c03b87c50f8218cc31284f30da6462a279c6330c4a155425084f28ad3164c8f344f39e121f0c3e08efb1cee14e48f38415110e2474468863d13e21d9c4f944078c6e18cc31284af09423c142ad83d107860c1c40487c50f8217ca035c26900d6037a1ebd19909050e96154803f0469095e1a6827284430abc13742158f4220c20c3c34d0f861f040c34203860a1e042f241cb917e1ffa05dc541082901de03b83d10cd6095c1ea86630c3501de31b83a504ae0884113866500ee191c31f862d07aa0f4413782730176045c00a820304d200ac01281ca8177189431b8215017a0e9425b82570442089c32386450f8e1f143e187c107ae0f2c1e180bb080e0d3c3c184a509e6005440b86a90e2620a440d44f38c4a18dc10a80bd074a12dc12b8225044219a403b84f30ad21be21d2c215094a085405e83c30c4a18dc25b807707ae1ff41d281170e9e0774377474f8cc23c12377c21507860f443308305017a)))) (q (q (ReplayFast.packedGroup 6 0x143e3e287c31b8a1da46ae413590ba09dc3d0850f1da23abc04481f10b3222e435b91a4823f04d408f88f684070f441e185d70552080a08fc7c1032e036c08f8eaa91ef1f143e08dc7015635aa371caa711ee1f143e086e31e321d0c3d08d888dc723dc36d80650f8e1f143e187c107a20f2c13b8adb0e86275c6c38d890c7a1da41fd8d4904d61acc175848519ea1b8c1f54adb84ee1f1c3e18ed103e2008c31e83fb07de121424386b3052238f2553c40709df195c03287c70f8613bc357826b154d13be32b83dd0eca019403b87c70f8618b4312864b0d5e09ac56d85ab09de13c40e98ab5801210ba47bcb0b156a07c446988cf113a465c47b8b0d1e2e195c8da8485092a12040448e38961b008c59a83ee91ef01943e387c30b0e2a9c2c9859904d63cc475586b30d5e045c24286410cae13f447b8f169617101c1ee8b0a954f02ac3e187c1154d2c2e32a876500ca01dc3e187c10c5a189445b864b04d61b442d58adb01562a9a56dc7c30f8235146c087691afd2ad613b8ecc954f35343b38d4a921b07c40118a6c91ef14041f548d58e861c42419c1bb0199206e013922a8e8f08dc5c846dfa416104234cc5570305160e1ea83c30082010c157450f8f4238f2212c0650f8e1f0c3e086b30d5a09ac3208784826301943e387c30f821e0c098864123a10ff609b8774831f0a7c10b406d87ba01b2037c03d085d01b601e8aa480cb101c1ee806500ee192c062864d04ee01b41e883d500ee010c118826907ba18dc312818f07fa12d4216806f132d0ff61e883d504d20f74182c1130d51063e1398077161a1f0c3e0862d0c4a0f441e583c3069e0c1c3c181db0b590316148826e80db03142c18277080e0f7403280770c9619341ea83d104c2195432b87c70f8618dc319862d0c4a1264359827500da12d4287881b031e0c1414f8c271cce2c2c7238e0f0b6216642438d8e860b3b747598ee700461b7c0f1418f87a20f0c12b818f06062a9a0c7c4251ca501b603b87c70f8a1f0c3e083d107960f0c036873505d60c143c0826d0d7234ac69c8ce9169634da036c27300820f5431b8625078601b40c7811101be076402083d50c6e044406f827307a20984319862d0796061417583fd247614b409e418f84e601041ee818f004e265a1fec1db07f9063e02083dd004e1f0c3e0862d0c4a0f2c1e18ab5002901b602083dd0c6e18cc31283c308e2105c073806d01c5031620383dd00ca01dc32586550cae193413b86370c4a0f541e180c5008209cc137827505221a6424d80e701c610b4088806d80da00540c781d88d330f541e882610e8e3c5477286991c6d1d1e3a384330dba07c446791bd10663b74716823b11ed20ce01191bd232e2e441f7823b090e388236ec3d507a20f2c1e18ebd1d66387434cc1f30112121c3f540c587aa0f4413080770c6e189425a8833007a10b421980c51c961a6476440c591aa143c3e181f1121a03146668f151e76008c36e8a6d8b6e0fc2486c90d04761294726490d894a398246ac7c70f82308460e86b7183120ce1ea83d104c218dc31984710e8e3b947008e611d9208e42528c188e731964325472b8be2212a287cb470f8e1f143e0883289db164c274449d884246fa032c4071712081432087c30f8e01dc032804304622c3435783d507a20a2c134844f093901963e387c30c821abc35686370c5a2df420384ed03b63b6403281f30c821f0c3e386ad092a160c24283d507a20f2c1e1850f0c7a228423f847b0112164c57044ed8c821f0c3e386ad090a019424a890d0b0613b43d08ed90a1f19043e187c70d5a12540328583090a07cc31e88a108fe02240478e3f04ae385a276cee91c7a07cc3f642b783e6234a032c40700ee01940218b0d056e1276395842e856f2e24203820500ee0194021823107aa0f442278b7280cb1f143e082b719c601945c6840707aa0f4477782051dfe19cc3388c2115b6330a15bc2b71db2095c61342b787a20f0c1818b8d0c821f0c3e384070f8a1f043168625093a076c36687391e023c2415b8cdd0ece16ac66b42b79e1214bc03b87c70f8a1f0c35b84ed19c2333420b8691056e3302276c7c50c5a18943b384ed0b563362276c7670dba3bec76c84e303e6235224ec7c70f8a1f0c31986250f0232ac6568f050f42127478e855709da143c5b78d270d72329a395c72b14d92e4601181fa8feb02143fa4b8d87c22e263e387c30c821abc35686370c5a2df25c0c839230e08625bec29109312dd6443867c96e709dc1344b6f8dba3d0a5b6c24b16812d6e4028b55910205725a5c6df0e123d025a3c5830f8e1f143e08cdb0d6e338a5a0c03b0461110e2218410967b2cf4700823b1be12cf611c823f1dc92cee012807c966b1f1c3e184850d662cd41488e38966b12142438f170cae46d2599c3290ec12cc60db8371027d2cbe2e685b0965b00dc2024b0d808608d2585ce551cae18ea584c6d70b52045c27e47db8fb61042580c4330d292bfe019820c95fb03a40534afb8bfe157257cc4a108fd2bde191830695eb3a0c74083d895e717c45694af18a761392576c5010b0e13f2575c2fb04312ba62978ae78a0213ea572c5a9022e29d2111c3df0445165e199859695c70dbc16183d895c338cc71883d895bb1d0c33e4adb889e099a56bc42110892b363328acc95ab10e47bf4a438a76) (q (ReplayFast.packedGroup 6 0x68a499c02d027123de4ae815891eb16143b148d98c8e190c34948c1892a29fa45dc26f072609c245cc5cf0baa13f245bc0b901660b3408748338a3a206e0a0813b065a48ea406c25305fe08ca032c06515c51ff60328a968fdb019455747d380ca2a0a1d8c06507610a5603282948c77019431d43d980ca0f62207c537081d1f1e36582c90f8b0a1413747c3853609ac36086c50d5d1f06032826f046208d4142832507b11ede19c82728bbf177c5ff478182da2daa3a5c08524091d1601183f10fa607f2098c13107e51c46591814514ad1bfe5bb8beb02d6353a371c1170b52065236ecb11176205c45d6469981fa01ea341c477103d19d61a682708c6f221c482867d12661c52319c1f30e9518b611e82168c4b009411145e5973630f40a38a808bbf357c0b58b868baf022c419459b805a02d22c1d1f70195143e08a922089e300943fe43ed87da07f2277c59509cd12e60478482893b467423d447f80460fba212c4b90e65103628483f0880f010c11943f9893a02aa1fbc29b04dd0f5601681ab022605021e8c1b90536039a1e5c1f3239246da1e1c53b0fad0d8e01c8222863700ec00a4277811647e2122c1ab032908165e78bbf02922992101c76717b1076e384840c830f010c217411f8dae192a078c7070f4d035e01481da81571e84388407d807a0f7440d4077805a0454924407380460fca032c07d0cae101c03b8073086601942c1842f0406189424d83dd030e1f1c3e1862d04ee09148da864b0d5e121424a826b023e081406b8ec9015613c42d540d7880e18dc1018625096a01942c1807d0f8e1f0c32b86af04ea46d424281870552035c12280f109362cf40f887eb0d360004556420587aa0f441e583c31da638fc0f887ec823f195c03b864b0c66189436986d70aad01f620382770c6e080c31284b500ca0aa42c1811f040a01cc1ea83d107960f0c75e843f00f9081620386370406189425a80650552160c08f829b03e2081434d8edd0fbe0c5a03ec18707aa0f441308073086601942c182030c6e189425a80d7093637b403e80250db9081603284070b0618dc1018625096a0aa40c3811f00e610fc13b83d507a2098410284330e8a126c3e387c303e2234c34d889d0fbe0c6c23f8483090a121c3b386b3084a0a4471f431b80ca101c2c186370406189425a82a9030e047c13b83d507a2098406b807308660a6c04483171c422cec6f843178476085a08fc4070406126c1ee81871dca3c540f9811f0fd602240478e3710a63aa2102c4330f8a1f0c34186750ce23212101c0730866019403b85830859076e125820c830f01cc21980770f8e1f142f24073830e01cc102840680e701cc77f41878f8e1f0c31b862d030e19343578b7d0d59061e03982771d923c54011811f07de04c68cb81f1119d047e3e387c3090a121c35982911c6d01ce03280770f8e1f143e187c10c6e18b43378073080e09dc0ed811f0262061c42e8203062e126435686410e6a1cdc297918101563b5479c8f1d1c7e008c284848707de47642724317830e01cc08f81310cde09140558f08848b09dc203806500ee18dc31283d507a2098413482a9043e113c18d4203830e2174039811f0262101c1ee82770cde01dc31b862d07aa0f4410184990cae192c3668f4309de091405542038cde019403b87c70f8a1f0c3e086ad12c619047a18737230202aa0c3c073023e04c41e583c3069e01cc03b87c10f8a1f1c3e1806504d61abc32086b30c6e18b432b8499080e1cdc1ee83d107860c0c1148852823f101c0ed862d0c4a16ac0c385ac80e701cc10184df02620c5c08f431b896a10b218bc065080e160c31684df0c4a16b401a83dd132d09b6903821681db1f7c471407380e63d1c0768f430e86080c26f806500ee18dc3198625080e09dc2c18ed503e24844443867d04763bac15484b50d3103b6039806500ee18dc3168655080e09dc45b91b50b063b5413a8291090a07c471f84990112007c3f581e309360b5c076842c840701cc7848efb0f821f0c36b87830b520f7c3e087c30f06161c03b8739084a192c2428aa90cae080c74985df1d45080e5548189811e468209ac03b1549047e31b862d0c4a109409884990b5a03d61a6885c81db1f143e1896307ea1bfa055c50f015501ce371866f00ca18dc319840700e603b447a865707f246d2076c3dd0b060052055c0ed0156236203ac03d156d01ce13b86e30eca19bc03280770f8e1f0c31b86330c5a0f441e1800b001e22ec08f826b0d6622dc35783f701ea11c424c8135016203f403a85d700e60c1c13682330f0104d6007800b080e0f741e583c303120d3a039c091008e1f1c3e287c30f6e02c403a8073026a1d9c1018c851a0a32746e58b8f180a0afc1ad831702da0e3c40642038f860c6c1b18b43152a30cc2df836104050d8e3e387c30ce60c7c6808b0717160d6c2b885bf0fc90c6e3e387c3182219cc64c41358f8e04d41b1831b192a19cc60743638f8e1f0c6e0867318f90c6e1b1859b167e30bc54785cb04070c6c101459b8ce60c7c5c18b030b96080e2b887e4826b1f1c3e287c31b7e371463d8bfd170a325c5828cff057e0e3c1b083191181047e3b288bb001e101c337806510ba166c1018197026a047a287c7c70f8a1f0c28780ab0ece35946b4867318a9143e3e188b90a1e19cc63e8769189d) (ReplayFast.packedGroup 6 0x42dc297822b03e6440c49f833f07b20bfc88c87a122361e6c3a7433f83e23ae475a8351078a0c1c39482411332268c19f832110cd09060f881f300a20c7440b8240901f07c484244dd800a07c4816831f222214bc4d28415111248b416a829b139d0b5617681f1063e444429789a5082a222c21089e3096607c4816822b03e6440c4c389b113d202fc4a4880f0d7244644f2866909ba109c16a86cb13eb09545a049e38a5e0bb40f8879f0e621c5c88c49a583e20c7c88889a1894640b2457c4c10461203e0f8902d0456129c20a89b1130e222c05f842112921c5c35c89e50bc31374086c2d5018a043218fc1f1205a0c7c25281f10bc242dc29781f3220619ac02182ed000a23fc889854f210a44640dd8153101e204c916889d1216033425c884d0e2e0a6c2c3911b0f3e08c436b83250f160e4418345e18a5e07c417680050bc2161c3cd911b115e13a4889854f22321294241889b120a262e3d08716915f22bc44e85e10b0e262a1d8c5750761262e00288f9894a120a3cdc58703e200142d4911309d222bc25288f88bc307c411585e10e9e446a343d23d09d117863b2868703e214bc0f991030cd6010c176822b0bc2164c88981170a9e066c88c8391060e0c94118829b094a1e843998717084223aa2f0c52f03e200144fb84a50906227c8e984e92226153c2b2c7a1223114c611581f10bee15442a586012232444c8428531216e1d3c88d85930f4227da298c5950376262a270c4990d610c7e0f8902d13c607cc88180430cd6060c2fc86050c42126c21784cd08660f7449f877105460a9c10e831f222a193422b8a450c96043c88784e10d8a1a4c194871d1a261d7c147879b0d5d138614d81f1000a000c360853111de121424381cb07f622847ea80cd07e2120c14880b50aca140400589f309f21384889431f927e07c40f99103008619ac0c185f90c0a1dc4310849b085e133421983dd0cde1f1c4c785e1045607c40f99103043a0c7c4d0856512f619cc4c849a1934a19cc4ff498f86522ccc3b1871d029915960f8822b0aca44643d0911b210a06ec85b874f869a1d3a472c28f0cf30d14138456583e207cc88182a705460bfc6899085051e06ec1388343216d0c7e0f881f32206087415382a3053608ac75c8eb5127e00144c789f50d8226844f689fb0a6223bc472838f0b76072c43980cb0cf20af4261831f0aca1c24404911906a20bfc1ec487d90fa22741c249e383e207cc88180430cd6060c52a842e8b370a442cd49cf819a06ec84247718cd6010c3b8499b84de0e441928aa88ee308c41928273072213065568272845707c40f991030ee21304571899b139e08ac888866b0305273e260877113c5266e1cd85138c060772115c4c107361dc40ee899b0456273c289858703e2180c30489e113d21db488d878b0dae1b4c889853722312b8e260822b03e207cc881822904e52b6e3d0911a93c70e6c30381dc8a27266c56d85130c0e278a56dc77109820e6c557c5fd03b9266e0f887710ff71294816456389061fec06644c18982144e11581f10ee207cc8818273054e0772115c771072a08ac26081dc898b1e844f444c183e207cc8818771205a181c30185fd0c1212944f489e313c226fc38791190cd21cfc36986d52236164c889422b83e207cc8818771205a06e475c8eb5000a2abc14d8229043a08ac55385e10c0e180c2fe818322221294066899b13c6278491691f70396222444d88ef08220e143608563098216ec28984c4955f0e540f8893f03e6440c3b8902d04de0da455786230c0e182425289e913621ae44f282cf0f8e0f6433280c504a60c9c2998b41133625844a480511f092abe1ca877103b92a9e1ca81dc92470a34138477183e207cc881812703e207cc8818aa7046e0aa401f8339155e094c128833306560c9488a8f85046a18fc322866b0cd2444488c843d15b62384491877095b7000c90587ef0822016c24d80e901c52abe1ca81f1127e07cc8818aa705522ab61378aa985960da41ec4aa783e207cc88182a9007e08c4116866b0cd20bb48889119037207c4842854109422a0a3b8c67d0e86445c37e878d0f32446c3d08770953f49e41164281850209ba53dc03f128525be0f781ed007600a454f493f954e24fc0f781eb03da07cc019896f02763b5c00781131cea3a6c4d38e4f14f637cc54fc24b00f1269e0f781e9128524fe0f781e903e624fc1ed80350a422a9c32f896f1dae269c54f8209041e3a6c73a824b1be629ec4a18e4e94f707bc0f481bb01d625024d3cef703e63b5c31a862703de00fc021803b1c9e39d477885551be614e4075894a927f0f3c0f781eb07920f4c1e081f1127e25bc70e8975805a48624b7c1ef03d620c4712493f927e0a2c553494794f60fca4a1c2a901bd24fe04886390c5e12640f781eb127e269c4a1809d12dd24fe0f7893f0146026c4a3493f83de07ac4ba809f127d29ee8ec84e6907f08e410b8a7b107d2a9e0f88eb6954b00d409d48e983de07a40f68aef141a0304537437383de07b401d802700f10c3e01b83730d3e0c3c4744a97899e0b243654a95a4162382547c66b08592a0e0a98415102b20544474a7fa30e463c209870d0431295e1948aa30ec61c74393926092c715dc3b04877866621da4aec82304f51a1e300839d0e621ec2076c23d0cfa03b410c41a38d0e))) (q (ReplayFast.packedGroup 6 0x224c399911b069a1e6c0cd40ab819207c40f99103055240b415382a32232042449f815101560c7c15f82250f42199488d823304aa094c7c283d9068a09c41468fd5021603ac4a2870f12950c7e30287b4844b02ac0f8911902120afc18f82250e161c244e0431f83e202ac88c810903e6440c18f89c104824444335842f0b2e08ca18fc1f1223207cc88180c90f42446c13b8227054e0a8c49f870f11ca0f6419a8965059b051484242bf8156032413b822703e204244e589f302964212112c9c913de1c3c4ff40ab82a203240f881f322060aa415382a32232042449f85ff0f6a0afc1ee866b082e08cc055911b044a0b3488a8a97063e23941ec833104a23e1419f89d712d2014c4a684d1021d0cfe33889d90e1626ea18fc9c713f61c2c4fc42cd84a623941ec40ab83e207cc881810902a20afc3358233082e032415385ff0f6a14bc13b82a9205a0a6c88c80050f421ccc4ec88ef11d6072c21080cb01560b3412a82531f0a014c4b582d58af248ea166c1f1222a2a5c33889fa857f03240f881f322060aa42594151819209dc0f881f322060a9c14d9119021226fc49e8151057e4444120841513c2222444986c30f3e1c2c4f38577044a18fc32286650eba1e643e18784844b15dc11242bf819209dc08489bf03e207cc88182a9205a0a9c88c866b151e08cc0c185310f6a27a438589e70d1e0ccc4b1427783e207cc88182a90ff5089e115810912fe24ec0f881f322060324154902d053644640028987019a072c47786c30e661c2c387911b132226242bb84b3008619ac112c2330666258c525875e819304240f881f3220603241178225223208ac49f827309820afc1cb834915b62652064c1f103e6440c88c822504ee00ec7c29085007e40b4084898322220904086841511164834444922d0456001411382bf0192053c028897a857f07c409b826f04e607cc8819119044a09dc842803f205a04244c191110482043420a8889112624fc0dd90b704ae0d1c88d87af07b21e8439982cd017e253a13bc1f103e6440c08489832222090408684151112227449f8005045a09cc2608347069242dc426911a844b07c488c81f3220604244c1911104820434112424183e21504842410d83e207cc881810913064444115849b09e60432112c1f103e6440c08489832222105444591d3044a444c12084e4844b07c40f991030212260c8889119082a09dc332911505aa3e1421e8645110a465c15f8225001e00fc27d84fd0bee156c3188575096e275216ac03b04a208b215fc50103e24454001843d07e2148488742779116474c442887303e207cc88181091306444411a822f0012003c01d82370662094c1958f85222a10f433e8743222e04fc280852309ca444a120c1f1223204240f991030a020894004800f048208bc1988259865604fa120c1f103e6440c88c8501044a010c007800904820cd4197813e848307c40f991030cca4454322863f223209043a18a73222d09064f38afb13dd089608481f103e6440c1168235046e094c199832b04a218fc322866b222a1c047c29111222e10f420a8743152a19f2084c22b03e207cc881893f05da042401f82a901ce250c24d82412226096431f86450cca19ac3348225222a444488c8323065214dc20a855311161d0c8e9911709ca1404380425984b207c408481f3220600fc154893f04620c94260425983e207cc8818259021109060f8893f03e6440c08482a90ee224fc0f881f322060424154803f04820c0433482ff115d09060f89111127e07cc881810904560aa401f8943223209041128231098209661c88126844b08941378137153e0b341ec4241845607c40f9910302120aa401f80e709360bb4001832506460ca411890850c7e191433280bb0a82445444285530e86465c88b87010a3e140488781ad886e0fc2084c1f1021242120a8c1f12232446c3d784c4826f09cc1b4826e82130b540f8831f222240b411581f3220624fc08489890a824464180866905fe04dc1ec82a304de13041668283168225047ea80eb1f0904de0f89111205a129c115898703e244444c48539222640b409b90b702a20ce41a2836d06d2446c4c981ad0ece26540e3c6050f6506b61fb827682a30a3c13841378456045c1a18136821307c418f9111205a08ac00281bb216e0434084834302a2120c2c38259032d05460f89111205a06ec85b83430456226c8c789130a72444c08b8137835a064a086c1f1134104260f8902d037642dc16a831f22220bb40f99103127e001408681510a7215048899119022e1b5427d83010cd20bfc27f85cd07b2161c2d285a92236120c44f813702120a8c4aa857f2476093c5a04109927e0a6c05f827306721dd43cf87350afa18ec25989611292042491d4151882a20540a8410d83e240b40e382d5063e444417681f3220624fc0a389e1082a222c2108241053602fc4a584d1021a27b435c89f30e2e0e7488c82ff07b20b34137424183e20c7c8888415111248b416a902d1d723ad40f99103127e00144d980cb05460a9c10e83d9133a0c8c45482bf048226dc1ad8353135609ac4e842d583e20c7c888902d05da07cc881893f000a14bc4d284151112222c9168893241a0b5414d82a3054e087406680cb11521b0c160838f09ba42dc4078151067e0d0c1a683d922360bfc2b2433f83e2) (q (ReplayFast.packedGroup 6 0x1ba4a1c4a52361250615582a507b1124e018849286bf1884311818306be10aa150c291018a21741ed8495006202d415080b884f3196413c493d8896074a08cc3db023124ee0129192924f139c90f8772922719844b348f7855603f41ec815f00f11a56331844d0ca21a52477c00b016523ae8fd88ac91b307bc0f48a7a915f22bc042808b1c2922be70680871c8922a6040807b0052098244fc02700f521f60f481ed14d605245f648678a6e14e4743486585d604f2431c1ef03d24822426c6d524c1207631a81ef0c7207b403c80810056119a2cdd20703f50016002808d011238340f781eb12e900160028089093b38940f7859a800b12740f781e901c2126c24285870009205e3a986fc893b12740448e24893b00240f581ef24310016002849c902b0f3c1e982690076098213ec159110209f2407c3a7075223dc07947fb8c9e1d4c34b47f383d207b45cf814515091f9e0f781ed186e2b0c0288a2c8f870cac19182328f6f10fc3a183f10c0a19f2173c02f23b90a1e14382e68f5f115c01e842c8f37288c0a28a0c8eeb128c3f0474d80fe01e42ba84db0c751c5e253843708211c3e16282c911b11576190857102b6277c07c45598aba18842ac421d864a0b1410e82668d870c843a646098c12077235cc57b0ae610ba342c4e523b20fc2302c3fb11c1165e0d88acf0d9515961648a970362089a2a9c66924d914c629c84e489bb136c08744c58356064a259c23307320c8c03243b1903a0f621bcc471085d0da625284a1209508ae144822a86a30a2c10643458da61ce219fc65305fb1984936422b84de09c445d822a848b10dc1f740a78a12251a052c0a50516029c052893f0cb2091415d8afe859b0e6493c42778bee0ec2115c02f05122194115827704210afe2c984e684f30024138826f041a0844120836704f109de1b38276857709c41378279872609de16283d8848b0294019824184220cac106422f887e0fba115c289005e2194195821082f7003c53a84fd0ae6156a053c0a5050e05ec05382e6844f010c54741cb81d6016a0d8c4d90d950426014824b021106767cb9157087245320bdc6590149042e2ea863a821308341b7820e8193010c0c140ab850e09c2053c033014b029c0f881f3220604240558669019208d4151893f054e08cc0528f8504a20f641a8825504ee08ac75c8eb511ca0a3c138836706da042c35786410caa05ec0e387370e7e15dc3b1417b83e226fc4c389a913ca26d41c382bb04f20c443f3410b952e1f1c26a89dc814f07c40538fd503e6440c05586690212032411980a51f0a095411a82a3127e0a9c12883d904ee1214147827106d60db43598a971352028c4bb40a783e207cc88180ab0cd204240648233014a3e1412a8235054624fc153825107b2009414680a7090a02d405c810706f21b2c35940a783e207cc8818109015619a40648235054624fc1538233014a3e1412883d9051a009413b829b074a40b4002885d06d602c407480cb23ee226c1c240a583e207cc8818109015619a4064823504ee0e948168003014e042c24280a5221e21f41f740a5814a042a086c7f11105042e0f881f3220604240558669074a40b40648235053609dc1198237014e042c0758fd501d2043414880b4821b07c40f99103021202ac33483a5205a032411a829b04ee08cc11b80a7021603ac0168fd48217001400180cb00b60b743fc40a7808e07c40f99103015619a408480c9046608dc11a827705460a6c1d2902d045600140018433021a443c053816500623f5408580eb1282251406587f905ba0b3402c40a783e2043488780a5890a125402381f103e6440c08480ab0cd2032411a8233046e09dc151829b074a40b4383822b1d723ad400280031faa042c0758941128a032c1c387f903960b743f988ef00b2029c05286c1028a0c4c15d836105fa218c13e410d886607c40f99103021202ac33480c9074a10e48888a8f085e17fc0868151899612d2086c1f1015610e4888843303e6440c33480c9085e421421f9115101a011c2a4923b0a9e444c0848235054624fc15383d90a5e09dc14d83a5205a08ac002810d07c6139445691f70196033407481bb216e05440758fd482a30a340d880b6821b26144de814512bd03260f881f32206010c01d91111f0a032421c819d221d03260f881f3220604240558669074a40b40a88043222203240868415110a0b74117823700763e14001805b01d63f543db817a833b07c40f99103021202ac33483a5205a05440219111000a249c242803b1f0a0024219843d080a194488a417b83e207cc8818109015619a41d2902d02a2010c8888005124e1214064810d082a2224412888505ba08bc11b803b1f0a4214004800300b603a4059819d035642dc0dd817a844b0ccc342826882a3032408481f103e6440c0558669045e010c8889085127e14bc29c91130daa1cfc39d833304e60e5c26040c983e207cc88180432222421400780ab0cd20424002829b04ee0324297853922261b5439f84ff0f3e161c36191a311dd03260f881f3220609dc14d803b1f0a010c8889085001e04240558669074a40b41158005082a222491680cb019a03ac0dd8fd5216e091420a8889113a00143a440ab845607c40f991032232032414d82a9205a09dc11380ab001e010c8429111017606ec1208889216e) (ReplayFast.packedGroup 6 0x5646ee87630cde04846ad820b0d12313c04080511c0505660cb89bd023603bc0cf81ef146607b456c81e917a2077c0f5894f13a2036c3dc81591ab60b040e287ff0c1e15ac4988d530f2e1bc46af415983d207ac0cb894f13a2277406d411b81de067c0f78a3303da2b640f48bd1032e077c0f583b706260c8418c8915132233b44d980db0bea046c37986f70bbe354c2e5856b0f2e062c497809b013a232464686ff09921a8c6ad411b83da2b641908991062624544e9863514ad03be0f68ad913a618d436d80ef06260c8448a8a57132103be0f78a3301de323415c819f03da2b640cb81df02b2185c30785710236264425e89bd077105661e4862f0db607e46af879d03de28cc0778c8d01360ae40f68ad913a6065c31a81e903d618e42a18d4502b218442e485c50a7a1bfc6a9804700a20fd462784710a5a1b5c0d1415983de28cc0f68ad901de32342a18d4501360ae436d819f03d22f440cb863503be046c3f2882d097a01444408c4f02b221dc0de89910f7a0ee20fcc1ef146603bc646809b057207b456c81e917a2065c2e581f9132215c419088bf037a203a0fcc6db03de28cc0778c8d05720eb46ad87bb033e07b456c81970c6a0f3c0ef8763137a082c3448c4f1a8a0c744d283b881df1b6c0cf81ef146607b456c81e917a2065c31a83cf06ba177c3dd85cb03f20ed415e82c1189e356c10586a31322353c2b884c3013a03cc077882d037e22040ac41f986ba177c0f78a3303d22f443138639075a356c3518d4f098602743748abf01ee02f406081f88dd307bc519835d0bbe0eb46ad86a31a9e067c4178124875b172c3dd819f03de28cc0f68ad903d22f440cb8635079e077c0f5827d099226443b189bd0cde210447d88fd12b61c143ff89df0626313c48a88771366351406d856f0bea21c21aec19f03de28cc35086ab1ab6353c04e85c906ba20bc079435d83de28cc3138639157e1ba405e84a503f312d46a8419f832e07a45e8816903de28cc0f68ad9075a0ebc1b0819f06ba0d946468ced1abe1a846ad86ed00a207e462786db10511bb60f78a33099207b456c863501f614f4382856b0ae223ec6a989910d8e19bc4b541f9991a33b40f78a3303da2b644e9893f079e0f4c023805100a601246278d45240a080441d826903f2068c3768eca8e571e5c261872a82430b04264812093b307ac0f78a1716ca065c15c82c116921a843d849d18c4e0f043d949a38d3e26123c7c19713c2253c36d81e903d607b44b889d101b6268c0f481eb16320e3c2f481ef1426264c31a83cf03da1e044c285bd0f1e2494496929112b61e9c38387610cde21045b3868b0d12276459b49e1929e1b6c0cb8635079e07bc0f481eb03da05c40bb8a0f12da29244e880db0eda179c1c189d716560d643c88925125a4a444ad87a70e0e1d843378841164e1a2c34489d9161d275e0f681eb13451bd60f481eb032e253c4bc89d101b62c941c088350db6077c19d89870de62d4418c86f515a51ec60f481eb170605ac5fd405783d207ac0cb862707821ec406d8635079e1d8441a81ef03da1a2c344808113c2275c0288057146d27860f481eb167e05ac5d449dd93aa27724efc051063a03ec0cf87fe93bb18d41e7876103de28cc0f68ad90d161a2462789d9810201444ebce0b0f42381a4eac63907a61d4c36549d18c4e0f043d8871f029926460cb89911ab9177e0cb81e903d6177a4e7c3830f4d26460f481eb132124560cb81e903d634345df816d16a518de3a186368d4b1a9448a431f8f121e1c369831e9397126c8d2419783d207ac0cb8e9a93931b542a784fe938f193c3a986908ed7193c3a986928d0f1a1c240420384061dac3b48c008407080c5e8486f96aa21ba4e0c1eb03d207b452485670ae22c8c4db8b28937f1f3c0ae41c5838a1324160880907720684382812b0dd206ec0ac41c58582071213ec2c10ae20c841b289bf038b07140df827c937f0d942e584c9058215c41908809037a02b24dec1e917a207ac1c7838701b626cc68649a5825615bc4d249bb8c6a07a418e831917522ef437b8876935318d41e781e9127224c43d387070ebe1b6c37889a8936f189c1e087210f6926d60f481eb06fa0e0c5e287a59366036a3c9c1e903d605ac4d980db03de289426483570c6a077c15a8aa313122ffc3c386db1e8a1e4c49787a5119126ce31383c10e471c8c3da49b18c4e0f044d5c7b513421eca4d4c79317fd2696029815c93471bcc378813c93431b4c3c4499d8dee2dea4ccc1ef03d228741608bd2932b07a40f58bd502da2da23c0c1e903d61e024c9c1e903d607b4528816d14c926465c2816b17f926260b585cb17fd20d60f481eb03da29c40b58a58839b051418988350399261e0f481eb0eda1da42ef498583d207ac3b387818f022f5a342c00f085a060c219852f0d0925fe23884d909a61aca1bcc4cd06f107862fb8554829f07940f08539029d25ee21b89f092ef007c011848892eb174c0db496b865e1bdc3b149698afe14b24b2c08b000d25860f9800691ff023c47f495f811a129424189431136012c2c14563894a0a7c2b144cd885e13340c1414d8d9a05324aac6d30f15253e36787990f1125360158402929710fc11f890f0cf625264438838861f133c36542e7852e196417384950d620c3c35a49458cbe148441b406f889e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c3c787630cde065c49f81ef03d2077c0f581ed02f205dc5078a49164e2c6c3df82c1099221042b7805311f6256c382886901f6111c01080071106067c43885bb1555067e02b819703d207ac2f385e301b626dc591415983d207ac4ca81771651046e02b8635079e1e3c3af40f180ae18d41e781eb01e22da43c7820a81e3015c0cb8635079e07a40f58177165227841054057832e18d41e781ef03d6015c5b28a1701e20af41608b3f0f62046c4c8820b0d1627543b0411b80ae03c40cb81eb16ca07bc50b82c10f62056415e8b3f05662d341da81e9164a07b452c83c10ae2046c0ad8145112e2d6208dc05701e227642ef81eb03de285c15c8b49032e2d9416087b10d462ddc2e383af103217c408d879482e706ec0e1897302b505660f581ef142e0af459f81ed14b218e41e98053033e2dc2078c1e903d6015c07880bd164a07bc50b80c116f204963138639096903c6078812503d6015c5b2819703d22c940b9838103da29640f78a17127e077c1e4862f02b21d9419d879d13a2036c3dc86f513220c843ee8abf01f2062e024881e82b307b40f5805714b207bc50b815916ca065c0f48b25127e05cc024816ba40a24fc31e415981e204940f5805716ca07a4592838103de285c31a83cf03be03e43828159031626443af816b056a253c5a88ddf06a60ee20c5c1eb03de015c50b812503d22c940f68a59079e0f042ae8145060e2d620acc1eb03de015c50b812501f22004948870516ca07a4592838103da29640cb870702b226442ae8145028e06fc5ac8b7f0f4e1cc406d415981e207ac02b8b6503d22c941c0897903be05ac0d083b906aa0d4c5a48b510d4e056438c818a834307ac02b8b6512f2065c0f487bf0f72377c3d880db0eee1a740c5c71f0c9505ae0f681eb00ae2964189831916b22d444d9815881e304940f5805716ca065c0f48b2502e60e040f78a170bbe05ac30585c70b861bfc5bd811b1362036c3c3818b038a03e440081a1252203c20e2c1ed03d629640f78a17127e014c0248b7114d20fd478d41a1823607ac02b8b650bbe0d643dd81e9164a0e040f68a590c6a0f3c0ef88030e0a17c41dc879106421b6c3af8990831726c43c381e903d6065c08d8057164a06ec745416b8bbe05ac08dc7650c4e0f040f481eb032e177c02b811b16c905ae0f5805716ca0d643dd812503d22c941c081ed14b2065c31a83cf03be1e54492892f12624a443ff831306420c645ac899116a226cc06d85f50f4e2324383856b133a1d7a092c1eb00ae2d940f48b25070207b452c81ef142e065c0ef83d30c32184426184c9097e1bfc3d88b790d461a7c2ef81d7024a1e5449887ff063a0c8459f89910d160c3a092c1970c4e07a40f583c10eca046e3b480ef8f66036a02bc19703d203bc41a816b0236049402b83a9067a26d44c885710316177c4c481a9125622040ae819701de05ac0f481ef144a20d408d812500ae0ea419e818b1312177c0d4892f134a2f8c496895b06fe2ee41be8bc5008e01445d4821d0cde1a3442087b08317065c077883502d6046c092805703d207ac1c180db06fe2ee41be8bc503de28941ab818b0f62068436e86a703d2263431383c103831ecc3da872f24d90686264809b04f62164411870511e603ec363804700a219bc10e8ba8831707a44c686270c720f4c1e0869d0d961ecc17e87b4824b07bc0f4819701de05ac51281eb0f7e1eec3d88bff0d3e1a845f580b7013a374a08dc1ef03d2065c077816b144a189c0f583c105720b0436e87b10d4226ac0f781e9032e03bc0b58a2505821ec40f582b90dba1a8c5f586a11312177c1ab8203035224bc25e812480af07a40cb80ef02d60d5c41a81df03d60f2431780570c1a183c2b3856b0ae215bc5fc8bf713222f8c4db89bb01b61ffc4d48765130e1bc43ce405783d2065c077816b106a07ac08d831306420c645e28991177a26cc06d81590bbe26243c38987035224bc4929291031617b45fc872900ae1e4c3d8418b83de07a40cb80ef02d628940ef88c909921e9c3d8870700ad056631a83c90c5e0ad437989550f39046e0f781e9032e03bc0b58a2506ae20d431a81df03d618e456983b9025626945f1811b02b2062c40489890b92171437f815d17ee1a7c02383f50f6211c43378120833f1a34365418b817a07a40cb80ef02d6189c31c84a9096a2fba0acc1df01de0d5c569811b0ffe24c43ee8abf03de07a40cb816b144a189c0f583c1034203dc305809b013a1b7437f86ab0bbe1e543b287b30405046e0f781e9032e03bc0b58a2506ae07ac26184c90dfe1ec435186dd01362572077c19703de07a40ef81eb0c720f4c0f68bd115b228cc0cf80ef023605644c887bd0ae207044a789d101b60e3c0e2818b1ab506863ee8809157e068407b41c183da2b640ac89910ae21ef408d819f03de28cc0f48bd113a6065c0ef81eb079218bc0fc8d5b04fa0b0426481c51abe0e3c0e081bd07160e1c3ce80db0aba32c448a8777008e01440298c4f1a8a068c10e41f983d22f444e981970c4e07ac31c83d3078207e41c780db0d961ecc3da83ad8cc20d76369926083f307b456c8159132215c408d80ef033e07bc51981df0c720f4c0c5c18b0cde1b2a0c5c7bd10221d446af89190d421ffc15c8c8c82b3046c077819f03de28cc0f68ad9032e18d41e781df137a) (ReplayFast.packedGroup 6 0x3bc1d782b9168a1a8c3508b5f0e561e02077c1eb03be264c0f78a1303d22c642f480c116ce0e3c0ac84c30236268c5af40c1858213240ac40af832e011c4a780570b1616240578f36815b24fc0c5404783de07ac02b8197015a05b4509817513260f2431780f90b7a16ec2dc85890f022d8c3ce80c100a2011c59b40c1832e015c056816d03d607bc50980ef16ce02744c9815b017a03040928b60808f07ac5af897103de284c49f80530092011c5ae8a6903460fd436b8f1082b707bc0f58a1309920b041a0404783de07ac50986350c72011c029925516b903e60f781eb00ae065c056816d142603bc5b384c9058217a40ba809d13260c842b887bd127e077c30e87e9031605cc07c40ef83d6015c0cb80ad02da17a404e89930ae21ef431381e903be0f040d0815b166e067c30e887111921fa43e788a7125e05745a281bd16be1a7c0d480ef0f0105760d081ef03d6284c4c983210ae20f3c1e986a10f0207545a7820102ba011c02982690d1a2d720dec1ef03d6284c31a86390572027c07d8489008e014c1f08b5d0d1a11c20d4c1a103d61a8c34f81d70f2a1e020cfc057032e02b40b681eb02b62cdc0f78a13098e2d7434680f082b7065c02b816d034207bc0f58a130bd202744c983210ae21ef431381e903be0f040cf84c316be1a7c3c0815b01df1d943b380ee82b705b40f581ef1426077c4c985e90342067c2618b5f0d3e1e0435181d700a20af408d8795037a24ac440815a834307ac2de85bb0f021a7c5af419f80a20af40acc1730c3a1fa407c411b83de07ac50981df0c22130c5af86a30d3e075c3c087ff12621e52056c09d032e015c4c983210ae207bc0f481eb143a2c642df811b173a01440ac80ad098613245e58bd302f31a8c36e836101361f920acc1e902362e740f78a1d013a015c0cb86270782056426184c917962f4c3da87b30d3e26820acc99303d207bc50e805103d62c642df8981064215c43de862703be0f2431783c1137e24c447e861d0b2206a43c0879d0eee055c5e980f124c219843da41578ce6210208dc1e9130207bc50e819703d618e41e9811b13320ae436e86a31796130c05681570d95046e02b81e903d62c642df81ef143a02740cb8993064215c43de81df0236036c2f3812b179205640bc80ad0986132425f8bcb17a62f34351869f152e1b743c08bb306c21e541c68af2815b065c02b81e903d6036c0bc85e7163216fc04e89930ae21ef431a8627079e077c1e4862f078207b4464892f03521e043ce89550f161b5c05683070aae08120bcc3c90c5e1d943ce898482b307a40f78a1d03be19bc34681588257014c263886e8237015c0f481eb163216fc4c081ef143a02740cb8993064215c43de81df023604ac337815702b317cc5e941578c4e0f0434087b506ba1eca095c1e9130207bc50e863907a604ac3658bd28257189c1e781df07a60f04264861d137e1ed43d980470da6099c13486690e71046e0cb858f00ad03c631c83d30d95027602b81970c6a0f3c0f781e903be07ac0f680f102da16fc0b88a1d14ca2f5404e812b10ee1d8c1058bc90cde046c5e9856f0f7e210447d89a511920c4c2f387a5122904ae04e8057032e03c40b681e902e22f5431c83d30256266434586ca82571b6c078819700ae05c40b681e917aa275c3c083650b7e1e5c496895b124a4a440f5894f13a2036c4c285e7013a07bc50e8635079e04ac1d487a70e0e1d84337868b02361b1c5e9412b8db603c40cb805702e205b40f48bd513ae1e041b285bf0f2e24c449781eb129e274406d87b9013a077c3ff812b07122452095c1e9130207b453281ef143a18d41e789a517921a3c3b08727131d027602b819701e205b40f4817117aa07b453281ef143a16fc1e781df03d60f045ce831d057a014404e86db129e27444eb80db0f021ee44c283650f2e382c49887ff071224541b98302813b065c02b80f102e207b40f4816d14ca07bc50e8051057a2f544c08635079e07ac3af87630cc2046c09580fb0136027436e8bcb0d5649843c087190e3a1c6c3698203040a3a2a095c1e903de28741e786350ec6046c33781ed14ca014415e831d100a1c1444088fb0d8e2f4c34481791791046e26484c717a61a245e440f180ae065c31a83cf03de07ac0ac878f0ec603c408d8993142604ac0ab84c9098e2d9c3448b5c82af07bc0f58a13166e014415e819f01f104ae0f781eb14262cdc028831d03d22c641e786350ec619bc0dd81a116ce210447d812b02ad06860f781ed0d1202046f3419f83de07ac5098b3700a20af418e83cf0c6a1d8c33788050e0a220447d86c716ce1a245ae81798ade057208dc3cf0c6a015c3c787630cde046c383819703de07a40f581ed02ee283c524819f161e0c7415e805102f22c9c3448b1b0ade131c0d0884f048606fc5ad80f8837f084c0f481eb07a60f0405e829f055e2c4a0d0c1eb03de07a450784c703da29242b786270c721c1443480f9088a02f420584a7096e2c7a0bcc1e903da07ac0cb805702ee29240f78a0f00a2210447888fb252205e44e080db0eda273a0bcc12b063a0572078c19700ae05641e786350f1e1d8c33780f110ee05e449f81ef03d2077c0f5899314262c645b38b5d02ea17a43df82c1099221042b7805311f61c1443488c901f6111c2dd85b9004247820bcc3cf0c6a)) (q (ReplayFast.packedGroup 6 0x40ac81b820b03e614bc8df863d0842228408a83d509fa405c2c3864d097240d425090310a9e40e454e900a877314041da81f100460ee41ea8447a04a1116047881e877307c428085090d360f54810802303e20dca1dad0370a1240ca1c0c1f10d3609f641e83b884cb0ebc1da903d03e21a6c3ef827d04ca031213ec3af076a0edc81e81f10c7a0fec326802307e210cc34d883d0262121431f8381085e00f47b3890906e609f21c0c54f20de0e0480843b9847224241aa856c876f0ebc1da81f10c7a04c41fd8485076e193483180f9052203147b188bb055e009416380b4876f193401181f10c7a0fec1f88437209d0ed681581f30c7a1a6c1fd83a92062193481a80f91eb6009401e8223202e07cc1b98643002e00747ad803d24550ebe816833d20990eae29b88da86db14e41b643a983e618f490584a108220e9e326843720690e8e062918704c90e36296857f02710e2e00e8f5a871308ec1b2438386e622d4462437f85f60dfa1c0c02303e20bec326837f8d3607c43ef8373043208e411d8f672046009401e822286fb057c03f4373811e001a1b6c1f111b50d9617d821915ae1af21b0c02d027d0b8632682e120d90d6622183f086af08e4484821706ab09d41fb43418b9a18ea19ec02303e204c434191d4864334c410b431f807a115c217431d8a9e13ea18cc47709cd0c3608a87ca85c308ec15ec56d056b0a6c06242b3811e2332140c1fd0dc219f213ed02304ea05ca13cc53912f5099614d831684c710dc53642438b26475210ec23b086e1d12105c50106290816138820391760d3a100c28d0cf107e62d7804683cb48ec91f85790851077e09c92410281076e17084e683af023418641cd83ca07320eac01d0f6d07160478900838702343ba417b808205ea098c0230261070601a87fc837f07c451841bd854e2a7a0d4c7711305068e15182808343009434c419f8cb629e20cbc661138d062e330876a830f00fc40541798cb600d429581d282ef09941e6826282eb0a2c13c4173805a239a0b8c6611019015e1cb8056819319ac064416f8cc61eba0b6c3a30c1105ae335818682bb0cd447a415b8cae23020acc65f1659055e21b812b94fe19f2090cad10a6e248208dc5870a5e13fa07cc01d087e0fc2077c3dd0cd6192a06dc43708fd0306253829f112902be2da861f0b6502b62a08412813f17443ce409d86da1dec3ce40578efe17ec3d940478c4e07a40f583c1032e02bc06d89ab03d207ac0cb80af01b6015c023817702e2027c04e85e3164602b44b689d10eee192c3538270815b189c1e0872d0f69027e3b289d0813b07a40f58197015e036c04e8057008e05c40f68177149215c40f78a0f0f7a189c0ef83c101820e9c1be8b1701de027c5958795125e232425f8b1f063e1eca04fc09d0f7a065c02b804702e205dc0f481ed03d629242b880c1074e02bc06d837d162e03bc056885b075607bc507896d0c4e0f0407c8b1d013e1b7435381c0813f027c13d40f98d5609c2077c1e903d625b42de85bb16562c7431383c10f661ed439786a4818307a40f58197015e036c04e8057008e05c40f6817714920c842b881ef141e25b43de86350c4e077c31c83c1018203bc36e8355015a16f42dd85b916562c74590869f164e0484337867116361ecc3da83f50d4a199c23340ad926207a40ef81eb0c3a1e540568b2a81df07ac0f781e9141e077c077861d0986132458e86a3164d03be0f481eb01f1030604e819700ae011c0b881e903da07ac0bb8a49064207bc50787bd03be03bc36e80c101f316f42dd8b2b0d562c72060c19703d607a402b804702ee077c04e87bd02e207bc50781ed14920c8407786dd015e036c2b8896d0c4e0f3c1e983c101822cac056887112b61a843538b27058217cc0ab88090cde2c3c1a987b30f6a2c543bb82010c9619a413040ef86aa0ae43ff40c1813a065c02b804702e207a40f681eb02ee2924190857103de283c3de81df06b21e543ff892f05820ae44648b270dba130c3518b1c815f02740cb8057008e05c40f481ed03d605dc52483210ae207bc50787bd03be1db42f38383015e2cac2de83590f2a24bc49888c90ffe130c26482b9163a2c9c35186dc815f011c1c180570bce1db404e819702e207a40f681eb02ee292419081ef141e1ef431a81df0c7202bc2dd85b9163a2c8434f86ab164e1b74160835502421ffc337867112722c6c3d383f50d6e1c242338b1f082e2c8a057c19700ae011c0b88177015a0e0c2f3876d013a07a40f681eb149215c43de83cf03be0f0442492910f4e1c1c3858307162d02b60f581ef03d2283c26184c9163a1a7c5934047813a1ef402b819703de07a40ef81eb132615c41908047129e02bc0b685bf143a274406d85e70256015c0f481eb032e011c32a894f015e05b44c089d101b6179c0f78a1d0b7e1b6c04e89930ae21ef449f81df179202b426188c90b32165423989171e6e2f3436186d103b6192c20c8f2a815b015c0cb80af02da07a40f58047129e274406d85e703de28740b785bf013a264c19085710f7a2f2c056817903d207bc50e81df17a6132443740ad83d207bc0568a1c815f015c0cb81e903d62c6449f81ef1426264c057804902ea05aa057c1e903d6065c023894f13a2036c02b8b190bd207bc50986db013a264c19085710f7a077c05780c116ce) (q (ReplayFast.packedGroup 6 0x16ca2efc3fb116616ce56083f0897b14ec46d41c78e760e740e344458a9210ba0d6c659035909e604784bc835b09e40d6908484f309e40d686a484f306b432a86570c9a445c88785df222906b613c869d04f217c401186550c9a428484f81ad10fe474c27786a084f309e422281150cae452a222c279004607c4222869884f309e40f88539022616cc32b90d484f31a9c0f882788d4f07c432b86a7004611e2353c64d22991a9608a91128d47044c85b46a1822641d234fc3290ec507668d680df04e6181c1ca81d88d3b045484e44798a72207c31e920b11660e9c23c84e88d3304542e1468f853626ba346c34904e51a2e08b90a88d13044c83946838b2a1a0625091e68cf314e446246778226045487246738a12236a306c1150c1919c6089907c8c4b142430ec59523a9186629888ad231e14e4428460982261822277c50909dd185e4518af88c23196432b90b88c1f195432691668c1b044c83d460b8c0e0762304c64d0caa43e22f9c11522bd17c632b90988bdb044c86a459b8476166c18b45e98a1242822f3c5090a61178e04380068bbf10dc2e5c5390a12248410e45c9a16a15fc80b45c7a06e15fc88645c59f5615fc7e941ad8a1206b22e1c11321b116de08a914a848b16dc12245bd970207f22dac08b103d16463a0867c8aff003c1f64543a40a138e11d883b108e12fe0fd8355062d125e07e80b0888f0bfc11a44438226436a213c53923ca08721f6c9a70c7e0aa41d281871336049a1dbc231046a0c9413443b585520312140c23f05010e0e29c8382875f10e420843a98a12076e2ca808f03b5036e21b844301b50e9e29c8414874714e4475853087170a44278437f8b2a0dcc45a84e2843b14e420941898c3e18a42aa409f87b2344c31a855480af015c04f821d03110dc624b863a85c317e4597421d80860872132c52f0191087631f87c310ba0d9c17541e3886614bc0b54189813e015c16b86410c9a062408a82650a0213ec297854f0a8a1d7410e802303c60b840f8864109f6153c326906f06fe40420f1c64d208a410c8238743005a410c32181e3002a05dc7ae841f047e10fc630421d8c8640ac81b90352072402c1b2823d00ea3d6a0c4c0570c9a0b5c1d783b5031207c4011821d20d214248364361847608e47b34337835604ea0f1c64300e9063631585d5116d06268228509208104a6058891d0171027e02b818d0c9a078c08a86410252140427d84fd0bee161c297829110ba03141b382a3013e19d43be80a505d60cbc2c8855b0c621b2c35984851476062480f42d5865a0b52094c64d05ae0d840f1864d0522217406288bb06ce0a8c094833686db07ac0f780b0866f18fc724903507b210dc25087c300760e2c1ac420b86e20dbc19b83c706e20dbc08780b083c70b5c1058501076a16d432681e320d210dc016802303e2190c22290210226214c0d5803b02763d940aa823f03fa01743f7883a83c7193401181f10a1241b40f188cf04ea465c06d848502e6111a105c2d70c9a082c1b0d03120ca418c0f888cf004612fa105c64d041607c4011836d0a85082e1d39032831b015c10583b70a02063414880c51176080417583cd055d0636320809f822a13ec27e85f7052221741b3809f06c216c40c682eb005a0cb409d43619172174c35980b9016e009421342e1847607f41d188388417015c16b820b076a07c4011864d05c21424820821d20d10b8617090448417015c16b864d041640c481f906303e2008c10ec23b07d9082e32682d704160cf4820821d20d1082e1d4902a80af190c105805706c2010c186857e8b6716543eb43b9891e041c05a41b5805a125c0da80b886c3193428086410b7a0d840ae83b9062a16cc27e45bf911e104a2dec1150afd16ee02187ca8b7300b40d9828d016116d6832850920c115fe826850920a115be1d08736896f0a9c11a43378172135c058422987220f6203bc235123e08c202bc20b0c8612dc03b8056843f190431f85450d7213ea02bc4b700ae082a094c02303e218f434d83fb07e210dc21c8f6706e615fc81140578c9a190408a821f09fe0c54321863f10ba03143e580570452029439f8337004615bc094458f847e075219bd0312016163c2a09038843f0454297864d0b6a02942c78129814a1934016856b0c860a4406287cb054e0a8c01d821f045200b48df81311162121405a80b9084e06cc09486b307b21e3419b87410dca41944bd906c8b6b193408a864106c213f40ae85b38af217dc2ad85918c86190431f885d018a1f2c02b82290e6d163e818897b2069162e1c982348b130f6417f8251046515be825856f201d15fe01d86248adf1504837843709420d620eec39f03b915ae0f681eb0271159e163810e898f1514229816a85330a6414183d8896f082c263904d096e008c0f8863d11b60fec29783f10abb10cc0b544c7841612dc01181f1098e4184326854384c641a2263c20b096e07c4321836d0c9a46fc31e906323a60fec07c8f630076214c277901e86db19341b6802303e2098c80844bfa37a465c43a81fd07e219dc37344bd8b2a120225bc2130c8618fc81984b71576214c80b859509ce22ac8cb81c523aa10cc00183f0896f40cc81883a7a01614e427288ad231e0e9c20944a984aa01fa105c265041614041ea901b08ef07c434d802306e5082e1dc85010c82) (ReplayFast.packedGroup 6 0x1a822f4c4a10821178e31e84370dbd0fa63b883e88b8b1e6435a458d8f320a4435a450585fa428a090c43702410fa68c7918708221ddc10b40f1934e0aa4093818704de0d241298aa88007000c2f184790007000c07886aa863318f418c881e87cf0a2c33a414f837648e2001c003029e0f9c05283e887cf0f9c2ca842687d30e0c0a7422b915a463c42840038456000c1f4814e845702940a7853906fd053e0a780f10a863bc415d9110829f053c0f8876a829f053c078915a829f08ac0a780f10a86004c2a991368a070a8c3e2422b886a008c01080f10a8608aa21ac08f03e707cc40f422b9de208aa0a7c355029e092a179c5730e750ab618082ad0469053e2f48355014a1a842e2871d0a721c6425e83f90c7a25ec1e182f30a12141428187bd0ea2482c409858d122e104c0a78435119117162f483550d4214e4052801311b625ec2848443034a17122f8c433043911e605284788bd303c41aa86aa8bc702941f4c5390c7a236c90583e888ab00842f14355814a0d52126c665049910ae36687530df508ae7f5822b22210b361d28187059a247a1f4c3e704390ea629c85930d010d562ca808f23aa1d748d0430f8fbe12fa167c5370d0506d6250856881e3137c07841b1a30e46f425f40f1836a198c167866b0cce0c3c2ca80a523aa029407881670a86003c0478595119e1a6c31e91a5234246f4459849b090a121c1f484e90de214bc215835504de1ac416481b086ab09d41488b911fca08ec7f7430f84961c7438486a10a761a92167c1b50cc6199c18780f106aa0b3c3cc80a508aa008c1d480a50ed645b222ac76b22310b3e0da8543001e0b3c24283b9814a023c2ca91a086ab02940da830f0a86003c04785950c3a46842f484850f320b3a187c1b50cc619ac052870908861a6c078883d0fbe0d5435141b5836a02943ba41b5836a1db435041b5861e007401180210a86004c936800f0016192c0a684f50d463adc7c28fd502ce1154148885d117606d41dc809d069e18ec35783c70aa20c7c2cb430f861e029400783730ef90a3e147834304e10c3e2a18013014a0534936824b0b8a14242f88684859f198c33386b50d5a0b3c0d8830f0dee1b2a25cc59509711a9617d86a48edb02942a1871d078612f42c9850904961db42e2477d8b2a22d44518acb09711dde11b8b008eeb003c2d747718d8a1b023b6c01324d51c1e3cc8707129d0ec63cc8702850f0a1c1d844f58a86004c32583e100160aec145811309e91dae2ca83c28d4b164c4c586a509d113d631786390c4e0db4138849909ea13863bd86b481e3150c15d80f109c11da684a8767851625f22d7c63d116616ba3aec3e9103d13862a183e100160aec14584e08e8b22cc27645af918a1654047874489c318bc31c836d09c113d615d84f50c5e16ba397c59514be09e227ac2bb0782002c15d828709e91a1639786848b230b5c2c887008b6714242d947458a5e272c0c142bb80160a1c145820d04820aea3a0c50923a907e61e0862f07920d3c0fc4731811a250a397c59309362982396c6670e57004c936472984ea0a6c2cd44bf847612fa393c115022643da38dc08b03761c6c3ea445388a61d6c3484181811606ec0c087d4838f071c39a471f8226420238ec11321bd1c6e90681528e3346fc385c42113151c2608990c689eb0d3c02340d792de035a125c11321c1083e3a987348213166424040d782122db412580d70466083c16183990f860f62259c4f50c950936566824d041e12cc10647078f060e5e1cb87b48e0b08ac144836c8dff269c15481a88def188c318855708551bd638186fb065e258a2dac1f30b690fbe1fd88a111ba0fba378c0a506e642da2a1c5430d42150c34e86550bd21bc401181f103b51bce13a86748c4b07c411d86248de3150c32c90848ddb07b431783c903d60f3c31a852d10c91b9e0f991e08a8704542a1457f853e03322a1c57f0a86196488946dda09a045c80d448f803a10fc5344371891e0dc22bfc1150dce023c2bf854303e2008c90284e30c9a457a2bfc54322721b9c2a18ef7035a455401181f10afe06a4826829b0db91b9e2a186988d87193480246258fb2063a256c4ad095618ea304c551095a060a2e4c3fb1142237423f45438b92029431285430cb21a8a2f8c3190c79172632a8659222e150e37285430a120c640f8863c8a8719542a1808f0b8b044c86e4543804607c42e28655035a003c2a185c903e24814271860e8b9345142ca863f0dcd150e01181f10b8a195456385430c11171e284833c8b8b196410981130be21714047808d0b9117162f881130d86171c28486550cb21bb427788ab232e1bc401082130caa19642e246f184260fcc24385c58b8a15fc02b46ed842619642e445c78d8617c410986550cb2171a361c0a50d86165437446c3822617c432c90b68be3044c32a86590be2023c04680890afe1b0a2f8c6ed004607c40d6800703b617c435546ed8226195428486e5011e02342bf90248dcb008c372431980020fec459831907e51ba625291a48dcf18f44598acb23491b960f8881e8dbb12940414589854616221aac23b062e0d545c846c783da0f240f583cf10c91b0e02b8fa88b130a9c2c446b7908e0862355c11321ad1a9e02b8fac8303209c0c046a59166242a2f8c63f001e17c222ac54908aa10ba2f8c8b51106)))) (q (q (ReplayFast.packedGroup 6 0x104c20888b70bde1aec0e6826d06b6166a070c169075a014202ac0511de237cc02a80e082d3004425740558da60152070c0510da6024c7788df303de07a453d83cf078203840b4830310ed05a636980930c6a189c1e781e903d60f0429785550dc60c0c1e783d304ce07bc0f588b70fe61ffc4188169047a3bf20b4ce951c3e006404385be81c30144369809301c221dc02886270c6a15541ef83ac81c307bc0f48a7b079e0f0418140938c6a18e4237891308d1015621e84391dfa244c77640519be63bc40f781e914f618d4313855b00aa211c73a805110ca3b5a028ce7503de07a453d83cf07820c2c78181ef03da15045178ac91dae014410c405583de07a453d8df3241605ec43384150826126c070800f1cea0f3c0f781e903d60f4c0f6879b0e220134029805514de2a3412f880b10620014049816911563852433ce750a823c0a0bdd20b03de07a453d83cf07820c2c0bd81ef03da28bc5648053082505ee90581ef03d229ec1e783c10616189c0f588670dc623bc475841109360384007817b000a202c00e88e70a82229c73c486790ce21c473e48ef9cd2150475648eb83de07a40f581ed11d6282c5278a63009a05a440548eb83de07a40f5804f00a6202c5088169143512be31381ef03d218e425780e091d338bc00f8ec291cf07bc0f58019003638ec4188ece848f091c8c248dd9192085a46dc0031ded234e25284b8919f165445c48c9a30e1f323ffc8c90ffe3b8a466c88b08421af2464c239047a3b1a463d1d3102523068c7880c917f008c0fe48b990fe13a245bc635079e18e41e9846f04ce1f9a329c3cf0792192c525865291631b5c1ef866524c1194e329856a915707a40f58194914f07ac0f6852115490ffe1ff84fc912f49b40fc449f8942127a44ac44d1055220600c880a90ff001c45a487d8c6a18bc29681eb03da04ec01986ec83f3189c0fc45bf800e16fa43bc1e903da21dc5618a6702962b7a43bc8771a2a051c5e04877829205145f048718a721504799486f890622743e848698c4e18e425881e9109223a4690814517d9219617d8f0281db1d0c07648618d7a1084409485b8822001c447485983d221f45e1484f83de07ac47748498942129472c4841894610423fac62703d207ac317819503260d342d547e9879e0f241e983c115c21fd472e4747901620ea35bc02303de07b43f487c9086646f43a38080814b029435b478f814a1e3a1d5c0a5075520d60528a3a8ce702943394319814a0c6222ac0a508a91c6605287188b5f02942d74243814a090a247c0a5091d12f605284bc8e8302943a043c3814a0f0a38dc0a50e3516260528588848b0294122482f814a25921bfc0a506fd076e05281da86e702941b94383814a0e0a159c0a5056520b6052897a905302944af481f814a207a0e1c0a503851cc60528730904f02948ea4823814a469240cc0a511b51096052842487f302941fc4817814a468210ac0a504291fae05287ea8f9b02943e647c9814a1f223e8c0a50fa11f5605287d48d37029434d4813814a46fa408c0a5119d203e05288d28c7b029431e480d814a4842405c0a52409001e05280068107029404147e1814a1f82402c0a523ad0606052818090070f84400c6390c5e2df22b5c2eb0ad51ffe11f823d1d611fd605287f48ffb00cc174856a8fd3029453447e580520ba42b58003022a3bda3edc0a523c11f662928493127a18ea292c5250a5218ea3ebc2d102210c4618882de8c5714cc8be859921d514ce2ca859321e506de32c820c81530dd405485330c5606da299c0a90a651f3e91780c68f870c0c183866904611d2e1818447060d1ade3a586b68bc719ac06b41f183e2178a114c32304511efe3cc894f0f0a17ec2e685ac8f7b04e409f85d9036d1eee331864a8f7317342fd863a84db006c11c826d03f91ede2ca859922f11ec63d890c50b2642f23d8c599225d1ebe01b88608f4b1e948a3859921991e962c9859521a51e5e2e785b08f2b18a42d5460b8ab2155c2ba842c81c7037c30580e2845b00fc11647938da2003c27d80090cb609da381c6d109f90b261cc82c907b1160636787030df61604197876081a702cc26880d3116d098e01181f104c51e46368851f09f51e3e21e87da8f1717342b985f70c7509de13b81d28e03246c38047878112121c240476f8b261dba13bc40904ee13f2085c1d3080a15cc085445188a22b3c348477785861dda374c1ab0251162604686e8870f19a42c441cd870e07322b1c08d0ac505ee36b817a8b1b19542c640d78076035a229c66308a51a2e3459076895300ec254424d8ca6093230ec64f0c390ab633482ac8857193c21542bb8cb20aea08fc3df023d18260208608834300e40d047818056231a0cfc6d1033d0c7e331831e8eff009447b477783360e7c15747758cce05323b8c32d05d51db60dc819a8ed700fc00a875d8c8e1bfa3a8c03b0f951c761ee919e8e0b0f7400186128dff0e940c38127088e0e4448f46f78d9e1bc632a80ee8dbf1e643c144c18caa49aa0e5c43f047e072a223c669007e0aa44d38447098100be01787048cf3115c34b43ed807e0fb2115c539045619e20aac2d702aa04fa352c0430dfd03c601f866501e11a161ee9260849b0034008824c8983061c15482ad09811a0e00e8f8c8d0301043e5461d8d9a205a001c3550006) (q (ReplayFast.packedGroup 6 0x1c4404b879a809301ec0248e251be6001405b81ed000a07bc3c086350c4e1554103804d83da00140f78781017d01260f481ed009e01240268a6680f70014034865f07b639d41e783c907a60f0404f807b016e2b8429c853b1c5e38ec33388970133044c3fa407b802e001400c809907ea01ec05080b7017f39d477885391ded028629780051cea18d41e781ef03d607b43c080b7027604f46fd811305d214ec0fc87631c0e1b4c907407b800a197c1ed8635079e18e41e08303060e25bc334846f016e010c03d409983de07a40f580a1141e026458e40a183de07a405080971441027e0348e25040e001432f83db0c6a189c1e783c907a60f0405b809f0aae107c20e807b8412225a034c017000a39d431a8627079e07bc0f483c907a60f040f6835d003e006c71a8de1016e1e0403d8ae10aaa23a42198539043a22144458873241a01a4511815314de0c4c05f8237047601e401d8e1e817f19ec33e84c9058215c429e406983da00140f7835d003e006c6f0878111d20f041e783c907a602dc5708e351cea005c03d8433043a223c3ef853903d218d4313855500d220741308a7b000a39d400b83db1c1a06ec4cb8e1480d307bc034803b0072387c706823b062e02fc515435d802e001473a86350c4e0f3c0f781eb07920f4c1e081ed1c3a00646f580b70f023b142aa88e90a7201ec219821d1116474c103836d06ba003c09d85010a610d76002801700f60f3c0f681ef0f020f4c40e835d11b209821b6c1ef03d6028404c8a1486bb001405b8ec51cea14e431a862703da15540f586391c9206ec7478113027612c41fa84a31b19081e0f781e903d6288c04b8b2280f707bc0f68081102a01ea002c62f0c720014103849886a3044c0364207800a00b4400836c800b3bb40028017004238940c0c1ef03d602ca052c5390fc1001600281e903d6029408986e30fe9029674d8005014a021c0c08487040e1f6c28086c6840f0294043848703d607b40198207027614043ed4207822a081a0c0c6cf00a2021c0488635079e121c19f82750caa0d443cc86ad03020454291811f09f61bec33f87250ec106060288e7502ce189c31785ad008e0ce41ae85950302393a1aecec50fd21adc6fd43518ffa1f9408a80030fd237ea19fc6550b8902960528e24861714ec45c426d8042207a110c5410fc105f60dd817c800b3bb411083cf03d207ac1e483d3078209b40028089032a213c08b800315c109b624e82211dda008424387d1113a3c1c24081e903d6161c2c98195022e3bda110c627079218bc1e0820d869e16c4023420791b63bb2052c02d03de07ac05241df894a0e120abc23b02ad05ee25287ea82d7007c40f4125907a1a6a05bc115114d0296059880306d9014e029866307ba292c31a83cf016e1d7c09280530cc60294217800f00120c7c0b58051079e07ac1e983c10ca21a5c0ef8207044104960298663014a10bc007800907ba049436b8652824b014c1ee866314960294217800f10f902de029866307ba292c02886d3067e08344b386ec814b014c1ee86630c9a0152029c053044e0144092404f83de07a40f68a1f009e281a02ac6350c4e49b405b405383de07b402a80811be60f3c1e080a507920f4c0bd80531ce22bd4736801b09c6202c002808b008e0d34734420d8cce189c31c854f096a10a2029c0550ffe0f741e783c10606014c3f98efd1dae10fc4328eed0da6199c0e6c6570c95014e0f781ed00a505ee0288e4e80a71f9c51380531501029602a80a50012048e14581b6814b01541ee805100660054052811902461eba052c1ef03d620c40f68055010205ec106826d06160d4405281cd1db50d460e68df4814b08f4052430b839a3952136c1cd1e25029602a80a4841b07bc0f588311c5607362a18350814b07bc0f481ed003203ac50c8a09028a02920bdc1ef03da02041e783c907a60f046f38e7115ea3844720817b047a03ac514417b879e0f241e983c11bce2bd421f8e7880ab0f3c0f783d303da099c130803d005201ea028c3cf03de07a41e981ed14f6014401c886300aa05ec0e68419115105ee02a8051007207bc0f48a7b079e0f4c0bd83df0dae083440e873904c10836028807d02f507360288039095d05ee0288039095e0154028803903de07a453d83cf07a607b41ee878102f601e48c9826109ea3bb20bdc0510072002c3fa8e9b0b5e3bda02ac05100720154257409b83de07b4015846100f501560f78051007207b422b889e80a307bc0f48a7b00a2010406f829b00aa39d404d8ed6816f047c2ab409b87ba198c1ae886510bd024e8c3880c80ab07bc0f48df314f6024c02a8eb10036207c002808f008e0d3474a405583de07a453d8df300a2010406f80930536015475b801b03de07ac77e8eb70b3609d41b680b7013600c4242808f091e3bb20b4c80b09c501563ff8e2500320a6c02a40e18112202a04dc6751d35024e31c83d30d960f3c13381ef03d620c431c862f05161964358820d006e126202ac08911b901466f981ef03d229ec1e781eb07920f4c1e08ef100a21b4c04980551ce203841338af5087a08f45148b3902d239b4418828b1c22026c60541699be63bc41e983c1079e0f2402a80e115ea10f40f780510da6024c0f48a7b04ce39c411e8a290c721b2c62f82c103da2a140248b9f1baa02f4271920b0606) (ReplayFast.packedGroup 6 0x144a3cac6210f29162e00886470722162a365c7a90ec20f34365438f871e1e9a3dcc6230c6215523d7c089102d11f68cd847c87631b3c32a83b08dbf1b3c36f47038a3e1c0a02ac64100a91e6e32880048f2706ac499478b89fe13f42a5851b01411e06368865b00091dfe01b88948a7b161c413436d8a86190421b853d12a1042e328842f085a0db4328810a81bb181c06e81dc8e9b010c313c6510c4d1ca636b8004812f196c28f86d10802025c0e945c5807a01bc2e2842c8e4b128c18947118a12090a105c20b05d505d601181750df300747c242ad807e0ab22d8c5f70b611bb61c8839b0325084621b83a682eb0a2c00b817503f2048c10880148dd706ec2b146e38dd61ab2363c4a3011a0e8c20446b7811a482c450880b002e075a356c08d11f11a1e00580090ca7199c2a784ff09f618ee0c184cd0bf2173435c80a084530d9c11446398bf2132c050410b8bfe042a0b7c65100560c7c51c851102de15cc2ea85ff06da028205bc44d0cc619442a786d5085e10a4004800f112a02dc27f463587ba1eea179c57d05e5083e330820e809f0f6c230802b1472013c18d462f892a050a313c9fd147a11342e2c5ff0b89186e3a18b75101917be25284870709101e2cc8816858b19ac20342118c860842120c28b02460846138826f0422090416283d88bcb10f430d890e8bbb19d439482568b8b00d420281d309960a622dfc3db238116b62ee813a8b37166c21b8ad48b3724a4876458580fe01e426d84668ae3065455381988ad710fc11f88bf129219f229ec52f15ce0fc2292cb090b520d3409981988a2b12841d344f5847622fa069c00901a5137657486bc8963148418e405580aa13fa257c521161112b6598813a89530b5409d40d38356034a24ec2c709b91266169832500f5120626d8063021d07be01d81ee84bf0cc412f445d8cb61b4453b44238ca222548e5869500120ccc4e689fc883f15d4050438d87be004c1ed800d071a050220cc3df0bf616aa1ffc02101121f6a1fec34f072603121f9c6d10a460c521f5c45d1055052e0468822828f0cd42c2923a80cf019c91f414587d60514546814b150105160a2814718790fae5d38a5b02922e6a133c6d50a9a13fa0bbc76302ee099c165897c87b30d9c1c9807a87a7164c40b43d191822b42130c51f04c10f3e26887d6879300740108f4e87830ff44094353a13614dc84e431186a60c421d6c23b1f2d0e9e460841083e720348c781f308ea10421d1c4850fd50e1e2a580a0800b045401a852100090dc62fc835e84a319ac06484cd0bf202820f6ca05037648c205bc5f90b9a145c0f680a1016e28d2127c24f04a201ea1b6c4cb08b210121aec5ff080a132c08542e189f60b8427f434187be1be2190c3c506561ef2189c59310450c1e21b83ea800b001427d42c9801a192a15dc36700f509de11e81d4800b001413b410b800a042a14cc0050a490a5600282c8850f00143ec4261800a1e4a12dc0050f710936002878a84530014114420d800a0932104c005050d081e002837083f3001415d41ef800a0e1a0f6c005095907ae002829882eb00140ba41e9800a1d320e6c00512810706002877e835300140d44153800a1f02032c00500c9047600281c0818700143f640bf800a1f4a05bc00505290286002863a80f700141ec4069811a001a02ac0050c7e060c2fc84cd09f6087c1a040538b261a1a028ca4307a22812027c11d095101361f98049a32e2042002c04d0009011e2518384800b189c1e4862f0782083400280470062013a023c005016e02840298501008e01a40248e7500a23c9c78f8ea50a760dfa028c0691cea21c402487cd0faa463c8e984e51186014472e40539cea01a431a8627008e156c03d805300920144457805510e21f34727918f118501560238ef080a71b5c27b4047800a00d400283c9078201ec023834f00aa1134029405587920f0403d8047069e07b400281ef0f0201a41e7830707b60f4c05f865f0246099c3358043130603bc02a818304d62a5c3bd8514817f0f0403483cf060e07b400281ef0f0218d431383d304d2030c33580be818707b400281ef0f020f3c1e98269078201a418386350c4e101c05fc153017e02dc2ab40bf817e030a0c0c3db039901ee03d8004817f02fc73a41538ffe37fc6f5823b1bdd030e73a81e903da179205fc0bf0296052492540bf9cea07a40f68a8d028a2e9a050c051115d027e1ed86570aa5026e46083a68133128443c408187b6108a034c0690cae0012034c3cf07820204181800507b618d4313809903f2014493686670aaa01a47274099816e001204bc00b07fd020600283db0cd202dc44b40699092189c31c84b51cea07b442c8869029601a203dc6270c5e02dc2d64069828e2b12024c0050092005c027c4950301013600280b7013101260248017000a0f3c1e4804d009e007c00c8deb013628e4007852b0ad5013e02680051cea18d431383cf03de07a41e483d3078207b470c801b1bc202dc3c0809b147200ec2308ae111d2155401c85011c3e020429c8e0d046e0e8c29880c306410136712804d003237ca026c00503de07b4230825b0101012603480491c4a006402683cf07820c0c4b78df2809b07b400280b7003218d431381ef1be61e042aa804f009a07bc0f58b57012e28ba027ce7503de07a40f581ed0296))) (q (ReplayFast.packedGroup 6 0x454204864109f5094608a82508853188c2144405801606b4202421f8a2e112c3f384010806002410f40ed85f603b21fac3f5022e13ec435864515690fd608b86f509a60fd422587d509f11bd62e785d509f10d8e01583628acf135c2b345d18a42174227bc51f0da213da2e9c1ad0c95174608a84f8896706b4259451b8a42146a0f2c5d303c9117632d86d10dea176c2e8845c8a3700ac227886a8927146c24942bb8f120aec3c144cb8892074c200800909951fb6224803d1482253431f84cb899628fa22dc45b01411f9e00581ad03a51f0e84d904b0376435a04bc44d012d1e8e22681788f2f00b438e46c38cc6292a30dc663068116b636b859d153116a6245845b02cb00ac0b24037806e09022c7c81912b20f422b5c6570e5114c657c919910a1143636a800484a319ac27d825109fd142e33489c90a9e094427d447180361e5a101c44f02f106ce0d9820283cb05040f2813a885318842fb84710851130e00e887b045d0f661ec801f00323e1a1eccfd700363d520f2c32d03c90c762d684ac85f308e445f41e38c36078c43042db86560cc409e421d843a256429842a58a6e230a032c2a5055601941ec827085b3023c0468fa8820700f402a40e380f6073401c810301c50946021825085730bec2a088cd12a1016e321863f0c821ce47ea86551fe2016c3e185cb0fce195c7f482b90cae183c7f442b9835a19042808509063a3fb202dc6570caa1f0c2e581ad0c82389c7118ff11fd23fcc01187430fda3fb47dd86c31ea610fc11f81d50ad6163c26e867d12060b6c16c85010a1a142c17c88e111c613f427d87ef07f620f42d4852f00b608bc4878ff511aa130c15c87a310111fb67f88fe90a12163c3f3c7f31ea51b0e3f985ca83ab21cc8de843f047e0a040ea44dd8e86137433e461986e61a6a307c04901f1172e36585cb0fce1b0c30787ed0a12193430c8fbc8fdb19343f645cb8ffe19547f88feb0d963fb421b85cb1f751c4e0d6864124160fec3fe84128d971b2c3ff45a98b520dcc7e246cb8d961f0c1318fea8d97140432081ad09f614bc3e1882d1fd513760d6864111c2237c1fd842109ba1b2a049c0930e251ffe32b8fe88ffb14bc57386ca8feb128c046885a8637023440542a780520c6a127c1ad002901560d68054846708cc11a82a7049d1fce0d6806c8fdb195c7fd4569894615a2363c0350a421b1a3f4d22f0bad01562a780548fcf193480447c9887210323e1c64d1fdd1efe15a85d68f731f243e691bd230e0d5a3d6c83b108e0d5a3cbc74712111ba601686e88f2700c42468402821f0f74436407180e20cc4087863124751d862ba85548e470efc39146ef849e2d0232ec65d0ddd034e06988528eb719ac2e24715894202ea370c6e10e291cbe2258545085d1c8e16880e28e43006c00f8f52812b025415c8a00888b112c22241a18af2068235cc5950b3245922f6c1bf0c7901a6034869a835b195c0d6457b80360dca2a1c5950b11136600f8fae861f20f418741ad8a8616dc2a181ad229218fc00785af0bd907060e080fd0b711266242872e85c7164c24c412f806e197c09782e3247e074a254c4a9028104ae21e823d110e04aa234c57b04b503de55f80f684a3173435c825083171d4c327866103161a5c26c84688e0f00d4545448f8112121c2474701886e0c1c37dcae908251b8e3df82848a4f149c38041c1854a070206cc5a901b107b604581ec880f023c20346df894a1b8a0bbc33302ed0a1e01682868b8b113c2e24109811e0422128c04304a117d60898792871f17d41c74453805a114a107c6cd041d117628f845c8483196412043c980460f222f1c0290bc51b2e01183f087230e4457b45f98bf21e5a06bc02901ad1a1e36a86868c73173c31c467f8cca27d2304c6670c110a0600d8280838300e40e0420983460822300c73b0c021cda2b2c5650a4913a6007800b0217198c085424d8f72093226ac2c711760aba24cc8c709d1096612c81e887631e6437e439da2b614e48b1435385f60d4a09fc57b027d0e5e2d380a086df0e841c98784857718041cb42958f1217ec3c2428587620a5436786550f321bec197836f050a01ec1a48785057609ca19fc3db07ba134c23442bb8742019214ac6cf0caa1e6437d86af0cfe00441d8832f05760a543c487850bf60e74391429586ce0e4414a84990f850aee36786550f321bec33f82bb07be0f742ac857703c21c8436f42bb867e19543cc86af09aa1b3c37d82bb0fce10ac3ad87070b9e028215dc67f0c8e0cfc32a87990d5e135436786fb07620cbc15d86210d961cfc3b042bb8caa1e6435786cf0df60ec419786c9057617ec3c283d904dd0aee36f894f0f5a0aea33fc6550f321abc36786fb0fce19fc93047e7867e19543cc86af09aa1f1a365c6210d951f962538415918210523ecc6670a9e10a23ebca530c791f562d280a087af12841eb88508603165439842ff86020bfc03d44a9895213ea3e9c02706c51f06012871c83db0a7c0f645b387f622cc2d947bd8daa13fa3ddc4390942216a3d4c023210600847dc87a78cb200ba3aac089103d0e9e21e83a68d2300e407e80e28afb022424387ea8a4b010c335823088a706ac05844238cc61134328869108a61d542be84228183150417d80c08217113408540d987be14941a68257002a066c06c8513873e) (q (ReplayFast.packedGroup 6 0x18f40cb88b321ae0fec2f3907487f7008c1a0c47920fd07c612e8078832f0a142698196823f140428482852181015686c90d500ba0d04211805521b6435c081c4a103e1015602e83410846047c86a80230da6153c0d684fb0a0227242c380550082040c86d84e307f6228407c86ad1eb1108e85c90bf07be1b4c32587f3084342ec1f4c4370a290d0602e834121ca0fa4206d0eb0c9a1284406857d05f20ad47e543e98da61a1217cc6bf07d1017602e90c680131134409824323a614042178009112909de3eb88170a5e161c2e8424f8c7a482c38a907280bb017486f42198a02209a02ec24f04ee42dc02e821905f10f4601a83db1eee1a8430942f989be1b640c0421985f20f44870859302f210cc206823b0d36204440987df10e6474c10c867d0e1a13b2206c179086643b4213907c87a3196c2e28f7710421c1217cc7a302f210cc1e890d682ab0be451c405da16e09dc3fb840d21b20174406918f0e0e10cc23085e91ef5017611c801b022a00d4383852108661a6c3f8883d00ba05540fe440d889a1c1c86c4401a326408204bc44d0ca2098428f8097147a17e420041c98d2a07242118a8886cb147c3c8870308ba16c21aec49509260a4442e809d0d69093e86f8277216e103412781a706ba436c11d90dd21ae14dc1b2907486bb09dc0c08657216e103412781a70b8a436c11d835d21ba1c84210435d8cae11fa127c2770cf60602037c02b07b600f4037844f085a093c1ae467b8dae4362206c40d21bd11fe24a84e0881b09dc85b840d07b6292c32e8143090a18bc23f90d71f8a14c629b80890a6119761c08f7688ff05bc86e8f770472006c210c42120e9103686c86510e510f2e36b818085e319740c1427784ee435216fc69b0fbe2bac83b427784ee0f2c16f90c305e243c4011847921010bc601191010b26000c31e88a10f0e3f44016831b0e3a409a16fc2770796137c00190b700460b7c86987a5036a432c31e88a10f0e3f0c016871d20320234185907285bf09dc1e582df05e10be6280824285e30bc440991d3036a13b429d907885e31ffc87942dfa16e09dc1e582f121c2164c31e88a10f0e204c8e9869b0fbe20444399197237a0f7400182df05f200f4217843308fe121420687cb1f99103611d8b9115d619ec13a86c5081a195435842dfa37a0b7c0ea90da885f20c4217440d8046103483f42f99efe08ec5758f6885ef121c04485c885e3438426f881323a6210c40891bd07ba498436c86db1eee0b7e11c870505f224242b682f105ee0d6c16f82b11d3a3a647fe4843863e20c629784ec905b1d0486043cb8796437a0f9c437004607cc122482b87be205449d8fd087970f2c8634801a17610dc05690708fef208404990da84db022413643cb84ee0f2c3fb880d231e435c38a90748fef18f4011831b1042406c34d87f7101a461c0118041230a0a6c062813704e609bc1a78275072a3f1406f848701122bf21e5d0bd079642ec3f7c80d231e1c5483843cb8fde20041e59016900304541ef8041002a1f2c4004157910e436c0ab90d690430bec83a481d9042210a40ac4870f5e2bb40984809a03e3dec49d8fc89007142418c4801802e1d547e0427784ee437a15cc28521f909de13b90c70572435c3ffc53710690ae686a84dd05721ffc86c811f21ae436c11d84370e26238456e90dc8fff13041ef90d8857342f485f90bb07be130486082b920e11c2e7bb901b12763f1226ec34121b109de38584dd21be431c86a90db07ba130400190dd0a1209dc3d544dda1be137486a47fd92763f1a26ec70b218e0f7426090b721ba436c86c823b023e06b483a82fb09ba10fc3d5c06d1eed1c2e38587ab0ffa430c87490fd0a120f740988485090e3f4432684e124c11ff63d5870b21aa0f74930864d0ffa43742848131090a121c7e284e18522138442e47fda182142425e90708f57186c86c470b87ba292a382c2390c651b8629582848b1f14dc2c745bd8e16222a2c8c69b1022243441e88730a02164445f452587ba1dd2132c49b04c911b611b8525058a0a6c176846c824708dc09144218a760bec57585bd108e211445984210dc22bc2302c0290e091036206860515b91cde001806c8e5f0f7c380c11502691bc636a891289ef10cc38344b387be1aa20cfc3df0965060e13084f7033e1cbc31c81828cbb153c2a585450cb6147c22e84cb014118761ef865c8c231b4437843f38a9e0fca269c50109a5142e226870686571b5428542298c9e18d20cbc6610682193436987990ea6065c371861d0d2e1b24114836706561cdc3d5807a89cf204c40691d3231e139c49a8f73004e23b427290b90a021454219861103a5139e29c907088eb14dc43044738caa430423990bd0f621d02239c2110c7a0fec406918f035a190438084750c7a0fec406918f035a190c32082110e02207c2518487003a405c7e0893b1ee50c1e31e83fb1026474c28484e7060e11cc10847f3835a01544e48041202e117e2c3858888b7117c22d47ef85f641c23c5c4850866127a3c1c90711711a7e2c987ae883f17dc20f462d894215f2311c4a3204d134e219890c8897164c2cc90d8883b14040ed4417887a47d431644038e6a1a7c39f421f806202e20f2c0350a42112c201844f006a087c29081150a96100c2048449082e1074320878b03ca0282225c0350a42) (ReplayFast.packedGroup 6 0x29142ff86a502a612d402e8a4c809f013c1a08056809f072485b8057009e002210ac8c10549075e90588a103ad013e0d383cb21ae437c86e90d9009e436c4068475231e0bb415283a52035013e29b804f01e23ddc80d801b0385072602b83410012015c85b81a70d4a054c0d386a500860f6c1e590d921be437480d907521b6023429d881f101a206400f86370a023f1421987e70f95054e02181c9148a28f426785ff0969053624a84f0817f1b4c29083150a1e15342a3859d017e116c3c941218a420c54287852f0b0e0f5a08fc5371171026e01f853e812f14ec276405d812e0bc202bc05721a9016e251809a80af015c01180090dfe108440f405780b6015c004805d218a1bfc216405d80b6002409080570da6102c26f811f02e242fc1fd814d0dc60c6447280110b1605d40f7815280b7002402b812100b642dc01186ff00ba14cc398901e80bb008c1ee87750842438402e90dc80b742dc02d90d68243015c10a812105721ffc87442b98046002415c87ff2202164c37f90270c46023443742b980120ed401182b921f6207c04680f1204d0ae613183070a020ae21dac0230a6e0eac33984790a020a1483f4121842a015c00490b9218604840da90c48243047c29b812109ca42fc45680f1231e0a9480b421580ae42dc1da90f121c6117487985330c7a085445083390f0e118222ed0f120f214ec25e86730a020a1487743b5876a4352132c86f04ca22e21dac05700b6002435283b52202409c218c5930b110ed621886a50006010c1ee83b508b910c63528431205111fe25283128787164c1e1445d8b2608541e983130672121c252885d1f5110be2c987308843023480d43b5811a022422e405b80ae002437b805a855b16cc31e405b8046010c31e85b321b9015e004805b00ae439485e8447086240820b8c6d324c20044472850302e201ec17f84b680af016c00483df00ae42e41da86770c7a10bc405831b011240747e3803f055a0aa40c38691076d015e004805b076a015c21040db8942036a02bc6d507be0534325844700ad108685f84210daa0f7c3f9864a86b30d642088501111213f444e874888e7128c3f288230a5e161c3de442f803e006c7e387511ef110ae3f08a9110dd0ed619e805a80af015c37242b5822a0caa056c52f1069016e004842f00b643dc85e90f50c7a482c87282b521d610dc056907a856b439401186a500d2408202dc42f0012016c87490fb056a43c421b863d2416210437f9026856b43a400490c300461a94034902680b74354004842f00b610ac15a863d2416008c1da90da88bb1f2c7d443b5a1ae10dc1228841090e406c1da8fc4856b016c15a8008885742e485f90c50c7a482c215880088630234372405b885e002486a83df09821b5c32583ed035a016c31e920b08e6117440a85cb002a00942184473a17e42ec38b901680b70f7c36b864b035a010c85b88150f96016a22ec03b0863166c406869b0c7a1c4c4868887107a43b487782811ef50ede39183b6885f435421784dd0012437c87090d70c7a482c25084250afa0ebc14d867f018a3d32217c42f21bd095612a8678885f435400484dd056b1a9431e88a121c2406c25285ef084a0ad47e2442b8d4a405c31e84a5114210942f7829b018a3f0210cc8c10e2904b62c983d3090a00d410c812c884f195c28643178e1e1f1215fc4a10625017628482be80ab177c31e4009a18e0c5c004805d00aa436c1fd90db102246f440691870476085c14d80c51f8a007c25f405580aa42dc32b85c50cb9108e1ab8f7680bb01541ed805d0cb610c21fdd0bb09ce43021e0c3db0c250c5e18b90d886831b4c0c0431780aa0174188c6d50301083e178854f0daa272427d8517041e2cba13dc29f0ad9083e2fd840282ab00e429f400984f6015402e820f0622002487090d702aa3ddc00d847920e9002600490e0862309ec02e8055041e4314004842685c3010408542b18942026a13dc05500ba1bc486c420f8ca20f6c936405580aa0b84107827b21aa0d0401183fb0046108c217427ba1aa01741708055041e42dc87085931022204c8de91d321b608ec27a8b9109da14bc1ad823b0c7a22843c3880d230e1b3436d83170c660ac4176827b0e7e21543cf926f06220f02211c3dd0b26008c001863d11421e1c18d8fc50d02406a1a0c4df0f6220b2107d0d500aa0b8402e8423041e1174215834088c321747e443418b26008c1a0442b87ba164c01180030c7a22843c3881f011a1d0481286811f9d083e870863d101e22cc90e824309da1404297842b041e1e343cf876e868311843a0834088c31d04877445d804610be40190fe857f21fc15f442389be1ec4211442da02e10a604687248847108c213d0bb218a0ea483844238d0a1b3441642e185c24352206c7fd20390db64b0861685c3017417090d900aa01741ef86d50c9606b416c840d0046435c4068811231e465c1b690da881b42ec23990be85c30b84206833d87be2132170c64d0c6a1b5486c42d98a9e1b544e482e109f618ec597803d0851015602a90d4838309740e041b185f220320cbc80d0362204202ac19700ba015485b82d9067a008c1fdc3fb084614241f490ee8847098c86b43fb900643e219ec2850a020cf216cc3dd029a171c86e419780ba01540cb90b680af0234044805705b1065e369864d0c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x1147af804500da412a022c0b50dae0ae405a80bf03e6008c08e840b07be084c1ec80450f9504760f9801b017e02d42418f930187148408e80c3091a1c82241c01b00463e4223ac521023a123406142b98cae00120f9c0b508ea07cc15c447da13e2bac8b442b9816a02fc23e861b057111f604586251f2d116e2c386ac817f022c05a86d708b6102c01384a30906008c00f8493093214bc4618889245a1274290850f017e161c543848508f912763df909889331b5c27d84ff0a42161c37590988927102c7f486cb0009120e05a845b08eb022c251842a88c3150417d8a8288b702d41ef845b002e008c00f86130dae45247f58521000a02fc3cd84fb0cb60e268ad91570a5e45641c4909a849f1484127445b80da022c0b387c30f9a47dc252857e842f12940f640b58c32005c011801f0036085c22d90591f663d941ed80b488b7085c30c801b1ebe085c30c800108b61654807845d8a720f5a22dc2170c32008c00b845b07b6184c825445b80da415a1e0c16f0286125480142178a86186400d8f950c32150c011914b002e00041e091550946116c251915f04760a7c10b87e92139116e1d18142816b1f2c148849502b6018c05a445780da3e420e2c03d08ae198c0e2444b890a291a21fc03d0b5d10f6450863c885b0b7c05a41d783ae18f2211c6610ff5108624e80b4880b14442028a4080eb0f7403a440f8c6a1934148885d018a22ec3bd82af0d921aba206c29f12ad1016280849888031b4c333818087f7199c2e241cb87ba1b0a086c1cb021a08ba1f4c00707a3228c46943c7811e0ede00388a30bdd0ed636989128757239403d81cd0f890d0681780211f550c467cd81a51f310bc6502916285bf135413742b9a0963e4c0f9c08b02c9075601185b681c7038c0e6868c82cb006c11c88c9031d04d617d871a820704d40ab8009020605940ea82b10006002c0f986890cd21c7c152c63f0b1d07ce158907683ab4334334863d241610320b2d0d700120ae4081c13502ae002485b81650c7a1a6c90588a1107a1f7c0ea84a10206104421990d9056241dc202848515f2000425f41d58d361f7c41e90d9000643541c0863f0846435c52086670a02437c25e83d082cb04d40ab81c921ea059487682b10ce105960e4813502ae43d400190e7216e002431f866721f60e047bf8a410a0212f4338413582ae0024323863f03aa07cc16f863d2416435c25083cb02ca0fa409a82a50d6e0bc209ac6470c7e04d42108669060e409c7ac840f075600ac4ac41358c8e04d48644165879618f47be816521ca1adc0158400860f00fc04042f1a19219a487441658796128431e920b0e2e15f40b241f383e6075400486470c7e0b7c31e823b0d3622843ef818f0702065c0008023003e2024183851515f210cc2428a0285bf07540ab81c921ea43b4158907c83e7075485d8157217a0ac483841d5801219ac86390b70d3620f43ef83570f5505967be81652041055e00481570cce19a41d386450c7e075486584a104220bc20eac00902ae199c1d386450c7e42dc86b81f30681055e1d380090c8a18fc0ab82b903aa43c41f483fa83ab045400481c9074e42dc0ab81d50572191431f866d000a191c87183cb026b04d47bc41d5857204540ea42b98cd6431a0eac8110c8a18fc15c90cb05be10fc11f81d506210b7e32288151f92191c1db4157874e42dc0e480090c8a18fc1da800502ae43c40f990e882af08ec0ab82de876b0e9c85b8009078e04541da44219eea185480c440d8e4e1c5430643cb887a14521dbc7511ef5015e1d38009216e0edc20686670c7e065c1e58001022a015a206c023032d0fee00290e887971ca487143b7874e0edc85b4157a1be055c40643c78c8a18fc1a043b78476437c4108632876b08ec322869b102a20f43ef8fc50846063c3e0901a874f072486d43a5890a10cc2024341800a4352188c59121dd0c1e2068f78857310dc322863d04c6482c37d424f8fda030a0e4c0090392198c33090d7049e43dc1589080849f198c15c90d68393002433186610cca072412742f1800a43220e4c1c900120bc4322863f000a137c33086650c8a0c4418390e9094215f431e87271fa2482c42e8291018a0ebc1fe88bb1f020f1c41582ae860f045440691870c7a22849058811237a137c323864509421c54428852f09fe161c24186ad060d0c4633190d68393072400442f18012198c330866505e2093e865824f21a10bc600481c90c8a18fc17880050cc243a4331866121e2128426f86450e4e18f490588a110a20ebc2978f8114ea20ac2c386ad204d0bc600486450c7e001400481c90cc6435c26f86470942204431e880d237a482c8c3871510a214bc178808d060f02241ab860d0e150bc626f88230b0e29d4372868a8393198433190bb0fde430a0c3c48701120db20b2c93b1f95015e250863d1046482c558404f91820eba004c0090dfe015c027901b21c2112c2c4405d87b61f8a02bc05706220172037c08d0bd9017602b800900ba01bc86b90db101a203c8c7889d0dfe406c2518841008e0e9c219848502ca3dda037c05d00ae00240c390b70c7a406c037808d037e3dda0c3c043030e0fb415485c5076d01760048057009e017432881c921c2437c86b901b0ad21b1c86c42b9901a463c2508851017614dc83d41c98dfe002202ec043147a) (ReplayFast.packedGroup 6 0x30a159c2a505650aae1598167008a45541ee804105550ace0069157001a01143cb8fef011201040b3915f07be01b400a8f970d0e08e40df884708f90aae00a8017054908ae7f5893b1f25059e0b38065055608ac0b3806505560acc11d82ad0b2a059c1528001000606b400582f103e605a48a842f18b2a059c15982a50002000c0d6800b02d24522159c2ab02ce00340228443001e01448ab81f322d10ab629d8aeb1a6223120f8c595011e07c2155c1670d42059c2ca808f000606b40058169213107c60d6800b02d106c62ca8169904e276c40b414d852205320b3c04502ce07c40ed8169002e1c7415881b082d301140f881db02d20a94022800d02ce07c41ed82291fde00c438e91570a72215c3d64169801a022440587d102d2211c44e8f9706de08e4081847d08020e0c8ab41f1808a059c0f8801700460ac409a41f183e20a960b485dd011e040a0f8c00d229a0a947f781f108bd0a9604484870dce1404284828522cd08a67f7893b1f2d059e02282a503b608a40b38f6c854b08a415285dd00464262152c10303e24262114c00d213d07c60118434836300348ab8f9302cf006c2ee8493020504d638e9148815b482c45081b0801b00340d68013015a0bf411481350206183408b82f122c6211c2a08856826b003408a808f02ce08a4056800d008a04d412e8007003e006c7f681f11f29097644788a3036104d60478229015a003402281d522960db409a4229815a0034114808f022a455427486e5229508a608181170b85086e08a91548363128457c83a5082102b600680ad036208ac03241b1815a00340228065035a004c17e821b09d20972056c00d035a004c17e8003001602b411481032132428c12b829b054a06c2114c0ad035a004c17e822884bb003c028915a8453165485184a123d1086e00191490cc6086c1b9801b038a3e4210dc00f0ef9014629d88c511fe22b424d9285230e01420c5c53905660dfc21983c0815b02b4274909a815b000c84c40658226040a006c0ad0cea09d412b829b008a02fc0068065031608a41ed8651006a0bf410d883f0b1e3e6a114c83f1f2a3e442e38f9883170114056800d00ca095c14d818b096a255c7c9418b808a02b400680650cea09d412b829b017e120c02087970316086e4ab8f9483171c8440891bd12120ab47c840658cea095c1a686a90c92062c0e6806506ee0dd43c485a10719062e013803904ba057c0c5807908ca118c06a8193033606bc1cb418b804e09741be400d815a19d413a82570536011405f86cf05561b8441f8f950452120c32786db107e0c447c88647001a12843ff82f91f3620e45c8821b046e0b5c0c541b1894206c2155c6cf069a1e64142894f05561e142318468862320fc3ff83108557095c15583ab01b209742114483907e3e4a156c66307ba292c1568f98815b011405683b5096e1b5c3cd8045076a005c05684b707be464c24144b78036007c01184b703b63e5225bcff903e23e8209ac80b02690db61b6849d890a121c1c58fec8927023c3dc43b58c32040a1acc5950002047a0edc3db0c29062e293818a815b040c02280ad0002005c011801f003616540ed83db096a464c1ac845d1ed9076e7f481f11f2102b60818045011e165405681db093a0ed20edc04103b50ed68a483b5092502b6047849d015907c601c8201005a03f4071815f03e112d60208626893b258445183828927426c185915a83b70204047806d0f723e42056c493015a01b40ed4499890e029a0edc08f1016076c41d88470a120d5c7cc40ad815a4562249c5950d9e08a41428501128e1214243858d1fd502b628481da808b0114081811301590bc612b82fd05360bc20e1c5390385123622d829488e3140418c445f81ea040a1dbc085076d0dbe33a827508e102b60228103015a007c1b78fad03bb0d3412b8807098a169c0ee40ad815a0114081836f0bba413a1b7c04506de040a056c04502060dbc22f904b06d21234230904d015a2b92246c64d04261b4c33089132092095c07a829505363eb42c382f911361e1a230c7ff20a5117e406869b230e20f41ab806d1ebd0a561a682570eee19d206cc7990d9e0d3412b82950f0a03643da436f84260d3412b867505860abc1cf845f03350366367879906dd02fe06c8ae4808b011408a80be883b165408f440f8b2a023c08fc4a1104502fe05f904d017e047c02240bf808a02fc2a185f30d3a08ec1ebc4a5053e1fa40c741f3835a1cb208fc003035a002c2ca8827077214042428409209102fe0228115008a02fc0f9811f0046007c00d83d720b23ecc3178f6487af165404782cf035a004c1eb85390a09047e0f9811f20990e0e25084b8823f0e0c08f43c18a021f9a08fc08f0b2a047c0d6840f202507ce2a184a3035a004c34e81bb08c20bf48b140bf808a07cc05f83c12095103e330872a878313a482441f3811e059402280bf035a07cc1e084e9003e084c2078fe8878307cc00f841d0a860f047d2441d8a8645ca1accf93229218bc7f541f3811e001c45a81f309d23e448a5831f0a5e23120f9cf932292455420e8a38817f000c826800300460c6c8aa80bf026b1eb47ca40bf800606b4331872b22c6008c18f852f026a1a7205ac4a106b1011602280b50dae02fc01182b9209102fe05a80bf011e0476250842a817f02fc04785ec817f)) (q (ReplayFast.packedGroup 6 0x234414384ad0a8a25d41e2923a82bb0014025811508e9051681680232091012e08a806d009502de882801f1fcd012e02b815d016e045402b83dd028a059c84c816f02ee43540dd85bb1f22012c0b781ed0d1e00043e78a0482cf02dc02b801d00421e9c7a94145808a001205bc0ed00ad001600280b701a700f40c540b7800a1b543338115016e0f749308180816f001405b805701a604be107816e816f1b5433383dd016e04bc2e98180825f199c2a78183016e1b5408b89c909f6169428b8167080611243ec87b3038e0ef43b140d3822a1b542a783150a32272402b801707ba06ac2d2816701de034c05984db0fb103be36a854f062a146410340ed81da008c37c40eda21e006c7c8400581da146c076814500ae0b9c32f8017022a25140778521000a235c097831c81db01f4076805702bb412400e8f5e828b057428d805702ba00f40768145035f0d0401184d882bb03b402b8017023204ec0f28213090a055c0ae801b1ebd0576203903a827705d4817801b1ec1046608c801b003e3d2208ccf5b00323eaa076c05702ba03b408c87a71f76008428d90988233429400b8f6d003200747dd9099128a084c242840720e904263d4908e81df197c09d40ed80fa057402b8017021245c47ce8019003a3fd48a981150a42084c077877f02320d948a0916b086603b48b7410982121e9c0ae4177a2a200747cd410982ee057402b8251035e04247cd80191fe50426107816f0cbe005c17d8109128a001424284071eed042632f801700322a6c4238945000a228424281091f89094602b820f0a1605ba107c01d00423d4a0bbc15d02ee0b9c02b84df07ba07b402181750b6e1f2a0f6cf8f003a44d20bbc05702ea05bc0778176835f3e5c00c8fee82ef3e3c00c8fe482df3e4400c8fe8827704542908945000a0ecc8dd812f027503be08a80ee828b0f740a2415d80ae057484280230036426428d8f6c82bb015c0bb815d22364464252829f103a28120aec4df035e083c00d801702ba01f47cd415d85f607b40b7809302b907b6252821303da055a109c52103ca0f5418582d507e905de02b8177000212941d181e4841f146c390417787ba083c887817700420c347ea420f89be06be011801b03aa115a0bbc043007a2ae48824145822a2ada04ec0290481001600286450139020e02483f080af0cdc0418145008a186402b4145828a0fcc129416d81123eaa0a2c083028a199c331825082bb45a40d7916a828b020c10984df041e094c2a786d500d2413c816900f04761a6c1b986330dba0bb416884fb0e761cfc179803d02ba05dc0b6814485270a4c2404253841e020c128c69b0fbe01a4829904f205a091653e900e841f0acc041820f010601a48299055205a0bec38c87050a5e0c7c7af420fa01e429485181af894a0a7c212419f822a0be20c5c11505a1060610782d881df010c2df40ab808619ac11a823105da08dc0f1409d8b8a14840f281af127a132c1c383f4810708a415a8229013a020c335835c810708a404e818b0dee1b5c33580830156060482440aba05a1b5c08a80ef102a1a9a041c66b0dae0604046866b0dae010c055852f01064284851908521321d0c2c4863d102220342e4858710ea18dc1f18aa10575020e055852f011a010c335831b0f9a242c122819f0c6e1af421982ed044e260c022849b0536020c081419f811a001c45183dd22a217bc0cf8ff2848b023400388a307ba453c2f78ff1033f067c3e5418b83160912055c6d704a1027611482b5045201a404e861120a64154828880d110e241440788930e861e841fc846d0a5e157456e409d8452062c129866b0c3a068c021866b07ba1964145864b0b2e1abc35885db013a02ac3ce435d8dae0f7439c433d80d240320c5c18b066f00cc120418b8cde062a0d7c629035d077608981dc821b008408643318c820d72190c3310641093e08a824e82e319940b843118c821382185c113066d0be636a84b085e317dc1b842d18daa194a159c66106790ab61e483d88557044c26242a58cce1112038c2d100e108be00e822e849b13ac126400d83ea0032143c115095109fe24383fe84ab00743dd425383160916034904e8317062c114c0692079062e3a6818b0c320e9a0c5c66307be498408b832b098e010c33186410da208a4228825507be045c00a818b0a9616941af860704fe13e211ec43d03bd062e08b80a10b3e062a114c75f1546094c16241af822e06bc419418b835e15c20b3c0a1022e167c27c85d90ae10556047859510dd05362438244823b06c408140ad815a18f2061c0c3035a003408e86a32226000c887814d080a3e120a6c003221e421435181ad001e08f400c82ad07ae3f5488c902d0cce18241438135895628fa08ec0c30002003435190852222444c2ca845c8187044c08180bf0b2a000c047800d210a443c0c5830b222207cc88c40bf801a444a033c2e500cd011608980be801b059c02280c3001a007c00d81d5022a3fb40a68f94801b030c0b3800d054a17ca061c045018604d408e80010046007c00d83df02aa1b5c09041559fd224ec7c8411d854a047409a83df001a011411480bf0206023c0df87ac823b04d40618089023904d60b38045026a008c00f801b22963fb40aa8f94826b00340b382a522bd030e15583df008a0acc00b8023003e006c09a822b049e) (q (ReplayFast.packedGroup 6 0x2c13c8595089504f629c863d1032482c09e4175a29214240ba4185804611e203bc6a5030a01dc8b29155088e458c406863d231e228438a80990c1906163528184830f023c0d8418580ee000c0c281872291061603b81ad001606148ae85930d5606a60478168830b103c032807682d7164c0b4413d8a0217c43f3407780ee01ae3ae855f00d61bfa09bc03502d101de15481a90eba1aa401f8853017e0aa403b819d0dfe19a4332812704a604dc0888347030a01ec09e850122aa05ac8a5419d83ca449a03bc6a500ed065e8878f851faa123c88a40538cd6014a03bc0770eba1aa203bc44700ed061e8a9814f8752426203bc03f0eba214c15480bf00ee044433281cf024e094c09b818500f604f4280814f02eb456c25e909a829f00840a7816b921a098c0ce414fa2a606d48a8413d85b608b41c883270279044615484f314f6134408840df83a216aa03bc03f046a01dc1cd80de81cf0ccc194822c81bf00fc07380df079e08c2035c2a9007e19940938137069e0ef41df81bd072a01aa0a2c0fd004a01e2088c03f01be0f3c0888a5d04590306021866b0aca0b4c2cb40bb8d06449204dc521032e46ea010c1e5022a079404d80bb01820114081808f09420f841ef802102d603b48818039205a421414f814f049e175a010c0c1004212841ef817500762adc10888b11fb9030602283b48177079408a80bb0002026c1f081e507be061c0b580ed028a00ec8819085018211cc88c4187802e0f848c980ec8177079408a809b03ca0f7c0c384a1223640b404683b71faa084c7c287512206421405d820a8427023412a4187813607941ef84a12236084c88181871faa24ec0628f8505360ebc20b8889222a224c15987332231061e0c3910284270aa437f80c50cca3f540a69114840310e42438089093d07162cc811e8137443c04d81e502430004090409ba21e079404d804502ae023c25081c50855026e04d910f03ca08040ab808f094207140f6420183ca045c25086d50a42097427d409ba21e026c40f808d205905b6046816c8137079404d821302ad026e250809b040109762978414813707941b181170dfe026c332827304ba15043f080891fa909767c58fe104ba44c2139d0891ed63edc12ec0890f1d094e0938347055209bc1e682cb0e9608b2100d1032236446405d908483df08040f7827306921bba128c1dd020507960f291128177150417d85bd017503ae018849502b60a4421080c4810b0214075415589420552041c01d087220348c7841315d2020a127d1f707ca093a05ac439016904ce27e84ff0266146410740cd8eda0332127c89b15f10936250804e8427023c090420f849a156c3018194841744640f6c6d510de046c3f041e5856242120e3c453019e0aaa0e2c08f0377001c12e419f811e055a090c121006a148432084090f16074a0cbc30b065a082a075c01901d6160c3e6418f807202fa0c5c5211565053e253814e825704ac4064177811e05da0c1c66b030316bc05f810282ef16542d7863f02d1059e3e386b082bb142413f4159811a1e0c4374153811e202a086c6510cc60f7407885530396054a04ec487021900a604e802881f702340448fac817f044c040402980520d4408140538112164c243815d157a014a014c0bf0052195c20240bf8052113c00280bf02b212140b3823d209902fe0148005011e195c3ad85112272121405f86b9102d00a6014816701f61cdc00280fb222600a404786a52272003435c849d102d03ee01483dd01f600148a5803d221e060489a81c5229a08ec2d7880d0cce461c8a88aeb2131059e1ee80fa824718f4010848707dd03ee0fc89528053059c0bb860502ce00a40bb90490cb2178c09191348197165404788d3094a0a7c2b186df11360e3c8fb86bf126e032c3608abf09920b0407d417782ce00148a5869b08aa1e9c7f6412387a21f7c091818e82cf00140b3818b0d72060c0cb8177007a008c0cf81c5011e162481e904f104e16bc11d83d30e8218fc32283e30b2241420cfc08f07d241520cbc005222644e482680230b69060e0b38183000a413435c8588831700140b387b70b1241220c0c181030719ac21f4181800a452a0bbc589205905be010849882d7008c01087cb1fa9059e01e800502ce0d5404786e52225059e002816b001a059c8a5416ba23e150c81741678b5e16543358589207901f601180211fa500160028041031601f20aec02102b901f6002804107ba059c03e911902ee3fcc00f875480fb0014020816b00fa05dc0c090851f0a3f5417d816f01120014020910f090e060c88a86630c36446c38c89070fd5060e2618a9a830305dc03e816b0302142c3908182830305ac0bb807d000a01040c086630c7a204434d91bd0fbe0d5c7c882f71ea5060603e81770e4205ac0c08197213d060e3aa81971fdd060617d86330e0a0eb20b5c0050d4a05dc7f2808902d6440a0bbc00500820f74186416f822a02020b3c115238104d6020813482bb121c44c878681df010c33581670191034e89280211fc5015e85580232115012e81c802320b9001606980ef000a012c333805707ba067c1a282ac81a7034c02540ef800a012c0698057002e04540cf832b139203b42d180ef02b9059e26688bd06f10576144842c809700140258057002e057412786d7022a16b425785210a1e) (ReplayFast.packedGroup 6 0x40a048c52501b101160e5865b02f214ac0d38667008902160468029010a01a423f80ba810b001c0468891090a05ea003c021000e444203ac85302b612540d580b3052605ca003c075010a00a40468091055a001c45180cb11a6040a065c03b02261232048c075010a00a43b2809103ba040c18080cb042e2442065c59512220a7c41480ca81a700a4075401980323e12042c08d00ea00d432b811d006a00ec08982950b0e05a203ac021010a10c48959133224a142403a80d3063101d6892800300ea02ec18c40cd892214a441b4085819a037414f84a500523e34042809f1fc503be2c9813681bb023409640cd80420234096912a815b0d0c491409f8cae00c424a885d0522102410f86b50bb20dac3ce408785320fac050406f804200148884053a0660014025c0212061010e1d4900a8077010c0158020803300647ea402b8056027c0378043010e06bc01d805300464164025905f00020afa025c02320b206bc12884a1035e2234066804a810f021c06e809e810f01bc04f8043010e0f6c01d8001015a31a2043c06f007602fc015809f003e3ecc0008043083a3ea2015c09f00de00ac04380ef07be00ec18640ef813e008c015914b013e008c0158001008603bc15f915281df010c04f8023005601bc04380cd042a4542076c1d70c8206b406040cd8cd207ba04dc5a90135027e04f8069209a0ed4037804308c20a3c281866905fe00ec119409f8e5e01ba015c04300de00ac066409b892a0a440b3406f813e006c037804301da1c8404d8f9505623db206ec1210085033632b81d6813f010c0348f5f08160da4066809f00d2010c20583691ebe20341e5918f209e13dc208409f80d2010c20583691ebe027c066c04f2091027e034904d0086027c82a83a9201d027e03480430ffe027c82940c988e20a12060c4a3011a1f9408d88228137045c1ef809b18d101be1da872101d603b2029c3df061901163cc85808087014c8888053000a444c022911b0b2640b40148f85008619ac0ac801900de3f5204ec02d0181014e04e805281830c2c3b883d480a7014c8aa904b008a10c48ae409d87be1c040298045013a3d8c055806f1f61019e016852b02f20f54033830a8157006c3aa409d81561cbc04e40b58da2148c143409b835600b4130809a815702ac0228053013a00ec218858900d218ac01180bf22e502ae0228053013a45f401d80690046049c8bb409d80a602d4022806f805a140c148885d0dd206cc0944053808600141ee806f013a02ac060806f008a4154002809d20924134021805281831f2c7d6409d805203ac037804500523d7c00d9055000a41342c980fb04c901be0028029013a01bc7ca409d88620114014806f1f390176011801f1fed0116022805d2096129410d808d037a208a02ec045000a017404e80aba09a000c824409d805203b403440659f2a000c7c8405d808a19ac00780f1008a0014007805d024e444a02ec045035a1d6c032800500d2006c2a18f94808b027402e80ab22aa0f7c8259111229201140608f930ea23fac01183c681831b5c011882f1146220c458915701f2140422d84fc81574524825911100460c04060405d813a01742b5915480bb0274888805d1f26006c82580ab0183033486b40ab8602412a04ec0ab013a4124021866b000a413481685af0c7a040c17b80f51f59027604e80c1000a452c33583dd094a02343f5857d24c212141888fec818302740b880290116040c1a68257008619ac09980c9099a0374124874e8117022c01480ed07d102760148043000a0f74060914b2226457c7ca809d0f963fb2060c02901da0434077852f02a2040c07a8503011a065c3a380c082a3022c46740c181de15442a480c107ba154c36988e505fe0b1411b822503f6460c13a82710ef21acc4bf8151044d043601480430cd604340818257069a03bc099c0050a26066c178860b0aae18c4124410d805203b4045802901de14bc46740ab808600140559113024e40b2078c00503024132055c029026619ac0d3800522c20434055840122c502ae002915f1f2a08fc02183dd03c602ac17682a3058a00d43e580bf01e104ce0218182824f02fc2a18102824b008c00d8f9e819b095c1a6829b011a1f449168731094a161c0664111894a4182078c32104d10116022810281cf16247b140b5842201a2035c447007f01dc08a803f00ee001407882a904de09d4073806b2222455c7c98125121d01ae010803f01ce0aa4137827500ee01140ab808f07be157c00b80f10dae02d4062863d114201ac57c8f53090e3e4205ac0b5007d039e2598076816b0fb43948076810f008c00f8fe880d7128405a85e5229900fe03b811500d601dc1ef855f000a00fc1668645024e1f2c3e9813303220442024c049045d01de35282a9018a039c0ba819d00ee095c223810322c645547f6801f010e1284110869c81cf05d40ce807705521d741378275024e0d2422380f1007e157c1d581e501ce02048b1915f22aa452c8b084370e86009c20d81f11f2a32fc35d894a83e3457c7ca85e522a905d60ba82a900ee095c2238103081e456a0bac077041607c422381e502ea45620f8c0770552095c08181f1060d084600f801b1ead0796154812706920eac07386ff0c8a0fb40f2420b80ee0aa412b82cf0205079617283b0837b165435541b1835a)))) (q (q (ReplayFast.packedGroup 6 0x15489a8401228210bc81e804501f1015606c809b000a44e402a8fe50a4a057489e405581b2026c0368f8f0036001489c8525227a015481e842f060203748a04055800a44e4284801b0cce0152036c0db00da44d206dc0050e6e44e204dc0d9226e128406d809b1f1e006c213913901da3f9404480fa81db3e3c00d84272272055486382a101d5026e06d91370942036432b809b1fca007c04480ed227203ee052908c81db128407640dba26e128489a80db009e3e3a06dd135004644dc06c80fb2272036c89d8101100644f2080d135020204363168fe4820306943a983170caa1b3433082c910ba0a4406288bb055e125c1b581c100f5036e01180da81f7008c89b80d9056644ec06dc0db086e121424387f51fca0e2c81e40f790ba0a4416f85b908a60ff2036c06d035a0fea076c1bb03d9039e148817281c30a4402140d983ea00fc89f80d9000a00a489c8f8f003642341e191410d36207c1b98089218e03d47f240dd81ea431a06cc1f5007e44dc84681f5007e086489f40cf9fe23fb43e48f52819b06ac01687d30169032e06781010faa0652064c019221d027e1b58496812f0e642b74095a29a45440958f90812745240148f9080c3088c03080b080ab010402a40918946052a043c17308a6159c1374067890e1a7a02cc089024501460e782aa808703f42294019803215ac00c800d006e001c01a83db00b2010c02089970206005404a80c303e644c402890888087006400680370086444202cc019001a00dc0038043006a0b8488840438032003401b8020803300dc0218521022a001401a83db00ce00640039193057202440c5848b10d6121423785750ba2161c01087af1fb1006603380430a420454002803507b6021c8c982b90122062c245886b00321214219846f0aea17442c3809300b1021e01a80430a42062c24282b90122001403380870f02045407d880d102e461c2c3809709f203b41c44097a0a609148274087884e010a033c043000a037402180050a421c1c2198a3900ce203434d852f231e09f42098f9280cf148439e84850e0e116408a86f50ba2021c2c385a5033e205a021c0370085016634d827d061e3e9a021c03501b2010c448848500b2019c0bc8433101a463c2f4915480cf025c11e8407209a1a6438e4059912212140bc84330cb6027c101805902f210cc44884850b26024c10183b907a61a7c081808d022602fc03381db1f61016601a810d0226076c02c409f813e03242c98891090a0adc1dc869f113a040c23d80bf00ce12847f540c99122121401a83b907a61a7c081808d022602fc033871d1f59027e04f8891090a196c01a83b90c7a040c05f8067019608440709006813f00d444884850cb60adc31e810d113a044c05f806703be1c747da811901c1024e2508411233211ea02cc2b7101a22748c781df0bd2419a021c0d9008600d402c802907b60adc44e80932326044c081916501324552049c04301b200d402c8029056e2274049809f022e457c11d827b2099016634d80cd017a039c84e880d231e20448de82dd0c7a3be477a8f9522aa08e400d870512ae24242508835082207f417a82ef02920a741ad843b0192016407b87dc81cf1c7434c857b1f290336826840d1f29027e0889061023a0e1411d8485028645ea049d06b011a129413d87eb047612140a1917e808703640218029006a0f6c04f8813101e474c44e80cd0126464a066c5930d5a403c1d4904a813f010c01a83db013e464c0d681130219027e02180290c7a027c158915c813f405485786570d6d010e01a80cd0b260adc40888130c7a1a6c44e91bd23a6010c049871d013e0ea441385011f2608e400d81bf06e607f4044810305ae0f547f5409f8702027c0904093822606c408140438b260adc44e86ad1026474c80783a9104e13b42808043112a039a021c535104e15844088873237a0b7431e811b06c2024c8288f5f1ca205242838281003606fc48480590882010a066c035056e204c406889d23a6463c09390a50562457438e81ad0199049e82a808d02ca3e72090cf6f1e96022415f411d84f6418208dc11d1ece046c15b411d881a413a08dc89d0d59039e2c9838101cd045e0a184850ca200d420381d70392044c0ed904c821b061c08140f98c12010433382a5026a0282078c041017d021e01a808681b3036406ec0212221036601a8007008202fc3d880950206001c38e81ad0351034e010912a819b00d4852821d22ba1c740d8824a81972034409863d231e474c10e8f711f7e032604488808177203440991d3231e087205bc34700f501d61ed8074813718bc04d4097800a459200cc72100310256002911280fb01f405b40918da20cc201cc0390289022e37f803a80ef00b4185406b80964422015c1f50055014e035803a807f00fc01d404b80ee00ea021c1e70129001e0038053000e012c045800700860244817802902760322048c0430dc2022e003804b0116001c81b902f0a12000c01d80430c7a22cc27790170a7a0a52045c0d3000e05b440f80290231010e003903b0116001c021408b800e40c404580072076001c31e88b32016025c29290388117001c81d85930116024404f816c8123001c096903a8117001c8178741206d001e0379113000e00ec8814085813e3f4a022c6570199001e0109111010a001c02280910116) (q (ReplayFast.packedGroup 6 0x44e40019134808f19d4023828b0029011e31f86590115005602583df0029010e04d8337220d00ee02183db0cae00dc00a8019007644dc0148f8f008e44ec226815b01563f92023c69b107a1bcc4874043803200ec1ed8657006e005400380f1220d00ee00c83db0cae00dc00a856b22720f6c32b8037002a00d401d40118816004201fc019226d00ee05d908c802b154c01f4013802a004c0168074802b0a84009c0f5002a01dc00985d501cd004e00a80770026010c1a383430bea00bc0d5802d02260a4422980ff00f6031417280d50a5a1e540ca4013805e00542fa802d0356004c03b818d0226017c29682e9009603da009c0150bea01dc01781ab022600240128ab7015a015c1a3803b00be14b417280128077187c2e68570802b00bc089803b0012009455b801502be0774056807f00ad00ee148803a808700bc40382ab0b9a037a01dc1470f4e00ec021802f035600b4089845302e619d42428047018a217414783930ace0b1c19c807b0f2e034406a825f065a05843e5819507aa01c419f86470c86192405c85870a021a5c37e878d00c204c40284061833a249c0694051a26a02548a440478c52175440d403b805e06ac016811300961dac0d18289002a04a2017c02d0356044c111802f0a3a146401d80cb0166011c0e88206808f00b40d58113044600bc28e85190076032c05980b10556065431c826b01c900ee1488087000e01e401d802f0a46146428e85210a0200b411180050356044c2298173002a014403080e900c612142fa80a10b4a099c4038195041e0d9c0dc84ff05d61914320832f018a1a5c14d80730ada203c098823b113a45d4023905a80e740f404680c70ff247dc8cb889b00e6011c8a1408780f206ac016828900c206da03fc283016d01e6148808680770f7c089803b01ba03b414b83bf0dd1014622984d702e500be01687a700a200bc0d58077016a0a4400a407187aa25a42fa405f8c5218842d5857080af06ac0168113100e0aac2fe85ab0c5217342e780770166017c40d405187aa01dc19683df10a6033404e926706ce071a00ac11308a6017c00a402f813a044c0d583d507760d9c01740438356044c3768303064e0c8c2fa4025801224ea00ac02500120052017c199155e064a004c643005e00241ef80ef07ba00e60158010802701ec082828308a50046010910680130094021805100e20f7c008864907ba191c004873b0c020624087816303d208dc15e4009804a010c008801306460c9c192807f027e01440218039004a01c40088327064a01fc2198079020e0bb402b83db07ba190c32384670d260024297824705361782004c01100860c9c012832500f2041c028803900e20c8c06c800700261924323873508d617d409c825b001202a404b80fa80af0094021805100720364008805706460c9c192807f013e004c09f409f804a00e402b832700220c9403c810700fe0c8c03880070c92191c05787350022009403c810707be004c1ee846b0bea04e412d809e815f0f7400383df0026062420f85f50272027e31580a901f5015e02b807180220f6c1ee8333066a1d643ab858480af0f7c00880130c920f74323873b0c0206242aa85790ae6096201cc3df0c920f74323803901f21cec30085550ec2068201cc333066a00e2028c3df01de0f742ac830900a201c402883df213a0f7484d809f001a4212028c3db0c8e01448458057001a040430c80fd015e0022028c3dd00a2456c1ed9119030a4542028c3df22c5010e02880e1008502be1488452813f06d4852407187be0f7417d81091385010e1ef8071008603bc18483dd0ab202bc4e1809f01c604262a0853b22a9038e1ef83dd01c6403a080c3df07ba42b480990b3085242c2057c3df07ba02bc17d8a9301c7427484d8569214902be1ef83dd22c6456c8b8842920a501461ef8071008603bc18483dd0ab2191c00480af00a2001c0478101138a27ac1a9809f87be0f741ce90a280a3004407e809f03b1010e06c804300a2027c3484051808603641dd80e280870364021834b00a1010e06c81eb008502e61ef86490c8e16ac20c85f70e7d01c603880c4812f023c080407187be03bc012809f01b201c4056809705be114a04bc3df002619241ee8647058609ac03d8399073e0e8404b409f804a0734146809f04e101c614886470012023c138820506d60d9c05c80b1090a001c1ef80af0c8e01c4004410187be0f6c37287b680e30f7c00983db02720504038850101f61edc01187da812f025c39f819b0aee078207dc9b9133e07dc4d640f9864e0c9401c40ef8c86191c06b804a81db00cc32c820881bb0a9c01d40db866e001a06cc337001a001a053c005227101b600c8f9e80d3003419b802080ab0034011801b00323e8a022c337223a00348bb4031808a00dc02a9097008a4244002909300621da202ac045211e0424848800521261e9c1458fb90cea121c8398595014e25f484a40458056420a018c06d0062000406c403180623ee432b80548063424401880db00d2403438e8045011e1a2206dc031212206b438e833c81b3042432b804480db1c4484740558b2601540b7908e80ab0224022c765212e00d4022909100aa424c29081d3106e10cc242827680ab03bc84b4045806a00140b590928057036402284470055011606c809b000a44e40368f8f0036) (ReplayFast.packedGroup 5 0x14419b802b00d50046008802d005e0054005402f8b2a047c005402d8016023c00ac2b120e5004600a802d006e00440054015802a022419b802f103d0056016913d006200ec01b8015010900c602b86750e224502016c00b03ea00b400d801f006a00bc01e818f0062016c81e403d80263d4201ac1f50206002c1ac802c8063004c7dc402da11a11e4005c043006a44d40058041007a00b401880eb007e010c0058041045100d6021802d001600c40118041207a018c180802d0206010c016800b0062008c020903d00b21cc2005c00b005a017c081803508ee44d201ac02d00be040c0318043006a05da01fc01b003e3d42005c043007e002a02fc043005602fc005405980c6164c00a9140805b010c01b802c80af0a441458fd280a3001402f400380060302026c0030105012e001822a8093000c35440478006205201fc0030101009600180248073000c8c94033809600e2018cabb017a001a016c1f50015003e00187968017000c06d871d006644d406d80030e3a009c7c1802d1fa60104243800b0cc60162005c0492215000e02b84df0016000c19b910f009a01440079149070200a4032400f8c7a00c402b85390006002c19b910f09be0134028800d0e8a454a005c057006204f4023800f0016042c026803e808f01340238057000644ec00c914c808f011c034805709be002c120804b00e1011e034805709be011c028407180ae06b400581870e1101a6018805700d214e426f83370186000c03882e322a501c60188057027a01a602b800300d20cdc02b8003019200a402b84df00320e0403240698032452202bc11500ad017e19b803880af1a64047804722720cdc889801903aa207a023c1f9009500c6018909900061a72018c047003200c4026c1f900a5011e0fc8021003200aa01dc0131fcd00be009807c802b011c01784df00ae193401d805f0cca005400980d7041a232c09782fd00d201340388811232e121c0674071825e3fa42508089014a4262026c12f009a45442988fe880d33fc47cc8201229d017e01d805f226a004c1368fe4808f017c01d8047226a015c02181cb227a00bc32683dd05fa44fc28484bd211900be1f380570c9a0054034805f007644e489a802f021901a602f8063814e010a030cf8500524442026c5090099017e19b800d00be00ec887405f81b2003419b805701ea00847ea91110cc6010402c405780ae017c006802907ce00ec88791151f0a03d42478fd480bf015c0148005008e00ec89c913522763e3c30785010a120a1489e4057808e015c0218337001a444202bc3e700d2011c01d9103226a44ec02b80131fc9015e011814c80a3))) (q (ReplayFast.packedGroup 4 0x6c407863d080e090c1898f9f104a22cc2e084bb004e23142b085eb06f6212c91288a5005a0cec30c8003003e00e4079905702fa0012016c69b107a203c90e882502fe1dcc4bb8489014620140ff401b866e004488e4017866e3e140068f9c801301247c8400380ba0024092400180160cdc00b8103005a000c000800d07be42942cc8091201e00440248f6c802f004c00b8003000218b47dd4017801600640009098800b00648534003800a426c000c00b000220448de8003002e00b4002802f003607ea017c00b005e00b413a81f707ee15b2017c00b000220448de8003002e00b400281fd003708ec15991568007005c36a8001005a0cdc1ef869b00060dcc081801b009a011c0098fad060a3d4a00dc00b066e000434d83730206005c36a8003005a004400c83df20920c147c84017802e0224046802b003608648a88ff320a61284012804f1f35006e00b8089011a00b4005800507be456c82582fb0e0a012a00bc81f000300b4011801700160cdc00283df000200e4015863d1142412400d805d008a004c08184a510f1006e3f280030a821b548a840018016006401680230016006c002806d00aa000419b82ad00260714081402d866e01ba015c01900150056009810280230e04005c33700a600443b380510016102c01940118022) (q (ReplayFast.packedGroup 3 0x1c015800b001e003400291530b26024400880092091003e0058019066e001488740078022024a002c001000a002c00380171f2a019c7a9801306aa3dda003c001001600a40018015001a001c8b28001094218f42be88a11fda02640074007801600a40018015004600341368007004a11e47dd4015866e0084030400f80264362003c00708f2403a003c42903864292002c011049a000c19b8007001e09b47ea4003801600640028337002a000c00284770c7a0cdc00380251f120074009815321750016001826d1fd5000e19b911d0006438c009805d0eaa3fda001c001011e45cc00580450b263c347858337223a) (ReplayFast.packedGroup 1 0x1005600148a5802b001e0014005800d22a6001c1ee814f0005001e002802b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39341 : (runProg 6 (evenMask 217) (s39341,get4 s39341 0) p39341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  intro h3 h9 h25 h37 h50 h51 h55 h57 h69 h74 h75 h85 h89 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u37 Z2693 37) 49) 55)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s39341 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3392,Z7000,(R u1 Z4 1)⟩,⟨Z920,Z4728,Z920,Z920⟩,⟨Z1759,Z5306,Z1759,Z1759⟩,⟨(R u112 Z2433 112),Z6008,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z192,Z3639,(R Z7305 u75 75),Z192⟩,⟨(R u85 Z1122 85),Z4940,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),Z5413,(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨Z2661,(R Z6270 u75 75),Z2661,Z2661⟩⟩,⟨⟨Z383,Z3847,Z7488,Z383⟩,⟨Z1404,Z5046,Z1404,Z1404⟩,⟨Z2136,Z5648,Z2136,Z2136⟩,⟨Z2996,(R (R Z6524 u25 25) u89 89),Z2996,Z2996⟩⟩,⟨⟨(R Z644 u9 9),Z4212,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1575 32),Z5182,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2285 112),Z5782,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3150,Z6791,Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3439,Z7075,(R u1 Z42 1)⟩,⟨Z969,Z4775,Z969,Z969⟩,⟨Z1808,Z5339,Z1808,Z1808⟩,⟨(R u112 Z2473 112),Z6052,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z265,Z3668,(R (R (R Z7350 u25 25) u75 75) u89 89),Z265⟩,⟨(R Z1169 u21 21),Z4966,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u55 (R u37 Z1989 37) 55),Z5508,(R u55 (R u37 Z1989 37) 55),(R u55 (R u37 Z1989 37) 55)⟩,⟨(R u118 Z2775 118),Z6310,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 Z492 74),Z3870,Z7528,(R u74 Z492 74)⟩,⟨(R u32 Z1432 32),Z5066,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2171 74),Z5681,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3031,Z6576,Z3031,Z3031⟩⟩,⟨⟨Z680,Z4297,Z680,Z680⟩,⟨(R u96 Z1607 96),Z5199,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2331,Z5833,Z2331,Z2331⟩,⟨(R u55 Z3222 55),Z6841,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,Z7100,(R u65 Z127 65)⟩,⟨Z1010,Z4888,Z1010,Z1010⟩,⟨Z1837,Z5359,Z1837,Z1837⟩,⟨(R u113 Z2508 113),(R Z6106 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z309,Z3758,Z7408,Z309⟩,⟨(R u32 Z1221 32),Z4991,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),Z5549,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6364,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u74 Z510 74),Z3981,(R (R Z7587 u25 25) u89 89),(R u74 Z510 74)⟩,⟨(R Z1489 u25 25),Z5085,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2209,Z5710,Z2209,Z2209⟩,⟨Z3052,Z6704,Z3052,Z3052⟩⟩,⟨⟨Z738,Z4489,Z738,Z738⟩,⟨(R u96 Z1646 96),Z5248,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2359 48),Z5864,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6932,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z173,Z3566,Z7138,Z173⟩,⟨Z1037,Z4924,Z1037,Z1037⟩,⟨Z1860,Z5379,Z1860,Z1860⟩,⟨(R u113 Z2603 113),Z6148,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3799,(R (R Z7443 u25 25) u89 89),(R Z348 u69 69)⟩,⟨(R Z1333 u10 10),Z5016,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2084,Z5584,Z2084,Z2084⟩,⟨Z2962,Z6424,Z2962,Z2962⟩⟩,⟨⟨(R u74 Z607 74),Z4089,(R (R Z7715 u25 25) u89 89),(R u74 Z607 74)⟩,⟨(R u32 Z1533 32),Z5140,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2243 48),Z5746,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3103,Z6738,Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4625,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,Z5271,Z1712,Z1712⟩,⟨Z2401,Z5954,Z2401,Z2401⟩,⟨Z3331,Z6957,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,Z7016,(R u65 Z19 65)⟩,⟨Z927,Z4735,Z927,Z927⟩,⟨Z1763,Z5312,Z1763,Z1763⟩,⟨(R u112 Z2437 112),Z6024,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3645,(R Z7314 u75 75),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1127 85),Z4944,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1950 u54 54),Z5417,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2671,(R Z6288 u75 75),Z2671,Z2671⟩⟩,⟨⟨Z398,Z3855,Z7494,Z398⟩,⟨(R (R Z1410 u75 75) u89 89),Z5053,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2144,Z5652,Z2144,Z2144⟩,⟨Z3005,(R (R Z6532 u25 25) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z650,Z4229,Z650,Z650⟩,⟨(R u32 Z1579 32),Z5186,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2302,Z5787,Z2302,Z2302⟩,⟨(R Z3156 u117 117),Z6797,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3451,Z7081,(R u65 Z64 65)⟩,⟨Z979,Z4789,Z979,Z979⟩,⟨Z1812,Z5344,Z1812,Z1812⟩,⟨(R u112 Z2477 112),(R (R Z6060 u25 25) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z287,Z3677,(R Z7355 u75 75),Z287⟩,⟨(R u85 Z1186 85),Z4970,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u55 Z1997 55),Z5526,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u118 Z2779 118),Z6328,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u74 Z498 74),Z3875,Z7537,(R u74 Z498 74)⟩,⟨(R u96 Z1446 96),Z5070,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2180 74),Z5692,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3035,Z6596,Z3035,Z3035⟩⟩,⟨⟨(R Z697 u10 10),Z4337,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1628 32),Z5203,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2340,Z5842,Z2340,Z2340⟩,⟨Z3249,Z6886,Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z152,Z3506,(R (R Z7118 u25 25) u89 89),Z152⟩,⟨Z1017,Z4904,Z1017,Z1017⟩,⟨Z1845,Z5365,Z1845,Z1845⟩,⟨(R u113 Z2518 113),Z6114,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z322 u3 3),Z3762,Z7413,(R Z322 u3 3)⟩,⟨(R u96 Z1236 96),Z4996,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),Z5562,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u118 Z2879 118),Z6380,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z522,Z4017,(R (R Z7688 u25 25) u89 89),Z522⟩,⟨(R u85 Z1507 85),Z5097,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2223,Z5714,Z2223,Z2223⟩,⟨Z3073,Z6713,Z3073,Z3073⟩⟩,⟨⟨Z742,Z4501,Z742,Z742⟩,⟨(R u96 Z1650 96),Z5258,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2363 48),Z5868,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3317,Z6937,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z177,Z3613,Z7152,Z177⟩,⟨Z1041,Z4928,Z1041,Z1041⟩,⟨Z1866,Z5388,Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R Z6234 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z3821,Z7451,Z353⟩,⟨(R u74 Z1353 74),Z5020,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5594,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2976,Z6444,Z2976,Z2976⟩⟩,⟨⟨Z620,Z4109,(R (R Z7721 u25 25) u89 89),Z620⟩,⟨(R u96 Z1547 96),Z5145,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),Z5750,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3109,(R Z6764 u75 75),Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4645,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1730,Z5276,Z1730,Z1730⟩,⟨(R u48 Z2405 48),(R Z5968 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3339,(R (R Z6982 u25 25) u89 89),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,(R Z7062 u75 75),(R u65 Z27 65)⟩,⟨(R Z934 u81 81),Z4756,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5325,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2462 48),(R Z6038 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z247,Z3653,(R Z7323 u75 75),Z247⟩,⟨(R u118 (R u85 Z1131 85) 118),Z4948,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u118 Z1967 118),Z5467,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2675,Z6295,Z2675,Z2675⟩⟩,⟨⟨Z405,Z3860,(R (R Z7513 u25 25) u89 89),Z405⟩,⟨(R u32 Z1414 32),Z5058,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2159 u10 10),Z5662,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6542,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z660,Z4241,Z660,Z660⟩,⟨(R u96 Z1599 96),Z5191,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2311,Z5801,Z2311,Z2311⟩,⟨(R Z3180 u54 54),(R (R Z6829 u25 25) u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,Z7086,(R u65 Z68 65)⟩,⟨(R Z985 u81 81),Z4848,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1817,Z5349,Z1817,Z1817⟩,⟨(R u112 Z2481 112),Z6074,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3703,(R Z7381 u75 75),(R Z294 u69 69)⟩,⟨(R u32 Z1203 32),Z4974,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2025 u101 101),Z5537,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6350,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u74 Z502 74),Z3879,Z7555,(R u74 Z502 74)⟩,⟨(R u96 Z1456 96),Z5074,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2193,Z5699,Z2193,Z2193⟩,⟨Z3044,Z6644,Z3044,Z3044⟩⟩,⟨⟨Z705,Z4389,Z705,Z705⟩,⟨(R u32 Z1634 32),Z5217,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R Z2345 u101 101),Z5852,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3260,Z6892,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z158,Z3515,(R (R Z7125 u25 25) u89 89),Z158⟩,⟨Z1023,Z4910,Z1023,Z1023⟩,⟨Z1850,Z5369,Z1850,Z1850⟩,⟨(R u113 Z2551 113),(R (R Z6127 u25 25) u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z332,Z3767,Z7421,Z332⟩,⟨(R u96 Z1244 96),Z5001,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),Z5573,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2927 113),Z6396,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4056,(R (R Z7695 u25 25) u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨Z1519,Z5122,Z1519,Z1519⟩,⟨Z2232,Z5727,Z2232,Z2232⟩,⟨Z3078,Z6718,Z3078,Z3078⟩⟩,⟨⟨Z765,Z4529,Z765,Z765⟩,⟨(R u96 Z1654 96),Z5263,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2377 112),Z5872,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3321,Z6944,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z184,Z3617,(R Z7293 u75 75),Z184⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4932,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1870,Z5396,Z1870,Z1870⟩,⟨Z2645,(R Z6242 u75 75),Z2645,Z2645⟩⟩,⟨⟨Z366,Z3826,Z7459,Z366⟩,⟨Z1369,Z5031,Z1369,Z1369⟩,⟨Z2121,Z5611,Z2121,Z2121⟩,⟨Z2984,(R (R Z6498 u25 25) u89 89),Z2984,Z2984⟩⟩,⟨⟨Z628,Z4148,(R (R Z7732 u25 25) u89 89),Z628⟩,⟨(R u96 Z1557 96),Z5152,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),Z5765,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6778 u75 75),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4685,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5288,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z5980,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3359,(R (R Z6989 u25 25) u89 89),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3433,Z7069,(R u1 Z36 1)⟩,⟨(R (R Z960 u3 3) u51 51),Z4768,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1797,Z5332,Z1797,Z1797⟩,⟨(R u48 Z2468 48),Z6046,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z260,Z3661,(R (R (R Z7343 u25 25) u75 75) u89 89),Z260⟩,⟨(R u118 Z1141 118),Z4952,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z1972 u101 101),Z5504,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2679,(R (R Z6305 u25 25) u89 89),Z2679,Z2679⟩⟩,⟨⟨(R u74 Z486 74),Z3864,(R (R Z7520 u25 25) u89 89),(R u74 Z486 74)⟩,⟨(R u32 Z1425 32),Z5062,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2166 74),Z5668,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3026,Z6564,Z3026,Z3026⟩⟩,⟨⟨(R Z669 u69 69),Z4269,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1603 96),Z5195,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u37 Z2315 37),Z5824,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R u118 Z3189 118),(R (R Z6836 u25 25) u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,Z7093,(R u65 Z115 65)⟩,⟨Z992,Z4867,Z992,Z992⟩,⟨Z1822,Z5355,Z1822,Z1822⟩,⟨(R u112 Z2485 112),Z6092,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3710,Z7401,(R Z298 u69 69)⟩,⟨(R u32 Z1215 32),Z4979,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2029 u101 101) u119 119),Z5545,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R u55 Z2796 55),(R (R Z6359 u25 25) u89 89),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R u74 Z506 74),Z3886,(R (R Z7581 u25 25) u89 89),(R u74 Z506 74)⟩,⟨Z1466,Z5078,Z1466,Z1466⟩,⟨Z2204,Z5703,Z2204,Z2204⟩,⟨Z3048,Z6652,Z3048,Z3048⟩⟩,⟨⟨Z724,Z4452,Z724,Z724⟩,⟨(R u32 Z1642 32),Z5230,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2349 48),Z5859,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6919 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3533,Z7130,(R Z162 u3 3)⟩,⟨Z1030,Z4916,Z1030,Z1030⟩,⟨Z1856,Z5374,Z1856,Z1856⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6134,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z343,Z3774,(R (R Z7437 u25 25) u89 89),Z343⟩,⟨Z1322,Z5007,Z1322,Z1322⟩,⟨(R u112 Z2073 112),Z5578,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2942 u89 89),(R (R Z6408 u25 25) u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z588 u10 10),Z4072,(R (R Z7702 u25 25) u89 89),(R Z588 u10 10)⟩,⟨(R u32 Z1523 32),Z5133,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2239 u75 75),Z5742,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3088,Z6733,Z3088,Z3088⟩⟩,⟨⟨(R Z773 u75 75),Z4585,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1658 96),Z5267,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2387 112),Z5930,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3325,Z6950,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z188,Z3632,(R Z7298 u75 75),Z188⟩,⟨(R (R Z1117 u21 21) u54 54),Z4936,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u37 Z1886 37),Z5405,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6254 u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z378,Z3830,Z7476,Z378⟩,⟨Z1379,Z5036,Z1379,Z1379⟩,⟨Z2131,Z5624,Z2131,Z2131⟩,⟨Z2991,(R (R Z6507 u25 25) u89 89),Z2991,Z2991⟩⟩,⟨⟨Z638,Z4172,Z7753,Z638⟩,⟨(R u96 Z1561 96),Z5167,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2275 112),Z5775,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3135,Z6783,Z3135,Z3135⟩⟩,⟨⟨(R Z905 u50 50),Z4709,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1751,Z5298,Z1751,Z1751⟩,⟨(R u112 Z2429 112),Z5996,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3382,Z6994,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3393,Z7002,(R u1 Z6 1)⟩,⟨Z921,Z4729,Z921,Z921⟩,⟨Z1760,Z5309,Z1760,Z1760⟩,⟨(R u112 Z2434 112),Z6018,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z193,Z3641,(R Z7307 u75 75),Z193⟩,⟨(R u85 Z1124 85),Z4941,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),Z5414,(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨Z2664,(R Z6272 u75 75),Z2664,Z2664⟩⟩,⟨⟨Z385,Z3850,(R (R Z7490 u25 25) u89 89),Z385⟩,⟨(R (R Z1407 u75 75) u89 89),Z5047,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2138,Z5649,Z2138,Z2138⟩,⟨Z2997,(R (R Z6526 u25 25) u89 89),Z2997,Z2997⟩⟩,⟨⟨Z645,Z4216,Z645,Z645⟩,⟨(R u32 Z1576 32),Z5183,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2286 112),Z5784,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3152 u117 117),Z6793,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3443,Z7076,(R u1 Z45 1)⟩,⟨Z970,Z4778,Z970,Z970⟩,⟨Z1809,Z5340,Z1809,Z1809⟩,⟨(R u112 Z2474 112),(R (R Z6057 u25 25) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z267,Z3670,(R (R (R Z7351 u25 25) u75 75) u89 89),Z267⟩,⟨(R u85 Z1175 85),Z4967,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1990 37),Z5511,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u118 Z2776 118),Z6312,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 Z495 74),Z3871,Z7529,(R u74 Z495 74)⟩,⟨(R u96 Z1440 96),Z5067,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2172 74),Z5683,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3032,Z6580,Z3032,Z3032⟩⟩,⟨⟨(R Z692 u10 10),Z4301,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1608 96),Z5200,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2333,Z5834,Z2333,Z2333⟩,⟨Z3223,Z6847,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,Z7101,(R u65 Z130 65)⟩,⟨Z1014,Z4900,Z1014,Z1014⟩,⟨Z1839,Z5360,Z1839,Z1839⟩,⟨(R u113 Z2509 113),(R Z6108 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z310,Z3759,Z7409,Z310⟩,⟨(R u96 Z1229 96),Z4992,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),Z5550,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6366,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u74 Z511 74),Z3989,Z7588,(R u74 Z511 74)⟩,⟨(R u85 Z1500 85),Z5086,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2214,Z5711,Z2214,Z2214⟩,⟨Z3054,Z6708,Z3054,Z3054⟩⟩,⟨⟨Z739,Z4492,Z739,Z739⟩,⟨(R u96 Z1647 96),Z5250,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2360 48),Z5865,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6933,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z174,Z3575,Z7139,Z174⟩,⟨Z1038,Z4925,Z1038,Z1038⟩,⟨Z1863,Z5380,Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z6160,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z349 u69 69),Z3800,Z7444,(R Z349 u69 69)⟩,⟨(R u74 Z1347 74),Z5017,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5585,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2965,Z6426,Z2965,Z2965⟩⟩,⟨⟨Z611,Z4092,(R (R Z7716 u25 25) u89 89),Z611⟩,⟨(R u32 Z1534 32),Z5141,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2247 48),Z5747,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3104,Z6739,Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4629,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,Z5272,Z1723,Z1723⟩,⟨(R u48 Z2402 48),Z5956,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3333,Z6958,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R Z7054 u75 75),(R u65 Z21 65)⟩,⟨(R Z930 u81 81),Z4739,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1765,Z5317,Z1765,Z1765⟩,⟨(R u48 Z2456 48),Z6026,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u1 Z205 1),Z3647,(R Z7318 u75 75),(R u1 Z205 1)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z4945,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u118 Z1962 118),Z5454,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2672,(R Z6290 u75 75),Z2672,Z2672⟩⟩,⟨⟨Z400,Z3856,Z7495,Z400⟩,⟨(R Z1411 u75 75),Z5055,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2150,Z5653,Z2150,Z2150⟩,⟨Z3006,Z6533,Z3006,Z3006⟩⟩,⟨⟨Z651,Z4233,Z651,Z651⟩,⟨(R u32 Z1580 32),Z5188,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2305,Z5788,Z2305,Z2305⟩,⟨(R Z3157 u117 117),Z6804,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,Z7082,(R u65 Z65 65)⟩,⟨Z980,Z4793,Z980,Z980⟩,⟨Z1813,Z5345,Z1813,Z1813⟩,⟨(R u112 Z2478 112),Z6062,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z288,Z3697,(R Z7360 u75 75),Z288⟩,⟨(R u85 Z1188 85),Z4971,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2010,Z5529,Z2010,Z2010⟩,⟨(R u118 Z2780 118),Z6340,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u74 Z499 74),Z3876,Z7538,(R u74 Z499 74)⟩,⟨(R u96 Z1450 96),Z5071,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2182 74),Z5694,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3041,Z6598,Z3041,Z3041⟩⟩,⟨⟨(R u74 Z702 74),Z4345,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1629 32),Z5205,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2342 u101 101),Z5846,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3250,Z6887,Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z153,Z3510,(R (R Z7119 u25 25) u89 89),Z153⟩,⟨Z1018,Z4905,Z1018,Z1018⟩,⟨Z1846,Z5366,Z1846,Z1846⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6116,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨(R Z323 u3 3),Z3763,Z7414,(R Z323 u3 3)⟩,⟨(R u96 Z1238 96),Z4997,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z5563,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2891 u119 119),Z6390,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z531,Z4025,(R (R Z7690 u25 25) u89 89),Z531⟩,⟨Z1508,Z5100,Z1508,Z1508⟩,⟨Z2226,Z5715,Z2226,Z2226⟩,⟨Z3074,(R Z6715 u75 75),Z3074,Z3074⟩⟩,⟨⟨Z748,Z4509,Z748,Z748⟩,⟨(R u96 Z1651 96),Z5259,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2364 48),Z5869,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3318,Z6939,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z179,Z3614,Z7157,Z179⟩,⟨(R u85 Z1070 85),Z4929,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1867,Z5390,Z1867,Z1867⟩,⟨(R u113 Z2617 113),(R Z6236 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z3822,Z7454,Z354⟩,⟨(R Z1355 u89 89),Z5021,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2110,Z5597,Z2110,Z2110⟩,⟨Z2978,Z6448,Z2978,Z2978⟩⟩,⟨⟨Z621,Z4117,(R (R Z7722 u25 25) u89 89),Z621⟩,⟨(R u96 Z1548 96),Z5146,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),Z5751,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3115,(R Z6765 u75 75),Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4676,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5280,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z5974,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3341,(R (R Z6983 u25 25) u89 89),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3428,(R Z7066 u75 75),(R u65 Z32 65)⟩,⟨Z936,Z4757,Z936,Z936⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5327,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2463 48),(R Z6040 u75 75),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z249,Z3654,(R Z7325 u75 75),Z249⟩,⟨(R u118 Z1137 118),Z4949,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1968,Z5470,Z1968,Z1968⟩,⟨Z2676,Z6296,Z2676,Z2676⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3861,(R (R Z7515 u25 25) u89 89),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u32 Z1419 32),Z5059,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2161 u10 10),Z5665,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6546,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4245,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1600 96),Z5192,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u37 Z2312 37),Z5813,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3181,(R (R Z6830 u25 25) u89 89),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3460,Z7088,(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z986 u81 81),Z4854,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1818,Z5350,Z1818,Z1818⟩,⟨(R u112 Z2482 112),Z6076,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3704,(R Z7397 u75 75),(R Z295 u69 69)⟩,⟨(R u32 Z1209 32),Z4976,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2026 u101 101) u119 119),Z5542,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6352,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u74 Z503 74),Z3880,Z7565,(R u74 Z503 74)⟩,⟨(R u96 Z1457 96),Z5075,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2201,Z5700,Z2201,Z2201⟩,⟨Z3045,Z6646,Z3045,Z3045⟩⟩,⟨⟨(R u74 Z714 74),Z4397,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1635 32),Z5224,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R Z2346 u101 101),Z5855,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨(R Z3261 u119 119),Z6894,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z159,Z3528,(R (R Z7126 u25 25) u89 89),Z159⟩,⟨Z1024,Z4911,Z1024,Z1024⟩,⟨Z1852,Z5370,Z1852,Z1852⟩,⟨(R u113 Z2552 113),(R (R Z6128 u25 25) u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z333,Z3769,Z7422,Z333⟩,⟨(R u96 Z1245 96),Z5002,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),Z5574,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2930 113),Z6398,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4060,(R (R Z7696 u25 25) u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5127,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2236,Z5733,Z2236,Z2236⟩,⟨Z3080,(R (R Z6720 u25 25) u89 89),Z3080,Z3080⟩⟩,⟨⟨Z766,Z4536,Z766,Z766⟩,⟨(R u96 Z1655 96),Z5264,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2378 112),Z5879,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3322,Z6946,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z185,Z3618,(R Z7294 u75 75),Z185⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4933,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1873 37),Z5397,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2646,(R Z6244 u75 75),Z2646,Z2646⟩⟩,⟨⟨Z374,Z3827,Z7460,Z374⟩,⟨Z1370,Z5033,Z1370,Z1370⟩,⟨Z2122,Z5612,Z2122,Z2122⟩,⟨Z2985,(R (R Z6500 u25 25) u89 89),Z2985,Z2985⟩⟩,⟨⟨Z632,Z4152,Z7734,Z632⟩,⟨(R u96 Z1558 96),Z5154,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),Z5767,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6779,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4689,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5289,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R (R Z5986 u25 25) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3372,(R (R Z6990 u25 25) u89 89),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3434,(R (R Z7071 u25 25) u89 89),(R u1 Z38 1)⟩,⟨(R (R Z962 u3 3) u51 51),Z4772,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1798,Z5334,Z1798,Z1798⟩,⟨(R u48 Z2469 48),Z6047,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z261,Z3663,(R (R (R Z7344 u25 25) u75 75) u89 89),Z261⟩,⟨Z1148,Z4956,Z1148,Z1148⟩,⟨Z1977,Z5505,Z1977,Z1977⟩,⟨Z2680,(R (R Z6306 u25 25) u89 89),Z2680,Z2680⟩⟩,⟨⟨(R u74 Z488 74),Z3866,(R (R Z7521 u25 25) u89 89),(R u74 Z488 74)⟩,⟨(R u32 Z1426 32),Z5063,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2167,Z5669,Z2167,Z2167⟩,⟨Z3028,Z6566,Z3028,Z3028⟩⟩,⟨⟨(R Z670 u69 69),Z4281,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1604 96),Z5196,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2318,Z5825,Z2318,Z2318⟩,⟨(R u118 Z3202 118),(R (R Z6837 u25 25) u89 89),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,Z7094,(R u65 Z117 65)⟩,⟨Z993,Z4879,Z993,Z993⟩,⟨Z1825,Z5356,Z1825,Z1825⟩,⟨(R u112 Z2487 112),Z6094,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z299,Z3716,Z7402,Z299⟩,⟨(R u32 Z1216 32),Z4981,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),Z5546,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 Z2797 55),(R (R Z6360 u25 25) u89 89),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u74 Z507 74),Z3906,(R (R Z7582 u25 25) u89 89),(R u74 Z507 74)⟩,⟨Z1476,Z5080,Z1476,Z1476⟩,⟨Z2205,Z5704,Z2205,Z2205⟩,⟨Z3049,Z6664,Z3049,Z3049⟩⟩,⟨⟨Z735,Z4473,Z735,Z735⟩,⟨(R u96 Z1643 96),Z5237,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2350 48),Z5861,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z6921 u25 25) u75 75) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3534,Z7131,(R Z164 u3 3)⟩,⟨Z1031,Z4921,Z1031,Z1031⟩,⟨Z1857,Z5375,Z1857,Z1857⟩,⟨(R u113 Z2556 113),Z6136,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z344,Z3793,(R (R Z7438 u25 25) u89 89),Z344⟩,⟨Z1325,Z5013,Z1325,Z1325⟩,⟨(R u112 Z2074 112),Z5581,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2946,Z6410,Z2946,Z2946⟩⟩,⟨⟨Z590,Z4076,(R (R Z7703 u25 25) u89 89),Z590⟩,⟨(R u32 Z1530 32),Z5137,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2240 u75 75),Z5743,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3092,Z6734,Z3092,Z3092⟩⟩,⟨⟨Z774,Z4588,Z774,Z774⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5268,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2388 112),Z5942,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3326,Z6952,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z189,Z3633,(R Z7300 u75 75),Z189⟩,⟨(R (R Z1119 u21 21) u54 54),Z4937,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z5409,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6260 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z379,Z3831,Z7477,Z379⟩,⟨Z1380,Z5041,Z1380,Z1380⟩,⟨Z2133,Z5631,Z2133,Z2133⟩,⟨Z2993,(R (R Z6508 u25 25) u89 89),Z2993,Z2993⟩⟩,⟨⟨(R Z639 u9 9),Z4189,Z7776,(R Z639 u9 9)⟩,⟨Z1572,Z5173,Z1572,Z1572⟩,⟨(R u112 Z2279 112),Z5776,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3138,Z6784,Z3138,Z3138⟩⟩,⟨⟨(R Z906 u50 50),Z4717,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1752,Z5303,Z1752,Z1752⟩,⟨(R u112 Z2430 112),Z6002,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3384,Z6995,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3394,Z7003,(R u1 Z13 1)⟩,⟨Z922,Z4732,Z922,Z922⟩,⟨Z1761,Z5310,Z1761,Z1761⟩,⟨(R u112 Z2435 112),Z6020,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,(R (R (R Z7309 u25 25) u75 75) u89 89),(R u1 Z195 1)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z4942,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1924,Z5415,Z1924,Z1924⟩,⟨Z2669,(R Z6284 u75 75),Z2669,Z2669⟩⟩,⟨⟨Z391,Z3852,Z7491,Z391⟩,⟨(R Z1408 u89 89),Z5048,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2141,Z5650,Z2141,Z2141⟩,⟨Z2998,(R (R Z6528 u25 25) u89 89),Z2998,Z2998⟩⟩,⟨⟨Z647,Z4217,Z647,Z647⟩,⟨(R u32 Z1577 32),Z5184,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2287 112),Z5785,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3153 u117 117),(R (R Z6795 u25 25) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3445,Z7079,(R u65 Z62 65)⟩,⟨Z971,Z4779,Z971,Z971⟩,⟨Z1810,Z5342,Z1810,Z1810⟩,⟨(R u112 Z2475 112),(R (R Z6058 u25 25) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z269,Z3672,(R (R (R Z7352 u25 25) u75 75) u89 89),Z269⟩,⟨(R u85 Z1177 85),Z4968,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u55 (R u37 Z1993 37) 55),Z5524,(R u55 (R u37 Z1993 37) 55),(R u55 (R u37 Z1993 37) 55)⟩,⟨(R u118 Z2777 118),Z6314,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u74 Z496 74),Z3873,Z7530,(R u74 Z496 74)⟩,⟨(R u96 Z1444 96),Z5068,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2177 74),Z5684,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3033,Z6592,Z3033,Z3033⟩⟩,⟨⟨(R Z693 u10 10),Z4309,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1624,Z5201,Z1624,Z1624⟩,⟨Z2334,Z5836,Z2334,Z2334⟩,⟨(R u55 Z3228 55),Z6849,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3503,Z7104,(R Z139 u75 75)⟩,⟨Z1015,Z4902,Z1015,Z1015⟩,⟨Z1843,Z5362,Z1843,Z1843⟩,⟨(R u113 Z2512 113),Z6110,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z320,Z3760,Z7410,Z320⟩,⟨(R u96 Z1232 96),Z4994,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),Z5560,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,Z6374,Z2840,Z2840⟩⟩,⟨⟨Z518,Z4001,Z7602,Z518⟩,⟨(R u85 Z1501 85),Z5091,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2217,Z5712,Z2217,Z2217⟩,⟨Z3055,Z6710,Z3055,Z3055⟩⟩,⟨⟨Z740,Z4496,Z740,Z740⟩,⟨(R u96 Z1648 96),Z5253,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2361 48),Z5866,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6935 u25 25) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z175,Z3589,Z7142,Z175⟩,⟨Z1039,Z4926,Z1039,Z1039⟩,⟨Z1864,Z5381,Z1864,Z1864⟩,⟨(R u113 Z2605 113),Z6164,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3818,Z7446,(R Z350 u69 69)⟩,⟨(R u74 Z1349 74),Z5018,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5586,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6428,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z616 u75 75),Z4097,(R (R Z7717 u25 25) u89 89),(R Z616 u75 75)⟩,⟨(R u32 Z1535 32),Z5143,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2248 48),Z5748,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3105,Z6741,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4633,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1725,Z5274,Z1725,Z1725⟩,⟨(R u48 Z2403 48),Z5960,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3335,(R (R Z6960 u25 25) u89 89),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3424,(R Z7055 u75 75),(R u65 Z23 65)⟩,⟨(R Z932 u81 81),Z4745,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5319,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z6030,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3649,(R (R (R Z7321 u25 25) u75 75) u89 89),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1129 85),Z4946,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1963,Z5459,Z1963,Z1963⟩,⟨Z2673,(R Z6292 u75 75),Z2673,Z2673⟩⟩,⟨⟨Z403,Z3858,Z7498,Z403⟩,⟨(R (R Z1412 u75 75) u89 89),Z5056,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2153,Z5658,Z2153,Z2153⟩,⟨Z3009,Z6535,Z3009,Z3009⟩⟩,⟨⟨Z654,Z4236,Z654,Z654⟩,⟨(R u32 Z1581 32),Z5189,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2307,Z5790,Z2307,Z2307⟩,⟨Z3158,Z6805,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3454,(R (R Z7084 u25 25) u89 89),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z983 u81 81),Z4839,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1814,Z5346,Z1814,Z1814⟩,⟨(R u112 Z2479 112),Z6064,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z289,Z3699,(R Z7368 u75 75),Z289⟩,⟨Z1191,Z4972,Z1191,Z1191⟩,⟨Z2021,Z5530,Z2021,Z2021⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6342,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u74 Z500 74),Z3877,Z7550,(R u74 Z500 74)⟩,⟨(R u96 Z1451 96),Z5072,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2183,Z5695,Z2183,Z2183⟩,⟨Z3042,Z6600,Z3042,Z3042⟩⟩,⟨⟨(R u74 Z703 74),Z4352,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1632 32),Z5211,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2343 u101 101),Z5849,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3253,(R (R Z6890 u25 25) u89 89),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z154,Z3512,(R (R Z7121 u25 25) u89 89),Z154⟩,⟨Z1019,Z4907,Z1019,Z1019⟩,⟨Z1847,Z5367,Z1847,Z1847⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6120,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3764,Z7416,(R Z326 u3 3)⟩,⟨(R u96 Z1241 96),Z4999,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),Z5564,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2921 113),Z6392,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4037,(R (R Z7691 u25 25) u89 89),(R (R Z533 u3 3) u9 9)⟩,⟨(R u85 Z1512 85),Z5110,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2227,Z5716,Z2227,Z2227⟩,⟨Z3075,Z6716,Z3075,Z3075⟩⟩,⟨⟨Z749,Z4512,Z749,Z749⟩,⟨(R u96 Z1652 96),Z5260,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2375 112),Z5870,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3319,Z6940,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z180,Z3615,Z7160,Z180⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4930,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1868,Z5393,Z1868,Z1868⟩,⟨(R Z2626 u119 119),(R Z6238 u75 75),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z359,Z3823,Z7455,Z359⟩,⟨Z1360,Z5029,Z1360,Z1360⟩,⟨Z2112,Z5603,Z2112,Z2112⟩,⟨Z2979,(R (R Z6494 u25 25) u89 89),Z2979,Z2979⟩⟩,⟨⟨Z622,Z4124,(R (R Z7730 u25 25) u89 89),Z622⟩,⟨(R u96 Z1549 96),Z5147,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),Z5760,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3121,(R (R (R Z6768 u25 25) u75 75) u89 89),Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4677,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1734 u33 33),Z5286,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2407 48),Z5976,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3351,(R (R Z6985 u25 25) u89 89),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3430,(R Z7067 u75 75),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z941,Z4762,Z941,Z941⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5328,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z6042,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z250,Z3656,(R Z7329 u75 75),Z250⟩,⟨Z1138,Z4950,Z1138,Z1138⟩,⟨(R u118 Z1969 118),Z5499,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2677,Z6298,Z2677,Z2677⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3862,(R (R Z7516 u25 25) u89 89),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1420 32),Z5060,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2162 u10 10),Z5666,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6548,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4249,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1601 96),Z5193,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u37 Z2313 37),Z5815,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R Z3182 u54 54),(R (R Z6832 u25 25) u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3465,Z7089,(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z988 u81 81),Z4860,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1819,Z5351,Z1819,Z1819⟩,⟨(R u112 Z2483 112),Z6078,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3706,Z7398,(R Z296 u69 69)⟩,⟨(R u32 Z1210 32),Z4977,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2027 u101 101) u119 119),Z5543,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R Z6357 u25 25) u89 89),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u74 Z504 74),Z3881,(R (R Z7578 u25 25) u89 89),(R u74 Z504 74)⟩,⟨(R u96 Z1458 96),Z5076,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2202,Z5701,Z2202,Z2202⟩,⟨Z3046,Z6648,Z3046,Z3046⟩⟩,⟨⟨(R u74 Z715 74),Z4437,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1636 32),Z5225,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2347 u101 101),Z5856,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨(R Z3262 u119 119),Z6900,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z160,Z3530,(R (R Z7127 u25 25) u89 89),Z160⟩,⟨Z1025,Z4913,Z1025,Z1025⟩,⟨Z1853,Z5371,Z1853,Z1853⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6130,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z334,Z3771,(R (R Z7434 u25 25) u89 89),Z334⟩,⟨(R u96 Z1247 96),Z5004,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z5576,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2933 113),Z6400,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z565,Z4065,(R (R Z7698 u25 25) u89 89),Z565⟩,⟨(R u32 Z1521 32),Z5128,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2237 u75 75),Z5738,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3086,Z6721,Z3086,Z3086⟩⟩,⟨⟨(R Z771 u75 75),Z4557,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1656 96),Z5265,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2385 112),(R Z5891 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3323,(R (R Z6948 u25 25) u89 89),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z186,Z3619,(R (R (R Z7296 u25 25) u75 75) u89 89),Z186⟩,⟨Z1095,Z4934,Z1095,Z1095⟩,⟨(R u37 Z1875 37),Z5403,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2647,(R (R (R Z6250 u25 25) u75 75) u89 89),Z2647,Z2647⟩⟩,⟨⟨Z375,Z3828,Z7468,Z375⟩,⟨Z1377,Z5034,Z1377,Z1377⟩,⟨Z2125,Z5614,Z2125,Z2125⟩,⟨Z2987,(R (R Z6505 u25 25) u89 89),Z2987,Z2987⟩⟩,⟨⟨Z633,Z4153,Z7735,Z633⟩,⟨(R u96 Z1559 96),Z5156,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),Z5771,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6780,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z883,Z4693,Z883,Z883⟩,⟨Z1749,Z5291,Z1749,Z1749⟩,⟨(R u48 Z2411 48),Z5990,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3375,(R (R Z6991 u25 25) u89 89),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3436,Z7072,(R u1 Z39 1)⟩,⟨Z967,Z4773,Z967,Z967⟩,⟨Z1799,Z5336,Z1799,Z1799⟩,⟨(R u48 Z2471 48),Z6048,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z262,Z3665,(R (R (R Z7346 u25 25) u75 75) u89 89),Z262⟩,⟨(R u55 Z1155 55),Z4958,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u37 Z1978 37),Z5506,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u118 Z2771 118),(R (R Z6307 u25 25) u89 89),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u74 Z489 74),Z3868,Z7522,(R u74 Z489 74)⟩,⟨(R u32 Z1430 32),Z5064,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2169 74),Z5671,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3029,Z6568,Z3029,Z3029⟩⟩,⟨⟨Z671,Z4289,Z671,Z671⟩,⟨(R u96 Z1605 96),Z5197,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2327,Z5827,Z2327,Z2327⟩,⟨Z3207,(R (R Z6838 u25 25) u89 89),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R (R Z7096 u25 25) u89 89),(R u65 Z118 65)⟩,⟨Z999,Z4880,Z999,Z999⟩,⟨Z1828,Z5357,Z1828,Z1828⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z6096,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩⟩,⟨⟨Z300,Z3733,Z7404,Z300⟩,⟨(R u32 Z1218 32),Z4983,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),Z5547,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u55 Z2807 55),Z6362,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u74 Z508 74),Z3942,(R (R Z7585 u25 25) u89 89),(R u74 Z508 74)⟩,⟨Z1482,Z5082,Z1482,Z1482⟩,⟨Z2206,Z5706,Z2206,Z2206⟩,⟨Z3050,Z6668,Z3050,Z3050⟩⟩,⟨⟨Z736,Z4477,Z736,Z736⟩,⟨(R u96 Z1644 96),Z5242,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2351 48),Z5862,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6926 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3536,Z7135,(R Z165 u3 3)⟩,⟨Z1035,Z4922,Z1035,Z1035⟩,⟨Z1858,Z5376,Z1858,Z1858⟩,⟨(R u113 Z2557 113),Z6142,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z346,Z3794,(R (R Z7441 u25 25) u89 89),Z346⟩,⟨(R (R Z1328 u10 10) u25 25),Z5014,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u112 Z2076 112),Z5582,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2958,Z6412,Z2958,Z2958⟩⟩,⟨⟨(R Z591 u10 10),Z4084,(R (R Z7704 u25 25) u89 89),(R Z591 u10 10)⟩,⟨(R u32 Z1531 32),Z5138,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2241 u75 75),Z5744,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3099,Z6735,Z3099,Z3099⟩⟩,⟨⟨(R Z775 u75 75),Z4589,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5269,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2389 112),Z5943,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3327,Z6953,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z190,Z3635,(R Z7301 u75 75),Z190⟩,⟨(R (R Z1120 u21 21) u54 54),Z4938,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5410,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6266 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z380,Z3832,Z7486,Z380⟩,⟨(R Z1384 u25 25),Z5042,(R Z1384 u25 25),(R Z1384 u25 25)⟩,⟨Z2134,Z5637,Z2134,Z2134⟩,⟨Z2994,(R (R Z6510 u25 25) u89 89),Z2994,Z2994⟩⟩,⟨⟨(R Z640 u9 9),Z4192,Z7781,(R Z640 u9 9)⟩,⟨(R u32 Z1573 32),Z5177,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2280 112),Z5778,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3141,Z6786,Z3141,Z3141⟩⟩,⟨⟨(R Z907 u50 50),Z4720,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1753,Z5304,Z1753,Z1753⟩,⟨(R u112 Z2431 112),Z6004,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3385,Z6998,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3395,Z7008,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨Z924,Z4734,Z924,Z924⟩,⟨Z1762,Z5311,Z1762,Z1762⟩,⟨(R u112 Z2436 112),Z6022,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u1 Z199 1),Z3644,(R Z7310 u75 75),(R u1 Z199 1)⟩,⟨(R u85 Z1126 85),Z4943,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1931 37),Z5416,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2670,(R Z6286 u75 75),Z2670,Z2670⟩⟩,⟨⟨Z392,Z3854,Z7492,Z392⟩,⟨(R (R Z1409 u75 75) u89 89),Z5052,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2142,Z5651,Z2142,Z2142⟩,⟨Z2999,(R (R Z6530 u25 25) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z648,Z4221,Z648,Z648⟩,⟨(R u32 Z1578 32),Z5185,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,Z5786,Z2295,Z2295⟩,⟨(R Z3155 u117 117),Z6796,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3446,Z7080,(R u74 (R u65 Z63 65) 74)⟩,⟨Z972,Z4787,Z972,Z972⟩,⟨Z1811,Z5343,Z1811,Z1811⟩,⟨(R u112 Z2476 112),(R (R Z6059 u25 25) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z270,Z3675,(R Z7353 u75 75),Z270⟩,⟨(R u85 Z1185 85),Z4969,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u55 Z1996 55),Z5525,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u118 Z2778 118),Z6323,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u74 Z497 74),Z3874,Z7532,(R u74 Z497 74)⟩,⟨(R u96 Z1445 96),Z5069,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2178 74),Z5689,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3034,Z6594,Z3034,Z3034⟩⟩,⟨⟨(R Z694 u10 10),Z4333,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1627 32),Z5202,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2337,Z5837,Z2337,Z2337⟩,⟨Z3234,Z6850,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z141,Z3505,Z7105,Z141⟩,⟨Z1016,Z4903,Z1016,Z1016⟩,⟨Z1844,Z5363,Z1844,Z1844⟩,⟨(R u113 Z2513 113),Z6112,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z321 u3 3),Z3761,(R (R Z7412 u25 25) u89 89),(R Z321 u3 3)⟩,⟨(R u96 Z1235 96),Z4995,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),Z5561,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2866 u54 54),Z6378,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z519,Z4013,Z7617,Z519⟩,⟨(R u85 Z1506 85),Z5092,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2218,Z5713,Z2218,Z2218⟩,⟨Z3056,Z6712,Z3056,Z3056⟩⟩,⟨⟨Z741,Z4497,Z741,Z741⟩,⟨(R u96 Z1649 96),Z5257,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2362 48),Z5867,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6936,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z176,Z3591,Z7144,Z176⟩,⟨Z1040,Z4927,Z1040,Z1040⟩,⟨Z1865,Z5387,Z1865,Z1865⟩,⟨(R u113 Z2615 113),Z6168,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3820,Z7447,(R Z352 u69 69)⟩,⟨(R u74 Z1350 74),Z5019,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5588,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6440,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z618,Z4100,(R (R Z7720 u25 25) u89 89),Z618⟩,⟨(R u96 Z1546 96),Z5144,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2249 48),Z5749,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3108,Z6742,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4637,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1727,Z5275,Z1727,Z1727⟩,⟨(R u48 Z2404 48),(R Z5966 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3337,Z6961,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3425,(R (R (R Z7057 u25 25) u75 75) u89 89),(R u65 Z25 65)⟩,⟨(R Z933 u81 81),Z4751,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5322,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2461 48),Z6032,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3651,(R Z7322 u75 75),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z4947,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u118 Z1966 118),Z5466,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2674,Z6294,Z2674,Z2674⟩⟩,⟨⟨Z404,Z3859,(R (R Z7512 u25 25) u89 89),Z404⟩,⟨Z1413,Z5057,Z1413,Z1413⟩,⟨(R Z2158 u10 10),Z5661,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3018,Z6536,Z3018,Z3018⟩⟩,⟨⟨Z656,Z4237,Z656,Z656⟩,⟨(R u32 Z1582 32),Z5190,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u37 Z2310 37),Z5791,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨(R Z3179 u54 54),(R (R Z6807 u25 25) u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3455,Z7085,(R u65 Z67 65)⟩,⟨(R Z984 u81 81),Z4843,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1815,Z5347,Z1815,Z1815⟩,⟨(R u112 Z2480 112),Z6066,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z293,Z3701,(R Z7369 u75 75),Z293⟩,⟨(R Z1199 u119 119),Z4973,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2024 u101 101) u119 119),Z5531,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6344,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u74 Z501 74),Z3878,Z7551,(R u74 Z501 74)⟩,⟨(R u96 Z1452 96),Z5073,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,Z5697,Z2189,Z2189⟩,⟨Z3043,Z6632,Z3043,Z3043⟩⟩,⟨⟨(R u74 Z704 74),Z4384,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1633 32),Z5212,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2344,Z5851,Z2344,Z2344⟩,⟨(R Z3259 u119 119),Z6891,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨Z156,Z3514,(R (R Z7122 u25 25) u89 89),Z156⟩,⟨Z1021,Z4909,Z1021,Z1021⟩,⟨Z1848,Z5368,Z1848,Z1848⟩,⟨(R u113 Z2550 113),(R (R Z6126 u25 25) u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z331,Z3765,Z7420,Z331⟩,⟨(R u96 Z1242 96),Z5000,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),Z5565,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2924 113),Z6394,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4045,(R (R Z7694 u25 25) u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1515 u89 89),Z5116,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2229,Z5720,Z2229,Z2229⟩,⟨Z3077,Z6717,Z3077,Z3077⟩⟩,⟨⟨Z764,Z4521,Z764,Z764⟩,⟨(R u96 Z1653 96),Z5262,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2376 112),Z5871,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3320,Z6943,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z183,Z3616,Z7161,Z183⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4931,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1869,Z5394,Z1869,Z1869⟩,⟨Z2628,(R Z6240 u75 75),Z2628,Z2628⟩⟩,⟨⟨Z360,Z3824,Z7458,Z360⟩,⟨Z1368,Z5030,Z1368,Z1368⟩,⟨Z2115,Z5610,Z2115,Z2115⟩,⟨Z2982,(R (R Z6496 u25 25) u89 89),Z2982,Z2982⟩⟩,⟨⟨Z627,Z4129,(R (R Z7731 u25 25) u89 89),Z627⟩,⟨(R u96 Z1556 96),Z5151,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),Z5764,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z6770 u75 75),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4681,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5287,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z5978,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3357,(R (R Z6986 u25 25) u89 89),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3432,Z7068,Z35⟩,⟨(R (R Z959 u3 3) u51 51),Z4763,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1796,Z5330,Z1796,Z1796⟩,⟨(R u48 Z2466 48),Z6044,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z258,Z3658,(R Z7331 u75 75),Z258⟩,⟨(R u118 Z1140 118),Z4951,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1970 118),Z5500,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2678,Z6300,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z450 65),Z3863,(R (R Z7519 u25 25) u89 89),(R u65 Z450 65)⟩,⟨(R u32 Z1424 32),Z5061,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2164,Z5667,Z2164,Z2164⟩,⟨(R (R Z3025 u51 51) u57 57),Z6560,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4260,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1602 96),Z5194,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2314,Z5816,Z2314,Z2314⟩,⟨(R Z3184 u54 54),(R (R Z6833 u25 25) u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,Z7092,(R u65 Z71 65)⟩,⟨Z989,Z4863,Z989,Z989⟩,⟨Z1821,Z5353,Z1821,Z1821⟩,⟨(R u112 Z2484 112),Z6080,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3708,(R (R Z7400 u25 25) u89 89),(R Z297 u69 69)⟩,⟨(R u32 Z1212 32),Z4978,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2028 u119 119),Z5544,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u55 Z2795 55),(R (R Z6358 u25 25) u89 89),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u74 Z505 74),Z3884,(R (R Z7579 u25 25) u89 89),(R u74 Z505 74)⟩,⟨Z1463,Z5077,Z1463,Z1463⟩,⟨Z2203,Z5702,Z2203,Z2203⟩,⟨Z3047,Z6650,Z3047,Z3047⟩⟩,⟨⟨Z721,Z4445,Z721,Z721⟩,⟨(R u32 Z1638 32),Z5227,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2348,Z5857,Z2348,Z2348⟩,⟨Z3264,(R Z6918 u75 75),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z161,Z3531,Z7128,Z161⟩,⟨Z1028,Z4915,Z1028,Z1028⟩,⟨Z1854,Z5372,Z1854,Z1854⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6132,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z336,Z3773,(R (R Z7435 u25 25) u89 89),Z336⟩,⟨Z1307,Z5006,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z5577,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2936 113),(R (R Z6406 u25 25) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z586 u10 10),Z4068,(R (R Z7699 u25 25) u89 89),(R Z586 u10 10)⟩,⟨(R u32 Z1522 32),Z5132,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2238 u75 75),Z5741,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3087,Z6722,Z3087,Z3087⟩⟩,⟨⟨(R Z772 u75 75),Z4577,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1657 96),Z5266,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2386 112),Z5914,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3324,Z6949,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z187,Z3620,(R Z7297 u75 75),Z187⟩,⟨(R Z1116 u21 21),Z4935,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 Z1880 37),Z5404,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2648,(R (R (R Z6252 u25 25) u75 75) u89 89),Z2648,Z2648⟩⟩,⟨⟨Z377,Z3829,Z7472,Z377⟩,⟨Z1378,Z5035,Z1378,Z1378⟩,⟨Z2130,Z5616,Z2130,Z2130⟩,⟨Z2988,(R (R Z6506 u25 25) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z634,Z4157,Z7740,Z634⟩,⟨(R u96 Z1560 96),Z5160,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),Z5773,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3132,(R (R Z6782 u25 25) u89 89),Z3132,Z3132⟩⟩,⟨⟨Z894,Z4705,Z894,Z894⟩,⟨Z1750,Z5293,Z1750,Z1750⟩,⟨(R u112 Z2428 112),Z5992,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3380,Z6992,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3437,Z7073,(R u1 Z41 1)⟩,⟨Z968,Z4774,Z968,Z968⟩,⟨Z1800,Z5337,Z1800,Z1800⟩,⟨(R u112 Z2472 112),Z6050,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z263,Z3666,(R (R (R Z7347 u25 25) u75 75) u89 89),Z263⟩,⟨(R u55 Z1167 55),Z4960,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u37 Z1988 37),Z5507,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u118 Z2774 118),(R (R Z6308 u25 25) u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u74 Z491 74),Z3869,Z7524,(R u74 Z491 74)⟩,⟨(R u32 Z1431 32),Z5065,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2170,Z5679,Z2170,Z2170⟩,⟨Z3030,Z6574,Z3030,Z3030⟩⟩,⟨⟨Z679,Z4296,Z679,Z679⟩,⟨(R u96 Z1606 96),Z5198,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2328,Z5832,Z2328,Z2328⟩,⟨Z3211,Z6839,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,Z7098,(R u65 Z126 65)⟩,⟨Z1005,Z4882,Z1005,Z1005⟩,⟨Z1834,Z5358,Z1834,Z1834⟩,⟨(R u113 Z2506 113),Z6100,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z308,Z3756,Z7405,Z308⟩,⟨(R u32 Z1219 32),Z4985,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),Z5548,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6363,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u74 Z509 74),Z3977,(R (R Z7586 u25 25) u89 89),(R u74 Z509 74)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5083,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2208,Z5707,Z2208,Z2208⟩,⟨Z3051,Z6672,Z3051,Z3051⟩⟩,⟨⟨Z737,Z4481,Z737,Z737⟩,⟨(R u96 Z1645 96),Z5247,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2352 48),Z5863,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6931 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z172,Z3564,Z7136,Z172⟩,⟨Z1036,Z4923,Z1036,Z1036⟩,⟨Z1859,Z5378,Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z6144,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3797,(R (R Z7442 u25 25) u89 89),(R Z347 u69 69)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5015,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2083,Z5583,Z2083,Z2083⟩,⟨Z2959,Z6416,Z2959,Z2959⟩⟩,⟨⟨(R u74 Z605 74),Z4085,(R (R Z7712 u25 25) u89 89),(R u74 Z605 74)⟩,⟨(R u32 Z1532 32),Z5139,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2242,Z5745,Z2242,Z2242⟩,⟨Z3101,(R (R Z6737 u25 25) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z777,Z4617,Z777,Z777⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5270,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2390 112),Z5951,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3328,Z6956,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z191,Z3637,(R Z7304 u75 75),Z191⟩,⟨(R Z1121 u54 54),Z4939,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),Z5411,(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨Z2659,(R Z6268 u75 75),Z2659,Z2659⟩⟩,⟨⟨Z382,Z3842,Z7487,Z382⟩,⟨Z1395,Z5044,Z1395,Z1395⟩,⟨Z2135,Z5644,Z2135,Z2135⟩,⟨Z2995,(R (R Z6512 u25 25) u89 89),Z2995,Z2995⟩⟩,⟨⟨(R Z643 u9 9),Z4205,Z7822,(R Z643 u9 9)⟩,⟨(R u32 Z1574 32),Z5178,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2281 112),Z5781,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3147,Z6787,Z3147,Z3147⟩⟩,⟨⟨(R Z908 u50 50),Z4725,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1756,Z5305,Z1756,Z1756⟩,⟨(R u112 Z2432 112),Z6006,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3388,Z6999,Z3388,Z3388⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39341 ok39341)
