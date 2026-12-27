import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s23930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150666011339979096094) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 1157522972178006058) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 9076599816266155704358) (lf 134704470204565) (lf 134704470204565)) (lf 3514795)) (node (node (lf 17043571204107) (lf 9371783759039157452854) (lf 17043571204107) (lf 17043571204107)) (node (lf 7010591510958326464662) (lf 1157560358258262098) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6375989279) (lf 1107993268392362052) (lf 6375989279) (lf 6375989279)) (lf 3227973)) (node (node (lf 10256632915856673923078) (lf 9372026966613175435342) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 466993) (lf 666610817155891214) (lf 466993) (lf 466993)) (lf 15772278959) (lf 3342715)) (node (node (lf 270365) (lf 945844441963970574) (lf 270365) (lf 270365)) (node (lf 112713566560397) (lf 801722104512135188) (lf 112713566560397) (lf 112713566560397)) (lf 113643749955258445950812216) (lf 9297978751853001097240))) (node (node (node (lf 11275534480) (lf 9372080988917983051816) (lf 11275534480) (lf 11275534480)) (node (lf 7583703085) (lf 1157562554597195818) (lf 7583703085) (lf 7583703085)) (node (lf 14430134423) (lf 8707809049979369701414) (lf 14430134423) (lf 14430134423)) (lf 3277079)) (node (node (lf 1187857) (lf 9372080996614564446262) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 639588119879991308) (lf 16711622839) (lf 16711622839)) (node (lf 2105565) (lf 1126035154961088616) (lf 2105565) (lf 2105565)) (lf 3162451)) (node (node (lf 31337759301653) (lf 9372063002007264231514) (lf 31337759301653) (lf 31337759301653)) (node (lf 1459212463857270853) (lf 9002758783581515202574) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 16443662547) (lf 5829873768000938803216)) (node (node (lf 100617059377319) (lf 882794047583322132) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695947) (lf 9076897043945958047764) (lf 1695947) (lf 1695947)) (lf 9372081034555501134042) (lf 7600770212876601507868))) (node (node (node (lf 11476787339) (lf 9371864818334892130348) (lf 11476787339) (lf 11476787339)) (node (lf 102816619602099) (lf 1157562555134066738) (lf 102816619602099) (lf 102816619602099)) (node (lf 1794139) (lf 9076599818465178959914) (lf 1794139) (lf 1794139)) (lf 3309863)) (node (node (lf 1237139) (lf 9372026955618059157562) (lf 1237139) (lf 1237139)) (node (lf 12819325107) (lf 7453232280287582666764) (lf 12819325107) (lf 12819325107)) (lf 7047028777) (lf 3539297)) (node (node (lf 14698143891) (lf 747686058225090572) (lf 14698143891) (lf 14698143891)) (node (lf 1646665) (lf 909805197034340366) (lf 1646665) (lf 1646665)) (lf 139104664576181) (lf 7527091316375616405520)) (node (node (lf 1342097980676988938) (lf 1157536164975558678) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 14027448465) (lf 7453286328980669349910) (lf 14027448465) (lf 14027448465)) (lf 9445872513900345000124) (lf 9371846795140289593372))) (node (node (node (lf 95117487743115) (lf 9371765743541136310324) (lf 95117487743115) (lf 95117487743115)) (node (lf 12148170901) (lf 141300801011786) (lf 12148170901) (lf 12148170901)) (node (lf 6241820701) (lf 1125993373519118378) (lf 6241820701) (lf 6241820701)) (lf 3326259)) (node (node (lf 99516339658901) (lf 9371900864724097204300) (lf 99516339658901) (lf 99516339658901)) (node (lf 16980091061) (lf 9224254819355742208012) (lf 16980091061) (lf 16980091061)) (lf 68727060930605) (lf 3211639)) (node (node (lf 14832345229) (lf 1157554856002420748) (lf 14832345229) (lf 14832345229)) (node (lf 129206509478091) (lf 7748380189865518874644) (lf 129206509478091) (lf 129206509478091)) (lf 7986667575) (lf 6715317487938654404632)) (node (node (lf 33538124898317) (lf 909818394999078950) (lf 33538124898317) (lf 33538124898317)) (node (lf 1089990970819895442) (lf 1125982378402840598) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 2105599) (lf 7822230222052832739358)))) (node (node (node (node (lf 1204363) (lf 9371765736944066543656) (lf 1204363) (lf 1204363)) (node (lf 11879702695) (lf 1157536166317735978) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834291348) (lf 882796793409601574) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244301)) (node (node (lf 43433863553039) (lf 9371864823832450269238) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076653869361651826838) (lf 134148204068897) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967038159) (lf 1098989367538286666) (lf 14967038159) (lf 14967038159)) (lf 3375433)) (node (node (lf 100615582834835) (lf 9372026969911710318676) (lf 100615582834835) (lf 100615582834835)) (node (lf 2105535) (lf 6272568603073497448462) (lf 2105535) (lf 2105535)) (lf 139654084542638) (lf 3506557)) (node (node (lf 1319069) (lf 1098966829294845966) (lf 1319069) (lf 1319069)) (node (lf 130305886822541) (lf 9224173758960495902740) (lf 130305886822541) (lf 130305886822541)) (lf 1153058410315055288) (lf 9150503878454858579992))) (node (node (node (lf 1138699) (lf 7896026213243641315372) (lf 1138699) (lf 1138699)) (node (lf 11879702701) (lf 945853789087875122) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061571222) (lf 1062940778773151782) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3473689)) (node (node (lf 10035389081661512728588) (lf 8043699252721969889338) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12416524441) (lf 6272559594774731063308) (lf 12416524441) (lf 12416524441)) (lf 2105553) (lf 3293523)) (node (node (lf 10268893333) (lf 9372081028500401651824) (lf 10268893333) (lf 10268893333)) (node (lf 1459212463857246212) (lf 765690008958222350) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 16577880243) (lf 9371648630159615164432)) (node (node (lf 1384489) (lf 1157540562887917588) (lf 1384489) (lf 1384489)) (node (lf 14966972559) (lf 7748380190965030502422) (lf 14966972559) (lf 14966972559)) (lf 9372076526007534436538) (lf 9371720694350722990108))) (node (node (node (lf 13624500363) (lf 8855419034664868462636) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177462849682) (lf 107762944901188) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12765696389844770185290) (lf 9002893906963499352106) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3522857)) (node (node (lf 1728659) (lf 7896125307828606435400) (lf 1728659) (lf 1728659)) (node (lf 16845856939) (lf 9002758782482003574796) (lf 16845856939) (lf 16845856939)) (lf 1941739) (lf 3285391)) (node (node (lf 837756402579685514) (lf 801729253753634828) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 14027399365) (lf 8707809036785230168078) (lf 14027399365) (lf 14027399365)) (lf 1117027414004367540) (lf 7896044212248988041232)) (node (node (lf 96218878664843) (lf 82472029978646) (lf 96218878664843) (lf 96218878664843)) (node (lf 1728595) (lf 9224173760060007530518) (lf 1728595) (lf 1728595)) (lf 14093889002893577470014) (lf 9371864809538799108124))) (node (node (node (lf 112711552835723) (lf 8855392017465150701620) (lf 112711552835723) (lf 112711552835723)) (node (lf 1499191) (lf 1157559258209747018) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 882803390479368242) (lf 16980353243) (lf 16980353243)) (lf 3359035)) (node (node (lf 810733705035423890) (lf 8855419052257054507084) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8523341883) (lf 8707809035685718540300) (lf 8523341883) (lf 8523341883)) (lf 1639378441600868396) (lf 3309943)) (node (node (lf 52228882882575) (lf 1157560353560641548) (lf 52228882882575) (lf 52228882882575)) (node (lf 1053962173263995018) (lf 9076545763175022510100) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 135805995245751) (lf 7526983234382605828120)) (node (node (lf 90673421238059478307651596) (lf 91266444738593) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 64327135158341) (lf 7748398214159633039398) (lf 64327135158341) (lf 64327135158341)) (lf 3162371) (lf 9150404802561591132190)))) (node (node (node (node (lf 4630683653) (lf 9371846801737359360040) (lf 4630683653) (lf 4630683653)) (node (lf 11745452175) (lf 141298653528106) (lf 11745452175) (lf 11745452175)) (node (lf 65426915254295) (lf 9224254833649393369126) (lf 65426915254295) (lf 65426915254295)) (lf 3408145)) (node (node (lf 81605370723237347941498886) (lf 8855401025763917086774) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8120639543) (lf 141304022384744) (lf 8120639543) (lf 8120639543)) (node (lf 778329) (lf 1098993765584797778) (lf 778329) (lf 778329)) (lf 3490121)) (node (node (lf 118209782161559) (lf 9372026971011221946454) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515681) (lf 9224047654872394416142) (lf 1515681) (lf 1515681)) (lf 62129722695729) (lf 3441023)) (node (node (lf 12081004712) (lf 1157562552718147598) (lf 12081004712) (lf 12081004712)) (node (lf 8707854109071898132620) (lf 909808495569223700) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69827377979451) (lf 9371909843336049639448))) (node (node (node (lf 2885804043) (lf 9150485875051465343020) (lf 2885804043) (lf 2885804043)) (node (lf 11879653521) (lf 141299190399026) (lf 11879653521) (lf 11879653521)) (node (lf 8120901705) (lf 9003074048749571244070) (lf 8120901705) (lf 8120901705)) (lf 3440925)) (node (node (lf 9731956877) (lf 8043708259921224646714) (lf 9731956877) (lf 9731956877)) (node (lf 34638576115755) (lf 9002677717688710758412) (lf 34638576115755) (lf 34638576115755)) (lf 1982698) (lf 3424599)) (node (node (lf 12550660253) (lf 141301337702433) (lf 12550660253) (lf 12550660253)) (node (lf 13691846853) (lf 7231925395697705566222) (lf 13691846853) (lf 13691846853)) (lf 2007157) (lf 7895918111459421437968)) (node (node (lf 12416524455) (lf 1157560354097512468) (lf 12416524455) (lf 12416524455)) (node (lf 7583965261) (lf 9076545764274534137878) (lf 7583965261) (lf 7583965261)) (lf 68727329366109) (lf 9297969746852769595420))) (node (node (node (lf 24740957921293) (lf 9372026947921477763116) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579221) (lf 1098986072023400516) (lf 31339638579221) (lf 31339638579221)) (node (lf 16846135515) (lf 9002920928561263624234) (lf 16846135515) (lf 16846135515)) (lf 3260715)) (node (node (lf 46731190542357) (lf 9298140907827865796680) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074909) (lf 765688909446594572) (lf 4094074909) (lf 4094074909)) (lf 2056427) (lf 3482023)) (node (node (lf 981886983818330250) (lf 1157536164304470028) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 1777865) (lf 1125977980356329486) (lf 1777865) (lf 1777865)) (lf 8523817079) (lf 9150503874056812068880)) (node (node (lf 129204227498123) (lf 1107974029086474262) (lf 129204227498123) (lf 129204227498123)) (node (lf 185823505580115) (lf 9224254824853300346902) (lf 185823505580115) (lf 185823505580115)) (lf 17114816759) (lf 9371927859933582409756))) (node (node (node (lf 112711552966797) (lf 9150566944242804670516) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258007) (lf 1157562556744679498) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832803997) (lf 9076707909254282559538) (lf 14832803997) (lf 14832803997)) (lf 3408193)) (node (node (lf 1237015) (lf 9150666036628746534988) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 1107962482066784268) (lf 8523341855) (lf 8523341855)) (lf 132507057627309) (lf 3449251)) (node (node (lf 10551960982613844549654) (lf 1157507577135939598) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 59928551710789) (lf 7453250299084138692628) (lf 59928551710789) (lf 59928551710789)) (lf 1144050661371592886) (lf 7527028270378879615000)) (node (node (lf 12684992683) (lf 1157554857747251238) (lf 12684992683) (lf 12684992683)) (node (lf 64327135043605) (lf 9076563787469136674854) (lf 64327135043605) (lf 64327135043605)) (lf 3285391) (lf 9371846796239801221150)))) (node (node (node (node (lf 11342651537) (lf 9298140890235679752232) (lf 11342651537) (lf 11342651537)) (node (lf 3288719377) (lf 1157559256062263338) (lf 3288719377) (lf 3288719377)) (node (lf 14564384979) (lf 9002920926362240368678) (lf 14564384979) (lf 14564384979)) (lf 3522833)) (node (node (lf 927828394321764490) (lf 9371927874227233570870) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639513) (lf 1157560360539963508) (lf 8120639513) (lf 8120639513)) (node (lf 106390194915959185433296928) (lf 9224471030620763357266) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3244363)) (node (node (lf 819742003801809042) (lf 9150666044325327929434) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 2105505) (lf 7453232281387094294542) (lf 2105505) (lf 2105505)) (lf 111225898279994892218925104) (lf 5829855753602429288464)) (node (node (lf 1474732) (lf 765700457271476244) (lf 1474732) (lf 1474732)) (node (lf 52232104534031) (lf 1062930883168501780) (lf 52232104534031) (lf 52232104534031)) (lf 1702429936633724986) (lf 9372080980121890029592))) (node (node (node (lf 1155211) (lf 8043699245025388494892) (lf 1155211) (lf 1155211)) (node (lf 32439284441139) (lf 1157559256599134258) (lf 32439284441139) (lf 32439284441139)) (node (lf 16711885015) (lf 9224480013630762303526) (lf 16711885015) (lf 16711885015)) (lf 3359007)) (node (node (lf 10134659219) (lf 9150566947541339553850) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751533025091626) (lf 675616916899020812) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 8121098345) (lf 3408225)) (node (node (lf 12550643851) (lf 725157614727577612) (lf 12550643851) (lf 12550643851)) (node (lf 14362984648) (lf 8707664921597154050062) (lf 14362984648) (lf 14362984648)) (lf 68727329169461) (lf 7600833256674315042832)) (node (node (lf 1400875) (lf 1157516373765963798) (lf 1400875) (lf 1400875)) (node (lf 7583965201) (lf 7453250300183650320406) (lf 7583965201) (lf 7583965201)) (lf 114852675792889672121417788) (lf 9150404801462079504412))) (node (node (node (lf 42334217805837) (lf 7896044228741662457902) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716799950966136882) (lf 1126007669787672644) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9224371956933029675210) (lf 9002956957358282653738) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162419)) (node (node (lf 46732801187861) (lf 9298276015816687157320) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107741) (lf 801717706465624076) (lf 8389107741) (lf 8389107741)) (lf 16846250155) (lf 3277173)) (node (node (lf 10478164998020239958028) (lf 88520082128908) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1486230763086635018) (lf 6272640663966070390804) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 8121147447) (lf 9150666003643397701648)) (node (node (lf 1053944579064422538) (lf 801732003941990438) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 118211795902611) (lf 8707809041183276679190) (lf 118211795902611) (lf 118211795902611)) (lf 1056895) (lf 9372062967922403770396))) (node (node (node (lf 7527046286980976582794) (lf 9372026952319524274228) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 100617327796375) (lf 1157554860700041298) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523604059) (lf 909834883848290372) (lf 8523604059) (lf 8523604059)) (lf 3522881)) (node (node (lf 30238247673863) (lf 9372062994310682837068) (lf 30238247673863) (lf 30238247673863)) (node (lf 12819292319) (lf 6124985643284297842702) (lf 12819292319) (lf 12819292319)) (lf 1135037413930401964) (lf 3219847)) (node (node (lf 14966579351) (lf 882794047180668942) (lf 14966579351) (lf 14966579351)) (node (lf 44535388872717) (lf 9002776801278559600660) (lf 44535388872717) (lf 44535388872717)) (lf 66528440393817) (lf 7527082313574408159256)) (node (node (lf 11879686285) (lf 1157560355305472038) (lf 11879686285) (lf 11879686285)) (node (lf 121510330785989) (lf 7748434242956652068902) (lf 121510330785989) (lf 121510330785989)) (lf 3350935) (lf 7896134291938117009438))))) (node (node (node (node (node (lf 90117) (lf 9372026940224896368670) (lf 90117) (lf 90117)) (node (lf 26941189349391) (lf 882798996258062378) (lf 26941189349391) (lf 26941189349391)) (node (lf 9003002018649834406084) (lf 9224173768856100552742) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3547567)) (node (node (lf 43431850270731) (lf 9371846809433940754486) (lf 43431850270731) (lf 43431850270731)) (node (lf 9076653869361651925158) (lf 1126015366369067090) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967070935) (lf 1126007667170279492) (lf 14967070935) (lf 14967070935)) (lf 3260741)) (node (node (lf 10256777044238889312262) (lf 9298276019115222040654) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 96718788214909369626001440) (lf 9002677718788222386190) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 139654084772046) (lf 3375485)) (node (node (lf 270361) (lf 88520216346638) (lf 270361) (lf 270361)) (node (lf 130306960629963) (lf 8707664924895688933396) (lf 130306960629963) (lf 130306960629963)) (lf 113643749955258445145505848) (lf 9371765728147973521432))) (node (node (node (lf 13423018128) (lf 7527055302971760164908) (lf 13423018128) (lf 13423018128)) (node (lf 3288670225) (lf 882803394304573490) (lf 3288670225) (lf 3288670225)) (node (lf 135804116164759) (lf 9002956955159259398182) (lf 135804116164759) (lf 135804116164759)) (lf 3293463)) (node (node (lf 26939175854093) (lf 8043681238323460374586) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622761) (lf 8707502790911056789516) (lf 12416622761) (lf 12416622761)) (lf 1810593) (lf 3195219)) (node (node (lf 84628054252200188107210772) (lf 9372081016405773746266) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11953868503918762827780) (lf 9076545759876487626766) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 16443662515) (lf 6420169578360718196752)) (node (node (lf 11678318759) (lf 1157532866306408468) (lf 11678318759) (lf 11678318759)) (node (lf 13893197967) (lf 9224470996535902896148) (lf 13893197967) (lf 13893197967)) (lf 9372081034555501134010) (lf 7895918118056491204636))) (node (node (node (lf 13624270987) (lf 9371873825534146887724) (lf 13624270987) (lf 13624270987)) (node (lf 100617462112403) (lf 909834887673495620) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398278219) (lf 9224173771055123808298) (lf 51133398278219) (lf 51133398278219)) (lf 3326247)) (node (node (lf 12013723795) (lf 9298276008120105762874) (lf 12013723795) (lf 12013723795)) (node (lf 12550824107) (lf 7748380185467472363532) (lf 12550824107) (lf 12550824107)) (lf 66528037642313) (lf 3178861)) (node (node (lf 12550660235) (lf 1157516373094875148) (lf 12550660235) (lf 12550660235)) (node (lf 12101532535098593321028) (lf 8707773007988211138574) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 134706483601589) (lf 7600878292670588829712)) (node (node (lf 1342104577746755594) (lf 1157540563022135318) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 14027432137) (lf 801723204023762966) (lf 14027432137) (lf 14027432137)) (lf 9445872510601273245884) (lf 7600977378459460927516))) (node (node (node (lf 112709673787531) (lf 7822257255745224917044) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443154611) (lf 1062960573539254346) (lf 16443154611) (lf 16443154611)) (node (lf 8389369885) (lf 9076861027243566923818) (lf 8389369885) (lf 8389369885)) (lf 3391797)) (node (node (lf 117108525703317) (lf 8855401037858544992332) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228341815) (lf 909804097522712588) (lf 4228341815) (lf 4228341815)) (lf 62129722466349) (lf 3228023)) (node (node (lf 8117414157133615890572) (lf 1098966829160628236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129207314784459) (lf 747678908983590932) (lf 129207314784459) (lf 129207314784459)) (lf 13798732086666477617206) (lf 7526974227183351070744)) (node (node (lf 59927477723179) (lf 1157536166049300518) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089990970954113170) (lf 6567806593440074252326) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 2105597) (lf 7527091324072197799966)))) (node (node (node (node (lf 1196170) (lf 8043618178033072422952) (lf 1196170) (lf 1196170)) (node (lf 96218744414351) (lf 945849391041364010) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 8707745999584586399782) (lf 1761367) (lf 1761367)) (lf 3293453)) (node (node (lf 43432789794827) (lf 7822347328837284118582) (lf 43432789794827) (lf 43432789794827)) (node (lf 9076653868811560468630) (lf 141303619682408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587351) (lf 1107996566927245386) (lf 17114587351) (lf 17114587351)) (lf 3408201)) (node (node (lf 118207768879251) (lf 9372062998708729348180) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548449) (lf 7453160223793056235534) (lf 1548449) (lf 1548449)) (lf 139653681889454) (lf 3359103)) (node (node (lf 1319065) (lf 1157559254183215118) (lf 1319065) (lf 1319065)) (node (lf 130306960629901) (lf 882786897804951572) (lf 130306960629901) (lf 130306960629901)) (lf 1153058410180837560) (lf 9298077831044803428376))) (node (node (node (lf 1006739467) (lf 9371765739143089799212) (lf 1006739467) (lf 1006739467)) (node (lf 11879702697) (lf 1157540564901183538) (lf 11879702697) (lf 11879702697)) (node (lf 5973401685) (lf 1098969576328986662) (lf 5973401685) (lf 5973401685)) (lf 3490073)) (node (node (lf 82209907429036952849072140) (lf 9150503897146556252218) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 7453151215494289850380) (lf 16711622825) (lf 16711622825)) (lf 1712289) (lf 3342675)) (node (node (lf 7969822190145161576596) (lf 9372081032898448162936) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 117111747322053) (lf 8707628892800135020558) (lf 117111747322053) (lf 117111747322053)) (lf 16846315731) (lf 6346391609265000529936)) (node (node (lf 1333096279248805926) (lf 141297177133076) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1695887) (lf 747680008495218710) (lf 1695887) (lf 1695887)) (lf 2072701) (lf 7527055294175667142684))) (node (node (node (lf 1155085) (lf 9298140892434703007788) (lf 1155085) (lf 1155085)) (node (lf 1089973376486105234) (lf 141300398358596) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 138003542139091) (lf 9076680883258471776298) (lf 138003542139091) (lf 138003542139091)) (lf 3162411)) (node (node (lf 14161436819) (lf 9150503904843137646664) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 9076545758776975998988) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16846266603) (lf 3408241)) (node (node (lf 981871590655541386) (lf 882794047046451212) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 14564270277) (lf 9076743918260092289038) (lf 14564270277) (lf 14564270277)) (lf 1135041812513849524) (lf 9150485859658302554128)) (node (node (lf 129204361732267) (lf 141297311350806) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033618231379) (lf 7748515298953851863062) (lf 50033618231379) (lf 50033618231379)) (lf 115457138711704186634616894) (lf 9371900838335818137628))) (node (node (node (lf 95118293082253) (lf 9298113875234985246772) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424767508531) (lf 1107996569813041226) (lf 65424767508531) (lf 65424767508531)) (node (lf 14832853149) (lf 909824988243640370) (lf 14832853149) (lf 14832853149)) (lf 3506491)) (node (node (lf 954848893111279762) (lf 9150566957436944203852) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228309023) (lf 9076743917160580661260) (lf 4228309023) (lf 4228309023)) (lf 1639371844329504812) (lf 3342711)) (node (node (lf 52231030431767) (lf 1125988426924900364) (lf 52231030431767) (lf 52231030431767)) (node (lf 1053962173398212746) (lf 9224119715764967358484) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 140204310192311) (lf 7600770210677578252312)) (node (node (lf 11068532865973856059404) (lf 91270270484518) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 46734814781461) (lf 765703203097755686) (lf 46734814781461) (lf 46734814781461)) (lf 3187075) (lf 9297978755151535980574)))) (node (node (node (node (lf 1543626759) (lf 9150503887250951602216) (lf 1543626759) (lf 1543626759)) (node (lf 12819226791) (lf 1062942981353209898) (lf 12819226791) (lf 12819226791)) (node (lf 65427317907539) (lf 7748542329347709157414) (lf 65427317907539) (lf 65427317907539)) (lf 3440913)) (node (node (lf 113810124972175) (lf 9298122883533751631926) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639541) (lf 1157559260491448428) (lf 8120639541) (lf 8120639541)) (node (lf 761937) (lf 1108000964973756498) (lf 761937) (lf 761937)) (lf 3539273)) (node (node (lf 100615985488019) (lf 9298276023513268551766) (lf 100615985488019) (lf 100615985488019)) (node (lf 2105529) (lf 6272640660667535507470) (lf 2105529) (lf 2105529)) (lf 62129722499121) (lf 3473791)) (node (node (lf 12081004712) (lf 1157507577538592788) (lf 12081004712) (lf 12081004712)) (node (lf 8707854109071898083468) (lf 9002920916466635718676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 68727731871803) (lf 9150666008041444212760))) (node (node (node (lf 5033287691) (lf 9371846803936382615596) (lf 5033287691) (lf 5033287691)) (node (lf 16174686377) (lf 1062947379399721010) (lf 16174686377) (lf 16174686377)) (node (lf 8120901657) (lf 9076861025044543668262) (lf 8120901657) (lf 8120901657)) (lf 3473693)) (node (node (lf 11879456911) (lf 9298086856935755857978) (lf 11879456911) (lf 11879456911)) (node (lf 67624193450035) (lf 9076464693983683182604) (lf 67624193450035) (lf 67624193450035)) (lf 974953) (lf 3359067)) (node (node (lf 14698143901) (lf 17247830049) (lf 14698143901) (lf 14698143901)) (node (lf 14228717765) (lf 7453286324582622838798) (lf 14228717765) (lf 14228717765)) (lf 68727597867093) (lf 9371657637358869921808)) (node (node (lf 1384615) (lf 1125988427461771284) (lf 1384615) (lf 1384615)) (node (lf 5436448785) (lf 9224119716864478986262) (lf 5436448785) (lf 5436448785)) (lf 68727329366077) (lf 9371756723147742019612))) (node (node (node (lf 42333143965709) (lf 9372062976718496792620) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864371) (lf 1157559257807093828) (lf 64325255864371) (lf 64325255864371)) (node (lf 14698569931) (lf 9076707904856236048426) (lf 14698569931) (lf 14698569931)) (lf 3309867)) (node (node (lf 29138736029701) (lf 9371927884122838220872) (lf 29138736029701) (lf 29138736029701)) (node (lf 8389107765) (lf 8707628891700623392780) (lf 8389107765) (lf 8389107765)) (lf 1925323) (lf 3506545)) (node (node (lf 981886983952547978) (lf 945844441829752844) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 1663051) (lf 6124994653782087483412) (lf 1663051) (lf 1663051)) (lf 69827109511255) (lf 9371864802941729341456)) (node (node (lf 837765199746654346) (lf 1157560354231730198) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 185823505596499) (lf 909809595080851478) (lf 185823505596499) (lf 185823505596499)) (lf 17114816735) (lf 9150666010240467468316))) (node (node (node (lf 774704907479523466) (lf 9298140896832749518900) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 65424633159703) (lf 115459526295634) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353229) (lf 945853785262669874) (lf 16980353229) (lf 16980353229)) (lf 3440961)) (node (node (lf 17044108140551) (lf 9298239989218691383372) (lf 17044108140551) (lf 17044108140551)) (node (lf 12819325111) (lf 1125976880844701708) (lf 12819325111) (lf 12819325111)) (lf 1135039063399416012) (lf 3473785)) (node (node (lf 10551960982613844549646) (lf 747686058359308302) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 42336231399437) (lf 7748398204264028389396) (lf 42336231399437) (lf 42336231399437)) (lf 1144050111280234678) (lf 6641602569237720039448)) (node (node (lf 11611234445) (lf 1098969579348983846) (lf 11611234445) (lf 11611234445)) (node (lf 102762974726248130400632852) (lf 9224137740059081523238) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293443) (lf 7600977379558972555294)))) (node (node (node (node (lf 13490135185) (lf 9371927866530652176424) (lf 13490135185) (lf 13490135185)) (node (lf 7583703087) (lf 1107978977626996778) (lf 7583703087) (lf 7583703087)) (node (lf 16577667287) (lf 9076707902657212792870) (lf 16577667287) (lf 16577667287)) (lf 3326229)) (node (node (lf 927837190414786698) (lf 9150666024534118629430) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416639157) (lf 1157562559563251828) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 1108015258624950376) (lf 1827037) (lf 1827037)) (lf 3260747)) (node (node (lf 963857191877664914) (lf 9298239996915272777818) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9445588753034933305504) (lf 7748380186566983991310) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1153054011597390000) (lf 7526956208386795044880)) (node (node (lf 1368103) (lf 1157518572655034388) (lf 1368103) (lf 1368103)) (node (lf 14027448523) (lf 1098959680724336660) (lf 14027448523) (lf 14027448523)) (lf 139105067032763) (lf 6346391615862070296604))) (node (node (node (lf 11476770955) (lf 8855355984270085161004) (lf 11476770955) (lf 11476770955)) (node (lf 168228903354419) (lf 1107983375673507890) (lf 168228903354419) (lf 168228903354419)) (node (lf 14564368585) (lf 7231925411090868355114) (lf 14564368585) (lf 14564368585)) (lf 3408159)) (node (node (lf 1220755) (lf 9298140900131284402234) (lf 1220755) (lf 1220755)) (node (lf 12685107379) (lf 6272640659568023879692) (lf 12685107379) (lf 12685107379)) (lf 7584161865) (lf 3473761)) (node (node (lf 14698127499) (lf 1157503178955145228) (lf 14698127499) (lf 14698127499)) (node (lf 1687752) (lf 9076599803072016171022) (lf 1687752) (lf 1687752)) (lf 1675407239156768852) (lf 9371720687753653223440)) (node (node (lf 32438747504683) (lf 1157518572789252118) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448525) (lf 765694407004733462) (lf 14027448525) (lf 14027448525)) (lf 114852675792886373586534460) (lf 9371765730346996776988))) (node (node (node (lf 81000834017446539126980612) (lf 9150666020136072118318) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11363716799950966136852) (lf 1157562556342026308) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6241869909) (lf 9076743933653255077930) (lf 6241869909) (lf 6241869909)) (lf 3227955)) (node (node (lf 10182981059645284720644) (lf 9372081006510169096264) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685107381) (lf 8707664920497642422284) (lf 12685107381) (lf 12685107381)) (lf 15772246187) (lf 3309941)) (node (node (lf 85837127663781805736230924) (lf 76974471839756) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1486237360156401674) (lf 6567788569145960087572) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 66528440148023) (lf 9372026932528314974224)) (node (node (lf 1417261) (lf 1157522971909570598) (lf 1417261) (lf 1417261)) (node (lf 133605361361107) (lf 1062931982680129558) (lf 133605361361107) (lf 133605361361107)) (lf 1056893) (lf 9372080982320913285148))) (node (node (node (lf 918828892453707914) (lf 9372080995515052818484) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135801968418983) (lf 1098993768604794962) (lf 135801968418983) (lf 135801968418983)) (node (lf 6376087583) (lf 945863680867319876) (lf 6376087583) (lf 6376087583)) (lf 3547567)) (node (node (lf 47832447000599) (lf 9372081008709192351820) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325175) (lf 6272559595874242691086) (lf 17114325175) (lf 17114325175)) (lf 1135039063399170220) (lf 3244411)) (node (node (lf 8191210140627843072142) (lf 1157532865903755278) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 51132458639373) (lf 9076563777573532024852) (lf 51132458639373) (lf 51132458639373)) (lf 66528440393785) (lf 7527091320773662916632)) (node (node (lf 12684992653) (lf 1125991177113255974) (lf 12684992653) (lf 12684992653)) (node (lf 134704470319301) (lf 801732000116785190) (lf 134704470319301) (lf 134704470319301)) (lf 3416479) (lf 9371900839435329765406))))) (node (node (node (node (node (lf 90119) (lf 9372062969021915398174) (lf 90119) (lf 90119)) (node (lf 25841409253391) (lf 1157532867782803498) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117540287063797563540) (lf 7453367402570055188518) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3383707)) (node (node (lf 25840603766799) (lf 7896125297933001785398) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653869361651925142) (lf 1157562557281550418) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967070927) (lf 945866979402203210) (lf 14967070927) (lf 14967070927)) (lf 3293509)) (node (node (lf 10256777044239291965446) (lf 9371909876321398472788) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564857) (lf 9076464695083194810382) (lf 1564857) (lf 1564857)) (lf 139654084772014) (lf 3391869)) (node (node (lf 270353) (lf 141296774479886) (lf 270353) (lf 270353)) (node (lf 130305886871693) (lf 9002812830075578630164) (lf 130305886871693) (lf 130305886871693)) (lf 113643749955257345633878072) (lf 7822338305145354944536))) (node (node (node (lf 13423149200) (lf 7822230229749414133804) (lf 13423149200) (lf 13423149200)) (node (lf 7583703081) (lf 909824992068845618) (lf 7583703081) (lf 7583703081)) (node (lf 16577716439) (lf 9076743931454231822374) (lf 16577716439) (lf 16577716439)) (lf 3408153)) (node (node (lf 44531361898509) (lf 9298059835337991585850) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416622745) (lf 9002650696090946486284) (lf 12416622745) (lf 12416622745)) (lf 2105561) (lf 3227987)) (node (node (lf 10330573028833030774806) (lf 9298276037806919712880) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1459208065542299652) (lf 9224119712466432475150) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 16846348531) (lf 6715317483540607893520)) (node (node (lf 12215189671) (lf 909815645347594260) (lf 12215189671) (lf 12215189671)) (node (lf 13893197967) (lf 6272640665065582018582) (lf 13893197967) (lf 13893197967)) (lf 9372081034554964132026) (lf 9371657643955939688476))) (node (node (node (lf 1400971) (lf 9371900847131911159852) (lf 1400971) (lf 1400971)) (node (lf 133603213631667) (lf 945863684692525124) (lf 133603213631667) (lf 133603213631667)) (node (lf 52232909905995) (lf 7748515309948968140842) (lf 52232909905995) (lf 52232909905995)) (lf 3424553)) (node (node (lf 14161207443) (lf 9372062984415078187066) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 747674510937079820) (lf 138001260109995) (lf 138001260109995)) (lf 66528037642281) (lf 3244397)) (node (node (lf 14698143883) (lf 765700456734605324) (lf 14698143883) (lf 14698143883)) (node (lf 1477237858288402505) (lf 9076707889463073259534) (lf 1477237858288402505) (lf 1477237858288402505)) (lf 1135043461982863572) (lf 9371765723749927010320)) (node (node (lf 1342104577880973322) (lf 82470351675414) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 16174948553) (lf 8707664925995200561174) (lf 16174948553) (lf 16174948553)) (lf 2089087) (lf 7822338307344378200092))) (node (node (node (lf 95118293049483) (lf 7822338320538517733428) (lf 95118293049483) (lf 95118293049483)) (node (lf 16443154581) (lf 1157554860163170378) (lf 16443154581) (lf 16443154581)) (node (lf 14832853205) (lf 9224471008630530801706) (lf 14832853205) (lf 14832853205)) (lf 3424565)) (node (node (lf 117110136316053) (lf 9150548943038434689100) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228341807) (lf 8707773006888699510796) (lf 4228341807) (lf 4228341807)) (lf 68726792233005) (lf 3252619)) (node (node (lf 1302559) (lf 1157559254048997388) (lf 1302559) (lf 1302559)) (node (lf 981897982156300426) (lf 8707610881700160389140) (lf 981897982156300426) (lf 981897982156300426)) (lf 140204310421719) (lf 7895909108658213191704)) (node (node (lf 59926403964941) (lf 945847192018108454) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 7231889380094826070054) (lf 1744981) (lf 1744981)) (lf 2105593) (lf 7600878300367170224158)))) (node (node (node (node (lf 1409392645) (lf 9297996775047603634216) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 1157540564364312618) (lf 11745452199) (lf 11745452199)) (node (lf 65426915254355) (lf 9002893904764476096550) (lf 65426915254355) (lf 65426915254355)) (lf 3211535)) (node (node (lf 43433863536647) (lf 8043735279319965663286) (lf 43433863536647) (lf 43433863536647)) (node (lf 3825655861) (lf 135250735710312) (lf 3825655861) (lf 3825655861)) (node (lf 14967038111) (lf 1126010965705162826) (lf 14967038111) (lf 14967038111)) (lf 3424585)) (node (node (lf 100615985504407) (lf 9372081013107238862932) (lf 100615985504407) (lf 100615985504407)) (node (lf 2105533) (lf 675618016410648590) (lf 2105533) (lf 2105533)) (lf 1974385) (lf 3383707)) (node (node (lf 1319057) (lf 1107974028549603342) (lf 1319057) (lf 1319057)) (node (lf 8707854109071898132676) (lf 9002893894868871446548) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056315) (lf 9371864807339775852568))) (node (node (node (lf 2885787659) (lf 7527109346167288709164) (lf 2885787659) (lf 2885787659)) (node (lf 11879702673) (lf 97863514603553) (lf 11879702673) (lf 11879702673)) (node (lf 8120901719) (lf 1107976775717945382) (lf 8120901719) (lf 8120901719)) (lf 3375389)) (node (node (lf 10035389090458612408334) (lf 9298077849736501100602) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1531963) (lf 666609717644263436) (lf 1531963) (lf 1531963)) (lf 9445732885817342951584) (lf 3391829)) (node (node (lf 10671595667) (lf 88520216551438) (lf 10671595667) (lf 10671595667)) (node (lf 116561924391109) (lf 9076563774274997141518) (lf 116561924391109) (lf 116561924391109)) (lf 16846315699) (lf 6715326490739862650896)) (node (node (lf 1333122668064800809) (lf 1157554856539291668) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 5436465229) (lf 8707610882799672016918) (lf 5436465229) (lf 5436465229)) (lf 68727732084845) (lf 7600842270470639566876))) (node (node (node (lf 15944059559941) (lf 9371927868729675431980) (lf 15944059559941) (lf 15944059559941)) (node (lf 1089973376620322962) (lf 1062957275004371012) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14832853203) (lf 909820590197129258) (lf 14832853203) (lf 14832853203)) (lf 3195179)) (node (node (lf 1220629) (lf 9371864833728054919240) (lf 1220629) (lf 1220629)) (node (lf 4094124085) (lf 9224119711366920847372) (lf 4094124085) (lf 4094124085)) (lf 15906726091) (lf 3441009)) (node (node (lf 981886983952629906) (lf 1157532865769537548) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 1646789) (lf 1098956382189453326) (lf 1646789) (lf 1646789)) (lf 1135043461982617780) (lf 7600977371862391160848)) (node (node (lf 102815948431499) (lf 1157554856673509398) (lf 102815948431499) (lf 102815948431499)) (node (lf 1522266157846528083) (lf 882787997316579350) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 14093889002893577273406) (lf 9371909845535072895004))) (node (node (node (lf 112710479126669) (lf 9371900851529957670964) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239992635415) (lf 1157560357721391178) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804045) (lf 8707773027779420438578) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 954862087250813074) (lf 9298140910026889052236) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8523341879) (lf 1062926485121990668) (lf 8523341879) (lf 8523341879)) (lf 1639378441399271468) (lf 3408249)) (node (node (lf 10551816850933027094542) (lf 1157562552583929868) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1679437) (lf 6567806583544469602324) (lf 1679437) (lf 1679437)) (lf 1144050661371822294) (lf 9297870665461944008728)) (node (node (lf 11068532865974057410572) (lf 91268123000870) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 64327135158293) (lf 8707628905994274553894) (lf 64327135158293) (lf 64327135158293)) (lf 3227907) (lf 7896044219945569435678)))) (node (node (node (node (lf 2617368583) (lf 9371864816135868874792) (lf 2617368583) (lf 2617368583)) (node (lf 11745419407) (lf 1157554858015686698) (lf 11745419407) (lf 11745419407)) (node (lf 65426781003799) (lf 909818391173873702) (lf 65426781003799) (lf 65426781003799)) (lf 3457297)) (node (node (lf 113811198713999) (lf 9371909859828724056118) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825541145) (lf 1157560360003092588) (lf 3825541145) (lf 3825541145)) (node (lf 729169) (lf 1126015363751673938) (lf 729169) (lf 729169)) (lf 3162443)) (node (node (lf 118208171532435) (lf 9372062999808240975958) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450145) (lf 6567788565847425204238) (lf 1450145) (lf 1450145)) (lf 13577380161132188794928) (lf 3506559)) (node (node (lf 1409192) (lf 747686058761961492) (lf 1409192) (lf 1409192)) (node (lf 1695823) (lf 9076707892761608142868) (lf 1695823) (lf 1695823)) (lf 69827243499579) (lf 9372026936926361485336))) (node (node (node (lf 5033517067) (lf 7600977387255553949740) (lf 5033517067) (lf 5033517067)) (node (lf 16174686353) (lf 1157554858552557618) (lf 16174686353) (lf 16174686353)) (node (lf 14564384981) (lf 9076897053841562697766) (lf 14564384981) (lf 14564384981)) (lf 3490077)) (node (node (lf 14026940559) (lf 9371873833230728282170) (lf 14026940559) (lf 14026940559)) (node (lf 67623924949035) (lf 9224038646573628030988) (lf 67623924949035) (lf 67623924949035)) (lf 860199) (lf 3391835)) (node (node (lf 12550643859) (lf 141303753916449) (lf 12550643859) (lf 12550643859)) (node (lf 14228750533) (lf 7748434229762512535566) (lf 14228750533) (lf 14228750533)) (lf 68727597867061) (lf 6420241635954756255760)) (node (node (lf 1450153) (lf 1157562553120800788) (lf 1450153) (lf 1450153)) (node (lf 7583965257) (lf 6567806584643981230102) (lf 7583965257) (lf 7583965257)) (lf 114852675792889672658419772) (lf 7527091322972686172188))) (node (node (node (lf 42334217707533) (lf 9372080991117006307372) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538661834773) (lf 1107993271278157892) (lf 33538661834773) (lf 33538661834773)) (node (lf 16846119123) (lf 945849387216158762) (lf 16846119123) (lf 16846119123)) (lf 3326251)) (node (node (lf 46730922074117) (lf 9150666034429723279432) (lf 46730922074117) (lf 46730922074117)) (node (lf 4094009373) (lf 9076563773175485513740) (lf 4094009373) (lf 4094009373)) (lf 1925291) (lf 3539313)) (node (node (lf 1286173) (lf 1157540562351046668) (lf 1286173) (lf 1286173)) (node (lf 50033081294923) (lf 6567716511551922028564) (lf 50033081294923) (lf 50033081294923)) (lf 69827109511223) (lf 9371900831738748370960)) (node (node (lf 1053937981860438154) (lf 1157562553255018518) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120410953392339) (lf 9002920917566147346454) (lf 120410953392339) (lf 120410953392339)) (lf 9445881521099733975230) (lf 9298239962830412316700))) (node (node (node (lf 918820095555379338) (lf 9371927873127721943092) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93696104730989123407757334) (lf 141301337882706) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376087639) (lf 1098976173398753330) (lf 6376087639) (lf 6376087639)) (lf 3473729)) (node (node (lf 30238650343447) (lf 9372026965513663807564) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325103) (lf 9224470992137856385036) (lf 12819325103) (lf 12819325103)) (lf 1135039063399415980) (lf 3506553)) (node (node (lf 86441664369572614550765582) (lf 765700456868823054) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 59929625469003) (lf 765693307493105684) (lf 59929625469003) (lf 59929625469003)) (lf 2039929) (lf 7527046284777389129752)) (node (node (lf 15906218155) (lf 1157559255793827878) (lf 15906218155) (lf 15906218155)) (node (lf 102762974726248130400518164) (lf 7231925408891845099558) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3318163) (lf 8855355976573503766558)))) (node (node (node (node (lf 13490266257) (lf 9150666016837537234984) (lf 13490266257) (lf 13490266257)) (node (lf 3288703017) (lf 1157560355573907498) (lf 3288703017) (lf 3288703017)) (node (lf 14967038163) (lf 9224281855247157641254) (lf 14967038163) (lf 14967038163)) (lf 3162391)) (node (node (lf 927837191354318991) (lf 9372026953419035902006) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639145) (lf 1157562559697469558) (lf 12416639145) (lf 12416639145)) (node (lf 2105567) (lf 1126029657402867816) (lf 2105567) (lf 2105567)) (lf 3293515)) (node (node (lf 963870386017198226) (lf 9372026973210245202010) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1613893) (lf 747675610448707598) (lf 1613893) (lf 1613893)) (lf 16577896691) (lf 7895891089861657165840)) (node (node (lf 30239724199943) (lf 801729254290505748) (lf 30239724199943) (lf 30239724199943)) (node (lf 1712335) (lf 1107966880113295380) (lf 1712335) (lf 1712335)) (lf 138005018534075) (lf 6715326497336932417564))) (node (node (node (lf 13624254603) (lf 9150503889449974857772) (lf 13624254603) (lf 13624254603)) (node (lf 168229171789875) (lf 1157560356110778418) (lf 168229171789875) (lf 168229171789875)) (node (lf 16711885013) (lf 7453286339975785627690) (lf 16711885013) (lf 16711885013)) (lf 3490079)) (node (node (lf 12013707411) (lf 9150666026733141884986) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393267) (lf 6567788564747913576460) (lf 138001394393267) (lf 138001394393267)) (lf 8121032777) (lf 3490145)) (node (node (lf 14698373277) (lf 725160913262510092) (lf 14698373277) (lf 14698373277)) (node (lf 1753288) (lf 9224173755661961019406) (lf 1753288) (lf 1753288)) (lf 1675405039931916340) (lf 7527055287578597376016)) (node (node (lf 32438747488267) (lf 1157522970835828758) (lf 32438747488267) (lf 32438747488267)) (node (lf 14027448521) (lf 9224137731262988501014) (lf 14027448521) (lf 14027448521)) (lf 139105067245805) (lf 7527109337371195686940))) (node (node (node (lf 81000834017453136398098442) (lf 9372026949020989390894) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416622771) (lf 945866983227408458) (lf 12416622771) (lf 12416622771)) (node (lf 8389369947) (lf 1098971775352242218) (lf 8389369947) (lf 8389369947)) (lf 3277107)) (node (node (lf 117108257235091) (lf 9150539935839179931724) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685107373) (lf 882782499758440460) (lf 12685107373) (lf 12685107373)) (lf 1941613) (lf 3342709)) (node (node (lf 10537312397) (lf 141296640262156) (lf 10537312397) (lf 10537312397)) (node (lf 1486237360290619402) (lf 7231871355800711905300) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 8523800663) (lf 9372080975723843518480)) (node (node (lf 26941055131661) (lf 882796797234806822) (lf 26941055131661) (lf 26941055131661)) (node (lf 1089990970954121427) (lf 1098960780235964438) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 1056889) (lf 7527046288075924013086))) (node (node (node (lf 918828892453732493) (lf 8043618185729653817398) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135801968418967) (lf 1157559258746617938) (lf 135801968418967) (lf 135801968418967)) (node (lf 8523604055) (lf 1062957271447568452) (lf 8523604055) (lf 8523604055)) (lf 3178821)) (node (node (lf 30238650327047) (lf 9298140911126400680014) (lf 30238650327047) (lf 30238650327047)) (node (lf 12819226783) (lf 6567707501054132387854) (lf 12819226783) (lf 12819226783)) (lf 16174932143) (lf 3277179)) (node (node (lf 1318945) (lf 909815644944941070) (lf 1318945) (lf 1318945)) (node (lf 59928551661581) (lf 9224137730163476873236) (lf 59928551661581) (lf 59928551661581)) (lf 66528305946681) (lf 7896026202248525037592)) (node (node (lf 15906218125) (lf 1157562554328760358) (lf 15906218125) (lf 15906218125)) (node (lf 134704470319253) (lf 8707664934791293583398) (lf 134704470319253) (lf 134704470319253)) (lf 3449251) (lf 9298122870339612098590))))) (node (node (node (node (node (lf 141837671120900) (lf 9372080983420424912926) (lf 141837671120900) (lf 141837671120900)) (node (lf 11879702699) (lf 909820594022334506) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406036) (lf 7748515307749944885286) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178765)) (node (node (lf 43432789811215) (lf 9150503894947532996662) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076626847213796245654) (lf 141303082745960) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967070879) (lf 1062960569982451786) (lf 14967070879) (lf 14967070879)) (lf 3342661)) (node (node (lf 87421443301523) (lf 9150666041026793046100) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564833) (lf 9224038647673139658766) (lf 1564833) (lf 1564833)) (lf 131957100495022) (lf 3416479)) (node (node (lf 1319071) (lf 1062938032275816462) (lf 1319071) (lf 1319071)) (node (lf 130306155323533) (lf 9076599806370551054356) (lf 130306155323533) (lf 130306155323533)) (lf 1153058410315284696) (lf 8855355973274968883224))) (node (node (node (lf 13423149208) (lf 9371756731943835041836) (lf 13423149208) (lf 13423149208)) (node (lf 7583703057) (lf 1157536166854606898) (lf 7583703057) (lf 7583703057)) (node (lf 16577650839) (lf 9224317884044176670758) (lf 16577650839) (lf 16577650839)) (lf 3424537)) (node (node (lf 10035244966473436872716) (lf 9371846811632964010042) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16711622837) (lf 6124985642184786214924) (lf 16711622837) (lf 16711622837)) (lf 1777825) (lf 3277139)) (node (node (lf 10330573028833030774804) (lf 9372063014101892137072) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1459212463588810756) (lf 6567806580245934718990) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 16577880275) (lf 7600761199080276983824)) (node (node (lf 12215238823) (lf 945844442366623764) (lf 12215238823) (lf 12215238823)) (node (lf 1827023) (lf 7453232285785140805654) (lf 1827023) (lf 1827023)) (lf 9298289549712696230074) (lf 6641602571436743295004))) (node (node (node (lf 1663115) (lf 9371909854331165917228) (lf 1663115) (lf 1663115)) (node (lf 837769598330101906) (lf 1157540566109143108) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 67626072694859) (lf 882798992432857130) (lf 67626072694859) (lf 67626072694859)) (lf 3457321)) (node (node (lf 1466515) (lf 9372080998813587701818) (lf 1466515) (lf 1466515)) (node (lf 16845856947) (lf 8707610877302113878028) (lf 16845856947) (lf 16845856947)) (lf 66527500509225) (lf 3309933)) (node (node (lf 14698373267) (lf 1157518572118163468) (lf 14698373267) (lf 14698373267)) (node (lf 12101532535098593321028) (lf 945833994053369870) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 1135043461982863540) (lf 7527109330774125920272)) (node (node (lf 102816082665643) (lf 88520753217558) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027399313) (lf 9076599807470062682134) (lf 14027399313) (lf 14027399313)) (lf 14093889002893577470046) (lf 9150503880653881835548))) (node (node (node (lf 112710479093899) (lf 9371864822732938641460) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424759956) (lf 1098989370558283850) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832853197) (lf 9224480015829785559082) (lf 14832853197) (lf 14832853197)) (lf 3424567)) (node (node (lf 117110136348821) (lf 9298122895628379537484) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228341791) (lf 945832894541742092) (lf 4228341791) (lf 4228341791)) (lf 1639378441600868428) (lf 3277175)) (node (node (lf 34636696838159) (lf 1107974028415385612) (lf 34636696838159) (lf 34636696838159)) (node (lf 1053955576194228362) (lf 9002758786880050085908) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 140204310421687) (lf 9371648634557661675544)) (node (node (lf 11068316686594672508940) (lf 1157540564095877158) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 64327403610195) (lf 7453250308979743342630) (lf 64327403610195) (lf 64327403610195)) (lf 2105585) (lf 8855256897381701435422)))) (node (node (node (node (lf 4630618117) (lf 9371783751342576058408) (lf 4630618117) (lf 4630618117)) (node (lf 12819226795) (lf 93469293740074) (lf 12819226795) (lf 12819226795)) (node (lf 48934106587159) (lf 9076680881059448520742) (lf 48934106587159) (lf 48934106587159)) (lf 3375377)) (node (node (lf 43433863667727) (lf 9371900852629469298742) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655833) (lf 141303753916520) (lf 3825655833) (lf 3825655833)) (node (lf 17114587343) (lf 1062964968028962898) (lf 17114587343) (lf 17114587343)) (lf 3457353)) (node (node (lf 118208171548823) (lf 9150666042126304673878) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515697) (lf 9076473702282449567758) (lf 1515697) (lf 1515697)) (lf 62129722695761) (lf 3408255)) (node (node (lf 12148121769) (lf 1125988427059118094) (lf 12148121769) (lf 12148121769)) (node (lf 8117504253868195217548) (lf 9224254823753788719124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69827377979483) (lf 9298122867041077215256))) (node (node (node (lf 5033271307) (lf 8043618180232095678508) (lf 5033271307) (lf 5033271307)) (node (lf 11879686313) (lf 97867340251186) (lf 11879686313) (lf 11879686313)) (node (lf 8120901717) (lf 1125991174495862822) (lf 8120901717) (lf 8120901717)) (lf 3391773)) (node (node (lf 10035389090458612408332) (lf 9371864826031473524794) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 33539064487979) (lf 8707529812508821061644) (lf 33539064487979) (lf 33539064487979)) (lf 1990891) (lf 3424597)) (node (node (lf 10671595659) (lf 111061479989322) (lf 10671595659) (lf 10671595659)) (node (lf 116561924391109) (lf 9224137726864941989902) (lf 116561924391109) (lf 116561924391109)) (lf 16309182643) (lf 7526983229984559317008)) (node (node (lf 11879653543) (lf 1157559254585868308) (lf 11879653543) (lf 11879653543)) (node (lf 5436465225) (lf 9002758787979561713686) (lf 5436465225) (lf 5436465225)) (lf 68727732019261) (lf 7822230220953321111580))) (node (node (node (lf 42332338626565) (lf 9150666019036560490540) (lf 42332338626565) (lf 42332338626565)) (node (lf 1482805) (lf 1157554859760517188) (lf 1482805) (lf 1482805)) (node (lf 14832853195) (lf 8707773023381373927466) (lf 14832853195) (lf 14832853195)) (lf 3244331)) (node (node (lf 29139004497941) (lf 9371909869724328706120) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107771) (lf 7231889365801174908940) (lf 8389107771) (lf 8389107771)) (lf 15906726059) (lf 3457393)) (node (node (lf 981886983952629898) (lf 909815644810723340) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 1712329) (lf 1107963581578412046) (lf 1712329) (lf 1712329)) (lf 2023543) (lf 7896125277042280857616)) (node (node (lf 129205167038635) (lf 1157559254720086038) (lf 129205167038635) (lf 129205167038635)) (node (lf 185823237144659) (lf 8707745990788493377558) (lf 185823237144659) (lf 185823237144659)) (lf 14093889002893308837950) (lf 9298140883638609985564))) (node (node (node (lf 112711552868493) (lf 9371909858729212428340) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633258023) (lf 1126010968322555978) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353237) (lf 9002920932959310135346) (lf 16980353237) (lf 16980353237)) (lf 3375425)) (node (node (lf 954862087519248530) (lf 9371927886321861476428) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228243487) (lf 1098955282677825548) (lf 4228243487) (lf 4228243487)) (lf 130307900154029) (lf 3424633)) (node (node (lf 10551960966121102950414) (lf 725160913396727822) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 59928820162635) (lf 7231889370199221420052) (lf 59928820162635) (lf 59928820162635)) (lf 1144050661371822262) (lf 9371657641756916432920)) (node (node (lf 11879686315) (lf 141298385092646) (lf 11879686315) (lf 11879686315)) (node (lf 51132995510293) (lf 9002776811174164250662) (lf 51132995510293) (lf 51132995510293)) (lf 3260675) (lf 9150485867354883948574)))) (node (node (node (node (lf 2617434119) (lf 9371909852132142661672) (lf 2617434119) (lf 2617434119)) (node (lf 7010555477762724118670) (lf 1098971778372239402) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104422856315822162) (lf 8707773021182350671910) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3490065)) (node (node (lf 783713206245908618) (lf 9298140897932261146678) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639529) (lf 1157562559026380908) (lf 8120639529) (lf 8120639529)) (node (lf 663585) (lf 9224435001823744327762) (lf 663585) (lf 663585)) (lf 3195211)) (node (node (lf 118209782210711) (lf 9372081014206750490710) (lf 118209782210711) (lf 118209782210711)) (node (lf 2105521) (lf 7231871352502177021966) (lf 2105521) (lf 2105521)) (lf 13577380161131920359472) (lf 3539327)) (node (node (lf 1474728) (lf 1157516373631746068) (lf 1474728) (lf 1474728)) (node (lf 44535523139599) (lf 945837292588253204) (lf 44535523139599) (lf 44535523139599)) (lf 1702428837122097210) (lf 9372062965723380514840))) (node (node (node (lf 9597722763) (lf 7896125292435443646508) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 1098976176418750514) (lf 1466419) (lf 1466419)) (node (lf 14564384969) (lf 9224471006431507546150) (lf 14564384969) (lf 14564384969)) (lf 3522845)) (node (node (lf 7674638256168252850316) (lf 8855419042361449857082) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104751533025091634) (lf 7453160222693544607756) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 974887) (lf 3318163)) (node (node (lf 14698127507) (lf 141304022384673) (lf 14698127507) (lf 14698127507)) (node (lf 14430101705) (lf 801718805977251854) (lf 14430101705) (lf 14430101705)) (lf 66528305913909) (lf 7527046280379342618640)) (node (node (lf 1515689) (lf 747686058896179222) (lf 1515689) (lf 1515689)) (node (lf 5436416017) (lf 7231889371298733047830) (lf 5436416017) (lf 5436416017)) (lf 114852675792889672658288700) (lf 7896026204447548293148))) (node (node (node (lf 42333143932933) (lf 9371765740242601426990) (lf 42333143932933) (lf 42333143932933)) (node (lf 64324987412501) (lf 1157560357318737988) (lf 64324987412501) (lf 64324987412501)) (node (lf 16846119115) (lf 8707809052178392956970) (lf 16846119115) (lf 16846119115)) (lf 3391789)) (node (node (lf 46732801155093) (lf 9372026963314640552008) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107757) (lf 9224137725765430362124) (lf 8389107757) (lf 8389107757)) (lf 16846250187) (lf 3178869)) (node (node (lf 10478164998020239958036) (lf 76972793536524) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1486237360290627659) (lf 675621314945531924) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 8121147479) (lf 9371909838938003128336)) (node (node (lf 1053944578930204810) (lf 765703206922960934) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 133605092925651) (lf 945838392099880982) (lf 133605092925651) (lf 133605092925651)) (lf 2105473) (lf 9372026939125384740892))) (node (node (node (lf 918828891648401546) (lf 9150666023434607001652) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101717107957911) (lf 1062964971585765458) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376087631) (lf 1107983372787712050) (lf 6376087631) (lf 6376087631)) (lf 3506497)) (node (node (lf 47830836387863) (lf 9298276018015710412876) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292335) (lf 5534689832924518449166) (lf 12819292335) (lf 12819292335)) (lf 1080994218401956012) (lf 3187075)) (node (node (lf 10671546511) (lf 801729253887852558) (lf 10671546511) (lf 10671546511)) (node (lf 59928551710733) (lf 8707628896098669903892) (lf 59928551710733) (lf 59928551710733)) (lf 66528440393833) (lf 9371720692151699734552)) (node (node (lf 130303739125901) (lf 1107976778603741222) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530437) (lf 7453286337776762372134) (lf 119311307530437) (lf 119311307530437)) (lf 3326211) (lf 9371864810638310735902)))) (node (node (node (node (lf 13490266265) (lf 9372026945722454507560) (lf 13490266265) (lf 13490266265)) (node (lf 3288702993) (lf 1125993376136511530) (lf 3288702993) (lf 3288702993)) (node (lf 16577650899) (lf 945847188192903206) (lf 16577650899) (lf 16577650899)) (lf 3211543)) (node (node (lf 927837191354310794) (lf 9372062982216054931510) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639129) (lf 6124958620587021942796) (lf 12416639129) (lf 12416639129)) (node (lf 1826977) (lf 1126034055449444456) (lf 1826977) (lf 1826977)) (lf 3342667)) (node (node (lf 1253401) (lf 9298276025712291807322) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 8707610878401625505806) (lf 46734412161093) (lf 46734412161093)) (lf 16846332147) (lf 9371630615761105649680)) (node (node (lf 10846928735012546469894) (lf 1157522970701611028) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14966972619) (lf 1125981278891212820) (lf 14966972619) (lf 14966972619)) (lf 138004481663163) (lf 7526983236581629083676))) (node (node (node (lf 1171595) (lf 9298077842039919706156) (lf 1171595) (lf 1171595)) (node (lf 168229171806259) (lf 1125997774183022642) (lf 168229171806259) (lf 168229171806259)) (node (lf 16711885001) (lf 7748434245155675324458) (lf 16711885001) (lf 16711885001)) (lf 3211559)) (node (node (lf 14161191059) (lf 9298239979323086733370) (lf 14161191059) (lf 14161191059)) (node (lf 12685107371) (lf 7231871351402665394188) (lf 12685107371) (lf 12685107371)) (lf 8121032745) (lf 3514795)) (node (node (lf 12550660243) (lf 1157507577001721868) (lf 12550660243) (lf 12550660243)) (node (lf 1753294) (lf 882783599270068238) (lf 1753294) (lf 1753294)) (lf 1675407238955171892) (lf 7822230214356251344912)) (node (node (lf 1342104577880981547) (lf 1157532866440626198) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 16174948559) (lf 7231925400095752077334) (lf 16174948559) (lf 16174948559)) (lf 9445872513900345131196) (lf 9297996768450533867548))) (node (node (node (lf 81000834017453136196747268) (lf 9298276001523035996206) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12685058227) (lf 1157540566511796298) (lf 12685058227) (lf 12685058227)) (node (lf 8389369941) (lf 1107978974741200938) (lf 8389369941) (lf 8389369941)) (lf 3309875)) (node (node (lf 117110136283283) (lf 9298113888429124780108) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058221) (lf 9002893890470824935436) (lf 12685058221) (lf 12685058221)) (lf 68727060930637) (lf 3162487)) (node (node (lf 14832345237) (lf 1062938032141598732) (lf 14832345237) (lf 14832345237)) (node (lf 120410416455883) (lf 7453232284685629177876) (lf 120410416455883) (lf 120410416455883)) (lf 69826975031351) (lf 5829873772398985314328)) (node (node (lf 59926672416811) (lf 1157532867514368038) (lf 59926672416811) (lf 59926672416811)) (node (lf 1089988771796639890) (lf 1107967979624923158) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1056881) (lf 9371720695450234617886))) (node (node (node (lf 1171471) (lf 9297996782744185028662) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 1108000967859552338) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054815) (lf 1098986069003403332) (lf 6376054815) (lf 6376054815)) (lf 3195205)) (node (node (lf 47832447049751) (lf 9371927887421373104206) (lf 47832447049751) (lf 47832447049751)) (node (lf 516153) (lf 7453151216593801478158) (lf 516153) (lf 516153)) (lf 17114685647) (lf 3309947)) (node (node (lf 270367) (lf 1157536164438687758) (lf 270367) (lf 270367)) (node (lf 130305886871749) (lf 7453286327881157722132) (lf 130305886871749) (lf 130305886871749)) (lf 113643749955258445950943320) (lf 8855256894083166552088)) (node (node (lf 8707709976289488486540) (lf 801734202965245994) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510330671253) (lf 9002812839971183280166) (lf 121510330671253) (lf 121510330671253)) (lf 3482023) (lf 9371909846634584522782))))))
set_option maxRecDepth 524288 in
private def p23930 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20240c788609b1317842f2889f111e10bc2f188a10a66175c2c286f30bfe191c2f3889d1afe13844158d71151606b42a68d85831e20221ebc04b00de1d140c283d69aff0c045434d7b852e0a64404801f0f0535c61128227101200743a24895860217842f3889d0bc62284195868b9112137c54343d7877202ba1a1c1270d161892180c4c90bc2179444f85e70bc61294250849d09e60f5c180842d085e10c42198895111e220c3c1832b0806101407285470a3a04a4214430187ae179c2f184c909e635fc2f085e5113e228425284a11ae2033418085310a6614d4447886108060394073831d06561e0c3dd88830306118c16c83430d1717ec3178156868717842f3889d076a1a2c1a143019afe13742f085e5113e179c44e85e31142175c6bd83010f7535ee6b880cd1afe13742f085e5113e175c6bd85850dda1bd42fd86010e0a18ac6c287830306049a6c3c227077214626c2c5e30bc222842eb80e301c2223c430845f1b030b4c2dd4d7b85320a4c3c180e110c135c61eb85e70bc6132427984f50bc2128418c830d1a2e35c43dd807102c535c66bf84dd0bc2179444f85e7113a178c45085d70603118c16c85bb0c8a1c141808297053217ec40487830d96146400f83b51105345e2f085e5113e178c45084a5094214c42998407111d191616c84630b0a16ec24bc6ed07e71c1c38243d78bce178c26484f309ea35fc26e85e10bca227c44e88a10bae128418c830d1ae2202414b822507ae03341f984970b0a1bb437785fb0bfa1c14366851909260ee42dd874505b201bc6c0449787ae03342f085e5113e129418c8313085a10cc44a8783084204aa1f9c3d7019a13242f185e10bca227c4508313061a14c429a88611af6099a1ebc5e11ae220241eb85e10bce227411285e5113e0a5c6bf84dd0bae06b432286470bfa17fc36686290a32125c1da83b9024e220c3a2801b0f050f5e2eb85e30bc222842f2889f1afe0f246b88809052e0fcc44784c9085a22541eb84b087e714cc217845f0b0a0fcc68b86ec8d0b1adc3424d7b8a5e12c26b8c5e70bc6132427a85e10bca227c450830d06123614258852f0a56063c43085351ae235e46bd4d718992179c2f184f503ee35c26c2c5210961360e2f185e11142179444f888f0a6635c26c0c1630f7535fe2f085e5113e179c25c889c9133298454885e10942127422c8a75088e22626bec9b10aee26aa6bdc2cb110135e654d8a19056a28e26bbc0c7001535d667486ec9ae7128418c830d1ae535c62f084a106320c3442b8d710f7635ce05d81629ae31784252831906260c3406380c10176099c09589af10c2033c3c148578016215c6b7c1b3034935b60ff8d6b808a002a6b4c4d10b49215e4fa85e1062e0c24022803f1432262c10b820510ad359e29682c7018e09326b2c03306b132e62918cb89ac70ad46674d61807e054a6afc5e70bc613242794d5d87a6356e00386a70d9217ba676c5e70bc233b26acc2c70291355e2598a869aab108419f4d538192354601f800a9a9f111c1e84d4d89aa140a247c5e1091e12b223ac5dd085a11d424c4d4b826a002a6a4c03900ed351e2fd866304b5351609b800a859b0a4c2ee82cc9a2b04d409c800a859b0b342ca8d149a87147c2584d41845207fa69fc0bb1a7b00e4005414f954e12d4556414d829e00240a64d3b88520cfa1e2c5e7078925364a5894d063534e6195846d071d34de05d800a9a6b063c692451b8bce146a699c0bb01d134c626a85049a5f19c41814d2d877a0d2c2564d158b9634541814d2b8a3a15ba694c12f0015349e294824a9a4b00e40394d238a4a15b2690c2b5047d347e30186c09a3b068414045cf85da173a68dc5fd0ddd346624c862f0e0e1ae268bc7070d591af630086bd0931173e146855f0606173c68ac66f0e171c34385461f8df2187a689c7070cc50f161e2851a9a23132c27c44ef89de12c2687c52509613436034800a9a17132c2584997932a265c18d4d09940227fc18d4d078d921942682c26101d1340e4cc899b063534061ac8cb7996e070a67fc52d096118361ac860d0df21a5a67ec3d106b633ee34c86a499f313642584cf78a4a33ba67ac4d5096133ce05f800a99e314b467746698e1a19a2677c4d1096133b626885028b9f17642e74ceb8bb6118c181815b0ce233a6383862e8bbf176c2ef84e899cf1a9437dc6e50df51b6e01d81f300e51aa629484b08beb0f44354853f0bea1b6a361c6f70d85339613281988c431b243104ce389520c6418b806f016d331e2938cc699c332f41ae45ed8bda001a66fc03506ba337665b81c48cab00c410281c48bf317e432a4cdb8ca617ce00385f50be5190e2fc86428d331b9434c4cd999661a82668c5e70bc6334266bc5350a6608f466683d099ab1adc3544cd38d921a9a668c1f509e9333e1e9823f199b1aa435b865e99972a641f48a56999309bc6614cc78bca178418983090ada15bc2118280998b035c4d74cc384da274a303c6f70c0d3306364865c997f0d6c65ec0070d321b942f64cbb806a0d6a65cc5e50bc6098c2a34cb5996a0c9265bc6530d3b1adc34e4cb58d2a32ce37b867c996317942f0841f0ad932be01b80b1013532b6065824c9957030c0054ca9806e002a327c6e50c9d329e27184e51235329601180b1072118fe37c863e9947179c2f0820d0a09) (q (ReplayFast.packedGroup 6 0xc64186851f0a422a443d985af10ce15342f5840102c626ac0cb83310f92033c00f878c8bd70f941498a750bae1294250840514960334007832904b619f433185eb0bf61a8437683cf085a16123d9c52114ea178413289ab0a860cd447083eb14951e0e40a86f3898a2a2a366c0c9080d1b2e68a88ae8d1b179c2f285e30a8e12bc27946458c5e1c1c3124519886619121d7c15503b61384028807d12c1035e07881e901ea0ebc066828f0bce17942f185e10bae128418c830d01ae14c434688071006201426186450b0a1e9437781630bfa1b3428c8221044e1f7c03587328d1b035c29880f103d203d41d780fb019a0a3c24e8319061205ec34686cb0a861bca3a2c5e50bc215ba379c0f10bca17842b7803f0602179c2f285e10bae1294250849d080a10a418e8911122a130c347c585068e1bcc368868e8d9703c40f485e70bca178c2f084a5093a151c28e85210a4610a44888915098628c41388a8e8d1b14c40f480fb01e20334147868d0bce17942f185e10bae0344484890d1216130c322468d8bce17942f185e1094a128424e8319061a1514257851d0a4210a448889150f9a130c0b18a870b6b07f427a40d781e207a407a83af01f6033424e8319061216d434680d702f51a362f385e50bc617844038803100a1fec26185331515035e0f480cd01e203d407d83af0b6a1784189830d1aa2031c096826701ae1f2c067886c81af035c06887b28d1714a42b74617825a002a1d7c5e70bc2127418c8309076a0edc1d788030eb62404049817a8b6b12942508409080e179c2f084a9093a0c6418b83090b6a185c0bd87ff10060f6411082270fbe1ccc05b80610015185e25284a11aa6101a2dac31d093a0c6418485b51aa605ea2dac5e70bca17842eb8803100a130c1a385190d1a1bc436643018192002a0f4c5e70bca178c2f085d7094a1284450889d113e07a444183b50862130c30b889910ae1e0c0c18299060220ac11084e10a321b342fe86270d1a049c2da834687af146436585fb0cae07b616b81ec860317842f3889d0bca227c0f4888309860c042f188a107ae1a2a2dac31d019a10221ebc5e110ae1e0c0c185e7113a16d4025807100de1eec3a2822707ae18442fd862f1afd16d62f085e5113e178c45085b50a6a218442b87830532179c44e81e91106130c21883b5060212a42508393063a063c1a388090d2608940d686030c9116d62f085e5113e215c3c182991132179c44e81e91106130c21883b50602178c45085d709521284549858509be1bcc44485ff0d1e0d1c2da831d0725215e30b85e10bce22742f2889f03d2220c26184310bc622842eb8d1710ae0334072886105a60a4c2c28d470dd9215e44c8d170c2e129425083190626101c09580c510ad345e6b888990c2e07a418085e10bca227c2f188a1094a128418b8313061a14d443080e50812345c13380cb0a5e35ec126833100d207340ff4d718bc2179c44e85e5113e07a444184c30602178c6b888a08b6b012c2f085e7113a179444f81e91106130c21883b50bae0a642c286ef0bfa16d40c186130f7601ac3a28227015d16d602585e10bce22742f2889f03d2220c26184310bc622842eb86450b6a137c3a2806f111135ee2528319062632ac09548998a6217842f3889d0bca227c0f48883098610c418085e3114212a42508a8709c2137c415888911320e4c025806f00e21d143dd8d8b0b6922662f085e7113a178c45083010bca227c0f4888309862a1c26f888909c220ac2988617086210041fd8d7b00960e04037807111321d143dd851f0b6a151c14b8d849af717842f3889d0bca227c0f48883098626ac2f188a106022a1c26f888909c220ac25484a509420c6418b8313061a07fc1c8816300921eec6bd87831ada04aa6bdc5e10bce22742f2889f03d2220c26184310bae0a64067858510c21bcc0c785ff1012191c11281ac8c2f07a419986169ae320ac447c4e1150d185e2f0888f094212a418085e10bc622842f3889d03d2220c6b888890726012c2f2889f09862a1c270882b00de01c43a287bb1b16185a6b8c4df063e293a6b6c0c10015225606f800a8b6b178c2f088a105b2118c0c285e5113e175c2da46178bc6178445082d908c606142f2889f0bae14cc21785b58b0a363c37641e98bc2179c44e85e5113e225426288090bc622842eb8d71003e00743c1874503060ee40f4888909be16d402580af0c2e180436985148b6b17842f3889d0bc6228426f8301062e0c344b0805300aa1eec4158d731ad907a62f085e7113a179444f8895098a202400e8745003e1e0c6bd8d71060212a425081e907260e4419585b51b0620ac02887bb1ae63626023800a9b0717842f3889d0bca227c26288090bc6360c440c18f0a9916d62f185e11142179444f888f0a660c042f3889d12c22594270854d031e20aa0f4c5e10bce22741dc85e5113e10cc0c183010bc622842eb804b015e184430985fb0bfa18bc32b87050c4e049c0668d7f0f7601c4033882b00160324063813509c20b5c0f48d17146a220415a85b49aff178c2f088a108c60b640ac4895860217842f3889d0bc6228425484a11afe138426f882b111236346c488950726012c03780710e8a1eec0c2822708c60b641eb86111b1f17ec31781589b1b17842f3889d0bc62284270882b0bca227c6c5c2970526) (ReplayFast.packedGroup 6 0x33c42b8645024504562f085e50bce249c252849d0566156c4888115019210a2159c5e10bce22643ca84a5093a030406489d308520eba048c8af0bc2179c44c879506260c340488039001602ec159860d018e099a306c5e70bca178c2f084a5093a0c4c1848cb90c1a0a042a281e901f624441ec874508510ace2f385e50bc6178443c82b30c1a151a159c5e30bc2179c49485e5124e14d406382b28c1b179c2f084a5093a0c4c184851d0a420a2421488e0875f03ec48841eb81ea07a2053c909075e21e2048ca39014e24cc26a85e70bc2140c1d089c1072a26e44b880150402179449388990f2a0a642198183024a18942fd8657006606e402585e70bc2178c49481f310a20b5c0f381eb043e0f5c3068090814f24cc2f085e50bce249c44c8795053210cc0c1804b00fe02c4092875b0c4e17f430981f3014e087c4284a39926628d62f385e11a6124ce4dc89bb11f225c42f085e707560cec28184c909a60d344e089cd095212844df838d06e204c247cc5e70bc20c5c184807f040a085c42e48f58196099a477c183024e02bc31386f10c25039e48480e710f1238648880fb03d1233606685e10bca179c49388990f2a0a6421981830096178c49489cf024614cc29a8625121221e42fd80e70c5e215c3eb4899913222be0608d3c913f178c2f085e71252179449385330a6a24240728878913b085c28248998072002c18c8313094a02ec095488f830211ec68c8158901312a4250880891130a642c081270dea1afc3154883899213d2436c5e70bc21324281486781763542430c36d1abd215e16c815a9083179c2f083b1075a2402339c5351b010ace51c89f506260c244e782810565131e2f385e10ce6130c26346738bce178433988d6905702ec6c448158bfe1852408c5bb0e12180431a81569013011c1c74145828a002a402c4c90a091fde2c284b30b011be6093864502b51b8637c86e087fb178c1fe85e50d9709942a643fd8d960ff42a187c98366065a3d9c5e50bc6178428e856d0ade151c2058269049e1e361e78ccd04751e0e4e68a3506260c241428a9504e207a2377cd5715290ff665c83fd0262179c2f185f103d21b2c257851d0a8613cc33e84e3025202e408c8d2901d1138e252849d0852138c2d746cb8bca178c13285468be317942f0831306120a04141851d084e15b2271c5e70bca17842f843d78bce178c2f083d709c624a2353c04903fd19f651a8a9506260c2433e44c7898e207a339c4c51021198e2f285e301c603842a646038f2e156c3c845f18bd6137c493855b122117ae2f285e30bc224ac2ad891689c7138c42a43d78bce17841eb45af947a330c4fc43d789be139442843af8a6a3312159c26d03d1096610581a283db180c30c41319abe17842f288f90bc623ec2f388f50262205426281ed111e21020f6c5e50bc223e42f388f50262205426283af03e6096465c81ed146228442f0830d06122a4416582b5115d07b62f285e111f2179c47a8131102a131412c81ed0f6633ba12cc1ed075e07cc0ed824f0bca178447c85e711ea04c440a84c5044a0a5c0258d5f0bc623ec189830d04b214cc4708a11150e24cc2d685b315220acc26884b10a5a1494295826714622a3c53a80cd01ce17ac3e485f119d6194415881be8567134410085e10bce141212cc5e50bc223e42f388f502621e0a0f6c19702630ebc02585e10bca23e42f188fb0bce23d42eb8131119a10c41da84c303da21040c78867066214d416982930b0a1bb42fd866304b6033454582218bca178c25284a10a8e1534290840483db088427083d682630ebc02585e10bc623ec2f388f5003a1d4c0c28227077202bc30885fb0cae04c4433818f108213840f641318bc2007c3c6801d0ea6179447c85e311f614d409841338072032c00541318bca178447c82930bc623ec16985e711ea089c0c283af0bae0c4c18484330b5e033c3e480390d4e17ec331870504b208dc09883030ce617f437785810a9e345400588af018208e414281e8826317842f188fb0bae1b2c3fb8131026622bc47782b308ba16da365c5e105ce1b2a353c5e50bc223e414985e311f60b4c2f388f5044e06142eb86710606345400588af025a0b9c3fb45af8bca178447c84330526178c47d82d30bce23d41dc8227030a0ebc02585d7093a0c64184825b0cc617ec30886250ce202ac091830300fe03c40b3817b0fed0ebe2f285e111f2178c47d85e711ea128418c830d0b5e130c26288cd102a00743a983af030a1a9c0c7886705a620140b187c90526007c3c68433019e049c12d8d130c4920162f285e111f20a4c2f188fb05a6179c47a84c5102a130c46680cd04b6198c2fd8625003e1e343ffc433024d1eee26a8ca28d4f0ebc2f085e511f2179c47a85af098623342628815003a1d4c6af85e311f6128418c830d108213844b08a9300a21f246728162875f17842f288f90bce23d42d784c3119a131440a801d0ea6357c2f188fb09420c6418685350a66219c470818f10820ebc3e480e702c519f64f8828304de07a22d7c30d1abe0c5c2f085e711ea178c47d8a8709c221040ff85af151616b454884d919f2149454784b7194627ba2f5c65d0d4e08ec2ad83ce8b5f0c346af83170bc2179c47a85e311f62a1c270884103fe135425885310bc2178c47d8d5f150e25742f288f90942))) (q (ReplayFast.packedGroup 6 0xfc6b641098146033400c85fb0e0a195c2f185e10bce24a416c846300c2175c25484a509420c64189818f0366214408381090a6216ec26e83d7026200fc1c8800b0216136c0ea81d70182051c095836b012a008a085c0190bf618bc2f185e10bce24a416c8463030203040ac81e51375042625284a106260c34133840701963542083c5e30bc2179c49482d900c212a418c8317016e1d6c028821f1286079c49d81b911f1028e00c85fb0c5e028a06ec5e50bc212942508313061a264c13384070a02108c13e8570814b179c2f080a100a2029442840a78a6a0a4c12d40a5831e0092051c5e10bce178c49482d908c602460c08156803317842f381810bca249c31280190f2a10cc14c8124803317842f3809110f2129418c8313003204ac44f8265139d006637680610bc217942f389270bae029c488842d01461d6c0998019103e0a5c4ae80a50b05028e2f085e50bce249c053891101460a5c06e881e814717842f3809110f2029c48881290ce206042f185e10bce24a416c85d70dda028c18186b901ba0c4c05085e10bca179c493842d0bae0c340128107001635ec08482670a621602083c5e10bca179c493842d0bc624a4231818100c2175c083880308fe12641d98131069a2022083c5e70bc204340f482e30286230206ec5e10bca179c493842d0d72178c49484630302175c00f88d7076e126423a847f123a200c0838144814f17842f386710bc624a416c81810bca249c2eb810f0222200c0f4829105d60c0c2f085e7012221e431d818100c212a418c831701461d6c05b807f02d9028e2f385e10446087c40f818f10a10246338863b0c4a178c2f085e712520b640c080610bca249c2eb84a906320c5c29a829301221e540518491085a10bc21889111212235c05480dd021e044440181e905d60c0c0ba807f016e029c3ad40dd80c2129418c83130256273c1fe8401022502a625283190626042c06e812a814f179c2f08223003e207a051c5e10bce1794493862501221e5414985e3125214d412786ed0c2206042eb84a506320c4c2c08585014e033406c812b1212042400580a302661d6c0b780a9015d05be03085e70bc20ecc1db813111ae0cac40440a98bce178418b83090446087c10c881f10a2217400f81c911ae0edc3e480a900fe085a099c0190036131a051c319062617842f385e5124e18940488795094a029c066812b0526178c49485350bae1bb42c086710c760b640c0806109520c5c0528911021e044440181e905d605b4181807f014604ca052c6b90c76178c2f085e71252118c0c080610bca249c2eb84a906320c5c2ad81e9021a200c23f849902de01fc0528133816e1d6a084c5e10bca179c493810b021224442ad81e8824717842f381310662014c00d875a8227202400540a78bc217942f389270526178c494853505b2118c0c0825b0cca17f4318815681230a4c0c08433019e048a030c5e30bc2179c49485e5124e012c44c8795030610cc14c806110f2024415980910bc2179c089880311321e540c180391a2a029c00588c10e0604dc1738605123a18e423d8170814f178c2f085e712521794493806110f214d416985d70072345400588c1026e247422e85930b6d02462f185e10bce24a42f2892700c221e429a8113100622643ca82990866012c2eb8313061203c407b80f5122207a404882850a9e15a42c086ed0bf618bc09987d70072057400580c90a8e029a099c18308c6033c42b40918bce178444c87950226200c07b891101e20244252849d043a04cc214406180c232e403085e10bce044c40188990f2a06ac01c800b0186090c0f589ce835701840d585e10bce178c49485e5124e12942508533121204cc20345019afa26ba10ec5e50bc209ec34541ab84c20182035c6290da2191a030c0610c4e226401081ab0162045431385e10bce06540358ce30fae04c419a85430bc617842f3892905b2118c08988030122179449388990f2a10cc02585d7094212740d184b109a6134428084591082223c48e40618c4e17842f380910bca249c44c8795053210cc02585e3125212942508021034a068c0d58531043a0654030806b00161f5c23182d9075a03444848543080a12c41ec8501067d0eb60c186f8843b17842f285e7124e22643ca84330306175c1898309019a1d14444854f050906ae2f085e70c4e207c08988030122066c2f2892711321e5414c843303060c4c1868267019a1d1409386450c520eb42ff88510c8e08740d543ad8122179c2f081a50a9e033408988030bca249c44c87950866060c2f189290bae07f446680f7122215a425883ad121214cc44443ad8122179c2f081a3019a207c2f2892711321e5414c84330096037c005850100c201a4480875b02620eb411188ee919b178c2f085e71252273c46685b113991d1605c8d3c8c8b0c4c184828503d203d44e789cb0aee274a313c1b301210ebe2f285e11a5504562f285e307f614842a24113807235dc01c8313061204541d782850226002a1d7c039001617842f380391a6e153c2f2892711321e5414c84330306012c2f189290bae04b406487d7014e118c16c853102b235d42c04115807217842f388990f2a179408a856f0a3a149c69b80a78bc617842f389290bca249c25284a106260c341338407014d04560f48039022a002a159c7d708c6) (q (ReplayFast.packedGroup 6 0x179449385330a6a039a052c4fb07ae258200cc133003203c42f185e10bce24a416c846300c2179449385d709521294250849d02de2424053879508660a64052853101ae04c469c8391071e13741fd85bb0e0a17ec37685810a9e10a419e40d7814a06042f185e10bce24a423182d902de242406b8159014e1e542f2892708660a6408480cf10f20064078806109520c6418b830d00a601643ad8851016e048c0ff8041031e002c12c860c824717842f381810bc624a423182d902de242406b815900b2214405387950bca249c21982990212033c43c80a50a62006407885d706260c2426e85bb1972063c38285fb0dda16042a7828503d20694138827313b502960c085e30bc2179c494846305b205bc48480d702b2029c3ca85e5124e10cc14c8109019e21e406684a509420c4c186840704ce032c0528123026102962f185e10bce24a423182d902de242405387950bca249c21982990212033425284a1080e033c43c8313061a099c06584090302035c0ac806109520c6418b832b014a1d6c6a880b681af17842f3816f1212029c3ca85e31252118c16c85e5124e10cc14c8109019e21e40668133003201842eb84a9094a1284189830d0c6a180438481570a62101c2048267019605d4098832b0722235c26e80d70b7209044608593123a0f5448880f7028a200a0bac5e30bc2179c494846305b205bc48480a70f2a179449384330532042406684a50942055c2988407019e21e4189830d04ce032c030836d02ea06ac091cd5f024506ae1b68d5f12c105d62f085e70bc624a423182d902de242405387950bca249c21982990212033425284a10a620c4c0678879061a101c13380cb00c20c5c26e85ad07ae048c0ff896d09b20b0c22a85a482af18bc2fd86ed0bc2179c0b78909014e1e542f2892708660a642eb87f6814f006407885e30bc2179c49482d908c606042f28927094a0c64189812b01ca033443c81570c6217f433280a682df17842f285e7124e10bc2f189290a6604cc00c80f105b2118c0c080610bae12a425284a106320c4c0b68795025603340ab86310c6a17f430086af0e120fd42dd831d071e04c41fe837d12c904ce00c80f10bc617842f3892905b2118c2f28927094a0c641898133121205b43ca882b025505b62178181053203441a141338bce1784099891d008e0064005845301e2179c2f084a509420c641898309018e02ec0a0812b080a200c3ca80f501ee07a448882850ad212c41a68363066104ce00c80f10bc2179c24e8319061204cc23b847b1202200c1d1817a8267110402381550bc617842f38929026623040a88593018e05ba099c04702da35dc023830d06120b2c26d81751a6e006407885e70bc2129418c8313025604cc3ca4175803203c42f385e1094a0c64189830d019a04ac3ca80cf01a221e448482670a8612c20b7c3530bc617842f3892905b2118c0c085e5124e175c189830d08921acc302862d0e06055c2db80cd0a6214d4133887882db11041a9801901e2178c2f085e712520b642318181094a127418c83130612163416384d70892168435985250a56181414284290c5a07a4488815701f603340958794826717842f285e7124e0a6421985e312520b64231810983020d0a06ec2d908c616dc051c4970b01006606e8d5f0bce17842f189290bca249c16c80190bf61c1423185d701ba13742dd8533121214c433988790146018425284a10656202444a840881bb028c00c85fb0d5a178c2f085e71252118c03085e5124e12a42508317061a03741c98391063a0cac4848533085e0fd406887950266007c00586a70329037605180190bf612942508131021203740b681230192100c1fe840482db037400c85fb01460424098862f0bc617842f3892905b2118c0c08061094a128418b8313061a0c2449f815b129a2584066837107ae10144a881ff018a044e024800a81bb00642fd80a3021204c403085e70bc2178c49485e5124e1294250831706260c3408985310a6a21e406e80cd080e099c29780cb024625842d683d7001625b40ff81d1039a168a091c0610bce17842548319062e0c340298059024503762f085e70bc624a42f28927022614d443c8531014600642fd8109026218bc231818100c212a418c8317061a215c06e805300b2037c091c75b10a202dc0ff80410015044e00c85fb0c5e17842f385e5124e05b409187950866044a0b6c5e30bc2179c49482d908c6050e0c08158822717842f381310bae028c0c085e5124e014c091875b0f2a007414c8125103e18ac30086f5097e1612084c1310e0a178c2f085e712520b6423180610bca249c2eb8317061a2424299842f0b760f5c0ff8113066a0422089c6ad0c5e118c0c0885706fa0fd2084c0610bce178418b8313061a0c2406887950266006c005875b0092014c4a883711299028e00c85fb0e0a178c2f085e712520b6423180610bca249c2eb84a90942235c05189090a6616ec26e8333072604c418f83d714a615340c78112820f137425484a1062e0c34022804703fe0e441eb8130814700642fd87050cae178c2f085e71252118c03085e5124e175c18b830d0146044c0d9810910f219cc06784dd0f2a04cc005803f008a041c0ff885082670c6418980cd094a0304095411380c2179c2f085e5124e12a418c8317098e272c01280b70217) (ReplayFast.packedGroup 6 0x1294250849d06120d34204890d085e07ac088898b1516294c26283ef1042126400f8799115e0a6408681248223178c2f085e51256018425284a1081224340f58313061a0fb40888537148e292c43d857704ce295c2978cb083d726bc4d1850107d226a40f3c527196107461c0803d00e9073621983b9044e061426180af068e186433d8692839735cc083800a828b01842f185e10bca24ac00c8319095212942508317092a124c1dc83b10eba23ec05b801d003601bc036804b10421e6442a87db052e0b541d680d1028906b614b81ac82e300642f185e1044a089c410801d0eb9044603085e30bc21294250831d07e204420acc2810a5215b20a2c0cd0223102448640ab844e0ee4055410d82f605a440340a38a3a15b2030c30d028a128418c806102c600e429885e30bc2179449580190bae1294189800b019204b406080c7100e04ac05187990a3a0a642a28405063a07441a688da80c317842f181cb10f617944958019021a130c26288db1042007469a8060821b04340a2811102de0182088c5e30bc21294250840502b22432086c5e10bc61f6c0c081450a62179449580190bae0c642528313063a04541a688db076a130c2188a7503a20d1c17f829105321a2434888a10f321c3435f812b0c721bd40788111021a15fc48b8807082605c20e5c5e30bc21f6c0a285310bca24ac00c85d7049e0a4c110831d03961e640e881cd11b507461da84c308621a3a0e6c01f032d072e2f285e3028a17844958019019e12e44d5416f80720c020acc9ab14960fac53a41459a7e0182051c5e30bc2179449584a5093a0c4c1848429050a245c0f4855b01fe274a030c0611a6e01846b680a28267108408d40a58bce178c052813081471284254816f061a0c640b1814502b2028c0f48313061201840998d77050a147425885e50bc61514195833b06c213241c8415986320c3425081630bce178c09884fb07ae25840ac8175869a0cc20acc3d714f226b42f084a50942101452783eb0f960164422414582de01842f385e3093a0c6418480c9022a04cc09884fb07ae2584527837314ca114c0a5814502f5028e0b78269075e028c08a813302620f5c2f185e702b204ce25484a1071e0e4c266813282b313ec65c8782814709a41d7831906261294095830d0942058c0b78531003217942f0849d0852028c0e681cb09c205643ec81750f99072e2f285e110a6211c0bac55b02e9056613483af094a1274214853102de0c34250831902c60c4c09580a3039a060c2f385e50bc617842eb8159043e245406880fb1216273420281cb09f507362f185e10bd605d448b415988660a3c0c180190bc2175c25284a1043e118c16c81eb01a216ec26284c30e0a1c242fd86010dda18d42c081590ab6211c4828817119e014402c8405003a0cac3a940a3803217942f185e10bae1ddc3b387970f321e440e882d708c60a44270842d014616ea0b7c0610a6217942f185e10bae1294250849d06320c5c189830d02de07fc26e8d3702c6002c06080c9039a04ac11187670f2e1e6423182d90b761c142fd86ed03ce07a41d7829108521e440e8842d0b01079e18c831300c234dc252800b018204ac06481e6839b01840b78d37001603240608cb90bca178c1898309137a270c12c830d062e32e44de81ff094a127413483af085233244dc81a5031e1a340e682208447047c186831702de32e40308d3700160304064822309420c640b181ff09ba14c400c85e50bc617842eb84a5093a079c0f483af01f610a448b89150f9a07ac06784c510de063c40b41e7997217942f184a509420c4c18482850a3a151c2a2818f03ce1012111c5e50bc60c4c184899f132626a4111825983d20a14121c51d0f660f942a2422384d209c41d789b082df018469b816e843f118c16c881084331afc31a41eb853214620d5c51d096105be03084a9094a128424e8319062632e40fa816f0be207a41d7867d0016030406481ab025610a40988393039a063c0f3c34d004d07462f285e10c0507362f285e30a9a072e195833c8357030406484e282df01840fa8cb90bca178c0b781310016030406481ab0a3a151c258818f0396068a0d5c0190bc61784252849d06320c4c18484290f0604ac14284df03d217ac48b879902eb03ec4e9416f83ea32e42f285e309521294250849d06260c241c98391022a136c00584b1018214742148285067a0694195888082af030421441458bca178c25484a107460d941b584af099a0cec2a2832b072504ce2f385e309e9048e1a68024821f00642f285e1118a131440740e78bce178428140618952128418c8317061a041c023803f008a02dc030816301ce04c46af85e1062e0c344b081ff0213042439480590e75042602980550f51039e18684a10632011c022806102c612a418b803f016e179c2f285e3094a12741848391071e04540738d39099213d40848cb90a8e147c28e833d08b20b2c214814d021e008a084c54309dd039e25084a9071e029e1a6833280c317942f184a909420ff41c784010d9500662f385e10952128418c8317061a018400c87d702c635cc053866307fa002c01f8809016e035e1a68022814f01842f085e700321f5c0538d730bc624a40058d15020e04ec4608a93123a164c54d84cb0b49029e186806109420c642f085e700321f5c0b185e31252)))) (q (q (ReplayFast.packedGroup 6 0x5540ae80bb158a35841bb8b1d010a0172274c17709d22c742ba85f28b0b193432886e119820f9a2bbc65f0dd20f9a2bac08d065e0d62135c2af05620ab44f689e9006a163434b86950d361a7c37086c31982334c2fc83cf07a60f9422d8441088a0f9c138826b175605dc58e84e90aee0ccc604837107d20fac615820316c6076c67242038382080c69783f3092e13b2274c55b115e0ccc562800f18110f9e15782b1055a13444f689e90b1a08ec2a485630b8a131c2d485a50e2a1c5c28f85ab1856094c1f383430d7a077c28984e88a93093c1f285750a6e30ac28f85488b0712cc205841517560cfc19e8395006a156c2bb858186b20ddc2bfc8af158915de1a0869519660d3460483710649156e4578ac5001e0d346044547958a150e69f8b628a33031c1254517896630a2166c2e9059903762ed80dc8303060442b4515853a3472280c5dd0b0913be2ee858282b706040ad44e38bb2172a263c5d90b9912fe2ec85c6893317642e441858bba1602057c185015d125e2ed85b6892b19ec31b44938d7e18f21e3c66d078d1246336866088f719b430d44778d6e188a23ac6b70c15118637886b088bb1bc433344318e0e1ad2216c6c90db1108e37286c488031b9430443fd8dee1b5a1fac6c109310fbe35d849887af1ae424c43038cee0c0a1eac6750605001e2f48006878f17dc003417382fe05ca05fc18d017d029616e80a48157061405540b7831a02da0bdc18702f504ae0c5812a8787178c2e143b78bca162a1dac5e50b110ece2f28586876317842ea43ad8bc617021c0c5e30b7d0b5e01d82d68447088c58e432f86da0dc4604834d065d0d9611f82ff03850d8628683950a0d0d1e18184991a3e19e21a2c66f06050d0e181867b0cf10c6611f81c505ff341c32e42eb87560cfa171c4d10b4a16ac274850d0a0905de06081771ac1088e1d5803f04450b1626c82c485af133c0fb81d6838f17bc003416d8bc617840b641ad835a072c2f185e1038d027e020809e858b178c2f0852d0589096e12d89fc85ab1b2437342d38d921bf2168c4c515210b1616285a2856717942f080191242131440d429789421274148c0c908b107ae0f581cb0bc607a40f58591112d09ce2f385e30032246c2c888b684b7290413689d4844b08944dc85af04e2276a12cc59919ce0f4a112c5af04de09cc4de422382ee027a10fca991502045452b41eb8bc607a443e858f10fd072e2ca8593003d071e0d688ff0b2223f20d6c5e30bc222c445a858f116505c62f18131115a163c4544163806a34020a2c82f0b22212a093c96d06ee2a5a092c73d0e9a023c397410d91da23a42708838820f0f0c23384ac817f0f1c05b40ad8312058a052c1c71a810186264850a806f060416a805102b5007e18683130942129418c85e10bc6018400f80bf006e01040528799020e1024056810d121a058c3ed80d9024e21ea052c01f006e01040528d37021b007c01b8041024a002a052c0bf00c2178c2f08319094a128418680cd081202b40b1810c806f0294056801f006e34da056c01f006e01fc2f185e1003202c4005875d028a061411383b9015a1f6c3078d15025a04dc38688c7100e248c31c82e708f605ca088c0371aed029625084a9017e02941c7801f0086178c2f0800b1ae604443ed416d8a4a168a0a2c0bf00c2178c2f084a509420c4c1868409121a049406c80d110f61e64093cd7b04cd04962f185e100c2129405f84a1081224342f2892b06260c344d789a30a6e0fa443d88f51351044605f80610bc617842f2892b063212942508313061a031c06080bb025610241338799121a21ec23082d102d9029600f85e30bc20c5c18688fb1abe07fc42a80a500b21f6c6b98d50817f0d3403084a5094202fc199800b1a6e1b32086c90d01a21f6a083cd37017f00fc00f406b899e334200fc107019a178c2f085e51256006405f8171003e007400d88210f32131414b81ad030610cc0358126803f02fc1a6814502e2041c06685e30bc2179449580190bae1d740c2810d098a208400f8799053210cc09388ef0c561afc36985150096178c2f084a9094213740e583930fb6014c47d410d8bc2178c3ae8185017e0d340a28171020e03342f2892b0032175c28b86cf0daa1b4433d86290c9206b4410801f0f320a643ff40bf80c2178c2f085e5125600642eb88db076a130c218834515161a4435f86d3017e1d741138516817f178c2f088db020e0c642548317016e02fc08683330662018c03788950331043600c85e30bc2179449584c300c212942508a4b0806043448640bf820e02fc69e410d8032178c2f085e51256130c18f83e911f629d40318cf2820f01842f185e10bca24ac00c831909521294250831706260c34083875d016e043446d84c3151604441998331080e018c037800b11ea0662086c0610bc617842f2892b00320d3400e81110de62082083c0610bc617842f2892b00320c6425284a1061a04340b187db020e0d342048111121a2a2c4d7896501b21314028887b1042063c42a41078bc6178418c810d00320ee405085e51256175c252831311b6008c261843102560d14060869100161afc08386d31b0d043600c83b9044e06142f185e10bca24ac02580af0c32185433d86d10d821a4c314810d11b6130c2188344821b01842f185e10bca24ac00c85d70632) (q (ReplayFast.packedGroup 6 0xf3c2c2c34108160cf22c1c55909ba160625984b70002307a16ac2d50d3d15ee1b883288af308040e244938bda0d8434c84928aef08fc2baccc1038d158e1ce82b68ac30b841e1455b84e208fa2abc0cb049502860ba834d06da0282182c1c305fe08f2145c34d06790a1e1458305050d14361358328892b194c342869d064a124e200835888eb03241f0442f896e104e2598c08881b12cc60f43ff87f60cd21f3c52b07c50e661e786a50d421a64659835908020c821cbc50d07a50d861358324868f0d7467d83d0868b052c0c4816109590cbe67d835c85c7356c1e742d58bf2070215bc34906750ac624983028527124c335426b9966001a129c2050381088e0948026832312cc0c842038be6078e32f823a83bf095c11d4191806a153c0c8820303ca077c06a83b307920b5445781e304d60f3c67d822283c700e469f800b018e31d41f68b8083bf080c0c882b703c607940ef81db01aa0ecc26880350792153c129833b04d60f1445785070a06256c4ab8aef040208542e2831915420ac414982e30ac615e42bd832f072e0e641a3844306ea32ea197c35906ba0dd41b78445068d0b8e375849105c50a4e34b869b0dc2330466982930ac5094e06a8035072a0cbc1298358865f076c34d8cc105c708ec12781988407080c15bc2691add088e1ca82b706b1080e0c883b30792153c111826b072a080c06a84d1006a0adc1b0835902c61a9434a82e3055a0f3c1e986c3088213b42d585330b4e14b463a42b786da0ddc1b882b705ab33c456c42b78072002c0ba80c718d1080e2a783c90766088c1358191040509ae268833f067610dc1e284290ba6140a101c03506ca0abc15880d509a216341ca83ab04a60d841ac865b0d4a1a5434f820305c5094e1b6837102ea31fc22d84748447064412980f101aa0ecc268803504d6088c1b086810dc60adc19d8341078a141c16a82010382192c36184ed0a660c841a6832e856f134401a858d072a0e7428d835902c61a5434f82ad0d8617e41f385df09d613b40e08a2d043616cc10082e50a0a0adc2e286690ac615ec1a2422386ee088a171c69f05c617e415681c284a706441d988af04a50a4e1e785370475094e01a8365055e0354268858d04a60cec1e2850705aa08040e086530c96194466a86c319820f3c1e9823b0a6e10bc221829315de140405386ed07e6125a129c3ab04a50ece10481af0345094e01a8365055e0ac415680d509a216341ca83a704a60d641b086950d3e0b8c32d86a504071b0c2fc85dd04760f3c1e982930a6e110c54482031699094e1b6837706e225744ac8aef15ba116c19a8aad06620ffc696419181aa153c2b0840d082a104c2ab83b303ca06445ee8ab904a633c45e142539a7e2d5c1f68257047614f41fe865883230ecc0f2840b067e0e5406a8035115e2bbc6788ad9032208fc32f86590d3a0ff41ae83590796139429d419183ca255c4ad81e303be076c01a82b103220d741ac844307960dbc27283470a76094c36e84910475064634d8cc10476093c0d981908767102c19f8395067a15dc2ba83ab074e03546788bc31392272c4e389c5055a0e5401a82af0ab60d741ac844108860ddc1b8836f15722f341fa834b1a5a12541d98161028605343dc82f902f5156e01a869f0bf2156a2bbc03502c60ddc1b282228aeb102c19f8395067a00d445785750d3a0d641bb8371069a2b722bac0350ca6156e0e082010ab306cc0d14233877e08ca050c0a1067508ce119851a81670dc41f580b28a9309a40d3454786ba150e2058395067d143667d8cba89d31a641ae422384462f0c55c8477818e34f2111c8af04462b621b0c0350c9e1a6421181c106b213ac100836088eb0ddc1b88add1a7e2e2a22dc3ed04ae1e32200c341072a0cea02ec3eb00b90b562838503040217140e0856305aa1942171c6970d2a1a6c34f86e10d86334c2fc856307a607042e2844104020b8a1f3c52d018609e4126432f98d2088c5e6426b98ea2f74111c2791acd059611e81c3049e076c0cc40d589a2350a069c3e9079d02d6131809a8167004419440a783ca0ddc27640a1872a0d6204dc52d058e1462000c4b309a2000467f8bfa80bb00441e78cd90651000625984d11a8630ac6148583000200d402e83cf0d4a1aac32786990922071411f816504e22eaa000c4b309a2350c6158c290b0600d4135800104e2156411c8bab01361a9435086ab0c9e0ff40b2853d03820fb40f28546813730ac1e7805d87ca0fa40538c08800312cc15684d11a8630ac614858300020794562805d0d56124411d82570a8501761e783d307da11045b18039017605740a84001896630a42c1826b09a200d406a86a30d4a1aac30f84010c9e12440e0823b040205945d58001078e004c58e803f0756026c28380b3016a146a000c24f0002040c08f80d316c634cc0aa815d158a003c1bb805d1812028406b4165840205941e38223011a16020b2c55b115e0cec5628395020b0ddc1ac40d584d60ab42688035079e0f4c1f2845b0882111408286590c3a192c36f823b03820f9c2a482010d8e158c23a84e90b8a2eac28580d5075617cc0098b1c820b0f4c2228441079e116c1f2826b055a134401a86070d8615dc23b8585038208042748bab01aa17cc0098b1d07560cbc283850d09d5035600081050206059406a814d16c6) (ReplayFast.packedGroup 6 0x134427d85028b6b0db40ba81ea89f7179c2f0831706120eac268889c87b71494214431f8366009a0f5ca7106e2296a0b6c58d097600640f5858f02da12f403585e70bca12a4250891911e20a5c0e7cd3d072105b60b681eb0b5a12ec00c858f0b2216341a085e70bca0db427284bd123222f442783310942127422c830d06120c7c25881cf059632e427d431f8bce17941ed8521120e0c7c52941eb8976179c2f285e303d51686674814289f729a41b88a5282db12ec2f385e50bc605b40f5c4bd124905b625d80190b1a163c0b641bf88160f4a0b6c06b0bce1794250849d096612f454a86091231048e65c82ca80d701ac308812314c205b427d85e70bca178425984bd0976130425a81bf14da20740f589e2837f12bc3088123141229840b685e70bca12f425d84c10c522074294851d0c8a289c0df8a6882471684091806b1421048e430886d075613240b685e70bca178c25e84bb11e201ac27a81230b6917ae3158a908b431324436839509f608042f385e31abe189c27a4539806a337430144f386260c243128284871306cc0ca416d80d614e4436839502da0e246af416d82da28444ae85a109f608042f385e30d3e17e427985d48b4318440b68a61142221843014539899216d229bc69d0c0513ce0ed8882856707dc1c74177951e12dc3dd89ee82db01ac31786110942127431c84c9056616840b6817714e22824534863d037f08dc30884fb0bca17840df8a5f0a4e331c0f5c1a10add06fe0b6861114e20ad427d82010bce17942f185e103d615c420584f503b606fc329865119aa33041e7823d0a7214dc46141eb8c2213ec0d08191896a278a0bbc62f09920acc2d0816d046e13ec1008317061218ec0c881eb09e605dc08744f384d218d451041eb8b4205b431c85e70bca178c2f0856f0ae2149c20584f509e6076c1b6864903b6043c0c781eb14fa17ac50c41eb8c2207ac32385fc83d717942f184470be222e429a88ba832318ec31784c9056616840b682370c72179c2f285e30bc235e40c8856f0a4e13d427981db06da192415a81cb03d6283411c85f1031e043a2f8c5e50bc6178443888730be221d2324c4fb0402288401a81c10ca61a74323835883230acc11b862f0992168431d84fb062e0c24134819102ef068428a8177042d0646159862f099216840b6863b021e288401a8a2109f608040c8463b8c5e132415985a102da1844250849d0c75168611b861109f608042f285e30bc20c3418482ad059614942d0856d0ade110422a840b04d2333c52f8a0d0c6b00d418c42b3899218bc18683090566192431a82ca8c93178c2f085250b420b1c22082ad0c2213ec100831706260c341848a271a1200d40e286530d3a0d74323c39510d9191618683090c6a343c16542b38c5e13240b686470c8a184427d85e50bc2128424e886d0566079c0d0821d08b228ac2b88a27088e0cdc30d46478c6a2902322c16d0c22128424e863d821e18ee22c8527096118e626481aa8c6f17942f1851d0a8a0f9450687b3140118d610e82b28c5f18a43114123862e13ec184821719c606cc09142d5806a0b52315c4b3153918a630884fb0402179c2f185e1096613242818d5f14da13d41ca862786da00d40ed82d585aa0d62262c2730972189a087c4c5021d0ace27d85e70bc20c5c184821709920eac281410f821e072c15944c58bce17942f186290396163c45f88c3098a2032314c5e304e6189c26288190b22202a313c5e50bc6247c2c888b88c4b129424e80cb018610a22f4c30d061217a2311c4b3096a28743dd89f88b6b188c2f385e30b69188e30885e70bc612a4250838f09e5187626484b08c33072c2f185e10c31186e2f185e11146234c2c888d08c33229c2c788a48c2b336c0e24611899a183e2f385e10742140a306c65f047d182e26781f700760752304c1e708b1181625483171a7a02da2f7c5690bdd180e01a83588c0322443bf80f70fcd17fe16181d88bfb297c0b18a0c8bf7109c2b845f7872a0d5a2f8c59119ad17be252849d06260c24142852f085117ae22383968bd3031c16545dd843a0b2a265c4cb1a85176e266803d070a0d9a2eac02d03810d9601682b506c913ee2f385e11009130e2f388e30bca23942f188e709f620dc02884e10e9e007446484c3150d174e11688af016d17364bc897b095911d6295845508e9152610085488b970bdc14245c99396271c18d45c787e634ba2ddc37106520d6c1f2844107c1168e66d81c28b0700d40f2800f092a070a1f3c45501920f9a2c0c01309250006000856189a214ac258426f85be08a418d40a1849e09ba000c58301420002234c5a90b4611a42b04001800213742a784b30b0206940d1821301aa0ecc53a84d10b75028605081db0b0606522e1c95512a60c6a2c1c4dd03661602050c583006a0704329869d014109be137823a800312dc00045bb99fe16ea2e0c3e916cd16fe1bb8371157d16ee0cb819505360b7c1428267063602e42c4c18b09460624253840301d50e662c486810d320d641ca8399067d0bfe0038cb30af506460cb8195049e076c11d82ff0381000626e8191000116e609480ec8b6f0efc19d45af8d320d6a2d2c26304911656205833e84d7004413580b28b2702ec5b345838402160a2c5c01107e215ea2c4c32106820cf41ccc40b0731016e0f2805a8b0f))) (q (ReplayFast.packedGroup 6 0x76c2f385e3194e0432050c0a30142079c31180a103ce028c2b840a181ce029c53a84470bc2179c0518a1109aa140c1ca8a3504222614019835d0d36334c66084b10f7627bc052803b00160f4c1e8840b07ca028454583ed135605dc05c8158814317942f1851d0a46153454780a11461029e051806b014e130450a40a7806e0294250858d093a116405180e700d617942f185e10952029c50684470c56043c139861b02e216b426f84e11432174c1c6832b0a9a063c0a2884c814f12842c6849d08b2029c25a862302e216b43dd84d5035627d20b8c5e70bca178c2fe41238bca178c1214115806613a2053c0e7088e1eec25a89e6814b12842c6849d08b2028c03580a7014a28542608a86814b01ac25484a10722028c0738115142225741bb810d0ba6029451a411580d612a4250839101ce179c2f284b5022a251c3dd8942822b0ddc28a40a780d612a4250839101ce179c2f285e3062e0c4c1868309088e29d453c85c306ee13ec09840a38b1a039c035830d061206e408a80a70882111c0e584b5096606444f38a81043a0b2c051821f14f1028e0538441022a16341868309037212d407384470322279c2598a81043a0b2c01b8619039601ac25484a11a7e028c0b8834d0719028e0738447088217942f084a509420db41aa8123066a06b420383370145087e073806b0952128418b8313061a0c241c885c306ee05c20c8c1150966029c0dc806b0bc612a42508317061a079c064821f02de0e440ff81910262163c41f412380d629e41b88a46814f04542c684a1093a048c14b845903ce029c10fc0e700d612cc54a83771a7a25a2053c06b03ce0f2401b80e7006a0d6c34a8cb30d8612cc54a84c5043e16b469e80a712d113160f38325001e05bc4b44123822a01ac2f385e5095212842c1838d0a2a160c08a81b901ce17942f084c50246189a0dfc35d072a06fc19f44c5837208e41b8858d061a0c2425a84b3098a277c2ee8a568b07160c1b681748b0706e42c6806b062e0c3431485830c5e04342e9862b03fd18be03584a909420e44314811503721634262862b8bd234f2314c1150bca1784313c019097224822a1c5430799160e08a81b902471634035830d061212d425984c513e2177454a411582460e5408a834d0675045608a8123072a0cec1a0806b150e039c01a8a4b06e20d6c34a8cb3064a004400789ab1a7e257208ac123072a0cec0358a8701ce11041aa8447039629d40f380c9022a292c2c1816f12b90456547806b150e179c2f285e30bc2045454585ad003e140c25783e10656154447b412380d62a1c07380350246180c1ae8377088e25740b78a748247039c01a858d0942127434a869b0d3e1b0c16985f90c52116453a84470246039c53a844700d62a1c31585910c4e029c4ae412380d62a1c0dc858d061a0c242cb81c30b5a1384545812304e5189e3138d3c8c5701ac54384a9094208e42cc81310c4e073a314c69f0bf21a541fe806b150e17942f181e7151e18ac08a8629151616b400f8551120518ae0358a8701ce00d42f385e50bc612a4250838d14960dc4098855111ee23c42c884e1038518a60f38a8f00d62a1c2f285e3022a2a2c2d6801f0aa21574489853b066e0f941994627856a031c518457182ee28420c8c06b152a07944b440e794c2179c2f080e70a0a134453884af0322069c13485090f7628242f2830d061200dc2598a6d03ce08742b68a5f144e0b2c20583370c32358a073c1910f76282410a897f0062298401b82010bca1784250849d061a0c242598a6d03ce087452f8a2719ee29c422c82cb056a043c0e281a10ca615c42b78cd5081612bc1e980e7066e18620acc5e50bc20c4c18481590ae10a0e21382828bf717942f085fa82a70114063815283230644530462588420f8a304c2c3049917f648f84b9123507ae03581eb152d17c627088248ba7178c09888ed0b2205c228ac8eb097223a227dc58f11e612e447b410d8bce178c08644c180d61eec2f844bb862e0c4c186830909760ddc4a68371097701ac527837312c111762f285e1094a12741898309019203040638429050215ba13cc27902310fce2f285e311ee138441e42af86820c9a147c035051b32dc65d415d8072057403d427599a60f3211cc01909be007a0b6c04903b103862f385e30bc213446778d690a0a14941568201038a287201bc16d006e03840f385ea81c300dc0b680e1096a17ac10e89fc81c305b401b8a850942127422c8a71097a03820ddc41515390386520806b152e0d042f385e50bc6127418b830d061212cc25d84c1096a17ac00c8925123220744fe844508860cec3dd84bf07560cf451082cb0e1e102c21388bd07e627540bd82af1002053424b853101c2226c22d8515136a182469f81bb03fe213a070c5e70bca0c4c186823901ea21dc3c980e104cd00de25e816d0682179c2f285e1094a12742fe856109a233bc28280e70a5a147c29283ab0c4a13ec19e8429096612ec2608037103a068444d403784d20694078819b0bce17942f184a906260c3454c84bb003224942e982ed0b621d6424c870f0e2233a422e8275051a0a3c43b879304ce063c06680e1109e00dc3e9462599de14940dc86228c2307cc0ca46098bce17942f1885f10b6137c270833b072a0b522fec06b096633dc54a45f1896a27c227dc5e70bc2) (q (ReplayFast.packedGroup 6 0x2ec2528313025601ac25484a11a92035c1c640718142024400f80e50016031c52080c9150a02ec4da8d73021e01c4093812d0cbe08ec127853501262a6a096c0a70142039c34281750166296a093c0a101e209a46b7825a821f0284078801f01ca002c0648a85018e04d407385e50bc20c4c184810f006a00cc510899103a6075c10584af08ba0a0412d856d037620a2087c4a5062603c400f80e5001602ec09580a1136a04440648a851ae601ac25484a1021e0e3403680d68223029c05085b4821f029c05080e70fba1dd4086c0f304d605d452d40e5814e0284073806b0952128418b830d008a00e401f8a2103fe0e4405b812712da2644071c1e50fba1cdc06fc087010a0b52048c019014e0284073806b0bc612a42508317061a02440058045007228840ff8391024e25b40f2883e8123178c25284a106260c3405d80c9018e26d45428a410122048c54d8267080e095c1f6886a81232a1407885e3094a1274189830908522a7414284150aaa224a00fc0f1093a0c240bd803f0c2e03c424e830902f600fc69b801f01e21274184817b094a0c4c095834d00d612a42508ca5012102ae0588022812305d400fc091003e03c424e830902f600fc050806b0bc612a425284a106260e3400580bb0192018c09589b5080a07ac3c580d111bd02a626c82c903ad024600f85e70bc61f54078849d061205ec01f8019014e0284189830d0016050409f80c70176032403187cf0f7e2904048893715222a1423c854f0246144416682670f61007e00f82d90155007e078849d061205ec01f80a1003e02a206cc551153902ae05080f1093a0c240bd803f0153002c189830d018e02ec09680c900c62a1452080910246099c033409194822a1407884a5093a0c4c184828508522a7413884150f6d019e25284a1080e2a6c29985350f5d007e078849d061205ec01f84a50626007c69b812a803f118c078849d061205ec01f80a70142039c03585e70952128400f839100ce14cc24b8709043202440a180d101b20ddc3c3877909c21dd40c7800b0ee2018c168406781e21274184817b007e007c69b806700d612a42508391007e0284073800b1aa6018c0938093094a128454d84070a6a2192049c1750441019e078849d061205ec01f801f1a6e01ac25484a10722028418b8313061a024c03381ff0372002c6a980c700c62a141338a411522048c3114093814225b4031800a80cf039c053837701e21274184817b007e02842528313061a002c6a98195018e018c54282671482048c2148a9d082a130a031c5e30bc2050409f8d68803f118c0aa80a10096050c3198219102a1c2424b85310a6614d469f80f1093a0c240bd803f014e01ac2f384a909420c4c186801f00f60e34039809306760cac031811104cd018e2f88868803f03c424e830902f6007c078849d061205ec01f80b100e9007e025807f0bce12942508313061a01bc65480c70192007c1338407015621a200fc4a509420c4c18680c70192099c203873e803303c424e8309003e02a4033817b00320b64031401980d612a425080a7014a0e4403f838d063a012c00c801f09c2028407385e30bc2175c07180710ece037c0a281830866050409f80c90772073405587d11ad2043c0f68a85088a0fd2071c5e10f5204b4654406380d612a425080a7014a0e44071807f0096007c00c80a102aa118c0a186330432205438480ab092e14c429980e500de024c2ca806281cb178425284a10eaa05bc20340e380d612a425080a7014a34fc1c840a98952128403580a7014a0e341c8804b0032007c27080a10bc21294189812b069a033419e83330152038c07280df05b2118c0ad82190e12125c29a8d0d104d037e68687a880cf01ac25484a1014e02941c8804b0032007c27080a10bc2175c03380df0ede1d9c3bb817f05b2118c0a1806f0c660864674871f102a1c2411383b90156125c0b38169060615f41eb40df80ce01ac25484a1014e02941c8804b071a006400f84e1014217842eb8183053210cc06f810d02ce05a4098814505b2118c0a1821919d20c0c28983d6828b1ea40378728826305a421981830952128403580a7014a0e3418e83910096007c00c85e10bae089c1dc81cd021e0fbc40a80ae821f118c22f87c106561f2a086c31d00961f7c3d2806f05b2118c3998143039a08643f887090656125c29987fa81bf019c03584a90942029c05283910096006400f84e10bc2037c3ef87a500de0b642318733028602ac40a863281bf10cc14c81830952128403580a7014a0e440258019003e03c42eb80f501ee07a4031806900de037c11383b90156184c40a8d1b021a14042598184821b16cc2d883d502d60fba06fc433053212a4250806b014e02941c8804b0032007c2f087570e520b64231800b028613cc318854f1a3612e427740638952128403580a7014a0e440258019003e138405085e1094a1ea442382d908c6050c3198219102a1c2405584970e7614c4299853500c62114413800b07b2037c20340678952128403580a7014a0e3418e83910096006400f84e101e217942f185e100ce01c403687df0eee1cec07a80f7039a07a442388330bde0cdc19585451086026442280870a66262a06ec29908660372053c06b0dde02840358cf7152d029611c81308147179c2f180a31072212c26f88488147) (ReplayFast.packedGroup 6 0x134c258401b8352065a00cc01b01422a4400c89d50bd612d42fd827f13f9006e00d800b005200dc053801f014a0074073806b0bce17942f08317061a33b4268850519ee22bc0ff806300ce0ddc478883b03ca04b2033c0e7014e251c000896880c70e540318037062e0c3403581ff0402029c00f80e706b20fcc34f85f90972029c4ae8a1100cb07942ea4063812600de00d8d6a803f006c25484a100d6073a00ec01b0016011400c89bb014e039c03584a90942127418b830d061200e401f8391127e07fc0bd860512e20ddc071401b8032039c053806b09521294250801b0722030449f80c706ee26f406480bb1386007c19a84070a3e048c67c801d13a5007e00c89931386029c05285e5094a128420289bf00ba0fac20588dd00c6154c4e9401d800226ea00dccf10036006406089bb137a006407380a70bca17840b78d3f1386264c00089d30a4a15bc031812304d2102c22d89ce8037006467c85250182274c3dd84b71371006600c801b0bca178c078801f003a00dc489401b803e0074053801b003203c42f385e509be243c01bc03719dd007e088801a803b006c05380a10b6a029c00d8239003a157c20884150a9e11f4073837506ee0dbc00c80f1014217942eb831706260c3418485610002170c4988a0d0d7a0b1438a801f050a1fa417884c6803b102c050801d081e01940f3856115390196542806315010076050840b003a029c00d823908fa039c1ba836f0bae1af438a84be803b24dc03189348037006c2b0801c80c717942f08d22803b03c400d806b0952128400e838d094a127467b8429051500de252849d0a560f6a00fc49d061205ec0318ca8803b05d400c801b003e007405385e70bca23c41f98317061a01ac0ff80e7094a12841898309006a28140b78d3f141a101468183eb11b9007600d801f003a281407380a7000233dc52b401d814e00642f385e511e20fcc18b830d00d6006c00f81ff01e2129424e801d067a33dc0b78428803b029c05285e70bca23c42f188f70682007400883f3062e0c3403581ff0096039c0508ced072a0cdc1ac88e50d2a157423e8cb3097e0c84387871108be10ac67484610302105c3e383cb00ca3514475401d81ce0c94340869906b20e54676401b8032039c05380a100d6179c2f285e109521284033838d14b623c41f980370682006c0f9896d005e003c19286810d320d641ca8d4c8037006425484a100d6019c1c68037014e179c2f288f107e602842f188f7014a24dc18b830d03fe012c31588ab059e0ba454885e509521284035838d0bce23c405380a50142175c288850f00da1c4c38b8815068602bc3a8801d0036204c14a878880db12cc24c40378142179446580371521019e00c80f1014e0284073806b0bce17942f184a9094212741848a91006e0d3419d88cb11b223541ca839109c220c40f9806f075628843a5817b13220b5404287ee803f006407885e506260c241628cf90a4a0a1444387bb0449006600f806d0146019c06c800b01c2006400f806d0146043403380d901ce029c69f80c7021e000467b84a5062603c40958019003e01b4051810d00ce036402580a10bc61274184842900e20a1451e89b101ba0bb40988139026a1e3c07a87fc82731e8c07a8764826b028416c8463028618b4385849882630bb423e80ff01f6138c3b6875f0e1e0b6423185a081bb0434025806d003e006405085e301ba11f409a81310fd603dc3c041358f3a03dc3b0413181420b6423181430c5a1c2c25f40dd91261edc3be845b01b9043e4cd810f025b154450e410f86120c3418983171a1228342f285e10a4a18dc2b7856d143209a4205845a81b3043c00540678032028403381e701b214ac67c4067825a019c048c52519f1019e09680a300160434025806d003e006405380a1094a1284189830d052e2a140488d3f018e05344da8a41055a048c54d8267080e019c1f682570b66335c2d881430fc211e431682f10e16131a096c01901420364051810d09b20b24093c1f303ad0436051801f01e2039c03584a9094a128424e831306120e44005810d024e0b1467c851f0a56149421482850f76089405d812b080e0cd425d877b0fc603dc442412780d612a4250839100da028c0058297003e028404880c9018e02ec0a68a85148226d4156812d0cbe08f411f855b0a6a09a454e83af1535043603680a30016007c086810f852e17a40a6410d862e0c3403581ff0146002c18980c7017633bc28f80e584ce0662070c0c908aa052a051c06d003e00a401c80e5008a028c220814d055a0b1c07385e70bc20c5c189830d0612024c67684d10a0a0e5410083590d361a7c66085f901c207142ad8d088147007c01c80e5062e0c34035804503fe12a425083910052039c05380a308aa024c1ad869b19a633dc67780710a3e0f441e983e5082a0cd46654093814e039c1bb8947000233dc4b4407181ce029c5408001141901b603680710276178c2f081391ad101c603685e30bc235146a58d6880db007c07880a70142039c2f384a506260c2404880e5001602ec09a80c7025601c40ed84e100da00d40198a211322074c0eb820b095e0a0412d845d0c0101b604880a700e2138427281db014203c400f80e50016032454280bb136a1294189812b1ae6039c2f3809300da1fd40868786812703c400f80e50016))))) (q (q (q (ReplayFast.packedGroup 6 0x4de09b807a862715d411e42f385e60c4a18bc35106790c4e17a81a681f708ec07d80da853f0a7c095430387be0c0c1f1417b85fa05ea186c18b031203a2184cb3709662cea181c46508110bfe1a7833a85f7032c12442f985f212dc2598b1c85f32c8c178c4b5169d0bb658c84b516810ba61d08367027704ec1b542e78742073a03cc07905550b7e1b6834106c10a762ec85ce80c700e403140bf836602fa0d6c10d035905c617a8170826304c40d3405b805a016a0f5c29d03d5048e063812280f300f403c42dd818a189203bc03d00ed0446061811081c7010407141538586054a16cc0450bfd012626d8048852f010414b410f808a043a037c43f00dd02a602280a882db136c0b642d58a5e32b2168c52f0aad0aa6154812a816f0f0405b404980920da2104c209034d09fe13f81a6859f08a410b41a184560bdc0d08216859b003c28642c58ba216a215cc527083e0f8a155c4cd007a0e141b442a380a21ef2150c18703120532021c04304dd04e609c835a8537061c18584ab09460c541c881ff0fb9073e19d833f0682102c0e742538062094a14cc4d50a0d050626d8140852f135410881d8852b0cf41de833e852700d417f428d805a07941bb828c82470b0c0228261048e092c25785ff03ae065c11482f703e2048a141c65b0d4a08f41e8824f04b70f94077425984c6148c2a5412d85e60664096819684730fac1e8422585ce0ae4149817281030894040423393ee12d45464227818e3562112c02903db06340c383ab0131074625584a3071a03fa040c081048608e40e8802b0066253a0e8c97d005e24e2068c18903161dcc06887a681030e8404040ff831a062403a408b8622061c183818b02320a0c08d4081831a061c014809903da12ac18a808103a2260c01589590bb6146c014810f01fe28bc188830b062a0c1c4f584b7151a01ac14085c904da022a0e8c081005207b41b3836d044a0c440c6818703120c2c2558315060e110425a82950056089c4a081d10bb6115c4ee851b13f6140c2e285950052017412c8997055a08ca113c4ab062a089c1b380ff041a096a14ac4ab062a25cc07f820d0a36096e27881d481ff08342834081805207b41b3836d044a06340c4844101fe074414a825b00620204507425b8882089401481ed06ce0db40c6818901fe074414a8983010312cc258851d010107b60c681890052136c1b1827300ea03fe12d8945006224e2041c415199d02061e481870312062c0148273131a00c450d810f14760a5c01480311436043c253849f062206340c38307031610a414289d10116020414c808303da03ec38c4081831a061c0c5808101fe07b214cc18703161dac07d87f8811706340c3808b0e8602043f2408b831a061c041808b0e590a5e0608149055a046408d82690816333a14ac29501ce285c0188988852b129c24f84ab094617340188a0281cf000c07342798b5a17d212dc02d005625d2119c0bb02910896014822504de089412d802b0465096e12d8295044909ce0c68187013109be0c681870425043e063810e84b706340c486db044a06340c38189005209cc12d826f005a09e414ac31106160c5418384530b8509be137822484f301d41af809884e70894018826f88a6282a12dc2250467114c4c04225844a08cc121c243006a00cc4ba4243940e00c44be4233844a08cc0178033127208e60c681890db508ce112818d031225f401586db129d089e106851b0a0d0896112821d044e00d40b78a0a844f05bc52e421d843e0872112c18d0052061c110c211012d04ce0c3818b018a04ca10fc035005a253a10ec945005e281a10cc31106160c5418385c307d6252a03cc18d070a01e2109c3a50131082e0c38189029102561e0809483f70a8c14d81a483f307f40cc41f7829211ac05641ed8e6203d438e41eb8536065a0f4c43b086a0cf20f3c1f903f600720e7c3cf19b20c9a0ddc0430375073619f85070a12134403641cb878a16dc28d41bb874a0d9a0dbc3e501d506b60d983890ab20ecc0cb8213017e006203bc38503fa01da05fc0bf053e0692093c03b024d02fe01080bf063d019e0f9806683230efc27e81d503de07d428d406783aa075c0338170812b08b404a80b681cf0fa4073418f887e10f4199413b86760cfc241813a830b111c601418183ea13e20b8c1f30c22059c0b8819882ff111c1a34177808a075a0bac1d703aa06540cc816b05b605d20b8c2db02e105d617a8171845600720b5c199054606520b4c1b7032d059e0f98611054606620adc1b30285056610a81a6828b11b400f4143832a0b7c0cb411d884e04720a0c04906cd04f626a81d6827710dc01b413999f60f4a09ac6810d323592098c1a30262076203cc1f705ae04f403c413183aa0bcc096c29d0259045e17c8117091a05ea096c22f05ba0072091c29d003904360c6818b021904460c3818b04f1043e0c3818905860522086c1b30041041e0c4818b017a3412073c0d90651038e105809681bb00c41e340d999b20f42057c2cb0291029e27a84f705c211cc1d640a5841a069a051c5050a1608cc0d140a18a5a092a049c2a1076d01c621c83b480df0aac1db406d89160bec2b583b080d7109c19f40678076075417a81d680330064137406380320d1201bc019020d007e00c84ac803b0c6c00cc019003a12bc307401d8032) (q (ReplayFast.packedGroup 6 0x2b0224bc0c7180511160638bf687970c5c2814131841a135409840fb83ce0f240cd80fb0796030400483f2888700441f581ce84a3030412843f38742134c174833f09620c1c18a849f094e010c10b84290aca142a1e5c4dd063a0e4e26d8392877f0fa40e7416182c201ea0dec39500d503ee07d81e7037a0ece25a83ae837b06f406080b30d021a641b883eb0d06334c1ab8447002215340e78399096e00d428783b3013e2c421d9c09105920a5c5874251818e2f22112c0c7176906f61f580110a06073c060800907562c2c00a80dd09422ee410a8ab681f7079c07d81bd018e02ec27b41bd83ce06f407d837104da12dc25a8225006a0e641f4825104aa0b9605d8b9e84ab111c15a83be84a302ec67b80d5174108960f38017037a03ec25a84b7044a0f2c05d837103ce002426a809f042a12c412a844705ca1474582825115650b961728003001e0ecc1cc42e58926153401780e71549095618e83b70a9a2c1a128c00f0a99089605d8cf71739086e05d8b868307031c05d8b888203031c26340fb837a0dc400b801107d602cc13582930cfe1a0434386830c3e18fc34c84230922334c1ab8447088611140e784b701f60fcc67b84ad04520eac59d40fb87d6005c13681df01f608fc127825504a2065c0cc82250352076c080819f09da13ac2ef818305ca125c10d85c6895b031c62043f3818e12b462141bd837a12d41f941bd8a8a12d400d80c718d5006e008801704da140c3218491078e08fc11d81bd049e006c0cf4545802e00242a28407096e135404f82150962155428e846307d202ec5558aff001e12822aac0bb1729151606385448aa714a467a4545896a151463581df84da140c24881de8a8b12dc25a854518de154c6384545896e12d400b800904da140c3218491047e08ec156824f032e06a40cf82010aaa151462845558012154c2a28c528aa7147425884d5189902ae1d48009037602aa10ac2150835154625a8c4c8a9f12dc62943bf847e333c32f840b0d3a17dc19f41e783ce0efc1e945438176269a1dfc1e70a860efa2a6c033002a124a2a5c4b71925150e06481e70a860044270c00905d20b7c021801313010b7e00483a109a6138419d82df06cd150e1c48011002e150a2a2c4d503b1150e6428371092600d40198c55013e2d1a29ec6530cbe05921c4ca7302b6307a114c52d19f1056e0ad855903660e240d2819704520bdc0fd801c8a6b0c1c188828489b313646a141e783ce1044153848b89ba002418e81b30345104625a84108347068c10681428837135403341e78836079a153c009021a0ba210ac1f300e5079e064801109ba002418e84b50966079c15381b3028507361d58215039a0562153cbe91826309401a80c1018e0dc467b8493092a2ea45fc8c2700260ad458d81c503860eac10081e5195e2b0a0f3c01109ba00240f384d5014a083425880a30262159c53f41e79826030404f83711752122c58d4143832e06540a181a5034607ec11481ff05ee07440f340718a96151415380708837032400484b505d2134c20d89e485d3134c17445338d3e32ea28dc5ab049e152a1b1c0c706c514561b883eb0731144e21382ea86df00541b74511818e10f2287c3ab16110b9e00883eb05cd141e66d86548a0b0ab411f450380220fac1d14501896a2f4a27ec257040709b410143d9896a0f6227dc4b518a913de25a8b8089eb09b42bb44f38192031c59a44f189662da2277cc2b09d312cc61a43878966316a1a2c3870689139625a8c84816312d463940ab816202ac03a834f0985138e1f88b7289c3002417483a101020daa1d4c42507520cfa26fc4b5172d133622b82aa898f02ec5b644c587562c4a261c161003d0d7e1af832881b7095c06d80f9047513061e383a2897f10941d3833e897b115c1b444bb81762e12193c327097a14f2108c3eb002208421abc54306ad12b604f8b3c89532fdc252c4b518d509ae019826a86df17cc1b744a186fa00ac286449d802e143209dc009027510ce2198b90827f0dc409f4499874210ea246c4b50b2508461d581ce827f00d41cc409f852e08441d5813f013d122e019858081f7004402e83290d0e11ec24880fa88f302ec5af446d81762bfa235c2f7042d118e05d8b928277010c09d441b80120434174439380120e841748367094612ac0c4818d0db60e4a1d1c6ab0d0e0caa18bc01301b906ee20d8316827706ec1d1813a86c702ec1b1446187da0f4222fc01107e214321dec0c7077911760608bb4887f03045e1443d81822f0221dc0c701762dfa21cc0c901822f2a219c4b516bd10ae06080bb16a5105e05d8b64882302ec0648b60880f02ec5b843f5856a07121dfc0c9077d0ebe05d83ae87e702ec5c843ef81762e621e0c0c907810f6e0648c5687b3032464243d581822f6a1e9c0bb01922e5a1e5c0bb16e90f160f281c2878303045ec43bf81822f5a1dec0c1177d0ee60608bc48463003c0068b6e816f08c405b43b7876e003c0068b8e876f2b840088ab4874b0fac1d243b587d60fa45cd43b387d60fa455843af81822d5a1d2c3e916f10e2e015836086eb12d4648436f8ca6094a1b1c0c116a90aa669f8b80815702c405582a900490d7e2d78680868b0e2c00f43438d0a3354195c587064d0bc625b82f0863f108419e431b854e0eda039c189031a01ca13cc44704f1) (ReplayFast.packedGroup 6 0x1de051800300ee039660d80db8966305203bc0a3000608dc02e815b019a01dc0558517186501de0ad83eb014608dc00180b301e20a1c03b819104e2105406d845b079e0e5435584910476093c0fc84b301ca2fbc55d84cb005e05fc5f940e581ca0dcc562419180222fc4221850307560c5c17c407780ba2fb401a807682b7028c0ad417586e62b1a0b0c0bb0155056e00181a2829f017464d40ab863a0024267814303ea02ac03d40e587d6004430186950d3632cc66985870645036e1f58011019a0c7419d833f0682102c21b8429079e126c24186a1080a32cc445888d06aa0c8a059c0a3000602cc0ad84b701822f7a059c4b5096603045d840ab8962128c255819900e60e3c2a084f88057004c1e340038322000c008802b09c2000c173802a814f133c0d5402b8056029c05183d91825029e01580a30166029c0a78003019a08dc31c807b09f5029e0598639006a0644001801119ee036c15a80ab1846095c1f880a70711036e6138c99002e13f2059c05d0322000c0088cf7192e308400b80ab07b60174004809f042a2d245748033016502ae01a82b5006d029e11e865f0cb21a141fe8326805733dc0c880030056028c05584c90c72110c06d80a7098d036e00884430a060eac18b82ec8157033407884c901b600d4019802f01ca02ac0a1809f130502ae5078ad101562ca2072c009096a110c1d582a70989036e31c80db0992004407284430a06077c1d580a704a903966158175193d036e1f58011096a140c098847b09220f1c06d8c3680f7050c0fa830b06220392015c0030322028c03b805d00120584015805d001200cc017807b00ba0844595402b94c6313c20d809f15ca00ac5a1407b813e01ea03bc01100ba110c28183c7075601da0bac0170751058602e80350036305a0acc4b515cd053e4f28be90287133c0ba40b386e6124a001c003014610441e940a78012029a03dc215154501de00b8013163d00de00b84f4800702cc1d9800f07aa02ec00181bb006e063403b893c800702ec0c880b307aa053c25883b30176050c0dd800f0006149418e807b072a0e741d3815902c205fc051843282c302ec00489b3003e0d140fe816082b3000c1db817f155501ee0dd80bb00120cec19f8341069e102c21283cf0d4232cc190836d02b207f403984c300f5056655684b5035a2a9a0a7c3d5096214741f480a3091a0ed20a1c3b3001e12c405d80f100120bac1d5856902b209cc055814e816702ec0594131868e073a01bc00902620cec19f836b06ce109401b413b87d20e8a059c3d501660642098c39b073e007c1c1844f06d104561b9839881670024059813b05be0ba4009896e816712c4292851d05ca02cc5c883b5088e073c1e8839507561a9408a8b00816712c4292851d05ca0d5c0a183bf016612d40984143879612d40a183a9888e0ea21e5c0170026028c57c43a9878e0ea21abc51d07560bac0e7856907d2056424642e585ca12d40518356826311e40198af8816700240598131006625ba1dfc3bf080e0e9401981cf07562bea1dfc0350062118c1e583be8753357434f854681570ea40dd834501550f5626483b380ba028c1f784b5082d0cae1f4832a875f00d415a85768323064400883b3014610aa197c447056a337a0c8c0c10321086e2238035065e08e20c8c45d032212d45eb4175801207d40ba419d8a4a342a0c8ccf708ba13ac258851d03220b9c0ce41b1802a0ad40188506833b04ec245821a832312d45f083af0a0612441ea819d00122f5412b823d055a0ad40c881b0833b17e4223819d04721a8465983eb0012271c5dd806706520dcc55c44eb88ba12bc25a861d07a906762488035056a0f1c11f819d03891376004813088bb1374258851d19ee017400480c1014611745d6842b175e2ecc2818257092208f415682b5174a06460fa81d6814f06440fa80a703311376257805d0182028c30e8bac89b70fac2218347888e0e541a343d580ba0f52263c55117cd11760608ba8844b117406182248943027c25041cd818e0732250c0c701762bf210dc0c10435029600481310a6a0292245c01505bd11b605d8b9c87970eac236436f80620dba1c9c5ab0b2d0d5e05d8b6a843702ec57b41e78182031c5e340fb818e086a02ec05d03ce0b9c07d42a792e6019c54f40fb80ba137418e839303ce0f2407d805d054e002417483f30172265212acbeb062e2c720adc0c11755017605181e701f6056c1b8805d04aa10ac1f58399006a03045d2425583ce03ec0ad837100ba1284215415b8146056a0d8c0c11771056e02e80c1174d017602e815b0362028c06381cd06e202ec5ac803507320fa42c980d503462dac28e844704aa12c41cb826908160a162b984ff067d073605d8b5a8363056c02e80a306e2135424584b107d2164c28e81a2835f10546ae41a3817613c45b1415b80ba050e05184788167002409880bb1349028e086815a80bb1374004831d07960dc426380a3028606bc0e5837107d602cc34086990d06334c1ab8447039a0e6402e8035006610545968cf7165d028e06380f109ba002418e81a30262029410684d503620c1c14280a30ace12c2263c4a107d6110c1cc83ab095b00d40198b1289430fac245c009042a027c1cc8033005e2a7a1e5c48b08860fac00883ab1632004c25083cb17cd128600482150942))) (q (ReplayFast.packedGroup 6 0x35e0c6818b01ad0d16229845706450aae19380c100e625244ff8441030e062c512837319761a6c669811b081604cc18e8a29055626741f583cc8487128c2558073063a0e3c5128063129227fc22081870312052412182ad0b360d1414684f9146501ce01c8069831a0624039806900e902be01f80ae869f277425a8a48868f018c03e434586160c1c2cf82ca866735742f984410cbe14141504327846e0304086808a8647061c0c4830b060e0c3c1658321808e052218dc37308bd0a6e25184ab0722018c0c6837706b21a7c0e881e50e6e037c14d41d1933200341e3408f94ce269422f8a42810f06340c381d1010e0c6c02c872b011e1cd218dc18d030e0624391808f0e41021e0c3818900aa021c029879a83a30c6c02981d0863706340c4873900b21c9a18cc5290a4e149418742cf893e061c0c484a3061e116406382a7807e052a031c10d00c508ce25b8232848b0b1c22a82a0848702bc18741ff8182052a0e8c18703121eb404287a080ff14ac6854063830e0c2c18a818b0636041c063807f00c607fc10e84c90c3a33c4354852f0a4609141538119007e0bec4be896f131e260418c898880c7076c253849f031a061c0c484ab007232a403a8063029225d4190897c80ff0c6c06381db094e127c0c6818703120c2c2558315060e01fc12182cf03a227844eb832703fe00e403a832300c50c9e183810706160c541888997093e132430e8cf10d5214bc29183b113f627944f9806106330fb41a34245893e128c678861d08b2091415041d186360c640c6818b0a52187406b830b062a07fc01c81d086470524190c36d08820ab4147431b83b60c2c18a831b026602bc01c81ff099212c4293852b0632275c4ec89f713f625044db827106c90c6e1878cf7063227dc25989ea863312d425b8a8c861f127c18584a3060e0b2c22c82a0861300fc04b42a7893e061c0c484a3029611641538d0a815f061c0c4830b060e032407080ae85f7129c24f852f1a750bb60c68189001201d2173c03900e90b964c483f112dd0abe157802285bf127c0c381890946052c0a482c908b10ace25584a305660e3215ec2650619040e008800f127901a603481fd021a040c15e831d08a6074215ec00b0553001402e8a7682070c7415482df057a0c740fe81d10552040c16f81db001600144f28a0b1302269c008836e85bf061c0c480e085530a84253849f030e0c2c255830705510af605d82ab894e0624251818b061a03ac132840285530b2c0638062854f127c0c38189094611642ce8148854b32f4301429d800a032452e41bf99aa1a740df418f8a520922037c18f00de0c6c0cb42878a461692137c37306bd097e1c083c3089611bc11d4255854a0842050c2bd014109461eb8431089108b60638d50841f08b428441f3807607cc0e942038a46098c10141a3841e068a11dc52f01960f820c0c4cf0301089610d8c07181a0fb45ae421b843617045b0421b87e20fac611421583e2097c0cc42118a5e0bea103c0451aed080e096824a83cf00bc1b9835a83bf121400f414586660cc421a8144839f0fa4271419f84d2067a0c9c20506de067c0ed81a903250736014800a835b11f414e4103807a09ba05fc30f017d02ce02380b281db040c076823a8357081418c41a3840e00720c1cbf109662faa0b0c4b51915055e25a8c5e823f12d465040ed849e047c07640678076019a0a1c03b0429040600b820281f716ac2fa40f18b7a344206cc009020102ce26b84bc8157111c06c857a814b147467a409f8a3a020e66082d3047a146c2cb407b84e2020a03cc4c909f100161e480c70166000c002800f00f100160a180b30006055c05280f105ce01ec1f58503013e02ac0028c71096e1112002c005078e00cc59d84b71629001600280170262125a03dc0cd09b201ea078c0a5034602cc0ab835302c102960a1800301f60d8c07880b3014a12dc0e641438166154c0c1800f0166000c03cc1ab0286058403c89488357003c02e800915b628cc20d41a38886000c1d08510830702cc0d184cf096214a40d580030306033403d4183899e12c429481ab0122060c25d83e9039e126409880330941068e059855302af000c02e8157000602cc02e81a317fa077c00b81ad0066027c59c41ad80ba0f1c28181ac83bf01741dc41a38006017451984dd016506465bd84b316e902ce06380b2826f12cc5a0409587d204c2012c09500490406155838503fa04da059c0a3020202cc078800300120fcc5fb81a30875040605980030322040400884430a060eac593801300660f1a0c8c0b3000606420d6c0bb1705064601a819100220fac221850302620eac18b8b3d19ee0c220c8c0a3039a005c0ef81ad001e06420efc0a3096a07320d6c035092612d41b9819185522b62059c0c70006064422183a1016610f20d1c0110886140c1d083ab187a01dc59940b3887e110c1ca84b3016633dc0f3419180060d8a0abc00914660ba463640b3844a086c128401b806617ca001c1570036000c25b80b281a3034441241578146055a0adc40d1849055e00d8c1f0036000c0a7c4b31849037625b8c5a816712d464940ab81e2029200dc01b0006002417483a1093e129c0ab833e80ef005406e401b816601dc0ad84b7019a12d411b8003029e02ac00d8c5e829f000c0a7415b80ee000c25b84b508d9) (q (ReplayFast.packedGroup 6 0x6340c38043129e031c04bc03f0116026404b8441072a080466f40e3807201a2061c18d0312004417381071279015e085831700da015a044c1db0b4501b626983a1008e0d9a02bc69f006206e4004818d0312018c03e896b129e015c65d835d06e20e544af84c90962022418c82fa80af253c343818d03161104223895304760f94157404d8012042c0c6818b055a0a842208081009a032c16882d500ae00e40228119024a027c061806d1272041c1318103127a258c1f883170d0e0aba036c009055a0a8402682d105aa015c01c80cb008a046409284410102027c0618063001e01b41b980a70d3e033c083826305ca0d7a067c317021501b600782ad009a0b4412782d50a5e032c15080810216129c0c6818914de25f4009810704c626941818a6700da117c1f8831702121b742c8853e8187018c0858315129625e452181071342003418b869f06ae043423540a786e632ea04fc10b140625144ba8a0706e6004c1ad869f020e074202bc009055a0134065820a809b0a8424f81870312128c22c80c7064100260c38189001201140268057055a052406480838006044202bc009008a002c004804d00ae0124040810b093e128c17680c90176051c00284590222040c0b68037041a2792024c045030e0624024829d029501ee0028a5c80af013400480450622061c0c4830b062a0c1c02b8081005e052c17680c900e700142e14057809a0024022807300ae00440348d371279015e004804500e60d4c026810b031a061c02b837100f601a44a48037047e250432f80e30be6004c49c407b80120114026806902160c2c251894912be09c44b380a7075a0602039c009009a003c1b98057821a01140448311060e0a0402b810b13b201cc00b8cbc80e728fc1ad818703121104223814b019228a202bc10b030e062c01b89fb00ae01cc1ad869f078e03e407e876880e7061c0c48441088e052c06489e480af042c0c3818b047e1f8c3bd865f009f03cc2f9404d801201140858089062206340c48307144601cc521807b050227741368083013e0ab401b80751296013c3a0804d0f69013e0c6818900ae013c392409f893e061c0c484a305420a440a44083830e0624040802f02960bb44a5407b801208340398a43031a00240c380e312f200cc52c8a23093e128c0d3826900f6116452282a1088e0ab40df860c80f70114180407380120e840a040098012129c25180cf08120c2c188826700e6020c19183070596061c0c48149026602bc01c807b127a258c4a5896b013e251203dc07b0185033e039808306460c2c18382cb030e06240a48133015e00e4186824f019e030c00781a1821a0d3a067c93912d6251415a823d0cb604343278655128101ce041830b060e0b2c51180cf054202042208189031604cc0398a25129203ac007837307ca0d7a067ca23001228dc041830b094e0c442518267081226741f880cf026601cc51283731291020e00480c906160c1c16584a70622128c20181110176099c0d08a511406296452289a1056a0fb404141a1800a29ec5418a0b0a86027e15a83f10107095c431400986160c1c1658311062a06b4191830f05da02ec08880090b8600144a540098946129c202800900f7003c00689a0801300240c6818704260a84040807b03b6000c0858a0314b225e415a80130b4501ee15080810882042c0418a0314b225e452282b5002601ec0e3809f14a9020e15080810882042c00289811506282c0098317056a071c38085970342020c2d58a77095e13e2088c111144506b6185830705960a8404084410216061c0c480c9029204cc057803900c607fc10b80c3144627fc512897706e6004c65e8cba8187018c15080810882042c0618a03140e25d41b98013197d030e08582a10882030c52c8a6f131e0dcc18b8532818706340c482b5018625e44be8373105a0a8c3a340c3856a042c1508081088205f400985f30bda194c32f86ff0d32070c0e28d210ab608f42cc81dd03c208040d683570186107c5354217801e003467289a083ff0c2c18382cb0542020408589391292252c4b58945002607fc15e810283ff0ad408585f30ca6197c01b81c51a4215244a041a186fa079441640ff807a03fa08cc0c9023106060c681890956128c36d838f030104ce0c38189008e0d140a5410b81120c441858315060e04340854119830e062408c40cf8312062c43287c5019e1e12034c18d03121b6c0344125830e062401f81488233114c023814a8217042c4db411383ea0652085c4b50b91041601781048113022408580c1022504460028a2882170304044804502660b7a020c18d030e0104110408b830e062415340898222018c0cc8195018202241508327030e062c08c8241145e042c0d0808b04fe12cc51d41118112061c0c4804703fd030e0c6818710b21fb4042874881130aac08880c31b11021e0c681870312021c0928089104601443d54089810a02243f941118556030c08880810882127c0c3818909460c54183818b00c604cc22c82271ace00fc01c827d0236085c205835504660f941b184b714fe286c4c6896706ae09d434d4357810211041ab4363862a0c1c10b89e512e6275c4a083cd0d4a1a641ab4233888208cc4f289d712820e5c1b68373066a27721abccbb06ba0e54043435594d612dc4f042ab864e03041a282ab1446) (ReplayFast.packedGroup 6 0x12cc565408f833213e412780fa810f011426781f50226075c0ea819902d608ac043408b852a007c0af80ea80a70cfc14a8052800f001c1434089846a083a043c2db05ea0072030c599038a17141008060810b104c6074083873a007a040c15f01dd01fe0e78c4507da2dba03ec3a5189101ee01a802d158101d605c8129023501ce29284d1058901b624483310776019a003c007040501a600381a280cf001c0a24063800e019a02dc00705d10166003812280af001c0964055800e05c200cc0070031014e003848e803f001c00f401d800e0072028c0e707d20d7a027c0e707d233f2026c447027101260038465080a107c14a81df067d010e2598c3880830d3418f403b8a4e33d2004c41f07cd001e06b8007001200ae0638d88801300246c480068013001c08c80830341001e003818d031212ac251838f1a4a0acc0314007801202cc004802b0a5a001c521810b030e0624113810f058e00a401c803f1406018c150894b12f2027400983170be61a7c3298357040202240e0402b800e290c004810b0076252c017804300c601044bc801300560b2406480bb054229144d08441001a357420a809114a9010e0038a430076252c024804d0086280c0178a230012042c0c6805114a2085c0788a4d06ee013c39b80f501e603dc06f833312f202bc5224051800e288c00484a70312128c0c5853100a234cc4d0840904ae0342028c53106220c2c127826700a2115415082ad06090126003804314060024188830b03ca2934078819904ce01fc02840438152002201dc009031a0624176807d0056018a003c007001e012401d810d008500ee0c6818900fa01d401d8062809302cc0044007801202cc00380090622061c0c4830b062a0c1c0248045005603841768072809301240038311031a06241858315060e018c02b807d043e253c49e80530b860864260818d031201f40858017021a2502029c10b031a062403e8009094e061c25180e108ea00fc1f28409127203c400980528093001c004810b031a06240c580bb0056018c02b807d043e253c024803f1a6603ac49c824f07ca004c02a824508aa252415082ad062501560c6818900fa002402880f100a70a4c4af4049831200240c380e119ca0142015c18703120122003c009030e0624003802b0176012602280e105bd00ae00380bb0216018c026802b009e03cc0248189031606dc286402b80c6001c02480090312062c1b9837d0056298c0788051048a115451282a11a660ab4127831280a302ec2c44007809200242c6810b094e05f4251800706e60df41bc837b125e2694531805100c600ac02680f1078e102453386ab08ea0fc452e83cf047211fc207825080a3061c0c4804501c201ec16f40498096020401780490439001e004810b000e0104031804f009a03cc07b80f5078e1a7c0208187031200fc070822700a2001419982430295014613983951416180c52e404d809a014a027c189031601443b140078012013c0038055134a042c00980631332033c34f806c800f042c004804f0026117c1e3869f00b2018c00380f1142e01b4047400780c6042c00985ed0c9e001c3038069140e298c0f281c100b60214029406980c6042c00983c70d3e01a4509806d8c0632ec1ca8441010e0a8410082ad0c2901a6085801300960a6c200836080b3002402ac1870312011405482c901c205240fa82a8809f061c0c4896f009e011416480e1029200144c0404f92fa042c03189750206013a028c18d03161dd4028871a809f0f1c22f869f131232ec0788441130e0a840f282ad009d01360c68187031201343cf80510e5d01360c681870312016402a87208087250425a89588057042c00b80e2801300ac0268043001201b4087804700d22512036c02b008600240878057831a06241a3894480570024021804b00da015c0878a07009a0dcc10e800f01161104015803f03d900ae021806d0012043c503804d06e6012c10e835b0d3e003c085802b12e9022e063810f011608ec4ba83e50216004c2864057821e281c10e8a1f059e282c223809e809b010c004810f1405010e0c681890372015c021894b00fa03fc031404380ae0134004818d030e010c52180c7014e025c4bc40a780ae010c5218009013a00b452c81b90216004c05383190a5e29545228447035d029e0048057013a01340534053831a061c0c487dd0f36014c39540a78216004c01685a30113079430e8a4c8087042c02b8009009a010c4bc8013013a00b430a82010742022204ec00d020e268204cc5290c39015e026800900ae01b40618099045a25f204cc1b900c6003c0168373009e027430180f90d3e02642fc8578813b0dcc063800f005a06340c3839501fa022c04e84410402337405340fd805a042c07e86150207043400b8972809f042c0c3818b03861dd43ee804f0ca503f6496810b031a061c0be818b03ba0784083896f0206014438d80fd0e5d040e085818702fa06240c5879f0ec603f6177848102e6048415840f9831a06243a6883500a21f0a04cc1b900c606340c3839502c60794184830b0946261c2648098818701b40dc806300ae003c016804d0216004c0618201040a021c1ca80e306e60a92071c10d13c1030e016800f0216004c30a4089805a042c0098089010d026630e84f90a460eb202bc04d0012030c02b80e31272)))) (q (q (ReplayFast.packedGroup 6 0x2446088009180e021c60580a5181a089412b8278815f028c042401b888e0dcc00d8585009901ce2288072804b0cec2ac81b3004902a613285b88143028c5f3409381463012044c00902b101ee0518bf480df2ffc31c8bfc80d3147c30e81191851015e00780e6809316fc0ba4041802e03ea01dc035005e2aea013c07b17cd006e007801a8013354c0044021801e09ba00dc373196a079a004c0470012006c01080b916890086013800980da006c00480490042149c054850080430104024400980360124004803b02c100260248009029e0102004c0090092006c252855101de0082004c049003600240b040538022003c5554049803601240518c051836149c30e80c5182d012600d80a301b5010600d8160804f006c09b4021896a323200dc01b019614bc0b9805300ae012405180af08321074095816d089a08ec238804105820aec1d880930492097400e81b50042009c19b808880a7028400d4041849a045c0a6401f95ba00345c5401b8172014c457801b00a6010403480a3010a22bc051801e80a7014c0b7806d003601a625b819b096a044c0078c8080bb12dc08f405380da006c02e816f00a6303c0078aca80bb006c0b78053003e10ba029c1b3017e15642e581a4803f003c089401b80ba149c054801f003602dc037401f803e032c0b8805c803f017400480c900de006c02e80170792007c01484f30015007e293861d00d2007c02940c980de017401d826d002e006c08d406980362cc40888b3880bb01bc178801b8ac20174065817100ba01bc036852f19ea005400d8641096e18740658033026a08141b7861503b60ab40ca824d0352067a02ec06900de040429380a9031e040429380a900d201bc064801f19ea01745e881b1176d0326080806900ba00cc037801500a60f2421c817080bb149c30e8171063a0174064410180d201bc08084b7096a06340208c80820300cc00a83c7033606342108165021d01a605c806f031601a400a801b0c8200cc080824f04da052c0ab4069806604041278145002a00cc080824f09aa12dc01b82ad024e0f1c34f819b02a601a40cb8199045e07240e58113020a0a62034c0330202093c26a8037055a075c0ec81f102d201a20a9c4b51935052e00a8192826b312c0888c62823712d459483af16a10166161804500b2054c10a81f6814314bc68580a081b32c940098bb2812707ac1444061872a0182037c0a301720be405c813480a7149c20f806f08820f740f483f900a6024a037c3c70d3e107c670835b072a0db406c8335029601bc08d41358342004c0d181a7002612cc5d8831f1aaa0d041ca81650269068e5d5804118120c7c6aa8341072a04d41b9857e826b04d419241a18342068c0d3c4b300da303a0d1c1a100da30220d0c033092605961b9816f0225046625984cb1865028605a8455058e028408c410f8d3e1a1c1ac810f0649042615a816481f700bc18d40f78a5203da06bc0bd01ad01262938048819303ec084405f801e017a045c0bb011502e629380c90171044602e8110831314b40c4418f896a2f0a0c6c4b50319042e0cd8112816f12d45864023804602dc111404982160ae420f81bb00920f7a0c6c4b717bd055e25b8156831712d425b8c76826712dc0994161896e0582082c39502090626234824a8207040c6234187896a31e20a3c3c7028d060625a8c6882fb12d456c4149896e2b520a3c69f03cd043601a8d5b1a9d031602e817080e300a4249406d85160d34036833a803f007c03840a988420b7406280a881a30dcc166409d87ca0272041c52904f6020a053c52901a2037a033c34d067a158c2128066813f109c053405784c2015a038c14907fe043404f833e803f107c20e841907f601c40a3801e82e7032c297842101520b720a7c41f029d015e108805705a105c629380b881f3003c07c416d803e016c17f416b824a30120b1c35b02ab33ec6a740938ada024c2b9411b87f2046a0a7c52f019602ba08dc5270235052e1fb834b065905261fd852107b901c6290807108e60ffa0a3c349065a0eec15b412b853e0954095414583ea06620a0c141096a053a0a0c54b183d03be15a80ee827312d45c54133896a3202096c4b518f504966088447180d044e0788112824712dc575412195aa12cc56840f1896603c2075c12901d5046e029856c823314b426885a68143032c12f82e10141044e56284b715e104462f683c70d321a1c2dd408381060922087c341072a0ce2086c34b08320cf2085c41f051504260608bce820f34840df865e820712cc62540ff896a311a07ec03507e903ee00283c081f30df41c540838106093207bc24b00ae063a06fc0bd01bd01fe063807e81eb031c304409f88ce027a079c377005e111c65f40ef84da03ba078c4b5159503be01881aa81b3107c19c40a784fa14a405384b0807b00f406c800a80ab0b5c02a860a81db0dc402740e786e6014203fc2c3048d008e094802280bf181c659805f0652055412d407d80fe01f462c40e3818e001a041c2db05e6082404140d1817a0984068408383f6007202dc3a70105011e023805a81c30f1c09d40df84c2349a06bc2610496034602b8248819f02f400340c3800634f200cc25d003102e620f80af87c602a61ef833f052a121423281e9003d029e2578284813f12141dd801e813b188466080ec812f) (q (ReplayFast.packedGroup 6 0x1b40268035003e017c048800d15622e8c039869f009a00dc03b840b05d62c0a048c3e9022a2ad422380ed096e2abc04c8ab280bf00d40488093010e017a049c03501220fac08a8af4812300441f584b5012a0454579401f808201b40268139003e12d463f401f846e007c25a8c83096a0fb40868015002e0ef4005803f167d007e02684b5003d010623b804100120dd2020c00909ca01b402680090122137c004819b096a0504573809f00822f5a048c0090259023600484fa80eb031c07b403981320502007c039058608540b380f503e601d417b801c801b003456f801115610036007800d1719022e1188acf00222aa2044c44708c1021e1b9807987d60554032407397462e4c1b98064804b009401681e506fa01ca026c009017635ac026407583de065411581d280e301140f882bf02790136023804c80d70db42d58078809b34fc026405f896a2bba026c003014e01d4035804d010e048c01a82610332076c05380bd06e6017c3258253096e219c5a5404d809a000c053810a809b01ac043803500ea000c130819903b602f41b9804d014e01c402e404d809a0192043c003014e016a035c003014e037404380750006029c0a482610332076c05e8373005e01ac223804d03cd01ae053807100d5021e00180a70a9d01d600180a700e90086223802081070fa4040c02f022901ee03680fe80e7017c325407180e601bc0384073846e008c039407580da04ca039ccf700b501c667b818a80df14b406b406b896e319a032c447197501860238c4c80b7011c0b0403b818e016a010c02f0041009e01d802680b3031c02c401b86a6006a011c3530045016e163818880a3031c041404d80be1a52024c37f0165010e0238002806f0dcc017804c804b00b41e240038006008c05184a8804701b400d80030012008c0c080050161008e00d80030016060469e803f02fa12d459b8015001e0dcc038401b80da000c011801b000a01ea00dc0230006002c014802500f634f40518bfb157a00dc69e8abd03ca003c1b984950966070c60082ad037612fc0b680730036300a01bc00f06e612cc600806f19ee061402840258016000c051804517c5008e001800901462fe2001c06d0002002401180030002002c01f80291a7a008c0128037096a2d045718015040a003c2f984b70362194c6458c8d00ca067464340378002061c011402580120094001c003030d0096021800a80470004030800b009200a403580230146301460a8b5f0a0617e424884b3183633dc0848c1c8047000405180611a7a2b04602800f001600fc58c802306a20d04024806b004a2e9c09480db1836109c08e807504d205e4097808b01d20f94127834303c50096007800b0052004c01b831701f2306c3558687182e0cac31c8c188047018469e804900d600946028d3d004a002c01f833d0676102c02d8023174d016e69e8ac1001e002c01f8b1900520c5c01b86ab0746306c06983e50376306402d8265010101ae00480a31825018600480030125012600580450141010e0228550806f09c420a8013038e0274171400180da002400080490006018401a80370016010c25a803f06e6003c08a83e507d20fac2498015002e2c345a680a91601010e00480490006002c01b80610002010c0358d3d007e2bcc5508205096e03bc1978af1037a2ae2035c009000600d469e84b715e20674576837107320fa406a8aee80d30fac08a403780c200d4004804900060004005806900d605640078373096a325401f82b5168e00dc10284b717ae14e40de8c9280d70024001800b011212d401f8b47040a0dcc0078035001212dc24a8c9300ca067464740698012030a030c0090092000c00080611a7a01a40058045007e00a425a8b2918c22b4400a8447001e051a034c0090092000c000800b008a13ea030c0090092000c00080431a7a01840058029007e01145948ad1002a003c1e386ab0d0e03541958c5c80c30024001800b008a3152024c00100c201a401a84b5190612dc15a8c8100d6012459f851310ce2f3400f80368093002463d820501de0124197406b801231ec2238035115e2f34136810680d300240308001096a31ec6238c83008a021c69b800b18fa03045e680170286007c0798adc80c3000402184b719ee3202024c39500d62f32021c4b50003028c04880a500020024001804319ee06ec01a8049001e0dcc00d849307320f941f58b6b097e05b4433815f01d60362024c009000634f40218cf7006a2b3422382b500c201241cc828f009e0fac0ed8ac919ca2a9a030c0430012000c69e8cf7159a00d40308aa70022025431c8ac880c30ad422381bb0012000c69e8035097e05b431c815f15920a0c1f4864f0df601840bf4043801233dc61382b50012000c69e8ac306e6003c01a849501fa070c24981db0332002c127803f047a2c6c32f808d0a6d00060578001008600240018d3d006a2b1400d8c2e808700240018d3d012e00d400d8042800302dc00480031a7a2b141b9803507320fa4616800100d230aa05bc009000634f40788373006a0e641f484b301aa30d2057c00902b5029600480910006028c0528d3d015e35ac01d8abb19ee006c5f940af8012000c6b58be8814b02440518009000635ac0c14091814602bc67b809117ca304415a8009024a00d460381bf0a7902460228d3716ba) (ReplayFast.packedGroup 5 0x34042806d001a00045fa8047007e002429480cd0076001c13080df0c3a026c1568c0b02d60a32000c00d008e00040034045801a2fd201dcb5d1a7e2afa005c045001500de03680371822011c018803b000900c600480490061003e012800e809700340034031984e00c4566400b806e002a024c0371a79010601b8ca8807f00dc6b58be4806f031c021403397d2315402883868063011c0418006804b0034012402783fa023a012c19d008e009c05180250996001c0028085001205040418112804f00542668002804b012400a80028047060c003802516b2029c0114025800e012c013806880370fac0404013855a0e4a002c01309de0024611802f006230dc00d8bef00da303400285290c3a30c41b8807916ce037c13082ad004a34f456440318a5a1874615800f09d100be02380068053002410d813e8037081c009c0470036001a008c44702c5001e01b800700da3012003c003000a00bc5d3800700163064014803316be00440708031002500ee0038002806f00246094033814e0392018c22d000500be60a84b3013e306a00bcc1306e23082009c013002e00ae0198b170056011c0178b18805700c459284cb005500c60198b17008e00c458c402b80662c5c0238b1900122c6c58f8371003e2c5401b802b07d203b42238b25045212b41cc4037803e2c540198b17163e011c58c8009163600dc067851515f100de0048b1b00662c5c00281cc8067019c17c402f85f200ac0178cf7164900c6017802b00122c6c0028007004500be0048b1b088e0fa4076804f00422c7c1b68a9f00aa07f4256815d15f2004404a402b801a028c590401f846e010a00ec03100662f9a007c4d1001d00662238056801b011c0068002802b14b430e400f8ba200ea006ccf1001a00ac026800f00b201c400a84d5003e0b640f782fd02f6007400c827700fd005624d8487015a0052015c00d05860a5a00fc2c302ed003e03184af001d005616180c7008a0542006c02b001a15440208015006e014a00ac041001a0134029801516f22df422380ed16ee12dc04c8b7a802b00540208053000a0034026800900da01f40178c6519522cbc019801e805f0044002800b005204c200ac06d00120034026808b00a601f4020805b15ae00bc1b980d1093a00545de8b2f007e32aa02dc4471a9e02ac352869903ce2b4c25b809915a9014e006808c8083003403d4037800a001a006c0e30019007e00880051952025425a805d16a214a400a826b0c3a3272006c477001a007c25a8c88803f12d4020804d001a007c0298037005a04ec02d83c7013e005c5e94037896a0034571401f801a01b40c3400d8082))) (q (ReplayFast.packedGroup 4 0x3460585bf006a301c0718001044a00446788c108007005c0068013006e0094009800f00060004005800d002a007c5ad83eb027d0056006804c801f0004005800f0006003401b80b5000a020c0248029158d003e0068015006d000e0068037008e002400180e3001e0502009c013002f011c02540138012003400b801300020064553801f16b6038c0028225088e013c1b6801901da2d9426480268033002c01a84da8027002c2238001001a021c00c802103ce007c5ad800507ca1a6c017826304b20b4c0098518802f0024006803f0012003400080e3044a002400680e3000a00e40048001001a2d841a98c21002e16b42c586810d06108c21684e70a7612e460f400b801600040198053001a006c00f802316b22f8c02080e3005600140238007003a136c018800f0305006e0248001008e0154259801b00a2000a00dc03300a600ec090801b18a50156019805316ea2b441f5808100c100ce0048055001200ca02ac01f187d00ce006803280a701b40068be50206014400f8c3a809b007c5fe404380022d7201fc01f17f100ee0008190804700240058be91576011c01140018002010c13087c8800300340008042805f14b4291803700320012000c0a7000234fc0894001805e0024071800504c200040378075006e00640a0400180da) (q (ReplayFast.packedGroup 2 0x240038035182205ac0074005801a001400680110027011460484b30132303a008c00b056a00946084005800a007c5fa40058012002c0068047000e2afc0168c0701c600140128c1102d6003c35280890085003e004800b180e193c34c86fb038601942cb81db00d5000600b8003003e011423b800b0012) (ReplayFast.packedGroup 0 0x1b4051800d00060004009800d000a00f40fc824f002208f432d80250016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23930 : (runProg 6 (evenMask 217) (s23930,get4 s23930 0) p23930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h66 h67 h68 h77 h82 h99 h114 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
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
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s23930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5307,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,Z6452,Z1148,Z1148⟩,⟨Z2182,Z7586,Z2182,Z2182⟩,Z3337⟩,⟨⟨Z302,Z5662,Z302,Z302⟩,⟨Z1407,Z6648,Z1407,Z1407⟩,⟨(R u48 Z2410 48),(R Z7757 u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3635⟩,⟨⟨(R Z533 u9 9),Z5834,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1636 32),(R Z7047 u116 116),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u119 Z2829 119),Z3872⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6142,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1957,(R Z7242 u116 116),Z1957,Z1957⟩,Z3075,Z5000⟩⟩,⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5417,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u32 Z1216 32),Z6492,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u99 Z2230 99),Z7613,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3427⟩,⟨⟨Z353,Z5707,Z353,Z353⟩,⟨(R u96 Z1446 96),(R Z6895 u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2479 112),(R Z7842 u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3697⟩,⟨⟨Z568,Z5867,Z568,Z568⟩,⟨(R (R Z1733 u33 33) u50 50),Z7104,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u113 Z2927 113),Z4751⟩,⟨⟨Z967,Z6194,Z967,Z967⟩,⟨(R u119 (R u99 Z2015 99) 119),Z7290,(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,Z3152,Z5065⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5480,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1281,Z6532,Z1281,Z1281⟩,⟨Z2295,Z7641,Z2295,Z2295⟩,Z3505⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z5749,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u77 Z1504 77),Z6963,(R u77 Z1504 77),(R u77 Z1504 77)⟩,(R u51 Z2638 51),Z3764⟩,⟨⟨(R u77 Z657 77),Z6050,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨Z1818,(R Z7146 u116 116),Z1818,Z1818⟩,Z2979,Z4840⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z6264,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u112 Z2065 112),Z7345,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3207,Z5156⟩⟩,⟨⟨⟨Z276,Z5597,Z276,Z276⟩,⟨(R u82 Z1341 82),(R Z6608 u116 116),(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨(R u48 Z2361 48),(R Z7677 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3561⟩,⟨⟨Z497,Z5801,Z497,Z497⟩,⟨(R u96 Z1558 96),Z7000,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2749,Z3852⟩,⟨⟨(R u77 Z706 77),Z6084,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1900,Z7220,Z1900,Z1900⟩,(R u51 Z3019 51),Z4909⟩,⟨⟨Z1103,Z6418,Z1103,Z1103⟩,⟨(R Z2134 u97 97),(R Z7387 u116 116),(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u112 (R u96 Z3300 96) 112),Z5240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5362,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u119 Z1181 119),Z6464,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2188,(R Z7591 u116 116),Z2188,Z2188⟩,Z3375⟩,⟨⟨Z310,Z5679,Z310,Z310⟩,⟨Z1411,(R Z6661 u116 116),Z1411,Z1411⟩,⟨(R u112 Z2432 112),(R Z7805 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3652⟩,⟨⟨Z541,Z5849,Z541,Z541⟩,⟨(R u96 Z1647 96),Z7056,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u119 (R Z2838 u115 115) 119),Z3878⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6158,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1969,Z7247,Z1969,Z1969⟩,(R Z3103 u116 116),Z5026⟩⟩,⟨⟨⟨Z194,Z5448,Z194,Z194⟩,⟨(R u96 Z1229 96),Z6506,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2238,(R Z7618 u116 116),Z2238,Z2238⟩,Z3436⟩,⟨⟨(R Z375 u4 4),Z5720,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u96 Z1456 96),Z6905,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2484 112),Z3704⟩,⟨⟨(R u68 Z593 68),Z5871,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7112 u116 116),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R u113 Z2934 113),Z4767⟩,⟨⟨Z989,Z6208,Z989,Z989⟩,⟨(R u99 Z2021 99),Z7325,(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z3157,Z5101⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5499,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1304 u81 81),(R Z6546 u116 116),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2319 u13 13),Z7649,(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3515⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z5755,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u77 Z1512 77),Z6968,(R u77 Z1512 77),(R u77 Z1512 77)⟩,(R u119 (R u113 Z2708 113) 119),Z3823⟩,⟨⟨(R u77 Z665 77),Z6058,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u99 Z1845 99),Z7153,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R Z2996 u114 114),Z4853⟩,⟨⟨Z1071,(R Z6271 u116 116),Z1071,Z1071⟩,⟨Z2083,Z7352,Z2083,Z2083⟩,(R Z3233 u55 55),Z5164⟩⟩,⟨⟨⟨Z283,Z5634,Z283,Z283⟩,⟨Z1360,Z6620,Z1360,Z1360⟩,⟨(R u112 Z2377 112),(R Z7691 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3589⟩,⟨⟨(R Z506 u66 66),Z5807,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1576 32),Z7017,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R Z2756 u50 50) u53 53),Z3856⟩,⟨⟨Z742,Z6096,Z742,Z742⟩,⟨(R Z1922 u97 97),Z7225,(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z3041,Z4928⟩,⟨⟨Z1119,(R Z6425 u116 116),Z1119,Z1119⟩,⟨Z2144,Z7571,Z2144,Z2144⟩,Z3317,Z5255⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5381,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u119 Z1190 119),(R Z6472 u116 116),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2199,Z7596,Z2199,Z2199⟩,Z3393⟩,⟨⟨Z323,Z5694,Z323,Z323⟩,⟨(R u32 Z1420 32),(R Z6672 u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2457 48),(R Z7820 u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3658⟩,⟨⟨Z548,Z5859,Z548,Z548⟩,⟨(R u96 Z1653 96),Z7067,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2853,Z3883⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z6168,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1974,(R Z7266 u116 116),Z1974,Z1974⟩,Z3109,Z5046⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5470,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1244 96),(R Z6512 u116 116),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2259 48),Z7624,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3454⟩,⟨⟨(R u68 Z380 68),Z5727,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1477,Z6914,Z1477,Z1477⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z3719⟩,⟨⟨(R u77 Z647 77),Z5926,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z7118,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,Z2946,Z4778⟩,⟨⟨(R u82 Z1017 82),Z6228,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u48 Z2044 48),Z7330,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3175,Z5125⟩⟩,⟨⟨⟨Z261,Z5505,Z261,Z261⟩,⟨Z1310,Z6558,Z1310,Z1310⟩,⟨(R u77 Z2331 77),Z7664,(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3522⟩,⟨⟨Z472,Z5781,Z472,Z472⟩,⟨(R u32 Z1531 32),(R Z6976 u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u119 (R u113 Z2718 113) 119),Z3830⟩,⟨⟨(R u77 Z669 77),Z6072,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u99 (R u68 Z1853 68) 99),(R Z7162 u116 116),(R u99 (R u68 Z1853 68) 99),(R u99 (R u68 Z1853 68) 99)⟩,(R u51 Z3004 51),Z4873⟩,⟨⟨Z1078,Z6286,Z1078,Z1078⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7361,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u119 Z3248 119),Z5186⟩⟩,⟨⟨⟨Z293,Z5644,Z293,Z293⟩,⟨Z1376,Z6628,Z1376,Z1376⟩,⟨(R u112 Z2387 112),Z7710,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3615⟩,⟨⟨Z512,Z5811,Z512,Z512⟩,⟨(R u32 Z1582 32),(R Z7025 u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2776,Z3861⟩,⟨⟨(R Z747 u13 13),Z6108,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1930,Z7230,Z1930,Z1930⟩,(R Z3050 u115 115),Z4943⟩,⟨⟨(R u82 Z1126 82),Z6432,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z2156,Z7576,Z2156,Z2156⟩,Z3324,Z5276⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z5410,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1209 32),Z6484,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u99 Z2217 99),Z7609,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3399⟩,⟨⟨(R Z348 u67 67),Z5701,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1432 32),Z6704,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2471 48),Z7831,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3665⟩,⟨⟨(R Z559 u67 67),Z5863,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1657 96),Z7099,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2866,Z4734⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z6186,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1992,(R Z7278 u116 116),Z1992,Z1992⟩,(R (R Z3131 u53 53) u57 57),Z5056⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z5476,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1255,Z6524,Z1255,Z1255⟩,⟨(R u112 Z2274 112),Z7632,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3460⟩,⟨⟨(R u65 Z434 65),Z5744,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1490 u13 13),(R Z6926 u116 116),(R Z1490 u13 13),(R Z1490 u13 13)⟩,(R u51 Z2633 51),Z3759⟩,⟨⟨(R u77 Z652 77),Z6030,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z7123,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,Z2965,Z4805⟩,⟨⟨Z1042,Z6244,Z1042,Z1042⟩,⟨(R u48 Z2050 48),Z7335,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3182,Z5135⟩⟩,⟨⟨⟨Z267,Z5536,Z267,Z267⟩,⟨(R Z1329 u18 18),Z6566,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2342,Z7670,Z2342,Z2342⟩,Z3553⟩,⟨⟨Z478,Z5786,Z478,Z478⟩,⟨(R u32 Z1535 32),(R Z6986 u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2725 113),Z3847⟩,⟨⟨(R Z695 u13 13),(R Z6078 u116 116),(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R Z1894 u33 33) u53 53),Z7215,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u51 Z3008 51),Z4898⟩,⟨⟨(R Z1094 u81 81),Z6406,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2113,Z7378,Z2113,Z2113⟩,(R u48 (R u32 Z3274 32) 48),Z5191⟩⟩,⟨⟨⟨Z297,Z5649,Z297,Z297⟩,⟨Z1400,Z6636,Z1400,Z1400⟩,⟨(R u48 Z2404 48),(R Z7742 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3619⟩,⟨⟨Z520,Z5815,Z520,Z520⟩,⟨(R u96 Z1604 96),Z7040,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z2785 u114 114),Z3868⟩,⟨⟨(R u77 Z763 77),Z6130,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1937,Z7235,Z1937,Z1937⟩,Z3055,Z4982⟩,⟨⟨(R u82 Z1133 82),Z6444,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2167,Z7581,Z2167,Z2167⟩,Z3328,Z5286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5309,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1151,Z6454,Z1151,Z1151⟩,⟨Z2183,Z7587,Z2183,Z2183⟩,Z3339⟩,⟨⟨Z304,Z5671,Z304,Z304⟩,⟨Z1408,Z6650,Z1408,Z1408⟩,⟨(R u112 Z2428 112),(R Z7758 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3637⟩,⟨⟨(R Z536 u9 9),Z5835,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1642 32),Z7050,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u119 (R Z2834 u115 115) 119),Z3873⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6146 u116 116),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1958,Z7243,Z1958,Z1958⟩,Z3077,Z5001⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5422,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u32 Z1218 32),Z6494,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2231,Z7615,Z2231,Z2231⟩,Z3428⟩,⟨⟨Z356,Z5712,Z356,Z356⟩,⟨(R u96 Z1450 96),Z6896,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2480 112),Z3699⟩,⟨⟨Z588,Z5868,Z588,Z588⟩,⟨(R Z1734 u33 33),Z7105,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2928 113),Z4754⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6196,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u99 Z2016 99),Z7291,(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z3153,Z5067⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5487,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1283,Z6538,Z1283,Z1283⟩,⟨Z2300,Z7642,Z2300,Z2300⟩,Z3506⟩,⟨⟨(R u65 Z446 65),Z5750,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u77 Z1509 77),Z6964,(R u77 Z1509 77),(R u77 Z1509 77)⟩,Z2645,Z3810⟩,⟨⟨(R u77 Z658 77),Z6052,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R Z1839 u35 35),Z7147,(R Z1839 u35 35),(R Z1839 u35 35)⟩,Z2982,Z4841⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z6268,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u112 Z2067 112),(R Z7347 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3210,Z5157⟩⟩,⟨⟨⟨Z277,Z5601,Z277,Z277⟩,⟨(R u82 Z1342 82),Z6610,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨(R u48 Z2364 48),Z7680,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3564⟩,⟨⟨Z498,Z5803,Z498,Z498⟩,⟨(R u32 Z1573 32),(R Z7010 u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2750,Z3853⟩,⟨⟨Z723,Z6090,Z723,Z723⟩,⟨Z1905,(R Z7221 u116 116),Z1905,Z1905⟩,(R Z3022 u57 57),Z4912⟩,⟨⟨Z1104,Z6420,Z1104,Z1104⟩,⟨(R Z2135 u97 97),Z7567,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u112 (R u96 Z3306 96) 112),Z5249⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5368,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1186,Z6466,Z1186,Z1186⟩,⟨Z2189,Z7592,Z2189,Z2189⟩,Z3378⟩,⟨⟨Z315,Z5680,Z315,Z315⟩,⟨Z1412,(R Z6664 u116 116),Z1412,Z1412⟩,⟨(R u112 Z2433 112),(R Z7806 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3653⟩,⟨⟨Z542,Z5851,Z542,Z542⟩,⟨(R u96 Z1650 96),Z7060,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u119 (R Z2839 u115 115) 119),Z3880⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6160,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1970,(R Z7251 u116 116),Z1970,Z1970⟩,(R Z3104 u116 116),Z5027⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5453,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1232 96),Z6508,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2243 48),(R Z7620 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3437⟩,⟨⟨Z377,Z5722,Z377,Z377⟩,⟨(R u96 Z1457 96),Z6909,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2485 112),Z3706⟩,⟨⟨Z614,Z5872,Z614,Z614⟩,⟨Z1749,Z7113,Z1749,Z1749⟩,(R u113 Z2936 113),Z4769⟩,⟨⟨(R (R Z1010 u4 4) u18 18),(R Z6212 u116 116),(R (R Z1010 u4 4) u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨(R u119 (R u99 Z2022 99) 119),(R Z7326 u116 116),(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,Z3158,Z5106⟩⟩,⟨⟨⟨Z247,Z5501,Z247,Z247⟩,⟨(R Z1305 u81 81),(R Z6548 u116 116),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2327,Z7650,Z2327,Z2327⟩,Z3517⟩,⟨⟨(R u65 Z452 65),Z5758,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1514,Z6969,Z1514,Z1514⟩,(R u113 Z2712 113),Z3827⟩,⟨⟨(R u77 Z666 77),Z6062,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u99 Z1846 99),Z7156,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R Z2997 u114 114),Z4865⟩,⟨⟨Z1072,(R Z6272 u116 116),Z1072,Z1072⟩,⟨Z2084,Z7355,Z2084,Z2084⟩,Z3234,Z5177⟩⟩,⟨⟨⟨Z287,Z5636,Z287,Z287⟩,⟨Z1364,Z6622,Z1364,Z1364⟩,⟨(R u112 Z2378 112),(R Z7706 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3595⟩,⟨⟨(R Z507 u66 66),Z5808,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1578 32),Z7020,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z2757 u50 50) u53 53),Z3857⟩,⟨⟨Z743,Z6098,Z743,Z743⟩,⟨(R Z1923 u97 97),Z7226,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z3044,Z4929⟩,⟨⟨(R Z1120 u18 18),(R Z6426 u116 116),(R Z1120 u18 18),(R Z1120 u18 18)⟩,⟨Z2145,(R Z7572 u116 116),Z2145,Z2145⟩,Z3318,Z5256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5387,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u119 Z1192 119),Z6474,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2201,Z7605,Z2201,Z2201⟩,Z3394⟩,⟨⟨Z335,Z5696,Z335,Z335⟩,⟨(R u32 Z1426 32),Z6680,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2462 48),(R Z7821 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3660⟩,⟨⟨Z550,Z5860,Z550,Z550⟩,⟨(R u96 Z1654 96),Z7095,(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2856,Z3884⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z6172,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1976,Z7269,Z1976,Z1976⟩,Z3115,Z5051⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5472,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1245 96),Z6514,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2261 48),Z7625,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3455⟩,⟨⟨(R u68 Z385 68),Z5730,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1479,Z6915,Z1479,Z1479⟩,(R u51 (R u49 Z2577 49) 51),Z3733⟩,⟨⟨(R u77 Z648 77),(R Z5930 u116 116),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z7120,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,Z2958,Z4783⟩,⟨⟨(R u82 (R u68 Z1018 68) 82),Z6230,(R u82 (R u68 Z1018 68) 82),(R u82 (R u68 Z1018 68) 82)⟩,⟨(R u48 Z2045 48),Z7331,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3176,Z5126⟩⟩,⟨⟨⟨Z262,Z5507,Z262,Z262⟩,⟨Z1311,Z6560,Z1311,Z1311⟩,⟨(R u77 Z2339 77),Z7665,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3524⟩,⟨⟨Z473,Z5782,Z473,Z473⟩,⟨(R u32 Z1532 32),Z6977,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u119 (R u113 Z2719 113) 119),Z3831⟩,⟨⟨(R u77 Z670 77),Z6074,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨Z1871,Z7175,Z1871,Z1871⟩,Z3005,Z4875⟩,⟨⟨(R Z1089 u81 81),Z6288,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7371 u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u119 Z3251 119),Z5187⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5645,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1380,(R Z6630 u116 116),Z1380,Z1380⟩,⟨(R u112 Z2388 112),(R Z7712 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3616⟩,⟨⟨Z517,Z5812,Z517,Z517⟩,⟨(R u96 Z1599 96),(R Z7026 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2781 u114 114),Z3862⟩,⟨⟨(R Z748 u13 13),Z6118,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1931,Z7231,Z1931,Z1931⟩,(R Z3051 u115 115),Z4953⟩,⟨⟨(R u82 Z1127 82),Z6438,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z2159,Z7577,Z2159,Z2159⟩,Z3325,Z5277⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5411,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1210 32),Z6486,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u99 Z2223 99),Z7610,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3420⟩,⟨⟨(R Z349 u67 67),Z5702,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1440 96),Z6708,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2472 112),(R Z7835 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3666⟩,⟨⟨(R Z560 u67 67),Z5864,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1658 96),Z7100,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z2892 u116 116),Z4742⟩,⟨⟨Z936,Z6188,Z936,Z936⟩,⟨(R u99 Z2004 99),(R Z7280 u116 116),(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z3141,Z5058⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5477,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6526,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2279 112),Z7633,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3462⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z5745,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u77 Z1498 77),Z6959,(R u77 Z1498 77),(R u77 Z1498 77)⟩,(R u51 Z2634 51),Z3761⟩,⟨⟨(R u77 Z653 77),Z6032,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z7126,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,(R (R Z2967 u50 50) u57 57),Z4812⟩,⟨⟨Z1044,Z6248,Z1044,Z1044⟩,⟨(R u112 Z2058 112),(R Z7337 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3184,Z5137⟩⟩,⟨⟨⟨Z270,Z5581,Z270,Z270⟩,⟨(R Z1333 u18 18),Z6568,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u48 Z2349 48),Z7671,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3557⟩,⟨⟨(R Z483 u9 9),Z5788,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1546 96),Z6987,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2726 113),Z3848⟩,⟨⟨Z697,(R Z6079 u116 116),Z697,Z697⟩,⟨(R (R Z1896 u33 33) u53 53),Z7216,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3009,Z4900⟩,⟨⟨Z1095,Z6408,Z1095,Z1095⟩,⟨Z2115,(R Z7383 u116 116),Z2115,Z2115⟩,(R u48 (R u32 Z3280 32) 48),Z5192⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5652,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1401,Z6642,Z1401,Z1401⟩,⟨(R u48 Z2405 48),(R Z7748 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3620⟩,⟨⟨Z522,Z5816,Z522,Z522⟩,⟨(R u96 Z1605 96),Z7041,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2786 u114 114),Z3869⟩,⟨⟨Z775,Z6132,Z775,Z775⟩,⟨Z1942,Z7236,Z1942,Z1942⟩,Z3056,Z4993⟩,⟨⟨(R u82 Z1138 82),Z6446,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2170,(R Z7582 u116 116),Z2170,Z2170⟩,Z3331,Z5297⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5311,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1160,Z6456,Z1160,Z1160⟩,⟨Z2184,Z7589,Z2184,Z2184⟩,Z3341⟩,⟨⟨Z308,Z5674,Z308,Z308⟩,⟨Z1409,Z6652,Z1409,Z1409⟩,⟨(R u112 Z2429 112),(R Z7797 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3639⟩,⟨⟨(R Z538 u9 9),Z5842,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1644 96),Z7051,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u119 (R Z2835 u115 115) 119),Z3874⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6148 u116 116),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1960,Z7245,Z1960,Z1960⟩,Z3078,Z5022⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z5436,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u32 Z1219 32),Z6502,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u99 Z2232 99),Z7616,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3433⟩,⟨⟨Z357,Z5715,Z357,Z357⟩,⟨(R u96 Z1451 96),Z6898,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2482 112),Z3701⟩,⟨⟨(R Z590 u4 4),Z5869,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R (R Z1735 u33 33) u50 50),Z7106,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R u113 Z2930 113),Z4756⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6202,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u119 Z2019 119),Z7320,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3155,Z5072⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z5493,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1293,Z6542,Z1293,Z1293⟩,⟨Z2306,Z7645,Z2306,Z2306⟩,Z3510⟩,⟨⟨(R u65 Z447 65),Z5751,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1510,(R Z6965 u116 116),Z1510,Z1510⟩,Z2646,Z3813⟩,⟨⟨(R u77 Z659 77),Z6054,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R (R Z1843 u4 4) u35 35),Z7150,(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,(R Z2993 u114 114),Z4848⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z6269 u116 116),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u112 Z2073 112),Z7348,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3211,Z5158⟩⟩,⟨⟨⟨Z281,Z5618,Z281,Z281⟩,⟨(R u82 Z1353 82),Z6612,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u112 Z2375 112),Z7686,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3566⟩,⟨⟨Z501,Z5804,Z501,Z501⟩,⟨(R u32 Z1574 32),Z7011,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2754,Z3854⟩,⟨⟨Z724,Z6092,Z724,Z724⟩,⟨(R Z1919 u97 97),Z7222,(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z3037,Z4915⟩,⟨⟨Z1105,Z6422,Z1105,Z1105⟩,⟨Z2136,Z7568,Z2136,Z2136⟩,(R u112 (R u96 Z3309 96) 112),Z5250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5371,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u119 Z1187 119),Z6468,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2192,Z7594,Z2192,Z2192⟩,Z3384⟩,⟨⟨Z319,Z5688,Z319,Z319⟩,⟨(R u32 Z1414 32),(R Z6666 u116 116),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2434 112),(R Z7807 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3654⟩,⟨⟨Z544,Z5852,Z544,Z544⟩,⟨(R u96 Z1651 96),(R Z7062 u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2840,Z3881⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6162,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1971,Z7254,Z1971,Z1971⟩,Z3105,Z5028⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5455,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1235 96),(R Z6509 u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2248 48),(R Z7621 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3451⟩,⟨⟨(R Z378 u4 4),Z5723,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1466,(R Z6911 u116 116),Z1466,Z1466⟩,(R u112 Z2487 112),Z3708⟩,⟨⟨(R u77 Z645 77),Z5883,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R (R Z1759 u97 97) u114 114),Z7116,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R u113 Z2937 113),Z4772⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z6216,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨(R u48 Z2032 48),Z7327,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3163,Z5107⟩⟩,⟨⟨⟨Z258,Z5502,Z258,Z258⟩,⟨(R Z1306 u81 81),Z6550,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u77 Z2328 77),(R Z7661 u116 116),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3519⟩,⟨⟨Z459,Z5760,Z459,Z459⟩,⟨(R u32 Z1520 32),Z6970,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2713 113),Z3828⟩,⟨⟨(R u77 Z667 77),Z6064,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u99 (R u68 Z1848 68) 99),(R Z7160 u116 116),(R u99 (R u68 Z1848 68) 99),(R u99 (R u68 Z1848 68) 99)⟩,(R Z2998 u114 114),Z4868⟩,⟨⟨Z1076,Z6276,Z1076,Z1076⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7356 u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R Z3235 u55 55),Z5182⟩⟩,⟨⟨⟨Z288,Z5637,Z288,Z288⟩,⟨Z1374,Z6624,Z1374,Z1374⟩,⟨(R u112 Z2385 112),Z7707,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3613⟩,⟨⟨(R Z509 u66 66),Z5809,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1579 32),(R Z7022 u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2759 u50 50) u53 53),Z3859⟩,⟨⟨(R Z745 u13 13),Z6100,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1924,Z7227,Z1924,Z1924⟩,(R Z3046 u115 115),Z4935⟩,⟨⟨(R Z1121 u18 18),(R Z6427 u116 116),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z2146,Z7573,Z2146,Z2146⟩,Z3321,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5389,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u119 Z1193 119),Z6476,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2205,(R Z7606 u116 116),Z2205,Z2205⟩,Z3395⟩,⟨⟨Z336,Z5697,Z336,Z336⟩,⟨(R u32 Z1430 32),Z6684,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2465 48),(R Z7822 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3661⟩,⟨⟨Z551,Z5861,Z551,Z551⟩,⟨(R u96 Z1655 96),Z7096,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z2864 u55 55),Z3885⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z6182,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1977,Z7270,Z1977,Z1977⟩,Z3121,Z5053⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5473,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 Z1247 96),Z6516,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2269 112),Z7630,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3456⟩,⟨⟨(R u68 Z386 68),Z5731,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1484,Z6916,Z1484,Z1484⟩,(R u51 (R u49 Z2579 49) 51),Z3735⟩,⟨⟨(R u77 Z650 77),Z5946,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z7121,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z2959,Z4799⟩,⟨⟨(R u82 (R u68 Z1027 68) 82),Z6232,(R u82 (R u68 Z1027 68) 82),(R u82 (R u68 Z1027 68) 82)⟩,⟨(R u48 Z2047 48),Z7332,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3180,Z5129⟩⟩,⟨⟨⟨Z263,Z5508,Z263,Z263⟩,⟨Z1313,Z6562,Z1313,Z1313⟩,⟨(R u77 Z2340 77),(R Z7667 u116 116),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3525⟩,⟨⟨Z474,Z5783,Z474,Z474⟩,⟨(R u32 Z1533 32),Z6980,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u119 (R u113 Z2720 113) 119),Z3832⟩,⟨⟨Z671,Z6076,Z671,Z671⟩,⟨Z1873,Z7177,Z1873,Z1873⟩,Z3006,Z4888⟩,⟨⟨(R Z1091 u81 81),Z6292,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2110,Z7374,Z2110,Z2110⟩,Z3260,Z5188⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5646,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1385,(R Z6632 u116 116),Z1385,Z1385⟩,⟨(R u48 Z2402 48),(R Z7720 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3617⟩,⟨⟨Z518,Z5813,Z518,Z518⟩,⟨(R u96 Z1600 96),Z7035,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2782 u114 114),Z3863⟩,⟨⟨Z749,Z6122,Z749,Z749⟩,⟨Z1932,(R Z7232 u116 116),Z1932,Z1932⟩,Z3052,Z4957⟩,⟨⟨(R u82 Z1128 82),Z6440,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z2162,Z7578,Z2162,Z2162⟩,Z3326,Z5281⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5412,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1212 32),Z6488,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u99 Z2226 99),Z7611,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3422⟩,⟨⟨(R Z351 u67 67),Z5704,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1444 96),Z6712,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2475 112),(R Z7836 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3668⟩,⟨⟨(R Z562 u67 67),Z5865,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1712,(R Z7101 u116 116),Z1712,Z1712⟩,(R u113 Z2921 113),Z4745⟩,⟨⟨Z953,Z6190,Z953,Z953⟩,⟨(R u119 (R u99 Z2009 99) 119),(R Z7281 u116 116),(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,Z3150,Z5061⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5478,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6528,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2280 112),Z7635,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3465⟩,⟨⟨(R u65 Z440 65),Z5747,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1499,Z6960,Z1499,Z1499⟩,(R u51 Z2636 51),Z3762⟩,⟨⟨(R u77 Z654 77),Z6034,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z7127,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,(R (R Z2970 u50 50) u57 57),Z4817⟩,⟨⟨Z1056,Z6252,Z1056,Z1056⟩,⟨(R u112 Z2061 112),Z7342,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3189,Z5139⟩⟩,⟨⟨⟨Z271,Z5583,Z271,Z271⟩,⟨(R u82 Z1335 82),Z6602,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R u48 Z2351 48),(R Z7675 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3559⟩,⟨⟨Z489,Z5799,Z489,Z489⟩,⟨(R u96 Z1547 96),(R Z6995 u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2734,Z3849⟩,⟨⟨(R u77 Z702 77),(R Z6080 u116 116),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R (R Z1897 u33 33) u53 53),Z7217,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u51 Z3016 51),Z4903⟩,⟨⟨Z1098,Z6410,Z1098,Z1098⟩,⟨(R Z2130 u97 97),(R Z7385 u116 116),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u48 (R u32 Z3283 32) 48),Z5213⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5658,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1402,Z6644,Z1402,Z1402⟩,⟨(R u48 Z2407 48),(R Z7754 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3632⟩,⟨⟨Z529,Z5830,Z529,Z529⟩,⟨(R u96 Z1606 96),Z7042,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u119 Z2823 119),Z3870⟩,⟨⟨Z777,Z6138,Z777,Z777⟩,⟨Z1943,Z7237,Z1943,Z1943⟩,Z3068,Z4996⟩,⟨⟨(R u82 Z1140 82),Z6448,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2172,Z7583,Z2172,Z2172⟩,Z3333,Z5301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5312,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u119 Z1178 119),Z6462,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2185,Z7590,Z2185,Z2185⟩,Z3372⟩,⟨⟨Z309,Z5677,Z309,Z309⟩,⟨Z1410,(R Z6656 u116 116),Z1410,Z1410⟩,⟨(R u112 Z2431 112),(R Z7803 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3641⟩,⟨⟨Z539,Z5847,Z539,Z539⟩,⟨(R u96 Z1646 96),Z7052,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u119 (R Z2836 u115 115) 119),Z3875⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6150,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1966,Z7246,Z1966,Z1966⟩,(R Z3099 u116 116),Z5025⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z5442,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u32 Z1221 32),Z6504,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u99 Z2235 99),Z7617,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3434⟩,⟨⟨(R Z374 u4 4),Z5716,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u96 Z1452 96),Z6904,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2483 112),Z3703⟩,⟨⟨(R Z591 u4 4),Z5870,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R (R Z1736 u33 33) u50 50),Z7107,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u113 Z2933 113),Z4760⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6206,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u119 (R u99 Z2020 99) 119),Z7324,(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,Z3156,Z5089⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z5498,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R Z1301 u81 81),Z6544,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2312,(R Z7646 u116 116),Z2312,Z2312⟩,Z3512⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z5752,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨(R u77 Z1511 77),Z6966,(R u77 Z1511 77),(R u77 Z1511 77)⟩,Z2648,Z3816⟩,⟨⟨(R u77 Z663 77),Z6056,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R Z1844 u4 4),(R Z7152 u116 116),(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R Z2994 u114 114),Z4850⟩,⟨⟨Z1070,(R Z6270 u116 116),Z1070,Z1070⟩,⟨(R u112 Z2074 112),Z7351,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3232 u55 55),Z5162⟩⟩,⟨⟨⟨Z282,Z5624,Z282,Z282⟩,⟨Z1356,Z6618,Z1356,Z1356⟩,⟨(R u112 Z2376 112),Z7687,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3575⟩,⟨⟨Z504,Z5805,Z504,Z504⟩,⟨(R u32 Z1575 32),(R Z7016 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R (R Z2755 u50 50) u53 53),Z3855⟩,⟨⟨Z741,Z6094,Z741,Z741⟩,⟨(R Z1920 u97 97),Z7224,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z3038,Z4920⟩,⟨⟨(R Z1116 u18 18),Z6424,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z2139,Z7570,Z2139,Z2139⟩,(R u112 (R u96 Z3310 96) 112),Z5254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5372,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u119 Z1189 119),(R Z6470 u116 116),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2193,Z7595,Z2193,Z2193⟩,Z3392⟩,⟨⟨Z320,Z5692,Z320,Z320⟩,⟨(R u32 Z1419 32),(R Z6668 u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2435 112),(R Z7818 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3656⟩,⟨⟨Z545,Z5857,Z545,Z545⟩,⟨(R u96 Z1652 96),Z7066,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2852,Z3882⟩,⟨⟨(R u82 Z920 82),Z6166,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1972,Z7256,Z1972,Z1972⟩,Z3108,Z5045⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5459,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1238 96),(R Z6510 u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2254 48),(R Z7622 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3452⟩,⟨⟨(R Z379 u4 4),Z5724,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1471,Z6912,Z1471,Z1471⟩,(R u113 Z2515 113),Z3710⟩,⟨⟨(R u77 Z646 77),Z5923,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R (R Z1760 u66 66) u97 97),Z7117,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u113 Z2939 113),Z4775⟩,⟨⟨(R u82 Z1016 82),Z6224,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u48 Z2035 48),Z7329,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3167,Z5120⟩⟩,⟨⟨⟨Z260,Z5503,Z260,Z260⟩,⟨Z1307,Z6552,Z1307,Z1307⟩,⟨(R u77 Z2330 77),Z7662,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3521⟩,⟨⟨Z471,Z5778,Z471,Z471⟩,⟨(R u32 Z1523 32),Z6972,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2714 113),Z3829⟩,⟨⟨(R u77 Z668 77),Z6070,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u99 (R u68 Z1851 68) 99),(R Z7161 u116 116),(R u99 (R u68 Z1851 68) 99),(R u99 (R u68 Z1851 68) 99)⟩,Z2999,Z4870⟩,⟨⟨Z1077,Z6284,Z1077,Z1077⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7357,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z3236 u55 55),Z5185⟩⟩,⟨⟨⟨Z289,Z5642,Z289,Z289⟩,⟨Z1375,Z6626,Z1375,Z1375⟩,⟨(R u112 Z2386 112),Z7709,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3614⟩,⟨⟨(R Z510 u66 66),Z5810,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1580 32),(R Z7024 u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2770,Z3860⟩,⟨⟨(R Z746 u13 13),Z6102,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1927,Z7228,Z1927,Z1927⟩,(R Z3047 u115 115),Z4936⟩,⟨⟨(R u82 Z1122 82),(R Z6428 u116 116),(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z2154,Z7575,Z2154,Z2154⟩,Z3323,Z5274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5407,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1195,Z6482,Z1195,Z1195⟩,⟨(R Z2210 u35 35),Z7607,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3397⟩,⟨⟨(R Z347 u67 67),Z5700,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1431 32),Z6688,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2469 48),Z7826,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3663⟩,⟨⟨Z557,Z5862,Z557,Z557⟩,⟨(R u96 Z1656 96),Z7097,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R Z2865 u55 55),Z3886⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z6184,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1981,(R Z7272 u116 116),Z1981,Z1981⟩,(R (R Z3130 u53 53) u57 57),Z5055⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5475,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z6522,Z1254,Z1254⟩,⟨(R u112 Z2273 112),Z7631,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3458⟩,⟨⟨Z403,Z5743,Z403,Z403⟩,⟨(R Z1489 u13 13),Z6924,(R Z1489 u13 13),(R Z1489 u13 13)⟩,(R u51 (R u49 Z2590 49) 51),Z3756⟩,⟨⟨(R u77 Z651 77),Z5950,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u99 Z1796 99),(R Z7122 u116 116),(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2962,Z4804⟩,⟨⟨(R u82 (R u68 Z1029 68) 82),Z6242,(R u82 (R u68 Z1029 68) 82),(R u82 (R u68 Z1029 68) 82)⟩,⟨(R u48 Z2048 48),Z7333,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3181,Z5132⟩⟩,⟨⟨⟨Z265,Z5531,Z265,Z265⟩,⟨Z1317,Z6564,Z1317,Z1317⟩,⟨(R u77 Z2341 77),Z7668,(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3528⟩,⟨⟨Z475,Z5785,Z475,Z475⟩,⟨(R u32 Z1534 32),Z6981,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2724 113),Z3842⟩,⟨⟨(R Z694 u13 13),(R Z6077 u116 116),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7182 u116 116),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u51 Z3007 51),Z4893⟩,⟨⟨(R Z1093 u81 81),Z6402,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2112,(R Z7377 u116 116),Z2112,Z2112⟩,Z3264,Z5189⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5647,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1389,Z6634,Z1389,Z1389⟩,⟨(R u48 Z2403 48),(R Z7721 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3618⟩,⟨⟨Z519,Z5814,Z519,Z519⟩,⟨(R u96 Z1603 96),Z7037,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2783 u114 114),Z3866⟩,⟨⟨(R u77 Z761 77),Z6126,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1934,Z7233,Z1934,Z1934⟩,Z3054,Z4965⟩,⟨⟨Z1131,Z6442,Z1131,Z1131⟩,⟨Z2164,Z7580,Z2164,Z2164⟩,Z3327,Z5284⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5414,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1215 32),Z6490,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u99 Z2229 99),(R Z7612 u116 116),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3424⟩,⟨⟨(R Z352 u67 67),Z5706,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1445 96),Z6888,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2476 112),(R Z7841 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3670⟩,⟨⟨Z565,Z5866,Z565,Z565⟩,⟨Z1723,Z7102,Z1723,Z1723⟩,(R u113 Z2924 113),Z4750⟩,⟨⟨(R Z957 u17 17),Z6192,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u99 Z2014 99),(R Z7282 u116 116),(R u99 Z2014 99),(R u99 Z2014 99)⟩,Z3151,Z5064⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z5479,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6530,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2285 112),Z7636,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3500⟩,⟨⟨(R u65 Z441 65),Z5748,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u77 Z1500 77),Z6961,(R u77 Z1500 77),(R u77 Z1500 77)⟩,(R u51 Z2637 51),Z3763⟩,⟨⟨(R u77 Z656 77),Z6040,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R Z7131 u116 116),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,(R (R Z2971 u50 50) u57 57),Z4831⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6256,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u112 Z2064 112),Z7343,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3206,Z5146⟩⟩,⟨⟨⟨Z272,Z5584,Z272,Z272⟩,⟨(R u82 Z1338 82),Z6604,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨(R u48 Z2360 48),(R Z7676 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3560⟩,⟨⟨Z495,Z5800,Z495,Z495⟩,⟨(R u96 Z1556 96),Z6998,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2748,Z3850⟩,⟨⟨(R u77 Z704 77),Z6082,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1899,Z7219,Z1899,Z1899⟩,Z3018,Z4904⟩,⟨⟨Z1099,Z6412,Z1099,Z1099⟩,⟨(R Z2133 u97 97),(R Z7386 u116 116),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u48 (R u32 Z3284 32) 48),Z5221⟩⟩,⟨⟨⟨Z300,Z5661,Z300,Z300⟩,⟨Z1406,Z6646,Z1406,Z1406⟩,⟨(R u48 Z2408 48),(R Z7756 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3633⟩,⟨⟨Z531,Z5831,Z531,Z531⟩,⟨(R u32 Z1628 32),Z7045,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u119 Z2827 119),Z3871⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6140,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1956,Z7240,Z1956,Z1956⟩,Z3073,Z4998⟩,⟨⟨Z1145,Z6450,Z1145,Z1145⟩,⟨Z2180,Z7585,Z2180,Z2180⟩,Z3335,Z5302⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23930 ok23930)
