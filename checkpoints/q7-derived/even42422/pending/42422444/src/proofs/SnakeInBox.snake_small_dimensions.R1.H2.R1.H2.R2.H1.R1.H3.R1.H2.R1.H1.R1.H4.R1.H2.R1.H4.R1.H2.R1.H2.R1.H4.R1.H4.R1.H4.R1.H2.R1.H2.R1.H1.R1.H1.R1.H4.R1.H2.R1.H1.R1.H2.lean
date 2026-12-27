import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s25477 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 7600770212876601507868) (lf 1138823) (lf 1138823)) (node (lf 11879702697) (lf 115459526115370) (lf 11879702697) (lf 11879702697)) (node (lf 134704470319301) (lf 909817289648668694) (lf 134704470319301) (lf 134704470319301)) (lf 69827243499579)) (node (node (lf 43433863553039) (lf 9150485875051465343020) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107741) (lf 8559919828922833928200) (lf 8389107741) (lf 8389107741)) (node (lf 16846119115) (lf 108862657576996) (lf 16846119115) (lf 16846119115)) (lf 3473693)) (node (node (lf 12550660253) (lf 7896161336625625464904) (lf 12550660253) (lf 12550660253)) (node (lf 127008023060679) (lf 747674506507763724) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 16778215466) (lf 1892547) (lf 1892547)) (lf 3375457)) (node (node (lf 1035927981128999046) (lf 1157560353292206088) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027432133) (lf 9529638926) (lf 14027432133) (lf 14027432133)) (node (lf 8255348851) (lf 9224471042715391262824) (lf 8255348851) (lf 8255348851)) (lf 7379400270195359711248))) (node (node (node (lf 1188989886728896521) (lf 7379454321087469649950) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12416622757) (lf 17248583748) (lf 12416622757) (lf 12416622757)) (node (lf 47834326425623) (lf 137447141097494) (lf 47834326425623) (lf 47834326425623)) (lf 69827243728991)) (node (node (lf 7600842271574581174410) (lf 7896134300734210031662) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12819292319) (lf 909801896485765128) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 882796790993469478) (lf 16980353237) (lf 16980353237)) (lf 3457321)) (node (node (lf 10478164998020239958028) (lf 9372062994310682837068) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 57729259970569) (lf 8560036924712169029644) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 9224317900536851087428) (lf 16577781959) (lf 16577781959)) (lf 3342697)) (node (node (lf 128104984289447) (lf 1157559254048997388) (lf 128104984289447) (lf 128104984289447)) (node (lf 122609439694991) (lf 7305658328797149446158) (lf 122609439694991) (lf 122609439694991)) (lf 13724936101522781667380) (lf 9371765723749927010320))) (node (node (node (lf 900812294652559497) (lf 7379481348182792060968) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16577405111) (lf 1157552661139882058) (lf 16577405111) (lf 16577405111)) (node (lf 1108007568621101254) (lf 1098989367538040854) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3219847)) (node (node (lf 7674566190327676371080) (lf 9371873829932193398836) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 2105533) (lf 9127149576) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 135251071254566) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 270361) (lf 9150666042126304673878) (lf 270361) (lf 270361)) (node (lf 128107668906121) (lf 7453376395475658784780) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 9076743949046417866822) (lf 132506789159081) (lf 132506789159081)) (lf 3309943)) (node (node (lf 26941055131685) (lf 141301337702422) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948559) (lf 7453367389375915655182) (lf 16174948559) (lf 16174948559)) (lf 69826975031351) (lf 6198817661073102192664))) (node (node (node (lf 112709673787531) (lf 9298059825442386935848) (lf 112709673787531) (lf 112709673787531)) (node (lf 16711622837) (lf 1157559260223012968) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 7748380198661611896868) (lf 14564270233) (lf 14564270233)) (lf 3211535)) (node (node (lf 2080579607) (lf 9298122883533751631926) (lf 2080579607) (lf 2080579607)) (node (lf 178126521434181) (lf 9224317867551502254088) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810649) (lf 1044946171204288554) (lf 1810649) (lf 1810649)) (lf 3490121)) (node (node (lf 125356406538405) (lf 88519813021704) (lf 125356406538405) (lf 125356406538405)) (node (lf 8634058123378647646346) (lf 127552744914956) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772262573) (lf 134153975529546) (lf 15772262573) (lf 15772262573)) (lf 3506559)) (node (node (lf 97318524477583) (lf 1157552658589745188) (lf 97318524477583) (lf 97318524477583)) (node (lf 12470512453668972429395) (lf 9076707889463073259534) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 113643749955258445950812216) (lf 7600842268271616311320)))) (node (node (node (node (lf 9597689991) (lf 7527055294175667142684) (lf 9597689991) (lf 9597689991)) (node (lf 11879686289) (lf 1318954) (lf 11879686289) (lf 11879686289)) (node (lf 14564368581) (lf 882796790993436694) (lf 14564368581) (lf 14564368581)) (lf 1144052860663447738)) (node (node (lf 1216014783430770703) (lf 9371873825534146887724) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12685058221) (lf 639585915353808904) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 9002920925262728740900) (lf 6241869853) (lf 6241869853)) (lf 3178789)) (node (node (lf 14698373277) (lf 9150548940839411433544) (lf 14698373277) (lf 14698373277)) (node (lf 127008023044231) (lf 909804095509020684) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443580645) (lf 108864805060676) (lf 16443580645) (lf 16443580645)) (lf 3514795)) (node (node (lf 31338833174565) (lf 882794047046451212) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832738445) (lf 6125057700878335901710) (lf 14832738445) (lf 14832738445)) (node (lf 8255332435) (lf 9224480056511715786868) (lf 8255332435) (lf 8255332435)) (lf 7526983229984559317008))) (node (node (node (lf 110510650499207) (lf 7895990176750040891422) (lf 110510650499207) (lf 110510650499207)) (node (lf 1548469) (lf 1157536168196784198) (lf 1548469) (lf 1548469)) (node (lf 65426780905495) (lf 1098986069003108374) (lf 65426780905495) (lf 65426780905495)) (lf 1153061709118423230)) (node (node (lf 9346855575561) (lf 9371873826633658515502) (lf 9346855575561) (lf 9346855575561)) (node (lf 499745) (lf 1125974681820774408) (lf 499745) (lf 499745)) (node (lf 6376087631) (lf 7305793449980110340134) (lf 6376087631) (lf 6376087631)) (lf 3195179)) (node (node (lf 14832345229) (lf 9371927887421373104206) (lf 14832345229) (lf 14832345229)) (node (lf 119310502125765) (lf 882782497342308364) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 137452107808836) (lf 1908841) (lf 1908841)) (lf 3441009)) (node (node (lf 6789194545579406164104) (lf 1157533965415399438) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 936862535504150670) (lf 91268994875406) (lf 936862535504150670) (lf 936862535504150670)) (lf 139104664461525) (lf 7600977371862391160848))) (node (node (node (lf 1171595) (lf 9150368779262130241576) (lf 1171595) (lf 1171595)) (node (lf 1107989974287311014) (lf 1157560357721391178) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901717) (lf 1098993765584617494) (lf 8120901717) (lf 8120901717)) (lf 3416479)) (node (node (lf 679959) (lf 9372062981116543303732) (lf 679959) (lf 679959)) (node (lf 1450145) (lf 8560181037701221892104) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 9224480013630762303526) (lf 17114587295) (lf 17114587295)) (lf 3260741)) (node (node (lf 1319065) (lf 9372026973210245202010) (lf 1319065) (lf 1319065)) (node (lf 8560262142083443753096) (lf 9076689873965052117004) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150634525732254580904) (lf 137452242026566) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3449251)) (node (node (lf 11068316686594672459788) (lf 141303619682326) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027432081) (lf 9076680867865308987406) (lf 14027432081) (lf 14027432081)) (lf 136905775308983) (lf 6862900447727854010392))) (node (node (node (lf 95118293082253) (lf 9150512894450206359592) (lf 95118293082253) (lf 95118293082253)) (node (lf 1414197357364871227) (lf 16510099574) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 67626072694859) (lf 945846087204552740) (lf 67626072694859) (lf 67626072694859)) (lf 3440913)) (node (node (lf 47830836387863) (lf 9372062982216054931510) (lf 47830836387863) (lf 47830836387863)) (node (lf 954875284611965122) (lf 135249057988616) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1777873) (lf 1126010965704917034) (lf 1777873) (lf 1777873)) (lf 3293515)) (node (node (lf 161631296618535) (lf 747686057956655112) (lf 161631296618535) (lf 161631296618535)) (node (lf 44535388872717) (lf 134149814779916) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992568731861164) (lf 9224471026222716846154) (lf 1080992568731861164) (lf 1080992568731861164)) (lf 1144046259834699888)) (node (node (lf 96768768655502) (lf 1157532867514368038) (lf 96768768655502) (lf 96768768655502)) (node (lf 119860996235458) (lf 9002956941965119864846) (lf 119860996235458) (lf 119860996235458)) (lf 136905641238713) (lf 9150485864056349065240)))) (node (node (node (node (lf 13355835527) (lf 9371846795140289593372) (lf 13355835527) (lf 13355835527)) (node (lf 16174686353) (lf 137449758998570) (lf 16174686353) (lf 16174686353)) (node (lf 16443416773) (lf 107756703268886) (lf 16443416773) (lf 16443416773)) (lf 2072701)) (node (node (lf 113809185431687) (lf 7896026214343152943150) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228341791) (lf 7748272096877392019464) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 9002956954059747770404) (lf 8389369933) (lf 8389369933)) (lf 3326245)) (node (node (lf 102265185861770) (lf 9371927884122838220872) (lf 102265185861770) (lf 102265185861770)) (node (lf 8486466154191170060422) (lf 1098955282677153804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876165) (lf 111063828348996) (lf 1876165) (lf 1876165)) (lf 3228003)) (node (node (lf 57727112224777) (lf 945832893064945676) (lf 57727112224777) (lf 57727112224777)) (node (lf 52232104534087) (lf 7453223274187839537166) (lf 52232104534087) (lf 52232104534087)) (lf 64329148440629) (lf 6715389541134645952528))) (node (node (node (lf 92919001391241) (lf 7600959365160463040542) (lf 92919001391241) (lf 92919001391241)) (node (lf 2007221) (lf 1157540566243360838) (lf 2007221) (lf 2007221)) (node (lf 135804250415303) (lf 1044943972181000214) (lf 135804250415303) (lf 135804250415303)) (lf 1056893)) (node (node (lf 82209907429036952849072136) (lf 9371909855430677545006) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564861) (lf 90169080578056) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 9224254833649393369126) (lf 6376054815) (lf 6376054815)) (lf 3457325)) (node (node (lf 52228882882575) (lf 9372081009808703979598) (lf 52228882882575) (lf 52228882882575)) (node (lf 114912455614601) (lf 9395585036) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 7748542346939895201862) (lf 66527500509225) (lf 66527500509225)) (lf 3539313)) (node (node (lf 8560118009301034123400) (lf 1044913185855119374) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436465229) (lf 891790796242894862) (lf 5436465229) (lf 5436465229)) (lf 1135043461982617780) (lf 9372026932528314974224))) (node (node (node (lf 24740957921293) (lf 9371765736944066543656) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639529) (lf 1157552661676752978) (lf 8120639529) (lf 8120639529)) (node (lf 14564384981) (lf 1099005860212703254) (lf 14564384981) (lf 14564384981)) (lf 3547567)) (node (node (lf 14295670937) (lf 9371846809433940754486) (lf 14295670937) (lf 14295670937)) (node (lf 1614019) (lf 7748542312855034740744) (lf 1614019) (lf 1614019)) (node (lf 729169) (lf 13153894442) (lf 729169) (lf 729169)) (lf 3211591)) (node (node (lf 1315079681447624741) (lf 9372081032898448162936) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 58829979623499) (lf 9002920912068589207564) (lf 58829979623499) (lf 58829979623499)) (node (lf 8255266891) (lf 8560235117180634153034) (lf 8255266891) (lf 8255266891)) (lf 3219847)) (node (node (lf 11611185293) (lf 141298250367012) (lf 11611185293) (lf 11611185293)) (node (lf 1728595) (lf 8560181040999756775438) (lf 1728595) (lf 1728595)) (lf 1144050661371592886) (lf 8043492068447412797464))) (node (node (node (lf 774704907479523466) (lf 9298122875837170237480) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16845889723) (lf 1157560360539963508) (lf 16845889723) (lf 16845889723)) (node (lf 14832853195) (lf 7453367401470543560740) (lf 14832853195) (lf 14832853195)) (lf 3375385)) (node (node (lf 5838921751) (lf 7896134307331279798330) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 9224479997138087886856) (lf 1630279) (lf 1630279)) (node (lf 1712289) (lf 1108000964973576234) (lf 1712289) (lf 1712289)) (lf 3277139)) (node (node (lf 96218610196615) (lf 1157533965012746248) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912724082885) (lf 9224470992137856385036) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 9076843034835289964626) (lf 1974385) (lf 1974385)) (lf 5829855753602429288464)) (node (node (lf 1450033) (lf 17248337958) (lf 1450033) (lf 1450033)) (node (lf 12544200349672429731908) (lf 9076842997451894620174) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2056315) (lf 9371873814539030609944)))) (node (node (node (node (lf 22541666230281) (lf 9371909845535072895004) (lf 22541666230281) (lf 22541666230281)) (node (lf 1523894) (lf 1157536168062566468) (lf 1523894) (lf 1523894)) (node (lf 48934106488855) (lf 127550328487958) (lf 48934106488855) (lf 48934106488855)) (lf 16980599029)) (node (node (lf 113810124955783) (lf 8855337970971087274030) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819325103) (lf 9076437670186895654920) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 134151425392676) (lf 14832853197) (lf 14832853197)) (lf 3260711)) (node (node (lf 119859250970762) (lf 9372081006510169096264) (lf 119859250970762) (lf 119859250970762)) (node (lf 57729259987013) (lf 90169349013516) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 8560235113882099269700) (lf 15369543845) (lf 15369543845)) (lf 3178857)) (node (node (lf 101716168335525) (lf 1157552656979132428) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858300559) (lf 9002749776382260445198) (lf 114912858300559) (lf 114912858300559)) (lf 68727329169461) (lf 7379481334988652527632))) (node (node (node (lf 756688309946753158) (lf 8043744273325080887326) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 65424767508519) (lf 1157559257941311558) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571270) (lf 1126008766681628694) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105597)) (node (node (lf 114908697059469) (lf 9372080992216517935150) (lf 114908697059469) (lf 114908697059469)) (node (lf 2105535) (lf 891787497708011528) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 115459861659686) (lf 14967070927) (lf 14967070927)) (lf 3408193)) (node (node (lf 14966579343) (lf 9372062998708729348180) (lf 14966579343) (lf 14966579343)) (node (lf 128107132035269) (lf 107761535320076) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361843598065704) (lf 9224281872839343685702) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3162487)) (node (node (lf 1342130966160048171) (lf 17248141326) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 7583965257) (lf 9529802766) (lf 7583965257) (lf 7583965257)) (lf 69827109511283) (lf 6198808653873847435288))) (node (node (node (lf 1207006484530069517) (lf 7600959370658021179432) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12416639129) (lf 1157560358258262098) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 1126034055449444374) (lf 14564368585) (lf 14564368585)) (lf 3227913)) (node (node (lf 116560313417880) (lf 9371873831031705026614) (lf 116560313417880) (lf 116560313417880)) (node (lf 1613893) (lf 8560235080896750436360) (lf 1613893) (lf 1613893)) (node (lf 1827033) (lf 945864778902454314) (lf 1827033) (lf 1827033)) (lf 3342663)) (node (node (lf 99517413531813) (lf 630578716837249032) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410416455883) (lf 115458116829196) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925323) (lf 9224317903835385970762) (lf 1925323) (lf 1925323)) (lf 3473789)) (node (node (lf 26941189349415) (lf 909817295487451172) (lf 26941189349415) (lf 26941189349415)) (node (lf 7718215763) (lf 7748542316153569624078) (lf 7718215763) (lf 7718215763)) (lf 66528440393833) (lf 6420223625954293252120))) (node (node (node (lf 918828892453732493) (lf 7527055302971760164908) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094074909) (lf 6124949611188743929864) (lf 4094074909) (lf 4094074909)) (node (lf 16846151899) (lf 9002893903664964468772) (lf 16846151899) (lf 16846151899)) (lf 3490073)) (node (node (lf 12416393353) (lf 9372062984415078187066) (lf 12416393353) (lf 12416393353)) (node (lf 179226167279687) (lf 78074720927756) (lf 179226167279687) (lf 179226167279687)) (node (lf 1892581) (lf 1108013059601661994) (lf 1892581) (lf 1892581)) (lf 3424597)) (node (node (lf 127005875364007) (lf 1157552656710696968) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 882783596853772302) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145169) (lf 137453047332946) (lf 16175145169) (lf 16175145169)) (lf 7526956208386795044880)) (node (node (lf 3288670225) (lf 108862456250410) (lf 3288670225) (lf 3288670225)) (node (lf 14564368595) (lf 9076897040647423164430) (lf 14564368595) (lf 14564368595)) (lf 69827377979451) (lf 9372062965723380514840))))) (node (node (node (node (node (lf 1597575) (lf 7895918118056491204636) (lf 1597575) (lf 1597575)) (node (lf 11879702673) (lf 141301337702442) (lf 11879702673) (lf 11879702673)) (node (lf 14295916741) (lf 11006148630) (lf 14295916741) (lf 14295916741)) (lf 139105067032763)) (node (node (lf 43433863667727) (lf 9371846803936382615596) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685107381) (lf 76974940848136) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675210) (lf 9224263839749136498724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490077)) (node (node (lf 14698143901) (lf 9371900862525073948744) (lf 14698143901) (lf 14698143901)) (node (lf 118210990497927) (lf 76968632696844) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 1108019656671526954) (lf 1925315) (lf 1925315)) (lf 3408225)) (node (node (lf 1035927981531652230) (lf 725157614727577612) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027432077) (lf 1098956382188781582) (lf 14027432077) (lf 14027432077)) (node (lf 7852679251) (lf 9224480049914646020200) (lf 7852679251) (lf 7852679251)) (lf 7600761199080276983824))) (node (node (node (lf 1188989886728962057) (lf 9150341752166807830558) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1515701) (lf 1157559257807093828) (lf 1515701) (lf 1515701)) (node (lf 65426781003799) (lf 909834881834975254) (lf 65426781003799) (lf 65426781003799)) (lf 14093889002893308837950)) (node (node (lf 7600842271574581174406) (lf 8855364992568851546158) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 17114325175) (lf 1044909887320145928) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 891803990382428198) (lf 14832803997) (lf 14832803997)) (lf 3506473)) (node (node (lf 1286285) (lf 9372081008709192351820) (lf 1286285) (lf 1286285)) (node (lf 99135754527527676485877828) (lf 91268860657676) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 9003056050843736145988) (lf 16577781927) (lf 16577781927)) (lf 3285391)) (node (node (lf 101716168335497) (lf 141296773808142) (lf 101716168335497) (lf 101716168335497)) (node (lf 122609439662223) (lf 7453232281387094294542) (lf 122609439662223) (lf 122609439662223)) (lf 139104933028021) (lf 7527172381168909221904))) (node (node (node (lf 9597722763) (lf 7600842277067709333544) (lf 9597722763) (lf 9597722763)) (node (lf 12819292327) (lf 13557309514) (lf 12819292327) (lf 12819292327)) (node (lf 1108007568553951430) (lf 1107996566926999574) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3252619)) (node (node (lf 7674638256168252850316) (lf 9371909858729212428340) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515697) (lf 1098953083654062088) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 137450094542886) (lf 14967038111) (lf 14967038111)) (lf 3178821)) (node (node (lf 270353) (lf 9372026971011221946454) (lf 270353) (lf 270353)) (node (lf 8560262142083443769540) (lf 7748524300655548481548) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063176) (lf 9224317901636362715206) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342711)) (node (node (lf 33538124898341) (lf 141302814277654) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448465) (lf 7748515294555805351950) (lf 14027448465) (lf 14027448465)) (lf 13798732086666477846582) (lf 6346391613663047041048))) (node (node (node (lf 95118293049483) (lf 9371846801737359360040) (lf 95118293049483) (lf 95118293049483)) (node (lf 16711622825) (lf 1157560359734657128) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 91270471270436) (lf 16711884953) (lf 16711884953)) (lf 3244303)) (node (node (lf 3691192343) (lf 9371909859828724056118) (lf 3691192343) (lf 3691192343)) (node (lf 178126521466949) (lf 127552476479496) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810641) (lf 13556596778) (lf 1810641) (lf 1810641)) (lf 3162443)) (node (node (lf 125356406571173) (lf 141296371154952) (lf 125356406571173) (lf 125356406571173)) (node (lf 8634058124478159274122) (lf 9003056020057410568204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15369609389) (lf 135253487173706) (lf 15369609389) (lf 15369609389)) (lf 1144021519950659638)) (node (node (lf 105015105872015) (lf 11007172644) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410953392339) (lf 9224281842053018107918) (lf 120410953392339) (lf 120410953392339)) (lf 113643749955258445145505848) (lf 7895990173451506008088)))) (node (node (node (node (lf 11208302727) (lf 7600842270470639566876) (lf 11208302727) (lf 11208302727)) (node (lf 16174686381) (lf 2105386) (lf 16174686381) (lf 16174686381)) (node (lf 16443449557) (lf 909818389160312854) (lf 16443449557) (lf 16443449557)) (lf 9372081034554964132026)) (node (node (lf 113809185431691) (lf 9372026947921477763116) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685058205) (lf 6051171642093026263048) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 9076707901557701165092) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 14698143883) (lf 9298122893429356281928) (lf 14698143883) (lf 14698143883)) (node (lf 8486466157489772093634) (lf 945832893064855564) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638241477) (lf 9002902928456405270596) (lf 15638241477) (lf 15638241477)) (lf 3539297)) (node (node (lf 22542605918217) (lf 1157532865769537548) (lf 22542605918217) (lf 22542605918217)) (node (lf 8117504253868195217548) (lf 738668407033200654) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007157) (lf 7895918111459421437968))) (node (node (node (lf 92919001325703) (lf 7527091324072197799966) (lf 92919001325703) (lf 92919001325703)) (node (lf 16443220149) (lf 945864778902454305) (lf 16443220149) (lf 16443220149)) (node (lf 103367511432038939215052822) (lf 1126007667169984534) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1153061708849987774)) (node (node (lf 44531361882121) (lf 8855401021365870575662) (lf 44531361882121) (lf 44531361882121)) (node (lf 466993) (lf 7453223270889304653832) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 7748515307749944885286) (lf 6376087583) (lf 6376087583)) (lf 3244331)) (node (node (lf 14832345229) (lf 9150666037728258162766) (lf 14832345229) (lf 14832345229)) (node (lf 128106595147973) (lf 909804095509184524) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 9076897070334237114436) (lf 66528037642313) (lf 66528037642313)) (lf 3457393)) (node (node (lf 8560118009301034123428) (lf 909815644944941070) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 999913480378728590) (lf 9002758783581515202574) (lf 999913480378728590) (lf 999913480378728590)) (lf 139104664330421) (lf 9371864802941729341456))) (node (node (node (lf 13624270987) (lf 7379517376979811090472) (lf 13624270987) (lf 13624270987)) (node (lf 3825655861) (lf 1126010968322555978) (lf 3825655861) (lf 3825655861)) (node (lf 5973385241) (lf 1108000964973576214) (lf 5973385241) (lf 5973385241)) (lf 3449251)) (node (node (lf 18388500502) (lf 9372080995515052818484) (lf 18388500502) (lf 18388500502)) (node (lf 2105521) (lf 108860778528776) (lf 2105521) (lf 2105521)) (node (lf 9371950412022486253726) (lf 891820483057057834) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3293509)) (node (node (lf 1319057) (lf 9372063002007264231514) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 9224263826554996965388) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 9076897071433748742214) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3473785)) (node (node (lf 11879686309) (lf 141303753916438) (lf 11879686309) (lf 11879686309)) (node (lf 16174948553) (lf 9224254820455253835790) (lf 16174948553) (lf 16174948553)) (lf 135805189939383) (lf 7526983234382605828120))) (node (node (node (lf 112710479126669) (lf 9298086847040151207976) (lf 112710479126669) (lf 112710479126669)) (node (lf 1548475) (lf 17248993398) (lf 1548475) (lf 1548475)) (node (lf 12765570287955625001034) (lf 11006197796) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3457297)) (node (node (lf 47832447000599) (lf 9372080996614564446262) (lf 47832447000599) (lf 47832447000599)) (node (lf 1026932878649893058) (lf 137448081276936) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2105561) (lf 1044950569250865194) (lf 2105561) (lf 2105561)) (lf 3342667)) (node (node (lf 161631833489447) (lf 1157516372826439688) (lf 161631833489447) (lf 161631833489447)) (node (lf 12249052440094493458500) (lf 135249326424076) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1135039063197843628) (lf 9224480033421971603530) (lf 1135039063197843628) (lf 1135039063197843628)) (lf 1144050657881211000)) (node (node (lf 104465417232526) (lf 1044926383820439590) (lf 104465417232526) (lf 104465417232526)) (node (lf 119861130453186) (lf 9224317870850037137422) (lf 119861130453186) (lf 119861130453186)) (lf 9445854497302812229816) (lf 9371846792941266337816)))) (node (node (node (node (lf 13356032135) (lf 7600977378459460927516) (lf 13356032135) (lf 13356032135)) (node (lf 12550856885) (lf 141304022384682) (lf 12550856885) (lf 12550856885)) (node (lf 9003002018649834406084) (lf 108856349114390) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14020102025499227619420)) (node (node (lf 113811198713999) (lf 9150404811357684154414) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228309039) (lf 8559928836122088685576) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 9076743930354720194596) (lf 6241755165) (lf 6241755165)) (lf 3162407)) (node (node (lf 119857371906186) (lf 9372026963314640552008) (lf 119857371906186) (lf 119857371906186)) (node (lf 8486466157489704943750) (lf 1107962482066112524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876133) (lf 9002920942854914785348) (lf 1876133) (lf 1876133)) (lf 3260771)) (node (node (lf 89464347826477860678582280) (lf 945844441829752844) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 43435743043599) (lf 7748371179367729233934) (lf 43435743043599) (lf 43435743043599)) (lf 68727597867093) (lf 7379472327789397770256))) (node (node (node (lf 110511187435657) (lf 9371846796239801221150) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702859460773) (lf 1157552660871446598) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631495) (lf 13288128534) (lf 122609976631495) (lf 122609976631495)) (lf 1056889)) (node (node (lf 82209907429036952849055752) (lf 9150666020136072118318) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564857) (lf 7748380183268449107976) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 7453376409769309945894) (lf 8523604047) (lf 8523604047)) (lf 3424565)) (node (node (lf 10551960982613844549654) (lf 9371909876321398472788) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 128107668906183) (lf 1107962482066276364) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361844068098120) (lf 111063962566726) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3178869)) (node (node (lf 8560118009301034107016) (lf 1044913187533422606) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7583965263) (lf 909805195020812302) (lf 7583965263) (lf 7583965263)) (lf 1117027413064843444) (lf 9372062961325334003728))) (node (node (node (lf 42333143965709) (lf 7379535391378320605224) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639513) (lf 14094180434) (lf 8120639513) (lf 8120639513)) (node (lf 14564384969) (lf 16375513110) (lf 14564384969) (lf 14564384969)) (lf 3383707)) (node (node (lf 14295670941) (lf 9371864823832450269238) (lf 14295670941) (lf 14295670941)) (node (lf 1630403) (lf 111059801817096) (lf 1630403) (lf 1630403)) (node (lf 663585) (lf 1098986069003108394) (lf 663585) (lf 663585)) (lf 3227975)) (node (node (lf 160531650773029) (lf 141302814277665) (lf 160531650773029) (lf 160531650773029)) (node (lf 1486246156383649867) (lf 9076707888363561631756) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 8255266859) (lf 115462277578826) (lf 8255266859) (lf 8255266859)) (lf 3391869)) (node (node (lf 12684992653) (lf 882795697723179044) (lf 12684992653) (lf 12684992653)) (node (lf 50033618231379) (lf 108861181181966) (lf 50033618231379) (lf 50033618231379)) (lf 1117028512710705334) (lf 8855148807692109463576))) (node (node (node (lf 918820095555379338) (lf 9372026945722454507560) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 2056379) (lf 1157562559563251828) (lf 2056379) (lf 2056379)) (node (lf 16846135515) (lf 7748515306650433257508) (lf 16846135515) (lf 16846135515)) (lf 3408153)) (node (node (lf 1253401) (lf 8855401027962940342330) (lf 1253401) (lf 1253401)) (node (lf 47834058006599) (lf 639588114377064460) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445732885817342951584) (lf 1126015363751493674) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293523)) (node (node (lf 100616656707719) (lf 945844441561317384) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027432139) (lf 9224479999337111142412) (lf 14027432139) (lf 14027432139)) (node (lf 1657395039200477232) (lf 9224416987425234813010) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 6198790635077291409424)) (node (node (lf 3288719405) (lf 1157559255793827878) (lf 3288719405) (lf 3288719405)) (node (lf 12544308438262711230546) (lf 134149948997646) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 69827377979507) (lf 9371900836136794882072)))) (node (node (node (node (lf 40133852274697) (lf 9372026939125384740892) (lf 40133852274697) (lf 40133852274697)) (node (lf 1482805) (lf 945863684692525124) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 344086) (lf 65426915254295) (lf 65426915254295)) (lf 16980599005)) (node (node (lf 6420178585566483398790) (lf 9150485876150976970798) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819325087) (lf 74769609441288) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 135250937036836) (lf 16980353243) (lf 16980353243)) (lf 3309863)) (node (node (lf 1286173) (lf 9371873843126332932172) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 7231871351402665394188) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 115461874925636) (lf 16577798375) (lf 16577798375)) (lf 3211625)) (node (node (lf 92919941079177) (lf 10805673996) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858267791) (lf 9076536752677232869390) (lf 114912858267791) (lf 114912858267791)) (lf 13724936103172250681428) (lf 7527055287578597376016))) (node (node (node (lf 900803498022609030) (lf 9372026940224896368670) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 65425170161703) (lf 1157560357452955718) (lf 65425170161703) (lf 65425170161703)) (node (lf 999917878962176198) (lf 945866977925742614) (lf 999917878962176198) (lf 999917878962176198)) (lf 2105593)) (node (node (lf 97316511015049) (lf 9371765743541136310324) (lf 97316511015049) (lf 97316511015049)) (node (lf 1548473) (lf 909801896485928968) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 127554489745446) (lf 17114587355) (lf 17114587355)) (lf 3440961)) (node (node (lf 999903581619609742) (lf 9372081013107238862932) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 114912455598217) (lf 9002893890470824935436) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 8560235114981610897478) (lf 132506789404873) (lf 132506789404873)) (lf 3211639)) (node (node (lf 1342130966965354539) (lf 1157559254183215118) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 7583965201) (lf 1098956382188945422) (lf 7583965201) (lf 7583965201)) (lf 69827109511255) (lf 6346382606463792283672))) (node (node (node (lf 1207006484530167821) (lf 7896107275837910876200) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16711622839) (lf 1126015366369067090) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 1126035154961088534) (lf 16711885013) (lf 16711885013)) (lf 3293449)) (node (node (lf 14228553880) (lf 9371900852629469298742) (lf 14228553880) (lf 14228553880)) (node (lf 46734412161093) (lf 115457848393736) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 13288128554) (lf 1827025) (lf 1827025)) (lf 3408201)) (node (node (lf 125906229502117) (lf 630578723279699976) (lf 125906229502117) (lf 125906229502117)) (node (lf 8634058124478226456770) (lf 9002956940865608237068) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250187) (lf 127556905664586) (lf 16846250187) (lf 16846250187)) (lf 3506557)) (node (node (lf 26941189316623) (lf 1157536165915082788) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 8560199055398266290190) (lf 6107619411) (lf 6107619411)) (lf 66528440393817) (lf 6420241640352802766872))) (node (node (node (lf 1171471) (lf 9371765739143089799212) (lf 1171471) (lf 1171471)) (node (lf 8389107765) (lf 7231754255613330292744) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855819) (lf 9076680879959936892964) (lf 138003407855819) (lf 138003407855819)) (lf 3375389)) (node (node (lf 14563877001) (lf 8855365006862502707272) (lf 14563877001) (lf 14563877001)) (node (lf 179226167328839) (lf 9002650696090946486284) (lf 179226167328839) (lf 179226167328839)) (node (lf 1925349) (lf 1126027458379579434) (lf 1925349) (lf 1925349)) (lf 3359063)) (node (node (lf 819750800968704134) (lf 10805641224) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14832738507) (lf 891790796242731022) (lf 14832738507) (lf 14832738507)) (node (lf 16175145137) (lf 9076897078030818508882) (lf 16175145137) (lf 16175145137)) (lf 7895891089861657165840)) (node (node (lf 7583703081) (lf 141300532297770) (lf 7583703081) (lf 7583703081)) (node (lf 121510330785989) (lf 9224470993237368012814) (lf 121510330785989) (lf 121510330785989)) (lf 68727732068443) (lf 9372080980121890029592))))) (node (node (node (node (node (lf 1597579) (lf 7379472334386467536924) (lf 1597579) (lf 1597579)) (node (lf 16174686383) (lf 141302814277674) (lf 16174686383) (lf 16174686383)) (node (lf 16443416787) (lf 1098968476816801814) (lf 16443416787) (lf 16443416787)) (lf 140204578660539)) (node (node (lf 1216014782356914191) (lf 7600977387255553949740) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12685107373) (lf 9002641686692668473352) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 8560199067492894195748) (lf 6241869909) (lf 6241869909)) (lf 3359007)) (node (node (lf 12550643851) (lf 8043744296414825070664) (lf 12550643851) (lf 12550643851)) (node (lf 127007083520135) (lf 882782497342144524) (lf 127007083520135) (lf 127007083520135)) (node (lf 128658297356482) (lf 1126034055449444394) (lf 128658297356482) (lf 128658297356482)) (lf 3440993)) (node (node (lf 1384489) (lf 738678858970333196) (lf 1384489) (lf 1384489)) (node (lf 14832738501) (lf 1107963581577740302) (lf 14832738501) (lf 14832738501)) (node (lf 8255365235) (lf 135256305746036) (lf 8255365235) (lf 8255365235)) (lf 6346391609265000529936))) (node (node (node (lf 84122371432583) (lf 7527046288075924013086) (lf 84122371432583) (lf 84122371432583)) (node (lf 16443187381) (lf 1157560357318737988) (lf 16443187381) (lf 16443187381)) (node (lf 52232641372183) (lf 1044942872669356054) (lf 52232641372183) (lf 52232641372183)) (lf 1153061709118619870)) (node (node (lf 7600842271574514024582) (lf 9150512897748741242926) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 17114325167) (lf 9126985736) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 945847186716180518) (lf 16980353229) (lf 16980353229)) (lf 3522857)) (node (node (lf 1810589) (lf 9150548944137946316878) (lf 1810589) (lf 1810589)) (node (lf 99135754527527676485877768) (lf 9002758782482003574796) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 134153572876356) (lf 15503777959) (lf 15503777959)) (lf 3375473)) (node (node (lf 128104447402121) (lf 738678859104550926) (lf 128104447402121) (lf 128104447402121)) (node (lf 999913480378728646) (lf 7748380186566983991310) (lf 999913480378728646) (lf 999913480378728646)) (lf 136905641205941) (lf 7600959357463881646096))) (node (node (node (lf 1155211) (lf 7895990182247599030312) (lf 1155211) (lf 1155211)) (node (lf 16577454263) (lf 17248632906) (lf 16577454263) (lf 16577454263)) (node (lf 5973401685) (lf 1126010965704917014) (lf 5973401685) (lf 5973401685)) (lf 3318163)) (node (node (lf 7674638256168252850312) (lf 9371927873127721943092) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1515681) (lf 107761266884616) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 9076897053841562697766) (lf 17114587343) (lf 17114587343)) (lf 3195205)) (node (node (lf 1319071) (lf 9372062999808240975958) (lf 1319071) (lf 1319071)) (node (lf 7969930299079227113608) (lf 108861046964236) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063144) (lf 9003056051943247773766) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408249)) (node (node (lf 24741897609229) (lf 1318934) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432137) (lf 8560172033800502018062) (lf 14027432137) (lf 14027432137)) (lf 13798705064518622036022) (lf 6420178589958019465240))) (node (node (node (lf 112710479093899) (lf 9371864816135868874792) (lf 112710479093899) (lf 112710479093899)) (node (lf 16711622809) (lf 1157562558757945448) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 882795691481841700) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 5838675991) (lf 9150666024534118629430) (lf 5838675991) (lf 5838675991)) (node (lf 117111747322053) (lf 9003056017858387312648) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105565) (lf 1098989367538040874) (lf 2105565) (lf 2105565)) (lf 3195211)) (node (node (lf 1368103) (lf 738678858701897736) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 9076842996352382992396) (lf 1679437) (lf 1679437)) (node (lf 1135039063198040268) (lf 137452510462026) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 1144024269602144328)) (node (node (lf 855780697969049742) (lf 17248321572) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 981902380739748034) (lf 8560235084195285319694) (lf 981902380739748034) (lf 981902380739748034)) (lf 113643749955257345633878072) (lf 7527091320773662916632)))) (node (node (node (node (lf 13355786375) (lf 9371765730346996776988) (lf 13355786375) (lf 13355786375)) (node (lf 11879653521) (lf 141303619682346) (lf 11879653521) (lf 11879653521)) (node (lf 134705007206597) (lf 11140382742) (lf 134705007206597) (lf 134705007206597)) (lf 1135045110511911098)) (node (node (lf 87420906365063) (lf 9372080991117006307372) (lf 87420906365063) (lf 87420906365063)) (node (lf 16980091061) (lf 7305550239107557474312) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 8560235096289913225252) (lf 8389369941) (lf 8389369941)) (lf 3227941)) (node (node (lf 14698373279) (lf 9371909869724328706120) (lf 14698373279) (lf 14698373279)) (node (lf 7896134315035445444742) (lf 1044912086343401484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241445) (lf 9224263857341322543172) (lf 15638241445) (lf 15638241445)) (lf 3162467)) (node (node (lf 57727112241189) (lf 1157533965281181708) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 7231862345302922264590) (lf 1695823) (lf 1695823)) (lf 66528306159701) (lf 7379454313390888255504))) (node (node (node (lf 110511187370119) (lf 7896026205547059920926) (lf 110511187370119) (lf 110511187370119)) (node (lf 1482917) (lf 945864784204152902) (lf 1482917) (lf 1482917)) (node (lf 119311441748167) (lf 909835981346619414) (lf 119311441748167) (lf 119311441748167)) (lf 2105473)) (node (node (lf 82209907356971112272592904) (lf 9150548926545760272430) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 401441) (lf 7748371176069194350600) (lf 401441) (lf 401441)) (node (lf 6376054863) (lf 107763280150566) (lf 6376054863) (lf 6376054863)) (lf 3309867)) (node (node (lf 1302559) (lf 9372026966613175435342) (lf 1302559) (lf 1302559)) (node (lf 110514274869385) (lf 945832893065019404) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 9224471022924181962820) (lf 66528037642281) (lf 66528037642281)) (lf 3482023)) (node (node (lf 8560081976655523119240) (lf 945844441963970574) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 999913480378695822) (lf 9076545759876487626766) (lf 999913480378695822) (lf 999913480378695822)) (lf 1135043461982748884) (lf 9371873810140984098832))) (node (node (node (lf 1663115) (lf 8855256902879259574312) (lf 1663115) (lf 1663115)) (node (lf 8120639543) (lf 1157562556744679498) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 1126015363751493654) (lf 8120901705) (lf 8120901705)) (lf 3482023)) (node (node (lf 12147990681) (lf 8855337975369133785142) (lf 12147990681) (lf 12147990681)) (node (lf 2105505) (lf 9002902895471056437256) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 909834881834975274) (lf 778329) (lf 778329)) (lf 3342661)) (node (node (lf 1351717) (lf 9372063014101892137072) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 8560199054298754662412) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052578913616040) (lf 9224471024023693590598) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506553)) (node (node (lf 11879686285) (lf 747687708901818404) (lf 11879686285) (lf 11879686285)) (node (lf 14027399313) (lf 7453376396575170412558) (lf 14027399313) (lf 14027399313)) (lf 1144050661371723990) (lf 7600770210677578252312))) (node (node (node (lf 112711552868493) (lf 8855401018067335692328) (lf 112711552868493) (lf 112711552868493)) (node (lf 16845873339) (lf 16778535034) (lf 16845873339) (lf 16845873339)) (node (lf 121510733439179) (lf 1098968476816850980) (lf 121510733439179) (lf 121510733439179)) (lf 3490065)) (node (node (lf 3691241495) (lf 9298059835337991585850) (lf 3691241495) (lf 3691241495)) (node (lf 1026937276696404162) (lf 9076897037348888281096) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1777825) (lf 14093533226) (lf 1777825) (lf 1777825)) (lf 3391821)) (node (node (lf 161631833538599) (lf 88519813185544) (lf 161631833538599) (lf 161631833538599)) (node (lf 12249052440094493458444) (lf 137448349712396) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1135035764260307116) (lf 127557442535506) (lf 1135035764260307116) (lf 1135035764260307116)) (lf 1144052856904466556)) (node (node (lf 855780697969049742) (lf 1157552658723962918) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1744981) (lf 127552879132686) (lf 1744981) (lf 1744981)) (lf 9445854497302006923448) (lf 7896125281440327368728)))) (node (node (node (node (lf 891803995215036551) (lf 9371864809538799108124) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1491124) (lf 1157533969039278148) (lf 1491124) (lf 1491124)) (node (lf 1761367) (lf 111055640805398) (lf 1761367) (lf 1761367)) (lf 14020102025499227422780)) (node (node (lf 113810124955787) (lf 7600959373956556062766) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228243487) (lf 78074452492296) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 127554355527716) (lf 8389369885) (lf 8389369885)) (lf 3211559)) (node (node (lf 119859250970780) (lf 9298276015816687157320) (lf 119859250970780) (lf 119859250970780)) (node (lf 1646665) (lf 1125976880844029964) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 9076707919149887209540) (lf 16443547845) (lf 16443547845)) (lf 3309923)) (node (node (lf 89464347826477860678565896) (lf 945832896219463692) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 52232104501263) (lf 8560027918612425900046) (lf 52232104501263) (lf 52232104501263)) (lf 68727597867061) (lf 7600833256674315042832))) (node (node (node (lf 110512261177481) (lf 7600977379558972555294) (lf 110512261177481) (lf 110512261177481)) (node (lf 16443154597) (lf 13288874054) (lf 16443154597) (lf 16443154597)) (node (lf 135804653068499) (lf 1098987168514752534) (lf 135804653068499) (lf 135804653068499)) (lf 1056881)) (node (node (lf 79724190736521) (lf 9372026949020989390894) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564849) (lf 8560036922513145774088) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 7748542329347709157414) (lf 6375989279) (lf 6375989279)) (lf 3506491)) (node (node (lf 10551960982613844549646) (lf 9371927890719907987540) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 119310502125705) (lf 7305793435686459179020) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361844068098088) (lf 9002920943954426413126) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3277173)) (node (node (lf 32438747504683) (lf 1157552657113350158) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965261) (lf 945833992576647182) (lf 7583965261) (lf 7583965261)) (lf 1135041811574325428) (lf 9372080975723843518480))) (node (node (node (lf 42334217707533) (lf 8855274917277769089064) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639157) (lf 17248698450) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 16509747222) (lf 16711885015) (lf 16711885015)) (lf 3178761)) (node (node (lf 12080873624) (lf 7896134305132256542774) (lf 12080873624) (lf 12080873624)) (node (lf 1663171) (lf 9002920909869565952008) (lf 1663171) (lf 1663171)) (node (lf 106390194915959185433296928) (lf 1126007667169984554) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260743)) (node (node (lf 160532187643941) (lf 2105377) (lf 160532187643941) (lf 160532187643941)) (node (lf 1486246157188956235) (lf 9224281840953506480140) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 7181262891) (lf 9002956974950468698186) (lf 7181262891) (lf 7181262891)) (lf 3416479)) (node (node (lf 846773498580074636) (lf 1157532867380150308) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 63227757764691) (lf 9002902898769591320590) (lf 63227757764691) (lf 63227757764691)) (lf 1144050110474928310) (lf 9371657641756916432920))) (node (node (node (lf 918828891648401546) (lf 9372062974519473537064) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4094124077) (lf 1157562559697469558) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066955) (lf 8560172045895129923620) (lf 122610245066955) (lf 122610245066955)) (lf 3424537)) (node (node (lf 10330573028833030774806) (lf 9150548933142830039098) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1468220762757857351) (lf 7748272099076415275020) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 942187) (lf 15570108458) (lf 942187) (lf 942187)) (lf 3342675)) (node (node (lf 127005875314855) (lf 1157540562082611208) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724082829) (lf 738668406630432782) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577380161131920359472) (lf 134154512400466) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 6346364587667236257808)) (node (node (lf 7583703087) (lf 107762944606250) (lf 7583703087) (lf 7583703087)) (node (lf 12544308438262711230532) (lf 135249460641806) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 69827377979499) (lf 8043744270026546003992)))) (node (node (node (node (lf 40134926016521) (lf 9372062967922403770396) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325524299813) (lf 1157552660737228868) (lf 64325524299813) (lf 64325524299813)) (node (lf 52232641470487) (lf 134148203560982) (lf 52232641470487) (lf 52232641470487)) (lf 16980598973)) (node (node (lf 7600770206283894702214) (lf 9371846805035894243374) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 17114325179) (lf 882780298318888968) (lf 17114325179) (lf 17114325179)) (node (lf 14832853149) (lf 137449960325156) (lf 14832853149) (lf 14832853149)) (lf 3326247)) (node (node (lf 1279072875734892573) (lf 9371900864724097204300) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 57729259986953) (lf 7305658327697637818380) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 9002956971651933814852) (lf 15638257863) (lf 15638257863)) (lf 3260777)) (node (node (lf 128104447402149) (lf 17248124940) (lf 128104447402149) (lf 128104447402149)) (node (lf 122609439695047) (lf 747675606287958030) (lf 122609439695047) (lf 122609439695047)) (lf 13724936103172250681396) (lf 7895990169053459496976))) (node (node (node (lf 900812294115631238) (lf 9372062969021915398174) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 65424633159703) (lf 1157562556476244038) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568621101266) (lf 1044946171204288534) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 2105585)) (node (node (lf 97316510998665) (lf 9371846808334429126708) (lf 97316510998665) (lf 97316510998665)) (node (lf 1548465) (lf 945830694041763848) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 9003056034351061729318) (lf 14967070879) (lf 14967070879)) (lf 3506497)) (node (node (lf 270367) (lf 8855419057754612645974) (lf 270367) (lf 270367)) (node (lf 119310502109321) (lf 9076680866765797359628) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404841) (lf 115462009143366) (lf 132506789404841) (lf 132506789404841)) (lf 3252619)) (node (node (lf 1342130966965370923) (lf 8657387542) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14027448525) (lf 1107963581577904142) (lf 14027448525) (lf 14027448525)) (lf 69827109511223) (lf 7526974227183351070744))) (node (node (node (lf 86321394720907) (lf 8043681228427855724584) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416622761) (lf 1126015364221583442) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 7231871364596804927524) (lf 14564368537) (lf 14564368537)) (lf 3178765)) (node (node (lf 14228553884) (lf 8043744286519220420662) (lf 14228553884) (lf 14228553884)) (node (lf 1459212463857270853) (lf 9002956938666584981512) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105567) (lf 1126008766681628714) (lf 2105567) (lf 2105567)) (lf 3424585)) (node (node (lf 1026919682631073957) (lf 1157502079175065608) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8043708269824413548682) (lf 9076743917160580661260) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175161549) (lf 9003056054142271029322) (lf 16175161549) (lf 16175161549)) (lf 3383707)) (node (node (lf 34637770743847) (lf 945846092506480676) (lf 34637770743847) (lf 34637770743847)) (node (lf 7718232147) (lf 111060204470286) (lf 7718232147) (lf 7718232147)) (lf 66528440393785) (lf 7379472332187444281368))) (node (node (node (lf 25840603766799) (lf 7527172396562072010796) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094009373) (lf 7305541231908302716936) (lf 4094009373) (lf 4094009373)) (node (lf 14698569931) (lf 7453376408669798318116) (lf 14698569931) (lf 14698569931)) (lf 3391773)) (node (node (lf 972878685320454280) (lf 9150512912042392404040) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 118211393167559) (lf 9076437672385918910476) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876163) (lf 16375513130) (lf 1876163) (lf 1876163)) (lf 3359067)) (node (node (lf 1035927981531660455) (lf 17248092168) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 121509793849485) (lf 909805195020648462) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153054011328954544) (lf 9224471030620763357266) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 5829873768000938803216)) (node (node (lf 7583703057) (lf 111061479538730) (lf 7583703057) (lf 7583703057)) (node (lf 134705007206611) (lf 9224480000436622770190) (lf 134705007206611) (lf 134705007206611)) (lf 68727731871803) (lf 6346391615862070296604))))) (node (node (node (node (node (lf 13020250246) (lf 7600833263271384809500) (lf 13020250246) (lf 13020250246)) (node (lf 11879686313) (lf 344097) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771141) (lf 1107975676205760534) (lf 134704738771141) (lf 134704738771141)) (lf 1144052860663447770)) (node (node (lf 1216014783430656015) (lf 9298086849239174463532) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16980091067) (lf 9076428662987640897544) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 111061680865316) (lf 8389369947) (lf 8389369947)) (lf 3490079)) (node (node (lf 14698127499) (lf 8855401035659521736776) (lf 14698127499) (lf 14698127499)) (node (lf 118211393151111) (lf 891789696731103244) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908965) (lf 1126035154961088554) (lf 1908965) (lf 1908965)) (lf 3473761)) (node (node (lf 26940786663461) (lf 88520081621004) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758931085) (lf 1125977980355657742) (lf 13758931085) (lf 13758931085)) (node (lf 7986896979) (lf 137455463252086) (lf 7986896979) (lf 7986896979)) (lf 7379409277394614468624))) (node (node (node (lf 92918464454791) (lf 7379481342685233922078) (lf 92918464454791) (lf 92918464454791)) (node (lf 12685058213) (lf 1157562556342026308) (lf 12685058213) (lf 12685058213)) (node (lf 65427317907479) (lf 13153894422) (lf 65427317907479) (lf 65427317907479)) (lf 1153061709118619838)) (node (node (lf 1187857) (lf 9298086850338686091310) (lf 1187857) (lf 1187857)) (node (lf 17114325151) (lf 1098953083653898248) (lf 17114325151) (lf 17114325151)) (node (lf 6376087639) (lf 11140415526) (lf 6376087639) (lf 6376087639)) (lf 3162411)) (node (node (lf 12684861581) (lf 9371909873022863589454) (lf 12684861581) (lf 12684861581)) (node (lf 114912455614661) (lf 9076545758776975998988) (lf 114912455614661) (lf 114912455614661)) (node (lf 1108013067185733798) (lf 135253084520516) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3408241)) (node (node (lf 128104447385737) (lf 882794047180668942) (lf 128104447385737) (lf 128104447385737)) (node (lf 8191291231262545068174) (lf 8560036925811680657422) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905641074869) (lf 9371846788543219826704))) (node (node (node (lf 13624254603) (lf 8855220874082240544808) (lf 13624254603) (lf 13624254603)) (node (lf 16577388711) (lf 1157559258209747018) (lf 16577388711) (lf 16577388711)) (node (lf 8120901719) (lf 14093533206) (lf 8120901719) (lf 8120901719)) (lf 3350935)) (node (node (lf 7674638256168252833928) (lf 9372026952319524274228) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2105529) (lf 7748524298456525225992) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 9224471006431507546150) (lf 14966972575) (lf 14966972575)) (lf 3227973)) (node (node (lf 1319069) (lf 9372081014206750490710) (lf 1319069) (lf 1319069)) (node (lf 8560262142083443769480) (lf 9002902897670079692812) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855486620552901755048) (lf 135253218738246) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424633)) (node (node (lf 33538124849165) (lf 2105366) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174948557) (lf 107761669537806) (lf 16174948557) (lf 16174948557)) (lf 140204444672183) (lf 6715326495137909162008))) (node (node (node (lf 112711552835723) (lf 8855364989270316662824) (lf 112711552835723) (lf 112711552835723)) (node (lf 1531963) (lf 17248977012) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 909817289648717860) (lf 67626206978123) (lf 67626206978123)) (lf 3408145)) (node (node (lf 30238650343447) (lf 9372026953419035902006) (lf 30238650343447) (lf 30238650343447)) (node (lf 8412670172896167502018) (lf 134149546344456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810593) (lf 1107996566926999594) (lf 1810593) (lf 1810593)) (lf 3244363)) (node (node (lf 30239724216359) (lf 1157515273314795528) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 9224416948942327840780) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063198040236) (lf 9076897073632771997770) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 1144026468625399884)) (node (node (lf 104465417232550) (lf 1157559255659610148) (lf 104465417232550) (lf 104465417232550)) (node (lf 117661972979906) (lf 115458251046926) (lf 117661972979906) (lf 117661972979906)) (lf 136905775554793) (lf 9371765728147973521432)))) (node (node (node (node (lf 11208351879) (lf 7527172387765978988572) (lf 11208351879) (lf 11208351879)) (node (lf 16174686377) (lf 141303753916458) (lf 16174686377) (lf 16174686377)) (node (lf 14832804037) (lf 1125991174495322134) (lf 14832804037) (lf 14832804037)) (lf 1144052309766652090)) (node (node (lf 96216999387271) (lf 7600878309163263246382) (lf 96216999387271) (lf 96216999387271)) (node (lf 16980091053) (lf 7453124191697502322696) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 115459727441956) (lf 6241820701) (lf 6241820701)) (lf 3309861)) (node (node (lf 14698373259) (lf 9298140907827865796680) (lf 14698373259) (lf 14698373259)) (node (lf 8486430125394151096454) (lf 9395421196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007269) (lf 8560199085085080240196) (lf 2007269) (lf 2007269)) (lf 3195235)) (node (node (lf 57727112241161) (lf 909815644810723340) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139655) (lf 7305649321597894688782) (lf 44535523139655) (lf 44535523139655)) (lf 68727329415253) (lf 6420241635954756255760))) (node (node (node (lf 110512261111943) (lf 9371765731446508404766) (lf 110512261111943) (lf 110512261111943)) (node (lf 16443154597) (lf 945864782056669254) (lf 16443154597) (lf 16443154597)) (node (lf 135804250415315) (lf 945864778902454294) (lf 135804250415315) (lf 135804250415315)) (lf 1056895)) (node (node (lf 82209907429036952849072140) (lf 9298122879135705120814) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 96718788214909369626001440) (lf 8560027915313891016712) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 9076680881059448520742) (lf 8523604055) (lf 8523604055)) (lf 3326251)) (node (node (lf 34636696838159) (lf 9372062995410194464846) (lf 34636696838159) (lf 34636696838159)) (node (lf 128107132035271) (lf 1044912086343565324) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 9224480030123436720196) (lf 62129453998121) (lf 62129453998121)) (lf 3506545)) (node (node (lf 8560118005452542083208) (lf 1157540562485264398) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 999912930287337614) (lf 882783596853936142) (lf 999912930287337614) (lf 999912930287337614)) (lf 1135043461982748852) (lf 9371900831738748370960))) (node (node (node (lf 1155085) (lf 9150404808059149271080) (lf 1155085) (lf 1155085)) (node (lf 8120639541) (lf 1044950573076250706) (lf 8120639541) (lf 8120639541)) (node (lf 8120901657) (lf 15570108438) (lf 8120901657) (lf 8120901657)) (lf 3514795)) (node (node (lf 14295474329) (lf 9150485880549023481910) (lf 14295474329) (lf 14295474329)) (node (lf 9445588753034933305504) (lf 9224263824355973709832) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 945863679390810154) (lf 761937) (lf 761937)) (lf 3162439)) (node (node (lf 1315079681447624741) (lf 9372081028500401651824) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 58829174317131) (lf 111060070252556) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925227) (lf 9224480031222948347974) (lf 1925227) (lf 1925227)) (lf 3187075)) (node (node (lf 12684992677) (lf 1157516374705487908) (lf 12684992677) (lf 12684992677)) (node (lf 16174948497) (lf 7748524301755060109326) (lf 16174948497) (lf 16174948497)) (lf 1144050661371723958) (lf 7822131139562495524888))) (node (node (node (lf 112711552966797) (lf 9150548923247225389096) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564859) (lf 17249026170) (lf 1564859) (lf 1564859)) (node (lf 14832853203) (lf 7305793448880598712356) (lf 14832853203) (lf 14832853203)) (lf 3358995)) (node (node (lf 5838725143) (lf 9371846811632964010042) (lf 5838725143) (lf 5838725143)) (node (lf 1026937276964839618) (lf 9224470989938833129480) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2105553) (lf 1098993765584617514) (lf 2105553) (lf 2105553)) (lf 3457357)) (node (node (lf 100617059377319) (lf 1157532865501102088) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249052440094493409292) (lf 9076897039547911536652) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1135039062795190444) (lf 9003056058540317540434) (lf 1135039062795190444) (lf 1135039062795190444)) (lf 5756068777307456864272)) (node (node (lf 104465350049934) (lf 11141390374) (lf 104465350049934) (lf 104465350049934)) (node (lf 64327135158341) (lf 9003056021156922195982) (lf 64327135158341) (lf 64327135158341)) (lf 9445854496202495295672) (lf 9371864807339775852568)))) (node (node (node (node (lf 1122313) (lf 9371900838335818137628) (lf 1122313) (lf 1122313)) (node (lf 1523892) (lf 909834887673495620) (lf 1523892) (lf 1523892)) (node (lf 48934106587159) (lf 115454224187414) (lf 48934106587159) (lf 48934106587159)) (lf 14020102025498824769596)) (node (node (lf 96217938911367) (lf 7896107279136445759534) (lf 96217938911367) (lf 96217938911367)) (node (lf 12819325111) (lf 9002650693891923230728) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 9003056033251550101540) (lf 14832853205) (lf 14832853205)) (lf 3227943)) (node (node (lf 119859250954378) (lf 9372062992111659581512) (lf 119859250954378) (lf 119859250954378)) (node (lf 44535120453701) (lf 738667307521572876) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 9224281871739832057924) (lf 16443547813) (lf 16443547813)) (lf 3342691)) (node (node (lf 97318121824421) (lf 1157540562351046668) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912858300615) (lf 90169483231246) (lf 114912858300615) (lf 114912858300615)) (lf 66528305913909) (lf 8043555114444149587984))) (node (node (node (lf 110512261243017) (lf 7896125284738862252062) (lf 110512261243017) (lf 110512261243017)) (node (lf 1499191) (lf 17248600134) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 1107994367903711254) (lf 135804116164807) (lf 135804116164807)) (lf 2105599)) (node (node (lf 97316511015053) (lf 9372062977818008420398) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564833) (lf 91268592222216) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 111061815083046) (lf 14967070935) (lf 14967070935)) (lf 3375425)) (node (node (lf 12819095695) (lf 9372026969911710318676) (lf 12819095695) (lf 12819095695)) (node (lf 128106595147913) (lf 7748515293456293724172) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551554600) (lf 9076707920249398837318) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3309941)) (node (node (lf 58827026571307) (lf 10805690382) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436448785) (lf 1044913185855193102) (lf 5436448785) (lf 5436448785)) (lf 2023543) (lf 5829873772398985314328))) (node (node (node (lf 42334217805837) (lf 9150422822457658785832) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639145) (lf 1157559258746617938) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 16778215446) (lf 14564384921) (lf 14564384921)) (lf 3211529)) (node (node (lf 14228357272) (lf 9150512902146787754038) (lf 14228357272) (lf 14228357272)) (node (lf 1728707) (lf 9224281838754483224584) (lf 1728707) (lf 1728707)) (node (lf 1827037) (lf 909835981346619434) (lf 1827037) (lf 1827037)) (lf 3293511)) (node (node (lf 160532187676709) (lf 141303619682337) (lf 160532187676709) (lf 160532187676709)) (node (lf 1486246157188972619) (lf 8560235083095773691916) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 2056427) (lf 9076743951245441122378) (lf 2056427) (lf 2056427)) (lf 3441021)) (node (node (lf 1433647) (lf 1157533966891794468) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 9224263827654508593166) (lf 6107603027) (lf 6107603027)) (lf 2039929) (lf 6346436649659320827928))) (node (node (node (lf 918828892453707914) (lf 9372080988917983051816) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8389107771) (lf 630578716099051528) (lf 8389107771) (lf 8389107771)) (node (lf 14967070931) (lf 107763145932836) (lf 14967070931) (lf 14967070931)) (lf 3473689)) (node (node (lf 10330573028833030774792) (lf 9372026955618059157562) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 179225630408775) (lf 8559928838321111941132) (lf 179225630408775) (lf 179225630408775)) (node (lf 23757471850) (lf 1099005860212703274) (lf 23757471850) (lf 23757471850)) (lf 3391829)) (node (node (lf 127004935774343) (lf 1044923633363648520) (lf 127004935774343) (lf 127004935774343)) (node (lf 13758980293) (lf 78068144324622) (lf 13758980293) (lf 13758980293)) (node (lf 13577380161131920359472) (lf 135254024044626) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 7379382255796850196496)) (node (node (lf 7583703085) (lf 141300398063658) (lf 7583703085) (lf 7583703085)) (node (lf 119311307530437) (lf 137448483930126) (lf 119311307530437) (lf 119311307530437)) (lf 69827377979483) (lf 9372026936926361485336)))) (node (node (node (node (lf 40134926082057) (lf 9372080982320913285148) (lf 40134926082057) (lf 40134926082057)) (node (lf 11363716799950966136868) (lf 13154656324) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426781003847) (lf 135247849406486) (lf 65426781003847) (lf 65426781003847)) (lf 9445872513900345000124)) (node (node (lf 7600842263877932630150) (lf 9371864819434403758126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819292335) (lf 891787497707847688) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 9224471005331995918372) (lf 14832804045) (lf 14832804045)) (lf 3424553)) (node (node (lf 10478164998020239958028) (lf 9372026965513663807564) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 57729796874309) (lf 7748380185467472363532) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 9076743947946906239044) (lf 15638257831) (lf 15638257831)) (lf 3309929)) (node (node (lf 97318121824393) (lf 1098955282677243916) (lf 97318121824393) (lf 97318121824393)) (node (lf 113813078204559) (lf 7231871352502177021966) (lf 113813078204559) (lf 113813078204559)) (lf 13724918087124272185396) (lf 9371756716550672252944))) (node (node (node (lf 900812294652502150) (lf 9372080983420424912926) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12416639143) (lf 1157540566511796298) (lf 12416639143) (lf 12416639143)) (node (lf 1108004270019068102) (lf 13556596758) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3187075)) (node (node (lf 114908697043081) (lf 9371864822732938641460) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548449) (lf 1044909887320309768) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 134151559610406) (lf 14967038159) (lf 14967038159)) (lf 3522881)) (node (node (lf 270365) (lf 9150566962934502342742) (lf 270365) (lf 270365)) (node (lf 128106595131529) (lf 9224254819355742208012) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 9002956972751445442630) (lf 128108608430249) (lf 128108608430249)) (lf 3277175)) (node (node (lf 1417261) (lf 141300532297750) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 1125977980355821582) (lf 14027448521) (lf 14027448521)) (lf 66528440148023) (lf 7895909108658213191704))) (node (node (node (lf 95117487743115) (lf 8855337967672552390696) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416622745) (lf 17248878696) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 7305658340891777351716) (lf 16711885001) (lf 16711885001)) (lf 3293453)) (node (node (lf 116560313417880) (lf 8855401025763917086774) (lf 116560313417880) (lf 116560313417880)) (node (lf 178125984563269) (lf 9076743914961557405704) (lf 178125984563269) (lf 178125984563269)) (node (lf 1826977) (lf 945866977925742634) (lf 1826977) (lf 1826977)) (lf 3457353)) (node (node (lf 125355869667493) (lf 1157503178686709768) (lf 125355869667493) (lf 125355869667493)) (node (lf 8634004080183119200394) (lf 9224317869750525509644) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175161517) (lf 9224416983027188301898) (lf 16175161517) (lf 16175161517)) (lf 3473791)) (node (node (lf 25841409253391) (lf 1044925284308811812) (lf 25841409253391) (lf 25841409253391)) (node (lf 7718264915) (lf 9002920913168100835342) (lf 7718264915) (lf 7718264915)) (lf 66528306077785) (lf 7527046284777389129752))) (node (node (node (lf 43432789811215) (lf 7896107278036934131756) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107757) (lf 7748263089678137262088) (lf 8389107757) (lf 8389107757)) (node (lf 16846119123) (lf 7748524313849688014884) (lf 16846119123) (lf 16846119123)) (lf 3440925)) (node (node (lf 10671595659) (lf 9371873840927309676616) (lf 10671595659) (lf 10671595659)) (node (lf 113812943986823) (lf 9224011624975863758860) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925351) (lf 16509747242) (lf 1925351) (lf 1925351)) (lf 3318163)) (node (node (lf 1035923583082487942) (lf 1157559253780561928) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980237) (lf 1044913185855029262) (lf 13758980237) (lf 13758980237)) (node (lf 7986913395) (lf 9224480037820018114642) (lf 7986913395) (lf 7986913395)) (lf 6420169578360718196752)) (node (node (lf 11879702701) (lf 141300800765994) (lf 11879702701) (lf 11879702701)) (node (lf 14832804051) (lf 891802890870751254) (lf 14832804051) (lf 14832804051)) (lf 69827243696219) (lf 7526983236581629083676))))))
set_option maxRecDepth 524288 in
private def p25477 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5642828a670b26236c20180d101a61f9c4068e5b0d23278450e81510d2238141714e5b8c7218dc4758281092a18ec47482530282087c31e856702b20b1c28f86bb002e03dc33986490cfa04840278e5a9cd318dc31d88e90c7223ac469c59514cd21ee10f86370ec621ec29f850490f718dc3b1821f0c7a18e42b3856510f6396431d88e911d629842ca88d3117521ee31d863909de13ac2d6850505ca14fc43d4e678a4a141272cc6370c7a239c31d88e90a56234429688510a52087c3b184ef09d60b2c16382b9042a234c27c85110a260d240d58017006a00bc01b81830f421f9c0a181fd0776094c22780f70cea192c33480b100f607aa469c63d0c720b2c16385670aca05640d9802f000e019c713487b868618ec31c82cb058e14142d7852502b206aa417c02f000d047e140811e8d67156427f84fb0c7a18ec31c84ef0a8a150c0ac8e390add087e27d86370c7623a431c88eb0c5a20bc0a6887b1176058c2ca827b049e158410f88d30d66124432587570c2d21ee116882f8c6e18ec474863911d621ec41788bb0b2a13ec46cc5af14cd21ee2ac84fb0c7a18ec31c84ef09ca0b2c16081d50ade0e2c43d84110b5921ee43d8e58905f13ec31d8639105e16b443d8a66905f18dc06880d3105e1f9a43dc4fb0c6e18ec474863911d613bc16682cb058e164c2ca88db1176034406987e7101a0504129844f092a0a0408e867d0c9219cc07b8017105e396c06381b30f420064428482f8c6e18ec474844f04a6050431c88eb101a1254140811d0cfa192433980f7002e1c0c31e88e70ec618b427782cd05960114003887b0ac2234c03983b5018a1354048808d11b212d4417487b802e13ec31e86390c6e13bc27582cb058e15bc43d83871ccb0d240d988d1003e214272ec22d02c5383e14086170eb6193c341811e90f7396c02785290c6e18ec474863911d618f4316887b0ace15bc13f84ff0a8a150c72e8a670b5a16bc06880d30fce20340a08253089e12542f281211c1e1d12731c2df1cc313dc3618e5f8e9e1c3272ec6370c7623a431c88eb0ec613bc27582cd0596164c2ca88db1176034c022870b000e00d406280111c79396e31b863b11d218e4475863d09de139416582c103aa159c2b784ff0ab2150c1c582e50b5a236c2c98e59941a268431b82cb0582279c0ea81c510f5395e13982189cab161427b4e538a2e374a728c0490231393e13981109c9b01140034e4b80421a4c32ac74f0ca937e623f86068d3b1a746fc82f89c930b2c15c801300220792723ca550192271a722c049000d1aee10381590351129e3198447094e1352126c4470c66093414985bf055e178c43f86ba86270b4c1894e3d878a38f2721c4dd0759041608280069c83142c1774e3f8a1a05823e2c08100fe1f1271ec2e5068938ce16883bf09721f8471984f306b211641774e3b9312262c1674e3985ca127c1c547e1892e126417747cd8f9a01f43f04d9989ee36640dc4e33877e38cc2794831809a0eaa413c831010201fc4134831906201f444a4e3785a20bb271ac159036538ce19483a691030b4c17f80068e17011403846518ca21c2a43fc64b0e8d12162428e32883b21fc4408633083938ce253844507a613541f887031c631d5437b4e2f8362004c1a34e2d93aa274c1674e2b8a160bb2714c5570ad909c613886b184860862311c6230d61389e103828902b20752712c1491c2213ac1674e238a3e1412710c5070a09387e1448207059d38762ab85048f8305140a487c09c37096406a4e198026001a6d1c2d11b45385e22e8e109c2b08b406a4e1386a6373e6e781ba88c3052423080fc9c23052407e46618cc21d443724de789ee379c0b446b985021ae234bc0890d2e198e39e8662883b107420b84d486170b4c18546238e5a1a02259c62f0966188a35cc631092a0abc09086b91c1f1d5433e4da388060fa242bc2d106560c2a42ac2cb0572079a429c63d0c76215c429852b10a91b5e37f86d68c87190c6d14e0d83be06f2705c1691c1305544a0cddf0d251abe31e863b1281191e32386ae9c0f1abc16f8e058c8e1b32701c3571c03373c0de4dff9b860bda6fec6470d3937ee34e82fb1bf3191c36c4df78ea219826fac63d0c76150c2a28315030a0bdc0b486d70dfe1a6a472c63d0c7614bc29888e4928314bc29889409ba3374427b4df38e7a1b9a6f8c6470d21379631e86391bc937be0ab8ded9bbe1a9a6f5c6ff0de51bc639186f09bd313dc6f3c6950ea21c3a6f2c3770ac9378e27c863d0c7613bc275851d068a15326f0c4010b59377e3a786889bbb1d3c32e4ddb9b960d526cbcd970dcd376601480c49baf02d40048043013d22de2e088b69bab16fc4974dd38c7618e411785ae9ba31c546e683569b9f1ab46e6c6ff0dd1372e37484f70c8a1c526e4c0431b8f00440034dc585f6370e36886e49b830d546dfc2e31b7b1b8c6ddc74f0d8536e631d8637086e17326dbcdab14d5190635486410d2a05a26dac23d02d536ce2818db1808636be00480069b5b010c0034dab8afe13da6d4c15d13c9369e27b82fb1b4b1c3c368c7510da1368e35581ba9b4313dc6cc81bc9b3f1cf43554d9d8e2213da6cdc4f71b331aac6cbc73d0e2136563548d938ea21a526c8c63b0c7218dc2e885cd042613e42d74d8f848e363629185ce9b170b2c163816f0355) (q (ReplayFast.packedGroup 6 0x25e273bc63b0c7218dc4a885bf128d39d612482149ce70b2c16382c10572002c7124e718a56234450e8e6f863628ca736c63d0c7613ac27783450a9618dc48b87f910ea007c4684e6b8c7a18ec2a58637129a1fdc43989130a62007c4bc4e658c7a18ec27784eb05960b1c0d483450a3e150a2b7c4ef059a0b2c16380270ade06a272dc33f05d539661718e2f9cb60552707c63d0c76147c0d285449b2f08c42d74981803225e2490c2c7123f06cc0d5891d8016001a48dcda509ed239e0f381eb11b7003c6d648bf889e03da432c4ef09d60b2c163802f1c5d1fbe27782cd059600d406346b38a1a18f431d851f033a15120adc4f71b2e0d4a034c63d0c720b2c160856b00d2056c72981d482b701a431c863d0ad60b2c16087ef03aa18dc31d89210c72248c2c9891d117e01a431e856b123e05640ad88650aca14b43598a5e8fdf22fc03486390c7a15ac31b863b1242247c3f7815902b621942b2852d09fe151453048bf8c7218dc31d8921124622fc3b388d2902b003c00347ef8c7218f42b582cb058207523f3c2df0f57396c0a947678c7618e428785ae80d3013c31c863d0ad61d9c00b87ef0c6e247c3168981102a01a43d5814303fa0eec3f347ef8c7618dc4908639124616542c988bf123a034c06888150fde04fc24a82810242113c12980f7113f19f43aa86728ecf18ec31b89210c72248c31e891f113e165445f88db0ece14b4432489f8c7218f42b581d10c7618dc490891f05960b1c44f81b310ca14b4530850f0b5e0114473489f8c7218f42b5804f0c6e247c31684ef09ba0b2c15c85290a0e15942ac8981102a01a43d5814303fa0eec2bb872f0c9e19b4057807b03d60eac44f80811235260631b8639124618b409f84951c1d239e31c863d0ad618ec31b89211246247c316825103f614b44738069102a1254140874b0c2e13443ac857711d3193439548e78c7618dc490863d123e14b40fd82510c5a1eac03983bb0aee1ca432587470bca1124069891c8ecf18e431e856b009e18dc3b3863b1242248c48f862d09de0b341658593123a034c06888150fde04fc24a82810242113c129867d0c9219cc39380f711b621940fd80190aee1eac1d9805f018a246c471c091000d236e31b8639124618ec4908593123a0b1c31e856b01a61d9c27782cd05961aec022800700e615be00780c48ad715bc27d856a91b318f431d8545006e150a2a6c51b0a3e26044b5823d12c5152e2a684f90a9523464b8896f063225e245dc2cb058e36bc0d848518c7a18ec0ad81590a99203631d86390b591f9e059866d0f43193c39785728ec7013400346db80ca001a2eec2f90bb70b8410fcdbb0d9d053e31b863b11d218e44758e59029e13e4283850f0b9e254c5318a610bba164c2ca85db11b622ec06980d1101a1f9c24a8281043e0aae07b86db0ce5087e31b863911d618ec474814f0a0e39642878a610b26236c2ca88bb0a2213ac06887e70a2613bc16582c7002e39920a7c21f0c6e18ec474863d0c7213ac2728565029e0aac224844d089e236c46887e705ca104c06885ae864707f42bb42ab829e18f431c821f0aca396431b863b11d223ac27584e50556162c2c9859511b622ec20980d101a60b6417287e7101a23440a0849505020c8c36dc6490cfa0472191c6370c7a239c1dc863b11d2094c0a0862d09d6137433986db0e8a03d419185e3085216dc21e88e28557396431b863b11d218f4473863911d618b427782cd05961d8c406813f092a0a043a586170556094412987530eb621443f386490c9e1c9c341857702420ee41dd804f11a21e8401b80c68ec718f431c821f0aca159c72c86370c7623a4473862d0ec617943a287470e9a1924325864f0ea61ca433c88d90fce050407b80171bc61e84718c1fd077615da46cc6390c6e23ac31680cf019a236c45d848d10f709ec30b476384a6093c3f380cd11751d2e14084950bca185c3a2869f8eaa1d4a269cd9b0375053e31b863b11d2053c428825107a218f431c821f0aca159c72c88eb0c5a236446d887b0e961d8c2f285951176134c34f8de30f42006406887e69bc713bc16682cb1c611a7e31e863b12f2100c6f1854489a718dc31e88e703f618ec47482511cb218b400b81950d3e1a84325864d0e5219dc2bb84d307720eec07b88d10f4200cc3f347638c5a18e431b88eb0c7623a472c83d1029e214412888d910f6236c31e88e703f6087c2b2876309de13ac2688447089a15dc47188d10e520b9432585050d3e0c040ca801706891d2e31b863d11ce07ec31d88e904a218e410f85650ace396431684ef059a0b2c3a3874b0c96193439486a10aee06541dd80170f4238c603680c691b3164c224848d0bca0fcc718874490f7053c31e8639043e15941b28567037e396431b863b11d223ac46d887b080a100c5308a1d0b2a1a4634882e290f718dc46d863b11d20d9431c88eb0c7a153418a82e510f6086c2ca88d890f721ec5104e698c7e1a240ab487b85ba1a463668df102ad053e31e8639043e15941b28567037e396431b87630c76061443d85ad0b5e14141f6840104360564348851f029e27924f4c94102d5053e0a786890d1e18fc32286930d960b8c0b589e89cb71a3c702c6ff0d9521ee31b863b11d221ec468844d0c7a061431c821f0aca0d942b381bf1cb223ac3b18e691176) (ReplayFast.packedGroup 6 0x7ce31e863b030a14b42a58a6080df18dc3b2851300de001a04ac02f00ca164c045806306ca0fb431b84ef09d602541a18e8514c2288c51c83f306321d9400381f313ce144c037c22d09de139406e816300de0f4a0f9c6370c7a244c0c2848d07da18b416f86cb0c8a1a3c0aa815304363a1c06d83bb00621e9a04ac63b0c72141c2d685071c1e0d945118a39012a146c20e40959c1e27cc4ab85290c7a18ec2a18545062a06140d389e705be1b0c365863f0c8a1a4c367868f02d605a417c815502a607cc13d824c805f01942c9808b07da18f431d8095001609fc283880d083a146c0178542883b27cc4e482c705720924538823d029d00be017854484ff13bc275834304fe0fcc3b38a6084ff002c16582c7005606ac11680da812b0254032859301160fb431b84ef09d6137416682cb058e0ae41a280c504fe02b4742897f14c226ec511832107e61e9c0d881711c8604ec413427f89de0b2c1668095018a022c275806500c60fb416385631c2209fa1f9c63d0c6e0fcc2958e7c87e718f431b8e79122509fe27584ef068a18f431d80db04fe152c4288e6484ff13ac27783450c6e1fac0858e6b1ce21e9c081886282170b2c1638e34820714b44c0409580ca164c045806307da18f431d863709de13ac27282cd05960b1c16082b900f6002400783451c4a035c06d80950716031c2ac81030d7639ac2a58e710f4e218c296897900321faa081c4eb09de0d1431e86390c6e0b2c16380ad0ace06c428785131cd625fc4f989e71ce2062c431409585960ae416082c71c4a13ac27783450c6e013c037806b015a1fac0d88e6b1ce21e9c1dd8094815b18f431d86390a0e150c27f8566812b050c22485930c7a18dc1298095015a02bc00d81fd122502560a1848d0c7618b427584dd0cce19a433586490c96193437b87530cea1c1c1f9861701ee03d41e8827f003610ec20e40658116018c24683ed0c7618dc08580650ff2112c24280d701b6048c26680010c7618dc3b5862d09de139416682cb07161564281858f01860d8c49787b30206042441e88f9096a01fc14884d5026a0254380458f89de390a281c0010c7618dc3b5863d0c720b1c004800f1cda22ec35d85070acd133631b863b0c7a253427782cd05960ecc1dd8503125e1ecc1bf80910185121603184850c6e18ec3b584ef09ca1d8c1c544858c7618dc3b580630db6033e1f680d680cb18ec31b876b0116018c27784e500ca033c003804d0716019c030870a87e3193433540cf85960b1c16082b91c4a18dc31d82a9107a000427784dd0012033c49783a706b2044a154c4eb09ba0b3416382b91c22002409d40cf8c6e18ec31e894d004a0024016802b0f66245c43a854b00fe14bc4da40658c7618dc3b584ef09ca033c06688c90b320aa4003806507a701341c542a99472288c27784eb055200b41a242a98c7a18ec31b891706360c644bf8a610056152a085c63b0c6e04fc0a0881d0ff2033c06689570b322322045c06307da18ec31b84ef059a0b2c1688511070e0bb4154808b0282050c3fc87b30066031a045c63b0c6e0aa416883ed0a220bb40318377091a13bc27584dd058e022c2668445089625143fc843b1c2200b401983e9000e1ecc0858107021e012441e881d11f20e9c1488281023a24bc33d807f04ef194c3428134812b1d74342408b8c7618dc154863d129a018c1bb82d905a2123431684ef09ba09dc1e980950116135204ac06305a20ddc15483ed0a220bb431d863709de137404a894b021620f425a83a5125d042e27582c70216040c00380d7005a384204ac63b0c6e13bc26e84a9095624bc41e83a701320254003408b87660eec281892f0f660e9c045800687a7123431d86370c5a13ac27284dd0e06192437b875307e218541e885f10906252c1e9843b128909de31d8637091a18b427584dd050209dc40e88f902120404082894b107a12ac28184d5090a1c0c4a286490dee0fc41e8843a8a0718dc31d863d129a13bc26e83b3077624bc3d98091074d0aa61f6851100c60e1c1bb82d906ca123431d86390c5a164c22483f50dee1be4324864b0e061d5c30b861305520a0413f85ad0c5a28e452389a10aa2140c1a986e30c7e197402d4503871e0e4426a406387da018c0a8c2d11d19018e74786390c7a15ac3b380690c6e13bc27584dd05960b1c160806309fa144c283834302a2164c51c8a2314c20b6c2968863035606cc00581d5000e011c0218a4713760e9c1c988fe82a313bc2758343037e18ec31b82cb058e0b0415c8e89122e28545118a1d1c5a14bc2c78599063a054443a896f0d1206ac31f800b0e1a001c27b82cb058207544fb80470aaa2862031c7670c7218f42b5806907da18ec31b856509fe140c53385930b3223240318e891441018e31e863b09de13ac2a285431c4e0d1446c802f01ae018c0034e8f8ece18f431d8637129a164c5334e8d8a220bba745c5e30b6e1102744c63b0c6e13bc27582d905b60d0c48b4e8783ee09fc30b87530c921c9c2b94e858c7218ec2d8c2310b61227e07b889f02411cee3a8873a9d07066c73d4e6f91a20c847374d978c7618e46cb4e8182aa086c2d74e7f808e001a3b3c2310ecd39f629888729cf7145c0b04e798a5a218a067c63b0c72033c06685b08fd713bc27583490c7a18ec31b87f70ff239c43f5401d803a))) (q (ReplayFast.packedGroup 6 0x4fc08e43b38c6e18f43a98639129e0a0424a863b129a18b42c9861686df18dc31e813f0c762534339836f0fee113c12980f486df18dc31e836f118e07e411889c886df18e431b863d129e18ec4a685950ece2722017c6370c7a00bc3b48e4c86d718ec31b8d8e860719dc39686a0855b050444f42958c7618e46f0427f8a16150a0fbc081137105c60b881ec83e7000431e86370c76137416682cb058e0ae40088013027606c40d4883b0a3a143414a854312862204074892d00fe268a08fc0010c7a18dc26e82cd05722204008892d12be04ec03f883a805f18dc31e8639129e00bc24a81f28167050407b80b30cea1d24334402f8c6e18ec31e894d03ee1fdc129844f0c5a00bc0088009001e0ab4294811f0bc617942db858b049a09fa08fc6370c7a07dc3fb8141009e18e44a7811f0e890bb649b80d3118d0ab627784eb05960b1c0d883471cd5093631e863709d6137416382b9088209244a180eb029d00be31b863d03ee1fdc27584dd059a0ae409d883b049a03a44a18295088216dc01740958246035a017c6370c7618f44a681f70fee094c2278141009e18e44a7862d00ca00bc00b8095126d093631b863b0c7a25340fb87f704a6113c0a0804f0c72253c07a8673023f192433e811f03e5025607b80950ce6165412642958c7a18dc27782cd05960c1c0068303125a031448987b1003601fc4af427f8c6e18ec31e894d03ee1fdc129844f0282013c31c894f139203d42c985950ce624dc126c8c70c92034c33e811f103507e631c86370c7a253c31d894d0b26165449b80d1118d07de16582c705820ae4712804f0c7a18dc31c894f0ed218ec4a68045000e00ac01682a9004a0024439854b07e620ec3d8825112a6270c4da81f9025e1ae40f9c1231035072651c89c90c7a18dc27584dd14ae10ec0acc4211285025612985e1011f03dc3a687090cf1022e51b831914bd019631e863b09de13ac163876700ca0d1404585070a86152c056851f0d7613ac2778345011e28dc510831b12f9023e31d863702b2245a045c4eb09de01941a28767005e18f431d8637059a0b2c03187651226245c481808b12a629842ca88bd01a6034440887eb04a6025443181fb02061e9c06380c5009e010c35c8007011a023c419829511390256032806309d613bc1a286370c76245c3b3808b14c2165445e863d0c720b2c16381b30216144c04a856681171394032876709d618dc277834500c618ec48b87650c7a18e416582c707e606cc0d88513011602542b285671bc6042c0e887a7117a0e2c2ca89a1015226ec0258814812b18dc01784eb09de01941a289030c76245c3b38559012a056646988bc812b053431b863d122618e427784e501a60564408856b110604fc24a8281071607dc02781c90c46047a045c63b0c6e245c4bf8595045a22f2032c63d0c7618dc27784eb059a0b2c16382d10a2201941a382eb070e031c045894d122e1ecc00e8875036202544be863b0c6e0c7400d898d0ff202a47398e451351025616382cb0c7618dc31e894d09de13ac1a38917059a031c3d9801d10ea06c44bc8999015226d40078e44803b14bc00e408b8a220b4427784eb00ca0d1c175837709ba0e943b3806509de13ac1a3851105a20bb416582cd05d60e1c063808b06ee18f431b8a5f012a244c3d3814303fa18dc31e8913076618b45338a37148a15cc2ca85df07221cac45e864d01a61c1c408849509a9025631e86370a561ec404a831d12f9025631e8637147225c42ca801b118e03443fb408b8c7a18dc47f892d0f5a14ac4bc8a61003616543f880d11181019628882d10ece18f431d84ef09d61374163806505d638ac2a1854b015a0ddc201851f0a360e9435d843900de28dc31b8a6714aa29ac2ca841f118501be31d8637122e24bc4a282f3146d0196288802f0c7a18ec31c863709de13ac27284dd00ca24e471e840300d215942ab8559074a120c497894b069a2912032c529005e18f431b862d09de13ac16682cb058e01940378069070e38f4063893712661ebc1dd81fd0aee1ca43258747012a07cc129808a83e718b427584dd1d15025631b84eb058e113c045ce110fe501be294851105b20b443b3863d0c7618e427784e509ba0b3416583650ad639042b2840309fe155c2ac83a50a8a120c0f980950c921c9c4aa806f018e389c469863d0c6e18b43cf8323118d01be24886370c5a13ac26e804f06de1bbc32686810eb201bc08f843b1186034c40c4065805e14a428882d905a218f431d863909de13ac27284dd059a0b2c0458e3d080601a42b58565092213fc2ab8559074a151424181f3012a1924381872700ca031c02f81d10ade001a032c4470c7a18dc3168065095a13540a182ad0aee1ec2032c9290f5a050c032409583e6124431b862d0dda1d4c037809506de0dac027834d1c4e23020f9c63d0c6e0ed41d8892c812b18f431b8949118a0ed4713804f06dd022e20a82d10c7a18e431b862d09de139426e82cd059624dc7468377070e031c3d78143077607f42bb87270e561924326867d0e0e019449a83e70906155c3048109102e1254140811c80df165443d4065890e129a031ce6f11a2285418e8a1c805f18ec31c83ed00c6022c0328593005e02542d884eb09de0d1431e863705960b1c4bf8a2314720c6c489806f03e6218c0d985071cc9) (q (ReplayFast.packedGroup 6 0x9c38480610e621b0435286790c76254402f8877006e22fc3fd4061805618b42ba405f8326059404740278c6e18e402e87b50062009c05680170c762544351808f02ca069443b8251032501760188017003a18e431b863b12a20b3427782cb018600d401988770ff6094431b863900c2248c31d8951089e013c3b6800700ba017c40f888d092605c2030c6390c6e1db4030406b802e18e431b863b12a200ac16684ef0596134426783bb076a1ed449180c3006a00cc036806b009e21dc3fd888d103e09440b8c27d055902b601586390c6e07ec0fe8877006a1ed2047c4ef09ba0b2c15c83b2806318e431b8919002e0b3426e82b9027620fc01887fb015a023c4e140ad8c6e18e4018801d0eda00ec00384ef05960b34061805f015900c631c863709ba0ae4166813b107e04f401589190772005c31e863b0c5a009c2a581a500621ed40fe8171016219b4384872f1c6105c631c863705960ae40b840278c7218dc26e801d0eda13bc4da8a33000e0134176401d8c7218dc31d895100560b3427784dd05720aac48c852b003a005c006813b107e009c4da89c3011e1fec01287b500fe0eb4498408f827a18e431b863b12a21134015852b0c5a13ac26e825301d2251c22085b7011e178a013c6390c6e137415c801d0016003427782cb004e1ed41d9c3ad03da07da00ec6390c6e0aac48c82cd09de13ac26e82cb058e0ae406287b5003a004c07e813b0ff620fc00d895f02e301f40f688b8803b00ac31c86370c76254415589190a5613bc26e8171136a28cc00e82ed94820e9c1c9893082e318dc31c84ef05960b3406287b5055618f431d84dd0572152c1d6817103ed007631b863909de0b2c16680c50f6a00ac31d895105562464295876d136a25e400e806301521464175837913310aae15582ec83ef18e431b893103ee22e2176c6390c6e24c417687b5059a137415c813b107e01fc4dc436f8e5e1c2433642ed859a13bc1658dd8855713bc26e82ff0759009e31e863b059a13bc16580c50052009c2a542a983fa0eec05742958c7618dc28d85cc80c3018400341038f6a040c43b428187c6044a126c25104a621dc01b87fa83f323ac0f9c5d100c90566384872f0ae9047e03f883e803b00ac31c863709de13ac16582c703660d1c43b801d12310476169832d05d5042e28a829480cb18e431b8e7700ca251a083c3ed0b5903ae384868281bf18f431d851d0a89019607589ca805f18f431c850f0acd00ae3b38065021600bc16686370c7a13bc26e82cb057200ac004800b018626ec09d87b1107601f40f288b4805718dc31e802b1036042c31c894f0ed2001c082810711ee25242fe8a730aae182a032c02f0c6e18f43b3810b134218e44a780df00c9042e31b863d0056206c31c894f0c7625342c9859505d9037e31b863d09de0b2c166802f018e1ec43b4897f015226ec055c0491b8d01a631e86390ad500ae01786390c6e18f44a7863b129a13bc16682cb058e0b0415c811d018e38943d887f7005601a4029895d003221cc3b389a10b2a231c713856a805718dc31d863d129a0b2c15c82c1058e047471287f704a6113c27782cd005e031c3d8802b0c72253c14084950156164c49b8e391226006c0ac40ab815613bc017802b0c6e18ec31e894d05960ae416082c7023a38943fb8253089e0b3406387b1023618e44a7862d12fe1d2c4d0801b003214a4028891310e6222c71c810b01bd02ae277802f005613941c585110c6e18ec31e894d05960ae416082c706de047471287f704a6113c16680c70f6218e44a78281092a04fc31684eb09ba162c14a86170ea6192438187450bc216dc21e89430846109c4cb89750156135208ec6390c6e18f44a78281092a18ec4a68017023e1fdc227811c839300247224159827e0aaa08fc6390c6e18f44a78281092a04fc31681f90391047609f8253055500ae31b863b0c7a25340ac8937089218e44a78593023e01341408495027e046c3b4862d023a001c06b867d005600b4324887307e61d1412885e482b3047c31e86370552252423e804d06de13ac27281590ece104a0e4c11d0d06193c3ad861682b318f431b876909d6137416682b9000e0024006813b087620ec4a180e90fee07e420881c8823f18f431b8159023e24da0acc6370c7618f44a682cb05720b041638e250fee094c22784ef059a00bc06387b10c72253c1408495027e18b4275859307660474324867f0ce61d1432580f70bca1be400d852907ea244c16c8348823f18dc31e82cb05720b04163836f1c4a1fdc27782cd005e031c3d882a9129211f4026876909d613740038159023e0064439886503e614fc21d824d128603a441d411f8c6e18f427782cb059a00bc06387b109d6257408f80531c7a01a20acc6370c7a0b2c15c82c1058e38943fb84ef059a00bc06387b109d613744898e6b003607cc4ba843b02b225c2154c04d0c6e18f43b484dd059a0ae415484a9095624b441d844b027511ae0ea856685531194026811b02260d2c1b786390c6e18f44a78281092a04fc3b4811d0cf6194c37e846b07a2121427f8007049b137415c82cd027618f431d863709d60aa4008800f0fee10ec2e6824c890b137415c82cd009a046c089813b0c7a18dc3b4836308970264003441d8096001a1b7c36f0c9219f431b863d0c72253c140849507a7) (ReplayFast.packedGroup 6 0x13e431e863905960b040df81d50aca0d940c983530dce1ba439e86ff0e221ab40dc81df13e2374c0ca4193808a0b2c16081d5037e04c4505855509f20e4c0c98a3703be14840dc8a6b0d561cf43888dd31b56299a0caca670a4636da0c9c39313e2149451b417189de137429283a482b30c6416f4131809226e2097c79b0f52020c3c4411f89ee369417b4103904e1e9207fc5a90a0903f625d862a81ef224c45b88ac81d303e406d40b3879e084406240ad878a126427940ab829204ea036c1f50ae501a62d584a10c3d0196167822103a901762858e5a804f1444175401d85ae10141f4401b803a006c31e863b0c7218dc27784eb05960b1c15c80270012004400783451232018c2a581a90a1a150c5108a370a360c6c124854d11d5009e036801b004e002431c86370eda3912013c01d0c7218dc31d8951005618f427784eb05960b04013892300d2075402e85130692159448c85590a56290450e83671331017629486370c72009c49184ef05960b3406387b50286007400d807b005618f431685071c62159439785590e1219b41548a2106ce2912013c4ef05960b34063801d003618e431b876d0c7a13ac27282c105720e2c0258559004e00441cf809f03ce149418783490a0e1acc2354027805618dc31c84ef05960b3406387b5077607f40a1801d003601ec31d89510c5a13ac1a289190a5638c439787090cda288451b831b0161007600d80490c7218dc3b6801d000d007e34e816a803b0b34163801b09d6002407e800f003a0184285863d0c76137416582b9003e092428d8545052a06a421d822d0806036a00fc6370c720b34163801b09d6002407e87fb003a018431d88eb03e618ec31b84eb09ba110428d85ce803b18e431b863b12a21db401584ef09d60074013801f0a5614b448c8877105e0d1a00fc027003a18e431b876d000e006c31c8637059a13bc27582cb058e00240078979068e06c407e891910ee007c3fd40278092006a00ec01b0c7218dc3b680aa803718e431b863b12a200ac16582c7004e017400d801d00c226d4295852d123221dc19681b280c318f431d851d006f0cac13f40338f560b8200ec6390c6e1db400e8e4d0c7218dc00e876d000e017431e863909de139416582c10159006e01382cd09d60b1c00d8033066e03f431c86370ff618dc31c84ef05960b34013801b00660cdc06287b509ba0b1c15c813b107e01f403f88b912620bf44a3829501d201944b188eb003209240b788768067006c02e80270c7218dc31d895100560b3426e82cb058e0ae4019852d10ee06cc01a80370f6a1fec09d883f00fa01fc45c89311b160bf40fc4033803618e431b82cd09d60b1c03087fb006603f2030c6390c6e18ec4a8844f00c100ce00d805d004e18e431b863d059a13bc27284dd05960b0415c832d00661ed409d883f00fe24c44408045015b0134035c1d5071615aa030c0ad002e01ac03040ad80ba18e431b863b12a200ac16684ef05960b1c06281b30205018631c86370c7625441298953005618b44bc80f7015a056433c401b804e0bc431c86370c7625440158919077214ac226801b064a1b7c396867700c2254c05987fb04a603da059c6370c7202cc465802b0c76254448c852b003601844a983b9089a009c17883250dba1d24382862d059a137415c80d1019a04ec4e1893b103e20fc098848f09a902ce00d802b0c7218dc31d8951123214ac030805d12a61d9c53089e10772113401382f1064a1b8438486bd003a1db431682cd09de137416582b9049e0874003813b1386011441f812f01860abc0fe87b480c318ec31e80270a3a017e2838542803718e431b8919059a13bc27582cb058e005c06287b5003603f43fd405d80be18dc31c84ef05960b3402e80c50f6a050c01382f109d6137416382b901fa04ec3fd883f0036006448c887700c20bf449881f700fe268c07388eb02de0792030c6390c6e18ec4a8844f04a61d9c16382b9128e03a425889c901ea19c43ae86fb085616dc2ec8e77138623ac359824880bf017431c8637059a13ac16380fd0ff600ac31b863909de0b2c166805d018a1ed40fe80f300bd01760a686390c6e18ec4a8802b002e0184056805d006a00cc43b87fb0a5a094407f8141089e0c0c07b405d80c201ac05680170c7218dc31d8951005618b43da8143016614b443b80370ff6094c227805c81ff09440ca40b3804e018419b8a5e80c3005c01382f10c7218dc31d8951005618b448c83b90a56113419286e10e121cbc03083230f69018616684ef0596030c31c8637003a0182047c5211b71009e16582b90c6e18e427782cd004e03143da84dd075a07ac0fb406d8c7218dc030c76d1c9900c61bc804700e5009e31c86370c7625440158017004e14ac296891910ee02b401b80350ff61ed4129844f077602cc31b8639005618ec4a880270a5624642968877006a1ed4018819b011d017e01583bb0c7218dc31d89510ff6113c12981410c5a017607b87a10cf100c601586370c7218ec4a880270a5624642968877006a1ed41dd80370ff6113c129814109de13ac2948343015a005c00e876d09ba03dc33a87490cd202c4018800701ae1d8c1d380ff023e24c2018c04f0c7218dc16582c105ca248c02a81d51119009e31c86370c762544018824d006202b403586370c7201743da8143002e)))) (q (q (ReplayFast.packedGroup 6 0xb1c01a851d07e900d601a806f00f604c428084ff09de13741d6849500de113426e84ef00f60eb415c82cb03da00d418281310a0213fc163848d0766121c294829505550ece27f824f8c7218dc127414f8c7618dc1d98dd5029d0ece2dd85c111ad0c16182851f14be0c1401a83b30a4a1374277806f00f60eb4098850109fe12c2182c3050952147452f44a9860a00d4037807b0262140427f86390c6e13bc26e83ad091a37e4243c4dd09de01bc03d83ad05960ae40f2844d064a297c28d8487149229d40fb8a0e890f1374277806f00f60eb416382b90b6e09242434305860a12a401a82cb057201bc03d81e50262140427f84ef09ba0eb4226849505590c162db852905960ae4037807b03ca04c4280844d0a4e09341828006896312540ec43b38a4a147c098850109de13ac1d942778bb217120ecc63d04ee0764298852d11f5076631e863b125614bc47e4171805613ac26e82c705721104124817103b112a62908a6a894f063c0b54495864a123623e8362890f223c31d8637115216f445244858c7218dc23d860688d70bec2e286d5089f1c8c39f41718b8205c2156c63d0c76210c452852d114500d601a82ad0a4229ac52a8423138d0ab601a8525059614740988501058e0fd403780350a4a113429084eb09ba10f4037807b0a4a0ae416581ed0a3a0ab452f43f5836209fe0068006806b00d42918323006a1374275852308720fd40bb827e87eb04c428084ef0a3e297c27581d9076724741a343918766249a126c63b049909de31e863b04ed0c0e1818a0e859b120430340f79466298c20f8a50806b13ac26e843b00de03dc226807b05720b2c0f684dd09de0eb428d82cd02760e4403d863d0c760b3427782cb114222ac456882900fe297c3ce82ad0a56031401a889687230fd451b4325889e28da126c32507222124295884081ef29ac27584dd087201bc03d82cb05720794226824d01ee08dc26e84ef00de01ec1d681310a0213fc27c863b0c7218dc45088b1115e22b42dc89f1146e29540b683930d36291437f83630de611941f083ed0b2616b4533444d93e2077c50543039406107c4fd41d98c760764226424d860628da0ecc63b03b21abc126444f87262912226c1d9121214b442d444b82ae112627b8e5f0d1110ae31c8637121a24142fb890a87eb295421089c687e71d3c34481528773364c36243799cc20b8a192c63d0c760c92191c32306f228ea191c30306450ece46a85bd12490de65188423137d0c0e20f84291381076631e81d880df18dc27f863900de093e139860880df01bc27584dd049e1494291844106050c8e52c842113950bb636b82fa83b321b43578906805718ec31b802b07e607642978916849f01bc16582b903ce0bb44dc85210262140427f839f0022093c1b142ed80de0bb419183790b960c0e1818e46855b18f431d82ac86f3140409884ff0c7618dc27584dd0ba2085421d847d06c60de41f443918a5a14bc44d43798a0204c4003809901a6044a192c8b3108e14c444c43238262140427f84ef09ba0eb41b1847d135e03244d142ed85720b1c124806f05da29ba181c50108fa0faa176c4dd09d6110431c8a3713e229ac4e38429047a053c47085f711ba11f40648a54855b22b4422852d11550a5641781b0832b1c4c27b41718c7a18ec0b888e5119a14b446741718c7a18ec426884f0a56212a09acde902d501be5058a4509de13742aa81710a3614841d289b9026a29bc52f85210a4628dc4f8806f04ce06f435487510d2a05b40b48237032a08520fbc5550c7218dc45488a70bf217dc70141358a4226e451b8a6f0a02146c09885231176297c2aa84f913e207740378267026a08dc2e582131b22299c2c084f70e1e1c443a8873d0d2a1aac0b581bb031a06fc6d44135826201bc29189f10a3614840fb8501117616dc31e863b042a065409a827790ce21a42958858826b07644aa8639072212cc3b087090d0e04d413f800912fa0c7443088210bee043442e41d98c7618dc1f9887480df148c4f8851b0a4207dc2808131117618e410b82190b9601bc0ca88530bf221ac0ec82f310c106560c6822d13c905c62aa89b9032a05c414a8a6b04ee05e410c8267037a1aac39e87111caa29ba13bc00f02e2149428f813109d61374052844103ee09dc53740f78c7618dc07b42ab8c7a18ec45288a30a56225214ac00f0a4a147c09884eb09ba075c052844114de29ac0fb82778a4a147c280863d0c76297c51b89c7085209dc08683eb14aa11a4482893d0a5624fa13bc5250c7a18ec10c817500de07642fc88f311ea14b442941d98c7221c4357890a80df0fcc0374195937218ec31b84ef09d6137416582c70572079c53782950a5214741d284410492065453580f781ee07642de85bb1121076631b863b01ee053c2df88b0832b0b1c15c824909ba13ac2208a6b146e065431e86390c5a25544f889c703b2077411e8429029e237c47088d50c4217dc1c788dd0aea0434392827710590a56293801104ff1404098800684a337ec0b6424f826202940868194849b14ac437421d94e229640858a2483f71c5c27b41f98e1e13da0fbc1310a0213bc2758daf068d07d630085fd0035065616382b9032907ce1b28354832b092410c41938aaa384a098c131009a2912098c4ff09f218f431c8567008a04c4505855509fe) (q (ReplayFast.packedGroup 6 0x38b418c89d68f4f0b2c16382c1057226644c683191c751e865058a21146e297c4f2899d038a0c643f3479f8ab2011c1bf835e8f3b15643cdc2d507e91e36005817e8edb367427b8d9f1c0a06e44fb806f05bd1dae2548559006a18f431d863909de13ac16582c10a0e150c2b385650a8a0d141bf81a703a911260e2844880c712a403145a9801e22ea254c5110b51018e031838d144228dc52f831909511da610f82f6895312a417b476793ca199e2898504876b25f452f818f13e1018e26e84ef075a012c2ac82d50c7a18e427582cb05820d942b585650a2614440ea834300c6199c3b483b5001e00243b343b5806a05fc4f2803d07691da601a80b5012205fc3b3c3b512ce273c0c789e0876b0ed44bc818d12d50ed60c5819113d9018e31e863906ca15ac16582c105aa0d2c02585590aca144c0ea866711c6013c27584ef068601ec1da80630ecb002401e4667859624821dac63d0c72217c430878d076a1244154836d0bd6199a3b1c55906bd037e28380de8ec3096c2c940c18002030c060820d007d0cce27d84ff06660c4422a85428ebb004c0c1475b83d207ac0098201030114d62ec85348e230fb43884759845a085a3abc4150eab0fb41f3475383be32b23a8c74d15ee1d3e16b8e4c8e9b0b5c722474b851207fc1674749932e264c16747478bb214e23a2cd9d03f2367c6c981bd0d1205b239fc3ef0b4116762ec859c8e7b0524273814709da1cee20980d68e6b367427b8df30dae18ca399c44f0d311ca628f87288e6308dc0b5472f837e06ea396c41f05f11cae1e0830e8e5306740bf4727845e0852392c11b00b51c8e18a841506211b0636086ea8e3713e418747198a3a0c3a38bc33f0b6103f63068609054603f238ac25b0b1d1c4e1ab871188ca0fa2387c3fd07d11c3618a81850fcd18ce1c986328c87190c34646338c660bda384cd9d09ee37cc70283550e0f11941f483ed05c51c16285832b05d51c0e1ff83e88c7f0c5431f46fb882a1bea131c2630b1d1c066ef86b88dff100c1f346fd88020f9a37dc46507211a1e6ce84f71be6381434346f987ae0b8a37bc0b700e11bce27b839305d91bbe2fe805a8ddb09cc31646e98dae0be2373c0c916e91b860648bfe8dbf03245bd46dd834205fa36dc113028e04a427946cb8a121412361c1770d59194e6ce8653099d1b0632381b88d7f0c9c18746bd8a3a0cac18746bb819230ca35cc18b02a51ade0648b808d6b032460646ab877a0baa300c51d0d5509a60ef823d02d904ce13481330c021ad2357c1df02d91aae19583108d4b246c17c46a38a8e150c13184550b1d1a86168850b0a091a766ce81df0d2f367c0dc469584ce3832344c267046e0862343c2e307ae0d52342c1df03711a0e0648c268cff0c7417c467d8bb2167a33dc3931b8a0d4a119ce83033608cc0bf8181053e0b3a136c26d042d19e61e480c48ceb118c06d467384ce06ea338c2a1027519be05480588cdb0324601466b843618c2334c2310c6118fe31f830e8ccb06440a9465f8192313a312c1bb02ae099c31246539b3e377c329465d9bda054a32dc68f0d5a194a32bc6470ca7054c0dc8651830a075c0bf464f808a193616880068c971764324c1f90e761712322c22d042918fe1c683528c670d4c18a836505d518c613982168c5b011409181168c570cb4006803a8c5336746cf81bb04ce085c10d844a8c4f095412446258436085a311cddf042e086c0ab462187260bea30fc12301b90196144806482e316dc0b84617809220c230ac7c50f99184e01a8df4891b0134246406d8c6a01b22f1c25d1c3d050631985e2824304fc09040af828602ba07ac14101e9182e31886148ae718d42b946018e121a1a2fec6ff0cbd17be37f865a8bdb1cb437745eb8eaa1bb2065c75d0195179639187348bc31d4438d45df8ea2195a2e8c74f0e65172e3a7871889ef1c5427b44d58e0e13522e0c70509a916f638184d4855f1af415740cb8cde032a09ec2d11b5904ce09e81328163050c05843b38ab60eca055c4c3015503f631b80fc80d318e4034402785a2009a154c143055116ee16887e08b73097435d45b185a238aa063c14b018d03060a580c0818b052c06242eb85a20baa061c14b01850d7e16a835e8277051409d457d8c7a15f2174c2d105d10bbe16882ee87cf0b5c1f343e585ae0f922d5c55506a90b9e16882e686230b4c188430d85a60c32187c2d3061d0fa616b83e886b70b541ad436385aa0d8a1aec2d506b90d8616a83608b5315646f245998c7617ba2cac6370c55164e31d85ec8b1f18ec2f545778c6e18a22bac6370c4d15be31b86248a9b18e430f40b3829602ca02ec2d100b914fe15784d50ca21afa1d7c6b7055d0ea60c6816a83df0ebc26d83a883d307a415a81ee8a5f0fb4170452d8d6600d431e863b0a8a383c732414f8882137427783ad14d626e4192814e8a57084c06a452785ee140e368868a89a3292420f8a3e889311240a944cf8e1a13da1f5cdcb06ae1194267839185ae0faa0a7c14f0c7618dc1c844cf882a369a266cdc306ad12d618c84b18bb60bda254c21f05bd12562a88a44890f08dc10a43f5806a14121d9c6390c6e0b32182c319052b0fbc17041ed8d2e05b20bbc6ff0cc904c621482fa806b0c140988501006a05dc003406f93f6281418c89f6806b0c1409885010596) (ReplayFast.packedGroup 6 0x24542fa891681170dac04784eb09de12a406f876b068600bc2c5855909ca1374045810714ca1214209843901ee05cc48041078ab2041c2428a6e820f022c1b580df09d613bc254876b068600bc2c584e509ba104c21c810706462402083c4dd06d613ac06f8439095200bc3b5808f011613bc1a1863b07de0cfa045c0df0ed6022c047406f80de154c083436b80360dac42a433f94b217641918908849b00bc2c084a901be1dac2ac801b03ae18f431c824d0a2615942b38365037e1db2126c02f0b02023c25480df0ed6006c0eb863d0c7209342b5836506fe0cfc2678dbb05be1e9c3d581c50ed90cfe0378e62849b00bc2c085f10952037c3b5858b00360b2c16081d50f3e0e3419f89fb00de093219fc1bf03ae3662047c4a9005e156400d81d70c7a18e416582c113ee023c19f856b037e0754023836107e60ecc51385811b310fce4fb85530902289a19fc08f0952275406f876b13ee00bc00d81d706ca0dfc4c581c5067e0ecc513433f93ee16042a9876c81bf12a406f8a20859b0b5424640df805e006c2ac8e4905aa00d416582b903d6012c1cf830f06260d7c1b18315082a0d9423282df0d921bc4036848d14a9023e2ac82d5006a199a017ca670ab2143c3cd401b867e006c2878a668037006c017808f14d500be2bf83f3005e156431e86391416037c16681fb1be2054c0df81c50ad60dfc4ce42cd8c7218dc2a982cd14dd0fce01a801b05a600bc2ac8766867f00bc2ac801b05a60fd213bc57f04ed01b62c183ef07c101860068310805f01b4030801b05a600d431c8637148a282c5378a210aae1824303826708ca1d9c2aa80df005e06fc32e81ba805f18f431c856b005e0d9453383550dc637cc6ef8dbb02aa0b8c2c88d9c81bf006c0c287ad01bd01b600d84ef09ba01b41d5817180220c92036c061003600d427784eb00da004c0bf830f067e05c4035433f80da006c16980131c9901b6036844d1372006c008833e80db282c52284950036023c535858507e618f431c84f703f6373432385ab00da06e21f9ca6b0b0a07d46d0406d837e01b21dac04504fd0cfe00d832585a63912156c3ed03ef398417041a78aae29ba030c01b00c2069c52f41d98e4614e20d3c63b006a18dc0ec85cf00361d7416985110a0a155c2a78a45141629bc53589f10b0a365c53385d903f607e40d386470bc20e340fb830f0022086434a89b883ef018418a832d076a14e20ecc01b03b2023e0478e4683b308dc00d82d30a2200d428285570a9e018416382b9148a282c52f8a6f14d616146cb8a670bb2069c0ca838d089e171420a8313002609220d3c4f71b9a07ec323863d0c72056c1ab836503ea1cbc2b5417394a20fbc530417183361acc1a440df81be297a0a7c9e902a5018e0fc85e10a71006e0a782cb0c7618f401a801b0a0e1514163854300c607640d3833f035228dc4f8817113722914505855509de13741d28e5d13e2282c0c281bf02e6085c13381bb0d5208546c9873083b3018c00d8507146e053c4f88171137218ec31e80350a8a150c27784dd074a375c0ec41739c4e375c2dc4171864a07da0a7c0630c7618f401a801b0a0e15142a184ef09ba0e940a783251372003c0b887ef013f012404f417180c6053c19289b90036141c0b8852c829f006c35989e50a0e14b40318a450c7618f401a8545030a0b2c16082ad03aa05c432780350c7618dc27584dd02e6173c0a742ad9416155431e86390ad60d941c38353133a1b8c0e283f2855737fc1a9424d942628342c0811e83ef113430941a78c7618f401a85070a8a150c27784eb068a069c03541d98c7a18e427784eb05960b1c1a281a9070e07442b54171801e04f2015c1bf0371006e0318a4514be006c16884ef09ba018c1d28035005600040b889b9064a1e9472681d90f1a113415641d9933a018c1928a0b0aaa13bc26e83a5006a18e431b82cb058217fc53781f7089a066c4f281d5038a194c44385f3111105c6024802a80db0d942b5402b94be28dc505801b05a213bc26e8063074a18f427587a1055600242d4800f068e25f4126817113e20ed40ec802b063a077442f838f096601b4474875e8557297c00d84ef09ba018c1d289b9064a1e94005844d0556219415647a59372297c51b84ef09d60b2c1a3897d018a009c18e83870f4a02a44ce47a18c9a006a3cec19b0f1917fe28882d1006a38722fdc5130ac9041e51e8a270632299200dc063141628845228a3714be0c6408389e50f3a0b7c2aa86390c6e1b1c7028df309ee16ac232801b14de155c303401b8bf617fc00d479d8c7a18e41b283670ad607444ce4107944228dc18c8a0b00c629142aa863b0c721e743d08a670f5a1ebc3478e05020e0b823d7c63b0c723a023d6c0350f591e8601a87a11c0a13dc2c1858114aa29bc16b8e1c8f4318f431c82df05c20d941f683ef0ad629540df87ae8f3b155431e863909f6143c533879d06ca15ac0df87a105c20fb41f78a550f5f0f9c20a86e90d1e13dc2c881568f4318e431b86c71c0a367c27b81bb0b02099c3048a6e8f3b155431c863705be1b1c7028df309ee16ac2c084650c0e29ba035c63d0c7213bc27282cb058201aa031c0350c7a18e416582c109521dac031879d0a261e7c0ea856b06ca297c4f287a10f5b06340c8818513e21e344be47ab85960b1c16082b913c2))) (q (q (ReplayFast.packedGroup 6 0x1fe61b083bd06c51fde2f0868a80c30cb403047f387da0372309c47d0721095610b8255043116a614b81630c2639ea24ac3bd092a0e442d483e88fe30b7c1a782f68fdf139425c83608fd71474195850b0a8d02760a5814505920adc050809d001e079a3f0c14b028a00441cf809c843b062c10e86b88f9b25040a947c58636062c3f342cb828a051c2a882cb14d91ed64fc831b12d91ece2d585551b9d1dde0a581450f0e052407087768f6313b426f85230a4a11023d7c1bf02ad1eb62ef80e300451eae0a381128f4f01f44c140938786024a3d2c25d04aa06023afc3210bb20b843af85388f4307440b140a3845a38fa050c0a10002028a3cdc26b059d1e4e19b800d061d1e0610a82830431110e12a851302c110fe22184d9087d1db616882d309b613641a1476b899204ea3b3c45908a20c423b1c4d709c60eaa0e7c1cf03960b3a034c28d00d11d7e702871e8ebb012c1cf835e8e571b6c395857c8b9308142e486db0b7d1d3628f85468e97148c282473189720eb2235c5450bae11aa397c19b0016143428f872902c2022c391c181053e095400d4203854615da049c2030126030a31dc4b70c751c061c883e908a211022dfc0130b7d1b6e1e5857c8d87066c36146c9893e0fc2361c15f05120582360c19d02bd1ace00983128d2b022c0cd84f903011a061de83aa8cc30c6c16f465d8a4a1d72329c5c10a7118f60d2878c8c77114c056463984b607d42cc463789320e2a309c2570509181e15084c3027517fe33080888bf70a6c09d4285840e0a1416745f982960524005819b007117de0a381491c2917ce3808692894b159c2b4828d094a15322f1c5c9078215f41d281ef0422131c04d45c9878208142be45c18dae1c7a2dfc525061d16e627f84f90ada159c1e3857c8b5311442c9c4bf07e1164623d83608a5b364c36882f90b7e05aa279c5c90e2913be22a859280bf114402f44eb880a10f2272c3770ec5137626e805300ae1e4a26ec80500aa1e020b9c18f0a7205cc0b544d181f60cf401d44b3870e0baa254c4a307d1125624c849f07d1123603b807304120312242c3ff089b037406b825f1c2110e62ab8e208037006c3a54233803608ca215c01b0db502b600d80ac80cb006c03243f5803638ca1f9c01b0bc50fc600d84f2859f006c16743b386ca0e341af436b8c86055a19fc2e31c0a1cda191ce2f05c10c0e1c682f6859711fc08942c780fe01f408542a9816a00ea075c0eb07a5048609082a905830fc434042b98b0a13da156cdcd0d1d056e1b3815a849f21fc2e0424d802606020d3ce0505c105be022812300ed047e18c811e820f06140eb878c81ef00243a640df809a11f41b0408f837a1b0c044406f87260aaa035c0130621017e1f1843c806b1744267402f882238da00dc02f003618e431b8035149a155c304801b005e00d41398a4c806b00d4017801b0b0a0dac5244035805e006c07b89fe805706340b4401b8036041c00d82cb057200ac27d84fd0a22239c035402b946e037c00d82cb057207ac007805f00560c5401a8a5f06320c745058a2112fa15541688027070e26741fa85570ac229bc04589e5038a194c1b5806e8117066c0af405f80560c5401a863d0c76017a015c01b0c7a18e416582c1057200ac288824d0116159c2b2838703aa1acc0f3408b805e291431d80350c6e18f40158511049a151400d82cb0572079c0b785cf05b2069c037808e805700ac52f824f06ca037c35985070c7a00d431d8545030a00bc31c808b0a9e159c0df82c7055a1f9c2aa89da858f28642aa89f68117093c1b28a210c7618f401a85070a8a037c3598185005e18e416381bf0ace155c16f86c71b3e37cc5378a450116282a163c01b03ae0ab470381b8855b1f9c4e8424f8c7618f401a85070a8a037c35981850c7215ac2b281bf0a9e282c00d81d703721a9c6ef815313c9093652f802b86d600aa085c555021508764a0816882e737f4390402b805605cc53741f58a1e14120f9c237043608520b9c557049d00ae505802b05b201bc07b410b8d820d4a015c02b09d613bc29483430036041e72482d305960ae4003804903d5037e42a801a80df16040b9402b80de00aa047c107141501ae017863d0c7213bc272838b0bf601aa015c02f0056291c5388585020e2832015c08f05a614a4017801b006a18ec31c82cb058e0ae42878e4903e6042c2d7850503d6079c01580df0426394c0c0806b1b6606ca015c08f03e6143c01a801b1c920c4431d86390b5a0f8c08586371222243c2f9802b141507ce01a808f0036392418884eb09ba10f206fc1f50c7218dc47785f711d9023e505808f01be160407bc02f020e291206fc2d9005e17c427584e509ba037c0b98107148e042c241843901ee10aa0b9c5850b120872083c55309ee07ec6e68647011503de2688a2881bf17c427584e509ba2834085848308720c0c215408f805e01bc5358585005627fc4fb8a0d0aa2143c31d8639055a16b2015c553005e006c0eb84cf09ee07ec6dd8dcd0c8e022c50c8a47005618f431c856b1d0a0d941f682dc8117154c00d81d70c7a18e40dc81bd037e07d40f9856a80df29ac2c0801b03ae18ec31c86370bb2245448b85f50bf207ec32381bd141500be31d86390c6e13bc27584a9005e037c3b5834306d6022c2f8824d00de154c5028a0f0bb2) (ReplayFast.packedGroup 6 0x5546ef84cf0aaa225c5da4845815600cc1f0850704361d4442380450a0e086c422885190d60c8c0aa8ddf099e21444368321152921b6283886c90a32f6c1908a8e908f2eac5d18ba70a6220a6267855517391d46019850717122e543a8885115151d460c78321069e1b142ef85e1004202be05785368dcf2f941f78bee87c31d44283881f04361b9c5d4884710d60554345868f1b2638146f583e102d608dc4388829047a2252438c4f90baa181410c43e1903e119420a83e117cd21ae0c6818b1525214600688829093062c54a4847808e211627e827e90332f7c1f78bd8817f02fc1d546df86ca05ba33ccbab07de2e9206fc0710cf201da019c0ab0066011406f40b384c2166203ac56b016601d22d0c25f0b21037e43984fd000e002c06f83ed07ce088c09180d70b23115c70840df808a141c10d84fd01be2e3c5e8800700162a3425ac3210969037e06f850710e60a6c44944b583220c8a212c147029601c206fc0df10e510661238e56862f091c0be40338dbe00cc1f683e707d212dc27e804508de048c72680d70292115c00a83f1004a093e1c18072828306345f6403397a602ac10d8141172e141c4238845006621b41bc84cf06ca377c4258156828302ac36f821b008e2e5c283837f0f3e16441c68849049e21144d989b116fe21ac0a0424f896a2e9a0a0c379099e13dc6ef8dbb0ba220640aa82e10b3e16842148419084a062418b81410922093a36fc7510dbd21265d58bef031a0c6429381548dbf02ac28386df10922e3c4288ba090931b7c283821b109221c45d2884517c921c6283821b108e2114019886d019221c2436c555176d212628388488dbf141c10d879f071a226436f8ba517ca21145e746df8dbe032443684b091331e7c1c68507171e12d45ca485d86ca3962055c85d015504ae0958076912f0fbc5dd437d89d211021bac37506f90b7618d82f881570b7444380aa909f0a5c427488189f2220244acbf1069e2a62427c2990cb9180e301884e910310b43b383e6909f0a1c2a640ab91020b7405583e707f2085411f8123111e213a449c4f71c0a0b8418c831b111e2a4a414cb8316fe2e1454487f983221d7a055c89307c602aa14dc82917b902ae0228123022e044c06a829b0155164e1b187f90b25224e06d83e908ae12dc43d84409123002c0c0488f80161d3a446c54d0ad5222e0a4814701a922261de830e81bf0dfc06f41d383a6073416740df89f6037a440c2dd110e2202432c86516f9221e009888389fa3932440cbe717a6220428380c916fa2dfc18c82e11c0a219427b48818dbe0324283879f16fe0e3425a45319bbe36ec2e8815505c214c42cf487f89e6152a43dc24704290b7642e82dc907f2e641f78b928ea32fcc1f78be688db2f843998b7c85bb0b74439846d172e2ea45ee8751105315545dc47518a0e07ec10a82370ea10b762368b9717522f745e9850717da063424382dc88db21cc236804706fe164423acbf70aa62ee2236c83f008e13ec4db837906ca20a41af846d08ea0e5c1f8842d07f20f9a41fc87b107e2f4c435cbf70aa621aa43dcbd309ee3814170831910ef141c5f642038406174a43ac31b05c121ce35b8be690e3141c27b8e0505c221b618c8b7e90d7141c3cf838d09620c645db46e78dce2e4a434c497093e0d82433c18d0e651d466fe816b03160634549800d0ea121962aa8b7690c715541ab486185c236f41ab485f8ae215aa399c23d02d61ccc13b485d87da187a24ac49506c1216e18c82f890b30b8410f872c90ab0c6c2ee447b88f6164424ac49506c5206627d86d71c0a206231cc63908b60f9a429c49707e121465e68bb117a215540c681fb06f237c41b2884b02a5213e70880d4909b003419b8310836f05542cb853880672f6c5d9818d0632213401982e1036e3982426c31900560ee4170484b837e05ba339c673042d211e5ce8ba3108e2e9a424cb9117162e54423c555063207da422c18d06320c8a421c31b03160c8a1bec37d07e1210631d8362907f11ec40f483d9c22118422b830a9077035470b80dc90330bec1d982e28fdf090410a43b781922e1a0a1c143076d1e6e14b879a89d7115c2754233801608ca215c04508551cfe008809e8b53145c2d4467d8b061cfa2cec57f0b3907f62bf867c815f07f4057444384ae110a2b9c3770fdd0eee1dd8572902f146c40c47fb8a36205a0d7c5590ff500be28a802e835b06bc16181ac80bf12dc02f45918ab6164234ac00b0d291b0628686c086a715541a9482d8a2620b2302c29d0c09103622d840c8fc3012c3f046b38a4a1aca3c9c51d0f251e8628987a08ed70a9c3b5406b8a4a01aa397c5f90e5d13ce22a84f289671444259434f86420b8216ec31902d61a6c6c986d71c0a07e417b834f05b920ce1698e6686df1e9410a436d89160db2057c3bb015e0dbc2b9483188520be2417c49b0a9920b60e8815e8c0b18142f5c4bb0aed0ede1db80530b7a17ac1b64829808e0d82410c437072115ce0fe8572903f1564023837f06c1207620083e89037137c27883aa903314242f38542902f14242f38544902b05140a381148b8f171c2ca481184d6085a406c34907960f142b54805838a054a352c5010391169e18c86a4881b09842d38598880f101c20683f08ff70ddc1b044f586220efc189436b89ea0daa17ac5db05e9)) (q (ReplayFast.packedGroup 6 0x20023c1c14b028e1e5402b8782927f120c089493d8092044a0bec19d0a3e05f20dcc555037124ee139847f102924e651a8393148524c6342892f9b2a1aba081c103143d202e0a28147022120060a28147101601f440047e78bee1f9a413c4df09ce09cc24147e78fce0b2415f81d50296051c02280728f9b077c3e647e785920afc0ea8067070e287a3dac1470292222c06b821b07da1a423d8c21b1cb11eae0648972819f033c1714799828a1eaa3c3c191031e27322b1c0c91325158606489ac80cf019c165453383be05a2165c2c9057e07462fb81d4820713c426f83ad05b213b41a2814b028a28d44bd89b70636209c081879901061e1a081c14b028a040a033c06706fe290a033c2d9037e0d9427884e706960e2c0e885610ac6019c49889e3125e0b2c28080030a660d2c26f84f105920adc1d2809d03d605fc0c281530fce1a3c34687b51b9a367c2aa85ab037611941338814859714143d882cb126f294c49ac0c913890b2e1c883e708ca0fb41658dc09263139c27882d906960e2c03381d106ca0d2c26f814b028a13c416482b703ce24c404d80a100220e92498c1bf13c624c45048555136e25ec4f786b9126737b43424931837e14cc0068009146a28244db83930216077c4f7453382960524299492f85a63862496c409081e0fc2110c221042924ae25f843c9253148c2e9492786ce370218bc523062d24961c883e908a212fc2204923896e0fa2490c1810402060a48cc55701f91e360cf81e10f19245e12f8214922b115c22e83e692273634475891188aa02ca063c20d018d128622884a107e1243e14f890d85320862485c28d0a99242627c84ff0ac9241e10381d4920b0f241c54903852e0922480c51902bd23fe109839107d2034c08a81170092181a2c8c2590b2123f612c8e10884b0f640fc412b808e10941f883750255090612088fb8446085247cc5ef1c0a008c17080f311ef0fb406d479d8a1210141f483e70f3a12dc33a844091eb147428248f38316382a46fc24302f521a643488de82bb08bc28b815c91df300c64d8429190123b628f85b891d7091c29185d48c4f0864313821685430444150821891cf08bc10a85a9042d23961f385150c75157e2af86c091c701cc1e18091091923862b48565051e12842a6449589fe125246fc4510b25236624b8451096e0fc231dc63b1c6d19d633a85b291af0d9c1aa48d5824601ca31dc2ef0c760fa2469c4bb07211b2671b82eb08a21b22468c0990231037e09180de88e3013423842338a2e08ca049c5250125221e16a88868d87002c361447b8ab611ea391c50d0e4522d628488b4866b148419a45738ab215ca154c00905510d8e0268362909b14744264765816a1d9220ec2d500221072467c123022123361698dc891973584464c557118f143c41943b987720d3a462c18d029d224628f81a51121230e644855518d909fe169827e8127004c049472380061c8a3aec04b073e00443ae40938f260cdc0d280929183186471443638ab60d8a45fc3190bb60f8245ec319031a007a45dc5c511730c542eb8548916f11442e947238a3e1c8a45ac5e70b5922ce4598d390aaa3372459c5530aa2335a458cd490aa6336a457cc130aa630e2049c17f012600f2260c4c10add11c62ac8470915b154c62b48ab8aaa306a454c5550aa23082453c555196922960ef8be68b2b155467642a7854e1652451c6190b692286676889f8aa635e244ec89d19be1544679489d8aa615546ac4471872e0e741f8837b08e20d823d9c367038a1eca44dc555187d22663b085b2912f21dc2c38c5a912b13042bb475d861e1d7418946c38bf21b0a420c36506b91e762f385b28ebb1f841cf88410eb91ca62f385cc8d871b0c3ce819b011606040b081ff053e1e9416747238e5206740b0872302bd224e3d2801a89df16d42d6826109dd0c3618a830c910f156c282487798961614626423381161e740ff8232806700cc57948718166174a1c4c3150a5d0e0e1c183888cb717b432d486d8a1e141c67b486b8a1e141c5f743a38a1e141c6a2439b87460e6c1f8463f8d1e17b67028dcd0c7e0b7a0a1c493028510c605a8072866b10c419a831084b7096c2cc44cd8726133431044d58bda1352399c5110e652196289850f0a0e325a42fc50f0a0e3142428c50f0a0e32f21f0c31907c1211e28785071add21162838ce0907f141c2878d5c905317f434743038606375a40fc50f0a0e2d8a40cc18d10091f360c687cd00551da623283608ea31444582436389020d8a330c31b0cc11cce28785071a451c3605a80708dcf086c0aa46618ed219820dbc191036d19e62888c768b3b0c6c17b453380761c3401c446d848e174a225c42105f50f8621082f88157135c270843a806700cc44380aa87130e241f842db862a105403540ab806602ac10d850707c219e437383ed07ce0fa420a843708ca1d4416d8877031a05546ef84cf089615545de88650e662eea225c46d17bd0b6e2838bab174e2e8c5d685d9173a1554267844b1bb6172c2e881bf06ca0b6c2ce85330c22217a3a8cb8917322e545c88b9b16ea08f413b844f032a15545c546e7815600cc1f0867904361d443738819001a1d3a40cc50710a11b9e283821b17562e9c33c853110522e8a33cc47d103d0f8605580330a0e086c1f08845107e19e440c86e7031a) (ReplayFast.packedGroup 6 0x52c0a28147057e0b240a48e4f0efe24d4500893d01aa17dc0e2821303aa1e440738784859700640a3814b0062202a02bc9490fc2040c05481470292052c3b7801900620b2c3ba805706ee1de2043c087028a051c1a180491c9d0d0e043893b068624d451643438032052c0a4862b0fce27140a58145028e05243858935140226b44c98973015224f40e2877501c21e12043c0191282021a095c0511305021e0a480190296137c2768087087618ac2738483028a13c441a842b0fce040c49a8993140225cc49e80a9038a1e5a081c5611389021e26f84e7090605243fa89c5028a20e407388dd010e205204ec78712ee25940c6896880f3000401d40679236112a027c3770ab2159200cc6170032147416285250592148415b8249042a05140a38345009a393c03c804f00ce13c427c857d087a040a00cc079068a013c03384ed09be13c40958145028e0d1402689491c9e1dfc1338079009e019c4e284ed029613c40a4809d0686032440585f91402296c527893d06b2154c18c81c500820b1c1c587dd003225ca1acc345009a0b5416282c90bee247a04ec079028a051c1a2804d1c9e185c27c843d009e019c162814b056e052428d851f0492085404e8359008214ec08143598c2e0b1415b851f0a36092410a8145028e0d140268e4f09f210f403c804f00ce14f4081c2310949027615b82c900f20d140a28147009a044c1ac809d03d6040a30bc4e7068a051c4a4843d05aa13b40a485050a1e1cea295c04d0f3110f62ac834487171ddc4e2434589ce13c403c838b009e051c0a580670e15013e3f3804f131201f60a581470e15013e27384f100f2013c03e838a837b158c4e240798fce01e4067893b0e790216042814b028a051c0de87ff00a21e220dec14b028a051c02b80550ef9033e28788c080f3033c03c814b028e250c4c340cf80f20d144fe81bd06ce10f42328079068a013c067443d828e052440a852b0fc90d1603c89c51292032450041d18f961dc402987b6837b27d403cc14b028e01e40de8943131106f603c87e7138a052c0a485f713a6071404280e103a21dd2042c14b028a051c41287fd00a61e1203fc9c50296051c0a4807f12ba03841a2877480fb27140648949143501e630b8079010a01f452181bd0fce0d9c3218659087a137232cc14b028a0e3432c8835014211940eb8e010f6919660e2895e8c8727140a281490fbe038441244dd8296051c3d4888500a2204a21ec81b12961f94043c213111501f604281bd0fce01e430b84df09e201ec04381d7075601f2163c1c50c862012043c7e7009e021c1c682c70bee276443e8696858f05140a38367058d06f62aa85531495021e4e28147029206f404786a901c237dc04381d100aa1ef20e8c14702921eec02987de810b01e40278617138a0b2415b814905aa0744042843d037a1aa46fb8659071a137404780870596038405480c91292013449e8973038a24740f287da8cb31564026835e887b154c4e289490192296a042c95703ae074403c8085009e271406482cb00fa10f22fcc949145913760e889c5019210f64a489ac810b0e340e880790c2e137c27883ad03ae29b44db81df13de149432e801302fe091c0c28a690b0a02144bd85f90892278a042c4ed09be02a40428021062a01ac4a4843c810b27140a58147029219643318d9f010a06ec4ae80e1068b015c3b741d180f2013c30b84ed0296051415f84f10592012c3f08957129e075c04d8009068a25ec51a831b03a213724abc55314d9253e0de86a71bbe27140648949127a07140ab887d8436222a405c9c5019225244c940798296051c3f380791335185e40580450c2e21f42fb898490fb099c40a877f101601144a4894b08ca033c30b887d0fce255c1b3894f12bf17dc4d2494f828a051c163c95d129e25744e281470292038416387bd80a21ef24aec9c5029605140a4878901c21de24abc5f713b121f62fb89d28c2f099c40a84650efe202c02289491296033c3f3821705920adc30b8989134e285c0e2887d0436255673486e28c2f011410d899b129211940e281570d1e37343da861713551ed61b385aa8c2f07144a484df008a13c43da83671496154c30b8696819f051c0a489f51422261c4fe855106ce0d543718dbb019d1a5e15f82c9029a07140ea815700fa1a340eb8696905737bc342480b84ce202a3bfc81509be05140a384e70efe120a3f2c9c5028a05244aa882b01c21f924aac9c5028a052407680e30f95254e1f68dc090fb07ac43e495184ce0daa4a7c7ff00a220924a4c145028e25224a5c145028e252a4a6c47d1069252e0248110929311f402681128f571eac4b0494783162516725816a927b17dc4ee492f8316055243cc69b02d520d60a281471279064e0e281928f0f20d43c389ea906b062c0c789de901324bc706412f838a1ae2041c1c506d501f60a58145028e020c097807d10f20144404407d80fa020441a487d8aaa11942d58357071a020a407c6470d131abc3448e0c8f4714442b644dd8296051c26e880f0f46014443e49438fce01e24a0c1470292100c06b480186ee009a3cac51f0d411e3e23281128b630cac2d8477f809a044200fc185062a007a041c14b028a1e54400877f00ae1e14041878e8eff052c0a281470efe020c3be4801828a051c02a807f00a61ff23cac78300a6))))) (q (q (q (ReplayFast.packedGroup 6 0x21ec12382190c0a244a1d9c3190766216a1acc50b06220c3c1ac850b0a811856188892b061d0b261e382c88bff11f424740db89260d7a030c00d00c2036c187442b8aa20e4c21545fb846208522fcc2310bef085c10a8267046e20222d4c22d042e085428980e68b2708c443d458f824620ea2bbc247125115d61e485688ac7010c37b45618492065c03f41b1856a090c0d844f588da35f42c28d7a88db16242c38d88854b0a9469685891a390a962c085831a4108060648c1082f30a94100852302f2395c2ba420189ea0a9411082010aee22542ba84d9048e11b436087270b31080613982a5044213d410b822700fe0804289815e89eb0a940888221847e088225cc521086e0c4e1c883e7062613d425c84970ece021222fc45f0b1d150625f82c8823b142c4268717023a1e4c228849f097e0d640424149865614742858437061616c40a4839083a314340e88e228a7b0b4c47a40e7852e058c0b0825701cd14ee22d88b68a57146c39444ed83c205ea02ec38700b909962bf84f6820b0e4c17b40db897e13b2017c4c30c2500b628a85b305a200bc06d821701ba0994016810480c715fc2ec80628a4f07140dc40fd842603f224ac49502d10936292824c89e30c74293866489db0bac71b83bd0589139e1e783c90ad5137e4f4815489bb044c2fd8116897b048c30f888f082d129e1dd84f687d70e4c1f54447864206440aa87f70a710eee36b8e0505f20ece20a875505c103061f3846512a500ee060803a84a713ec0d3c6d71c0a0bdc1d982de82e7129c0b9869b0b2e069a07ac191063a055434586d10bbe178417c8023004214dc29c844704a603d41dd88e90ced0ade23e82b7072112be3ab8276894311bc3814035806a167a02bc0570721087e18c821f02b10ade27d847d009a0ada10fc21f05f1125604080208927048c471448f87220ade15b83e888ff085c12a801a818b083c12b807e80530f3401480c480ef000403b42b185620af40f5447b852e039a238c40507cd118e10785410db5118613284631c2100b601684608897118c132858e887b10d41c8428385060a6403f442b8b1211a46e844178b42035a203c15505c2086c47b409d89ca14440d7809d10010fd627d84ff0d450fce2c3891b0e590fc60b68d95037109f6200827c818f0f0c06343a79976064463142af865e0212075c0eb055d0b3e20182ce873711fc72b88ff0c610e2e29286b309ea12e404241498972125c1fb8149010a0274355438386360e4c4304375838a055a1b8c4bd09860e420d1c19f034601fa1acc3bd06720baa1a8c337001a00f21a2c5830c421b3c36a86d11b761bc40fc82e306a201b21a1c55b0eb90b3e16783e685cb086410a884f050601fa0c7c18f0ebd006600c88e6859f006431d42cb8032224a164c0190d910b1600c892c857f006425042b7803221a2142c0190b2509f600c88e48467006424a41d3803223620e8c0190e45073e00c8382837b0064238414b803208ca0a4c0190735051e00c847a828b00641ba41438032074a095c019080d048600c879a822300640e74103803216a2073c0190509006e00c801a815b006405640658032019204ec01907e9021e00c83f2810b00641f8407f80320b3a03ec3ef1b81015e00c84f9062612e427a83e71102214a02ac237082a09da028c32706e20d7c17580010e3500c61bb81508033051c0a58019008a1f9c0384019803225044e280c900aa0124000805100620d9400c814b028e052449e8a01135a035406b81c504360b9401d897302ae20a43374055806200640a281470226044402b8377104d014e2ab874a80a3014c4e240318032014401889410205014e02b8562806300644a081bd0062014427684df029605140a38055129210ec03f808500fa20dc40180530f1502160a58145028e05240e8407f8296052403f827d0ef6051c0a487bf00a61fb203fc0e11389015626f84f10fce0e9c49c8054806327140648019006225044c94031810e0144178803108ca14ac3f3808509be13c403f83ab00a9021e028893500ae26b2028c145028e012408980511296209c02bc941003101560a384dd0f060154029880680a3253449b403180ae00644e28031019225045164031938a039420a80870d660e34018804d0fce0124022814b028a051c0a4827d0f6e1f443b887c3021e01443e48983130e039c0da85fe810f00c43f38019082a00043008049008a05240a5862b058a051c16482b703ca06c4480809d024201f607289c48063271407284df09e2021c01883ab00f904863dc87730fae1f643e080510f4d01f63f381490032052c315841505920adc35981e500fa048428e885682430064162814b028a051c16481490362240404e87b90ee61f5c30a812a806305140a38111028e05244e28145024200c407787b68063181400c89c506ee03bc4a48019028e052c018834b138a0b140a282bf05920adc0a487710faa1f2c31784af00a6050c20b874884fb03bc4e24121835e0062043c14b028a004400c84150c0213c4164857d013601ec4e280ef010d039e4c38863131d021e0a281490fa6052c0a281490ee2051c3db801905920adc3f381e70f8601ac028827d0242123c24987cf05ca1f2a02bc9c5010e015c06485f880af021c02689490032051c0a58031029218ac3f0810305961eac02b80a9138a) (q (ReplayFast.packedGroup 6 0x165c4cf8b5b06da0f540fd476781ee2a02296c52d0bc3141c5b045d781922c32296cb2309aa08dc10a818d043605543458b450bc21b4427c831910b614e420a85d70a5a174c5b544d58a222ce2256c51114f50ec62f58b2886db1b3436c831905ee0be40ac87f105c212b41d8836d0916111426a475d846e053a3a9c58109ed1cf607d86148e7706343a987170db20eca399c18d047a137a342c22504d919be28785111675196e2878a848c47154c2a88b2a8c170e442cfc51b0a5500b6118802c833f067c11a43a38452204213dcb2f0aaa0e4c58684290262133436b84650572042c1398b66837316142a98696828f01340a3419389fa0722085c21911fe085a083c43700ad03b62838b5681bf167c2cd827b0c15023e436810710d6037c1d1873d107e0e4c085881f0e661554047885110be03244238123111e0bac39d83ed06360e0c37d82f4811f041c43581df01be0e8c0c9816d046e1cf441f855507260864133808f01da217a0c9c73d107e1554083886b01be0e8c1c9869b1b261b5c6e681f905f6218c1ee841508ca0e4442340df8216207c39e883f020e21ac43280df06ca188c00680130e76214443681df02de06fc35c8ded0371037e43688650cb62144311800d0e76062c42f8001032606fc085881f020e1ccc06488470246037c17582c307da1ec441d465b8026188e0858883103d064e39e883f0aaa219439984f903262144009865a83271cf441f8555020e21ac399886509f21a1435686a70bda377c00686b90e75042e083886b0e7a20fc399886506ce042c43681c503260e8c006873b0cde17f43b9419390ca21b40e2873d107e1ccc1b3810710d60e4c0c9835304ce188c371410b90da1d74428810710d6077c085475d8e7a20fc3998367020e21ac432875d0ece0e8c1c9886d100a0ab41a9476790ca1ccc39e883f0eba1d9c436475d89f206140bf81d710da042e39e883f0e660d9c083886b10ca13e42aa81c50a4e042c35683930bda0e8a083c73d107e219427c875d10a2003c43681070d1e1ab43b7881f100a194632885268edf1d74428800f09fa36b2083c73d107e1d74428800f0e6613f408383671b5a207a083ce05020e1cec39e883f0eba21444368555001e1ccc27c85ed05be0c6c1d141078eba2144436873d107e219427e8db1103e1dbc27c868f0d5a201408385268eeb075c293475d89fa1d7439d8db1103e1dbc43687738d5a1a3c39e883f10ca1dc62aa8625838a18923b7c73d107e13f46d8881f0e660d9c7028dcd05c60fb443685ab08ca1be41f488468ebb21b43ae83a3002221940c5873d107e1ccc3b388cd103d1d9e2aa84f90c7f0d9c31f88048ebb21940c587530e660c6c39e883f0db21b343f882dd05c207ec20a83ed07aa0f9c42347539bfa37c437b474983e605aa39ec2b7108e032442f473b8a1e141c572445589f2196202ac4f900260b9402a8056879311541e48498890f0124052425d84ae097410a41738436121c0b9472984b2245a34bcde90d5d19d602288ce8c970b5473f40a181420404039436f89f2192a172c01312420dbc17240618a4a0182136c26d042a0e8611f807e85670e8404241b3856606ca2f5c5530aaa345a2dacbc70ea63342175c2eb01b914ae2f3852b0ba60a8c2f545af8b5e16d422d876083b317640ec82768c97004c43d8283848e0a0a23dc18b09bd0e2e57a81c51725058e24b87670715028e286822d0eb2028c10a847b02c518f60c881548b4b1694488434587de0d12205c40b0ce9180e2bf864a867b0c6419e40c389d2030a1d3c14d074d158612b85608927011424945c7848e244a030c32d00c113ce28784f283630acc0d8402d882200b21c5c01307150a8613782a089db09742e3446d8b0611b211ac00f09d9040e11a8102809f1444027447b84ae11ea2e7c49b0c05132628f863c854f13241534335801a0cd22e4c5c909a105a6725816886b314741ac443b8876074a055c5d50b9e02ac21d84c308aa02122bac1b3035a095c32e43cf879e15d225dca9503162ea214cc60d0976182200dc2990035171e1038e348afb082c2be45ad8a1e18642d685570d2e395c109860d0c1212ec15185c68933126425b80848dd31ba415c47238a3211dc042441790f6091c291828285d7105c1f34225844a08ac03f40d98462085c23880d900390b16288837709ca15cc17782eb077e0b1238dc2250fdd1c5e3668df10d8a364c37bc16b0c8307cc0aa45b183be190434244d1802614940bf442582461c2a1cec47d009a0d741ce839707d20e4426e845109460212203c51d0656142c2a1845b0b6103ce32a8ddf1b76008c079840686b30cac1ac433d85ee12c436884248187002c19e84d101f6030c0cf803e8de337746dd805b05c6046c3f946c988aa1104491843e8d6720c436b82b88d57062c0c68abe874f1aac1d38ab68d57062c0c68ae28d5331a463683ef18c910ee26d84e908751a5e28788a28cef063426f440d88b610343b082148cb30854141c2830431190e15b82ce859b15641664051872e014231cc319106113ce28384fd09f613e427986388c77174c2e7829d11290a0e49081830f4a0a0a317c50b059d18ae114826c81ab048c06a40d987c6042406c451987220fa421983fb0109039e28c822d01ce08522edc3190bb6216a067c365019d185e23085b28a83) (ReplayFast.packedGroup 6 0x18d202fc0550a22023c2f085290a1e00ec1b78b1b09f220840838437001a0f9c256805f03b211ea02ac08f0bc200ec1b7805502a62c045858107086e00341f38a7707da03b20a9c08f0bc200ec02a8153031a05cc0d6800d020e06dc0aa821b042a085c13f823704ce01341398049165a22744048af4836f003408381530d161a346c98d9f075208dc13f821904ce013472b8049165a22747068af482e703a4390814f031a0c841a78173036e11ec3d6868a835b01540a9818d0a1e14a427c8a7f086e0f9c0d6868b1b260ea40ecc237042a14ec43841ad82aa086c10a821709e60f52074cdf11bfa03a20a9c36f163e20840838437001a0f9c53c83ed096a017e10d8241042e042441d405587de0dbc02f80c9160201541908a76829f1b143668d931be203a202fc0c900bd03a60c680b38c820ea202fc335001a0fbc1b784f91602015418a830f00be06f458185551611017e0c683ef0b06133c0fd85311bfa1d2202ac2e10d8a364c0c68749064500ee287805f0166178401d818d0322061402f8055011e03a4288852909f200340c783ef0192054c0a78e05052a0c5439e803e82a709ec593414f8e821cdc0fe821b042a08dc13b8423161d00ee02f80550bc2023c0a781ad02a614440c7800d09f207647028295062a0c4430a827f009213a422b803a83b313e4347871f0e8205540f981d8835b06ac02f414f80be053c0d5c50f0165053e02f8511029e063e0648b04829f017c0a7815381922c4a0a7c3ef0bc21d7c074c0c914ed017e02a8b5880af172c6ef8321032206dc3af40558bc2015c02a8b6b07d210540748191031a017a01ec4f9001a0cc418783c30079017e047805f09f208dc172821914f2043c13f405f856e017c2f040e980aa0fa42378b6b031e03a4591823d161d03a60c7808f00ae10cc21680850bc201545b583e9082a144428780e90cde2c445928db50e66053c34d8693043606fc7028ddf0b96085410b82970b9e0924273872904ae06ac16f836502a506ae33783150642010432d40e98bb209dc39c87431bbe172c6fe853902d62c6c190815514f2086c10a821701d2240a0c7c08f00ae10cc21680850bc22dac20a84f905ca08dc0c7839700bf017c301839b0c462db20c7c4f9011e0b942f08b6b0b7e0c5411b85110a1e0adc1cd8b6900c60ec42ec84af0a7101e626781fb1bbe37f437b40558bc214a40478057029a01541ff800d086610b427c808506620c3c03c83c305ca090c01e83a3034501e617e800d086610b4042827f078600f403c825d0356034415a8e7481bf16142a881fa80bf143c5b4405587da015c20a85110a1e178402a818d035a017c3378b11150a0ee46da405f8bc2219c3a8818f14ed01565b58057011e017c1f68433085a143c5b485e10a22023c27c85d90afe037c00980550e821ce47028ddf0b9617442cd8611043e12b40c886650e0614d429c81bf010a15c418a88890ad5087e1a78a8281bf087c58d4057811e144428785e10a52015c1f38391002600341f6840d01be2c9458d8b27043f1fe453c40df811e0034288850f0bc2037c0d6cb3d16de2a1c076c32102e612d206fc5e1031a14a40a6808f002600340d6850f01be19bc5888a851b6a0c84079869281bf17840c685110bb221bc06f8b05095a08f423d821b042e03bc086882281bf15fc2ec818d031e256c4ac8a77047a36d4213841b0d361a4c34c8d931c0a113c0fc82e301be170a071c18d03be379a047c08f01c603b428385d681c7023c1d980e3043e0c7c31a875108420f84123851116790f8622a82150016086c25683bb8c7a0db6281867e863f087c071808f0766143c18c831f16b62dbc1238b1108aa0f8400586cf150a0644079431f843e038c04783b3063e26544c88b5d048e115410a800b043629fc25a863d088e377c6f8858d06da133a18fc52907de032413dcb13048e115410a800b0436150210fc0e3011e0ecc5a48b430a1e14441238b47166a115410a83ef0016086c25a8a7c81c7023c296808f0b2e023c1d9850f0632038c13d821f161509ee1f78858843f15fc2ec8319019210a441886530daa29fc227800b0d921712071cb5b01670324588408f876602cc26a850f01c6023c5a38b6f06322c4421483bb043e1774347871f06ca0fb41f383e9096e110448a845302a606140c8865b001600fa0a9c15502a614dc10d81bf0ae2085c2e7856a81c7135405980e3169209ec2c0839b16e509ee2838b6506320eec27b82b716a6155459940e381c62c3a06fcdbb0ba2166c17084910bea0c7c2de869f01bd038e5a285070afe13540598429056e038c2d38265169a1b5c13d82dd0ece2bda364c23708a9038e21482b70e3a0c642ec85dd07760fb43a083e707d209dc25b86c901c6110448a84530fd11c765a68555165d194e0c8831d0ca619fa2e9c00b082d008e07280228a832c3425a8a7685030f8c30288ea81670ecc43d854101a6091c27c853b082e003c000850f0a0e171c059876b0502174a2a0c3b30a0e0fa4287854087670ecc59144af8e3e1c74702844f095e0b821d9c3b3168914b65a180c9160d0f5627c83910c0a17321d9c5e10a5a0ea434d86d71c0a0f541d984d487ab178429683d50b2f165c31ac511166d165e064875087ab0ea434985cb1bbe1a6c7028dfd031a143c18c88bd02aa0b8429b85390c6a))) (q (ReplayFast.packedGroup 6 0xee61dc844889cf36742678d9f1bbe18920b9cc2709ce140c1c0813302e211ec1e88035026618c410d8231160e2a7c618817307ae063442e4503826605c4609447b86ce12dc2818e050df10f6e0c6844887b315546684035873604cc01a83d9009214541c08ada87b300d409980490a2a18c472b821b046e11ec179c0c915490bb62aa863e84bb0fb410d8842806b00d4100c6831a3500d601a813306c608041c08049157a2b4431884730c56088c2968a7e84030e041ec83db04ba1554318823101920804553858305da0bca1edc13307b601242398631044618ac024839914fa14b6091852b854213560a1856300fd0f6e1cc8ab887b30d8c0648aa087af01240918430855307e46e886d107b60bea100c68703270f641ef8dc0806b04cc31884d504620aa4352819304020f5c01a818f166d00d672b82370c62086c26f818516b215540648b110b060fbc01a88b903ed0f5e59680c9160508060248631046208041eb8d1b08e7071413983670a590f5e2aa86310462086c1eb81c502ae03246ef8c290b06133a1ebc1c506ce0f5a100cced04020d9c0648c1d0b060fbc4558378855318c402486ed02460aa405a847308f20a843858073010a021c295452d8a0612dc23285fd0e4a045a1ebc50307ae1a42295c3c50ec912de356868f0ee10a4614886d71c0a12dc16e429183160a420b3c23704320854133821b02ce3682200c4010e22140a28bc335154114561688dae8a07155446b86e30dd6377c323862489f700441ac44f3831a04d219cc4b3070e0ce424644e786c630fa099c1330c62395c11b821b073619dc6b68e57046e18c410d86770cbd09466df83528267139c099839b17ce04cc35b4107820e161c48d41ed893a33b2099c5f11cae08dc2798133073613ec67641338726077c099825101de07b227dc3931cae08dc2f880c90266306a279c39b073213be35d8d3c89cf0e6c26ac3631aa60d8c262c0c9187d12de20a875510e912d628882ce896315fc19a44af8aaa115a255c407095502fe0c280be86a3143c11885fb0c3216ba059c18d0d1e1a6c059402b83be00aa05fc793109a0d4425f80be8057063401544ad8afe33c2015c5f70056086c704445783be115a255c55506810c8e0b2818b06450d8e1b18118893b032460d448184be07ea1b1c48106c6012c16a827311a239121c0c6310702395a24cc0c9182512460e2818b0be614ca08cc04d09020d8c2ad82730232131430741199cae09cc338811888af23cc10d85f6834f0c6c0d3445587da16b435443418d361ab434442a9868203ec15444538636069c148c68f0d360a42225cbe510322bd21cbc931072e1a72223c3ef19f9109e12c82488847012c162441b801a192a206c1c50f99101e6e68862861b062c6da4105871a0c340fb40af8aaa13dc36b84cf0b9619540c8831d0042112408280ae880315540e2836702c50fce18d83f287ff10a430140238bde1b5c18e8191004619fa1b6c36d0cc90fee00781e10db90cb619b832c87e712c41f982f687ef0c6c35943f38da60fb46f9871287c30e1c0a84381846e0e021eac6fb0c410ebe31d821885db13dc1ed834d05d90c462c182f389ee38146f582951ba20bcc036416782ce0552173c52b07210b6e2d687170a5d032e06583ae84c71a84195850b0aba15e416d831105cd00de3f58037080e098a1d0c23707410ee64628397846e0e5a1d9c75d072d0a1e14386fc87630b442888e1c8753086c47c415986ce05621d0c21b0ced0e7e1b38708873b063403c43998a0e155c29e4397842a086410d89508703086c23d437b863a0fca0aec221022205721b9c2710d090dbe1b7874a86b7107c16e40e781ce1d6219dc72d0b821d1a19ac18b03f2133c6c98ddf052305ac0f9892e82f7090c1d0401b8336002c34a801b02f505f60be801b0d810a36118879c850f10dc219842d0a2a1004148828d010906c611785170e4e16bc0d88561050e085a196c03f08961522140c39105020f9a0d0c07f03420922194cb0f168a10a45b5425b8b9a096c2ea43278ab21e8a191cab315b20634556432187962002147c5110ab2013c0d7828f0ad10c0628882e98ab22382159c39905650a3e147882e835b100c37f82e9065a0b6c201843305d20c9c17e83010a32021424e81ac856f013423e82b706b90c7e023809c86230fec39142db87ee0ca417442b7873e0e72148c51509de126c40e428d864e38da0dec04d050a156402681bd06bd0a162ac837b06e6126414241d38a0e14742bc86a280a31564018837700a2074c1ad82fd10010a0e1c0833b004d09d618a84b281fb0a3407e40c1886e030441041338aaa077c1f886af101207b413a869b0522373443184ab026502ae3b580aa84f714941f38055072109de2918821086e01541f3425f9bfa203a119c04d08fa08ca12ec0c91535087e0648c1883fb0f442c4889683b316240648c2a835b03740d680d6836f032466741ad84be20f20ccc197033201fa0d5c1c51be2195a031c06305b6180a0b9cc3507de30ba0b1c2e30d221b1c10d8d9f0ce5054e1188216829f00041414107883e1882076c57f09e9023e0c6858500f1017e2c08b6880ab004c0b1403b89fa13e427d86671632023c2f0850f00760154337836f164a053c0d58b5b020e10dc00683e70cb60fb41a740558a220154582805f0192) (q (ReplayFast.packedGroup 6 0x364137842681d305cc15f803d04c636140748c9a857f15446c34173807a0afc0b982cb0afe07ec12f8c6a857f00f413182e7057e08f4173820300f207ec0c6825f18310b9e2aa85511a010afe15f857f0d2e04d40c68cf4857f33f415f802b0b0a3602165c34b193e31b446180df84be037a074c0e903f616046c1802b1a0d03a612f80e919f10afe34b8135031a33da131c51d007a0b4c15f82630596301a131cc9b05b608f464c857f0d2e31aa01bc263006d0afe169851d05b60afa165c2cb05b7153c71042bf807a0afc62a82cb840607ec12f8c1a857f0d2c01e8507057e361467f84af04be07ec2c08af103a721343c9843303a60eaa15fc51d047a0afc258857f0d2e04d40c28ac1001a0cb215fc34b19fa12bc2fb89310d2e086c0e2858509be2dc405f8aee840715fc10142b1856234142bf8d06856316142c08d0284db101430f41738aa23272014c1cd005101062a88bf6807b010401e8277020a05ca07ec23f048609b407e807e82e70e6c0b94287905a1e8411381988457081c0bf4173808200f41a585a9010f09ec00985250cb210cc0b983310b7e0eac34087630782021a0b9c0130a4a09ec32c8243086610b411585bf074205ca115c3ab0d021d8c1e0822a84b716145fd42038b0a3162020c39b007a01040d6c521086e208402bc47707ce090423883f90b32080c12d4041807a015c02082c9050e0ac2020c057008211946d18cac808301046ed8365035a32b202bc03d00ae0b24082c40508e210b417e40578082015c2678dbb020a11941f4839107da0c2417f82e2820b0afc02080571b3a37cc46b810506120b2a082c4cf1b760f9c1f68105069e0b6a02bc2bf0082133c6dd805708ca0fa41c883ed05ce0b8c18382ff86ce0b2e59182d31c99015e15f8041099e36ec01e8ddb1ba20d9c1c682cb05ce0fb466085a9085a015c17ec50f0bf608c444c40579646318c65f804504fe015c55b42e7869e0b8418a830f05b7003455b42cb87ce0e241854105820a3742164c2c9198a161466342c98b0215fc66442bf807a32ea158ccb10b0a32ba157c03b0aae20ca0c1c0130a4a060c0bf8237030a018a01ec0a30a520e6c01e42638a3a098a0d8c19d0361028602180a084af053419141a184ae06820e9c32f03a50a3e1bb830085170ddc14741a389ae068a01bc51d006d09b6138826c83fb07f443b414f86ee0c9a09fc523029d03b62db80ec80ab149402a412987c610ea004c14d001103ae09f80ea81670cac28582c90e0901062a88cc2807b00f467a803d0082329a01ec03d1976147401e80b302520c4c42682ff072211dc1a583ab0d020f04157850905ce150c2a385e9051606a2157c39108de0e8c249854d0a0e15ac4838546825300f405982fd086e10cc1a5851d07561a041e081290a12150c2a385e905160abc10c821504de0892157c12102a50a2e15a8207049215ac2d18214825302cc1a5843307560bf421b81d281670494219842d0f2614740598509025202142bc832f0a86118406c41258a3a0f9c1c8830b08b211dc23782ae81671e4c2168433086e049438c80010166074c0424125886610b4092422b84560ac40f581ff111908ae2688575057a081c44641a389360afc1f441738692138c0d184d10aea081c15e817283470d2427182b103d607fc0b9c54d101900f601e8c950083010429280130cb209ec219827706960bf41d583c103a6090c11f822a80831494009827b086610b4145403d82e60e041a5827b05fa10b429280130cb209dc3b0824308661d8c1d5868107860f0404382cb02a609ac02081a300790106121821304d616cc0d184eb00810b2e47e80d8810f090c009852505b6085c485856b0596021c268438182e6004c292865904f610b4187833111fa0e8406c8380874309ec21680130a4a1afc391846f0a310e0612180130a4a0d2427183c507960b6c10b890b101a0b2c27684d0866309ec219842d0662128404242db847e09ac090854d0ad6081c0ff817e82e71494009827b086610b40b9828b861e1e4c092c32f024905ce29280130cb2090c11f827b0c0e10cc216827706960bf41d583c102e61c54115c5090e9a0684115881082e70e341e0854b030a0684135881104360a2c0aa81150d1e119420341599c9a2c4a092c085024a1212099c08508de0f9425184dc825311bc38740b388de12a426e407185da366c3284039835607ea01ac04509ae04a423784dc80130e840b9839b006a002401c82db16ae18ac099804304e609541c0812315b20a8405a807f039a01c2004c039006a04cc1b1800905b635442aa80b31a320b4418281c9064502ce0248472801304cc01c803506c6337c67580b30046381455e8159009200243268cce87430b6c1cd8133007200d41b18d3b1aa233ac0088049119a19345ab84731a310c160e283b309cd09d6373863082e70e6c01c8c4681f716b467240ad84ea2d3a01cc0c900720b6c01a8133009214541c08aa2807305cc16d803502662c343188e570702086c11b8aa309be00246d880b5030a1d9401c83d70dda1db407d80ac82e705cc16dc6310742395a0b9c173006a309423d8c1882e705cc1b183b9031a308c18c80b31c0a0c1416d8c40877300d41b18c3c82e705cc60d813306c630fc6198011027a2c3c2aa81c50a5a06341dc452d806a313a281c0490a29) (ReplayFast.packedGroup 6 0x28e2c384e7083e0a642ab83491cae08dc11580c901450d3e2c18d848693003c20b851f05fe03f432c433b86c6048219bc0df0dc10a66007841706e60bfc1a8412b8aae16b430c829902550cce22383d8866313dc36b833081f70fb41f780fa866333fc560835b19a1053e0a7857d009d09361c3824c865f161c69742f9883e1084589420f8192307a090c20f065e0cc410388a11a7a003c115841702f60be41998121157a0fdc6784121801e105c115817b05f20ccc19b832d0b0a160427a8adf02a6048413382ff058e06446b8433794fe0fdc5ae4333882e305c58581fd06590be60078cf3189a2b845af8d7f0636071421482f906da1b646b9851f114206aa198c32f0456003c024864d082e333c6398d21166e347c2c2832c865f081c115832f062505ee024800f1b5e14043c68659074605ea197c0c90b12306c587832d8aa6139a01cc55300710c9e0648b0e864b0c740c8833a8243054c09085fa845701240078e4d024614041508659074608fc03f81e10456158a070c2e701c10c8e09c84828627032462b430f819230e2185c0c918890a1616a82848613346c6238adb1aee0fdc6bc4121847e0482183cae10b0a2b7a180c429117620c2076c0ed09ea16046bf42ff8a3e0fea074c0e90a8d0bf62c385891b0d0a7e064829e85f734a42a98cd085db032462a429f915a306a059c0130a4a0cac3ca86010d7a185425f80b306650a2e169836e841f004c19241af8016192a02ac0130a4a1724107872a80a301440d78055006109de33a84770ce108161ee83df0999080e1f683ef0b5a32220f4c4e50ae60a2c19083ac81bf081c1cd8c6b040e080c64e82fb172e0bb40f48c870726037c2e98c63023f097c25586d907a9037e1038c6b0406327417d8b9705da07a46438c9b023e037c631411f85f62e5c13b820718d6080c64e82ed03d2321c1c98c771936161408f8c950a0e0bc428f8891099206944778237053e07ac102846a83d30bc41a582fd0ba6318c0f4825f03f616041468c9885fb0bc415f42fb840e03dc176c207193a080c13b8c7715620b6c2c08c990bf611c42c880d885b70c6c25342cd801e105a165c2e305f60d941c6835c857f11f41f4839108a2110425f82cc856f013448e4225844a0852142c55903e909ee28d82d50ab2388213bc20705b219e4167412982521104261811284b7147c21c424d88220542124c40302a108f60648c04840f19b46474203993a154c63541f78dc231fa0f3c31903ce169a0f4c66d190e318c6478c8108fa0e4420a83e907da07dc3218c95040631dc63581e910b5080e2ed8b8c83ef11f41c8841507d20fb432181f718ea03dc42a8aae83ef190c23e8391082a0fa41f685db18ed07a636b834083cf1d5c0fb41d38462143c06c840b1c2106f6000835883670d9c343417386ce14942aa8172836313e401c41ad838a06ea038c52500e105c60fd84490c8e06140b841a9919603820b9c2ed0bda061435681718eea13420aec6b51971052e60085171815049616181e6818f1614696400d82e20032051cb0d0c062c42047c5551a21015e4548c148067031c04d400d801a184c0b9800d801a028c1cd803302ca00340478056810f16140924033810e00cc65b803304ee358a043c5b7001a0e6c02b80330b6e0034292801304f6196420a8237048603840a580870b0a19246ad85d91ac1052e110814b03620572070c0e11ac90686034890882e710b40de400d801a11f415b804d072210b414241498982234c2b741418a9e024e23e804d091d021e6af86031ad100360198c8700662f7401980931ac612e40068ad3073635940438cb719c6038422b41338b022b52049c08700660e6c5ee8033187e32dc11e8d650b0a338c0708696810f09ec21980130a4a1964121823f085a105c16980930026105c1cd808681270e8c72684a1034201fc049808509a208142c8832f01b221fa092c57f1ad104162ac850481d3117c2a240e18aa6338a05fc921049a06cc3ad4087820a021a01ec20317fa16045fc4033873600cc01e808f814606b201ec03d02ca00cc02bc22d0eb2085414b8443049100de69585811a5d00ce1cd80330a4210dc4108057011e00cc0a48bc70066208405f8036811f00cc41084370a42023c02b40c18aaa154466a408f8066208404780bf886e167a047c0330292023c61382d30a420b6c21b83e707da208423284b90182249c1b2800d024a124c587408f806612e4006843707ce052429083f90482384416982db1042119401e8165006e07a42da808f071a0492047c3570dca37dc04480ef01c21f8a01bc033086e0f9c29083f904820b4c16d8821092e0fb423284b9001a000401e81650182249c1b2812508ee04cc1d183bf09260f042a6803b0a8e06a4103856a806703a45cb80e9006600dc5fe8041011e16040828bf8811f00f41ce8bf0806f00cc0748037008200f45bf808f170d00de01980e9008200f40b2803702e6080a01bc23d028204d2019c2bf01d22e5c1a5803701d2010401e803317f22ff45e48581073e0cd403c8afd017e2a62019c34b006e14740748041007a0b4c101833503a62de45448033109a1e4c19b850508660eac1e083f483a700f40748041040607e46c9834b1b6a074c42442038afe096a019cb87040615441cf803281d303a415fc03d04c705940b9c1530bf6)))) (q (q (ReplayFast.packedGroup 6 0x1b4c33186cf1bbe1b5c17885b7087e10a40f7863104e6086c0ab8d5307261654478826500d606d4044812d02a602ba035c15319dd015e20c8d76802700e402a8d5300ae34f4013801302e60b4c02a8e4d16b1015e67680558d6e009c02a806d019212742aa806b0a46091c2e9841907260cf41d78aa518ae313c2f384690362314a02ac0c900aa105c0098c3280ab01540648c37004e015402b849d01920b4c009817302b101ae02a82ec80af015401c80c900d630b202ac039004e015420f806d068a041c064855500ae09cc0a98c1c80db00e42624055893a01b40648c330072009c02a858701c2004c03882d31c9a2c3a037ce4d169d01b624e80c9186600e444d8587004e0b4c0098c3f00e23934157406b8026105c6214055807230fa029c581189100e602982d5004e00e402a8ced06c6227c0268d771af2148c2e98adb06361564142874b1aea094c3a940638bce33ba02ac2d90b6e33b408c889f1af20c242c281af065a2d6201cc05306c600e469e8013082e35da01ccced1a7a35e429280130b0a192c01c8b5880a7014c0138363093a015412385d3042a086c064827b154a03d4627405581923154064841f18ae154c374831b0192080c55240538d76009c1b180c9093a014c6298c570aa60fbc009852505aa01347268b0f03561bd4366829505c60c541b2806b082a15643b4806c80a715644634027804e346c0138682807f162419740318aaa2b4a013c031004e014c5f385d30a22080c01f88a1017e22846bb8d790b0a015201fcc470762155c10182830a22002c1688e5704e618c4726891902ea04ac30d80c3010a11e430782a7022a0334069803f02a20c541b2814f00de355c6aa857f00c5053e2ca8d52826310a43108d52820b2b842c08adc81cb091c379841501e20394077857708c21f1a011c59319e62af46778ceb0b02008c27b40af872609cc21481310de61b5c2bf84b70cea2d6a029c027006204145f38053113a02bc6a98d790b2614446ba80cf8b021cd2057c053113a35e46bb858500aa311a029cbe705a2096c288805319da354c56d8d771ada0e4c2ca80af063a13c42bf82ab037e033c6ba4105804e00c4623831f05a214442ac874b06c60bc46768adb1aee2d6421481c506da35b428f86cb035102fe0fe87351875018e27b80550dae37343198d5680ab10a43798d52804f009c01886b70ba6080c031851100aa1cd426240638192226c05f40558b0e0bb2013c031004e1adc02a8062816716242c18d0480c7148c0318419019202cc2c48c56816730fc1c982a880c70ec407040558a46018a013c031004e0bb435b82d100aa041412d80e101650416064889b0b0e107c3798d5b06f62b4a02ac587083e015405fc0c911563052059c587083e1bcc26240558de6338a013c2ed05a200c417880550a3e142c443855906ee1b2c0f48001004e0bbc14784630af606040bf824303d50156064802d00a9018e1688511020901860648a8880ab314c5528325189d01465e180c916f100c62778013082e00c40598d1b006202cc34140318026105c018814f040201446bb805101c2004c6bc8d5319da16140b8864f16b10146176858701c2144403080bf046e032460d8c4f187e2a940b88063161e093462940318062014468d868300a306f40284031829e00c468d814f0d0600c602a85250061083e24c8cd8829f080427785250761013e0278321029d07d616b81f4808301045ee420385aa0ada04ec04d013906c61f7838282f701340bd41a9809a07a20c8c31b01e5060e2a98aea82f715642ff40ff88ca137206dc04701b500be089802f09b900c616985590a220ddc018804f01fe0ba2031c19100c50486026827e81fb01140918338817f004c29280bf0cb903ee1b386f081470e441f4841507da1772047c00f0242028c29283430aae023c145839905ca0ec4419823701fa07842688185041a1cfc1c68d530b2a03ec0bd8183035200ec0b984ad02b506a646680a28307347c0318d1882f7324c0318c8c81f7028c09085250686232404785571066354c1d882d3001e32446778d1d02e636b401d408f8242155c05188c90a4a0a2c1cc82e5076220cc07e81e109a20614106873f071a023c07d817b030606a41f7866b1cb106a667e800f02e6080a0c1c23d07de0944635417b8242028c29288c90aae0a2c1cc83b105ca20cc07e81e1011e03ec1b3820281f713440c283d901f605ec2c181fb1be209d20bdc0c9185103ee63a8c79030631ea047c0a30242155c29282e5051620cc07e81e109a206141d8878d073223241a1817b011e06a46738abb19ca03ec3af8844835306a41f78d6315a61d7c6ad41a99066003c6b381a90b0e06c4101c8cd0075023e05181210aae1494172828b01fa07842688185046e0ec41cc88c90686343c6668d131a2a023c031417b991632146388aab1912080c3af40a3814634f4090855706920a6400784170146081c107817b1aee10a46b682f90bb2194c56d42f995ba19ac1dd420f988e028e35d800f082e028c10780a302420cdc1b1841f0b0e0a642ab8349001e105c31880490c9a086c0bd82f906620ccc1ec88ab117e33d217ccce107762aea051c00f082e0cdc090833b01460be42aa8d6285f3003c20b855706920a64051822b02f60d3c27b84e70dae0be45b2867f150d028e05180c91135) (q (ReplayFast.packedGroup 6 0x68c6d881591a520cb459c41a3805a16a40c68159066a2b120c6c0df18dd017e02f8b6c830309041d1812309a905d668585811a1905ce021870c82e3160c5fd415f8b0616245b841518b1605420accd290b0234920aac07f017a1c2a0a7c14f1a2d04fe122813e82a315fc01b414f8b02344a0a6caef0b0a2bb20a5c57f0b022bc20a4c57f0b02353a09fc26f043104f62ac823303e9008e0118bd682672b342c08ace818303042f58ccc825f30ac2a98c10825708b43d0411f877a0e9208ace051b9a045208ecbd11b622b2208ac3670e0e1ed2083c117022a01243b5403b86ce00ea071c11102bd035e0048363190d034e2aa8c6a819f002401a402d805a0024069402d896a00b2059cce90b02339204ecb4b0b022d1a046cd430b0234fa037c06f0255014e0298c4c80df16242c18d6880bb063404e404f81922aa2016c0e700de1444016805d009e0234676802d011a02cc02e8035043e063407084cf1bbe02760aa81f309e5023602e802d00de1444046804f86ee20040a882e9009e1b6c15e854c811b01740168035013a038404680fd01ae038c1ed8b58811b00b407a808d019e0f6c19340cf82ca2d842248503074d0236016808d0b12160c6c08b71081a2fea046c08d019e2fb2046c18d0119038e5ab84490a06095a06bc107038a0e2c0718b56819f038c34e80c9038a2c3204ec05d00520f84204838709660b44021809d079a235204ec8cd1b620d1a02ec05d0846027202ec1ed01c200b402e80f501f9017602e803501ae00b4288811d019e140c2678ddf15b604bc5ac40cf9aea354c6bc80cf17cd0476064811d0a0630fc39a8b80823b032408ccaa503161124587408d83f637f4224853315f10176016808d015a090402e40fd9aea16046bc405d870e017428880fd023205bc1378142811b00d406b808d09660c541c3805d099e07ec0fc8d9d0caa377c6fe86470da237cc17b811d1096047a08ec4b3062a017456d818b092a2f9a046c0c900ba14440b281fb1b3a191c6f980fd011a052a06bc0e101ae04cc08e8d3c826700d40998d3d09f604f40c58ada827b2f9c09e8b58826712cc1958d3c81af035c08e86ba81af00d409980d70d7504f60e289331009035e18982f30e0a0d940c580c9161e30fc40282ad01ad04ce259832b0d7504c62c485831a9904b65ad858116bd04ae6ac85811aa9047e28586b915a2023609e80430246046413381bb037e05bc2128365011a1e3c2d541198c5a19d42dd8322816702cc6764107820e04640c685b101d904666b785811ae5041e267869d1bbe112a07ac5830b12032462c40ed97d216045f540e5866a2a5206bc4690b55034e073803480530b440144087802612ea02bc08700ad033600687008187010c21840bf801a0a32057c00d124902b623680ec8157138c0d1408f80ee3182009c14d002501de0478026806b00d4103406f8a2201ba03ac259107500a672684b3070e048c0228073005205ba037c385081e0bba031c4690955015621e84dc808315441f540398aaa0e4c08f4035801a037c6404027804e00d4009800d190100d600980de804f004c10340238b022f52009c013004601bc009803500720e6c02a8027178e2fd40208bf70b0a0cb416d8af9111e2a5201cc06f006a01d414d8013007209f401e8d9d099e367c6ef862500c62be203ac643002501be01a8bb880db00345e9406b82662b5a02bcd670b0235aa01ac06b00260e6c01a8027004622b40bd805680d700d460d405798ae30fc03b8c54806b004c011806b004e004c006805700da0e6c0708035082a10a41f3839107da11946b1840106520e0c4478ae8806b01bc6b1839308022dac4478ae906360bd41f6803480df0384037839308020fcc1f5858516da223c575406f81c20b5c6b2858505b60cb4569800b00dd01b6013801300da105421483e70806349a036c06b00ae004c1cd802700ea349c6b180e100d901d607080751a2234a403bc58507d501d6070806d1aca1614359832d015901b626684651b4501ae009806b004721ec12385d3027e086403685a1004604241f180d680db091c140821880d733fc0138013001a10a403586210d9e1b5c6dd839b05ce133423283e907da01b417083190572099467d828d1a0901b621482e70cf60d9431086d70572092466a406b99c601540094063880600d625e83e6804f00d401c802700c6004c0068d4719b621ec20b8523048e0ebc200813f043209845a2802304de050c30281090e1601dc1e488ea806b018c01c80130b6e0524013800d069607bc66d8401168a00d4447804500d6085410c878104de048c118822305d615340a183f900ea073c094847706e2132a035c88f047e01ac13b862c80d7084c2c740278072004c006806b1a12009c6a3406b8072004c0068d091a92336c2c2800d08060f9c19684bd1689018e009800d1a66015e0bd80128047008c1f44055801a0afa01cc39b0025009e43d8523048e0ebc201862f059e16941f3402390f610f406984dc802701545f3806d00720154013801300ae01ac6a9889d1aee091c10c826710f6086c29183af05e202ac2e9839301ca008c1b5808315b606fc5ac86df0cc1008e67980230b02018a02bc06b00aa015a038c0bd084901ae035806d80aa311a035c01300aa00e409886d700d6227415c8d7880d7015400980390262) (ReplayFast.packedGroup 6 0x350402a806f179d01566d88c2f061a2b1a026c1fb1be20b5419a805d090209ec08e404780122d141968d488057007435d801d004600e4015804f1a7900ae015801d004600e4026800900aa011c5a04055968a06cc1968d42809b0134027c2d7066a12045e98db1159501360048b45073e011e1968d38807f045427b4023803a00ac0118047001200fc2c4830e807f013c16a8009009a350c2c28d4102a617e41338bcf009236bc563818b058e00fc5a1404f8012013c1878d42809f0024026815304ce17ec14b82370bf216142c48d41179e34c4517871b074601fc0f8804f03022d0a027c1c500d60d9c04187b3058e0fc42fe805b08ce06240ee80ea809b04c404640478b5207da011c01d005600e40588009008e013401181df0bee086c479815102650136004803f0289011e004809d038a011c1cb8022808f002404e8401008e0714025847d09420afc1c883e9085e0fb4159884102c5011e69c85811a6900e62d48034805f011c091847d005d0076015803906c6014400e8d9d1b3e01342fc8153066a099c0d6804f15f2011c325816500a703e400a404f899e377c16a804b1b5e026402a804e809b13dc267808700a6017c0a7804d090203e43258a91152e0fbc1bc83650ab2036a02fc05309ee021c1b184810d6e2bd41968bea80a701342678ddf05aa36bc029805582460e8c15080550446386c10a4055907601fc10d87af0ac5014e02682d51b5e13dc0438363066a013e02180c90141010e53f832d15c10076028803900560074021804f0bf20d8c5f3858917ed013e2fd8231009a0b546d7804f024601d406a404f86c6013c0358078809f0d8c02a804f15b5010e1d1804d003a0d8c16a80ad0482010c09182a100fe014c02f81df0bee086c479882b00c606fc03840539b5e158c05b8063037e01cc1b287c4808700741b180530086017e076858902e1010e1b182d51b5e018c0c5804300ab15640d3401d803a017c0238363024611f4043813d00aa0d0401e405f86c6011c04c82d51b5e025c23e80d90636028a00ec0c70039014e1b185f7043620ac0e2805e803b0d8c23e8087003a014a063c04b01320d8c043806b00bd013e2c4804e810f381436b804d08fa0e441f4841507da0b2a03ccb6d0b122d62035c6ad0d1e1892029c68f0d5a0d0431280fc80871a3c402805e807300ac02880390086133c6ef84f700a601e4035406f8d3a06e413481c3038208e411d80ca80d712040638ad3026a2f72029c0530087002402185890615010e043804301e6354a021c00900de015c16b824100d636c402185f7043608a441581bf027e048c0aa406b801201bc082806a810f021c6a980b182a608c4202801d02120372043c00900de021c0e28305031601ac07b83970085021e5aa858116a1014e0048b4f065a359200fc51b0bce182c1d78415086a10bc11b80850af2205c00f87fa80872f7c2c08be2807300ac02880530bf2010c19a80b1007203240438af902a22a22043c0c90bf608dc19a8b0f026a2a9201cc053008617ec11b85f901620cd4043803917cd021e0778b59026a2b6a021c0530bf20024021858901120bf41db803f16d9010e02985f90086021c5f380f3846209b2043c053008617e45f3840115f1010e2fd82370462002407980fb0086021c01f80f9060d03ee0a9826704622d640e281ad01f61a9a079c0490131021e0c5831b11f221e203cc18b06360ea4497405380a603cc01c848110e500e601c840100f22be40438151808a03e60a8822301f20352079c05301de03ca0a7c18b032102c62678ddf09ee37342fe81c50892056c1b3805900b6235c35c8157030e0e3c058848904f20b041e940f383f2364c0048335018e05ac0b68189030e0774079813515b60aa40a78ae681e703cc0d982a916d2053e1f78311069a0de2079c4cf1bbe13dc6e685fd16b207141b3832d00b6235c0ab8a5d091203ae13c80ea81df059416b840105b603bc0218db1007e048c17582a107da189c1bc826706ca212c26940ef81ee2a0a029c00900a616242c1808902be03bc1028bfa81df002401f846c81130d9c0c94053801203cc0a780ed03be0e4c12f83410db205dc310808901de014a0a7c00900722fdc2c08bf281fb2bec2c08afe81e7002407e80090802017c16b8db10012053c575818b063603cc367869305ba05ac0788c56829f16042c2803f1b09041609182eb04ba20ea063c4cf1bbe059a031c1050b12160c57740518b52037a01fc04302460a840c0402b818e018c01680510902031c031802d00a216a401a800902f600fc13d85a9006a00240ec802b1a3100fe01f8d1f0b0a3482028c17b00a1018e063802d00c62f042d48035001217e40a7848082a30e8c09182a100fe050c03840638b5200d45e38063001217e40ba848080c700241c9803900c634842fc82a50551018e01c8d1b0726018a063c0c7029b00b4100414b8012076209ac1f9026a1b446c9818502da1d940eb83150605031e06381a304c505260c58a9c818f0b5c016818d0012056201bc03702a2031a0a2c1491a9a16146a540d982960532050ca77065a2aa204cc2d7080a08c428780d91b5e185a04bc24105ae36b4025847d027e0e8c09183910c5a10f403f8113085e02dc04b8099028a02820c6c5a90319068e1cd80f703461c6c0e941a3805a0b5c2d4818d02b3))) (q (q (ReplayFast.packedGroup 6 0xbc04a861f07ce03e42d04053800a00d41b281bf12aa010a017c02f008a1d3c006807b00a500be1fc84a102460114017839108ee021405c824e805f01141fc8123054200340c08128805700bc03d812b001a32dc015807880f704ac1158026805f0fe40918045001a11f40178391012e04a203cc045001a335c633829101f22aea012c583009d00160228425004a001202ec47702723942005c00b00b9004600580108057002c015403f801600fa035c00b00d501d600583ea80e3002c253406f80160e7a036c00b0669019e00581aa80c7002c03e405580163702027c00b06f1013600581fa8097002c0ca40478016133a021c00b06a9001e00582da8007000c6d84005800e000e16b8043000632e416b80430d69000e005801100060b54002804719c6002c00882d30726336a023c00b008d001600580110006018416b82d305aa00145d98bb1176a2efc2c482a8800b002c008806105ae0b4c16a800519be335c674858900ce3052002c00b00220b5c169820f0016004403082d719da10ac6804003809a000c0258005016a026c09b81230586050c2b1404d8006012c00280b5013604dc026821704aa01fc093828902e50136001804b000a02d404d8dd7098e0b4c16a8101023e030a025c2d70086243c092890f05ae010c02581e500fe09ac093847f02e5012e05e81ff0849010e27e85010d8601da018c227045e00c42e38043043100e600581f88033002c01c80190096009c018c19d006100660058039003200f4025cba9008f00445dc403d8e5e009a00cc019007a2ea200cc039004e088400c851f033a0744286855f01d100f6005839b003200f42d480e5006900e60238ba9005a00e2023c02701ce00e60238ba9004e1914005806d008e2ea400c8bf3046e091c01c8bc516f20ffc5e4403997da002c16b80471752003400c839b048e00f40fc86d100da0b6c01c8027123a216c20a8391021e1d62023c00b002200340238bb08033002c0068019175200445d880bf04fa011a00cc019004d011e00585a9006a00445d7873b176d005e1168016808705e414e8199062d00e65448a99151a18e454940318442091c43d8317003208640bc817d0b8d008e00581e6802f066c0b0400b8016005c06482e70736165200bc8ab001716a400b800b0a9e008c037809300ed008e1b180168043144c110825b009e038a00bc00b002e03842d480550736018a00bc0c91136305200ac0231955002e01680150072002400580170062008400a803900120302010c291004100c600b80150072002401888b301920132018c017002a16a40b28551008e005401c8009001a0086064889c802f005400b85510aa6305200bc039001200544548c44802b00c401c80091162005401c800908ea00b401c800905f6012c00580390316153c2294015806200e400481650016005c03d8015008622bc0388a070c96002c01c8009005a04bc18d89bd03162c0c054894702d2008414981db0bbe195434586c50d9e1ae4497887505be167416e81c7049611142458369072a14fa038c1650016005c018807b002a00e400485530922192c58a404382ca002c00b803100f6005401c800900ea154c0ef80c900e2192c01681c500f22d7c148804280eb05940058017006201ec00a864b005a00c401c80090282020c06480748107020c0db800b015200e40c5831b128a008407886550d9e0b72041c0c9165900c601c8009001a00c2023c0471966155465140798016154c5e58491167d01d666c85531a8501c610e800a80df329c2a98cc280c7229c65240618b52033a021cb4b001a2d7a00dc0df1905002e00585a900360024069800b0b52035c00dc0e1028200c2005c00b0086006c0a0807680bf33d418c8cd080630a7c450401b8a26010c110803100c6017c03081610486006c10c40638062010c0cd805f83062b02027c1970222066430e85b880630d8c005c0430062017c005804f03360184121890d11bd013e2a88555009e340202fc555158100c6021805f0061018628982210222022a02fc055033620b4289808b03960584070827100c90156070804f873601da018c0311575010e653804f1972155465b85530085013e2aa8cb70aa6051c661404d801a22740088cf28087032402140479166002463e404386c6303a011c0c9181100761b0873106bd004601c8023003a004402180470902013402381fb1be2013c02a86b9037e0dfc0b7405588360182027c04d008e013c0908a94809f062c2248af8809b011c24082d3009a0ed402380c9066a2a22026c04715f203240d98b7c808f002402385f901e9011e2c48009076d010e008801d001a010c45287448087010c0088039003a0b4c1da800d001222945f385f70bf2086c47980628087004401c801d001a002402181c5072e2f9a021c12d0bf22bd2008c01d119a00e4011801d0022007416981c88023002400880c9023203242c48b15011210746224011801200340088335008500460088009001a01340318307008e1484142404d801a062c1828b58808f003453f830715a20d9c03585210bd9008e01c801d05a6008c02383b5005a052c46680c9029205942da8de6808f00e4011802d008e07140a58628808f00b40c74023803a00340168d1a803b007435d801d007200ac01181fb1bfa0b540048047009e28bc5158d43009a) (ReplayFast.packedGroup 6 0x7400f40018b5205ec00980df000600240038585000215fc5b8800b00ae100400640098002002c008800300120b22003c0010006001c006c4b5006d001e00980df0002002c001800d000e2dca006c01301be000400580030b022dbc003c40102f6015a001c4b5000e002c008817b001a000c656400d874600c411f88fa800f12d4001800b002232b4001817b000e006416b88da800f004c03a8d108007004c011801502f6000c28f8507004200140008b6d009a004c003800b0002003401f800f15ae005c00d40218016004c0028021065a0142010c0390da2012c2278013000e00540bd80030a3e141c5418b0f16d622440d282370601000e0058011002600046618cb7000e010401f80191646002c0088003156d007e0058011164500560bd8d5b00160044009800100de00546618b21000e01040168ab4802b01bc2d48b610013002401382d71b59002e25a801f00260084005805f00e1002e00585b70065002e0058014803f002c00f8015802a329a00fc02f0a0e008400f800b05ae1614653851f00561414598855900de338a00fc01f004312d4668401f802600842c5801f000e2b02010c00b194e00a400984b519a6007c0038ac2803f002c00082b1003a009200ac01d19fd002e00a801f008e377c00580510025007e000801f04fa005400985a901be1cec668401599ea00040108015003f34042c08cfc802b0084000801500260004305801f01560ff445a403380020052010c02101ee004c2d480df00da2b02017c0011a010086009801900ea05ec67140159a02161467f4013802600440068cda802700540098021005e0a1a010c2d7002a00240098dad004d004e00a8001005e16a4004801305860aec11f822503aa196410a802111d9004e009834b074600c62d4802700120124017801d001a01fc01a8031042e00ec243809b015e082405d8477006600240bf84f909fe0f3c1d2403b86e2043406640318b52009c004803105fe012400e80010426042c02e846f007a05fc27c84ff0076027c10482110ad2129413e89048077000400685e3074a00ec1de81a107cd00f62d48027001200c400e821300ba00bc0068e27018a083404f83a50002003401d83bd07ce01a42b540318092007410c819f046a0834019809f021a02ba017c26f0d61007620b824710f600c40044013801a05ec5a080130b5231f2009c00d000234e400982cd1a6e1614006832d19ad005600683d1194616a400e84b5005e001458e840102f6005201dc4db06f900960128cc2806700cc052403583c2078c03f402f801a332c0088ca8805b000c00c402b800600f2014c1530bf6040c0588076801f003c03340258b0232fa010c069105e0fa200ec08f001a317a007c00f0025002600780268003000416883b1003a09c41cd802100ed00061b18273000a1d64334839b000200440048b1708aa319c6348c6d18ca160c1b3804e80030e6c139875900ee19a40028631043632fc0008c5d1956328458d858300520dd2000c001073609cc3ac80770cd232fc1b18cb7004a00143188e5704360d9c01d8b1f005a1844015867c805b155c3068609005a1594151820b00c900ae1cd82730eb201dc3348cbf000a0d8c65b800106ce2c7c2c185e5009500061cd82730eb201dc0028669197e0d8c65b86310436155c01a807718ba328458d8375038a00bc347868d08ca17f46e68d9f00b601641a985270236029c1c6808103ae045c5cf8001013d00961cd82730eb201dc33480050c62086c1b1855706ca009465b8cbf006a31746508b1b06ea0714017868f08ca17f4307805b023600aa01ac07706c632dc318821b04e600bc232860f0c1a00ac308811b006a023c0218b1e804b0044004845518d231b40128c64808700d465281c50dde01aa01ac3ef067e19f2017c07700861b8c6ef802f006a0dd458f8063163500d603b808f00c63172017cca500c63282016c56d0ace0f1c31b402b84e6041a00ec511059e00b40ae4015996e004466b4005825601ec00a802f001a0e6c00e8cb701e6004401680b318ce333466b802b0522025430f804d1576086c6f887af000900be00a807b0256048c022802f00fa086c11182290462007465b8011054203e46338ccd19be339403f8abb07de020c0c5885c803b011409185590f3e0dfc325807301b602441e1841b003900be01682c5196d00a66ef8046802b01f40918045044608a4150807f056a00a41a58123008a005426c802f027607342b1402f89b21384727893e802b00540688123008a03e42264029802a03441148223043604ac091804507d20a84232807f05d6014c04140158452088c0918045012a00541fc82a100fe020c0e7837108ee044a00ac095008a00a407c80148053088c0918045093e05bc1508142802b08a41118123008a14ac04a8231002a00a4209401580f600bc04a8123008a13a4204848d06ca005404a84d907da048c02280ff00a900be0958123008a0044016802f00f20e8c150807d0436088c118807f01060d94030809507da127c209845b08b203e40a18425041a084401a854b0d563962030c34b005e0e8c0228123054201f4111807f01a202142b1800500c2113427084d909061372042c3a3008a048c1508223039a01fa041c123008a01cc104816e80fb085406a82590c3e117402280f91c2101e60a6802f808a)) (q (ReplayFast.packedGroup 1 0xa000c0050b52000403b4003893a000a002c00102b9000e67680018162001400185a900020074005801102f632dc00980df080212d465640038002) (ReplayFast.packedGroup 0 0x10022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25477 : (runProg 6 (evenMask 217) (s25477,get4 s25477 0) p25477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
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
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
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
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h66 h74 h75 h77 h85 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s25477 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5065,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1232 96),(R Z6466 u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2170,(R Z7312 u75 75),Z2170,Z2170⟩,Z3121⟩,⟨⟨Z310,Z5470,Z310,Z310⟩,⟨(R u32 Z1535 32),Z6725,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u77 Z2341 77),(R (R Z7535 u55 55) u119 119),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3455⟩,⟨⟨(R u77 Z647 77),Z5768,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1799,(R Z6919 u75 75),Z1799,Z1799⟩,⟨(R u113 Z2513 113),(R (R (R Z7684 u55 55) u85 85) u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3758⟩,⟨⟨(R Z986 u81 81),Z6024,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u118 Z1962 118),(R (R (R Z7064 u55 55) u75 75) u119 119),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u49 Z2898 49),Z7841,(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z4758⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5198,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u89 Z1335 89),(R (R Z6556 u55 55) u119 119),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2204,(R (R Z7342 u75 75) u85 85),Z2204,Z2204⟩,Z3223⟩,⟨⟨Z350,Z5560,Z350,Z350⟩,⟨(R u96 Z1604 96),(R Z6771 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),(R Z7568 u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3512⟩,⟨⟨(R Z697 u10 10),Z5815,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1834,Z6965,Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z7753,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3800⟩,⟨⟨Z1022,Z6092,Z1022,Z1022⟩,⟨Z2018,Z7098,Z2018,Z2018⟩,(R Z2971 u50 50),Z4848⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5330,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u89 Z1390 89),Z6608,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2240 u75 75),(R Z7374 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3320⟩,⟨⟨Z401,Z5631,Z401,Z401⟩,⟨(R u96 Z1651 96),(R (R (R Z6825 u55 55) u85 85) u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),(R (R Z7628 u55 55) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5857,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1864,Z7001,Z1864,Z1864⟩,⟨Z2673,Z7780,Z2673,Z2673⟩,Z3856⟩,⟨⟨Z1096,(R Z6268 u75 75),Z1096,Z1096⟩,⟨(R u112 Z2064 112),Z7129,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3018,Z4921⟩⟩,⟨⟨⟨Z277,Z5380,Z277,Z277⟩,⟨(R u96 Z1452 96),Z6664,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),Z7494,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3384⟩,⟨⟨(R u9 Z513 9),Z5696,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6868,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R Z7661 u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3658⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z5966 u75 75),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1922,(R (R Z7023 u55 55) u119 119),Z1922,Z1922⟩,⟨(R u118 Z2770 118),(R (R Z7812 u55 55) u119 119),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3885⟩,⟨⟨Z1180,Z6380,Z1180,Z1180⟩,⟨(R Z2104 u33 33),Z7150,(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3075,Z4971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5106,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1241 96),(R (R (R Z6478 u55 55) u85 85) u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2177 74),(R Z7322 u75 75),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R Z3153 u121 121)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5487,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1556 96),(R Z6732 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),Z7543,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3488⟩,⟨⟨(R u77 Z654 77),Z5776,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1811,(R Z6924 u75 75),Z1811,Z1811⟩,⟨(R u113 Z2550 113),(R (R Z7737 u55 55) u119 119),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3763⟩,⟨⟨Z991,Z6062,Z991,Z991⟩,⟨(R u118 Z1970 118),Z7082,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u49 Z2910 49),Z7852,(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z4775⟩⟩,⟨⟨⟨Z174,Z5229,Z174,Z174⟩,⟨(R u89 (R u74 Z1339 74) 89),Z6572,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2209,(R Z7359 u75 75),Z2209,Z2209⟩,(R Z3261 u119 119)⟩,⟨⟨Z354,Z5565,Z354,Z354⟩,⟨(R u32 Z1634 32),(R Z6778 u75 75),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2403 48),Z7588,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3519⟩,⟨⟨(R u77 Z706 77),Z5831,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1846,(R Z6972 u85 85),Z1846,Z1846⟩,⟨Z2628,(R (R Z7765 u55 55) u119 119),Z2628,Z2628⟩,Z3828⟩,⟨⟨Z1036,Z6136,Z1036,Z1036⟩,⟨(R Z2026 u119 119),(R (R Z7103 u55 55) u119 119),(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z2989,Z4868⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z5337,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R Z1411 u75 75),Z6624,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2254 48),(R Z7380 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3331⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5651,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1655 96),Z6850,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),Z7632,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3637⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5865,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1870,Z7007,Z1870,Z1870⟩,⟨Z2678,(R (R Z7793 u55 55) u119 119),Z2678,Z2678⟩,Z3861⟩,⟨⟨(R Z1121 u54 54),(R Z6284 u75 75),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u112 Z2071 112),Z7135,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3035,Z4926⟩⟩,⟨⟨⟨Z287,Z5394,Z287,Z287⟩,⟨(R (R Z1489 u13 13) u25 25),(R (R Z6694 u55 55) u119 119),(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2312,(R Z7505 u85 85),Z2312,Z2312⟩,Z3394⟩,⟨⟨Z519,Z5706,Z519,Z519⟩,⟨(R Z1760 u66 66),(R (R Z6879 u55 55) u119 119),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2481 112),(R Z7666 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3668⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5978,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1937,(R (R Z7031 u55 55) u119 119),Z1937,Z1937⟩,⟨(R u118 Z2783 118),Z7816,(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z4720⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z6412,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7155,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3093,Z5018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5156,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1247 96),(R Z6490 u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u74 Z2182 74),(R (R Z7333 u75 75) u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3158⟩,⟨⟨Z333,Z5526,Z333,Z333⟩,⟨(R u32 Z1575 32),Z6741,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),Z7549,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3496⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5782,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨Z1815,(R Z6929 u75 75),Z1815,Z1815⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z7744 u55 55) u119 119),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3769⟩,⟨⟨Z1005,Z6073,Z1005,Z1005⟩,⟨Z1988,Z7087,Z1988,Z1988⟩,Z2956,Z4801⟩⟩,⟨⟨⟨Z184,Z5269,Z184,Z184⟩,⟨(R u89 (R u74 Z1343 74) 89),Z6576,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2223,(R Z7364 u75 75),Z2223,Z2223⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z378,Z5576,Z378,Z378⟩,⟨(R u96 Z1643 96),(R (R Z6802 u55 55) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),Z7596,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3531⟩,⟨⟨Z742,Z5837,Z742,Z742⟩,⟨Z1851,(R (R (R Z6978 u55 55) u85 85) u119 119),Z1851,Z1851⟩,⟨Z2648,Z7769,Z2648,Z2648⟩,Z3832⟩,⟨⟨Z1040,Z6145,Z1040,Z1040⟩,⟨(R u48 Z2032 48),(R Z7109 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z2995 u121 121),Z4900⟩⟩,⟨⟨⟨Z261,Z5362,Z261,Z261⟩,⟨(R u32 Z1431 32),Z6632,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2269 112),(R Z7385 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3339⟩,⟨⟨(R u74 Z501 74),Z5671,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6856,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2465 48),(R (R (R Z7648 u55 55) u85 85) u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3644⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5872,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1879,Z7013,Z1879,Z1879⟩,⟨(R u49 Z2698 49),Z7797,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3868⟩,⟨⟨(R u118 Z1140 118),(R Z6356 u85 85),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2083,Z7139,Z2083,Z2083⟩,(R Z3048 u121 121),Z4932⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5406,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u89 Z1505 89),Z6704,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u77 Z2330 77),Z7523,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3432⟩,⟨⟨(R u9 Z528 9),Z5726,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨Z1765,Z6883,Z1765,Z1765⟩,⟨(R u112 Z2485 112),(R Z7671 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3703⟩,⟨⟨Z968,Z5996,Z968,Z968⟩,⟨Z1951,Z7035,Z1951,Z1951⟩,⟨Z2840,Z7821,Z2840,Z2840⟩,Z4734⟩,⟨⟨Z1201,(R (R Z6436 u55 55) u119 119),Z1201,Z1201⟩,⟨(R Z2158 u10 10),Z7161,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3105,Z5035⟩⟩⟩,⟨⟨⟨⟨Z158,Z5182,Z158,Z158⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6540,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2198,(R (R Z7337 u75 75) u85 85),Z2198,Z2198⟩,(R u118 Z3189 118)⟩,⟨⟨Z344,Z5547,Z344,Z344⟩,⟨(R u96 Z1600 96),Z6746,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),(R (R Z7561 u55 55) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3503⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5788,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨Z1821,(R (R Z6955 u55 55) u119 119),Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z7748,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3793⟩,⟨⟨Z1017,Z6080,Z1017,Z1017⟩,⟨Z2007,Z7092,Z2007,Z2007⟩,Z2965,Z4816⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5298,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1369,Z6592,Z1369,Z1369⟩,⟨Z2236,(R Z7369 u75 75),Z2236,Z2236⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z383,Z5586,Z383,Z383⟩,⟨(R u96 Z1647 96),(R Z6820 u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),(R (R Z7614 u55 55) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3615⟩,⟨⟨(R u77 Z765 77),Z5851,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1856,(R (R Z6997 u55 55) u119 119),Z1856,Z1856⟩,⟨(R (R Z2652 u50 50) u51 51),Z7775,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3850⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R Z6156 u55 55) u119 119),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u48 Z2047 48),(R (R (R Z7114 u55 55) u85 85) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3000,Z4905⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5374,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1445 96),Z6648,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2279 112),(R Z7396 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3353⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5686,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1712,Z6863,Z1712,Z1712⟩,⟨(R u112 Z2473 112),(R Z7653 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3651⟩,⟨⟨Z920,Z5953,Z920,Z920⟩,⟨Z1899,(R (R Z7018 u55 55) u119 119),Z1899,Z1899⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7802,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3877⟩,⟨⟨Z1149,Z6370,Z1149,Z1149⟩,⟨(R u9 Z2093 9),Z7145,(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3054,Z4938⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5422,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1531 32),Z6718,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u77 Z2337 77),Z7528,(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3437⟩,⟨⟨(R u74 Z605 74),Z5751,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6897 u55 55) u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2506 113),(R Z7676 u85 85),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3710⟩,⟨⟨Z980,Z6008,Z980,Z980⟩,⟨Z1957,(R Z7058 u75 75),Z1957,Z1957⟩,⟨(R u118 Z2878 118),(R (R Z7829 u55 55) u119 119),(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z4742⟩,⟨⟨(R u32 Z1218 32),(R Z6458 u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u74 Z2166 74),Z7170,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3109,Z5055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z5067,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1235 96),(R Z6468 u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u74 Z2171 74),(R (R (R Z7316 u55 55) u75 75) u119 119),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3141⟩,⟨⟨Z320,Z5472,Z320,Z320⟩,⟨(R u96 Z1546 96),(R (R Z6727 u55 55) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2342,Z7538,Z2342,Z2342⟩,Z3456⟩,⟨⟨(R u77 Z648 77),Z5773,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1800,(R (R Z6920 u75 75) u85 85),Z1800,Z1800⟩,⟨(R u113 Z2516 113),(R Z7685 u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3759⟩,⟨⟨(R Z988 u81 81),Z6030,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u118 Z1966 118),(R Z7065 u75 75),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u49 Z2901 49),Z7842,(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z4760⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5205,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z6560,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2205,(R Z7354 u75 75),Z2205,Z2205⟩,(R Z3236 u55 55)⟩,⟨⟨Z351,Z5562,Z351,Z351⟩,⟨(R u96 Z1605 96),(R Z6773 u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),(R Z7569 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3514⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z5816,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨Z1839,(R (R Z6967 u55 55) u119 119),Z1839,Z1839⟩,⟨(R u113 Z2616 113),Z7756,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3823⟩,⟨⟨Z1023,(R Z6108 u75 75),Z1023,Z1023⟩,⟨Z2021,Z7099,Z2021,Z2021⟩,Z2985,Z4859⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5332,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 Z1397 89),(R (R Z6614 u55 55) u119 119),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2241 u75 75),(R Z7375 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3322⟩,⟨⟨Z403,Z5642,Z403,Z403⟩,⟨(R u96 Z1652 96),(R Z6826 u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),(R (R Z7629 u55 55) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3632⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5859,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1865,Z7002,Z1865,Z1865⟩,⟨Z2675,Z7781,Z2675,Z2675⟩,Z3857⟩,⟨⟨Z1100,(R Z6272 u75 75),Z1100,Z1100⟩,⟨(R u112 Z2065 112),Z7130,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3021 u51 51),Z4922⟩⟩,⟨⟨⟨Z281,Z5381,Z281,Z281⟩,⟨(R u96 Z1457 96),Z6668,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),(R (R Z7497 u55 55) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3385⟩,⟨⟨(R u9 Z515 9),Z5697,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6870 u55 55) u119 119),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R (R (R Z7663 u55 55) u85 85) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3661⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z5968 u75 75),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1923,Z7024,Z1923,Z1923⟩,⟨(R u118 Z2779 118),(R (R Z7813 u55 55) u119 119),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z4512⟩,⟨⟨Z1191,(R (R Z6386 u55 55) u119 119),Z1191,Z1191⟩,⟨Z2110,Z7151,Z2110,Z2110⟩,Z3077,Z4973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5107,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1242 96),(R (R (R Z6480 u55 55) u85 85) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2178 74),(R Z7324 u75 75),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3155⟩,⟨⟨Z330,Z5505,Z330,Z330⟩,⟨(R u96 Z1557 96),Z6734,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),Z7544,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3489⟩,⟨⟨(R u77 Z659 77),Z5777,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨Z1812,(R Z6925 u75 75),Z1812,Z1812⟩,⟨(R u113 Z2551 113),Z7738,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3764⟩,⟨⟨Z992,Z6064,Z992,Z992⟩,⟨Z1972,(R Z7083 u85 85),Z1972,Z1972⟩,Z2946,Z4778⟩⟩,⟨⟨⟨Z175,Z5249,Z175,Z175⟩,⟨(R u89 Z1340 89),Z6573,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2214,(R Z7361 u75 75),Z2214,Z2214⟩,(R Z3262 u119 119)⟩,⟨⟨Z366,Z5573,Z366,Z366⟩,⟨(R u32 Z1636 32),Z6798,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),Z7590,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3521⟩,⟨⟨(R u74 Z715 74),Z5832,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1847,(R Z6974 u85 85),Z1847,Z1847⟩,⟨Z2645,Z7766,Z2645,Z2645⟩,Z3829⟩,⟨⟨Z1037,Z6138,Z1037,Z1037⟩,⟨(R Z2027 u119 119),Z7104,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2991,Z4875⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5353,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1414 32),Z6626,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2255 48),(R Z7381 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3333⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u13 13) u25 25),Z5652,(R (R (R (R u9 Z429 9) u10 10) u13 13) u25 25),(R (R (R (R u9 Z429 9) u10 10) u13 13) u25 25)⟩,⟨(R u96 Z1656 96),(R (R Z6852 u55 55) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2453,(R Z7643 u85 85),Z2453,Z2453⟩,Z3639⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5867,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1871,Z7008,Z1871,Z1871⟩,⟨Z2679,Z7794,Z2679,Z2679⟩,Z3862⟩,⟨⟨(R u118 Z1134 118),(R Z6288 u75 75),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u112 Z2073 112),Z7136,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3045,Z4928⟩⟩,⟨⟨⟨Z288,Z5395,Z288,Z288⟩,⟨(R u89 (R u77 Z1498 77) 89),(R (R Z6696 u55 55) u119 119),(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨(R Z2317 u13 13),(R (R (R Z7508 u55 55) u85 85) u119 119),(R Z2317 u13 13),(R Z2317 u13 13)⟩,Z3395⟩,⟨⟨Z522,Z5707,Z522,Z522⟩,⟨(R Z1761 u66 66),(R (R Z6880 u55 55) u119 119),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2482 112),(R Z7667 u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3670⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5980,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1945 u54 54),(R (R Z7032 u55 55) u119 119),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 Z2784 118),Z7817,(R u118 Z2784 118),(R u118 Z2784 118)⟩,Z4728⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6426,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7157,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3101,Z5020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z5157,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u89 Z1281 89),(R Z6492 u85 85),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2183,(R (R Z7334 u75 75) u85 85),Z2183,Z2183⟩,(R Z3179 u54 54)⟩,⟨⟨Z336,Z5529,Z336,Z336⟩,⟨(R u32 Z1577 32),Z6742,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),Z7550,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3498⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5785,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨Z1817,(R Z6930 u75 75),Z1817,Z1817⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7745,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3771⟩,⟨⟨Z1014,Z6074,Z1014,Z1014⟩,⟨Z1990,Z7088,Z1990,Z1990⟩,Z2958,Z4803⟩⟩,⟨⟨⟨Z185,Z5276,Z185,Z185⟩,⟨Z1351,Z6580,Z1351,Z1351⟩,⟨Z2226,(R (R (R Z7366 u55 55) u75 75) u119 119),Z2226,Z2226⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z379,Z5581,Z379,Z379⟩,⟨(R u96 Z1644 96),Z6811,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),Z7597,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3566⟩,⟨⟨(R Z747 u13 13),Z5842,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1852,(R Z6980 u85 85),Z1852,Z1852⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7772 u55 55) u119 119),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3842⟩,⟨⟨Z1041,Z6147,Z1041,Z1041⟩,⟨(R u48 Z2038 48),(R Z7110 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z2996 u121 121),Z4902⟩⟩,⟨⟨⟨Z262,Z5363,Z262,Z262⟩,⟨(R u32 Z1432 32),(R (R Z6638 u55 55) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2273 112),(R (R (R Z7392 u55 55) u75 75) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3341⟩,⟨⟨(R u74 Z504 74),Z5679,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6859 u55 55) u119 119),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2469 48),(R Z7649 u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3645⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5930,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7014,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u49 Z2699 49),(R (R Z7799 u55 55) u119 119),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3874⟩,⟨⟨(R u118 Z1141 118),Z6362,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2084,(R (R Z7141 u55 55) u119 119),Z2084,Z2084⟩,(R Z3049 u121 121),Z4933⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5414,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u89 (R u77 Z1511 77) 89),Z6708,(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨(R u77 Z2331 77),Z7524,(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3433⟩,⟨⟨Z565,Z5739,Z565,Z565⟩,⟨Z1770,(R Z6885 u75 75),Z1770,Z1770⟩,⟨(R u112 Z2487 112),(R Z7672 u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3704⟩,⟨⟨Z970,Z6002,Z970,Z970⟩,⟨(R u118 Z1953 118),Z7036,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z2864 u54 54) u55 55),Z7822,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z4735⟩,⟨⟨(R u32 Z1203 32),Z6440,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2159 u10 10),(R (R Z7167 u55 55) u119 119),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3106,Z5041⟩⟩⟩,⟨⟨⟨⟨Z159,Z5189,Z159,Z159⟩,⟨Z1307,Z6542,Z1307,Z1307⟩,⟨Z2199,(R (R (R (R Z7339 u55 55) u75 75) u85 85) u119 119),Z2199,Z2199⟩,(R u118 Z3192 118)⟩,⟨⟨Z347,Z5548,Z347,Z347⟩,⟨(R u96 Z1601 96),(R (R Z6767 u75 75) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),(R (R Z7562 u55 55) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3505⟩,⟨⟨Z671,Z5795,Z671,Z671⟩,⟨Z1822,Z6961,Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R (R Z7750 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3794⟩,⟨⟨Z1018,(R (R Z6086 u55 55) u119 119),Z1018,Z1018⟩,⟨Z2010,Z7093,Z2010,Z2010⟩,(R Z2967 u50 50),Z4817⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5309,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1378,Z6596,Z1378,Z1378⟩,⟨(R Z2237 u75 75),(R Z7370 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z385,Z5597,Z385,Z385⟩,⟨(R u96 Z1648 96),(R Z6821 u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),(R (R Z7619 u55 55) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3616⟩,⟨⟨(R Z775 u75 75),Z5852,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1857,Z6998,Z1857,Z1857⟩,⟨Z2660,Z7776,Z2660,Z2660⟩,Z3852⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z6160,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u48 Z2050 48),(R Z7115 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3005,Z4906⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5376,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1446 96),Z6650,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2280 112),(R Z7397 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3357⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5692,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1723,(R (R Z6865 u55 55) u119 119),Z1723,Z1723⟩,⟨(R u112 Z2474 112),(R (R (R Z7656 u55 55) u85 85) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3653⟩,⟨⟨Z927,Z5955,Z927,Z927⟩,⟨Z1918,Z7019,Z1918,Z1918⟩,⟨(R u113 Z2724 113),(R (R Z7804 u55 55) u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3878⟩,⟨⟨Z1154,Z6372,Z1154,Z1154⟩,⟨(R u9 Z2096 9),Z7146,(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3055,Z4952⟩⟩,⟨⟨⟨Z300,Z5453,Z300,Z300⟩,⟨(R u32 Z1532 32),Z6721,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2338,Z7529,Z2338,Z2338⟩,Z3451⟩,⟨⟨(R u74 Z606 74),Z5764,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6898,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2507 113),(R Z7677 u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3716⟩,⟨⟨(R Z983 u81 81),(R (R Z6014 u55 55) u119 119),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u118 Z1958 118),(R Z7059 u75 75),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2879 118),Z7830,(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z4745⟩,⟨⟨(R u32 Z1219 32),(R Z6460 u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2167,Z7171,Z2167,Z2167⟩,Z3111,Z5056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5092,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1236 96),(R Z6472 u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2172 74),(R Z7317 u75 75),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3147⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5473,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1547 96),Z6728,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),Z7540,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3460⟩,⟨⟨(R u77 Z652 77),Z5774,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨Z1801,(R Z6922 u75 75),Z1801,Z1801⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7686 u85 85),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3760⟩,⟨⟨Z989,Z6046,Z989,Z989⟩,⟨(R u118 Z1967 118),(R Z7066 u75 75),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u49 Z2904 49),(R (R Z7849 u55 55) u119 119),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z4769⟩⟩,⟨⟨⟨Z172,Z5213,Z172,Z172⟩,⟨(R u89 Z1337 89),Z6564,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2207,(R Z7356 u75 75),Z2207,Z2207⟩,(R Z3258 u119 119)⟩,⟨⟨Z352,Z5563,Z352,Z352⟩,⟨(R u96 Z1607 96),(R (R (R Z6775 u55 55) u75 75) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),(R Z7571 u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3515⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z5825,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨Z1843,Z6968,Z1843,Z1843⟩,⟨(R u113 Z2617 113),(R (R Z7763 u55 55) u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3826⟩,⟨⟨Z1025,Z6114,Z1025,Z1025⟩,⟨(R Z2024 u119 119),Z7100,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z2987,Z4860⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z5334,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u89 Z1399 89),(R (R Z6616 u55 55) u119 119),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2243 48),(R Z7376 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3326⟩,⟨⟨Z404,Z5646,Z404,Z404⟩,⟨(R u96 Z1653 96),(R (R Z6844 u55 55) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),Z7630,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3633⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5861,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1866,(R (R Z7005 u55 55) u119 119),Z1866,Z1866⟩,⟨Z2676,Z7784,Z2676,Z2676⟩,Z3859⟩,⟨⟨Z1101,(R (R (R Z6278 u55 55) u75 75) u119 119),Z1101,Z1101⟩,⟨(R u112 Z2067 112),Z7131,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3023 u51 51),Z4923⟩⟩,⟨⟨⟨Z282,Z5389,Z282,Z282⟩,⟨(R u96 Z1458 96),Z6672,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2295,(R Z7502 u85 85),Z2295,Z2295⟩,Z3388⟩,⟨⟨(R u9 Z516 9),Z5702,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1749,Z6871,Z1749,Z1749⟩,⟨(R u112 Z2479 112),(R Z7664 u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3663⟩,⟨⟨Z936,Z5974,Z936,Z936⟩,⟨Z1924,Z7025,Z1924,Z1924⟩,⟨(R u118 Z2781 118),(R (R Z7814 u55 55) u119 119),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z4588⟩,⟨⟨(R Z1195 u85 85),(R (R Z6388 u55 55) u119 119),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2130 u121 121),Z7152,(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3078,Z4993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5137,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1244 96),(R Z6484 u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2179,(R (R (R Z7328 u55 55) u75 75) u119 119),Z2179,Z2179⟩,(R Z3156 u121 121)⟩,⟨⟨Z331,Z5508,Z331,Z331⟩,⟨(R u96 Z1558 96),Z6739,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z7546,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3491⟩,⟨⟨(R u77 Z660 77),Z5778,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1813,(R Z6926 u75 75),Z1813,Z1813⟩,⟨(R u113 Z2552 113),Z7740,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3765⟩,⟨⟨Z993,Z6068,Z993,Z993⟩,⟨Z1977,Z7085,Z1977,Z1977⟩,Z2949,Z4789⟩⟩,⟨⟨⟨Z176,Z5252,Z176,Z176⟩,⟨(R u89 (R u74 Z1341 74) 89),Z6574,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2217,(R Z7362 u75 75),Z2217,Z2217⟩,Z3264⟩,⟨⟨Z375,Z5574,Z375,Z375⟩,⟨(R u32 Z1639 32),Z6799,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2406 48),(R (R Z7593 u55 55) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3524⟩,⟨⟨Z724,Z5834,Z724,Z724⟩,⟨Z1848,(R Z6975 u85 85),Z1848,Z1848⟩,⟨Z2646,Z7767,Z2646,Z2646⟩,Z3830⟩,⟨⟨Z1038,Z6142,Z1038,Z1038⟩,⟨(R Z2028 u119 119),Z7105,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R Z2993 u121 121),Z4882⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z5359,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u32 Z1420 32),Z6628,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),(R Z7382 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3335⟩,⟨⟨(R u74 Z497 74),Z5668,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1657 96),Z6853,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),(R Z7644 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3641⟩,⟨⟨Z883,Z5870,Z883,Z883⟩,⟨Z1873,Z7010,Z1873,Z1873⟩,⟨Z2680,Z7795,Z2680,Z2680⟩,Z3863⟩,⟨⟨(R u118 Z1137 118),Z6350,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u112 Z2074 112),Z7137,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3046 u121 121),Z4929⟩⟩,⟨⟨⟨Z289,Z5404,Z289,Z289⟩,⟨(R u89 Z1499 89),(R (R Z6698 u55 55) u119 119),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2326,(R Z7509 u85 85),Z2326,Z2326⟩,Z3397⟩,⟨⟨(R u9 Z524 9),Z5715,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R Z1762 u66 66),Z6881,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2483 112),(R (R (R Z7669 u55 55) u85 85) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3672⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5982 u85 85),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1948 u54 54),(R (R Z7033 u55 55) u119 119),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2785 118),(R (R Z7819 u55 55) u119 119),(R u118 Z2785 118),(R u118 Z2785 118)⟩,Z4732⟩,⟨⟨(R Z1199 u119 119),Z6428,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2136,(R (R Z7159 u55 55) u119 119),Z2136,Z2136⟩,Z3103,Z5023⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z5164,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6536,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2189,(R (R Z7335 u75 75) u85 85),Z2189,Z2189⟩,(R Z3182 u54 54)⟩,⟨⟨Z341,Z5543,Z341,Z341⟩,⟨(R u32 Z1580 32),(R (R Z6744 u55 55) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),(R (R Z7553 u55 55) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3500⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5786,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨Z1818,(R Z6931 u75 75),Z1818,Z1818⟩,⟨(R u113 Z2556 113),Z7746,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3773⟩,⟨⟨Z1015,Z6075,Z1015,Z1015⟩,⟨Z1995,Z7089,Z1995,Z1995⟩,Z2959,Z4805⟩⟩,⟨⟨⟨Z186,Z5277,Z186,Z186⟩,⟨(R u74 Z1353 74),(R (R Z6586 u55 55) u119 119),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2227,(R Z7367 u75 75),Z2227,Z2227⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z380,Z5583,Z380,Z380⟩,⟨(R u96 Z1645 96),Z6812,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),Z7605,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3595⟩,⟨⟨(R Z748 u13 13),Z5846,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1853,Z6992,Z1853,Z1853⟩,⟨(R (R Z2650 u50 50) u51 51),Z7773,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3847⟩,⟨⟨Z1044,Z6148,Z1044,Z1044⟩,⟨(R u48 Z2044 48),(R Z7111 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z2997 u121 121),Z4903⟩⟩,⟨⟨⟨Z263,Z5369,Z263,Z263⟩,⟨(R u96 Z1440 96),(R (R Z6640 u55 55) u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2274 112),(R (R (R Z7393 u55 55) u75 75) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3351⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5681,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6860,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2471 48),(R Z7651 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3647⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z5938 u55 55) u119 119),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7015,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u49 Z2700 49),Z7800,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3875⟩,⟨⟨(R Z1142 u85 85),Z6364,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2086,Z7142,Z2086,Z2086⟩,(R Z3051 u121 121),Z4936⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5416,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1521 32),Z6712,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2332,Z7525,Z2332,Z2332⟩,Z3434⟩,⟨⟨(R Z588 u10 10),Z5740,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6894,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u49 Z2499 49),(R (R (R Z7674 u55 55) u85 85) u119 119),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3706⟩,⟨⟨Z971,Z6004,Z971,Z971⟩,⟨Z1954,(R Z7054 u75 75),Z1954,Z1954⟩,⟨(R Z2865 u55 55),(R (R Z7827 u55 55) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4736⟩,⟨⟨(R u32 Z1210 32),(R Z6454 u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2162 u10 10),(R (R Z7168 u55 55) u119 119),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3107,Z5042⟩⟩⟩,⟨⟨⟨⟨Z160,Z5191,Z160,Z160⟩,⟨Z1325,Z6548,Z1325,Z1325⟩,⟨Z2202,(R (R Z7340 u75 75) u85 85),Z2202,Z2202⟩,(R u118 Z3193 118)⟩,⟨⟨Z348,Z5550,Z348,Z348⟩,⟨(R u96 Z1602 96),(R Z6769 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2378 112),(R (R Z7563 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3506⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5801,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨Z1828,Z6962,Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z7751,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3797⟩,⟨⟨Z1019,(R (R Z6088 u55 55) u119 119),Z1019,Z1019⟩,⟨Z2014,(R Z7095 u85 85),Z2014,Z2014⟩,(R Z2968 u50 50),Z4820⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5311,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1380,Z6600,Z1380,Z1380⟩,⟨(R Z2238 u75 75),(R Z7371 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z391,Z5616,Z391,Z391⟩,⟨(R u96 Z1649 96),(R Z6822 u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),Z7620,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3618⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5853,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1859,Z6999,Z1859,Z1859⟩,⟨Z2661,(R (R Z7778 u55 55) u119 119),Z2661,Z2661⟩,Z3854⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z6247 u75 75) u85 85),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u112 Z2058 112),(R Z7116 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3006,Z4912⟩⟩,⟨⟨⟨Z275,Z5377,Z275,Z275⟩,⟨(R u96 Z1450 96),Z6651,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),Z7491,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3372⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5693,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6866,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z7659 u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3654⟩,⟨⟨(R Z931 u81 81),Z5956,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1919,Z7020,Z1919,Z1919⟩,⟨(R u118 Z2763 118),Z7805,(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3881⟩,⟨⟨Z1159,Z6374,Z1159,Z1159⟩,⟨(R u9 Z2099 9),(R (R Z7148 u55 55) u119 119),(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3056,Z4956⟩⟩,⟨⟨⟨Z308,Z5464,Z308,Z308⟩,⟨(R u32 Z1533 32),Z6722,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u77 Z2339 77),Z7531,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3452⟩,⟨⟨(R Z616 u75 75),Z5765,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1796,Z6899,Z1796,Z1796⟩,⟨(R u113 Z2509 113),(R (R (R Z7682 u55 55) u85 85) u119 119),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3733⟩,⟨⟨(R Z984 u81 81),(R (R Z6016 u55 55) u119 119),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1959,(R Z7060 u75 75),Z1959,Z1959⟩,⟨(R Z2891 u119 119),Z7831,(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z4751⟩,⟨⟨(R u32 Z1221 32),(R Z6462 u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2168,Z7172,Z2168,Z2168⟩,Z3115,Z5058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z5094,(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R u96 Z1238 96),(R (R (R Z6477 u55 55) u85 85) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2176,(R Z7318 u75 75),Z2176,Z2176⟩,(R Z3152 u121 121)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5486,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1549 96),Z6729,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),(R (R Z7542 u55 55) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3465⟩,⟨⟨(R u77 Z653 77),Z5775,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨Z1809,(R Z6923 u75 75),Z1809,Z1809⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7687 u85 85),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3761⟩,⟨⟨Z990,(R Z6054 u85 85),Z990,Z990⟩,⟨(R u118 Z1969 118),(R Z7067 u75 75),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u49 Z2907 49),(R (R Z7851 u55 55) u119 119),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z4774⟩⟩,⟨⟨⟨Z173,Z5225,Z173,Z173⟩,⟨(R u89 Z1338 89),Z6568,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2208,(R (R (R Z7358 u55 55) u75 75) u119 119),Z2208,Z2208⟩,(R Z3259 u119 119)⟩,⟨⟨Z353,Z5564,Z353,Z353⟩,⟨(R u96 Z1608 96),(R Z6776 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z7574 u55 55) u85 85) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3517⟩,⟨⟨(R u77 Z705 77),Z5827,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1845,Z6969,Z1845,Z1845⟩,⟨(R Z2626 u119 119),(R (R Z7764 u55 55) u119 119),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3827⟩,⟨⟨Z1031,Z6130,Z1031,Z1031⟩,⟨Z2025,Z7101,Z2025,Z2025⟩,Z2988,Z4867⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5336,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1401 89),Z6620,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2248 48),(R (R (R Z7379 u55 55) u75 75) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3328⟩,⟨⟨Z405,Z5649,Z405,Z405⟩,⟨(R u96 Z1654 96),Z6849,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),Z7631,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3635⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5862,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1869,Z7006,Z1869,Z1869⟩,⟨Z2677,(R (R Z7792 u55 55) u119 119),Z2677,Z2677⟩,Z3860⟩,⟨⟨Z1112,(R (R (R Z6280 u55 55) u75 75) u119 119),Z1112,Z1112⟩,⟨(R u112 Z2070 112),(R (R Z7133 u55 55) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3032,Z4925⟩⟩,⟨⟨⟨Z283,Z5393,Z283,Z283⟩,⟨Z1466,(R (R Z6692 u55 55) u119 119),Z1466,Z1466⟩,⟨Z2303,(R Z7504 u85 85),Z2303,Z2303⟩,Z3393⟩,⟨⟨Z518,Z5704,Z518,Z518⟩,⟨Z1759,(R (R Z6878 u55 55) u119 119),Z1759,Z1759⟩,⟨(R u112 Z2480 112),(R Z7665 u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3665⟩,⟨⟨Z941,Z5976,Z941,Z941⟩,⟨Z1931,Z7026,Z1931,Z1931⟩,⟨(R u118 Z2782 118),Z7815,(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z4620⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z6392,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z7154 u55 55) u119 119),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3080,Z5001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5148,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1245 96),(R Z6488 u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2180 74),(R Z7331 u75 75),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R Z3157 u121 121)⟩,⟨⟨Z332,Z5524,Z332,Z332⟩,⟨(R u96 Z1560 96),Z6740,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),(R (R Z7548 u55 55) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3495⟩,⟨⟨(R u77 Z664 77),Z5781,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨Z1814,(R (R (R Z6928 u55 55) u75 75) u119 119),Z1814,Z1814⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7742,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3767⟩,⟨⟨Z999,Z6070,Z999,Z999⟩,⟨Z1978,Z7086,Z1978,Z1978⟩,Z2952,Z4799⟩⟩,⟨⟨⟨Z177,Z5257,Z177,Z177⟩,⟨(R u89 Z1342 89),Z6575,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2218,(R Z7363 u75 75),Z2218,Z2218⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z377,Z5575,Z377,Z377⟩,⟨(R u32 Z1642 32),Z6800,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),Z7595,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3525⟩,⟨⟨Z741,Z5836,Z741,Z741⟩,⟨Z1850,(R Z6976 u85 85),Z1850,Z1850⟩,⟨Z2647,Z7768,Z2647,Z2647⟩,Z3831⟩,⟨⟨Z1039,Z6144,Z1039,Z1039⟩,⟨(R Z2029 u119 119),(R Z7108 u85 85),(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R Z2994 u121 121),Z4888⟩⟩,⟨⟨⟨Z247,Z5360,Z247,Z247⟩,⟨(R u32 Z1426 32),Z6630,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2261 48),(R (R (R Z7384 u55 55) u75 75) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3337⟩,⟨⟨(R u74 Z498 74),Z5669,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1658 96),Z6855,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),(R Z7645 u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3642⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5871,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1874,(R (R Z7012 u55 55) u119 119),Z1874,Z1874⟩,⟨Z2681,Z7796,Z2681,Z2681⟩,Z3866⟩,⟨⟨(R u118 Z1139 118),Z6352,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2076 112),Z7138,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3047 u121 121),Z4930⟩⟩,⟨⟨⟨Z293,Z5405,Z293,Z293⟩,⟨(R u89 (R u77 Z1504 77) 89),(R (R Z6700 u55 55) u119 119),(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨(R u77 Z2328 77),Z7522,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3401⟩,⟨⟨(R u9 Z525 9),Z5716,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R Z1763 u66 66),Z6882,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2484 112),(R Z7670 u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3675⟩,⟨⟨Z967,Z5992,Z967,Z967⟩,⟨(R Z1950 u54 54),Z7034,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2786 118),Z7820,(R u118 Z2786 118),(R u118 Z2786 118)⟩,Z4733⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R (R Z6434 u55 55) u119 119),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2144,Z7160,Z2144,Z2144⟩,Z3104,Z5028⟩⟩⟩,⟨⟨⟨⟨Z141,Z5177,Z141,Z141⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6538,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2193,(R (R Z7336 u75 75) u85 85),Z2193,Z2193⟩,(R Z3184 u54 54)⟩,⟨⟨Z343,Z5545,Z343,Z343⟩,⟨(R u96 Z1599 96),Z6745,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),Z7554,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3501⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5787,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨Z1819,(R Z6947 u85 85),Z1819,Z1819⟩,⟨(R u113 Z2557 113),Z7747,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3774⟩,⟨⟨Z1016,Z6076,Z1016,Z1016⟩,⟨Z2004,(R (R Z7091 u55 55) u119 119),Z2004,Z2004⟩,Z2962,Z4808⟩⟩,⟨⟨⟨Z187,Z5279,Z187,Z187⟩,⟨Z1360,(R (R Z6588 u55 55) u119 119),Z1360,Z1360⟩,⟨Z2229,(R Z7368 u75 75),Z2229,Z2229⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z382,Z5585,Z382,Z382⟩,⟨(R u96 Z1646 96),(R (R Z6814 u55 55) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),(R (R Z7608 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3614⟩,⟨⟨(R u77 Z764 77),Z5849,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1854,Z6994,Z1854,Z1854⟩,⟨(R (R Z2651 u50 50) u51 51),Z7774,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3848⟩,⟨⟨Z1046,(R (R Z6154 u55 55) u119 119),Z1046,Z1046⟩,⟨(R u48 Z2045 48),(R Z7112 u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2999,Z4904⟩⟩,⟨⟨⟨Z267,Z5370,Z267,Z267⟩,⟨(R u96 Z1444 96),Z6644,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z7394 u55 55) u75 75) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3352⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5684,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6862,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2472 112),(R Z7652 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3649⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5942,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1897 u5 5) u33 33),Z7016,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7801,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3876⟩,⟨⟨Z1148,Z6368,Z1148,Z1148⟩,⟨(R u9 Z2090 9),Z7144,(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3052,Z4937⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5417,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1523 32),(R Z6715 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u77 Z2334 77),(R (R Z7527 u55 55) u119 119),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3436⟩,⟨⟨(R Z591 u10 10),Z5749,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6895,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7675 u85 85),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3708⟩,⟨⟨Z972,Z6006,Z972,Z972⟩,⟨(R u118 Z1956 118),(R (R Z7056 u75 75) u85 85),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2866 u54 54),(R (R Z7828 u55 55) u119 119),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z4741⟩,⟨⟨(R u32 Z1216 32),(R Z6456 u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2164,(R (R Z7169 u55 55) u119 119),Z2164,Z2164⟩,Z3108,Z5053⟩⟩⟩,⟨⟨⟨⟨Z161,Z5192,Z161,Z161⟩,⟨(R Z1333 u10 10),(R (R Z6554 u55 55) u119 119),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2203,(R (R Z7341 u75 75) u85 85),Z2203,Z2203⟩,Z3207⟩,⟨⟨Z349,Z5558,Z349,Z349⟩,⟨(R u96 Z1603 96),(R Z6770 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),Z7565,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3510⟩,⟨⟨(R Z695 u13 13),Z5813,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1830,Z6964,Z1830,Z1830⟩,⟨(R u113 Z2605 113),Z7752,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3799⟩,⟨⟨Z1021,Z6089,Z1021,Z1021⟩,⟨Z2016,Z7097,Z2016,Z2016⟩,(R Z2970 u50 50),Z4837⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5312,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u89 Z1388 89),Z6604,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2239 u75 75),(R (R (R Z7373 u55 55) u75 75) u119 119),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3318⟩,⟨⟨Z392,Z5624,Z392,Z392⟩,⟨(R u96 Z1650 96),(R Z6823 u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),(R (R Z7627 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3619⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5854,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1860,Z7000,Z1860,Z1860⟩,⟨Z2664,Z7779,Z2664,Z2664⟩,Z3855⟩,⟨⟨Z1095,(R Z6260 u75 75),Z1095,Z1095⟩,⟨(R u112 Z2061 112),(R Z7117 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3009,Z4915⟩⟩,⟨⟨⟨Z276,Z5378,Z276,Z276⟩,⟨(R u96 Z1451 96),(R (R Z6660 u55 55) u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),Z7492,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3378⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5694,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6867,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R Z7660 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3656⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5960,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1920,Z7021,Z1920,Z1920⟩,⟨(R u118 Z2764 118),Z7807,(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3884⟩,⟨⟨Z1160,Z6378,Z1160,Z1160⟩,⟨(R u9 Z2102 9),Z7149,(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3066,Z4957⟩⟩,⟨⟨⟨Z309,Z5467,Z309,Z309⟩,⟨(R u32 Z1534 32),Z6724,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u77 Z2340 77),Z7532,(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3454⟩,⟨⟨(R u77 Z646 77),Z5767,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨Z1798,Z6900,Z1798,Z1798⟩,⟨(R u113 Z2511 113),(R (R (R Z7683 u55 55) u85 85) u119 119),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3756⟩,⟨⟨(R Z985 u81 81),Z6020,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u118 Z1960 118),(R Z7062 u75 75),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u49 Z2895 49),Z7832,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4754⟩,⟨⟨(R u96 Z1229 96),(R Z6464 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u74 Z2169 74),(R Z7311 u75 75),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3117,Z5064⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25477 ok25477)
