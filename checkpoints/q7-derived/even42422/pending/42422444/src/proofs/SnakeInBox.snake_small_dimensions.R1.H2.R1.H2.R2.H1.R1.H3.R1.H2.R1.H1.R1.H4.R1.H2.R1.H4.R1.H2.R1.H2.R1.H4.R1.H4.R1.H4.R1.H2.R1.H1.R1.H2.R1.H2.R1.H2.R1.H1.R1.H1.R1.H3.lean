import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s32917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 9224435001823744327762) (lf 57349)) (node (lf 1433743) (lf 9298239971626505338924) (lf 1433743) (lf 1433743)) (node (lf 12249052440094493458500) (lf 1062964968028782625) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16443613413) (lf 6272568606372032331796) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863536651) (lf 3359067) (lf 43433863536651) (lf 43433863536651)) (node (lf 12282388631) (lf 9372062994310682837068) (lf 12282388631) (lf 12282388631)) (node (lf 120410953392339) (lf 7453250292487068925960) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132188991568) (lf 765694407004733462) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 100615985504407) (lf 7600743184681767469072) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341815) (lf 14094180434) (lf 4228341815) (lf 4228341815)) (node (lf 135804653068499) (lf 93468555034646) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440393785) (lf 1098989367538040868) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 270367) (lf 9297969747952281223198) (lf 270367) (lf 270367)) (node (lf 8412634141899923931268) (lf 129753177489444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241820701) (lf 134154512400466) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 9076707909254282559538) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13221568645) (lf 3309875) (lf 13221568645) (lf 13221568645)) (node (lf 11879686289) (lf 9150566944242804670516) (lf 11879686289) (lf 11879686289)) (node (lf 44535523139599) (lf 1157562559563251828) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941739) (lf 7453250299084138692628) (lf 1941739) (lf 1941739))) (node (node (lf 927837190414786698) (lf 3408241) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416639157) (lf 9298276037806919712880) (lf 12416639157) (lf 12416639157)) (node (lf 64327672045589) (lf 9224254817156718952456) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 8707754997987748134934) (lf 16309182643) (lf 16309182643))) (node (node (lf 84628054252200188107194376) (lf 7379481334988652527632) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325175) (lf 16778535034) (lf 17114325175) (lf 17114325175)) (node (lf 5973401673) (lf 14093533220) (lf 5973401673) (lf 5973401673)) (node (lf 69827243499579) (lf 7453367404769078444074) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1491118) (lf 7379535391378320605224) (lf 1491118) (lf 1491118)) (node (lf 117661167575234) (lf 1157559256062263338) (lf 117661167575234) (lf 117661167575234)) (node (lf 8523604059) (lf 9002677718788222386190) (lf 8523604059) (lf 8523604059)) (node (lf 3416479) (lf 7748542345840383574084) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869319544422404) (lf 3227973) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 133053390684339) (lf 9150666024534118629430) (lf 133053390684339) (lf 133053390684339)) (node (lf 14966972615) (lf 5534662808028219293704) (lf 14966972615) (lf 14966972615)) (node (lf 1639371844329504812) (lf 9224254823753788719124) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 46732801187861) (lf 3506553) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399648939) (lf 801729253485199368) (lf 103916399648939) (lf 103916399648939)) (node (lf 134704738771093) (lf 9003074032256896827400) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298276040563618513076) (lf 9076897045045469675542) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14698143883) (lf 7527046284777389129752) (lf 14698143883) (lf 14698143883)) (node (lf 1548465) (lf 141296774479886) (lf 1548465) (lf 1548465)) (node (lf 16711885001) (lf 107764085456946) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672121417788) (lf 9002920928561263624234) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 102816082665643) (lf 6862999537914772619308) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455614601) (lf 141300398358596) (lf 114912455614601) (lf 114912455614601)) (node (lf 14966972575) (lf 765690008958222350) (lf 14966972575) (lf 14966972575)) (node (lf 3457297) (lf 7748542346939895201862) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2885804043) (lf 3342667) (lf 2885804043) (lf 2885804043)) (node (lf 134702859460757) (lf 9298276008120105762874) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027448525) (lf 6567716504954852261896) (lf 14027448525) (lf 14027448525)) (node (lf 9298240007367613317292) (lf 1098959680724336660) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087519248516) (lf 3473791) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094124077) (lf 9933168660) (lf 4094124077) (lf 4094124077)) (node (lf 52232641470487) (lf 135249460641806) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775538391) (lf 1107983372787269668) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14832607389) (lf 7600770212876601507868) (lf 14832607389) (lf 14832607389)) (node (lf 1459212463857270853) (lf 141297177133076) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853203) (lf 137452107808836) (lf 14832853203) (lf 14832853203)) (node (lf 69827243728991) (lf 7305793456577180106802) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1062952877965025450) (lf 9371783753541599313964) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1486237360290619402) (lf 1157554859894734918) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1810641) (lf 891790798524825614) (lf 1810641) (lf 1810641)) (node (lf 3391773) (lf 945866979402203210) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 1126029657402867816) (lf 1138821)) (node (lf 7583703087) (lf 9372080991117006307372) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323595) (lf 1098993766457311314) (lf 130306155323595) (lf 130306155323595)) (node (lf 974953) (lf 675621314945531924) (lf 974953) (lf 974953))) (node (node (lf 81605370723245044522893318) (lf 3408225) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16577388695) (lf 9372081009808703979598) (lf 16577388695) (lf 16577388695)) (node (lf 1089990970819895490) (lf 9076563770976462258184) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 16175177937) (lf 7305712376390724501526) (lf 16175177937) (lf 16175177937))) (node (node (lf 100066162573463) (lf 7600761199080276983824) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228309039) (lf 1056872) (lf 4228309039) (lf 4228309039)) (node (lf 135804116164759) (lf 111060741341206) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445145505848) (lf 134148204068900) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319071) (lf 8043744273325080887326) (lf 1319071) (lf 1319071)) (node (lf 47834058006599) (lf 801734202965245994) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832853197) (lf 16375513192) (lf 14832853197) (lf 14832853197)) (node (lf 2105585) (lf 9224317890641246437426) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1543577607) (lf 3522871) (lf 1543577607) (lf 1543577607)) (node (lf 16174686353) (lf 9372026952319524274228) (lf 16174686353) (lf 16174686353)) (node (lf 52232104501263) (lf 82472499068936) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056427) (lf 9002776801278559600660) (lf 2056427) (lf 2056427))) (node (node (lf 44531361898505) (lf 3506545) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416622761) (lf 1319041) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726248130400518164) (lf 8707754990291166740488) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528305913909) (lf 909809595080851478) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 101715094446217) (lf 9372026932528314974224) (lf 101715094446217) (lf 101715094446217)) (node (lf 516153) (lf 88520215789582) (lf 516153) (lf 516153)) (node (lf 8120901717) (lf 16509747236) (lf 8120901717) (lf 8120901717)) (node (lf 1702429936633724986) (lf 9002893906963499352106) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 57727112224777) (lf 9297996775047603634216) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 1157533967831318578) (lf 57729259987013) (lf 57729259987013)) (node (lf 6376054815) (lf 675618016410648590) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 945863680867319876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187370117) (lf 3293511) (lf 110511187370117) (lf 110511187370117)) (node (lf 29140480991253) (lf 8043681238323460374586) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191291231262545068174) (lf 7231763262812585050120) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 9002902902068126203924) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516339658901) (lf 3244411) (lf 99516339658901) (lf 99516339658901)) (node (lf 16845873339) (lf 909801896485855240) (lf 16845873339) (lf 16845873339)) (node (lf 9003002018649834406084) (lf 9224470989938833129480) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040562678857908) (lf 891806189405683748) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 119857371906186) (lf 9371765728147973521432) (lf 119857371906186) (lf 119857371906186)) (node (lf 1515681) (lf 1157560353694859278) (lf 1515681) (lf 1515681)) (node (lf 1794139) (lf 11946229810) (lf 1794139) (lf 1794139)) (node (lf 139105067245757) (lf 9002956957358282653738) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1053944579064430763) (lf 7822230229749414133804) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 972891882211819716) (lf 1157559257807093828) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 778321) (lf 9224137726864941989902) (lf 778321) (lf 778321)) (node (lf 3277077) (lf 9224281872839343685702) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11476787339) (lf 3457359) (lf 11476787339) (lf 11476787339)) (node (lf 1098979476296319124) (lf 9371909869724328706120) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14027432137) (lf 9076473698983914684424) (lf 14027432137) (lf 14027432137)) (node (lf 16174932143) (lf 9076861015148939018260) (lf 16174932143) (lf 16174932143))) (node (node (lf 47830836387863) (lf 878300894926897196) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009373) (lf 1318948) (lf 4094009373) (lf 4094009373)) (node (lf 65427317907527) (lf 93468420816916) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775308983) (lf 107759119400996) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 34636696838159) (lf 9371846795140289593372) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463857246212) (lf 1107974028952256532) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16846151899) (lf 129755660517446) (lf 16846151899) (lf 16846151899)) (node (lf 14093889002893577273406) (lf 9076680887656518287410) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 34637770743823) (lf 9150485875051465343020) (lf 34637770743823) (lf 34637770743823)) (node (lf 120410282221707) (lf 1157562556476244038) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105561) (lf 945833994053369870) (lf 2105561) (lf 2105561)) (node (lf 3522845) (lf 1062960569982451786) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1089541) (lf 3326251) (lf 9076897092324469669996) (lf 1089541)) (node (lf 3288670225) (lf 9298276001523035996206) (lf 3288670225) (lf 3288670225)) (node (lf 130306155323589) (lf 1157562557281550418) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584161865) (lf 882786895388770324) (lf 7584161865) (lf 7584161865))) (node (node (lf 113810124972175) (lf 3514795) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655849) (lf 9372062999808240975958) (lf 3825655849) (lf 3825655849)) (node (lf 51132995625029) (lf 7748434226463977652232) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 9076599807470062682134) (lf 16846332147) (lf 16846332147))) (node (node (lf 1253401) (lf 8043492064049366286352) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 15838748780) (lf 8523341871) (lf 8523341871)) (node (lf 9076798002144061571270) (lf 134150485868566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315284664) (lf 1126035154961088548) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1315079681447624741) (lf 9372080983420424912926) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 4899528711) (lf 1157533967294447658) (lf 4899528711) (lf 4899528711)) (node (lf 16980353237) (lf 135255768875116) (lf 16980353237) (lf 16980353237)) (node (lf 3227907) (lf 9076861031641613434930) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 4764917767) (lf 4764917767)) (node (lf 168228903354419) (lf 9297996782744185028662) (lf 168228903354419) (lf 168228903354419)) (node (lf 114912858300559) (lf 107761266884616) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 7305712375291212873748) (lf 16846250155) (lf 16846250155))) (node (node (lf 936836693155233928) (lf 3309941) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16711622825) (lf 10805641224) (lf 16711622825) (lf 16711622825)) (node (lf 121510330785989) (lf 909801898499457032) (lf 121510330785989) (lf 121510330785989)) (node (lf 1675407238955171892) (lf 9076743922658138800150) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7969822190145161576584) (lf 6715326495137909162008) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1056817) (lf 891801246435426318) (lf 1056817) (lf 1056817)) (node (lf 8120901657) (lf 108863060230186) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034555501134042) (lf 7748524317148222898218) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 101166882300040) (lf 9371927866530652176424) (lf 101166882300040) (lf 101166882300040)) (node (lf 57729259970569) (lf 1157540564901183538) (lf 57729259970569) (lf 57729259970569)) (node (lf 14967070935) (lf 765690004797423630) (lf 14967070935) (lf 14967070935)) (node (lf 3293449) (lf 9224317900536851087428) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110512261177481) (lf 3424585) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987297813) (lf 9371846811632964010042) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965263) (lf 9002650693891923230728) (lf 7583965263) (lf 7583965263)) (node (lf 139104127590605) (lf 909808495569223700) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136316053) (lf 3391869) (lf 117110136316053) (lf 117110136316053)) (node (lf 16845889723) (lf 88519813693448) (lf 16845889723) (lf 16845889723)) (node (lf 9003002017000365523092) (lf 97866064740366) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827109511223) (lf 1062942977795899428) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1286173) (lf 8043708241229526974488) (lf 1286173) (lf 1286173)) (node (lf 2105505) (lf 801729254290505748) (lf 2105505) (lf 2105505)) (node (lf 67626341195851) (lf 137450899849266) (lf 67626341195851) (lf 67626341195851)) (node (lf 139104664527037) (lf 1107978974741200938) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1417261) (lf 9150395803058917769260) (lf 1417261) (lf 1417261)) (node (lf 972891882211819656) (lf 1126007667640188996) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 729169) (lf 801718805977251854) (lf 729169) (lf 729169)) (node (lf 3277079) (lf 9076743949046417866822) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13624500363) (lf 3277139) (lf 13624500363) (lf 13624500363)) (node (lf 65424633258007) (lf 9372062992111659581512) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027399313) (lf 882780298319003656) (lf 14027399313) (lf 14027399313)) (node (lf 17114456239) (lf 891795194289356822) (lf 17114456239) (lf 17114456239))) (node (node (lf 30238650327047) (lf 1116999921515298860) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685107357) (lf 11946696754) (lf 12685107357) (lf 12685107357)) (node (lf 103367511432038939215052822) (lf 111060607123476) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144050661371822294) (lf 945864778902454308) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 10551960982613844549654) (lf 9372062967922403770396) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 125908377215173) (lf 1157559254720086038) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846119115) (lf 115462277578826) (lf 16846119115) (lf 16846119115)) (node (lf 17114816735) (lf 8707755013380910923826) (lf 17114816735) (lf 17114816735))) (node (node (lf 11879702671) (lf 9298077842039919706156) (lf 11879702671) (lf 11879702671)) (node (lf 8043708269824413548682) (lf 1157554860163170378) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9445732885817342951584) (lf 1107963581578412046) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473695) (lf 9076861044835752968266) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 2483200005) (lf 3162419) (lf 2483200005) (lf 2483200005)) (node (lf 11879702697) (lf 9371846808334429126708) (lf 11879702697) (lf 11879702697)) (node (lf 1062970472298815690) (lf 141303753916520) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 66528037642281) (lf 1098959680723779604) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198697611) (lf 3244397) (lf 113811198697611) (lf 113811198697611)) (node (lf 8120639541) (lf 9372026973210245202010) (lf 8120639541) (lf 8120639541)) (node (lf 64327135158293) (lf 7453367386077380771848) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 9076680872263355498518) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945346057) (lf 7895981161854204739600) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325087) (lf 16375619700) (lf 12819325087) (lf 12819325087)) (node (lf 9076798002144061472918) (lf 11945787428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 801734199140040746) (lf 2056315) (lf 2056315))) (node (node (lf 12282355881) (lf 8043555127638289121320) (lf 12282355881) (lf 12282355881)) (node (lf 12027664488512367419398) (lf 1157540564364312618) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16980353181) (lf 137455463252086) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 8707755023276515573828) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134926016521) (lf 3506497) (lf 40134926016521) (lf 40134926016521)) (node (lf 133603213615283) (lf 8043744286519220420662) (lf 133603213615283) (lf 133603213615283)) (node (lf 113813078204559) (lf 9127657480) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930605) (lf 7748515297854340235284) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 725160912994074632) (lf 34638576115755) (lf 34638576115755)) (node (lf 117112149942421) (lf 9002956938666584981512) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 1107967979624923158) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12550643851) (lf 7895918115857467949080) (lf 12550643851) (lf 12550643851)) (node (lf 1564849) (lf 1157540562485264398) (lf 1564849) (lf 1564849)) (node (lf 14564384921) (lf 129753781469226) (lf 14564384921) (lf 14564384921)) (node (lf 9372076526007534436538) (lf 9224263843047671382058) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1342104577880981547) (lf 9372080988917983051816) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 99135754527527676485861384) (lf 1157562555134066738) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 14967038159) (lf 7231889366900686536718) (lf 14967038159) (lf 14967038159)) (node (lf 3293455) (lf 9076861041537218084932) (lf 3293455) (lf 3293455)))) (node (node (node (lf 900812294115631236) (lf 3162443) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 103915996995733) (lf 9298140900131284402234) (lf 103915996995733) (lf 103915996995733)) (node (lf 5436448785) (lf 6272559592575707807752) (lf 5436448785) (lf 5436448785)) (node (lf 9298240007368016167084) (lf 945837292588253204) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 810733705035423876) (lf 3359103) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16845856939) (lf 1107974028146950152) (lf 16845856939) (lf 16845856939)) (node (lf 65426915254355) (lf 115458251046926) (lf 65426915254355) (lf 65426915254355)) (node (lf 8523800631) (lf 891810587452260388) (lf 8523800631) (lf 8523800631))) (node (node (lf 1279072875734892573) (lf 9150666008041444212760) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1663171) (lf 909815645347594260) (lf 1663171) (lf 1663171)) (node (lf 12765696389844770185290) (lf 13154189380) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 9445872513900345000124) (lf 9224434979833511772202) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 130304812884139) (lf 7379535393577343860780) (lf 130304812884139) (lf 130304812884139)) (node (lf 50032947060747) (lf 108862456528966) (lf 50032947060747) (lf 50032947060747)) (node (lf 1827025) (lf 9224173755661961019406) (lf 1827025) (lf 1827025)) (node (lf 3473689) (lf 9076861042636729712710) (lf 3473689) (lf 3473689)))) (node (node (node (lf 43431850270731) (lf 3424597) (lf 43431850270731) (lf 43431850270731)) (node (lf 12416639127) (lf 9150566957436944203852) (lf 12416639127) (lf 12416639127)) (node (lf 1522266157846528083) (lf 1062924286098178056) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139654084542638) (lf 6567806584643981230102) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 10256632915856673923078) (lf 1144046259834699888) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16980091061) (lf 13288874054) (lf 16980091061) (lf 16980091061)) (node (lf 135804250415303) (lf 134150351650836) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280234678) (lf 1107994367903711268) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12819095695) (lf 7527046288075924013086) (lf 12819095695) (lf 12819095695)) (node (lf 117111747289221) (lf 111061479538724) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241869901) (lf 135253487173706) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 7748542335944778924082) (lf 2105473) (lf 2105473))) (node (node (lf 1433771) (lf 8855401020266358947884) (lf 1433771) (lf 1433771)) (node (lf 1679437) (lf 1157560357721391178) (lf 1679437) (lf 1679437)) (node (lf 1990891) (lf 9076897040647423164430) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 1098993765584797778) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3424553) (lf 9076897078030818508882) (lf 90117)) (node (lf 1450033) (lf 9372026947921477763116) (lf 1450033) (lf 1450033)) (node (lf 12249124504285802504266) (lf 1062964969438281810) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15906676933) (lf 6567716511551922028564) (lf 15906676933) (lf 15906676933))) (node (node (lf 43433863536647) (lf 3391835) (lf 43433863536647) (lf 43433863536647)) (node (lf 16577388723) (lf 9372081008709192351820) (lf 16577388723) (lf 16577388723)) (node (lf 8929206034056162730178) (lf 7748398197666958622728) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13577380161132188794928) (lf 9076563778673043652630) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 118208171548823) (lf 7895891089861657165840) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341807) (lf 17248698450) (lf 4228341807) (lf 4228341807)) (node (lf 122609976631447) (lf 97866601611286) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955258445950943320) (lf 1107996566926999588) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 270365) (lf 7600977379558972555294) (lf 270365) (lf 270365)) (node (lf 8412670170696942895236) (lf 141303082745892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6241755165) (lf 135254024044626) (lf 6241755165) (lf 6241755165)) (node (lf 2105599) (lf 8707809056576439468082) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13221666949) (lf 3326259) (lf 13221666949) (lf 13221666949)) (node (lf 16174686381) (lf 9298140896832749518900) (lf 16174686381) (lf 16174686381)) (node (lf 52232104534087) (lf 1157562559697469558) (lf 52232104534087) (lf 52232104534087)) (node (lf 16846266603) (lf 7748398204264028389396) (lf 16846266603) (lf 16846266603))) (node (node (lf 927837191354310794) (lf 3441009) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639145) (lf 9372063014101892137072) (lf 12416639145) (lf 12416639145)) (node (lf 64327135043605) (lf 7453376393276635529224) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 9076689879462610255894) (lf 2007157) (lf 2007157))) (node (node (lf 84122774184073) (lf 9371765723749927010320) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819226783) (lf 17249026170) (lf 12819226783) (lf 12819226783)) (node (lf 8120901719) (lf 852004) (lf 8120901719) (lf 8120901719)) (node (lf 1702429936701104218) (lf 7748515309948968140842) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1384489) (lf 8043618178033072422952) (lf 1384489) (lf 1384489)) (node (lf 117661570228418) (lf 1107978977626996778) (lf 117661570228418) (lf 117661570228418)) (node (lf 6376087583) (lf 6272568603073497448462) (lf 6376087583) (lf 6376087583)) (node (lf 3449251) (lf 909834883848290372) (lf 3449251) (lf 3449251)))) (node (node (node (lf 84122371432581) (lf 3260741) (lf 84122371432581) (lf 84122371432581)) (node (lf 133053390700723) (lf 9372026953419035902006) (lf 133053390700723) (lf 133053390700723)) (node (lf 122609439662223) (lf 639585916293333000) (lf 122609439662223) (lf 122609439662223)) (node (lf 1639378441399271468) (lf 7453376399873705295892) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 10182981059645284720644) (lf 3539321) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685107379) (lf 1157532865501102088) (lf 12685107379) (lf 12685107379)) (node (lf 121510330671253) (lf 9076861008551869251592) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618382004) (lf 9224470997635414523926) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14698373279) (lf 7822194189957278826520) (lf 14698373279) (lf 14698373279)) (node (lf 1548449) (lf 1157554856136638478) (lf 1548449) (lf 1548449)) (node (lf 14564270233) (lf 108863597101106) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792886373586534460) (lf 9076707904856236048426) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 96218878664843) (lf 7379508371979579588652) (lf 96218878664843) (lf 96218878664843)) (node (lf 119310502125705) (lf 1062957271447273505) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114587295) (lf 8707628892800135020558) (lf 17114587295) (lf 17114587295)) (node (lf 3490065) (lf 909835983359918150) (lf 3490065) (lf 3490065)))) (node (node (node (lf 5033287691) (lf 3391821) (lf 5033287691) (lf 5033287691)) (node (lf 846777897163571348) (lf 9372062984415078187066) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14027448521) (lf 7231799291609604079624) (lf 14027448521) (lf 14027448521)) (node (lf 17114734827) (lf 1107966880113295380) (lf 17114734827) (lf 17114734827))) (node (node (lf 1237015) (lf 3506559) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 17248190484) (lf 4094124061) (lf 4094124061)) (node (lf 65426781003847) (lf 137448483930126) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775538359) (lf 891820483057057828) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 121508719730837) (lf 8043492070646436053020) (lf 121508719730837) (lf 121508719730837)) (node (lf 11953868503918762827780) (lf 1062938032678469652) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16846135515) (lf 111063962566726) (lf 16846135515) (lf 16846135515)) (node (lf 14093889002893577470046) (lf 7453367409167124955186) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 129754989961386) (lf 7896107278036934131756) (lf 129754989961386) (lf 129754989961386)) (node (lf 120410416455883) (lf 1157559257941311558) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105565) (lf 9076689875064563744782) (lf 2105565) (lf 2105565)) (node (lf 3440925) (lf 8707809069770579001418) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1108019656671527016) (lf 1597573)) (node (lf 3288703017) (lf 7896161322331974303790) (lf 3288703017) (lf 3288703017)) (node (lf 121509793849541) (lf 1157559258746617938) (lf 121509793849541) (lf 121509793849541)) (node (lf 860231) (lf 9076473705580984451092) (lf 860231) (lf 860231))) (node (node (lf 96216999387275) (lf 3440993) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653869361651925142) (lf 9372026969911710318676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1089990970954113218) (lf 9224137723566407106568) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175177905) (lf 7453286328980669349910) (lf 16175177905) (lf 16175177905))) (node (node (lf 117658348617879) (lf 9371648630159615164432) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228309023) (lf 2105448) (lf 4228309023) (lf 4228309023)) (node (lf 135804653068487) (lf 115458787917846) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955257345633878072) (lf 135247849914404) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319069) (lf 9150666011339979096094) (lf 1319069) (lf 1319069)) (node (lf 5302198343) (lf 1157522972178006058) (lf 5302198343) (lf 5302198343)) (node (lf 16980353243) (lf 16509747304) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 1062947375842918450) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 9372062981116543303732) (lf 1466419) (lf 1466419)) (node (lf 12322848423588720623686) (lf 9127100424) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1925323) (lf 9076563777573532024852) (lf 1925323) (lf 1925323))) (node (node (lf 10035389090458612408334) (lf 3539313) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416622745) (lf 141301337702433) (lf 12416622745) (lf 12416622745)) (node (lf 119311307530437) (lf 9076689871766028861448) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329169461) (lf 9076707893861119770646) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119307280490633) (lf 9372062961325334003728) (lf 119307280490633) (lf 119307280490633)) (node (lf 499769) (lf 765700456868823054) (lf 499769) (lf 499769)) (node (lf 5973385241) (lf 16778215460) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140443) (lf 9076680883258471776298) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10920940896786848227336) (lf 9371783751342576058408) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 40136939708425) (lf 909824992068845618) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523604047) (lf 8707538820807587446798) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 8707809066472044118084) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261111941) (lf 3342663) (lf 110512261111941) (lf 110512261111941)) (node (lf 64324987412517) (lf 8855337977568157040698) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 7748272096877392019464) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 9076689878363098628116) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108525703317) (lf 3277179) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911276715) (lf 909815644542287880) (lf 105015911276715) (lf 105015911276715)) (node (lf 8117540287063797563540) (lf 82472901722126) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 909820588183601188) (lf 2023543) (lf 2023543))) (node (node (lf 119859250970780) (lf 8043681219631762702360) (lf 119859250970780) (lf 119859250970780)) (node (lf 2105529) (lf 88520618442772) (lf 2105529) (lf 2105529)) (node (lf 51133398278219) (lf 129754318340146) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180253) (lf 9076743933653255077930) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1053937981860438154) (lf 7896017206044386557996) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7969930299079227113608) (lf 1107993271278157892) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1056863) (lf 7231925395697705566222) (lf 1056863) (lf 1056863)) (node (lf 3293461) (lf 945864780378947654) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13624270987) (lf 3162451) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675319574676) (lf 9298140907827865796680) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16174948557) (lf 9224047651573859532808) (lf 16174948557) (lf 16174948557)) (node (lf 17114685647) (lf 9224434967738883866644) (lf 17114685647) (lf 17114685647))) (node (node (lf 30238247673863) (lf 900827139401121836) (lf 30238247673863) (lf 30238247673863)) (node (lf 8389107741) (lf 2105380) (lf 8389107741) (lf 8389107741)) (node (lf 65427317907479) (lf 97866467393556) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204310421719) (lf 1098986069003108388) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 52228882882575) (lf 7896134290838605381660) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111747322053) (lf 1157560354097512468) (lf 117111747322053) (lf 117111747322053)) (node (lf 138003407855819) (lf 134153707094086) (lf 138003407855819) (lf 138003407855819)) (node (lf 14093889002893308837950) (lf 7453376416366379712562) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1360121175547961358) (lf 7896125292435443646508) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 129207314800843) (lf 945866983227408458) (lf 129207314800843) (lf 129207314800843)) (node (lf 1777825) (lf 9076743918260092289038) (lf 1777825) (lf 1777825)) (node (lf 3359007) (lf 1098989367538286666) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1409359877) (lf 3359023) (lf 9224471044914414518380) (lf 1409359877)) (node (lf 7583703081) (lf 9371765743541136310324) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898132676) (lf 141303082745960) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121032777) (lf 891794094777729044) (lf 8121032777) (lf 8121032777))) (node (node (lf 113811198713999) (lf 3539297) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655833) (lf 9372081014206750490710) (lf 3825655833) (lf 3825655833)) (node (lf 51132995624981) (lf 801715507442368520) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 9224173760060007530518) (lf 16443662547) (lf 16443662547))) (node (node (lf 13745439023113) (lf 6641602564839673528336) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341855) (lf 17248911468) (lf 8523341855) (lf 8523341855)) (node (lf 8191327264458147414166) (lf 135249997512726) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812229816) (lf 7305712387385840779306) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1315075283132653572) (lf 6641602578033813061672) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 47834057990151) (lf 909820594022334506) (lf 47834057990151) (lf 47834057990151)) (node (lf 14832803997) (lf 137454792163436) (lf 14832803997) (lf 14832803997)) (node (lf 3252619) (lf 7453376426261984362564) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 168229171789875) (lf 9371846809433940754486) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448519) (lf 108860778528776) (lf 14027448519) (lf 14027448519)) (node (lf 15772246187) (lf 7748434233061047418900) (lf 15772246187) (lf 15772246187))) (node (node (lf 936845490254913678) (lf 3342709) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 16711622809) (lf 9127862280) (lf 16711622809) (lf 16711622809)) (node (lf 134705007206611) (lf 9002920909869565952008) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 9224317875248083648534) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7969822190145161560200) (lf 7526983234382605828120) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 96718788214909369626001440) (lf 909815644944941070) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14564384981) (lf 111062083518506) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034555501134010) (lf 891806191687614506) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1400875) (lf 9150666016837537234984) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 141299190399026) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 14967070927) (lf 909805195020763150) (lf 14967070927) (lf 14967070927)) (node (lf 3326217) (lf 1062957271447568452) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110512261243017) (lf 3457353) (lf 110512261243017) (lf 110512261243017)) (node (lf 93091568025198314593222676) (lf 7896161328929044070458) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436465169) (lf 9076437670186895654920) (lf 5436465169) (lf 5436465169)) (node (lf 130307497500845) (lf 8707773011286746021908) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626117) (lf 3416479) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824107) (lf 141296371826696) (lf 12550824107) (lf 12550824107)) (node (lf 9003002018649834291348) (lf 107761669537806) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147479) (lf 1098971775351734308) (lf 8121147479) (lf 8121147479))) (node (node (lf 51131384569877) (lf 8043744270026546003992) (lf 51131384569877) (lf 51131384569877)) (node (lf 9445588753034933305504) (lf 1157522970701611028) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 67626072694859) (lf 108864805060676) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664395965) (lf 1125993373519118378) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 26941055131685) (lf 9297969755648862617644) (lf 26941055131685) (lf 26941055131685)) (node (lf 972891882211803272) (lf 909835987185123398) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 106390194915959185433296928) (lf 8707664921597154050062) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293463) (lf 1062958370959196230) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1171471) (lf 3293523) (lf 1171471) (lf 1171471)) (node (lf 11437512784544570728470) (lf 9372081006510169096264) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 16174948497) (lf 891787497707962376) (lf 16174948497) (lf 16174948497)) (node (lf 139654084772046) (lf 909809593067274262) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 47830836371463) (lf 954870335063883822) (lf 47830836371463) (lf 47830836371463)) (node (lf 16980091067) (lf 13154656324) (lf 16980091067) (lf 16980091067)) (node (lf 119311441748167) (lf 115458653700116) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050661371822262) (lf 108858631045156) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10551960982613844549646) (lf 9372080982320913285148) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 117111478853765) (lf 1157562553255018518) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224371956933029675210) (lf 13556842570) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114816703) (lf 9002902918560800620594) (lf 17114816703) (lf 17114816703))) (node (node (lf 1450159) (lf 9371864818334892130348) (lf 1450159) (lf 1450159)) (node (lf 8634004080183119200394) (lf 1098989370558283850) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925349) (lf 1125977980356329486) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 9224434997425697816650) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 4630683653) (lf 3195187) (lf 4630683653) (lf 4630683653)) (node (lf 11879702673) (lf 9371864822732938641460) (lf 11879702673) (lf 11879702673)) (node (lf 1062970472097464516) (lf 141304022384744) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129453998121) (lf 6567806583544469602324) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113811198828687) (lf 3342701) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825541145) (lf 9298276025712291807322) (lf 3825541145) (lf 3825541145)) (node (lf 64327403610181) (lf 882780300735184904) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 9224254824853300346902) (lf 16577880243) (lf 16577880243))) (node (node (lf 48932092846101) (lf 8043555114444149587984) (lf 48932092846101) (lf 48932092846101)) (node (lf 17114325179) (lf 17248977012) (lf 17114325179) (lf 17114325179)) (node (lf 9076798001593970114710) (lf 13153894436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827377979483) (lf 9076599818465178959914) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12215238824) (lf 8855211866882985787432) (lf 12215238824) (lf 12215238824)) (node (lf 118211393167559) (lf 93465468026913) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826911) (lf 666610812592488462) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 9002902928456405270596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926082057) (lf 3522881) (lf 40134926082057) (lf 40134926082057)) (node (lf 133603213631667) (lf 9371909859828724056118) (lf 133603213631667) (lf 133603213631667)) (node (lf 14966972619) (lf 129751499767816) (lf 14966972619) (lf 14966972619)) (node (lf 62129722466349) (lf 882786897804951572) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 29139004497941) (lf 3424633) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924949035) (lf 666607520298729480) (lf 67623924949035) (lf 67623924949035)) (node (lf 134704470319253) (lf 9076743914961557405704) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664330421) (lf 1125982378402840598) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14698127499) (lf 8043492068447412797464) (lf 14698127499) (lf 14698127499)) (node (lf 1564833) (lf 78072305164302) (lf 1564833) (lf 1564833)) (node (lf 14564368585) (lf 134151828045866) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 7748542331546732412970) (lf 2072701) (lf 2072701))) (node (node (lf 1342097980676988938) (lf 6641611587432091074604) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 114912455614661) (lf 891820489163980868) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114587351) (lf 7305676343195658960910) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 9224434994127162933316) (lf 3375377) (lf 3375377)))) (node (node (node (lf 900812294652502148) (lf 3244363) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 134702859460787) (lf 9150666026733141884986) (lf 134702859460787) (lf 134702859460787)) (node (lf 7583965257) (lf 8707529810309797806088) (lf 7583965257) (lf 7583965257)) (node (lf 8855504637150434525356) (lf 9076743921558627172372) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954848893111279748) (lf 3383707) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 9224227824150620029098) (lf 10805690382) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 48934106587159) (lf 9530310670) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826975031351) (lf 945853783786012708) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164998020239958036) (lf 9372026936926361485336) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1728707) (lf 945844442366623764) (lf 1728707) (lf 1728707)) (node (lf 12765696388745191374922) (lf 129755526299716) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9445872513899808129212) (lf 9076897056040585953322) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103365905588394) (lf 7527109346167288709164) (lf 103365905588394) (lf 103365905588394)) (node (lf 12175256455500821782538) (lf 141300532576326) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2105567) (lf 882783599270068238) (lf 2105567) (lf 2105567)) (node (lf 3490073) (lf 9076897071433748742214) (lf 3490073) (lf 3490073)))) (node (node (node (lf 25840603766799) (lf 3473749) (lf 25840603766799) (lf 25840603766799)) (node (lf 16577405111) (lf 9298140910026889052236) (lf 16577405111) (lf 16577405111)) (node (lf 185823237144659) (lf 1107960283042971656) (lf 185823237144659) (lf 185823237144659)) (node (lf 139653681889454) (lf 7231889371298733047830) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 10256777031044749778950) (lf 1144050657881211000) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12684992669) (lf 17248600134) (lf 12684992669) (lf 12684992669)) (node (lf 119311441649815) (lf 135249863294996) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 1126008766681628708) (lf 2039929) (lf 2039929))) (node (node (lf 14966579343) (lf 7600833264370896437278) (lf 14966579343) (lf 14966579343)) (node (lf 125908377182341) (lf 115459526115364) (lf 125908377182341) (lf 125908377182341)) (node (lf 6241869853) (lf 137452510462026) (lf 6241869853) (lf 6241869853)) (node (lf 1056895) (lf 909824988243640370) (lf 1056895) (lf 1056895))) (node (node (lf 11745452175) (lf 9298122878036193493036) (lf 11745452175) (lf 11745452175)) (node (lf 44535388921925) (lf 1157562556744679498) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925315) (lf 9224470993237368012814) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 1108000964973756498) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3457321) (lf 9224471030620763357266) (lf 90119)) (node (lf 3288719401) (lf 9298276000423524368428) (lf 3288719401) (lf 3288719401)) (node (lf 12249124504285802504260) (lf 1157554860700041298) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16443547845) (lf 7305586274501646270484) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863667727) (lf 3318163) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292311) (lf 9372026966613175435342) (lf 12819292311) (lf 12819292311)) (node (lf 981902380739748034) (lf 765686710423339016) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 13577380161131920359472) (lf 9224137731262988501014) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 118209782161559) (lf 8043465042451602014224) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341791) (lf 852001) (lf 4228341791) (lf 4228341791)) (node (lf 135804116164807) (lf 107762206408726) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943288) (lf 115455700910116) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270361) (lf 7896125284738862252062) (lf 270361) (lf 270361)) (node (lf 8412670172895966150788) (lf 141303753916452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389369885) (lf 137453047332946) (lf 8389369885) (lf 8389369885)) (node (lf 2105597) (lf 9002956961756329164850) (lf 2105597) (lf 2105597)))) (node (node (node (lf 107762072748165) (lf 3424565) (lf 107762072748165) (lf 107762072748165)) (node (lf 11879653521) (lf 9371927873127721943092) (lf 11879653521) (lf 11879653521)) (node (lf 43435743043599) (lf 78074452492296) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726091) (lf 765693307493105684) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 9372081028500401651824) (lf 12416639129) (lf 12416639129)) (node (lf 102762089264516544363790356) (lf 7748524298456525225992) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867093) (lf 9224263832052555104278) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 101715094462613) (lf 9371846788543219826704) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325167) (lf 725160913396727822) (lf 17114325167) (lf 17114325167)) (node (lf 5973401625) (lf 15838576676) (lf 5973401625) (lf 5973401625)) (node (lf 1702429936701104186) (lf 882798992432857130) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 57727649128485) (lf 8855274917277769089064) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 1157560355573907498) (lf 1646665) (lf 1646665)) (node (lf 6376054863) (lf 6567716508253387145230) (lf 6376054863) (lf 6376054863)) (node (lf 3482023) (lf 8707773037675025088580) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92918464454789) (lf 3293509) (lf 92918464454789) (lf 92918464454789)) (node (lf 1482805) (lf 9372062982216054931510) (lf 1482805) (lf 1482805)) (node (lf 13893165199) (lf 6272532570977943535624) (lf 13893165199) (lf 13893165199)) (node (lf 130307900154029) (lf 891794097059708948) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10182981059645553156100) (lf 3187075) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 138001394393267) (lf 891801246032773128) (lf 138001394393267) (lf 138001394393267)) (node (lf 134705007206549) (lf 9224434961141814099976) (lf 134705007206549) (lf 134705007206549)) (node (lf 9150688575524852891828) (lf 9224480004834669281302) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14698373259) (lf 7527055291976643887128) (lf 14698373259) (lf 14698373259)) (node (lf 2105533) (lf 1157559254183215118) (lf 2105533) (lf 2105533)) (node (lf 16711884953) (lf 111062620389426) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245805) (lf 945849387216158762) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 102816082649227) (lf 7527082324569524437036) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912455598217) (lf 1062957272856887364) (lf 114912455598217) (lf 114912455598217)) (node (lf 778333) (lf 9002776797980024717326) (lf 778333) (lf 778333)) (node (lf 3522833) (lf 8707773038774536716358) (lf 3522833) (lf 3522833)))) (node (node (node (lf 5033517067) (lf 3457357) (lf 5033517067) (lf 5033517067)) (node (lf 1098981675520925874) (lf 9371864833728054919240) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16174948559) (lf 7748308125674411048968) (lf 16174948559) (lf 16174948559)) (node (lf 17114734799) (lf 1125981278891212820) (lf 17114734799) (lf 17114734799))) (node (node (lf 17044108140551) (lf 3539327) (lf 17044108140551) (lf 17044108140551)) (node (lf 8389107771) (lf 10805755926) (lf 8389107771) (lf 8389107771)) (node (lf 47834326425623) (lf 82473304375316) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204444672215) (lf 909834881834975268) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 990895282853224596) (lf 6641602571436743295004) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1459208065542299652) (lf 1098966829697499156) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 138003676356819) (lf 115462009143366) (lf 138003676356819) (lf 138003676356819)) (node (lf 14093889002893577470014) (lf 7748515314347014651954) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 129754989985965) (lf 8043681230626878980140) (lf 129754989985965) (lf 129754989985965)) (node (lf 113813212455051) (lf 1107994370789785670) (lf 113813212455051) (lf 113813212455051)) (node (lf 1810593) (lf 909805197034340366) (lf 1810593) (lf 1810593)) (node (lf 3473693) (lf 9002956974950468698186) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597579) (lf 3260715) (lf 1126034055449444456) (lf 1597579)) (node (lf 3288702993) (lf 9150666020136072118318) (lf 3288702993) (lf 3288702993)) (node (lf 130305886871749) (lf 1108000967859552338) (lf 130305886871749) (lf 130305886871749)) (node (lf 974919) (lf 9224047658170929299476) (lf 974919) (lf 974919))) (node (node (lf 113809185431691) (lf 3473761) (lf 113809185431691) (lf 113809185431691)) (node (lf 1515577) (lf 9372081013107238862932) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 7231925392399170682888) (lf 1744981) (lf 1744981)) (node (lf 1153054011597390000) (lf 7748434234160559046678) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 117659959230615) (lf 7600770206279531741200) (lf 117659959230615) (lf 117659959230615)) (node (lf 8523341879) (lf 15838576673) (lf 8523341879) (lf 8523341879)) (node (lf 122609976533143) (lf 10067181590) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775554777) (lf 137447141605412) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1319065) (lf 9372026940224896368670) (lf 1319065) (lf 1319065)) (node (lf 5839069255) (lf 891806189405683745) (lf 5839069255) (lf 5839069255)) (node (lf 14832853149) (lf 16778215528) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 1098976173398753330) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3473723) (lf 1543626759) (lf 1543626759)) (node (lf 32439284441139) (lf 9372080995515052818484) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300615) (lf 93467615510536) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925291) (lf 9224137730163476873236) (lf 1925291) (lf 1925291))) (node (node (lf 82209907429036952849072136) (lf 3178869) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 17247830049) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771155) (lf 9224263824355973709832) (lf 134704738771155) (lf 134704738771155)) (node (lf 1675407239156768852) (lf 9224281846451064619030) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 6789122479188201341064) (lf 9372080975723843518480) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 466993) (lf 801729253887852558) (lf 466993) (lf 466993)) (node (lf 8120901705) (lf 97867943788586) (lf 8120901705) (lf 8120901705)) (node (lf 139105067032763) (lf 9224254835848416624682) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 11879653513) (lf 9371846801737359360040) (lf 11879653513) (lf 11879653513)) (node (lf 57729259986953) (lf 1157536166854606898) (lf 57729259986953) (lf 57729259986953)) (node (lf 6375989279) (lf 9002686725987477143566) (lf 6375989279) (lf 6375989279)) (node (lf 3178761) (lf 9002956971651933814852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001391241) (lf 3375433) (lf 92919001391241) (lf 92919001391241)) (node (lf 64324987412501) (lf 9150485882748046737466) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465229) (lf 639585920856735752) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091597) (lf 9224263830953043476500) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516071190661) (lf 3309947) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819325107) (lf 909801900177178632) (lf 12819325107) (lf 12819325107)) (node (lf 9003002018649834406036) (lf 9529753614) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523817079) (lf 945849385739436068) (lf 8523817079) (lf 8523817079))) (node (node (lf 119859250954378) (lf 9371846792941266337816) (lf 119859250954378) (lf 119859250954378)) (node (lf 1450145) (lf 141297176576020) (lf 1450145) (lf 1450145)) (node (lf 52232909905995) (lf 134152364916786) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067180221) (lf 1062942977796407338) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1053944578930204810) (lf 8043591158634331406380) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 936859236700815496) (lf 1157560357318737988) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 761945) (lf 7453286324582622838798) (lf 761945) (lf 761945)) (node (lf 3162391) (lf 8707809067571555745862) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1400971) (lf 3195219) (lf 1400971) (lf 1400971)) (node (lf 1098981675520925844) (lf 9371927884122838220872) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027432081) (lf 765686706262540296) (lf 14027432081) (lf 14027432081)) (node (lf 17114685615) (lf 9076897043945958047764) (lf 17114685615) (lf 17114685615))) (node (node (lf 47830433718279) (lf 954870334929666092) (lf 47830433718279) (lf 47830433718279)) (node (lf 12685107381) (lf 11409825834) (lf 12685107381) (lf 12685107381)) (node (lf 65426780905495) (lf 107762072190996) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 1107993268392067108) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10551816850933027094542) (lf 8043744272225569259548) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 125907840344261) (lf 141297311350806) (lf 125907840344261) (lf 125907840344261)) (node (lf 14698569931) (lf 135253218738246) (lf 14698569931) (lf 14698569931)) (node (lf 17114816759) (lf 7748524321546269409330) (lf 17114816759) (lf 17114816759))) (node (node (lf 1360121175480811534) (lf 8043699245025388494892) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 120410416439435) (lf 1157540566511796298) (lf 120410416439435) (lf 120410416439435)) (node (lf 2105553) (lf 1062927584633618446) (lf 2105553) (lf 2105553)) (node (lf 3408159) (lf 1107996566927245386) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 2483101701) (lf 3457327) (lf 9224480052113669275756) (lf 2483101701)) (node (lf 7583703057) (lf 8855337974269622157364) (lf 7583703057) (lf 7583703057)) (node (lf 990906280989769924) (lf 141303619682408) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7047028777) (lf 945837291111481364) (lf 7047028777) (lf 7047028777))) (node (node (lf 96217938911371) (lf 3309929) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120639543) (lf 9150666044325327929434) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158341) (lf 8707664918298619166728) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 882787997316579350) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759301653) (lf 6862963493724590800912) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819325111) (lf 16375513121) (lf 12819325111) (lf 12819325111)) (node (lf 9076798002144061571222) (lf 137449020801046) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315055288) (lf 7453286339975785627690) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1315079681179164676) (lf 7379472340983537303592) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 5302181895) (lf 1157536166317735978) (lf 5302181895) (lf 5302181895)) (node (lf 16980353229) (lf 135256305746036) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 7748524331441874059332) (lf 3260675) (lf 3260675)))) (node (node (node (lf 22541666230281) (lf 3440961) (lf 22541666230281) (lf 22541666230281)) (node (lf 168229171806259) (lf 9371864823832450269238) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448463) (lf 111059801817096) (lf 14027448463) (lf 14027448463)) (node (lf 1941613) (lf 801722104512135188) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850312) (lf 3252619) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1531963) (lf 17248092168) (lf 1531963) (lf 1531963)) (node (lf 121510330785941) (lf 9076707886164538376200) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028053) (lf 1062931982680129558) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12550660253) (lf 7600770210677578252312) (lf 12550660253) (lf 12550660253)) (node (lf 1564861) (lf 1157536164438687758) (lf 1564861) (lf 1564861)) (node (lf 14564384969) (lf 115460130095146) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034554964132026) (lf 9002902914162754109482) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 32438747504683) (lf 9298239969427482083368) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135164195684672269221896) (lf 1157554858552557618) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114587355) (lf 78072305188878) (lf 17114587355) (lf 17114587355)) (node (lf 3211535) (lf 1098986069003403332) (lf 3211535) (lf 3211535)))) (node (node (node (lf 756688309946753156) (lf 3490121) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 101716973740181) (lf 8855419042361449857082) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448841) (lf 9224011622776840503304) (lf 5436448841) (lf 5436448841)) (node (lf 139104127393965) (lf 9002920916466635718676) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525670533) (lf 3441021) (lf 117108525670533) (lf 117108525670533)) (node (lf 138001260109995) (lf 1157554855733985288) (lf 138001260109995) (lf 138001260109995)) (node (lf 1761367) (lf 108861181181966) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 1107978974740693028) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1279055281669775380) (lf 8855419023669752184856) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 1614019) (lf 891801246838079508) (lf 1614019) (lf 1614019)) (node (lf 12765570287955625001034) (lf 111063828348996) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 9445872513900345131228) (lf 9003074050948594499626) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 33538124898341) (lf 9371756731943835041836) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 945864784204152902) (lf 1663051) (lf 1663051)) (node (lf 1827037) (lf 9002812826777043746830) (lf 1827037) (lf 1827037)) (node (lf 3408153) (lf 1098987168515031110) (lf 3408153) (lf 3408153)))) (node (node (node (lf 17043571204107) (lf 3342675) (lf 17043571204107) (lf 17043571204107)) (node (lf 12416639155) (lf 9371900864724097204300) (lf 12416639155) (lf 12416639155)) (node (lf 1728595) (lf 909801896485879816) (lf 1728595) (lf 1728595)) (node (lf 139654084772014) (lf 82470351699990) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 47832447049751) (lf 1144021519950659638) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 13154394180) (lf 12685058221) (lf 12685058221)) (node (lf 135804250415315) (lf 9932963860) (lf 135804250415315) (lf 135804250415315)) (node (lf 1117028513516011702) (lf 1062958370958917668) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 86441664369572614550765582) (lf 6420241643651337650206) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125907571875973) (lf 141298653020196) (lf 125907571875973) (lf 125907571875973)) (node (lf 1810525) (lf 129755928952906) (lf 1810525) (lf 1810525)) (node (lf 17114783935) (lf 9076689894855773044786) (lf 17114783935) (lf 17114783935))) (node (node (lf 12819226795) (lf 7896134299634698403884) (lf 12819226795) (lf 12819226795)) (node (lf 8634058123378647646346) (lf 1157559258209747018) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1990885) (lf 9003074035555431710734) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 9076897073632771997770) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 4630814725) (lf 3227955) (lf 4630814725) (lf 4630814725)) (node (lf 16174686383) (lf 8855392017465150701620) (lf 16174686383) (lf 16174686383)) (node (lf 1062970472298815684) (lf 1157560360003092588) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 66527500509225) (lf 7231889370199221420052) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 783713206245908618) (lf 3285391) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639529) (lf 9372063002007264231514) (lf 8120639529) (lf 8120639529)) (node (lf 48933972254741) (lf 8707745983091911983112) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315731) (lf 7453376400973216923670) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054252200188107210772) (lf 8855211853688846254096) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292335) (lf 16510099574) (lf 12819292335) (lf 12819292335)) (node (lf 1777753) (lf 13288128548) (lf 1777753) (lf 1777753)) (node (lf 69827377979451) (lf 9224173771055123808298) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1425576) (lf 7379508369780556333096) (lf 1425576) (lf 1425576)) (node (lf 963883583378350274) (lf 141298653528106) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6376087639) (lf 6567707501054132387854) (lf 6376087639) (lf 6376087639)) (node (lf 3326211) (lf 9076689904751377694788) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102266796671155) (lf 9150566945342316298294) (lf 102266796671155) (lf 102266796671155)) (node (lf 122609439694991) (lf 134149546344456) (lf 122609439694991) (lf 122609439694991)) (node (lf 68726792233005) (lf 9002893894868871446548) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 11584834534455804051498) (lf 1157506477221642248) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 134704738771141) (lf 1107960283043528712) (lf 134704738771141) (lf 134704738771141)) (node (lf 134705544077493) (lf 9076861016248450646038) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14698373277) (lf 8043537104443686584344) (lf 14698373277) (lf 14698373277)) (node (lf 2105535) (lf 88520216346638) (lf 2105535) (lf 2105535)) (node (lf 16711885013) (lf 135251339690026) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084845) (lf 909820590197129258) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1342104577746755594) (lf 7600842279266732589100) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 119310502125765) (lf 1157533969039278148) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967038111) (lf 7453250295785603809294) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 9076897070334237114436) (lf 3408145) (lf 3408145)))) (node (node (node (lf 900812294652559497) (lf 3260747) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134702322573461) (lf 9298239979323086733370) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436416017) (lf 9224038644374604775432) (lf 5436416017) (lf 5436416017)) (node (lf 9298240007368015970476) (lf 9224317874148572020756) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087519273109) (lf 3408255) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1548349) (lf 17248141326) (lf 1548349) (lf 1548349)) (node (lf 52232641470535) (lf 129751902421006) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986667575) (lf 97863514603556) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684861589) (lf 9372062965723380514840) (lf 12684861589) (lf 12684861589)) (node (lf 1613893) (lf 1157540562887917588) (lf 1613893) (lf 1613893)) (node (lf 121510733439179) (lf 134153572876356) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872510601273245884) (lf 9224471008630530801706) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1062952877965025450) (lf 8043618180232095678508) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1486230763086635018) (lf 1062958370958917665) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1826977) (lf 9076680867865308987406) (lf 1826977) (lf 1826977)) (node (lf 3522841) (lf 9224471024023693590598) (lf 3522841) (lf 3522841)))) (node (node (node (lf 43432789811215) (lf 3359063) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669463) (lf 9150666036628746534988) (lf 135802102669463) (lf 135802102669463)) (node (lf 185823505580115) (lf 6567806576947399835656) (lf 185823505580115) (lf 185823505580115)) (node (lf 1974385) (lf 7305676347593705472022) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044238889312262) (lf 1144052856904466556) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16980091053) (lf 13557309514) (lf 16980091053) (lf 16980091053)) (node (lf 135804250415255) (lf 137448886583316) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440393833) (lf 945866977925742628) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8191210140627843072142) (lf 7895990176750040891422) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172896167502018) (lf 10805379108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6241820749) (lf 14093713490) (lf 6241820749) (lf 6241820749)) (node (lf 1056893) (lf 8707773027779420438578) (lf 1056893) (lf 1056893))) (node (node (lf 12819226767) (lf 9371909854331165917228) (lf 12819226767) (lf 12819226767)) (node (lf 51132458688581) (lf 115459526295634) (lf 51132458688581) (lf 51132458688581)) (node (lf 1990851) (lf 9224480000436622770190) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 1126015363751673938) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 141837671120900) (lf 3162411) (lf 1108015258624950376) (lf 141837671120900)) (node (lf 3288719377) (lf 9372062976718496792620) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082885) (lf 1098993765584617505) (lf 114912724082885) (lf 114912724082885)) (node (lf 134156258156740) (lf 7748308132271480815636) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 81605370723237347941498886) (lf 3375457) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16577454263) (lf 9372062995410194464846) (lf 16577454263) (lf 16577454263)) (node (lf 1089988771796639938) (lf 9002776794681489833992) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 111225898279994892218925104) (lf 7231925400095752077334) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118209782210711) (lf 9371630615761105649680) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341883) (lf 1319016) (lf 8523341883) (lf 8523341883)) (node (lf 118211661586583) (lf 108861718052886) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950812216) (lf 1098993765584617508) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270353) (lf 7896134291938117009438) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 141304022384676) (lf 1630279) (lf 1630279)) (node (lf 14832853205) (lf 15838576744) (lf 14832853205) (lf 14832853205)) (node (lf 2105593) (lf 9076743938051301589042) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1006706695) (lf 1006706695)) (node (lf 16174686377) (lf 9150666023434607001652) (lf 16174686377) (lf 16174686377)) (node (lf 52232104534031) (lf 81372987424776) (lf 52232104534031) (lf 52232104534031)) (node (lf 15906726059) (lf 8707628896098669903892) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854089) (lf 3482023) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622839) (lf 9372081032898448162936) (lf 16711622839) (lf 16711622839)) (node (lf 102762974726248130400632852) (lf 891787499989942280) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867061) (lf 7748542320551616135190) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 119307280507017) (lf 7896134284241535614992) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325151) (lf 725162012908371982) (lf 17114325151) (lf 17114325151)) (node (lf 5973385289) (lf 16375513124) (lf 5973385289) (lf 5973385289)) (node (lf 1702428837122097210) (lf 8707746001783609655338) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 57728185999397) (lf 9150422822457658785832) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 1157562554597195818) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523604055) (lf 7231799294908138962958) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 9076707919149887209540) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001325701) (lf 3342661) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339638579237) (lf 9372080996614564446262) (lf 31339638579237) (lf 31339638579237)) (node (lf 14966972559) (lf 6567680476157833232392) (lf 14966972559) (lf 14966972559)) (node (lf 139104396091621) (lf 8707754996888236507156) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86321931657349) (lf 3219847) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685107371) (lf 1157533965012746248) (lf 12685107371) (lf 12685107371)) (node (lf 134704470204565) (lf 9076897037348888281096) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298262528114529304756) (lf 882798990016725028) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 102265185861770) (lf 8043564126041450856472) (lf 102265185861770) (lf 102265185861770)) (node (lf 1515697) (lf 1107974028549603342) (lf 1515697) (lf 1515697)) (node (lf 9150562459341049888920) (lf 115460666966066) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067245789) (lf 8707809052178392956970) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 837765199746654346) (lf 7600869300864496861228) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119310502109321) (lf 1157554859760517188) (lf 119310502109321) (lf 119310502109321)) (node (lf 778329) (lf 9076563774274997141518) (lf 778329) (lf 778329)) (node (lf 3178773) (lf 9076707920249398837318) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1171595) (lf 3539277) (lf 1171595) (lf 1171595)) (node (lf 9002857885867424759956) (lf 9371900862525073948744) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027448465) (lf 675614717875765256) (lf 14027448465) (lf 14027448465)) (node (lf 17114734767) (lf 9003074038853966594068) (lf 17114734767) (lf 17114734767))) (node (node (lf 30238650343447) (lf 878296495001272336) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107765) (lf 17248206870) (lf 8389107765) (lf 8389107765)) (node (lf 65426781003799) (lf 9932406804) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672183) (lf 945863679390810148) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1302559) (lf 9371765730346996776988) (lf 1302559) (lf 1302559)) (node (lf 1459212463588810756) (lf 1157559254585868308) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967070931) (lf 13288407110) (lf 14967070931) (lf 14967070931)) (node (lf 115457138711704186634616894) (lf 882803390479368242) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1433647) (lf 8855337969871575646252) (lf 1433647) (lf 1433647)) (node (lf 129207314784459) (lf 1157560357452955718) (lf 129207314784459) (lf 129207314784459)) (node (lf 1777873) (lf 9076707889463073259534) (lf 1777873) (lf 1777873)) (node (lf 3490077) (lf 9076743951245441122378) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 13020250244) (lf 3309867) (lf 1126035154961088616) (lf 13020250244)) (node (lf 7583703085) (lf 9372026949020989390894) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629963) (lf 1157560358258262098) (lf 130306960629963) (lf 130306960629963)) (node (lf 8121098345) (lf 765693303332306964) (lf 8121098345) (lf 8121098345))) (node (node (lf 96217938927759) (lf 3490145) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655861) (lf 9372026971011221946454) (lf 3825655861) (lf 3825655861)) (node (lf 48933972369477) (lf 7453286321284087955464) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 801723204023762966) (lf 16577896691) (lf 16577896691))) (node (node (lf 117659959279767) (lf 7895918111459421437968) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228243487) (lf 15839010924) (lf 4228243487) (lf 4228243487)) (node (lf 135804116066455) (lf 129752439291926) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284696) (lf 1108015258624950308) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1319057) (lf 9372062969021915398174) (lf 1319057) (lf 1319057)) (node (lf 47833655336967) (lf 891806193365336106) (lf 47833655336967) (lf 47833655336967)) (node (lf 14832804045) (lf 134156257230956) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 1107983372787712050) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 1378133375436881971) (lf 8043618185729653817398) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448523) (lf 97865662087176) (lf 14027448523) (lf 14027448523)) (node (lf 16846250187) (lf 7231925398996240449556) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035389090458612408328) (lf 3277173) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 12416524441) (lf 141303619682337) (lf 12416524441) (lf 12416524441)) (node (lf 119311307530389) (lf 7748542312855034740744) (lf 119311307530389) (lf 119311307530389)) (node (lf 1675405039931916340) (lf 945838392099880982) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7969822190145161576596) (lf 9371648634557661675544) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1056825) (lf 1157532865903755278) (lf 1056825) (lf 1056825)) (node (lf 5973286937) (lf 107763548586026) (lf 5973286937) (lf 5973286937)) (node (lf 140204578857179) (lf 7453376411968333201450) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 12416524425) (lf 9298140890235679752232) (lf 12416524425) (lf 12416524425)) (node (lf 57730333745221) (lf 945853789087875122) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523603999) (lf 9076473702282449567758) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 9076743947946906239044) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110511187435657) (lf 3408201) (lf 110511187435657) (lf 110511187435657)) (node (lf 64325524299813) (lf 9298059835337991585850) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465225) (lf 8707502788712033533960) (lf 5436465225) (lf 5436465225)) (node (lf 132507057627309) (lf 7748542319452104507412) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108257235077) (lf 3342715) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001528610995) (lf 945844441561317384) (lf 138001528610995) (lf 138001528610995)) (node (lf 9002984002601856041108) (lf 93468018163726) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69827109511255) (lf 93465468026916) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 119859250970762) (lf 7896134288639582126104) (lf 119859250970762) (lf 119859250970762)) (node (lf 2105521) (lf 765700457271476244) (lf 2105521) (lf 2105521)) (node (lf 67626341195859) (lf 135251876560946) (lf 67626341195859) (lf 67626341195859)) (node (lf 139105067049149) (lf 1098971775352242218) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1053944579064422538) (lf 8855247897879028072492) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 972888033719779464) (lf 1126007667169984545) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 761937) (lf 7748434229762512535566) (lf 761937) (lf 761937)) (node (lf 3211543) (lf 9002956972751445442630) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1663115) (lf 3227987) (lf 1663115) (lf 1663115)) (node (lf 1499191) (lf 9372026963314640552008) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 801715503818375176) (lf 16174948553) (lf 16174948553)) (node (lf 15772278959) (lf 765694402843934742) (lf 15772278959) (lf 15772278959))) (node (node (lf 47832447000599) (lf 1080971124496269356) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107373) (lf 17248370730) (lf 12685107373) (lf 12685107373)) (node (lf 103367511432038939215151174) (lf 108861583835156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310192311) (lf 909835981346619428) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10551960966121102950414) (lf 9372026939125384740892) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 112713432342661) (lf 1157554856673509398) (lf 112713432342661) (lf 112713432342661)) (node (lf 16846119123) (lf 137452242026566) (lf 16846119123) (lf 16846119123)) (node (lf 140204578889919) (lf 891810589734125618) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 11879702699) (lf 9150503889449974857772) (lf 11879702699) (lf 11879702699)) (node (lf 8634058124478226456770) (lf 141300801011786) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1712289) (lf 1098956382189453326) (lf 1712289) (lf 1712289)) (node (lf 3440927) (lf 1126010965705162826) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 4630585349) (lf 3522863) (lf 9224480056511715786868) (lf 4630585349)) (node (lf 11879702701) (lf 9150485879449511854132) (lf 11879702701) (lf 11879702701)) (node (lf 1062963875027697860) (lf 135250735710312) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 66528037642313) (lf 81370840072212) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113810124955787) (lf 3178861) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639449) (lf 9298239996915272777818) (lf 3825639449) (lf 3825639449)) (node (lf 46734814781461) (lf 7305793433487435923464) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846348531) (lf 8707745990788493377558) (lf 16846348531) (lf 16846348531))) (node (node (lf 48929945346069) (lf 7379472327789397770256) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325103) (lf 16375881844) (lf 12819325103) (lf 12819325103)) (node (lf 9076770979996205891734) (lf 11408850980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058410180837560) (lf 7748434245155675324458) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1315079681447600132) (lf 7822194198753371848744) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 5839052807) (lf 945849391041364010) (lf 5839052807) (lf 5839052807)) (node (lf 14832738461) (lf 137455329034356) (lf 14832738461) (lf 14832738461)) (node (lf 3285391) (lf 891820485338775620) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 3473729) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816619602099) (lf 9371900852629469298742) (lf 102816619602099) (lf 102816619602099)) (node (lf 13893198023) (lf 115457848393736) (lf 13893198023) (lf 13893198023)) (node (lf 68727060930637) (lf 7453367392674450538516) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 936845490254913672) (lf 3375481) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 33539064487979) (lf 725157614459142152) (lf 33539064487979) (lf 33539064487979)) (node (lf 134704470319301) (lf 8707809033486695284744) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641205973) (lf 1098960780235964438) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14698143901) (lf 7822131139562495524888) (lf 14698143901) (lf 14698143901)) (node (lf 1564857) (lf 945844441963970574) (lf 1564857) (lf 1564857)) (node (lf 16711885015) (lf 11409358890) (lf 16711885015) (lf 16711885015)) (node (lf 9298289549712696230074) (lf 9076689890457726533674) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 32438613270539) (lf 9372026945722454507560) (lf 32438613270539) (lf 32438613270539)) (node (lf 99135754527527676485877768) (lf 1157559256599134258) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14967070879) (lf 1107963581577854990) (lf 14967070879) (lf 14967070879)) (node (lf 3244303) (lf 1126007667170279492) (lf 3244303) (lf 3244303)))) (node (node (node (lf 900803498022609028) (lf 3539273) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 134702591025331) (lf 9150566947541339553850) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965261) (lf 666607514057605128) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368016167116) (lf 9076707892761608142868) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136348821) (lf 3506557) (lf 117110136348821) (lf 117110136348821)) (node (lf 16845856947) (lf 1157559253780561928) (lf 16845856947) (lf 16845856947)) (node (lf 48934106587207) (lf 111060204470286) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800663) (lf 882803388063301668) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478164998020239958036) (lf 9371927857734559154200) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1630403) (lf 1157533965818052628) (lf 1630403) (lf 1630403)) (node (lf 12765696389844770185298) (lf 115461874925636) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445872513900345131196) (lf 9076861027243566923818) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 59926403964965) (lf 9371765739143089799212) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033081294923) (lf 1157540566243360838) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827033) (lf 9076599803072016171022) (lf 1827033) (lf 1827033)) (node (lf 3424537) (lf 9003074066341757288518) (lf 3424537) (lf 3424537)))) (node (node (node (lf 25839664226315) (lf 3391829) (lf 25839664226315) (lf 25839664226315)) (node (lf 135802102669491) (lf 8855419052257054507084) (lf 135802102669491) (lf 135802102669491)) (node (lf 50033618231379) (lf 74773770305544) (lf 50033618231379) (lf 50033618231379)) (node (lf 131957100495022) (lf 1107967979624366102) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 47832446984199) (lf 1144031966183538774) (lf 47832446984199) (lf 47832446984199)) (node (lf 12685058205) (lf 17248583748) (lf 12685058205) (lf 12685058205)) (node (lf 119311441748119) (lf 129752305074196) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050661371592886) (lf 1098987168514752548) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10671546511) (lf 6641602572536254922782) (lf 10671546511) (lf 10671546511)) (node (lf 125908377247941) (lf 141300532297764) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241869909) (lf 134153975529546) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099733975230) (lf 9224263847445717893170) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11745452175) (lf 8043744281021662281772) (lf 11745452175) (lf 11745452175)) (node (lf 8634058124478159274122) (lf 1107996569813041226) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1876163) (lf 9076861011850404134926) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 1062964968028962898) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 10000343173) (lf 3277107) (lf 10000343173) (lf 10000343173)) (node (lf 11879686313) (lf 8043744285419708792884) (lf 11879686313) (lf 11879686313)) (node (lf 1695823) (lf 1157562559026380908) (lf 1695823) (lf 1695823)) (node (lf 13282196226605859799080) (lf 7305676346494193844244) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 927828394321764490) (lf 3375473) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639513) (lf 9372081016405773746266) (lf 8120639513) (lf 8120639513)) (node (lf 64327672045637) (lf 9076680864566774104072) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 891795196571336726) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252200188107210760) (lf 9150359758868735950864) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292319) (lf 17248993398) (lf 12819292319) (lf 12819292319)) (node (lf 5973401685) (lf 13556596772) (lf 5973401685) (lf 5973401685)) (node (lf 68727731871803) (lf 7305793452179133595690) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1491112) (lf 9371765736944066543656) (lf 1491112) (lf 1491112)) (node (lf 113263121064130) (lf 1157554858015686698) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376087631) (lf 666610817155891214) (lf 6376087631) (lf 6376087631)) (node (lf 3350935) (lf 9224263857341322543172) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 133053122248883) (lf 9298140897932261146678) (lf 133053122248883) (lf 133053122248883)) (node (lf 13893197967) (lf 135249057988616) (lf 13893197967) (lf 13893197967)) (node (lf 1639378441600868396) (lf 9076680871163843870740) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 46732801155093) (lf 3473785) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751533025091634) (lf 765700456466169864) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 119311307415701) (lf 1125974681821446152) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298276040563618513108) (lf 9224434968838395494422) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12550660235) (lf 6641602569237720039448) (lf 12550660235) (lf 12550660235)) (node (lf 1548473) (lf 78073983467534) (lf 1548473) (lf 1548473)) (node (lf 14564368537) (lf 137450362978346) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658288700) (lf 8707773023381373927466) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1342104577880973322) (lf 6715425585324827770924) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 110514274869385) (lf 107762944901188) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114587343) (lf 7748398200965493506062) (lf 17114587343) (lf 17114587343)) (node (lf 3440913) (lf 9224480030123436720196) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1138699) (lf 3293515) (lf 1138699) (lf 1138699)) (node (lf 134702591025301) (lf 9372026955618059157562) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965201) (lf 675614713312362504) (lf 7583965201) (lf 7583965201)) (node (lf 9298226494919463764140) (lf 1062930883168501780) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087250813060) (lf 3441023) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4094124085) (lf 10805739540) (lf 4094124085) (lf 4094124085)) (node (lf 65427317907539) (lf 134149948997646) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204444672243) (lf 1062947375842476068) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14832345237) (lf 9372080980121890029592) (lf 14832345237) (lf 14832345237)) (node (lf 46734412161093) (lf 88520618999828) (lf 46734412161093) (lf 46734412161093)) (node (lf 138003542139091) (lf 135253084520516) (lf 138003542139091) (lf 138003542139091)) (node (lf 2089087) (lf 9224480015829785559082) (lf 2089087) (lf 2089087))) (node (node (lf 129754184655018) (lf 8855274919476792344620) (lf 129754184655018) (lf 129754184655018)) (node (lf 1486237360156401674) (lf 1062958374515998790) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1810649) (lf 7748524301755060109326) (lf 1810649) (lf 1810649)) (node (lf 3375389) (lf 9224480031222948347974) (lf 3375389) (lf 3375389)))) (node (node (node (lf 43433863553039) (lf 3424599) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292339) (lf 9372026965513663807564) (lf 12819292339) (lf 12819292339)) (node (lf 185823505596499) (lf 7305676339897124077576) (lf 185823505596499) (lf 185823505596499)) (node (lf 62129722695761) (lf 7453250300183650320406) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10256777044239291965446) (lf 7526956208386795044880) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980091037) (lf 17248632906) (lf 16980091037) (lf 16980091037)) (node (lf 122609976631495) (lf 10066624534) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440393817) (lf 111057654333476) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1318945) (lf 9150395795362336374814) (lf 1318945) (lf 1318945)) (node (lf 7822338331541218279556) (lf 17247830052) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389369941) (lf 129756465823826) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 9002920932959310135346) (lf 1056889) (lf 1056889))) (node (node (lf 1564847) (lf 9150666019036560490540) (lf 1564847) (lf 1564847)) (node (lf 59928551710789) (lf 141301337882706) (lf 59928551710789) (lf 59928551710789)) (node (lf 133056612303042) (lf 675621310382129172) (lf 133056612303042) (lf 133056612303042)) (node (lf 3309861) (lf 9076861049233799479378) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p32917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c4a47ac7830f12290c3c38a450ba218644cf804b076623d42f685e308321c06037800e8ba31e0c3c28a470f12290c2e8863913ae0ecc4d345d198260ece3c18787148a1e1452385e90bc6443c1d985f50c0618043798aad1832305438086a50d4e1bfc51b8a1309a6035c05c80d112ce25242c282eb0ba2213e090884f0fa917463c18785148e1e1c52283b3221e180460a86a5146e1a9c50986030bd2178c26980d1129217b41a7834b006630821d9d10f0c4218d43c18787148a1e245218785148e1de42f485e30bb6195c88983b30b9a174429185290a5a14c451d8a37146625241b584c909961a8c06580d112ce1b04175868f0e86145446881230f4244744508923042a1a1a1d9d1130f121e143108657221e1e0c3c38a45148e17a42f191230172449435186a50d4e28dc50984c901a2035c1ae836b1292259c51981850b0a0bac1d9884f8f421f840ab43b38f061e24521845b0f0e291414f81850ef217a42ed87d5109e22e408e83b30e12038c27686cb0a2a28ea892d10f0c6a1e0c3c38a450f12290c3c28a470ef217b41a8834f224a259c2c282eb22421d0c196829d053e23444cf89490f422284343845b08be28cc4918053016d449689180b90f12443c31a87830f0e29145218779224a1c2c45c88bb11821e843d187a711a2228c3ed9129129206140908033223a248c895c21508be1a1a894c7850f06291c3bc80cb019228dc509857f224f0b9c3a15125853e0a644a480c91425448e88987830bc60d441a29123224a05944b35125a21e18d43c18787148a1e245218785148e1de42f4835106961614175874322422344196829d053e1e844cf8949114204cc343805308b628ca891c7830f0e29143c28a470bd2178c35186a5099a28da890c2eb0b0a1c2c3a188b9223f234c468511d8bda0d441a780b6a2370d8400e88471002065a88cc7ff222f221442251138f121e1431086590f061e1c5228a4711ea0d2c88985ff0d42428c50991158d4e2c6a889c6930bfd44463d487dca21f1e0c3c38a450f12183c5214b6b96d61bf45b04c2187a606c4519803b133d2ede6108ba105762eda886c06d001d442e3148734a2131a7c16b8242a20f018c1ee51058576411a881c067029d44063c487850c42195a87fc47f21fb001c438889d0f2941ce3c4878320e543ee16b81468f5b23143d650f98c12304a87bc507074543d6033800ea1e7154c23e50f18c2a0d9a877c7890f0a189c32b50ed8f0616fc2f850eb8efe148c2ce85d28613148c3bf829506121b541998709218220d2874d0bf02b5431e23190c6827304e400750bd8ba642f425450e58ef615dc39085d321ca1d9a873c5d320e2439685a8886a1c704ec00750df8316163486f48d98f56236483850e183160bc418a8352a1bf16cc2f850dd8a76133286cc35508c616cc86c90c90be20f8c29d8384a1631e248584af795e62bdc1a950db96d218245af468d8f121a3286cc5870b120e1286bc69720f543561f18448a193118c86485f0a1a70f8c20c50d1801a01bc1d08448a19f08640d850cd86aa0e0a865c68f0de543261de8448a18f003c1ab83d0a18b0aec11a50c38a4642fa821c7a911251f3e82187cea1831e8c45d50bf8ba61f844698888a13f15dc85f4155a13e055285fc59d0a3e11dc2e984a5217b222485dc8d310ed223e3d3888f0ba542e62eb8448a16f0ccc8388831216b236c46c50b3918e1f3a858c46f0d1942be311865ea15b0b3c13f90ab8d3e090a854caeb15d20d4a853c21f05ea076a412c18d210e17a41a9425382b6094c3f188bd1049429634b85fea1470bd413250a185ea087c1a9412d831a04b284fc7e706661e9c41c509d8b2a1d7284dcb8b17120d4a84cc357001d425e0fc907ca12b17f4007506d86aa41b2849c47f20af415c3e75091913a2032781c6091e05423e29f9086a05f0f7481781bca11b180c2ff508b8d3e17fa844c18d0a8604c2843c18d0261421642d886ea10718c42ff47b7916a1eda840c3590c660fda26dc4e109b6174a83fc69f20f520ae46d882aa0fb18b416a81cea0f718a42ff50798eda1be283bc3d708010e761ab839ca0eb1db4839c6290ce51dae3bd85ab0ed541c63bd876aa0df234c3f0506d89721222835c8d3114141a643788c9916a2322833c69b0bfd21f646d887c87470d5c1d14897918a225a3e8c89d0fa141962f685e3001e008420e49a7869e0d140f249a58bda0d441a780b293431e243c389a71342185c4d24849910a2122831d03707c11e463c88006a0c3019482fc3e120bb40bc0df479f8f3e204282dc80f0f33001c3cd87988f6b231c3da50598042003a82bc8c710d9216e45a885aa0ab00740cb480b803a1e4e40581930f261fea400c79f1001414e81f8806a0a340ac4355023800e408c0cb47c7918a1f1a827c6a70d4a4136119904508f9412e4428872a0932274438504788fe08d4822c873110a2082821c8c71035410640c903f918a1fda81dc7870f0a0d2c1a286c12076098a81ec24b046540ee3c3878509761afa81cc89d103d40de003885b116a1e4281ac06507bd40ce00e8192a06340b41b2502f901e217e442885ea05b2164815c8c5107d40a63c387830a0a1bc2813c195204b001c811c7f7118a1e2a810c8b51015407e283848aa03b1e243c181f90ce9406e22d82130c361a1280cc39b0791) (ReplayFast.packedGroup 6 0x2992063c097018e129243bc135110d12963cd84a5003e1e0c3c388fb027717b42f1813a8f4b1f5c45e888a894b1e0c3c3895d0bda17a41a8834f079629c405b892b006e284a063c7870f0623ec04b879b0bda178c06386ab1456033409d40cb8f4a1f02063c7870f061e6c04b80c712e20bac065857f01721de4195c74311ae1e9c3f38156818f1e1c3c188fb0bda178c063813b801e04e6037841481971e1c3c18183030a25c44ae80cb01922abc3558a2a812f12343c387830bda0d441a783550046180c1c1832b012e06140c3895d1256013c05b40978f0e1e0c195802306aa123430183830f3610342bf80b90bda17a42ed834b012e171c28f852b1522257409c85190a26421c34c804f0912003c495874102760514033898f12e2298c224830505d6055c54387df00fa1eac3f58172827317b42f4812307a104d646d87ea812f1e1c3c1832b0f122a8c3cd840d00460d741aa857f0ef217b42ed8139026a025c25285d2812f1e6c1aa8023081a0cac3c387830bda176c04b8a9d0e82263c2d68a8721ea11223a0c141001d025e3c387830bda176c2cf85a3150e263c2248097001d1296228845f150e24ac224809305cb188433a41358afe02e43c387830ef217a42f185db110e222444587ab0f421e8c3f587e110ee23443eb84a9094a1d0435584750e3228ac2b98a9d0e3e11dc2a78a6302ae2a444b881350a2603244c780e312ba05c4194811c82731e1c3c182eb05ca25c409c8a6286570d742bf80b90ef21a9429484a910ee21e43d087a3117223543a1832b11ef1c2c30487068f3712343cd835511ed1e6e504838f13e61e6c3528a3397c6182c60a479b8bda17a41e487870f061e6c5388611178128261c789f3091a1e243c387830bda17a447c8aa30d4a23dc5e4835f079229ba47bc60310e7008c1c2479b8f0e1e0c2f685e906ba0d7c1e48a70871f2824300887318260e3c3058be0871f21cc50486010bea0e3c3cb87850f0e1b0c12e879b090e40a4283913090e7282430088f68f37282430085f50be60e3c3cb87850f0e1b0c12e82450f0630145da8c1316861bc437984d504de08c4410879b10e611fc2a4873117e2307a504c38f0f0a1e1c3c486bf0bf21a3c32b90f90f121e141c787870d7e17e432b88f7941227ca3cbc7870f0a17dc2fe86be871f27cc3c487850f0617a42ed848d09760e3c1ab85f70bf623e447e91230cae18dc5f08c05176a2dbc2888c1d09c623da1c7c8a513e62a0456a838f1466282425d848d178e30145da879718262d0c5b7c7870f0a1e0c34786f10de61b0426a826f048a21c623d904504611e5e25d848d0be617d45c18c13003a301400f800f0f2e21c45a1c609183921c63c3878320391e5e02f8bb50f0e1e143c18b6f22621bc437984d504de11ec43888730f2e1e6c3ca8821000e08d401682b516861ccc0348c1f05762e7a898cb6f176a0d2c19e828b183a09c41d94a3393e61a5412e823f1466269c1418ac321f343e460e501d8a1e1bc21c7ca810bda17a41e4838e8fef048c086438f93e62a0456a88a5071e12ec3c387830bd2176c3fb85f5225a2b0c5e38be118260ea480e912f8de21bcc1448512a25b22944d347f7950227cc3c387850d821a3c80e8a090fed211600f800e8fef2f1c5f083a918250e3e25d848d003e034402d81a3048a269c0078ac300be2f1c5f08c05170600740ca87f70ffe1e343cd878b10d62114003847b071e0d9a540c35515012b1e50983b1158d40762ed85e90a221e0c80e8a6922532f8460284e3183944960d889aca03b1e243c2878314e618dc5374ac38f121e143c18ac3203a2a925f8c55317e201bc1fa51238f0e1e1434a825d0d81446e2a99104a23344641b34ad593e6229447a8ad514131e143c1911b0c6e18ec4d38a08a2371e243c28783154a269c5614ad58bda17a41e987890f0e1e0c56a8c13154629bc88ac61d136d2b562f685e907a61e1c3c18c13178e2b541d88a71222718644d640cb8f0e1e1406580c90d8530862f685e907a61e243c3878312b62574610894ca21f1e143c18787154e1e2455285ed0bd20f4c5398617006e2b4a877c7870f0a1b0406b86bea03b18ec5044ac38f121e0c5614c218c2e284c5e08ac787562f6a561c6370c7a280a540c4c712cd29fe1b28a75a232065250dc7a90f8927ce50d834f068a07944f94a65806a2b4a4f9ca1b0f061e14541878914fe27cc31c8b1294871e1c3c285e90bc61b0436186930995094e0c18252947718b480e4a1b8f121e141a783450cba286c30090ef03b5286e50d82450f0a1e2432e81d10f061e1c5408a8314fe17b42f485e3069e0d1458d86a514ea076c87785f50c06132458586fd0c2e29941e49029179a446c5c24a378c32305250dc7850f061e1c5408a83143628cc88a4a35a232064a519c7890f0e1e1430086c10bf2195a452c601220119863d288a48cbb19842f9865c94272b1c56183a915a5275e38583b9117e1b2645388528d871b242fa86c2933f1a6c37945d1804206c21d9c7830f12290c3c38a450ba228cc30b83b30f0a291c4d389d70c72304a4b3c7870f0a0d2c1a286050d921afc1c286950046098a491c01706c923d61a7834b036117463c18787148a1e24521834f0696174430c899f03621e0c47a8923146925263d388a90d05248e3c1878914861e1452386370766)) (q (ReplayFast.packedGroup 6 0x2ec1318a28838715241ea80a701c61e143c18789154a0bac2c281830bd2176c1a8834b067a1c6416b862f0ab21cc444086970d3a1eac14585150fbe0ecc547815701de02e4097895a82731e243c1802300420dbc1bc8a6f151604e40e1478d868a0d3c36ac1db02db1e243c289f30cba1e5a053c7850f061e2455282eb0b0a060c3c38aa30ef20d2c1a280a70f421f84468816d0c6a1e343a18a290d4609b405c815682db1b5405387a10fc21e243c188f90bda178c1a7834b068a0cf40f2841d0832280c58990a903ae2bbc038906502de05b4545836b14dd1b561a7834513e61b540f2879795862c4a36ac0a70f4223443f087850f061e24552858503061e1c551877906960d1431a88a50f1a28a413680b90f2d0f960c18158861f18d42f685e3069e0d14036806f03c20c2e20c8ac313e5094e0c1815683871e0c3c485ed069e0d4405b89290bd20d2c0998abd006e256a0b7c7830f121f843c28aa50b0a060c3cb81398f121e0c2f48351069602e405e813882db1e0c3c485ed069e0d4405b89290f0a2a941758585030617a41a5815b156a02e401b81398266256a053c7830f12060c3c38aa30bda0d441a787d5014e256c298829f023e00cc05b8929015300d412940a795ce1e0c3c38789154617b41a8834f014e24a405b88d51615029e3c187870f122a8c0b68a8f0a4622243f68785154a16140c18779014e0ca414e8295136e0ecc1858101024626342d485d3015205d2053c8b90f061e240538a290f0e2a8c0b68a8f0a4622243f68785154a16140c18779027226b409187070daa0ecc080898d0b52174c0b780a981522ad209cc83303061e143c18789154a0bac3bc88b90f0e2a8c29181c3066622242f4835106960d14099830b02722a0413686a30e1504e61a8834b0bd204cc05287830f1223e402c800f0f061e1c3c48aa30a461e14552858503061de42f685db11ea26342d4830f0ba6283c22c845313e62a1409c809907ca0efc22448f58f121e0c08083b3060204fc52f430b86a20d2c2f481330f061e1c3c48aa30a4622243c28aa50b0a060c47c877900a6011c537845d0ba643ac2d48a990e8226320e1c7890f0623e42f48351069608441068207136e280c50790a703860c2c0998047001d0c2e09188f482db1e0c3c488330f0a2a9417581830f0e2a8c3bc85ed06a20d3c0818105131a0ecc14a830b066605b409180b712520844129c8f5136d05b63c18789014e28a43f681830bda17a41a8834f069604cc1298929016601cc0b642538f121e0c47c8211041a081c4db8a03141e011c85381c3001d029e3f687d50f0a1e0c3c48aa503061e1c55185ed06a20d3c3538a6912b6094c2e385230a522a3c5458a71020604144c683b3061605d403980b3014e24a2538c7890f0623e42f48351069604bc5b880cf14e1029e3c187890f0e2a8c129852d14de148c54785c70faa29a44ad829910661fb43c28aa505d6060c3bc8ae7020604144c683b306160ccc0ba8211014e26dc0298ab484a71e0c3c4878715461f54534895b05321e1455286a711721ef40c188f90ef217a41a8834b0e16094c05c80c102662a2c0198a81001e23544948a91150e02ba548c7890f06116422e89f314de0dac09c4a878f121e0c1a78345041a081c5018a0f0386076a46ac04d009e2352129c7830f0e1e2455182990f0a2a94353877911721c2c3ea8a6904a6256a540c049008e2352538c38f0277131c09d42538f061e1c3c48aa305321e1455286a705d616141a7834b15c62b9c1298123156a06c40d489b694d30a640c1853101760472533cb6b16cd267e3c387830506267a402c8a7100929960c2884e946f0bac0634a338f0e1e0c8654a2b8f0e1e1425b86930d7d286645e87d69427061409080af0fae22f43df4a099516035c51449ad8f0a1e0c3c48aa50f0e2a8c35286a7151603445144829918609cc3d488289257060c2d18925a17e056209cc5ed0bc604e2063c7790bda178c46887430c6a107204bc5e90bda24ac1e580c7012e1e243c3878306a20d3c1b18a6f14e2299c5048c150d4e28640688c2111ea26b425280b71249282649585e90f0617b41e583630f0e29c41a7834b036223524d2c06b001d24ae301802306aa17b42f483d1070210343c487850bb620fc2248621125619624c7c7890f06080433a492b8f121e0c1a783450cea07ec0ed483f8f121e0c31086728f370414843479785d6056a3c6c6a7224d031e2f685e90c02031c1aa8023098e0f441c140c78f0e1e0c2f685e907960d8c0638a7086c72b1c5098bbd075a2f02063c601012e0d3c1a581b10f0617a42f683cb14ce12ec1c783f90d461de446a89ad17b62f045698bff053a005c1b1883f0f1a21ac23d852309c6448460c89690d1e43ba04bc7870f0a1e0c2f685e90bb6123404b80c70d4a1e5c1e5879b0c021afc347869311ea144446a8bdb17822b4c60c8bff0756138c534479b8bd217b41e587890f060d3c1a58ad717922f8c1d58a6f146e44923cbc0c70d4a025c3cd848d0bda17a41e48a33003e1e1c3c285ed0bc61804361879722461afc47d868f131e26944958056934b007c1a5833d02460a2c00781a10386429a4c7c01f0bda178c02c892b934a003c035841491f71e243c387850c021afc2fc865891ab1e243c188d50c2e445246ac7890f06444c53744a58c32) (ReplayFast.packedGroup 6 0x144c5494653877e00cc09c81830d461e143c18787154e025c3bc804f00a624b44dc821508be18645ff8bdb0b0a1c14322c8bb117a1efc05745858f0a1e0c2f485db0d96138c2888a92871f116c30b852d13ad0bae3c2878311fa0e3c2c282eb0be617d432942eb8b0a0e3c17586bd003e1614054838f01721e143c188fd012e1e1c3bc85e90bc6176c1ae8139098e2a3447d86bf0d221a3c3228511153e2a4c23b912915562ffc33f909e8d7b02a43c2878311fa17b42f483d114e60d8c2638023070519162b983e9001d16161c787850f0623f42f685e30c8a131c20a806f001e1e143c1838f0bda178c32284c7082a01bc067801f12be44742c2892c8c8b0d3c1a281db00da1e1c3c286c30f0623f4322895f0b0a24b4422911c8c8b033400745858f0a1e0c47e800f0046007c887416d912222a434240c783ae2dfa054c3570152031c0b6838f05d60de6011800e82db031c054835706f205b22adc50702150de617587870f0a0d2c1a2855b001e0de413186c28ab718143c387850d2a1af435f432b86ae00841df838085d717b42f18415083a189418541398c0a28aa063c34f068a076c2ad80a90d460d5c2f685e90bc60d441a783450f2e02e41c7800f0272007c01181e5016e105431a86450f52038c19583d3012e1e1c3c182eb018e257430b894c86571e1c3c280cf019a1b0a175c0970f0e1e143c18779030a16141758aa7125a0cac5394585812e1e1c3c1877912e225a4485832b853e185c3d0912a85d71614175832a8f4722443f347a1830a1e1c3c287831142228c3d087a30fae04742e68531154e28dc4b840c7812e1e143c18779120e24bc4af845f042a1614175868720d6031a3d4c3570bd2176c3d490810ada0e8c28a87ab8d1e17fa3d4c5db06a20cf421c83e302fa05223cbc0a90f2d1e9e1df805a8f2f0d142ad83570f0e1e141a7834b225a079432285ff0d2a098c3618a430d7b0de400746538bda178c18585ff0c0a10722e4c6050bfd156e1a783450c0207922acc3570d26407a1b7c7a90fe90c2e3c487850387180432c4159877e01620a8c0970f0e1e0c5318619135504ee3c487830ce502a618780a9114a2c4a054c3450bc601bc03685ed069e1e243c284190c02188441940a7877e015a04bc0a7163602a43c18789012e25bc1a285e306a205943c288f90f0e04e40a8813b0d8505463c18789012e25bc1a285e306a2059409c80a911f217b41a780d7001e1c04036841903b623ea09cc7870f0a034c06a86c281531e0c3c48351014e178c1a2809712de04e40b240a7868a178c1a887830f12025c4b781650f0a2a943c38aa30d4a1a9c50440978f061e242f68351069e0d2c1a2833d014e038c04b80b7104a24a44ad80a91569025e0c187850f061e24552858505d605643c287830f122a942c282eb0066025c4ad8787154614c414f8a650172054435180bb14520d2c1a2826c82a31f843d088b90f061e2404b895b0f0e2a8c298829f0ef223da04bc097014e038c3c287830f122a94175858503061de42f685e90bc60d441a7834b068a04bc4d680b902ae1f9c3d388d70e8618d40f2830a82730e3c58d4097814e038c3c287830f122a9417585850f0e2a8c2f48351069604e40198097151605bc4ad8151025d05be2948183053e02f442741518f061e2409c806f11f2211204bc1390f121e0c04b8a990ada01bc3c28aa505d616140c187790bda17a42f181510996132405c86a3071e055c20e87e70c6a1e9c46b874282a31e243c188f920b104e63c4878302a204e454541518f061e1c3c48aa3069e0cf41a2834b014e038c412895b053e14c42f68351016e24a43c28aa505d616140c185e90d4a02f40b781570f421f8c3ea87a3024221e401b84a914de0d741e941398f061e2403788f9001e1e0c3c4834f067a0d141a580a701c620944ad85ed06a202dc494813914de00dc55a41398bda17a41b983d2812f029c07187830f1217a42ed8351067a070c2cf85a30b3a2a144c68a8f02fa10e428c899f0f121e0c0e1859d151e029c07185e90bb6167c542833d06a2168c4c6817d0872144c23a8785154a16141ea85c900e60244494809b141e081c1b787ab1102156c38c85190d3223e42a4848900de003c0a8814d0bc60d1416d863303960fd409c8653081a40ec269801f012d0dbe05380e30f0a1e0c3c48aa505d616140c1834f06960d1419e87bb0fbe02b40ab8033022620944ad41c38a9201bc0a8814d0a9201bc05380e302a21e243c188f90f0a17a42f185db06a20d3c1a58345067a070c1b782d3029205f42ac812f15c6256c05d80bd14522a2c11b8239076603bc547879707ea04e420684d30d7a20ce0ed86588f2f1e1c3c185ed0bd2178c2ed86250de6146421c83f1073e003c1b9841c8ab3152403781c306de0b4c1ea87850f061e2455282eb0b0a060c47c85ed0bc602e40ab87df0fce1eac3d3888111ae155423a8559001e008c20e878c827301bc3c4878311f217b42f183f5083a04e4007455980de1e143c18789154a0bac2c288f90f0e2a8c3bc85e90bc618d4312874307ea1a8c352840d09922a2a1b7c06f014e038c0a887890f061e1455288f90bb60d441a78345067a0b6c319908106de2b8c0a4817d013610e40e5800f003e079404bc635012d0dbe05380e30f121e0c2f4835106960d1405c812f12b6))) (q (q (ReplayFast.packedGroup 6 0x1df42bf86ab0e85093e12582511c6105b6349835b09761222098c5d30f4a047205fc539025d02a61a2834b0bc617a41a887830f0a02a40b680bf09a613a4546816512e603041368a2c817f1e0c3c280bf0262093c03488fd1089093e0b680a9049e0c3c00f849f16350c3e2f185ed02da1e3420a80bf00d61e143c188fd001d0a6634b8732849f0d3c1a286d50bda05b405f85e3082a1074312824f087204ea127c7830f0a17b40b6836284270dfc1c18603083105b605f87850f0623f487a80210261054e0fb81ce82631e143c18787154e025c1a7834b036226e430c8b0a817f1e143c18787154e025c1a7834b02a602fc0988b410c2e186453989b9077e06c2098c0bf02a602a43c287830f0e2a9c09883290b0904e651a8366826302fc59780a9168a1e143c185e90bc610a459c40d183b6105432e40bf81a2054c05487850f061e1c55380970bd2178c1a7834b068a04c413684a1145a18644dc81b1077e014c27484d312be02fc546413181a21e143c18787154e025c09886191372025c1a7834b0362012c3c1878500a224b405c821309be00cc3c38aa700a6257c298829f07961de40c3812112921f6a098c0b901a21e143c183510bd20d2c09c895f02da093c09841398f0a1e0c3c38aa70a6204e2127c24f015230543c287830f0e2a9c1a7834b133e0a0460c819f0dfe06c409c84ea849f02a460a8b7f0f0a1e0c1a5834504ca2ecc1258a2c82db03440a987850f1217b42f1834f068a0efc00f909900da01bc18781db082a1974609413982da00cc26f813882db1e143c18787154e025c1a885ed069e0d2c05a81b1071d04e63c287830f0e2a9c14f8aad012e1de45698121042605b43ed40d182a60e1c3c287830f0e2a9c04b8a7308b6185c2968139076e214c45387d9155a128405c80d112be0a7c09040d18f061e141278a2d012e1e1c5538a730c2e04e42508aad15a6116c2968153070e0edc42888bd11161de41a885db067a048c06880c902fa2db45468973132205ac2c085d2849f04e404b87850f061e1c5538a730c2e2b4c25080b9155a02a460a8b7f08b614b40a98387076e214c45387d910aa224441c877906a217b42ed834f067a0a64127812112be048c0be8b6d132205a40598333042a24b2250c0a9182a2dfc3c2878306960d1425041398f0a1e0c53983510bda0d3c1a58033016a24b401c81388b0b2d145a086fd169110a6264849515190f2e3c2878311fa1612194c6992051054e2f681530bd20f4419443638bd20f2c1b18a7282a71e143c18787154e025c01984290c2e186453989b90426014c028895f125a061414f853108be02bc50987c30f8a1f04448883d114e20e444987d9023e1e143c185db067a0d44071817d132202e43bc85e3068a2b740b2816902d625cc19981530ba51616187800e89d302a43c287830f0e2a9c1a5834514ce2d9c1368b4d133e28b41258b5289bf1e143c1809706a217b41a7845f016624b2214c5ed0bd210a41e4802109bd12865b0826d04a228b2109c0970f0a1e0c1098215137201444964429806602a43c287830f0e2a9c04b877914e6116c29684a10852257c0918c1516c213a41dc8855112222a4342901b042a26e4026892c89d302a43c287830bd2178c1ae84a30b09127e05487850f061e1c55385e90bc60d2c1a2826d09a628b43548a8c88531e143c18787154e1de414f8a730a5a00cc25080e3030a047c3ed889111821c24365809708b61f7441e8857076e224c45488fd0bda17a42ed8b41093e174c21484e915122a4c224851100de15b431583f50d0218d4832449f812e1e143c18a7308b600cc3c38aa70a5a038c0c2829f023e1f7441e885707720d743bc87db11222304385811101520d442f685e90bc60d3c24f8a8d09a6007c059805689431e143c18a73006602a41a885db067a05f44c8864512be30545a08b6d02d61282322c3510bd20d2c097801f09bf1e143c185db11fa17b45a08bdb001e01bc26f44a183021e143c18787154e14b404b861708b602a43bc85e90bc6176c14f80e9152614643658709117622fc46088bd114e224444588530fb6174c1dc812109420d7405c858589a62a3226fcbef0892109454444db915222443e142eb842a117c05540a985d60d442f1834502ca02a2252c57920ed0e3e49684a5137104e60d889b8815304e42f685e9065202a41e443298f061e143c38aa7012e29cc30b8b0a82731e0c3c2897303060bac3518787154e025c3bc83510bd20d2c1ae813909b629cc22d86170a5a2ffc2c28033071e0ee41948295053e213442a8a4712be236c448812f0fd62304071810502021c0c549899109be05c22c2c0970f0a1e0c3c38aa70c2e0d442f685e9069e0d2c0998ad312be00dc05b892c89b71e0c3c289730bda17a426d80a907a1136e3c287830f0e2a9c26d829d053e26e4275c05312bd136e1df803302720bac35187850f061e1c55380970ef217a42ed865312be14c426d861913720144496821508be191438386cb0a222a4c2758a8306d62a3405e8b5d0b0a2d5a275c1830b0602bc3e287c1107a229c44987d90ba613ac08f4645812e117c10a81830c89136e3c287830f0e2a9c329895f0a620efc019813903060bac35180970ef217a42ed8b6117fe1c2c05e88bb11822a3445e889106d6222c3ed8a83023e115c2c180e309b6) (ReplayFast.packedGroup 6 0x84a495c499049a21c2494c01111ee0efc1cf83a106fe110429985148d5b182430686ad1acd23e613788c58342067c0f381a3118922ee46b819704de1fec0d0902103ce06ea356c60900ca1ab413781a1033e079c0d188bb11f2348a47dc3a5083e0e7a47cc1d7120e23163c981ba917718a403288b51a46075c0dd8807207e1eec6c446ad8d5a182430688fb1176348c0eb88f90c520e941cd88c51ab1242e34887470e6d231603283ff118a21048108887037619040f3867d0ced241e00e8d5891f723ec69148fd8d5611ea47dc629116a019447d801111ee0efc1cf841f1b12092c118882110be412c1ee847b07f212341bf48fb83ae236c6c4489d892e227247cc39f083e22f46ac48bb917623d61ff8d5891b7092c46bc231114f41040cb46ad8c12183436e84e70da6229c356473585020682356c6ad1ede235474f46ad8e6a1354314806507460e8420f8445074a23d446d83bf116a1ab446b47359cea235476e46ad83ae107c03288f711a60f842a484770d5a001c39a8da9004e319a356c6ad05ae352239ac807000e06ec0f381a1050237440138c928d5b18a481f887703261ab40d1873b033a19c439a48f7802a30e247ac3ff07ba40b446248db9ece235474a48d79f1a3adc46ac281221122f60eb806507fe007446983dc914f13543148065117a22ec77981d7104a0ad446a8fd5049608c4410881910be21dc45348d583ae019434888b51f2e007446990350a9211dc39b83690e762104443864291a72164430903f0f3e23460c988cb8376231e0d181e7033922ee03283d507460e8420f8441088a0e941ee885910ba40ac81c8231048a231445d824b049a2dfc5be8ee91c2e4324011815f09860382462c365003a348a45ec3ff1176359c26a80650746107c691824b0462208440c885f10ee0f8423b86ae917718a445d8f971faa22d61aa88b4917718a41ab8d591b1222d634885c8915f125423d48ad911e238a453c6af08ee40d2452c69f05ae0902450d04b08f5227600d889988f641441b44893848a0902448c4c70c0a214a446c18321d105560c1815491170c1c872421386aa084a442c57b125505be2c0816e90ab019c86847a980de1ea2322c52b0c8910163c084048253007c09447a780421e9a0acc02102b10d460c2835085c715f4171483d85524282385c77f0e151c263bf87088e071dfc38147678ef61d9a3b4c77b0ed11d8e3bd87628ecb1dec3b247078efe1c1a057c187015d02ae0c380aa8d031e0434046878f021a1a090c185024104760c2811c823f061408f473f8efa1cfa341c7810d05205e41e88168fd320f43f4482f912221523f9c8910fe51e76417879c904720bc41147b3905e1eca3e9c8850fa51f2e44287ca8f6322143d84869914e21a2432c8a710c92056453881490ff22f443f4879917a21e2428c8bd10a1209e45e88269107234c441486391a6218a440c8db1101222644e88ae8f9322743e44887916a22623d7c8c70f5d21de46288ac8ba7224c2e94873911a174a41cc88b0ba520de44485d28f83221c2e9433390720cca3c5c8370665001e3c580068f3b1e74003478f8f1e001a0b8c18102e105ce0c08172815b061c05644e98c5e1f0224fc5bd093d10a62d984e8871f063c21440bf831a02fa187c355071d0b9e173830e85d7061c17541578af6055a429c35510e5213e1aa8966909b1e1484e483b8552428a05bc18f016d02c60c780b0816b063c05a438186aa0e02059c18f01650fce1ac83f282fb06240be437f86aa0dfa1c2c3550709121e1ad8486890b0d6c242448386b6120a41ac78120350df61aa837c87430d5c1d0439f86ae0e7a244c35b0911122e1ad848a87df0d641f743f786b20fda099c18d026504be0c6812e87e30d641f843f586b20fd23aec7850eb91c5e3c387168e2b1e1c38a47138f0e1c4a388c7870e211c3e3c3870e8eef1e0c3bb475b8f0a1d6a3acc7850eb11d5e3c287568eab1e143aa43cf831e0f3a1e5c18d079520ce0389080906328ec5c8480383560ccc41a88bd1005209611a87e10379207e39d8736902719f420f867690230ccc2e9904310751fd641883328fd70ccc41e883a8fcf08d40df87e1a122207a3eec44507451f6e0bb91028dab019c36a47d991b6204a3ebc26f0469054e03481528fab183461143d180420f423e2c04501391e563ca80068f8707dc0d042998f0a1e0c14c47c18f0a1e0c2b886970e611efe2a482b5208d1eee12581908f7322143dc47a98ada0fda3d2c89d11951e363c3878d13411e865ed8c1909c62ffa35ec7870f06025c54e861913610ece35e86850f0a0ecc35e871d147d1e5e3c48785012e2a5c38e8a548f1b186452647798502043a3a1c72920d211fa38fc177021d1c164088729105e233a37fc71d0e36417a36ac17701451af63c283b3145e1c6c51846858e421c7c054467f80ca40ba329ca7b14ee18e44f64645830602f414d81208b0b1acc35c85fe8aff035417d816489d716ec28841298252037a1e7c473045202d21e6c3cd0bce0f3a274c46121a9137e23485890be112863c08684893f0634081817c885311c4059440584121a0a0b2c18b02c90f2e08282a5017d0e3e3018380870714d42dc84630be10d8e310867a85c70d7c22a840482eb174c43b817482af060c171815686a31494074811c82b7061c2c1815a861f)) (q (ReplayFast.packedGroup 6 0x183c54d41518e3a054235ec1b314d905460a886850d79268e81d87890f0a17b42f1865d0cb20db420a471d8f121e1c3c2871d0d0a1c6c52e8a610c3226a238ec7850f2e2a6c30c89af0e3a268a54dc7870f0a2a6c38e8a56a0bf182451d8ba494db40ec0684a6b869e0d140ed4a518c4217fa527c6850f0a1e0c5274a498f0a1e0c5248a6d0e3a29aa527ca510e36293a5f3c6090c162f9a82dd02b06cd13a682d8bdb183618342748c18a0b718243058be709d22fa281dd03b209f2bec5855045a0b606fa57dc60b15f5410e51d88310c162e7281dc625205f1e243c184370ce51c1638281bea05b125423c480b901606f237fc0650dfd40a61948572a03f154c23f501d80ca0f7280dc06d05b2073a7e5c2d3039d12b61ae801d095919fe5f6867f17313bce46c889e9c631c74827495b8aa6256a6d3c66111c1324e4cf82da81a31e243c285ed0bc60d3c1a280d085cb1e243c182e498ef18941f94c57854e1c52610c009016602c4112805a980b014c157813297e3028c04f821b016d2f8e0f389669793139c23f4bc789ce284a5e0c1090a7204ca555c3ff06d20f7c2468aaa977b09bc0cf4bb5a0b606f25cfc1e704de1f9a5c8c48d090d2e0e0168adc96ff141c5bec56f15252dc61ad90f496db0bd410b835296d7009c56e4b678e721ccc2c58ad496072c0c5808352913b0ffc44e46bb8d221aec39b4b6188d61a325a2c51102152a465a2884110b60f7420f8a9107452d76003902b16712d5e09180de96a711941cf49238762248a5a6c4d507452d161b083a507422a4626a8a90968711ec1d284d5074129be53788608faf1f5c0d0448385461dcc145437b86f6120c3068b418c123bca59cc3ff06d12b763c88a8d10b62a7a551c2350d5b40e43ca44ad895a005c0098e10895b31c400d8c5686f71824356869d06b618a42ff84830c6a01945bf8b7d06f63ba430383ff154612ec25984ad1c2e2b7400d843321ee0e7c73a83a507822a340148c7695470ffc5be8b7f0d3a1224597854908660f7c1cf8859074a0f04815892318ed0dee3048b7d16fe2b9c59c837706f60dc45514b398c122df45bf8b2f8d3a122424384f30ac92b9e2198a6295bb15942f884ff15252b5e39c873105e61d7256ac2f90eb92ab615387128907182430684831acd2aae2a4848892bf15bc34e8488929309c411a44838d5a1a741ad86290bfe075c31a80650c12257c3038aab15aa0e9455689490066120c87b83a31d2a13cc1e9846f0cee079c0dd8a55101d120e20f843307360f841e985490a76120a56ac0650d3a075c555839f0742107c219844109e622f41f08bc1177e152456a4aad8d3a0d6c31485ff0c6a257c30383a5155a04ec1d184f309fe25245df8c9b0782159456ac5f1096612224a4c1d712912ab603281d71556107c2198441073622f41f08bc1177e326c2a483c3155a120a555c90711a5257e34e835b0c5217fc0eb806515aa257c555839f0742107c27983dd07c20fe42a4848906f62b5a555c6290d3a019455583bd07760dc409d8489160e159256bc4b1160e10cc314869d154643b43c2873092bf1a7442c885d10c240fc81c879f037a06ec15a81e7033a257c0d18191048a09046a44ad58c5222d46c446ad8d5a2b0a4afc24b12be08c2542c39f150a0e82569c6091f952b1e0de87e18fc208ca561c6091af92af61df83a0955f0fe481a4aad896617c2555c41f07360f842a48a92954f28d41b44aa5896a1222551c39f08820dfc1cf84b1095610cc2f84a9f91f60f722b2c55f0aca17c254cc60507012a5e25b848695271a742454a9188f621bc435885b20560f7447d8360951f0e941cf495b92b611fa546ca3506c92a2e01480130f292a261f0908508f92a1e31488b4950b110428a4a83805a334a540c0271b4d29ee24c847a94e709c451f4a71a1fa11ea537c79f037529a601083bf2199299e14f881094c70eec1cf4a5f80460dfa52ac015125121a64348872949b414c0dd4a478246290e00f805a92930ffc00e83651292210251fc24b046128de0af8024946b40ac0034a3183ae065a517c8ad0ed128b615a881e945709c41184a298dfa1aba4dbc9ad136d284e08980130052283e07e87d10f292826013879894071e64410823093db05dc04e49d7834206740bc89b985460a2a4d6c2c9135926de34886290e721cdc3b9874906a526c61268230935b0b441a949ab8a8a037a4d0c59905fe05923b8c7710ce526460f9819c92470ffc491498d83ae25a24b9c245046525c627184e71ce125be23282270d1925a60d480150325259e13781a092bf09bc116819b0346064247ac3e109aa107c1d146ad8d5a18243068d668d5b1ab430486cb11e9256e842903491271e440039021207e06f40cb82b5112524be0d1819c91ef0e7c437841f10b60f8247ac8f71a4618a403281d7120e234c47a894907ba1fec420841f032e0e7c12283a5114a0d947b3492980521e6247bcd230c5201941ea847503ae256c071892912921fec47b87910326065c01681a3048a067445282011ba123de00888f7077e24ba494c0e306ae11d41fc89291a92229412281970ffe1e64016802919b630e4033905892bb412c3ff495b9a1a23546a4494d840206724a4c0652042216c44381bb07ba19040f3881291af092400c88d6925f0e7c1d0843308821454496c5df0a66) (q (ReplayFast.packedGroup 6 0x2f6a043c5f30f121e0c33a85f5056e185406880a9010e0adc2fa861503ae18345c240878bb617a415b85f50be6185428881e7010e0ddc3c487830ce610fc20f863709c6139426e8b4900c200bc0dd88090f6a022431c8313012d18e615b87870f060c4c503860f0f410c4e189907111c61fcc0b846378f0617cc3c486730bea1e144fc89fd0c7218dc4f583e30e6227dc38d87d48c730344054c60d1839021e2f987890f0619d43c287890c7228043c38a0501520adc2fa85f30f0617a42ed81e70c2a14444fd86cf0ce610fc5a4841f010d18e630580c68c2b1e1c3c185e90bb644ba063c0d1018e304a1bbc2b70be640bc5eb860b17fd021e054802f00c21e1c3c281bb140a20243da8089010e183430783130b5e085422f8ef309410c3603783f48617025c31b80a8856f17cc15b82e580de15b41fa42b78bda178c06885f5056e0f8c244837708390ade2f9813a851f01c40e6427380e2073a133c63713b503263c487830bda176c06482670c5219cc4c7844884cf0324172860b17d10326172827301920ca418540c984e60b94064899f0615032617282731822178c2ed857317f6184c5dc80d1183e0e943c487870f0a176c1a78345067a182430886150616025c5508a95136615342a5839f14761d8c22283a1174e0b6c46e850f14b6447c5b9817d056e262c0a5873f0d46032452081990c7206d40f089fe81931e243c3834b068a08b40738a2712b2032413342738c260b941d287890f0e1e0c2f485db107e18a441d86750d3e1a4434b83a10a2a1824308861504e626cc0cc8a4084e7038c3c4878706960d143088097061a1d9446f882704e60a3c1328a26907f1a7441dc35720f518e63c487870f0a284450686370c720e7c20f87968f1b2c4c57581d715dd1746011838085cb1844172861301a21e243c385ed0bc6106453e42e585ca174430880d10f121e1c31e8613134e27fa2e8c6110f121e1c3c285d08d7b060c17489248d5341bc1f2467f82e20dbc2e942e58c221e243c3878505ca17463098aa085cb184404b87190e360b921d9c4d508fd0b9606887890f0e178c2ed860b0c12184c5f08c1d20522a520e0c34f06961742068ca3b207603445f781c105ca1e243c387830c12184c30886150cfe0ecc5fc467f8bea17e481d80d1172a2fbc0e087890f0e184c3088615135e26cc34d868f15362eb433f8bf481a303443548a3b17391aa606881c10f121e1c82f86130c2218544d980d105ca1e243c3834f06960d1419e81991476267c5198b751742426c132824b144d0ece37981991365034681d81b30766180c0684685803a0da2185c30b18350ece31083b30d0a107c17281e70f121e1488089a90cb11a9e3c287830e621ccc2a482b520c11a1654781c0876728ec53682e503ce1e243c28621107e440432c841f07f207443cb9042853309440ca41c1961628ec35e903b0bda17a42f185db038218845248c2305320ecc5fd8b9517ea0aec33f81510f1a15cc1ad83290d3242341e4467fa0760b943c387830cfe2fb434c8a6e8cff0a6481d8bfb05760b940f387890f0e1e143c1867f0de61bdc2fa84d50cb207440dc880f101a412c81c847b04661aac3548a608cff066417243b38d7a18845248c2305320b940f38a4b076619fc342819902a11a161378ba9174d19fe611829903821e243c387850f061bcc37b85f50d32135432c865703a20fe44d181d10456054441d867f1816256c5d0467fa0761a145b7867e8d0b1e1c3c28553142a295c3538a588767292c35e86211492308c14c822b03821e243c387850f062edc4ce86f30bea1a6432c865703a20fe44d182bb0d0a0ecc5cc822d142a20ec0a84a158f0e1e143c18a21144638c451249a385ca079c5d380650376203c42f8b6f07b92676172819914921af43108c23053207041158bb714960d3c1a28151133a076c4d1499d84561e243c3834b068a09945c3824b142e267430c8a1494971af43108a4918460a6481d85e30bb615cc1ad869917611e363c4878d1495308e115903b05ca079c3c387850f060d1419e82b505b61a5c39886f10de615242b784d504de411c5f68b99175301943f34a498c421af41a2833d14922ea46494bb18bfe29b63018a6c97531e143c186970e620b5c2a482b520760b940f3834f06960d1419e8bad213601940df880f10be0f845b7c41f107d2a6e17287870f060d1419e899f05b61a5c537c1990de5292635e862105322dbc54d903b05ca1e1c3c185e30bb620fc53783290332267c2b98bb10dee2eb42a9839b149129be41f903b05ca17b42ed8a6e9717182c5d44b6f933e2ee254dc29920760b942f685e30bb605442b98329107e29be1008448838318843c386010f0a1a3c35f848d146640ec17281e70f12178c2ed8a9b0cae0fe44cf8a6f03322e2c2a4857305320ad40e08b6f175a019482e9034838340ec0e08bec97171e1c3c2868f0d7e12343c18345067a1cc416d815118222dbc5dc4a6f8f0e1e1434786bf091a2e645b78b8a8f2f01943cb430b8c12308a0e0c62305ca079c3c487850f061804348830b0cae1ccc39881d103820fe42a48b99206a01945375031803a40c254dc35b14bb18042ff46bda0be1af430189afa0760b940f387890f0a1e0c30486210ce644045fc8659083e26a61fc806503a21e5e53783dc8d7b1af482f471d8f2e) (ReplayFast.packedGroup 6 0x16e424549f187520d9a4d4c06903ee18b40a9c9a902a527be2b58a9293c307bc4efc2270339277629a830c93b70f84842847e936f189c2ff49b58c6207e480d49b3854e315c38b86e314b9210642089af90b6441a4d6c5890829269e0ce89a7039d26a60ce89a783960c54151899c93470c7c083899f8b7a05f209fc62d03f2267c4d18319027e05f40e581a1033a09e44ce49a38c5a07e403681ce933f17042e1867a851f18cc147499d843e0bbc068499989460d9a39fc189031a1cfa4cbc18903160b4c0a34995831e263e0c4895a92df253c1b4495b83ee02724acc0610f39253e828847c92730b6c0a348998046036a44bc18f031206344a7890300fa24e241fc6a1090d20f60fc81a0907714cc404c5b90275201e3b686f08f6b19d433d896f03391e5e2b583f48f1b1a7c1204139803a04e23c4c69f047d1e1e15387168f0b1ba455647838a6e1c523b1c5330902145238dc2f505de0cfc19a824105151a0e2848699090d194e15887168c7b0404097420f841e1a0a31bc5bb0c6d18ee03380a08c6f0c8437787768be3103463b45e38a8a0acc09945db8a6a150c08645658a8a04ba26fc64b0d1910a628783a28707151438b437382560f1c02b43538b12163c244434f896a038406d82ab210d0d2e13d819e810f021c5b64345810e26da19ec087165d0cae04385648627021c4d6430d810e137a185c08707050ade04390d884d7021c86f4269810e20f2133c08721c1077604390c88277021c2f840d1810e0d4a04bc26b067e09a2043c097010e18bc38c8312818f20048194087812e021c2fc902f018e410a064c1d712b1031e06380c90576025c04385f9205e03445c58bb281a3021c2fc8097205e1a6c5f382b6818f021c2fc8097205e03440638be10c16304a063c097010e17e48179043010e17e404b902f147603441a7834503ba04ec0eb80c70c162dda09dc0870bf21e243c1867503ce025c09d843f205e28ec0648345067a06e4403880d112e1e9413383f90852190c39e830b05b6278438d89dc8617021c2fc8097205e0c2a133c0870bf2025c8178a3b01921e241a2833d061a1524393873d04ce0b6c185c6950d362f9c60a426784ce277a043c09706b2021c0f0c62b0bfd070682588b082a3007453a8366819303245f480970c5640ba064c60b1835025e04b8809107e03441a7834503ca194c0648151038203443c641518ca6002430785e30f0e27bc18585db107605443c4878320e618a433a841f0f2d070632980090c1d03262f1904f02a2021c06887890f0a0d3c1a58345067a1d8c581832b134e07040f08b0b0c6e03241b9863d0c7626d21b9c99506e6265a329c6530f6a413a41fd04f010e20fa427c495113120ee3668ba48faf09bc26a892a8f431a7484147658d2e420a38ec56f0291194e2f1904f02a22bbc1bd883b163d183e31882d90399025e04b8b2285d70f9417580cb0fc917b60f387d68bc7034487c809701a2307c2edc83b209d0c2e18589f288270a7c298870909420ca633088be812f025c3b241e1810e1234427885316361264571409782a2025c2a981e1069e0d2c1a2833d160507860f08b0a812f2c2c38c85e30bb6025c2b981e18652413a04bcb0b01a21e243c385ed0bc6078420987a103c22c2c0d981510f0e1e0c307898f012d0ece1f0841f07660e8a307c1b306160ffc38c8345067a182438e8c9317990786585904f03c2183c194c3290c122c7a0f0c1b301a20d3c1a2895b133a20240f0865292b72c2c3c38783012d183e58587870f06256c04bc0970c1e2a724add04f010e0fe41958b0b036603444ce895b091a0e140e089a70c6e1e344cc499d961606cc4c7c71901a20d1419e86090e3a324c60e495b8366256c38c8345067a182438e8c93181d256e0a88065209e263c23c84d50746107c1f0885d10c21e943cf871d056a256a4c7c86f13160ad438e498b919240844adc1bd0c7a1c9a3cbc1e70f2d256600a88c482a3054457d8bee91bf017c3cc415197de1e243c181510cea18a45fd85f9034209bc33c8a3b172a021c3c38345067a03243048bf90652267c3788bed175a0b6c26a839b149e44120a8c08714762e541008b3500c22fbc06481e70f0e1e0c2f185db068a0cf43048bf90652267c5f68bad10762fec2b982db057605440df8199101e1bdc379904b09aa17e423f813b0736293a41dc08710631a5c41d48278c62406a404c0d10bda178c20c47e785761f9a353c1d71125021e04386a715fd1f56283848a8dff0b4c12146a78be61e243c1867503ce19cc20f85f50f0a1bfc39986a705b22bba3d0ca790c1e29da329c7890f0a194a37fc6ff16461d8c3028b1b01a22c4c0688345069e07943c487870f0a1cf458587a11402183c50247a181a21e823dac06d21311bfe06880870bda178c20c87b50dfe2c8a3dac0d1068a0d3c0f2878513e21e8651d878c8dff021c06885ed0bc610644f985f30f121e0c33a81e70ce6107c37f876594762bba3b1c34f06960d1419e8af707fe0344589473f8502042231cc019053118de57581a91569185600e83648bd3430441c44e9951e0d9a26ec49506cd0dde81c8230810f28ec0434313a05e13a2043ca6b010d0ade60c860d17b5021e15b85f50be6021c8178a3b106218543068ba4810f17cc8178086815317dc0074087810e17d415b861517ce))))) (q (q (q (ReplayFast.packedGroup 6 0x68c137819aa203182c6e850f9832a0dde1bb87fca1df162c3aa50eba1ca378c6f0c6091bc14396306860b1be143860e882b5051d437e40088231779367612582511b3943661258bbc8c3b40fc8158877032a0d9c30e86ae9bd3182c6f450d58eda1bca868c7ff219720845decbbd032943262fa86f50de614e42dd8512a17f210c8248a58977b068c5de8230a163182c6cf505f8c1637ba214c289183a143c82f84288ca717d4144876d1f96067c37984fd0ca5428e141823ea143006c84fc875108e11ec1c68366a13b0f041cf509b8ffe065284cc4c90a7e0362848c5870b1e0fd2847c6d30d5d420606f883b8222010227bc4f7090d1e5e2b5879710760fda83cc587027541de81f8819207941ce1ec847c89a30b4c12044cf89a2177c267506b8a0a121a5d0c2bb03ae2e545d0506989aa09bc37d86f4a0cb0fe4342505f8ce21be282ed087211214e41ce505181b2423c0704a678a92299a827c437144b0fcc51283f694cf0fe41fa49af830a299a481c3151205222e03189ae8d7b160c35e47eb8b42222a0c3c1870fd517a60c285e8974f113c5d34b6596ca2c1a4d3c9a70341308e2308c228c9f1034327437380460dca252c44d0949410e1588c14981f14c46074ba58c4a2e9281dc6050046131c866502f8d42122a5a9c62d16a51c1e29887068c7b0a9431e49a9935228123b1c5b10ec51e5e3178796932b01a44ca413f831204fa4adc06912b53f2e34b9078900f1a5c40344df88de137a708c06d1f952dd63198e10887301ac21c4327864e2dd2547c327151d265e0368996a0531504329438385660e0a3c2c5370f09183e036860e8acb0acc2b242738c6609ca602c5431809406e35082429de71a84120457f8b2615fa775c01707620d9a718c2af025d386623380b29c2301c41fa4c9386ae17fa63bc90f047d308e2f085e708c60e041bf86050999307e0f981a0983b0a240d04c1b8a5a185c3844c198b161d6260ac53d0e2d304e10484a0982301b40a44c0f853e1c223f5c2e1041a1faa605c6cb0e292ffe28783a097eb1c845fa4bfb8d3a17fa5fcc62114b92fd6183876697df1db439c4bed8ce2442a5f4c6990a0a122a57dc43f15f5299e2988a6697cf06240c5814a93b300dc4ec4be183f206725edc0b904a51c2e460870a97af198428d45e98efe0a7c29885e90e112f36141910883cb085c0f2490b8b12242a5dcc39f07460e9426a8a6c976f2edc70c84971dd52ede24a84991c212ece161824097630f4c23784690cb9292e5cc8a4a975b16c42894ba983ee06725d3c5210b4a174a20dc63308352e9620683f49743075c57f81bc973b0a245024b998742118c1d14b95a0a6065a131c2f504c529763478a5c97270fd423083f696bb01945ae4b8b8c461a443a28736970f00841bf4b85893e14e40818337025d2dde40e886f046611f4122848d01c12dd62e1877696e7125451447a986b21ea42b685f909152dbe12082a104852db63178ad695270ef4866483b88c21a741a9869d152620ec2444b33892e11f2591c50507452bee31583f6931f1f243fe464f8be216cc1fa40758c9e01d24bec63103f6406a327c05f03c7063c0c48201013901d64c784750bca177403a85730312062c02f8b0b05b2051a03bc60b160d01d603a843f0c9d01d657d898f0a92017c5a4899715e20e1c23a85eb0bba063c0c4818b031a051c15a8adb1646144c57284e5208e078c03a807703f225f2591c189031a2c8c13781089647017c0c58189028e0ad45a4899715e206345994afb8c9e10dc57c464f831e062402f809f1692017c59185ef069a2bec1f98b5303f2193c0e54b65874a0ea41cf8af896a707e433b4b2380be18cc5918b4995da018456d4b3589ce411a599d04701eb13540854075831e06240c6807501ea078a597c49516c92cae0c4818d05120422591c18f0312027a4c7cb13131d2c7e2f5818f0bde063402a805d00420f2221cc18f031210e404f4b1b8bd617bc1e9839e96270d241a1834d067615b45814b0b961601940318b2a96172e4c0308b3295ff000c453c8a70465263e4c78afd00c62b6a57dc1f90d1a19da4c7c98f15ee2bb24c7c18f00be263a2adc189031a156a57bc06515f92bbe1a48343069a0cec581849715e52bae0c4818b028d2b8e34a823e956b0024556c18903162a8615a8146953b123412280dc95370ec41d48ac49483119c520490f85520a840cf490381a20b0c14541e3921e039c48141df83be0d040f149af805e10944d78790952b016c02a853508e204ea28dc21508be128228bc51b0bae145a383c29f0e0d2a3e2e1817c94fb17e453cc1a1033e08fc121831704320aa412d80d094ef14ec29983a094eb13fc1d14a6f8df21bcc27c871694db11ec828836694d70e8c33b86790c5218da530d0b116a61a3252dc62b087e0fca142c28503412966272847a94af0a940cf4a4f873e0e8c29a851494970f4c1d04a498b161d6a520c21b012602ca51dc5bf14670c843bb4a278cf6087610e868c944b0e7c1d189dd8b622772511c73d0d6128862a98a88942f18b40e54a158b2e0592508c59302c928361d88364940f14cc28c4a0584020682500c58f027527fe287810c883701c41f944178836178420b49fd8de61be429b87168f671ecc423403d80f600f24fdc2af021127e6089804093ef154c4ed49f38b66) (ReplayFast.packedGroup 6 0x7453651218c5e44828d0c62f234149a624686c6a4cf1e648cb41fd850e07f40d0494f8aa6253c59c526589c611ea931c60b1ea549863068f5ea4bf18ac3d54f6f9eea18247b748cf8dba1b5c4678234a44340e43d2823324421c9a59ac271166949760318d44a4b7189c0ec82c7039949663048de4951312545445257888a1f745028201240e0e7c29a910f07a549563048f7a919f233c3945253805a49460318798a39f006c8e750838d22420a897c4fb225d493e0168063247149363568948a4973b543048ecea41f007424a920f240949263a286c6a48f00a408980fca48b00b43ce52439d7a49063048eb4a47f189c52e47cf8f9e08c290bc2490462208c90b518b8bd61794264918a9253005c494523da35e08d25dcc24b245d2a265448bb8a477125490252398aa623d63ce90ff10c223d28abc49522ad48de03282bb154548d62a982bb20c148ce43e84f0a46301941f0505b874a416a544c553083e2a22320c641032548be4008823032e4386870823286ef0ddc8cf522da45a1e5254fc065153d48b63e880fea457139c87f5167802e459a3d9c01b0f6548a60fc862d134d288e1268a2293f300a44fc522780ca018c6df5225888a08045358a04a39f00a48e752238d8e1afc1568782a09f18ac82752218e7648825fdc62f17f5488612286c69def093477b42998532487e4009216a43b17d428786f4a43707e441e81cb04de074446d521984f2448a90bc01b092e481290ac671074540a61d090290de9484e5f1822e953f2a7c8cb52119b0218046bf41bb83ae06ea907c80110464362906c4a31c45473e1d889f8973f09241198b9f1032068c8e74a9f87fe2a7a8c8c799232141ce26a849d886e0e8a1d7c3af093a0d9a46bc26f11ad0da60019117209641cc1b45203a4064642905c50b241311041d151218ae20fd23a5c5f50be61db48908731088210cc3a5813a83eb07bc0fa518b831a0d0c0c5834904ca0372892c6130d5d232e0eb88ca83eb07d48924c438052310a31dc44504022534903918b0c75481e2228201129a18ec028839e90d321a41b4520590ea211c8ab5203892e006c8ac52018d0a21a6533847c885721a421551ff89c220428fec02d12b147ee27c83a0a3f313e489751f7893211f28fac60b1ef5213e272884e95ff074415a8afea3e710941f051f18c163a0247cc8f911ad47be31a8606a3db0aec0df51eb836e08ca8f4d04b21a1479e43c84a6a3cb182c7f451e3803a347a8f0c60b1ae5477e3058f3ca3bb1a8c30351db892a0e428eccd1b0c0634928ebc60b1a6d3b763058edca3ab128c30e51d38c0a18046ad51d18c0236228e7d03f233d47363058d7c96db102c5b651cb8c163522747c60b1d1d428624b83910f3a42828e4c01b19cd471e24a8a5887230e5c1c88a6ca38b182c69151c385f6073270cc2251c313396682801b19c9470610087b4a37f01541c7805aa35b125c8d651bd8c0234928ddc76d0f6946e63058cf4a36f410411951b5849233e28d9c24b21a146c63b681f90f6938a612582491c5127c624a89f0a35f09bc41e51ad892a38a28d5c497214138e600c8e38a353182c7924f198c163c628d3c60b1c493abe3058eaea34b182c7a251a3899203728d0c57107ed467e00c8249032946762fa870d0de145be00a916ea33718347fd51998c163c128cbc1d70ffe203c465c8cb206546560eb9022903f207c3585193803209245d0519180320924868518f80c23c92518c019049228c28c6c1a1054606728c5c2252305462673086051c752e7e0cf8b9f0339461e1379185822203f23e1c1110185054e2f981f702a61f0a8c1c19d110f068415181b08c83221c32051818512067a7dac60b1f693d9e3058f66931f00641288499131d45fe3068ddc919f208c467509b94aa426a8bec95d0c7145ee00c811304a212640d4898f8186263c31c51798c163e8a85fc3ab092a42fa8bbc60b1fd542fe85f8366a2eb0b540e651738c163a528b8c60b1ce938c67188058825b0664096805498cb00ac0188c64a2df00a4812d025131945b624b916b803a06a43d9c02902260ec477587b3008141d63008a278be61db45139074875b00c400c83ad035227e28b4c495092e39228b3ceeb005228d28b2c6091df20a0c5025163806243f452c4ddb8c16376a8b0c2750341457e141883c825b04b4097854300b145762ea85df0a25456e3048dfc953f445c42f8a9f0c29456688b904b22af2d0c1b351558a0e0e828a9c3ff15b945462fa85f30596090c18e81cea29f099417b80daa29b0ec40d48150a297075c4625149904240f28a3c53309a545160188798a2870bb4132461d803a18728a0c2830335221e44387faa1ab17d486a513f863a021a89ec3ab02a144ee3568232a2730eac5465137850e07fc0d0482584de209289ac31501a126e60d089b9033944ae18a912aa2670cd41a0833f051644c60d8819ea25b17d4896512f87860e82896c4f314ee121a092c123024a04140cf90cfa19e0682404c3f7172620224fdc27913f6067a895c3170341449689280d0a25317842f384d2a24f1db4398512584f6448e0d7819ea24317d42f986730c8e1cc288ec5f30d1607cc33b5115854a04ba889c32302f9443e219868914d5442e0c6818b01b144166e886091bad37566e08da18c12371a6cecd9d1b4209246ea5103846a)) (q (ReplayFast.packedGroup 6 0xbc3cc49b78c0226da5e5c62306aa42325dfc60114a12b9607a8ae48ecb06240c587648f4306240c58067028d1d962b68b628c97062c0c6863180460362241d09706ae0e843b2863101ea0d2419d883d05161bbc24181f90c96072a3b2c0f50bd617743b287a096f709245bd4bbb849643e23d0c7a10a291cfe971803e81eb03d439f8af0970306240c58b6380de05225a7c54921fd156e00e819481eb2d3c07a855b03120634084828917b124e60338938969f03d40c4818d02161424305860d182d0dde1248376968b06240c58c1096570d0c19d8be709121a7416d4b298312062c02f8ab580ea052244cc18b031a12e444c46ad8d5a26c244ec40d061d1f5e592824916511efe24a913c89d340f400a86ac81eb03d41c38b2b0bd617740c4818d168903d6274826f01e913a60c4818d021103d62748be50312063407a87be89d32ad42748b550fae2f9411585eb0bba06240c6800d25d6042c26a851125e22f4c44e8bdf0c46297244ecb4f113a2eea5a7c00d0c0a435a274c7d717ca06240c681090216303413784d521b6442c2748bcb0c122efa274c7d704562f9455a8189031a0424606810b09aa09bc97792eb19262d3c24b9217003611ec43588752056208c11a82b517ce2d8c1f684e896c72e0400d849716722bf25a7c22b25d62da45b192f116b20dec0368b4ea5e3002438052ef84de1efe0c4818b0f7d442e11581890316442c3dfc1470f7e0522885c6050bde179400492eb00de0e146498418a1b706340c4810b09aa0424137822b156a1f5c5f285eb0316179424684cb08f621d44118235056a051c54392ea956b2f940c4818d0212042c13784d525de123486d847b048a21d48858823156a08d2977c1890316063406d80dd001209141188821209611fc976c54902911f5e5f2822b031606343eb918b0046036c885848d048a436e0c4818d0212042c13784d510e11f5e3eb8b55181a436a3ebcbe5162e06240c681090fae042a419c43710652f965f28bd4a5d701b496e4be5981a2f9296ec18903160d0c19d92dd05b64ba60378146a5cb1a6c97252e78bba06240c585e5001a0d6c2b98148a5cb1a6434b92dc981b06240c6850f02152fce5d58b59049a2fca565cacb02262d62593cb27156e284c5924be5981a18245fe4b3d8c162cf25eccbe50c122f62971c7af0f1d4b8616b856f17cd4b7e1ab907ea5bb17741a185e506760b6c2b98be6888b063c0c48445013d24e60c4818b06860cec38e8938a5b717ac2ee86a10a2a0e8a47cc01911f14b662ee8189031617940a4814705b215ca96bc5ef0bca1052893c697224d468e3058af8847317ac0c585e5031a1a5411c86a123452b4600d8ade83b70d341a181da95372a6c56883ab17b144e60159138a5ab019481b901c8767412c42f83b2a5a712fc261813a905320a438452d1983e068419180d0a57b4af4097405d94820172967c283183d4b363ab875d0abe164495452cb8e2a1e0c964c53d090d4b1e0d681f103394b160f9819d044e29aa961c757149244d43ad52c18cea11043bb52bf85564a9a95ec5390a7e121a95dc69b2145406629a9018a573089405b52b78a66164409d50b78b561dec10a90b6a56b1bd43bb4a9989962a64266478d858a1e32959c08f0339369e2508da70ed14ac61ac85fb0bee0d5432c865f0b2e11ac20a52af85f6076a8bac46d082944fe23b8556844308840ed4b9b843619e22ccc5990eb90b5623982d4971b2e343058b9a81af08dc81792a901ae052c0a680671345059617b81649423052c17b8a10a26b12cc952479b854a1e6a83ec2a1226929e634a8a7884ef0a848ba913f20f9095613b8255047d0a160ff8284a55b1a54120479b8a721e6a955c5870b6a04ea4f0c62d13c219d24b8c97109ca3be2954c6a1091120268488808a127424c07f51c380da470c0a352a78d4208fa0e3c2d300da071a40bc81711c90b5611480b285970b2c16a8776a54b1a4c24452a38d221b1c35f8541055a1c523b8c4410ee14a86089801301854a7e27d813302111d6632d865705fa16443ac529d900e1e1c7e548098a662022893c629224d4a6e2c385330b6204ea4eec9dd219926ae4d586c48e47154c39143f7972643b41fb49dd870a27742445299892a29b294bc1a321f1280686683810a66280294ac433073d4a4e0a385b702994a460af80daa41b1254906470186b21c02947c49510d14a365c985970839034e0698a14a2cb182c8b24bfb86b22fea4fcc01313f11e5e31787968f430d6c3d0528b8d32428a8bac63122e94a262288c128c9f189432740a78042029a54bc693152d44860379120a34301bc8d0525b80da496a943c549029d495e1168bbca36318246944483a362120a912d225129a495c942c22714c1192e325867499271a4431186011925120e31881f9107a067424187b4a36318c48d8528383f218b441e86370f6926a64ca89a8a5033f0c3048fc6a4ff1d14398527d8c123cda93dc437073d49e6654801f1c8d01a64ca8068a45f044406f5201892a18cc900415386ae2112034c06902a541a624a824b0d5e11ec834823090d321d44238868a40301c400e824b245e21d44239200934b0d644d250af8e8a42ba78dc60d1e3549de2718a6ca4eb18347a152738c1a49c63058d8aa4df18343058f50a4db3cdc935c6091e6547a68f48b3294db) (ReplayFast.packedGroup 6 0x111457245e580da2bac15a8997031a03940c780a710b203ac5a88799104248f21a1c0e501e2226456f8ae516160d0c222ca1304de0634072818f014e0d241a6913086870634072818f014e2ac211bc0eb14b61e42078c0f50bd6177411b851301e205a6033844481e303c40c680e5031e03d42ee85eb046e144c05385e50ae6192c0c4818b10b205a44c2834282d3063c0c68905031224ec07280a70d962b941a4834d02d605a403e807b12a2251c1cd894b0cd219c44aa895720e223843308835036224f24adc48d1602254e07590fd08f10d0e07590ff166d03c62ee85e50ae6192c0c680e5031e03d42f582370a26029c0788349069a0a0c89840f1831a03940c780f50bba17ac11b8513014e17942b98be7056a2b940c4818b06860cec16d806d0472296c5658953022603c45678ac112c6039c823495381d6063c0c48b5b21fe018c4ad8b2481e32b9408980bb017a03c211bc5dd0bca15cc5f38343067608dc5ec82da846f06344a98ae5031226240738a39031625b411b8be68c972f9c57280f50bd617741a4818903160cec0c6851512a626244b680e714720a2c11bc2370c96287c05d8ade9537180c8664979884a441a4b7c0e506aa0d0c2f290d7224e1814499c6030eb923fe20686250cad192e32580e487c72b940188029158908e6072889925b103c6567904d158103ae072818f031a03c400a8b0701d62ac2078c34906860d3419d90a881d7029c8d140e58bca17bc072841d01e206240c5806f01d605243b290fb11fe2a741ac85eb031a0f8c11c85ff0c02132406d8011003e25ba1f1caf315a217942f780e5083a03c40728189031601bc075814907c601d454e876506b203d42f585dd0692063c1a1809f12660e8c28a8a5d0d3609b4851493395ca24cc018802d166124ce078876515e603941fc8a8d154e25e424b8bfd075224ca4bccb5f07522d524b7c0e501e20f8c0c7806f0312027c03a8af307f217ac2f7885907a62a341cf8a9a81d725e45508af10312062c078806f153a051c15a85e50bde039420e89790a921d941ac8ae5166a03ac8c58a5d163903ae0c4818b01e201bc54e8147056a25e42a48ae5166a17942f780e5083a01d43b2835915e60fe42f584cb15a203ac5b48a5d165e25ba550cb1301e12a7607880e50bde1794312841c94b7063c0c4895b10b32164572498580be05224bcc18903162d8c078d2d701cb2bcc60680f12242039242ac4e5006243fa072c0f112f203942ee83490312062c1a185ef069a0cec0ed8aed15ee2bf456f898516062bbc52d879d10ea211c8d5847d08f60d9c57c854909aa0e940a488550739296e5728031005a2be431d8ada930b2b940c580f10bd606242f2871d12be019c24684d315b625040168a5a81cb03c4572818b031a25e40ed8aed15ee2bf4072800900ce036406d8adb048a1234016898525c215bc5788be7056a44ea4c2c0f1130a250452dcb5d161d03960c580f1069206241a1834d06761c740a38985056a25048548b0f07fe075c07249858bd606240c585e5031a13248c580db001243ea4bcc189031601b438e92d8928318048574859805200b455b40f190b203c44cb8aec926f01ac52d485990b22bca042c085208903965728189031a06f44a0897901ca203a499c76517a92166606885915b6078e03381e290b32b948fe8859126e24ca4a2c1d1176924de0308ae5005a1e6440781bd126e2c3c0eb8ae8926f189449b8b07086e468a49bc06f07e524ce423886100c206cc078818b031a4b9c5908afd126640d41f083ff083e10945878af90c4224dc2ff8b65163618041b38b17091a128c56f801f01b524de07a92e525b524ce57e8847031e06240c5818d0a92154c0a48b0100124aa42468367074a015c5588eeb160d216657480f1056a2f9c47f8aad00da1e845768ef315e61d9400482450d420d6c03a85490316063400e8afd15b624cc12e80db162e1234240893707c2216430e8b06926f107c21283a315f124ce572802d048a0d241a1826d2046075c5df8b0e91ff2f9c2ee818903161794974857281e306240c58c1100da2a8447f80f10eca2bf220dc23304922de2078cc1115e62d1403a854912662bc403692d9083603c44a28c0d126d2516572818f031200a40168701003e256c55b4937831606343ce879910ea208423e8a9d046503c62f585e5099603ac5a58ae5031e06244ad8b25005a007487f84e5086e2d52075cae50312063400d8b33092e21d4411879d046a03ac07889369267304403692d916262d1247fcc1100da06240c58ab515e6303460883d515e62b940c7818911fe0ffc4998af1046a20844ad8799005a2b6a499cc1125ce2b941a4818f03120d0c1a6833b15e22c3c1388b1d12b648fc56d8b17005a1e648a490a891ff01b4572818f0312256c84b893304e22c7456d83d500da2b940c488ff01de039c4c2888b15f2141496c4933831e062455148ff831a063c47f8189126601ec0fc89449547256c57290db005a01b45519096a1b7063c0c4895b00da062c59682351042217c97683dea12f2b9484b8b2d248a218284bc3df211b06240c592ec81cb03943cc4c17803243fa608d2dd12720d0c19d82db17ce01d45728adb15e22bcc5908aed005a2f94606c01d15d12f9615d8799101e20840df8bdf97c643125ecc06d25b1285e0fc8a1697a7))) (q (q (ReplayFast.packedGroup 6 0x83601e8a7c83d300f44ce41dd807a269a043c03d010d076e01e8344831f00f419e418d807a0caa0c5c03d0625062601e830c82ff00f4185416b807a0ada0b4c03d21d904ee01e8268822b00f40ee4113807a04ea068c03d01a103de01e83a30b662e64243912d20f103d635b853d07061c5c13e810c81e70a240cf86f505621adc60a40f1802e42fa075c06b15f50396033817b17e1021608582a5026501ee1df915480ef0d5430287aa80eb188c852403d807a2bf40378077211a01d201ec085160201ec01e83f9165203ac1ea80e500ce03c456d879d01ee21844bc8af881cb01ec1ea8ae5010a2c04072818f031a03cc57c80a7156200a407b40f395ca01ec576803d07f22ca40758189031600c43ce886125da40d2042c07b15da00f41fc8b2901d62b940c4818b0eca2bf404281490a9201d481a8031206d021607980e500f62bb43b28afd007a0fe459480eb00ce03c456d879d10c240d48838549083e109404292a881e7039403d8aed0eca2bf401e83f9165203ac49c80f115b61e744309035220e152420f84251656021657c836b073d00f601e807b932a01ea03fc9370ae501ee03d806d0312062c03f92ed00e901fe036818903164bb4078899700fe2ca45728baf09ca021203fc0eb16521e7443a80e503160634079847f00fd03ce0728ae503160634272807f80fe09145bd863116b501fe59480eb235e280a03dc99700da2ca407580e515ca06240c5876511322d140a38549056a01d401887990f3a2654410886100f601fc079841b16b103ce5728b450a9201d40188b2901d61e7443091f280ff01d459491f3175501ee5728b450a9201d40c4818b00da051c15a80e51132265c59480eb165a451441087d7046500f603f803d00f62cf4598407b807a01fc0788b2901d62b9407a85eb0bba063c0c585ef15f22aa408a816b00f62c0428984e502d21e740ed844915fa212c44b842511160e644fa896b124e117429786bc80f72be45768aa901e22ca407580e515ca17740c78189031617bc0c687651132112457e8adf084a03cc3cc879d0a92203c430814b203a0ad482281bd00f624044848113022e0ba422a8884822b00f457c8aed155201fc0788b2901d6039457285dd031e06240bf818b0bde063411b87651132076c2248afd15be10944c1897b01e624344b08791041a0ba42bc87b707ca022449a87a303d204541994237807a2be403f8ae501ea17ac2ee81890bde2c0428984e502d2112457e8425130d05a601e8af915ca139403f80f1165203ac5a78b8082272ca40758ae501d203e63ce884b073100f603f80f1070e01d42a48b81007a03de59480eb0312062c1c380750a92052c15a80f506920cec57e8aed0aa62c8482282d703ce06844b7828a807b03dc1c380750a9206240c5814b056a0634072818f014e01fc0788b2901d62b945808aed1562226456f811315161e3c82287d10f5e079c0d0819d04de068c01e80f881ef01fc56d40f181ca2b940c7818d006203c203fc1890316019c0a4854900ea1e8415a806715ca00c459480eb031e062404e81e7208a2bb203acb2900ea01fc57c80f709aa0e8c20f806f01e703ac07940f7831a03940c780a709aa0d5407a85eb069206240c5834d067603dc8398b4d074205a43378147218e0dd40d885ff033e4b9411d828a82d30634072818f014e0d348c140f781ca06340c780a7069a07e48c140f38f3a21841f08afc80ff01d40728ae5031e06240c680f301ee03b4498807f014e05a442c407f95ca00b40c7818907c62cc458f80670332027203acaf900ea01fc072818f031a029c21c885916921d94222408581d643fc5d7407580fe1d9457c8085088a01d4419408581ca063c0c68a5b014e2be203fc0e515ca063c0c6807f132a0214078c02d10b2029c598408580fe01b411c818901e2062c38e82d917ce01d40428ae501d603940c7818d0f1e08dc3d780a709060d0c1d28a1313f2078e13781a3033d01fe0f1807e846f03ac87f8bd4810b0394572818f031a2d542f280a700522ae203fc0f101ca2b940c5818d161601fc042823716622d545ea802d0046036c2468952846f2c2c07580e5031e06340538859046e216458580e503160634011895b01b517960758237a1fe2d6a042c0eb01ca2b9444c8b7d0ade4b845aa8b250a0a2f9c5a8802d16d20ad4926407f95ca2c2c07880eb01ea17ac2ee823700fe2cc401690ff17aa2df42b7896f0a3101fe05c8b0b01d6039457280f5031e0634053885900fe2c9c59690ff04e22cdc5a3850516f901fe0c680e5031e029c42c8ae5161603ac03f8abf1712284c87f8271172e2e8c2b7896e80ff0634072818f014e2164585807f056a179203fc0eb0f3a21840c781890c9615bc57e808507c2411403f89108c9703ac572878f21660d0c08980fb010a43fc5f540858f3a218404283e08bcb2c2c0c680e5031e029c42c8be70ade111658080eb21fd0d0e07590ff159d08de5728b0b01e203ac072818f031a4b84884826f14262be40538acf10b243fa078c1e315f22b9407280f111320d0c5a280750bca01b457582b5132e06340c780a710b203ac3cc8821046e2eac4a4823317ee2fcc2828a96846f03945a28075031a063c053823710b6265c0c680e5031e029c42c80eb00ea2b943cc882107c2107c2228ac112922c8c56c444580ea) (ReplayFast.packedGroup 6 0x1d4435a89c50d1a27444e7877f0c3214c422b83f30e1508462cd89c10b7a25dc102c30502e5013e1a0804e83130bfc17e82f912ca0bcc19f82dd0682177c2ca874f0b22162c1f287e30fca41bc50c80cb03120814027c04f016d08164b289c9127e02dc01980510c8a264a0c4c965138a06244e689c90306244c22c820501ba24fc67e8ae10a5620dc2a7855119e633c431582e4840b081409980e100120532102c03300a602bc1088992831302e405d8133180a00cc02789931226116410880ae818314ec2a180ba816b0bf417c80bd016a271c17989c1060a0bfc4b283410aea17342c0857b139227342d9830d0226272c29f853b127e270c074829f02e21fbc50c8905006600dc05b8912817b0bf417982f913820c1417f89650bb2179c05e85830af627144e6818908da11ac23089c31226273c4e3861700fa05cc5eb87f0817b112c17e82f305f20bfc4b2877f03060cfc16e80bd0fda04d483787c104a614b429185310172270c4e5893f08d202fc10289c4817b112c2f089c1060a1dfc0c18173017a41bc41b852d0a46270c4e5817f08e2271c03e8912817b0b741f240b585fa0bcc17c89c1060a0bfc4b2877f03060b741a084511396030405e87df20de42d409a817300e601f448980b5006613c44e4852902de20dc49f844f009e270a278c2fd05e60be44e08305061a0cec4e685bb13aa05d6390876881830be417e845113960bfc4b285810ed614cc4e440bd85f20bf422889cb05e6270418282ff12ca1dfc0c1833f05ba094c05c80bd139202ec29480bf0aca038c0608175122502f617c82fd08a2272c17989c1060a0bfc4b2877f067e0b74186833b139a16ec4ea80bd0a6224fc05f80e30e2502f617e82f305f22704390830505fe25941a080bd0ed1114617e82f305f2270418282ff12ca1dfc0c183410a46246c09a84f10f82114422687f489e30d0417c82fd05fe259417989c1060a246c3f7887f0a460cd42c0857b139227343b585d70a7e14ec49f89c301d20e2427886cb0d9e275439587768ed70bf417c82ff12ca15ec4e685750ed6044a05ec18311c61fcc447817308a601cc05e476b85fa0bcc17c89c1060a0d042d885b513962754367876b11c61fcc48dc17300e601f405e471382e21aa43f642d58d6a1c4a102c0e305fa0bcc17c89c1060a05c43f6906f05fe259416e858307c9030616e836f026a0bf417c80c111d2123405d80b9067e0d041028133009e010c4e185271236174c3c089cf21ea0b5248dc2fd05f20d0422a845b0feb271414ec9cf0c9a2d82102c5e70a8a150c29c80b713a2270c4e5804d0efe264c5d3829d138e1fd45208205137515964e08305067e0d040b8817301c601cc09785650bce14742a189d1138602f43bf818105ba1174492491988aa249205ec0b3122502ee05d893f017a272205dc0c10176250a0bac18108a601f42d6817485670acc2a2908686330c640be40498092422248bc58f08d2044a48ac54505661c4a36dc6db0ecd0fce0c28531111d05061868587090211ac2b9814107e51e0e1c480ef09e11c76372878288bf117c38e49119a3a34c4486c1d71ad1242623090d2920b03a408f49038d321404245431785da0c5c06846aba07241243d2823308fa1aac393489d80da0ada174c2e9021105ae2f88603174a05ac44e4901a342209c2b882d917d9238623392b89133005c61548978e5206fc3af81e706c5221628583a290b316ec33948339d2239dc1258ec08c7f075c31f48098866044a3ebc4ff02251ede00e9119032d1e860af80e08f2f2edc7738f07094638523c9d20d1e46126470e4765a35a3ca23a5ce5504923dfa3a0c21f0cb11bde37b824904a23e3237bce61049638d2276cd1b07fe347a197c59d08ee147c8f38838852f149441b4093853a1864384408f816a023c048809312e9023e4bd808f137900ee28e85e7030a135401d80bb017a27344e489c3139e167429e87810ba620e44e891112182214414f861718361bdc08f84ed076d00ee2f38297006600ec05b8740807700cc28e85e7030a167401d85d30fd202dc0ab89d9122900ee01985e70f02279c01d803713364ae448e42978a3a06143a5859d052e174c1978a64852f1fa4888815702420a5c4e0474b8a3a273414b8a648e3b085405646f7830a00cc05b86f70e3a1d042bd859d0e961dfc41b906f04a602ec4e1803712251d2e4f48037123d1d064f2803712351c7638e89e708be245a38ec03708b6247237bc9e3006e246235bc02309720d12337c56f2212035c452464b86b61a6414485090d060434087848b019e1d02318c177021517be0a482f105b517ae2db85bd205d1796144850f00950b1e16391c280970d5c1d183a10342067c007804b1496150433886f68bbb048c0854579835a06bc0684483916a24ca224c6970c522fba222c5b9070211841a144398d2612dc1a2441b8f2606f21fbd09504850f8e06c80db048a1234438437580c610944fb4345868a121a1a6c243047e44ac17680d0869317d43ea850701ed00f601e8a78868b00f44ee4343807a280219ec03d25a50cee01e92b6866700f4404432b807a0fda13bc03d04ed0c4e01e92aa861b00f494d430b807a41f2174c03d25a10ade01e9228854b00f451241f5807a07d213ec03d0e9509a601e8796847700f48274239807a240a11bc03d1529)) (q (ReplayFast.packedGroup 6 0x2444df86d1040b303c0c4c8b920de094a090c29f030620e44d78a19042a0484221891282ff169c367888f11c623043b387030e321a8c3aa417585fa0be401a89c3015a273c22d804f0b220cec08989cb0a7e169c36785e9127d05c618385a70d9e439a0b7c2fd05f200d44e180ad139e116c027813505fe259417989c1067e0b7408985950b2227144e4835f0a4e05cc4ea86711376304c45487a3105e055c1dc80b9017600cc099408f939214744e08965139a270c4e7845b030624fc05d803b02ae272c3f2906f0a6e198441b89d10a36304c2d1816f122600cc047411f85fa0be401a89c3015a273c22d804f05fe259417982dd06820cec4e5853f007624fa074c9c90a4e116c0c1859f111e174c45487e9106a146c0ab8993122602ec02692b8815b013c17e82f9006a0bcc1a080ad13aa198c3338665039203a408f868c8263040c05f411f85fa0be44e489c713860bcc4e088e9066a1d3432686470eee27141be85ff20ce0d7c37589cb073a0e247b08f9f05763c7a074c2fd05f200d44e180ad13aa013c33289c7089e198c07489d10a5a04d417f8965030623a41a083350b220cec08989cb0a7e24fc34685a50e9a191c41c87770bfe21fc36586ed0f0626fa056c2fd05f20d04056811f138902b60278171022604c417e82f901d2274401a89c305fe259416e834107f205d42d785ab0b4e25dc4e389cb067614e44e4893f017603741af8091137e1b4471f80ad06f902464d18091122600dc0b7417585fa0be401a89c308aa013c0b8811305e6270418380e913a214b409a82ff12ca060c16e85d30f821fa485a90710d9e272c19d85390176094a0b9c1830b4224620b8c2fd05e60be44e08307006a270c07489d10a5a04d417f8965030616542c589c5139a115439085a1145d04c617e82f9006a270c07489d10a5a013c17f896503060bcc4e086cb0262044c2ca85910b1605c2098c5df0d960bf417982f913820c1c01a89c301d22744296804f026a0bfc4b2818311d20d0419a868d0e9a19343238a51138a1a6422a90e70b5e16ac2d085a712ee271c4e689cb0ae613f421f817c81d304d417e82f9006a270c17f8965030623a419f8341015a1a3407487510c9a275438b83830e22271428e853d0a6e24fc05d8a510dc611544e589bf0b4e0a4c077813082e327144e489cd08aa1faa09ac2f905fa23a43c0877b0efe273c4ea89d101d30d04056833f0d1a18843a885ff0dbe1c42056c6470d19013e17e82f9006a270c17f896505e60b7402789c501d202b43bd89d50b8604d2074c5d705fa0be419f85270a5a27244e880c18d6a1c5a056c59b03062462027c2f905fa0bcc4e082ff12ca175c2cd85d5006a270c0c182dd009e244c0568977060a030447280e902e2174c22789c702d216cc4ea8175139905c617c82fd05e60bfc3bd89d5026b16d40a540e98bae166c17e82f305f2270419f85270a5a14844e489d113960b542d885bb0d9627344ea87210ecd03061a0836f040a01cc05940ad8306170c2e085bd13aa271c4e5877b174e01f63f483e4809f0be417e82f313820bfc4b2859b006a270c0c1833f05ba117402780c1127e14bc03e89770b6e170c2e085bd139a27544e389cb0e421dec18383891072223c42888e3076e18243b3407d8bae166c2ea8305015a01f44e381690b7227544e5877b01d219fa056c1730fe204d406587c1066202b2060c2dd05fe0bf417c896505e6270401a89c30182094c05c833f009e11742cd8183068205fc4bb856502e2081c3f8417f8bae166c2db85c30b7a18f44e689d5139626fc390877b060e148445686da82e311742eb859b0baa060c03e8565138e04d40b485b913aa272c3bd85210f81030622e89c112ca175c2cd85d503061f7c3f480c1216a08444bb807d138e05a42dc89d513961dec29085d2809f27044b285d70b3600cc01b893f210e04cc07180b904a61f7c85a8135042225dc1828170806b0bfc17e82f912ca0bcc16e8189009e244c01a817f07c90a6e49f86b5070505fe4e081130b361f7c85a8135110203041088977060a01f40b889c702fe05a42d989cb13aa2734390876709ce155a108c59b0b6e170c4e689d5060e05d2060c7df110204d485a87e9138225942cd81830422272c10289770b6e170c2e089cd13aa271c3bd83070e421d9c229855709b2174a01ac2f905fa013c48982ff12ca0b7419a85d70a3a150429a8543018227444e5893f053e047401a8a64840f032c22f89cf023f1934346411d84a61f8c50c811d06a2038c0be8976806b0be417e82ff12ca0bcc4e082dd00e6150c49f8035132615044e8829f0a6a272c060851d04a61f7c3f187d91432047407789bf033226ec181820703d5013e17f82fd05f2259416e8341009e24fc08f851d0a8203044e8829b088700cc05b429b853e299208fc2f905fa013c49f818905fe259417982dd0682044c1c780b700e600cc02889930536110c05c811f0175110e4b28a6504a614943ef89cb026a084208fc2fd05f20d0405b8051132600cc1c781890226013c49f82f305fe0cfc228844309a60dac4e2871713a21dfc298845713260a6c039859b12ca060c3e085d3026a4444108811f139603a495989768887062408984b70885115e2268447138d110e1e4844314e9114614d81890226166c17e82f90682132c86e836b0d46) (q (ReplayFast.packedGroup 6 0x274416a871d0d962fd44ea404f85fa0be417f8965007627342bd803508960b7419a804f0b3a167c2d189cb138e25dc23384631226270c10a83e505d61f9403980cb093e02bc01b893e809f0bf417c89c505e6270417f8965007627342bd8781006a112c0c182dd066a013c4e880bd12ee023c03f891301220f9486189ca80ff0cd417c82fd05e6270417f8965006a112c2f387810076273405e8977011e01fc4ea857b0bc2060c474847108ce270c4e3852d0c2e0f5c44787c1115222049448555137611d43368585099902463c0818307ca0bac8378073106e2e14298893e811f15ec0c188e90172055c83788370a4614c44e5893f019e43d424f407f85fa0bcc17c89c105fe259401d89cd0af600d42f385e1067e0c1c39085a100fe274435a82d50d961d9c46e906f1106055c2ab80b908ea133203fc5a105fa0bcc17c89c10e420c1c17f89650af61e0401a844b03060cfc16e8335017a25dc03f80b90ed2238c44783f30a4624fc09889ca80ff168439083070af6112c0c1815701221f7c8378767105620dc36586d1057e14c44df822b127e0404145403b8f02123401a85e70bc20bfc17e82f912ca0bcc4e0873b0a92013c4e8803b0e321d2439589d5060e023c4e2858300fe272c24084cd0172024c2d589c708c6270c30b8d891afa1ac40e0847881270bf417982f913820c1c01a82ff12ca0b7405e897701221d9c36586d10ec6041c4df40918b06112c0c188dd11c641bc447815b0a5a244c23889c2811f112c236846908c2244c4e189c7042a185c2d58da680770bf417c804f13a200d42ec844b0bc20cd401d846d08d2118448989c3138e08542968617011e1d5431a84090d0e15cc44f8475090221f44e583890b4a13bc36586cf0eee2752047c035007617642f08751011e15cc25b8416811f0bf417c803b11d20f9c2c2403b85fa0be402789d1006a17642f082ff12ca23a419f8335138a160c01d86b30d72023c240857300de02444ea80930b8e14b429880bd138624fc4bb81030092003a049c3d509020bfc17e82f912ca27142c18781006a179c2ec844b0306024c2888387085a271c2d5842a81270bf417982f913820c1c17f8965138a160c3c080350896060c365809307d6271c2d590e681270bf417c88e90b09024692f8776811f0bf417c89d10f0200d42f385d908960bfc4b2818305e6270447482dd066a272c291807f13aa4ad43bb87ab0cd619b44e389bb0b4a0c0c10480bd0ba626bc4bb87e9127e2f6c31e407f8a461e0401a844b05fe0bf417c896503060bcc0b889c080770bfc17e82f912ca271402789d10f0219f401a85d90bc20b7419a875500fe1ddc4ea803b12ca160c2f3844b0bc2180c89484c9017212044e585230b4e223203fc635138a160c4e8867d0bce112c2f086cb0c421d642fa86032252132405c848113961bd429182530fc61f948608661012610144c981991375013e01a85e7067e030201dc6210cb500d617c82fd05fe259419f80350b02272401d89d10a7a030201dc2fd05e60be401d89d505fe259401a857b139a16044e4830d0b0627142e28575068202d44bb85b7022614ec29f893f053a0a7c4e189cb0d9e27041838c1b11b222da01dc2fd05f20bfc4b280350af627342c189c50b0227241a083130a7614f429f89c313a224fc14e829f066a0bf417c82ff12ca15ec4e685b50e561ddc36585811392173c47486171836104c45f82090cc226ec340866d0c6a1614877403585fe0bf417c896505e6270419f80351386013c09a80ad139e00ec08985910ea6162c38b89cd13a2185c0b780e9138d00ee17e82f90122275401a89c3015a273c22d804f05fe259417982dd06820cd428e811f00fe14dc2a289cb127e02ec01d872b0eee1b9c4df8293140a047203fc2fd05f2047c4e4851d0122275401a89c3015a273c22d804f026a0bfc4b28183066a274430b807f111e174c3e088c111521fa4440808f139604843bb86cb09420cb4384412185fa0be438c872b227e2732047c2ff05fa0be44b282f313820b7419a8539127e02ec0ab81210e56273203fc2fd05f200d44e180ad139e274430b811f01222754027813505fe259417982dd06820cd403f89cb0a7224fc05d81210e5627342cf808e82431ddc365820480ff0bf417c89c313a2185c28e85df08b60bfc4b2818311d20b7419a84d50b3a16942d48547139a271c4bb872b064e1b2c33586711376304c10488a3061243044df87030dda040435185ff02fa1d54243865100fd047e17e82f90122275401a89c3015a273c22d804f066a0cec29e811f0a7e272c4e8872b127e185c3bb86cb082617a410485a5137619c44e3409185fa0be405689cf009e00d44e181210226024429e89d10c2e05d2048c04f0242044c28e82fd05f200d44e180ad139e116c09a82ff12ca0b740b989d10c2e024431a874d02fe169c4e58539127e02ec06e8e650ec2303c194868082ff18d40c1888f11521a020b9c51d030614dc2a289cb0176169c8744121826a0bf417c803513860bfc4b282dd0b2a16442c589c513922734293817281230bf417c8035138614b4027813505fe259416e8091022616542c589c502e62732048c2fd05f205d44e482f313820c1c01a89c30a5a02b44e7845b026a0bfc4b2818305ba0d042ef817f139614e449f80bb024216ac2d789c712ee) (ReplayFast.packedGroup 6 0x48c08443d18bea121a1dcc24b14050ede08685e30de90ed62208808873b2af40f4839e8703008c26180de86df01bc11d42e98b1e044a0b1c16301a1061600f812301be098412f82e88303164c26440fb830a060401884e50f1e42cc07d435184ba2b8a1a1c775050e27f219ac609187d0cc612e92ba8643007444c41ff83fe1ed419081a0865b182c626432980060aec56343198c1630e218ac69d06b641ea186c4ad19da004c618430b9e860c263048f3c860b18347a542eb8bce42e216cc07707050b561cc847707c1095612a92bb05064b3c121831703410b3e28282bf89160aa624383a3173216cc2c38a7702250a5e0c28296853f0bb4185429d8b720d0a14dc24917790a4e31788b484ef182c7a6426589ca03f20cdc1f10335094e95e853f222a4afa114c4d513b5085600d899883d316e40f44211895e13da104c56d080e102c03784b90956044c10385bd0b821ea2103c14f02920bc450a4205873e0e8c1de850d022507ae089833d252107a60118381219a118419e41c18bb6292a0ccc09d11c2028a0bac01f02460622092c12501be036c48781748313016c02a84710791060e091801f0912121c06f80db0a060bdc2c68265055208da0bfd14f01bd05d617b826482e7052418c814c82e312344af411b8bee120408d411da22e04720b7c24b1ad505a6036895f0ade183c16c857f0299056e2878289021a0e0c37a4157876206a453f41559de2092c7e741418ae244843b68b6c820f17d42b68107091504d63068e62826717d428480f30d0504c60f980d0824312e44af411f8976257a08ec85f1555046e87180da820f17d42f9856d00de0ccc24440f78bea03dc245410387462e640b440e98ad61222065c24116de021a060c69f00da442413b84d0817b089c15180d081770bfc07040b58eda18a433a40ada0e2205c0f54093859e1ce41908242811f12c405684850bc2177c1cd808f0962024a057ca0504021bbc3da40ad86fa024e2fa848881230fbc1f885f300120e12047c38507a20df203fc31503d101f61ad835500164264070404f8a36136c22f403b8d2612ec24340398a4e0d7c85e403784522e6a01ac2fd05f20bcc17f833f05ba27044b28183006a112c2f380391392160401d8037122611cc238846708da273c4e189c7138a1e041af804f017202ec097813300fa00cc026887313261b2430d83b8809f0bf417c8035006e244c01c89c908e6273c3c082dd067e0bcc4e082ff12ca00ec2c0844b030643a417e82f9006a00dc4898467138e11c44e18473139e0bfc4b28039139216042ec833f05ba0cd42d585a50b3e27544e589cd0e561c7431b877713a226fc36582950312306a01bc039006a0be417e82ff12ca0bcc4e0833f05ba013c01b85cb00fe270c231846f138e273c2d585a50b3e08544ea89cb139a1cac38e863713a226fc14a830102a901fe16e82ff05f20bf417980350072013c4b289c90b02112c12987e50cc201fc4e782150c22128203fc2dd05fe0bf417c8965007227242c082f3006a013c4e082530fca21943f18879067e00dc01d846508d6271c4e285ab0b3e0d7c4ea89cd05c612a439586350d4643ba01bc965007627242c0844b030600dc047896513921604225846f08d6270c4e2835f111a297c57a403792ca00ec4e485810bce01fc099893f01221e0455d89cf006e11bc4e140918896223203fc96513921604225818300fe023e4e7878121d101fe4e4846f08d6270c5c389c506be33b2027c2dd067e27044b2803b139216042f3844b030602e405d812f0266013c4e7846f08ca11ac4e18b87138e27141af807d15ea2492027c0bb067e179c05c813300660b74027407d8b4a16b44e5810312ed013e10a89c90b02112c05786a90f7900ee4e485810bce171c294851f13a2272c38e89d5060e0f943ef90b5181641c201cc03505fa0be401d89cf08de270c01c852d0a5e0a6c4e8403985fe0bf417c8965006a00ec4e7846b138a160c23289c708e6244c23789c30bb2112c0c182dd009e02e40ad87e50fd2032c01c85d3174e16ac2cf85ad139627544e689770e56198c0a0403985fa0be401a803b139e11cc489846f1386112c3bf833113a202bc35a90430072264a027c2ff05fa0be44b280350076273c23589c50b0611cc4898465138e11bc4e185e7089617840c1833f05ba023c03e8867009e215c1ae83b5094a10041c489cd0846272c2e984811566008454c404f85ba0be417e82ff12ca00d4225803b139e11ac4e285830bce11bc4e1807d08ca271c2f081832252132c35a89d10efe174c5d3859f139612044e6403b806a179c22582ff05fa0be44b2818305e6270419f8781007627342bd804f08da11a423089131386271c2cf807f13962e9c29083890fd220e40ab88510172023c1da83b706ba185c89486b513a1023e0198037026624fa03fc2fd05f200ec4e68035009e11844e3859f08d2270c236891305fe25942bd87810896060c03f89d10a5a185c44788a90a3501fe17e82f305f2270417f89650076273403f8157017200d40278461138e167c23689130af61e042f3844b0bc2060c19f82dd0d6a0b5438e84cd0d961b844ea8509060e4af485b90e7023624fa03fc2fd05f200ec4e68035009e11844e3859f08d2270c17f89650af61e042f3844b03060bcc4e0833f0fbe41bc85a88370a5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x348c00e849b1b0e180c6ac8d37019635241fe8d23003a018c0d5888a893718346c5849b073a352224dc06503564b541c58a8c826719ac01891db026635f2211c60d1b210ff666d80691a6d0e9e66e80691a7104ce68681330c1a362a0d5c3fd07f619ac3cc879d09361ffc410884b10c2211c6be83a7160a2c246918a3f207a092c811819506020b84148820b10221e2c211880507ca06aa24dc79d092a427a14ac6af06020a5441443a789360e9c1b3467f85aa0d7c84f4677a43e467a336d1b720a919ae8e88d868ccf0a041a640cb8bea17cc03691510195198e3508487254e1b0c15386e9259519862fa801d0caf1e443ce885b0cab211c5554401880208fa157c2af009a421a329c39f08b9194617e865503c9193e03380a28c9b1804363865f091a4192322c57903390b2e2fa85f305060b2c31ec1c90276090230dc4b90976181a30cc5f50be62b5a308c605144e179c94e439d85060d3660f85f518ee0d320f4c39f03d20e8214ec39d053917a63c6878904ea03422f1c69f04861cdc12082f90542034221ec43d022517661de84f30741175e2a983b30ba3203c4108bdf0a89173e01a8756887710ec08945c580322af426a85c48b9b45bc6d245cb9f1618247c845c7802a30ba2e2c49904a229ec2e1886b03461f1c3e187a68b8718e44ae8a7a8b7b0ef48fd45b7855e295a19cc1a1231a460c19c828a8b5f009c2bb45ab8a1e48741c1810c8b532af43d384d52309169e03185a5804e160a2ccc2ff0b31168e13792968b43235c8a5459fa1aa0ac44fe432983ae0ca45d0459d8eda079c3da459b8c123a622cbc6091f39160e00c91908b031824795457f849246dc8cf457b8a8a0aec3f04577800e1e6481f90ca8aeb45f48fb40ed81da030a2b3c52d09861ffa2b2c9672189155e3048e3a8aab1bcc2a8c671073d153e54587c92541151603291ec8a83092c296453f8d821b1c29e8c56880310041214531a53e043a14ec021157a0efc297829d073d14be6118a6284bf097c094452d835200540ca40ad862202b20a0c6970281120e2f984828a5713044d541ad8bce06b2294c0172271094e350825281cb1764072452781c625c21cec3bf073906ee03281ba81271a7c049452586b2497a079c5f501e503a634e80e88a47162448445218c0623fa231c01d06cd0ebe314877083df07bc4f042a388c6406200dc01b075d01fe151807e88e30bcc23842cf8d320b3a26fc53b122d04fe4d4813e8447088c26f451d80ca418a28dc28102190de61aa837889f326941ac800f1842015a275c60b1d9d128666681d719b911ae00c801b1a3502c6058805688b7119433d43c982260cec29c817e856716e442c4101813e111c080423789f2044a058c1130a7202cc0588225046d093e1598f73049e3b62131c4c104c50cbe3a484ac864b1d34399431b99ce075c67b42b3856609241258e4885673bdc70942ad8492280a110d2330f81040621a811280171a440058bbe810f15dc197400b88b60c6c17a86910c021d1435f82ad0c4611ac32b84eb0a36021c41390a70015021e192808680171a4430087450d7e116c156831b05ea188c235865709d60d5c1aa83c906b61284005800d06b2209c20a85df0ac6242c2cb814905ae0884131805901b61c5415981011f95146e1aa8359135a115a275c7450c46180434886bf08b60ab418d82f508d6195c23086730c46195c23085e7055a13ac043867689d70ab43b7871488d7188c3a28691044611aa250c5370942115c37284ea894316242d8811288d703443b9818b0e650f262a083c8863711441aa83591282188c30087450cb211ac4d686230c021d1432c86910d7e116c156831a82af005c0ab431b88ae2e2c18d82ed0941114631186010d2217fa169c413059b159c08941f1a5160a0c22840cb80da0b4c70880cb0399066e2b084b509090336140806702ee27ec0848503019a0b34068819b03e20fde112809c819b08f406683f68a070574161814685ab1e74425886105aa427a143c28704f6034212bc25704b6034227ec56f12be229416b86290d7513de12e92ad007610b40b644f18c5e15ac1f744d98c0610342f8864f09b111e61158479049a092c67344efa22e412c8ab44db8d32122a26cc8530ba2118c19e44d38e8a1d1c20c41c38e8a070a266c123095d132e1ad869914a110e600483c78c0a10e21b9c65321ad06b61e38373025602cc0d68a4289870054504416986b601b40b4800e86470c8c4cf40bba076008c1bf8a9b0b2a2b5405d884c895f002402b449f8b4e127a256c2c90e651296006929289431a2c068449f8ef6439a01cc4550afa00e2171c57d0a4e21cc43282e289031e4c3b28f4888f3349c8da8d4c88ef34cc6ba81d71a3d11c63968a4881a70bdc069445f8d420a04228823e88bb17642f3851288b71a44300924888870d6c4038bf914a2110c7e540cf85121bd408680cf0bc5115e348862324fd114e95384518802406a227c0230e01112e25b92a4888717dc2fa85f30f0a4b244d9440185da44ac60f8400888309643c6431783e60c5a216c481027a0372215c06b04d1104e2458489080f13fc2588112880b0ffc81883de8803243c06843f38bea17cc45282d7048a207a1f5c36511f60f6a04dc5c10136444a1f3c69d0d6d0f961d5801700560e641f084d50a920d9c246848487af) (ReplayFast.packedGroup 6 0x3c01284290f62445c825803f00823bac5068459022204642be80dd01720b3c6bf8799071e057423f84d509c2012c14b85d3050e218c50d82030806018c05540b9a0961a8c02d80290c0217cc6c880b908e235fc2738799071e11fa05cc6011b22412c351805b0052038c2f98339226607943cc838f179215f405c86010d4617cc90884a701ee05b443d842d10ca073420180651a7110a635186010852364424582cf2421122e300823f0d4619ac8de83d900b61ffc4b481a9076203bc12285ad085236440e8880f06ba17dc00780250052038c00e85f308ea07fc31d8a170476482c66e8d3902fa01843c787af0082044406e815f02ba122c0a785490ae643fc3b684d5233a292a245c1ff056a0b6c2ce81be88531a8c304866a847f1a8c1ec805b005203bc122866b076246f40d4801d0c0217d4004805f07fa352c11f8471073a09bc6bf8d9122da139c67b922f141d0ff602f8009048a09240038cf70f5a42021ecd1bd003a1a8c30083611ad216b46a584290bd233dc00f815300be0f641fe848b005a1e64003879d0ffe20848159205177a0d9c9088245074a44b430d816d01c209ac1cf43fd8c020d846b484290b5a352c8de801d0d4619ac0458d0f1afe48144008823177a0ff424d850f01e517a631b826f0c0216b46a583611ad246f42f4819f0116068c33b8d7e8c6f18042d68d4b237a0924214801d0d4619ac87c82311042445c87845e98c0216b46a591bd049210a41b08d69003a1a8c1378271033e36440d1919f02a21ffc1d291590742141490844298c020d846b486a30cd610a467b8497242203dc282849a8853123430083611ad21a8c33585f50c1236442f484291a1d17a630083611ad21a8c33586091b22482c8fc85ad1a960f640a9805f003e46f400e848b005a044c3ca879920721ffc5de82450f410f6630083d88b5b1804351866b0a070e7424dc6091b21122e1e0929488e317d42448601048211c433143fd848a46f430086671a96092467b801f16ad0d8635182598c1619aa0abc2570bd103be8de801d0d4619ac30081570762453412c8cf701de180435191bd0cd614b43058d69091a0d846bf87ff209640fc2f983f508fe0e3c00343f58c02009c1ecc63b19b903be30084d501de00ac0138d690fba3372077c6a30cd646f400e83b109aa14b43fc87af0352010408880ee84ab182c6b440efa37a1a8c335852d0ffa40e430080ef1a1e043413782310cce352a077c6010cd60a948de801d07624534246825919ee0d846bf852d0ffa40e43ff904b0ff21ebc0ab81a90bea17cc014892900820e3c23f84e701de364411882551a950e3e02f83f90a920f641fa8d7486c346f429687fd20721fe43d781a90c0217d4243860b1ad2022c28280291b22010408884f71456352a152d1d31b1e180c6ae42598cd614b43fc87af035245348e784972422182c04586011a220d246b5408b9a1e0d246b4405b9876180461e40558012016c02a808b04360e3a108c69f0c521cda0fdd2cd05f21e32069c00905ae2294890857101a60532098c637026106ae2f980d1258a07cc0ce80bd258104c651d83a281af17cc16b813100ce035a0a2c259176504c6350866f05ae15bc39b89a10299046e0378268818b07ec6b38d870c0635641528d73018a35f433584951a4600740998d49019634dc03281170a92154c6c683f309de22c208bc47d10d6416c47b40c583f6359c6c381331a9217d41a6827f04ea44b407b84ff0236031467a866f02a608440a285610482044c12c8130818b04cc6a48d8703f6359c691863b19b60d3413786031ab200741a48d0d01ee13540658d37054a35cc031802d0cd617d45848251094625644498795154e283c0d587c90fa20fec08b8549018a03fc28e85ad0d79046e6c381fb1ace18ec66d81331a920d3413783491a1a03dc26a89a309fe0a946b98063225a09d413f8c390f36284c67a866f0422046c2b080090226140c098c131221d07ee0998d490c1a1a1a0d5c8b30bea122424681fb1b0e04cc6a483f30422359c24d81aa842317d424585f306922fa41a6863b04ea18dc06b82390d1607cc33a41fb908e21841ff8b3906c2000c1d283dd083e0e2c1cf8d668397139407f4175842205d2099c1cb0db619ac691824b147e361c3018d59003a04cc6b381fb1afa13bc36441fb86920b3c68682711b15072e6918d870c063564335824b103240fc2ad81a303961b3c4a68cda8397348c3358d870c06356469b81cb0d5235ca0e5cd371a4619ac1258d870c06356440c903f20aa0744410801d0be60ff43cc805f00c607ec0e543fd8d760ff236dcd231b0e180c6ac801d0cd6092c2f98233056a1b6c3ff879900be1b7c69b81cf0dc235cc03181fb83f6336a370cd870c063564691866b0d53480435446df9b0e180c6ac8d23003a1ffc3cc805f100219ac2f980651ae6041c9478d7c8db719ac691824b1b0e180c6ac801d17791b4600e880110461e748f590548d9f348c6c386031ab20074335824b00c21aec2bb46c98ffe2ef235dcd231b0e180c6ac801d0cd6092c017802d1ace34341a48d7d09de434235ac24b06511ace2fb90f481af17d4244848b048609044d180d7142101c603882b68d53041c6be4687873a362a152c5f3086e01bc15246818a0a03da24dcd231b0e180c6ac801d026506ae6c386031ab2)) (q (ReplayFast.packedGroup 6 0xec41d2822b09460d7c0c18cef186602ac08b8d06830714141cf8609187e152442f911719f6054c02f83ed07d635e2071c0050266012c03480e707620e9412581950ffe43e413786010456038c0c0c0050266012c03480e7049606543fe88892249038e251849519e6359461b83a1003e038c0928d0a81e718246c140e78c02092c87c81950ff21ffc88b84dd02a2123410a826f045603cc0738a0519aa06042618799186600b40558d068303018c0838d62822f17dc00f884500be1e6401686b319a9039e24685f50912121c3d7826f033e0684282834909e60864387860919f6344c0739123003e054c0bf805f00a61e641cf802d01323382073cd13091a30fc0d891330052243c2db804101ba039c09b895f12fe3064352898081e7180412590f9032a1ffc13785f50456359467986091b06056c68580e3186e295402f863b056e08ec9138d7081c706840cf9123003e054c0bf805f00a61e641cf802d01323362055c5f50692060c67740698c1604ca025c1330c16001409991d90c02349c68e806901ee348424a920500961e742fa86010c7618246668d29005a056c67f406989aa17dc002813323b201a46158d1d0c02349c301822b015622c40458d21092a22bc902886b205613741d2839f01c61e7402f884519ce025c267847912561abc1378617034219a450e40e3800a34748ec86011a4e04cc0458d21092a22c4034863b0c263334357802d01dd02ae68e86011a4e13bc0458d2080d301a4045860b1a39022e34091b080d30ec43008d271a421374815860b1a3a012c00380270c763332025c05f0c760adc66680611a2d0016071820301e60ad402585f31a4a092c00290d10f32017c0558d75030234e40e681cf03a2085c0f288db067e09bc89840059a4a01a46878203187603cc15a804b0bee0014013802b074e33746b4808b030235fc6ba90f502ee1f6c4fd8549022e356c11f8023147e09bc2984117892a045a034c06901c7080c61d80151a4901a61018c3b0052012c03480e307723492071cd2500d2080c61d80290f3220843ff925701e501a607180f3056a012c2fa85f3015635d40c08d3900d209cc1478d2503a2236c0f282c704de09c454783230df23642101cd25040617dc14b8cf7108a012c35185f50496181c1a3800104aa067c1378231103642cc17f84d506d235fc25c848684ab080c6c3829719ee012c35186070c12364400f80e3045617d40d78361104228fc12a82d904de1bd41b889fc85b317cc16c8717097e05fa1b8c04b0d4616ec1ec8371097e0cf428984330ca50f6637281a1035e007c0bf80530aa2432212ac68104a90d866c3825520961f4c1a3800100961a8c303829719ee007c1018681157a35fc26a8360868f012c35186070496080c2fb829719ee211402f801f068e068c87c819504de09c43fc87ff03423644859904b228a35a43408abd077e0e7c6bf84d501320d841c7c02d19b90d1e02586a30c0e0d7412582030bee0a5c67b884500be067c13782311036208411f90b3228a16a46b442978406361c02586a30bee093414b81a3033e09bc4d8881b104220648598d2500324754303823f004216a40078d6900be451214bc04b0d4617dc14b800f0042181a14bc05f1a4a012c12682030d46006487c86390c0e09c43ff8d91228a35a434085c51afd080e0258d871a1e1a8c2fa86091b22056c12a40f3868e35fc14b80011a4a361c00c8cf70096000c2748c3b04960044101881910ee208482586a304560e3c6879219024605fc246847b145213540798d90871f17dc14b804b0002349400184e91876004400783471afe00746ad8d87003233dc10188212096206c85986091b220da41b082fe86d313542728abd1ad10d860d780e30d4608ac2fa847b091a05fc0888053070603f413781a10aaa43221a3c2970002349400e8d5b003233dc025800309d230ec00882031042217c40d90b30d4608ac2fb85f520da12e42a4848703061354687800f05fe06bc0bf805306fe0fe41f485231aea0e7c81a83db1ad210941d342ff833a067c8c38054852f080c40c903f1042012c2fb829705fe47646ad824b032a361c0d48c3b0042237c00742ff852e080c410879905fe35fc08380ab1ae90bfe02f88231042012c2f98495251e0da46ba4297840608fc1ae91dd009508fe11f8cdd103240fc02591d9049606540d1894c847f001440c88771042012c351822b0bea009c5e9802d187635a40458d0f02b635fc6c38d9109de1bf48ec8d5b0496171455e80210d5e33dc24681248407012c81e8d2480970a940258d8e830317d42f982b50576364c03791210ae22e4c39b814d05fe1654241841c8233182469140efa3b20d748de82451a3a11e46158cff0246007c1a480b981be036453b81808157019403183a680b70d1c8df404b8c02012c1b086a30cd60f6402d83b1237a343c3338d4b1ad202ac07781a9003a0d7405c83fd0bca126a05cc60106c21a8c1ec805b07ea35a2055c6010d460f6402d80ef237a012c68786671a96092467b866b07620d7424684c1097635fc53684d5149603cc2118d6880971a8c33583d900b60ec48de81a90c020d74025848d0f6633dc26084bb1afe182c6b48a4b09aa29b2025c6a30cd6180412a86a307b2016c01480ef048a19ac1d891bd035200743008b11161a0d742fb85f3047e) (ReplayFast.packedGroup 6 0x1e741d2884709b901763048d5f19f60074077825123aa21ac4a6915719c2211c8fe80cb1a79012606b80590206180c30080c501ce012409986091abe007402e829919f501766af8495003a17d40a9801f00ba344c27787ff0ab6091412080b902562a141d2805309ba06744a68847038a060202ec01f024602e41228151074a017452341338206180406f80c481e7445c82580959686118a024c1030c02031406f80c50206180c034866701ae12540818603018a039c2fb85f5012a344c61f917b0762459c775914d19f629b402f8843048a0d3413f84d5001e4124444824104ea0e84525804908fa29dc06e854905e20fcc0d540d780b203cc062405d873e054c266808d1c3101660738133020601642fa848909fe13cc2f9856102260d3406b84330d1228cc33940598206180407381330692180c2468139012a016425a825319f6344c3008d9504a2180c6af801d00ba0e9423181510f6e211c0d181d1033a015450b863b030334f48fe8ce080bb0e7c0c0805d0339060668986031abe00743008d95034618e43ff863b086e33849298d7880b313fc27985f5228e044c00f83c1073e119c1a6827f00b205d60a2857880ff01fc32e4139891a039c1a481030c06031404a8d5f1a2630fc8b58cfb069a09d413f85f501ae05140d5413381ee039a081c0051a96140c06240fd892a139c53840d78ade035a073c0c50c16039a077c667073a344a073c609000a350c1ce8d6c8157125493b40958c120312045c0691ab102263058d58809707c4002803f9a92182c6a14005807e17dc008800f00da00fc025801d0266182c68e808b1a4217dc002803f0096007409986011a4e345c044826f00220c84007806f23c6182c68e860308d6339c00b80030002125404a84d5115e182488d887110da34a469580ef216647e413e80fd21c604441f140958bee17cc1d183a1083e0f0c51089b31a56201c8d84089800a180401f804b003a0c840018133224620f48d885f513fa1d7c0d081e7033e349c2fa8d1701121db469581bf0c16203c4068d1d209640e43d2808b205208cc3928d2109aa23f2044cd1705761db4695404b807e001409986030c0217d48ec82a5002a30c40258821207a28fc1379123107a182c3048d531abe0254537404b8022180c00a8c310bea11ac6768003000218043dc904b0096208c81e8a3f04de448c0448d0514e6357c4fe883d012b34bc15d876d1ac102260d081e70bee003c11581230fee049408484d5091a059c04a847b19a61c046ab80891aaa0d242128d5280971f4c0088603002a30c4125846b19da0004300822b1166012c08181391a0a049424680ab01cd04e603484d5035e1f4c11585f5015605fc088805301fa09bc0d089fd0ce2182c1cf8d5281571354825848d08f6355c28280aa820706bc0d188b30fa6092c2fa86030c0208ac0818d050c12357c09c848d0d621abc39d86fb0dea1bc41378a3f103240fc3dd81d101560e8c1d085bf09be199432e4139835e17d4243817f1aae04441c180530dea0e8413782651aa5040e09187f702fe0a2424680e79452357a025c5f70022180c00a8c31001e17d42358ced00021804115819d033e0154137831d022216dc1c181231a0a0a2c07e84d50de24854055403f807e00140998603009602ae3058d528097012c01f82a50496001430190d10c76334c055860324a235543cc805f047502ae01f80050266180c30085f5005a34140ad80698c12357a01fc005026602ac01f826f00d218043058d6b0c76337c304802d1b2a16ac68840e3805a3442034c0050266012c055803f00d209bc300860b1ad618ec15b81a119be34ec0f38061208a1e6411690d080d302ac0028601009600fc137805f0342067c003879903ce068c81f880f032a08b40df81f91a7500fe05580050266180401f80691ad61a0406fc6091b2900fe05580050266180401f860b1ad5010600f86b2807f02ac00286011b02012c0998603242e33e40718c3d02061234073863b19be00fc02f8063047635da01fc04b000a04cc0d490f9048e09141d8860101562c642f984c3000e2a343ff8821112a1eb44b48235007e01040e882b508b2044406f8009039a34ec15c81870c12230c4558707041e187a073c60101cd040e3008c3d035243e412283b1242e33e42f98603240a29b409c882309aa074411a83a114960ad453b854301be00240e68d3b036e1e74073c0270c76337a071cd81242e33e42fb801f108a017c071824501ce123453b84c9240a164c3ce80d90246344401686b319bd038e87c90d101c64562073c05f003e17d407080df02220e0c091812b1a221acc0af8cdf005a283c30484d51b2a040c37840e38922123c90b8cf90bee211402f801f162a2c640d181a5034e06740f380550222048c688806d00de1acc69d8d7719be00b48228add1406283c16f82b907f647fa055c04b000a04cc2fb86030456092c03480ab034606a40718a3f1036208440c90b30c3a4754246849501ce35946798c37033a211402f80550f32048c685802d022f18ec66c40e78c12039c677868119f5039e2fa848709aa067c2fb80e7186605d40ce88451a0e0bfc016820119a9039e0ce868106920c7461f828b121e04a2071c1e3015702ac246818081570014099804b00d2039c12581950ffa22243ff860101c644942fa8489090e))) (q (q (ReplayFast.packedGroup 6 0x1943cc847f1042403c539900c845b08b4307861f805a336a116c35b1d2a3aec54f822f1d6a092c1168eb68c1f01941ad879908fe1ffc4108fb70c1e2a7c11690088c272a046314611849608ba307cbbd0496365a1a7c15f069d17be0078a3702e517a62c98172822b158489a408f822a158404745d38ba6311c0168c608ba7009c0148da484272af42ec821315ce101a2dfc01f21e916ee0908cf48b6b092c79a45ad9e92002c7a345ab8c1235b22aeccf90aba33ea024cd671b0e012425045a980ce08422d1c6051e81167e00e80191c6d167603383788b2f455c6a645038496140a2cac01919d516060318d548abb18a403b455980da0de22abc815105915560b392868aa300746a045438a92418a27ec41f0a390a861bd8f6884230d5482c41bb8376075c5ca41fb8ade13f4452910905ae19bc10882a104da1d340fd453589aa2e441ed445b8c521db422d80b481eb0d6c86b85090d0603d440345318b2e3e5a290d2df225a03dc27f83a688b31a7422c43b98c520d5486b8077253a0bac1dc4455884e0882171c45505c5144e34b8bca8a1b160479240d380de034a1c1c3832241034e1ac80d3001d0e0e413860f0ca2240202dc69721ae1db403b859f0eda1a5c86a89fd0706016a285cc2b0026339a282c36f1d91140e83b81968a0300840b542b3803a34ba0f1c1e30c920aca274c85f2461137e2048abd0c064a0a26ec355004244320f7c46103de20f226dc281107913363018408899300ac27444bf83464502247c2bb091d12d63ff880f0326231c0dd44a786aa2a1c1b941258502100202bc3bf073e2af4011812300ae049428684670679128e5738407031d12861ab8a50893b18a43b691c084330ffc10c449b805a23d216ac3ab05a91246013806311e9123e013801508e1122e12580150b5d121692890d0890700c4238447f857611c6032923708db2f8c822411d80ca0472232c24b0aed11863168be1107a07e494281310ce9032e13f827503f22f8406581aa88b3157c552444d83f20e9c19c411d823a465a222c3b5258910f6125843b97c2168c41e441d849610748684437a4a64342218c24b04e2018c5014345848a08f2117c01d05760d14137822f1032207481f9021032a231c2a24345833e06840d181e70ab6414c2a242fd86b608b211dc0210c0608ec1a284b10956044c28089030b6a0bf2216c249046110a61d589f8883b018c5e940e7892a039a0c6c5f30c8e11940c68730861f00bc1874411891a412c879440f86aa180c528440980422af41df8445073d0f661ec8a9688071a545df43fd87fe25e21fac2b503a207221f9c5070551031e0eb80c7042d07be30181ee869b0d3484541ef83f20a74098819d03de221a1f7c10d034620ea1f6c2bb00c213a20abd0ad02ad0fae34d828308010fa612b92ac87c7092424b887081570eac05543dd946a3baa1edc3ab08c50f6628284ff09e6181425b8253048e044a154c693055215621e8c6a10a0e0aa43ea43bd891a15241b843b98c0618421d8c55f22690e9e08983b521390e76718805685d3118417443718a0e12121b5c249057644ea188c2bb0aa6407c08182ff206a1ca4188844d093d0da6124913a86c348843ca43498c161bda1a3c5ef029d0cfe19b833f05b50cce0eb8d4a86471a64244833309b50c3e031842501f10bfe03281be85fb1bc43c386f8810b141c042427d84fa0b9216fc62b07de10bc21d42a58c0618942908ba5054a196a16cc43108790a9617e8c188307008c25c82d906fe0efc01182a5097213fc283837f070a0eec1cd85f50826044c2c6818285b3008c25c83d107090b3635082be855714ec29a883e812315740478090854b12ac1de912d06f90216042810e85330e8414bc29708d20dac1de82cd09090a5e2c4858f09090a3e0108b70816f08942368045016d081e037844f040d09f62fc848883cb35fc0f28d2084cb008429a892c84a7181434992230b16112a109c021077e094c534837f042617d41a9421d8d1a08744ef425583ae106a123c3bb048e0df2129c3bb170e091e2308a62846f142c11b4035806a1d7211fd24704921f3a097d115257e04ba11dc411078a0084187422d8d262efa10cc861108e0f741c58364842f218432a42158d321ada107c02d00523112106c47f20ae491a0c1c0e10306036a101c01d1a4107960eb8d3483c7103c2048112839b155c71f41c58c123ee20d3c6091f5106965618d82830f346c00a8c3083070aac82e41819a4e125468d415b8942333a0a8c1d71a3502e60eb8a4d017104e60328015204904b613a812c82670a0410641038aa60aec46782bb0aa6446c36c874281df097495640e7a3b61e7484f40df8bea27ca06bcd3d0c1234da065c5f50be60b0431e40c58c76338205cc1d70321027e0eb880a80d347bc002405d8b72027a002c049000a016608c8d28800b0124002839d1a31012600281030c02012402c839d1a9901660738103009200141ce86811a8e180c6a08059003a18042fa815b0c76340c668802d00ba0e941d0927b09aa3514457806321f9017600e846314da211c26a879d093a497202cc5f5091a12548358d4680930314002804900ab18246a740498206180406280df018a01240d481a301ae016408180e7066a180c02e815300d2007402f86090cce03bc0ce894d00aa3384095802d150a) (ReplayFast.packedGroup 6 0x41fc0478607025a01fc1a082c50e361d34049855f0a4204ba03fc6a1080209d413f82cd09e60344136911d0d1607cc7798433076a06740b9835300fd04b61ab907f0d42100413a827f059a13cc220845901a20ed488e404980aa04b4024412f976205c2096c3d1059e1a84166840109e609fc13a84a103561c6c20789a3028a2ecc161812f05f20bdc0968bb1029615840b8418f81a2032e0f9864480930d5c02a86a108020b3c06582cd09e60f4402481e9028a04bc09681bb031e071403180651b7107160e286091dda1a9c79541458d42100413a827f07a20b3c0a281ab00d207520f4c0550d420b3c20083d100920d5c06582cd09e60d740ea812f025a083c0f4818f831e0fca107c06300ca36820c7c02d041e063a096c2cd09fe13cc1e883a7025a178410d8c21095d07a602a86a10cae0b3c02480070c12404478783d31cd10756350840104ea09fc16684ff09e60f440a280d1258a07cc21986450bdd066e00284a082e30e841cf84f3076901a62ec840903d2008c0c183bb069e01a2042c409010903de0cd83a307420f0c1da40858972060c1a78a93048e01a63eb829880ab0b3c02a808502e201a41ec8c9316fe0c5407b912d076213fc22683a7031e07546d7837b1b4507560c7869d041e07540328412841f00a430f820f153e31220eac65708a5063e3048df682e301a41ec8c9316fe0c5407b912d076213fc22683a7076a0e7c1d2806316fe05c43048e771d323af4307866082e3018c34e802d24a61e7443088470c1205c45558f2b08623bb20b8cfb902e20d9a047c31515ce03dc1e0818e80d30c5407b912d094601a2042c055011e324c5bf869d010a37c46f6837b1b820ec415f84f303a902161ec86a316fe1a74116831501ee44b433583b109fe0e9c0428ee91d2a110c792408580c602141548656845b2dfc1ab908301ee44b41d881d589fe1132047cd4900aa2dfc0478df11b6a2cec59f8da91bde09c41258a7311b643e4410881d0416068c810819f033a2f8418e81e7045a0a2c17f806503aa0a3415c8a551005023e1b885d9011e128c07b408f96fe0f9c204808e86e301a418a408580c62a7c32b802d1ce90156167805500920214882422f805211fa042c08507b218246db8ddd08de371c54f82fd1bed02168ad80850c1236dc6fc8c53049622746e386b5045e37dc2668ddc810b0dc41de90f722aa0f5430480851bb9114e3048ddc86e300cc1ae83bd0a0e455444e8a4b0bb604c46d083710576456a1dec03306720ef401483f38c12183a1ded15b08fe07e46d0405580aa114c1de8049004e0fcc30484b500f6357a25ad0f722aa0f540428c9e87e700b425a802d07e60f642cd43f387e6182474c8e7710663a0c30784090652180c75e43f38c123a6426f860e877b114c016804907e60ef225ac6091d890fce1f9869306ae11bc3048e771d062efc54f8ebc88df1a4c1ab89b708c10ef6031846f0aee445c42f86091e220ef4762446f913a18246ca8d3d0c2234a2229c45300ab0154024445388a6012492884b50c6a11bc1ec86091f7e118423f8f2a88df18d441087ff0c1211bc2308564896b12d492888210ffe22742b285778c1211ba2b2c47f0c123d6c86c8ed488a7018c02484530d26195c2b2869306ae18245df8f908acb018c3498657096b18243498357096a11fc5df9014896b0bf42308f5688a70154928845288df3c448d9901688a718246ca91b31a510d964208364877b141c1d090f7074a107c23183bd07c1110e0328a9f08621e6452a802d189110c60eb84b4882705a42098063199d104e0b4820f0d3a195c6974407876a19ca0c6c69d03190fb601383ec80970e1c025421b8baa086a1a7c5df069d0d361ab834c83cb06cc0f24253896e094a152c40d0549024e04985e287a709448ea439180020e420b9c5d502e50f06255840684cb179c13242078ada081a1cdc01d239102462058090868718d400241878642061a0e1c62303850cde19b834286771a6422142d38a0e0e8c04283a0811f018c0478e751e163c2470b802d04e21ab2047c6f7011e3adc2458c66811f00b42bb40498092023a116c22d055337040168e80845b37047678e811ea210c47a740cb8c5a032c2ff408f913a34da024c049011d086e2b085e9255105ce2c5833b2551012669182cd09e61a84024817303772b9c10d4173859a0e6c229827f04ea268c13784ff09e61354167845f0d4201941ad83b50866158455292a9257a164c0a581730586308425781ab0376294454f8d8680930b3c22982cd09e6117c350839f025a08b41e9846f0091090675d8cbf142639920ddce951936284c71d404984ea0e1c9628a6b0472079c120824503760122116c2cd09e61a84531821b85a61584209412d88a609fc13a82cd134613fc27982cf08be1a841e081130ac22a949548593029605cc16182390012191410d812c811f3524047822c852f079c81c8564811f348c1ea850707420e8c04282a91b190216283807b0bb20a5c0c180850b82023a154c2bb0a0e0aa4167828524121ddc1b8912f074e066c37b822f1ab10dc628382bf0bf20e8c20f8a4b14ee0dc42a4906103ce067444382270ce908b66a4822d1e1a36d473a82bb005a11c230fc02d188508b61168d488c1f31a40138dae8bdf0d6c0898561069e00242f7422d859e08b41ec8d0d0c3e)) (q (ReplayFast.packedGroup 6 0x16c19e87b504be09ec18b82b8817302c4010806906ae02e40a5910d0092388414e85c50b45052e03480b106f201b469940b9804201241ab910d1e7502c603480b10172052c68f8d55240633c46bc815306ae483c00f90f500be099400e8cd71aee34240168799232e2fe46ba414b80d202ee3048d7281732274058806906ae3c847659203003a388400f815321ea017c6de80b91e8647e41328e7f005a1e743ca8799240a40e43ff848d177a091490582b9074d02e60348308816301a4046c0491ae101a605d80b100ca01a401083bf00920d5c14e83a1073e17cc302860309aa107c2dc800f13b627dc03380050a92023402b9219225e11e4297811303fe063c1a081610166056405381a307962e140d0814b03ce0b2405c8d2a811b0d5c0108049053a003c03383bf07420e7c2dc86030c0a17cc04691f9017e2b9c0ff83a7067a05f40af82b902a3052c4879142811f00841df8049157a023c1cf40bf86ae0084024800f077e0e84297839d017e3082046c3570042012400783bf0742023405f852f1842029a05dc0b100d200841df804906ae0a741d0839f0c0a135420f85b9001e017c036806713ee345c69d8d3f0b8a276c6748549035a015c28a8ae7224e0cf405d40b18162019403483bf0092348414e83a1073e17cc2fa86050c0600142dc8d8103ca1ad447c8d8519e62b9c02b808d067a08dc3b680bb0ac61cc2058c069004201241ab800f00da34d204dccdb0b7e33d2047c5b9150a179c04c408380ca2884879808310de40842a240698136069c034815101620b1c03282cd073620c46738d2b092e2a244a78d270d1e023a166c2c71062007c03291f91a56154c15d920b074e057c5bb902110b623242a283df24621ca40f384ed083e1d7c1b18d24858f483c00e8a9f04ca0d5c418920701c7077423f82c717f2038c66f42c7871e343a0eecd9717f2364a058c1dd10620b1c1cd8d1719ce34ac0588497129e3492163c15300da345a0eec83103ba480c44e8ce883bb09941ab801f02a643d402f806d003a34fc6808ccf0aa6126a0a8c05902a2483c54f81dd1b0e362c6c48c93058b040c6c641dda40607743048cfa83bb0d5c0a88a9f003a0b14907801f21ea18246ca8ce11b32364423f802d1a2644bc90c871503b90b16907860903eb36546498d9082a3227406b4069834e026c04581f504ca0544418920700d2358423f8a831a090afe2a983b282a307d403291f906ae007c86b920b1ac20e9c2a982bb02be2ddc810885b119215140de92310e52079c0a8841f0ebe0d8c6ad41f583ea227476341f583ea09941ab90d70566154c0349207113a36e402a849b1cf50ace44e8f2c83eb0d5c00f815304ca43d402f806d1cf636e4159802d21ae48e479641dda4320aec2a98065050a063c3a881dd03a20bd40de86c30822203a0eec6210cb2197c34483f9082a0f7c2c7885d0d8640e44b941a78136069c0fa81dc855301241548d7e83eb0124132820303ea481c024835719b2342c016847f21ae361214cd0df116507d6024889d1a69077602481a4834f01246ab40b180da496c31381f503b9026e058809b034d097e2b184488137481c2f98299057e00141ff809b00aa2a4424b85f3013601541ff863504ca47e4303920b074e097c0348d9b170637fa15fcd1b053317cc04d80550532001431a83ff153e181c548849723f233a4905825f074d0ae600f87a0813701b40ee85e501350a66697800503ae18d4303805523f2482c1d3825f00d21684676425f803e057c12f41a7913a0164002808b153e035a058c0b1240e01240d38d2084cb0a645ff41a78be6099414c81a700da077404dc1f5058e444c04d888485334604144805313fd09962f9839f17fe069c03681dd03ea026c16341a78092355c69a8105953e0012058c89d0092360c1a18049034e182414c40998a72177c058408d80920efc04681ad1509023601083bf00920d5c1d0839f0b7209940078515013202340d08105014d097e2f98601098a07fc070825f04c2063a154c63500920d5c0028d851b02188c3d5429980923c147fb8a9f1e890a366a786091a9105160a28eec84e3068c0c141a7834e3eba123ccb51d56284c72b40498c760122116ce830437182474040d596fa15bc4af814d01aa164c8a34213904643120bcc28b02f2053a107c0651af107a663d8a9f198507562db9086838b41144108bde8377021475541aba4aa3e020cdd2591bcd0126024836f059e35cc3048d7883071ffc410819307ea08d20b9c36f1a6505c63048fea825b092471e40f7a3c6355205fc5b7017d02163048ea880f7142c00a8019184d01261678049010901a6235812c809301a4283807b009211ac07b812d873633b2042c06907aa0b4c0c38048802f021400e801718dd021676b8015191901a6096808500920f5410980110a16060c034834f06da05c2042c0490032005409680110bb206ec2fa8409010a309a096c12d1abe012409781458c123ba2097c609120d04b6024801d00b1023e0cd8d2480ff0ffc1b2405580c60194667404980aa0b3427986a10802012403f81570762111203fc35708060b3c3508401059a13cc62b827504fe04c403f834104b6298477982f30a7e1b0c2f984b3080d01fe16792c301a206ac35f92c509660ed2024c0550d42100416684f307a20b3c1ab80490c52) (q (ReplayFast.packedGroup 6 0x8e40b383f6874f0d3c05c43a5803a38e21d1ceb308fe3a320a4c17700ce05243ed43a18c16167c7bd8fa305e239421cfc60b0b3e3e8c8508e50873b183419fc60b1fd90c8e15d826f208e43142a4881b216603fc0b38267067e053a092c60d0645010e03381f50502010c87a85fd02490d960bb89fb033a0d940d0439b8c1a3aaa1c9ce872142380a1c7c553218a11fc88d8821072613a21bfc1670a92099a1bec47f06e300ac614436d9a8a0cd6862881b216630d467883351a110d4e015803118d5083e306820e8517466414584ea841b1394106428b85160fac166d1650c1a3c2a145c34f01723b745ce8a0504de0b342d4807b05150b3616690c50c16208c77491ab1c2d0b363058f0c851716a416380c50c160d4a05cc201231a25345028067014e4b1c1b282cd051608e4223831f01710d96033817704ce0274093804d0c61029e4a6820100ce029a1a9c799104243147864339929a080403385a9014f029c19c430d8022003c1aa830c869f02dc4d2423786b208da19ac4e5248d0c8e3058eb8863b3fec1d68cba862f08e41f442f58c1a382a16cc60505b10bc612490df235502de035843f040202dc49b42d9897a0df2169c19d2306089405042cf87520eac65842cd93ae193a0f2c03109ca424a05bc0a1016e06720a4c14905e20792133c14f04ce0522163c0651a3d0b16273922d0aaa48aa0fbcef906f63bd209dc1f7027617e470842b380420f1a14bc0b31df909e62db84fb04f20432009ce0f002631b205cc0b90295071e2c68572827707dc37f84d1038e09fc09d8ba884f701b4319825684cb018c66642578ada0c8a093c5b10ae6177c288410f9096218442383e4808f14241449181008e033a084d2a9140e40ba023c0470219033e34c8509019e1a0a02ec25715c5010e0bb8109021e049c021805d0a2108de3128a5c81f300ac3c780f90f5e135414483ef2301082634c82890a120eda0fac0cd050205dc38f89fb178107ae40782bb037e0a5c3ca417d8c0a1a4c35b415380de084209cc56d0895038e24c8a2281af183478840c5805600c462f406984120b641f8405580d2017c31d82b700a901a606283d5045601a406b85bd02a20704059817d02a618ec44e80e30052009c66540e3802a0d5c47a855301c61e6441087ff0456160c5de8e65150e1bda071c0150f321ffc365852d0a82160c0f581390aba038a0f5ce29150e38b20bec0c507aa08ac03480d70b7a05440e080b302a618ec44e807b02fa0f5411580690b0623d43cc8c590aa610c462e851318b50776124848483830a244ff415387aa08ac03480c501ae16f40a8802324162b9c0f5415183aa16dc14490cf2301035e06b9225113a015206bc0b302a2483c1ea822b00d203140d380d7002a0d5c0a98029004e489444e8dad1b461a3c5df8a9f1b55054e1ab88f515ba154c1ff800521ae07720a8c3d5045601a406281a701ae054401492250c2505460a8922519a5054605980d7002a23d42a9815102a60aca0a8c0d7002a1e643ff8821177a092c0a8889d1a5d069e5ff850f0512070206bc35707aa08ac03480c50166035c907889d185a2a7c61e8bf9187505f6614802d1849035e1ea822b00d230c2062c1a7018a035c0d3817d002a02cc24881ef8aa6366206bc1a7018a069c0be801501ae02fc13d889d03de10c40fa41ef950e3d6a0bec1a702f9079689582da834f07940d380d70166182411b8609016607bc081863b1be508de00a84910aa636320f7c04903de08da0f2c2650492069c00a80d70166169c86f8875116607943048a870c7637ba132c1a701ae0994032860906ae2a1c6c4848b058a18ec6cf42c5804643d466d42658c12069c00a80d7150e0b141258264858b22747a742a980ca33a2132c26504f7018c2454265887608de31d8dc083cb12648478a7a834f18241ea822b00d230e20bec3d5045601a461f41798aa6018c91541618aa612420acc01d00c62daa0a9c48f1ac1054600a80bf0862356c6498d5c8297019c3ed817881af2274059808b241e052c1ab80d7153e05446c48d8b1b0e114416241518c1207d46cc9225091e33820a5c3d5045601a408bc335187102fe0139250817315cc2c681468167227404640b183320672046c0491a4202c404680b3017e012405c8116817f01240f2806511f202fc679859d19b102fe00a8065098610c46bf40b980ca0124245848f1b02324c6c240b3816202340598049022e0194024848b091e0aa40d240b380922a7c6ab40b187aa08ac0348049186d029e0bb8198813309242d7408d809234d202bc05b1a8a02341ab8021001e019c1df805b00920a741d0839f0be6181430185b91a8e2b9c0ff809900ae02fc90c818f068202cc0ac80a70346044468c8d4d131e33aa046d2070162023402d8d41051a09941ab8d1919a2340c00e8a9f23fa352c43a884717f2165a058c89d00b634b2046c0491a8e016e0588021077e01a4024835700b63bfc14e83a1073e17cc30185b9001e019c57381ff0132015c05f82651e05015e1df83a1073e16e41ab8049053a008400780670132044c301860500ae0cf40af817d06fe0ae4291815080b702c4034808d00b60124678829d0b8a18146bb405b80d202c41df903b00420d5c87a80b9009235dc14e83a1073e06b402b85f30c0600142dc8a850d6a35ec573876d076a) (ReplayFast.packedGroup 6 0x3bbc163852713ed014e06b8efa808326a4020404f852e3b6a020c63b0082351c02980670002013c1a7804106f2355c1018d850162469479840b19aca0aec6b884831a15014e02080531a8d02963068f8680a70d3c020800100ce0de402981871b0a34d46b28d7118ca11fa029c06702ee080405840418c76010401f404f818a0292020c9a9009e152400080b7074e03140fe8067108a4b1c2fe85fb06b2010400f8379040228144a6864504de068c0ae805300fa091414f90a705f208c42528147103215cc0b3903f0b12197c06e89110322347206ec231103240fc0f291730c16156c73a405382ba019c130852b01b203841578587024e0402027c067074e07f41a3817b000202dc0628845258e17ec020801f006601cc1008a05129a1914137815d029a0ad417682ef05e608d406c80e1104204ac0268053091a412c05082e9086a197c8e0868d0dce037448888e711de23ac4788617009d037652c860b1a1903160bb828907ad0296033884506b205dc05240b7818a029c2a4800100ce0de40728b9d040228144a680ad04de068c0b38137016e09141188819207e037468e855b1aa503760c381e521f233fa05bc201231a414405b85730bbe161c0ea80dc817302e40bb80ac818b000403383790292061c09481fd068e05ec07580c503120804502894d04de068c87c8245049635ac347918305a60d0421a82db029a057c08984c10e1a1b0c36286010eb5062677d8ec918e639c41178eee818b03ac033800106f2052409481fd068e059c0c380c5140a253413781a303121394018922d0396182c3e690b3207e206c0c98235036e34da0c4c26f23e2182c754838f1d75031603381fd068e059c00083790292061c0628a0504de45c4272922d058e13aa094c149040202e203ec0e10b0e01f2093c17b0ae503fe00f85b7121e06bc52181290a760622072c5b301c902e60d089b9063e02b603380b0814b052409385dc800326a431d80a51aca02940008d308087092400c91e880030d3c052800107d6010c5ce8d6319de01944a681a3140a09bc1f586cb00e602e407f8d430aa6019412482bb01da10b488d8ac7103a13840e988c9015a1ca207fc3771d1103b6124857a817300647bb8ea5049210b4501882100521f2c65685a91f3e125c07683e280873bec7648eef1db228142a9826f017100060528001006f2b4c7e84001869e02940008f391c3e3cbc1d385531e6e3b240218e7d09ce407c43690b3040228144a6916104de09fc0d192470aea31fc0cc8f34800325340d18a0504de08048c6834f014a053c1d38281038e00dc7258e431c0a0194273901f13ee21b4825841f2166193c0b3832701fe0d8c00084311c8d00de502827f0502019c4a681a30402463400c92810aa615d401b8ea31fb60c5c96382251956028401484fc806f0194502827f0502019c100918d03da139c80f89f72096107c218864f01420c9c01b8363062e3f5a0f6ca05050207363048e9e838f09fc140826f1f9239347ef80651d4a139c5e385c3195a3f740ccd2c7062d053e5a08ef88173019415d90c51042207442f902111920f8481a841f1316225c77a40a581720fac052828b140a253413781a31e320ddc8d340b9814a053c1d380430a2e0c141158067042201cc1008a05129a4584963823904fe15e41f482dd0902133c05c84e514a6282c18181ed0aae0af20a7c0a505160d3c1008a05129a09bc0d1819907d62e740a78e2306ee3c5a0a7c067039a13940f781f51c3638b42a981e5208e059c15a864f029e051c22381c683eb13940fa8553203e083443a8c7d104610b20fac3771e3907be7108c81047e3c520e6ce7906ee38020ccc0a5069e0e9c1828a0504de08044a68067039a49d49308553033207920e6c1f50173183474140a58516019c1a78201140a25348c6826f0346029410892c701720fac5ce81cd074a0c7403281ef228a1ffc4108335218a351a0f7ce8d06ee381a0e6c1cd0002007400c8ce51c8238bc2728322839b09bc0e6803109ca0e84032885506fe48b20e6c3a100ca091c12040b9814a4b1c1008067042225340d18a05231a0a2c1a780b906ca08e413f83e9039a07bc1cd80651d5e0e24018860d204e094480141cd803a00640e641ef84de478403282ad0062215416281ee855b0bd4850860d1d31090674d90a11c1902964a681a3140a09bc1458067069e0c3405283eb173a090463282ad063a01941d191450ffe1e3c3d78335246e38cc64884291ec90cd67d88e5d1f1209242ad431d9c9e0ddc7bc42ad973a0fac4a681a3140a09bc1aa8d7100ca0e8c8a287ff08620ab491b8e331f0618e45fc8f84855b3974800863917f24012123c38f07250906502826f129a0804033824700621394156806504810ab61b68d7a848f091c03282ad071e3a3a156c3531c1a0ab474942479d160cd46bd40a580ce0c34145834f074e07d40528c65048e0c741cdc60d1fcd0c7618e83898c1a396a18ec0650f1e1ebc306831c848f183475840a5874e019c186828b069e07d4502826f040246344a68067048e0194052803109ca0906916819982ce0662052c1f5129a068c502826f0402019c120855305ea0194052802b0c1a31a2052d063182e107c1c484e3014231a4052873e848301940fa8ec509c6182c1204247873600c4272820f04de019c12382c5245a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b0a07bc01d1ac1011e0238b70819f033c75640ed8002033c2ce807b08fe00c41b840cf819e2dc2072cfd30c123f6206dc2bb0afe231c07640a7929a0804000806716e2029c07287c4819b3e945188e3681670e7494040018c76000201bcfa101663d92006c023067a0e0406d890f02c50006000897d0019003e00a8c32801b00040068bcd001e00dc0008bcd016d014e21891971f41003e066800f000200341f580f724da2534029869f081e0fac6b688d5039a1824273894d03460d3c1009161215a241c7e18fd51f2e01942e180fd1c8a00a4220818f194d03de00683eb019a49b400080cd001a0fac1a7894d034608048b08629001e04dc7ec8fc701ee3e74543810a826f0d3c3048fd306f63f0a085c8a500ce16a41bc9183068209b2068ce9d1d460dec75040cd801a18341f59270817311a426940b183ae190a007c00d001e02961f5814e801f0004007800c80a718a40ab86010e8a1a2c3a0400f979a0b32006c001069e003c100894d0c52068c0068f171db63db47bc80a5015202e47b280f71f0500360078001001a3cc418280b90939003600086290402003c1a780b100a63f04006876d015202e433d8f951f9a107c45e400d869e003c0298fc1016225340d18a0504de00047e8833906f63e547e6801d001a055487c40538402000431480530eda1ed405cc0cd0001014e058894d03462814137800f00a602e403280d1001a00745dd860d200503de00e81d7117a0ffc409864081a325340d18a0504de0ddc06881d70c1a3ffa068c01d129a068c000862908360ad43068e5b00ce0394068814681730d3c007839a80a70ce402940b1801e02c2054c697081e04da051c065228a10c2026c01d03ae465c462914505123a9a007c001001e013406680a91edd0036100918d129a281400086230d222efc300800b0e8a003406680e5013a028c11284670316076c3998665062614fc13181c2815318343058f8e809b003c1a78001040225340d180a9009a3c4c76c8f7106f6075c7ba80b9016a3d8433e801d07fe1902026c0a9009a127478d404d840203dc0858201026e0132085c94d034618a410080b92376042a05cc201026e16a405c41378c5246ea07bc629237603da085c06506f6075c7b49033003a200410c40f79dbe0dec77040a9a3ea3daa028c799086101363068f90801f000407b862301520d3c0338201140a25348c6826f019a03946b1864f013a107c21a8447044a062c13381470a92158c13580a706720144022804d001e105495785f71282197c38889a10792151c246847d10de21d442d8823246208c42da8ec8819b08048c6894d140a188c34b81fd016a1db406640f781520d3c00082010c5246ec4a681a3140a09bc100918d0c52019c072809d044a062c0a380d1026e03dc1bb810b1c3d04de77783771c8503464a6820100ce039404e8225231a05740ff80d08257092c45d410b9c8e0dec72540f783ee3b22054c0010216188c054869703fa0804502812b1299033634580bd03160c92056c2c903160a1c89140a980ce02b4000810b0c460d3c1008a05129a03948c6864f013a107c21a8447044a062c13381470a92158c13580a706720114028804d22ea02a495789410cbe1c444d083c90a8e123423e886f10b648c493740ad929a281410080010216188c09b810b019a0d3c00080e5040246340338a05129a027411282670ac6062c0a381a304de02b42d4917501ee4abc87c8941049618347fa410b819a0d3c00082010c5246ec4a681a3140a09bc100918d0c52019c072809d0c9e089420f818b04ce051c2a4813b06ee02b402681ff031e26e40ae810b055208a209dc0e500ce08048c6894d013a08940c58147140a099c0d1826f0c5202b42d480450f6a07fc05480f70e5e1cac0c790f902ba0bdc125853f0e9502b610080ac808300540204127803a005464c40cd869e000409384eb140a18a44a68201019a04de34b81fd025702d43b680bd02531d3425640cd814e4b1c100918d129a281403385a90316052c2a485630ad20394327809d028e107c21a8045009a438c9578415058e4ac44a089a1079205fc2ee848d019a11f4842923081cb0804072412789d600040938129258e000431481ff040246340c783550bfa17dc00687b50eda26e4502826f129a062c0bb86d50296077c04e8147086a15242b1872b009a05740b2826b021614fc29984d50f2e411c47981b511d904a610086290f6a1db40534127a1ea080431487b50eda07fc4dc894d0012029c02289ec8203093c8b490df10d103ae12590df251d03960bb89d681bb006467740d79e2e02cc79d40cd81ee2154739404180561e62000c63b00820fac000803707d602de305919a8163466477840538c1a3eba000c001008203341f5851700ce0de4058813b00a60d3c05b80d71a0e08044a680ad03460c9c1e691831ada089c10f84e70cea188420b891113d640cc4f187ff06be228206bc001008202c406683eb018a080450280ad04de059c09281e50c1a154c19f40c58c1a3662058c067016102de1a7800100ce0de46a9800100ce0de4020813b07d603340c38a0504de0804056816722e61394018922d041e1432029c0010082019c02980b1908a28144a685fd04fe05d2029c34f00820fac00080cd027608044a680ad064e014c8c182270cf2107c1668ec91ce2) (ReplayFast.packedGroup 6 0x165c6a040e987aa037602b8c2e8197003414640c7876a0812061c049001a030c1b78f7881870d5c006801306de015c6e68f7f191e01840618f7d018e144c1b98f631ef63a2c24a9166818f0dbc0d540c386de015c647835724aa3e041b98e8b22de3dea05ac0ff03fe063a00dc691065d003600d800d1a3902b63b686290d2e0d5425383b90bfe457422e8619144e0bac5d6401b801a006c66a40a984964652051c6610cd5010e3b68337008501ee125849521be211c459912508c5010e02185790696063a021c623025100ce164818e8037006c00680130066010c6b28d63014601661a18314808700cc00680131aca010c030890d150e35ac125812101ba22ea019c0130036003402c807b1aa6358c04680611ace028c005848d006630cc3a286230d2218246b6876d226e1ccc16480cb0159028e6a9808d00c224346b4837b1ada23149338289005a341a03dcd6b1aa6092c0468d670146182440c886b1ada1a5c14c906880b32a1c314800d1ace00340098d6b049601842b38c3300f6037402c407b8026003400d8355035a01ec30190a50b5501ee6b5824b1ac60d5423a890d1ad22b1c1bd82b51ada0ee41b98bad089101660d988bb0c1224442898d6c8037003466a800d00363472028c959251d00ce01383dc80370034009801b00660a4c04683590c5e1a4403084510bfe24346b2856b01d2186c2c28737056a027c7cc8e47049219b2019c01b001a004c01980510c5e359434e82690ad62fec07489ef0012181c29981e309e20b7c21782a308b2164427c8731079619c40d0405180e6046c652403382a6003402880128037004c0308359001a006c03d803305261144486808d01520ad402c40a9914e092404f92790e01027e412914a80f70d642288c3300c2130c3ff890d12d2359a01bcc331ace354c6b481a9013d006e00d800d0c5e01ec01b808d803a354a01bc08d0496437c01b8d52811b3e6c037808c8147359c6a984950c39023600e8359108a040203dc1530037004c006862f00a2006c6b58073192e01bc075405180a2075c030800f025635aa028c05100e701846b5824b0ace359a028cca9081a448201bc06f251d0036006836f199a015466b400d8092004c0d98061001a0dbc02d8073011a00dc0278caf024e009c0288c9324ce3f8a028c0490366023402d8caf009e01840284073802600341b7805b00e601ec64980a31a3e009c03081871a362b741ff8d24814701846388c7518f20c841bd83ff03d22b740d3802d18bd01ee1b7805b00f6061c01380610f321e7405180a9056a12442a480b50f3a060490240b588920512051cee524763c0203dc05b185501ce009800d06de016c0398c9300f6018426187ff00aa35cc4c68d7480f7015461a407380b60184039848b00aa35da039c055014501663178571224201bc946814c801b004c03080490366026c006808d06de013c6578a8700a3122c7f2400d8026026c1b78051185601cc02c807b1a4600348d84059817e12442a480a9056a112402c40a99042203c2f682fe80e7347c028c09b00a20154030848b002a2a1c7f580991caa00343048ff480a3015404d8c348087180c18a401380262274696401b803a005464b4013803626d47648db100923b340098ec70a0a3b2c02d806318da0c84013879d10ea211c8ab8ed31926454c7684013803626d476480491d9a36c404d85051d96004c925800d95ce2a1c31483570d2e144c2de90a5241602a45138337076a05440f9800c8027018c63680271c1e004c3ce9251000e2a1c43a88210f8e3b4c53d89b1049a126426a826f0186153c088810d1cdd006e4da8051016a031c6dd8e1f1e5e092400c8f33003649f407a807280373ccc70f80ed1e3e018c1248019171e2e34798849724da1b2c86f8583008621d4423802d0a96153423d801b0d0a0fec11040ed849200649358f37094e01ca063c0c700aa3882063c05b018e03b402a8dbc81db006404c80cf80c634ca05ac9b506de34c2051c049193232bc9078cb280a3014405180b50136033c07682931a7503b602a8a871e81033e1bc805f199e122c61640c780aa320205acd3101471564028c051136a028c69a809b1a5e333c616920f1a76324c69c817307fe0562051c9b51a61026e1b7805680e710dc73e4051809205a4698403180e600c44d48d2c806300040538073013600c4028894d03461a642a88d410146352c00284ca81470194063405180e63b72018c09b0002029c02380730d32103c0518d191a0600c46a5859500ca0142051c699081e085425c85f3015e121a04dc073069e47d2039c0a7000201cc1ad82010c52435c05a876d0f6a0d8c19d84f5031901ce8e280a300020d6c4a681a3140a09bc03983770c16026a051c0a3014e471406789a923ad033e4a681a3140a09bc1a789a900020aec8628819207e033c01880ed030e11c46aa855b2066092c23b82fd1aed03b61a780010d32103c2ce80ed1aea464c67840cf8002011c067818706fa3422067c001008e03b468440a3935234fc0678001069e029c02391c50b5203dc0518d14819f26a469f8001014e47140238353019e0d3c0858187014735ec0518d930096132a085c001014e47140238353019e0d3c34c840f0b3a35ec03d80a31b25033e502826f069e26a40678c6b1d0a019400a8799104210c451f8ebf05fa)) (q (ReplayFast.packedGroup 6 0x408c0eb8005214a18346af80511b05025e89083f90706092c6168d2f1a6a213c3df80ab034634f48c08d0080ab44841fc8035000601540308c3d0a52357203dc60d1b2901561c18d3a806b01bc01a811b089e040404b805503be01ec6ce815b0b9e274c054812919ba1ad467141299b861cf46e440a99b8a37d41948dfa80f700d402a800300de046c080802f00f6049c03080a91b260fb461d412780de18ac04fc25724dd01ee02a802f1a76046c093403580f6027c001806f006a040466f824b0c1637cc1948dec806b06cc037862f0ae244845d2840b02b6182c6f7824b0a0600d415a87370c1a1a5c670410d8c1a37e203dc09f00c2000c03d802b00de1e643ff810d0202049c12583ed0a82065c0eb9008824f363c03081d7176a0aec6cb410d80c200ac3cc87ff00de15c43068ba5021a092c0cb81d702823642086c06f0ae22e940a08d94813f000c04f8d81024e469204fc00300de04340808111013e01cc13b409f8222000c086806f024e34fc04f837919d1049e03780728223000c3058d88821b0e0c0378571174a0504937407b80de0434088810100f6314462786b518a901ee030802f17a61ffc410807b049640f40cb82bb03ae331203dccc900f63302088c10d184a0184017806f0ae22e9430681110496408c0eb8c3a822301bc2b88ba50282331a086cc2500de00bc05c80070f2a1e6481f903921b2042a05ccc3d185a092c05c410b8196321a03fc425075601fa081d101000504062f882a50d1619a48c140f78c16370207aca87235103b624685ac809f00bc7a08f49009e321a075c35903c103a62948a6710a9038e24a83da81bb159c7fc40db80c2160a06bc60b1bc902e60fc8a1715fe09ca04dd1890629026665c83ab1f59004e8a28012810718346294041808246ca03bd03b098e181403b92a301720e12027c42505a9004e0158c40801b07e402f81a304de2f4c0c140038006004c68e40038026346404d8049002600341b7804f113a026404180d70006347c15f85d11a2d035e0b08d1e810736c40418db2813331d4636808384ca175a006c013001a34aa01bc2bb08da4312011c0230131004e01b80131a85016e00f8700806f004c66a8013006e020c02d889d1ac6035c06d80dd1ace0234698817d1ad6182435a8d6d01c635a206ecd310576359c238802d0c12037468340db913a33bc06d8d3081c71a6411d405b801a004c01b889d1ade016c074848f01c503a60098c3281bb192c6b64099897241b42fa83848107004c6b280d70132004c01b889d01ba038c0308d630106040c2a982bb011a33bc6b680e9091a131c0b7904c81d30d542a982bb01d235ac3028bf90d1e4884488880d037903a62a982bb0d6a1aac002885d155e214a041ccef003e33bc23f8103005a020c6b68d07091a048c90c8289030a05fa071c89d002634c206ec0dd00c20aec5cf40dd9e5e3ccc0318583005a154c5c78b8d0492006486f860910ea218480f90f307c2147c249842108a9026606b800d002600dc44e805b013232942478f308133035c0068013006e227404c805b001e154c0318c33004e02fc3ce879120c643fc40788cd10ea218420f90f307be147c2be80dd0576225c188898b17b9037603180270f3a21d4879855310c20f7c2be90ff0a3e418c2138421017e23345c68b8f106e447c85d80dd0afa02fc41087ff00c6122c5de80390952101417340dd8aa61c8c39383070dae127a06bc00d002635ba02dcfc91946016c797409981ae037403180190132036c63f40dd80c6169465640d780323f246518f2f004e01841b540cb8ffe208431681f9142e073c0e882b52206064a04fc24900320a64071407b8576075c5da407383f2285c13981d10195015631982e5027e081a01bc0131ace003400980d7006e01841ac8d6f0c5618246b680551aca1a6408385fe80ab18246b6862b05760d6402a808d1aa601ec6b58bf9121a027c6b4405580ee35ac35a80551ad100de6b38d6f057601843158609186635b4039823700ee00da06bc01300e234c2065c2b50a05015e3cc90231042438202ac06f0a01004e0098055001a035c1b78dd91b9a015c623801500ca032c0248dcf2472174c0d391048197373402b80491b9e00346ec9239220a032c2e9405581ae0154009804906de351c06e802700ae171c03092391a89035e00980d719a1025643a88470129035e024836f01d2227406b40e9802601541b780570b8e227463e81611e29032e2de8151038101560068d510027004c02a836f19ad016e013801500c2130c0f54013802600341b780cb0576018402d8015004e130c0e2405b80aa0dbc02d8c34819701546bd40c38c5a07e441e8be104de09c2009c36f113a0154699400d8026003468c4017950e02b2009c013001a350a009c00d0026030c64980171ba6032c6e58a9f06de3732065cc931ba6075c04d8293188e373400a806506f623146eb82890b9a374200bc0c3192600340658013002e0f5402b80e9034e174c07540e98b962a7c15040179926005c1b78f7c802f01841b78057191e3d8c00b802724cd032e54380c3801a334400680c30092351a061c0c3001a004c06583d500ae005c07440cb819616f406183d500ae004c00681510382174c28980eb87aa015c2e3833324a21ffc21881931f1606a464a40e981d2009c4ac8875108e) (ReplayFast.packedGroup 6 0xa005c0032396002c009c0030c16336a005c0130006002c01b805300aa10940318693005e14742a4816d0c16077417e8e3b0cae397a02bc3150d72449a02ac42500c61a4c01786050d6e112c2a4923103ba234c17e831a80a7014c21280630d2600bc92887ff10420bf4831854902da030c14d8e1d0cae389a029c42500c600bc2a1844a806f004c0058003006e00bc030804117a62084039806117a61ffc0178959108e014c020895f023e123417e80cd059e118a029c6930272181425b844b12be15246bd82bb06c100de009800b0d260d6c001860b006e0e2c0208f3d083e01b431681f90196285c5a985ff17a60f3c111808100f2248201bc0030026002c3058037005e0104029805f1e7a1a4c0658cb11f460eac42491170a6a0e62029cbd30186477a020c6930073041c0754037827210e4011c2b71a65002e00180130046002c01c8037005e182c23f8ffc8073000c0098023001600dc2128061005e1a8c4ac8bd325aa147442383f90a92013c5438039008232dc6018c011f560eac1fd83db010e0c3a020c3d500a500e601781dc806f00dc01789590c1a109428e85530a9a4b541fc887500c21a8c06d860b0cfe01545e88fbf179e32840208e9b01f20e3401c847a80ab22447324037805e018421292d507f214742a4804f01b600da027cb8b12820ad44a2403780c200bc543842525aa256433f860d0a3a153444d887517a61a8c01b8041009e14742a692d508622f0c7dc8e9701f20b8c1c6847a809f10c464e404189ca03ec52c8039061d00de3c0877d0c7e2f12005c0230006004c020804f005e01844ac8bd30016208430580371ff9002e42380550016123402b8fa107b632ba02bc6010d2203aa02acd710d22226c2b891210c5e0fe430580551fed013e0308bd3104200bc02b804f00e700dc3058fee809f015c0308bd31042203c3ff802f06b2013c30086250f5600dc062404f8d4600ac305866b17ca013a02bc06117a620840178959108e21d434880570c021d140058623091a11f493285491716115c15a8233048a1b0429e8073224e3e9c1ed8cb480e701bc848832a80af01845e9880f0ffe00bc4ac8057005635d202bc69111361a8c2b891210c5e0fe4075825900ab075c0588a2d1769010600180230082004a027cff30a4a183480a404186aa01845e9802f00822fe41ce806f0c1a13642c18cfa80831ffc407802b23ca181429284228057075c46840238006004c011802b008246940178063084a418c2a99262808300bc031800720561a8c01a8c83150e3c8c03f80ed07b500d601780630f22216c3ce8425220e19fc07a402b8156000a011c003004622748ef4023800601c48eb4013804600ac01a800301ae417c020806500aa18343058057009e37cc15d903d1042004c3cc40579bfa314c15d84c880ab06cc125835b0e32183445d81d700ad0106305843d1b81008e0018041083a000c015804100aa00bc21281dd0a3a4b542a483f90c16008c0178063084a1e740398fb5021e11fc664402380463982039c02f03ba018c3058073062a028c7da407386ba048404d404f8c960822020c003008201845e988210ffe436401a91770005010601a8073006a22747a0402b800600d4027802b01ae417c03280410659015e0ad8ce319c2001403a402b8006013c04180970056119402f8057199d025e21e8c44810722746e2404f812e000c01a804f015a00bc21280830a3a2564430901d108e01847da83fb0cfe026465c8c09180e037418784630492021a056c003006a025c027806101532f4c41087ff21b235da027c02f0152020c031804f015701b401792510195013e0278f28815300bc6bb824b01522f4c3ce9023204e280c410884704160a4481e830105c202e4055843d1e7502ae05580ac817310f479040ad99322b3456489f1100502a62c08c35015635c204bc05500c2000c017803517a6208404b824b207a408c15d81d70c1a182c20e8fef06aa0e1c054860300ea0e72054c0ad1fe1025e02a8003005e01845e9803522ee1094305851d012e3fe42a9900c812f0d541c3860d0c1610c4335809700ea402a04bc0ad2021015602a8003006a00bc0398083a4a246ca039c43d1a65015e316921a80ab000c01a80551aee34ec05f80c280ab32cc643806300da025a01ac003006a015402b80830152092c6698c25005601cc3688846815301bc3068df90c56095a041c0570152038c2b68083075602e46674083988a09ec04140e39b7209ec8bf40a99b8a09ec086405780ae01840548bd3236502a602b802f12b230f44238d5d00e70eac2b683db0c2a12341fc827c80af01cc054856d00de015c1d5812701732dd45dc83f901e1015e616824b005e02e402b40a980e601bc05440739a7609ec03d4055806a000c02a807301c6337c6ed8de9092a02ac62a82bb207a208c84f40e380e644841fc862f00de337c1258cd301c6312c01583ab0da203c6423861481c7092c24a928f07221b42039c0711b7e31146e280ab1b71015601a800300aa0444039806117a6208481e82bb0c163edc0738ffc80e7044401a806f000602a408080ab00e634d2055c3ab04961efc071849501e202ac94c81a9108e210c26b8823111240f414a8a3e820330dc9008c2c815301cc697409797a6042a02ac0350006015404b806f00c2092c317802f06b2))) (q (q (ReplayFast.packedGroup 6 0xcc01a87350502199c14281f3033e102402e81a3036209e42db890f018e0e046ca857519f500d69278d128067154c031800300661cd4140866703ce07cc0cf84090362243c4fd82b1047a050c15a87050db21b3451e4033a49e154c304808f0922319a015cae7249e154c001802b1d061cd41408667050a07cc0cf840900ba06c40d18f5b04f216dc4878575018e0e04715402b8006493c2a984910c123a040158c8480430dbc0108d788057199c14e402186de02ea009c0131b1a18246cc40178026000c8af81f90c5a2f8441e827f026219d405e82c10392076423040138006004c00b8bcd0a62030446a8bcd0d3e103c93680610d3e0344016801b8d4e039200bc003002e2f34045401780064b7c5e6869f081e005c46a801b0376490c46a837b1a25006e030869f005a1a9c0024017979a2354573869f081e08741d78a4f0c5242b496f834d002e08b431490ad25be0d3434f840f15ce08741d78017150e2f3418592530ffe229416b824516ce0654338892e802f07e45f082cb0f69004e0698002801b018c026400b80c2039a001c003238a004c00191cb00060034010800b002e003400c8003003600ac0be860b24e636346c48215000a137435a8d36805700648dc401b8c1616ea00bc003239a005c001801b084a49cc44e860b1b1a34dc1ba923509ca079c60e8d0c8037006c8f08002802f000c00680210006005c301835500ea49ca00bc01b00060e1c00b927280430074044401b801a0044380400d803600340108003006622746ed802b0d320d6c6678cd7023a33740258a508067006c0158699007100ae00690e50005006e0068103005600340058003003637a444e803301ee182c6f98de508fe01941ca839713ed00ce02d80348037000c0058021001a00ac6f48629070e00d400f80ff006643943b6869704be1124399801b00862b542cc860700fa435a00dc62900361d1405a403385a200ca01ac2f1216100ae00680211bb6000a006c003239600d431a8003006e0bf4015802f24a220843ff800d21b2182c3358f4f062a11fc806402b806e00d417e802b0006003402980a8806f00ac01a80210016000c006803700f200340178bd30ffe208486890d9048a0924020805f084a182c7fc8f4525aa147423f83f90a92013c7fe405f8f3a211c1c38fe51c9e18041cd868f226e3f8407f818f07521d44934846280830104026c425009901065e990d1048a00bc3ce88470c420e1c1ce839f003e02a4300868f226e03fc0c787510d8e193424682fb06ce458c06c83a902463aa201bc00d005e01045e987ff1042436401b8fa11e463eb421292d50a3a11fc1fc8549009e3ec201bc02f001a01045e987ff1042436401b9179084a1e74306805f10ea0e1c86882451aba1804347913701fe063c1a087510d8e1234510847d0a92076c3058fb680bf3cac7de92d50a3a11fc1fc8549009e3efa01bc04117a600bc02f84250b0600dc70e92d50a3a11fc1fc8549009e390202fc5831c6d0136017879d0cfe222a020c06100c63c8201bc8210ffe434486c812c8057002c0388035000600ac17e805b23ae01845e9834921a100ae005805b005601c401a8003006e018467482f100d900de1ac8bd30ffe20845de82490c161bdc5fc81348057002c001802100b601c4305918f17a61ffc41090d9053618340154035806e00d4001802100820034029804d005e2f4c3ff882121b22ef4124860b0cd60c5402f8073084a418c2a4816d1eaa11fc80940739e7e2f947f9405f9c4e394c23f8e6a809b00340268053005e1e7443083fd00ed014e03080ce809b00340268f271f4a00bc23f8fbb000a0c52026c581001a00bc5e987ff1042182c86c8bbd1f4609242129063086238742a4816d1e51010601a800300e20104315806100be027a020c003001600d40268bd30ffe208486c8bbd0492016c0208e66809b000c005802100e20134017926723ad013602680611a5d01365e987ff10422ef4124805b19d900d601a80210006227402680611a5901367b38d4b005e499c6964035800600840298073006a013403080631e750136026802f17a61e74430860b12f201ec1ff8ff680f73eac2188f22809b3e8479d8fe3009a0e6a01ac03500f3018403191de806b00bc3ce8861006a01dc212867f12f101de3058f3d24ce35d201ac02f0c162f4c41087ff21b23e8c21290630aa600d42188fb2806b3ca401a8f2c80e70034001405380160d64001805300de2114036c60b00e201b45e980611e8901b63ff8821177a092472c405386b200840058003001a01bc422860d0c16014c0308d2f05e23892029c35900de2114006802f0b062f4c3ff880f10424364712802b119633da015ce3d1c7e46242924021806e004c01080030056014c30182fd0996018c5e987ff1042436403d40558c16402a029c89d00a9008600980530016000c8e6800d00aa1884017925110421ffc86c802100c61e742c1842510c20f5430583e10aa633d46c480771b19015601792510c16361c2188d3680a700ac00180d702a6002a015c00300160084015805323c100ae001800b02a600ac011c05f00c2008a015c89d005e160c5e987ff101e208486c8bbd048a00ac8bb903b098e22441e282b9083100ae729802b1c41003615b883d17c218b4006400b8016000c00a831880a701bc0b54037a396) (ReplayFast.packedGroup 6 0xacc0068139002e004c25b817d0092008c01086831a6200b415d8d1d009230cc67780190052341a009c4b70026096c41f800d0e321a4c30283eb2446094c17e875a802712dc41f86930c0a1b149538537054e1ba438a400d8d2612dc0248a87001a04e422584870b6200bc0108519022a0bf4009402f88ea07c4011802e801b12dc341802102660032018c34f0005006600c8368805f35bc0248d84803b007468e401f86a200bc27b803b003e1e6a017c0ef04ba12ec0b6813d01c100b60328d628037006c035856d091212ac034400980120352015d26f24d9009e0248108804700c40014021814e000a00dc4b1012100060008002802f18b4006c35b0d261722001c00307d6001c6948119000f000c00381f1001900561ad86a10c420d0c2ff400da4e60032009c5e70556106416c400d8006001c0f88007001a01246b6400d800e18240248d6680171a8401c4007800e002c00183eb1b05002e561800780060fac005800721c9002e003801300160074001800d002a0fac00b80650036378c6fe8357153e2a246fb84031bf1006e001800707d643ac00680030026002c003801706ae2a7c00d84030c1237b200dc00d0006004c0058007002a007400b806519be2a24671401787d6066a00ac00700062f34670800d002a001c1bd8de10042000a00ac003179a001c005819a801b000c1f5800700563752003c013003a001c0068022800f000c1f580030026005401180070036009c0318d6d153e0d5c00e802d15120afc01782810e6a067c0f38016805f3af42018ec0805b007476282810e6a013c0cf81e709de005e0d18016804f018c00e802d006e35b400e91fd108e21d41ab8a9f249e455c80a8403202d006e00183eb0006004c00a8023000e006c46a8ea3020a4b7a00dc063005a006c6b6801d005a1a7c03186a70043001496f401b803a0a0c00d40078046018c00a8013003a000c003802107d60074013804d1d063cdc1408285183e01745448042804f136c6894021803a0fac00380211ebe493c79b400780c603048568bcd0c5223547418f37005a0d5c1a68795000e09d4824902b22ae3d6c7a8815708060d047ab818f12463222011c0150016000c1f58d78802b183401586cb0026002c00180150046009c01780b3039a0a041428c1f033e068402e81a303ce005c8258d6b1ade154c81684d50da61b5c36e851b0ef224541938a44805f009c0018013001600ac00a802306ae00bc54f80330d2a100c2008281248100ce0098003004e00bc0198495007a0a0439a819f03ce068c01a403d8026000c00a800b0056008c013802f0066018400e8a891a2900d607980178ffe203c2ad801705fd00ce3048d88805f009c03080030026002c015801500461b2c00e802f02e213bc3ff880f010a0a0439a819f03ce068c025402f8d2a100414081ba804f00ac69880030026002c0158015004600740198063006a00bc0138d3b151213bc7428c8b1ea622c414082852432063c5b982c3068900d634a84010502086a017c013003a00d424a802e806b48e47ae4033801600ac184402f803a1e7404a4023803a00b4011802f00c248ac6b185531add00be0168f2f02f23ce2011c02d003a0d5c011806101fa499c017924f1b2e100c6c9402f803a00b403080fd0c1235dc34a84030069008e1ab802d003a0c24031924f01fa3d7420191531eb1005600188d5002a073400a80030056002c96f802f00460dec002402f91aa086a011c8d5010900560018013001600b416b88a5048a00540318022802b18a400e922b204e15240d189910125002e001800b002a00bc1f58dea805f0dbc3068dde802b000c009800b002a00cc0178061003a00dc05b403386de002c001803306de002c56940158006002c01e8041002a457c05b40418016183401ec36f00e23cc2019c3eb1fa1006e85580330f1100561f58f4a8017000c00d800b0c1a182c1f58df08017006c0098003007a183400e800b0082018400e90a1002a0a041f58285183e017402a401580de01841ac860b00a2382475b840306620052028c3eb108a382a027c28107d60a1460f805d202d0106030862b003a13948fe8875238e1834020869b0d2a11ec24b8e6d00de016c0748cc680830104075404d87d63d7a021c3eb1eb500f600d80030c1601c41f5860d1ea1006e00d800306de0fac875401b8026010c001801b00c218ac1b7801d007a341c14081a1033e079c0d1806f251e20043cf804b8ab606fc00bc245002d00f61b783eb007a0dbc0258281050a307c02e8d6a80970dbc0e6403d9d463f6c140803c8037018400e802d006e007401680610c560dbc1ac801b009601bc028404b86de35aa00dc6950806006a021c00307d60dbc038926c80830184017801d23fa1a9c43a860b238e19aa01bc69b05060102009c0370025010695d824300670914019403580c21a9c7f44013a4e6004a00ac60d0c1604948038015197900ce15a8034802b0a0406440138026000c1f580328027000c1f580151abe004c097801580060fac02080150025010614e8667011d005600183eb002a045a009c01300060fac670860919b5004e00183eb002500de1f58002806b411481381e7097d004e00980338b56359a015c003004307e43168e108027000c1f580130349005e15a823c8027005c0098021011600ac57385530006)) (q (ReplayFast.packedGroup 4 0x75c0044013832e1fec3fe90212072484c0dc400f80920232004c0491ad1001e00280070856005a002c0491ad60034017800504de067c0d18049000e0d6c04681950ffa40e481e82b5057643d40048d6e800b0034017822b00421a6444e804906b6023487c88db0346075c488819d000a004c0f385ff1ade189401687e6801b00340d1801c801b001c006822b0092003c2ce824e801f001c11580210d3200bc00d80190092007c007909b1865007e14780068037012400d802c803b253400340198456008c0248d06802f007c00c802500ca1a4c00680490046007401480031db23b8c00b8efb05fa281477a826f0426085a00bc003004a0064024801716fa18a477a837b015e3be2014c0290ade00d44af4029801a008c00e80650092000c17e894d034600cc0148037857635ba01ac05700410076024801d011a3b8a019c0491a8500be44e80491a61009644e8049003e008c6984019913a012400c91df1e5d006600c801f800608048c68a0506b643d4006801f03e209fc18b92c700490066001894d03462814137820105fa0034024802300423bbc7c98fc51ed600640eb8fc9206641048624029809209546b4401987620c5422d876d20ea037c08984f52339004e000835b0025005e02c8000802701d4010400d801a004c024803e801b) (q (ReplayFast.packedGroup 2 0x2534100835b21ea00342f580270a920044005889d009200ac05280b311a60f82006c0670c9e027421a80452571002600a8005804600840048005006500260238002800f2274024802d1a6100161158023000a012468e4005806200141258049002e35aa002c00505fa001c0178049006e0034007802f0026) (ReplayFast.packedGroup 1 0x800503f607c41ad8003129a080403390f5001a0c9c00380a10cf2011423992b8800f07c493980090016107c44e80491222001c22f81f10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32917 : (runProg 6 (evenMask 217) (s32917,get4 s32917 0) p32917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h6 h9 h50 h51 h57 h67 h70 h73 h77 h82 h83 h116 h119
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u19 := (R u83 Z936 83)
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s32917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z7826,(R u1 Z3 1)⟩,⟨(R u119 (R u83 Z1193 83) 119),Z5504,(R u119 (R u83 Z1193 83) 119),(R u119 (R u83 Z1193 83) 119)⟩,⟨(R Z1946 u6 6),Z6633,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u113 Z2553 113),Z7176,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z316,Z3733,Z316,Z316⟩,⟨(R u83 Z1400 83),Z5815,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2110,Z6821,Z2110,Z2110⟩,⟨(R Z2861 u55 55),(R Z7337 u116 116),(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z544,Z4743,Z544,Z544⟩,⟨(R u32 Z1573 32),(R (R Z6074 u6 6) u70 70),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2227,(R (R Z6920 u6 6) u70 70),Z2227,Z2227⟩,⟨Z3056,(R Z7543 u82 82),Z3056,Z3056⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5245,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1761,(R Z6382 u82 82),Z1761,Z1761⟩,⟨(R u48 Z2361 48),(R (R Z7019 u6 6) u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7710,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3560,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1241 96),Z5644,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1981,Z6708,Z1981,Z1981⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7230,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R Z349 u67 67),Z3827,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1440 96),Z5869,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2155,Z6847,Z2155,Z2155⟩,⟨(R u113 Z2939 113),Z7365,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z591,Z4816,Z591,Z591⟩,⟨(R u96 Z1605 96),(R (R Z6098 u6 6) u70 70),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z6952 u6 6) u70 70) u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3121,Z7644,Z3121,Z3121⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5363,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6484,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2404 48),Z7050,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3331,Z7741,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z165,Z3635,Z165,Z165⟩,⟨(R (R Z1305 u73 73) u81 81),Z5702,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u119 Z2020 119),Z6732,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7256,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z478,Z3863,Z478,Z478⟩,⟨Z1497,Z5986,Z1497,Z1497⟩,⟨Z2178,Z6875,Z2178,Z2178⟩,⟨Z2994,Z7395,Z2994,Z2994⟩⟩,⟨⟨(R u77 Z659 77),Z4957,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1649 96),(R Z6148 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2285 112),(R (R Z6982 u6 6) u70 70),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3182,Z7664,Z3182,Z3182⟩⟩,⟨⟨Z1070,Z5432,Z1070,Z1070⟩,⟨Z1851,(R Z6548 u116 116),Z1851,Z1851⟩,⟨(R u112 Z2436 112),(R Z7112 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3395,Z7769,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3670,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1352,Z5750,Z1352,Z1352⟩,⟨(R u112 Z2058 112),Z6768,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2786,(R Z7280 u116 116),Z2786,Z2786⟩⟩,⟨⟨(R Z510 u73 73),Z3884,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1521 32),(R (R Z6035 u6 6) u70 70),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2202,(R (R Z6899 u6 6) u70 70),Z2202,Z2202⟩,⟨Z3028,(R Z7520 u82 82),Z3028,Z3028⟩⟩,⟨⟨(R u77 Z707 77),Z5065,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6212 u116 116),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u77 Z2328 77),(R (R Z7000 u6 6) u70 70),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3223,Z7688,Z3223,Z3223⟩⟩,⟨⟨(R Z1145 u70 70),Z5463,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6584,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2478 112),(R Z7139 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3452,(R Z7797 u116 116),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,(R Z7836 u116 116),(R u65 Z20 65)⟩,⟨(R u32 Z1210 32),Z5508,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1953,Z6643,Z1953,Z1953⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7182 u116 116),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z326,Z3759,Z326,Z326⟩,⟨(R u83 Z1406 83),Z5837,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R Z2134 u73 73),Z6827,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u119 Z2869 119),Z7344,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4760,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1577 32),(R (R (R Z6079 u6 6) u70 70) u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2231,(R (R Z6924 u6 6) u70 70),Z2231,Z2231⟩,⟨Z3077,(R (R Z7554 u82 82) u116 116),Z3077,Z3077⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5298,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1770,Z6450,Z1770,Z1770⟩,⟨(R u112 Z2376 112),(R (R (R Z7024 u6 6) u70 70) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7717,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3579,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1247 96),Z5649,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1995,(R (R Z6715 u6 6) u70 70),Z1995,Z1995⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7235,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z360,Z3831,Z360,Z360⟩,⟨(R u96 Z1450 96),(R (R Z5879 u6 6) u70 70),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2162,Z6851,Z2162,Z2162⟩,⟨Z2962,(R Z7371 u116 116),Z2962,Z2962⟩⟩,⟨⟨Z605,Z4900,Z605,Z605⟩,⟨(R u32 Z1628 32),(R Z6114 u82 82),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2254 48),(R (R (R Z6957 u6 6) u70 70) u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7649,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z1005,Z5371,Z1005,Z1005⟩,⟨Z1821,Z6500,Z1821,Z1821⟩,⟨(R u48 Z2408 48),(R Z7062 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3339,(R Z7748 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z182,Z3649,Z182,Z182⟩,⟨Z1315,Z5712,Z1315,Z1315⟩,⟨Z2025,Z6738,Z2025,Z2025⟩,⟨Z2772,Z7262,Z2772,Z2772⟩⟩,⟨⟨Z497,Z3869,Z497,Z497⟩,⟨(R u77 Z1502 77),Z5997,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2183,Z6882,Z2183,Z2183⟩,⟨Z2998,(R Z7503 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5001,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1653 96),Z6164,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2295,(R (R (R Z6986 u6 6) u70 70) u116 116),Z2295,Z2295⟩,⟨Z3191,Z7670,Z3191,Z3191⟩⟩,⟨⟨(R Z1090 u81 81),Z5436,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1865 u116 116),Z6560,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u48 Z2458 48),Z7117,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3417,Z7775,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3684,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1357 u82 82),Z5778,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u112 Z2067 112),Z6777,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2823 119),Z7285,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z519,Z4320,Z519,Z519⟩,⟨(R u32 Z1533 32),(R (R (R Z6046 u6 6) u70 70) u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2206,(R (R Z6905 u6 6) u70 70),Z2206,Z2206⟩,⟨Z3035,(R (R Z7525 u82 82) u116 116),Z3035,Z3035⟩⟩,⟨⟨Z741,Z5156,Z741,Z741⟩,⟨(R (R Z1737 u33 33) u50 50),Z6226,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u77 Z2337 77),(R (R Z7004 u6 6) u70 70),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨(R Z3235 u55 55),Z7695,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1162,Z5470,Z1162,Z1162⟩,⟨Z1906,Z6600,Z1906,Z1906⟩,⟨(R u112 Z2482 112),(R Z7152 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3458,(R Z7803 u116 116),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3525,Z7846,Z35⟩,⟨(R u32 Z1218 32),Z5584,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1962,Z6652,Z1962,Z1962⟩,⟨(R u51 Z2634 51),(R Z7205 u82 82),(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z335,Z3763,Z335,Z335⟩,⟨(R u32 Z1418 32),Z5861,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2141,Z6832,Z2141,Z2141⟩,⟨(R u113 Z2924 113),Z7351,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z565,Z4779,Z565,Z565⟩,⟨(R u32 Z1581 32),(R (R Z6083 u6 6) u70 70),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2236,(R (R Z6929 u6 6) u70 70),Z2236,Z2236⟩,⟨(R Z3100 u116 116),(R Z7566 u82 82),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5312,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u51 Z1775 51),Z6460,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2386 112),(R (R Z7029 u6 6) u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3321,Z7725,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5661,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2007,(R (R Z6721 u6 6) u70 70),Z2007,Z2007⟩,⟨(R u113 Z2725 113),Z7239,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z401 u70 70),Z3848,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u96 Z1457 96),(R (R Z5954 u6 6) u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2167,(R Z6857 u116 116),Z2167,Z2167⟩,⟨(R (R Z2971 u50 50) u57 57),Z7381,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z616,Z4925,Z616,Z616⟩,⟨(R u32 Z1640 32),Z6134,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2261 48),(R (R Z6973 u6 6) u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3152,Z7653,Z3152,Z3152⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5411,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1834,Z6508,Z1834,Z1834⟩,⟨(R u112 Z2428 112),(R Z7083 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3357,Z7753,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z186,Z3654,Z186,Z186⟩,⟨Z1327,Z5716,Z1327,Z1327⟩,⟨(R u48 Z2038 48),Z6745,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2777,(R Z7266 u116 116),Z2777,Z2777⟩⟩,⟨⟨Z501,Z3874,Z501,Z501⟩,⟨(R u77 Z1508 77),(R Z6006 u116 116),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2187,(R (R Z6890 u6 6) u70 70),Z2187,Z2187⟩,⟨Z3006,(R Z7507 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z671,Z5031,Z671,Z671⟩,⟨(R u96 Z1657 96),Z6190,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2309,(R (R Z6991 u6 6) u70 70),Z2309,Z2309⟩,⟨Z3202,(R Z7676 u116 116),Z3202,Z3202⟩⟩,⟨⟨Z1095,Z5440,Z1095,Z1095⟩,⟨(R Z1869 u116 116),Z6567,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u48 Z2465 48),(R Z7122 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3427,Z7780,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3703,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1376,Z5787,Z1376,Z1376⟩,⟨(R u112 Z2074 112),(R Z6796 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 Z2833 119),(R Z7311 u82 82),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z529,Z4360,Z529,Z529⟩,⟨(R u96 Z1548 96),(R (R Z6058 u6 6) u70 70),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2214,(R (R Z6909 u6 6) u70 70),Z2214,Z2214⟩,⟨(R Z3046 u115 115),(R Z7532 u82 82),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z747 u13 13),Z5191,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1752,Z6284,Z1752,Z1752⟩,⟨(R u77 Z2341 77),(R (R Z7009 u6 6) u70 70),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨(R u119 Z3251 119),Z7700,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u83 Z1180 83),Z5479,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1919,Z6612,Z1919,Z1919⟩,⟨(R u112 Z2487 112),(R Z7161 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3464,Z7810,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3553,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z1232 96),Z5616,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1974 u70 70),(R Z6668 u116 116),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2646,(R Z7212 u82 82),Z2646,Z2646⟩⟩,⟨⟨Z342,Z3813,Z342,Z342⟩,⟨(R u32 Z1426 32),Z5865,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2146,Z6840,Z2146,Z2146⟩,⟨(R u113 Z2933 113),Z7360,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z574,Z4807,Z574,Z574⟩,⟨(R u96 Z1601 96),(R (R Z6091 u6 6) u70 70),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2240,(R (R (R Z6948 u6 6) u70 70) u82 82),Z2240,Z2240⟩,⟨Z3105,(R Z7637 u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u83 Z967 83),Z5322,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R Z1787 u33 33),Z6468,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2390 112),(R (R Z7036 u6 6) u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3325,Z7736,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z160,Z3618,Z160,Z160⟩,⟨Z1287,Z5693,Z1287,Z1287⟩,⟨Z2016,(R (R (R Z6725 u6 6) u70 70) u116 116),Z2016,Z2016⟩,⟨Z2749,Z7250,Z2749,Z2749⟩⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,⟨Z1477,Z5962,Z1477,Z1477⟩,⟨Z2171,Z6866,Z2171,Z2171⟩,⟨Z2989,(R Z7386 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u77 Z652 77),Z4931,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1645 96),Z6144,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2275 112),(R (R Z6977 u6 6) u70 70),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3157,Z7659,Z3157,Z3157⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5417,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1844,Z6532,Z1844,Z1844⟩,⟨(R u112 Z2432 112),Z7108,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3388,Z7761,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3661,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1339,Z5745,Z1339,Z1339⟩,⟨(R u48 Z2045 48),Z6752,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2782,(R Z7272 u116 116),Z2782,Z2782⟩⟩,⟨⟨(R Z506 u73 73),Z3880,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u77 Z1512 77),Z6022,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2192,(R (R Z6894 u6 6) u70 70),Z2192,Z2192⟩,⟨(R u51 Z3017 51),(R Z7513 u82 82),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z5051,(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6202,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2319 u13 13),(R (R (R Z6995 u6 6) u70 70) u116 116),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3207,Z7681,Z3207,Z3207⟩⟩,⟨⟨Z1130,Z5454,Z1130,Z1130⟩,⟨Z1880,(R Z6578 u116 116),Z1880,Z1880⟩,⟨(R u112 Z2474 112),Z7127,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3436,Z7789,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z304,Z3710,Z304,Z304⟩,⟨(R u83 Z1394 83),Z5808,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6801 u82 82),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7332,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R Z533 u9 9),Z4720,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1558 96),(R (R Z6066 u6 6) u70 70),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2223,(R (R Z6914 u6 6) u70 70),Z2223,Z2223⟩,⟨(R Z3051 u115 115),(R Z7537 u82 82),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u77 Z764 77),Z5213,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1756,(R Z6370 u82 82),Z1756,Z1756⟩,⟨(R u48 Z2350 48),(R (R Z7014 u6 6) u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,Z7705,Z3264,Z3264⟩⟩,⟨⟨(R u119 (R u83 Z1187 83) 119),Z5495,(R u119 (R u83 Z1187 83) 119),(R u119 (R u83 Z1187 83) 119)⟩,⟨Z1924,Z6624,Z1924,Z1924⟩,⟨(R u113 Z2515 113),Z7170,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,(R Z7820 u116 116),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3510,Z7830,(R u1 Z4 1)⟩,⟨Z1201,Z5505,Z1201,Z1201⟩,⟨(R Z1948 u6 6),Z6635,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u113 Z2554 113),Z7177,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z319,Z3735,Z319,Z319⟩,⟨(R u83 Z1401 83),Z5816,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2130,Z6822,Z2130,Z2130⟩,⟨(R Z2864 u55 55),Z7341,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z545,Z4745,Z545,Z545⟩,⟨(R u32 Z1574 32),(R (R Z6076 u6 6) u70 70),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2228,(R (R Z6921 u6 6) u70 70),Z2228,Z2228⟩,⟨Z3073,(R Z7544 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5277,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1762,(R Z6384 u82 82),Z1762,Z1762⟩,⟨(R u48 Z2363 48),(R (R Z7020 u6 6) u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7713,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3561,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1242 96),Z5645,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1988,Z6712,Z1988,Z1988⟩,⟨(R u113 Z2712 113),Z7231,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3828,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1444 96),Z5870,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2156,Z6848,Z2156,Z2156⟩,⟨Z2946,Z7368,Z2946,Z2946⟩⟩,⟨⟨Z593,Z4848,Z593,Z593⟩,⟨(R u96 Z1606 96),(R (R Z6100 u6 6) u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2248 48),(R (R (R (R Z6953 u6 6) u70 70) u82 82) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7645,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z989,Z5368,Z989,Z989⟩,⟨(R (R Z1817 u67 67) u115 115),Z6486,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2405 48),Z7056,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3333,(R Z7742 u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z178,Z3637,Z178,Z178⟩,⟨(R (R Z1306 u73 73) u81 81),Z5704,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2021,(R Z6734 u82 82),Z2021,Z2021⟩,⟨(R (R Z2759 u50 50) u53 53),Z7257,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z483 u9 9),Z3864,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u77 Z1498 77),Z5992,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2180,Z6876,Z2180,Z2180⟩,⟨Z2995,Z7396,Z2995,Z2995⟩⟩,⟨⟨(R u77 Z660 77),Z4959,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1650 96),Z6152,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2286 112),(R (R Z6983 u6 6) u70 70),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3184,Z7665,Z3184,Z3184⟩⟩,⟨⟨Z1071,Z5433,Z1071,Z1071⟩,⟨Z1853,Z6549,Z1853,Z1853⟩,⟨(R u112 Z2437 112),Z7113,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3397,(R Z7770 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3672,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1354 u82 82),Z5751,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u112 Z2061 112),Z6769,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2815 119),(R Z7281 u116 116),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z512,Z3885,Z512,Z512⟩,⟨(R u32 Z1522 32),(R (R Z6036 u6 6) u70 70),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2203,(R (R Z6900 u6 6) u70 70),Z2203,Z2203⟩,⟨Z3029,(R Z7522 u82 82),Z3029,Z3029⟩⟩,⟨⟨Z716,Z5068,Z716,Z716⟩,⟨(R Z1734 u33 33),Z6214,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u77 Z2331 77),(R (R Z7001 u6 6) u70 70),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨(R Z3232 u55 55),Z7689,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R (R Z1146 u70 70) u82 82),Z5467,(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z1899,Z6592,Z1899,Z1899⟩,⟨(R u112 Z2479 112),Z7143,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3454,Z7798,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R Z7840 u116 116),(R u65 Z23 65)⟩,⟨(R u32 Z1212 32),Z5566,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1955,Z6644,Z1955,Z1955⟩,⟨(R u51 (R u49 Z2578 49) 51),Z7186,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z329,Z3760,Z329,Z329⟩,⟨Z1409,Z5849,Z1409,Z1409⟩,⟨(R Z2135 u73 73),Z6828,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u119 Z2870 119),Z7345,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4767,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1578 32),(R (R (R Z6080 u6 6) u70 70) u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2232,(R (R Z6925 u6 6) u70 70),Z2232,Z2232⟩,⟨Z3078,(R (R Z7555 u82 82) u116 116),Z3078,Z3078⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5307,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u51 Z1771 51),Z6452,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2377 112),(R (R (R Z7025 u6 6) u70 70) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3317,(R Z7718 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1254,Z5651,Z1254,Z1254⟩,⟨(R Z1998 u55 55),(R (R (R Z6717 u6 6) u70 70) u82 82),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7236,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R Z377 u6 6),Z3832,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u96 Z1451 96),Z5926,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2164,Z6854,Z2164,Z2164⟩,⟨Z2965,Z7375,Z2965,Z2965⟩⟩,⟨⟨Z606,Z4902,Z606,Z606⟩,⟨(R u32 Z1632 32),Z6122,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2255 48),(R (R (R Z6958 u6 6) u70 70) u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3134,Z7650,Z3134,Z3134⟩⟩,⟨⟨(R Z1014 u19 19),Z5372,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z1822,Z6502,Z1822,Z1822⟩,⟨(R u48 Z2409 48),Z7063,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3341,Z7749,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z183,Z3651,Z183,Z183⟩,⟨Z1316,Z5713,Z1316,Z1316⟩,⟨Z2030,Z6741,Z2030,Z2030⟩,⟨Z2773,Z7263,Z2773,Z2773⟩⟩,⟨⟨Z498,Z3870,Z498,Z498⟩,⟨Z1503,Z5998,Z1503,Z1503⟩,⟨Z2184,(R (R Z6885 u6 6) u70 70),Z2184,Z2184⟩,⟨Z2999,(R Z7504 u82 82),Z2999,Z2999⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5016,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1654 96),(R Z6178 u82 82),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2300,(R (R Z6987 u6 6) u70 70),Z2300,Z2300⟩,⟨Z3192,Z7671,Z3192,Z3192⟩⟩,⟨⟨(R Z1091 u81 81),Z5437,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1866,Z6562,Z1866,Z1866⟩,⟨(R u48 Z2459 48),Z7118,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3418,(R Z7776 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3697,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1358 u82 82),Z5781,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u112 Z2070 112),Z6778,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2827 119),Z7286,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z520,Z4332,Z520,Z520⟩,⟨(R u32 Z1535 32),(R (R (R Z6048 u6 6) u70 70) u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2208,(R (R Z6906 u6 6) u70 70),Z2208,Z2208⟩,⟨Z3037,(R Z7528 u82 82),Z3037,Z3037⟩⟩,⟨⟨Z742,Z5166,Z742,Z742⟩,⟨Z1749,Z6228,Z1749,Z1749⟩,⟨Z2338,(R (R Z7006 u6 6) u70 70),Z2338,Z2338⟩,⟨(R Z3236 u55 55),Z7697,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z1173 u19 19) u55 55),Z5475,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1911,Z6602,Z1911,Z1911⟩,⟨(R u112 Z2483 112),Z7156,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3460,(R Z7805 u116 116),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3536,Z7847,(R u1 Z37 1)⟩,⟨(R u32 Z1219 32),Z5597,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1971,(R Z6656 u116 116),Z1971,Z1971⟩,⟨(R u51 Z2636 51),(R Z7206 u82 82),(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨Z336,Z3764,Z336,Z336⟩,⟨(R u32 Z1419 32),Z5862,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2143,(R Z6833 u116 116),Z2143,Z2143⟩,⟨(R u113 Z2927 113),Z7352,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z567,Z4800,Z567,Z567⟩,⟨(R u32 Z1582 32),(R (R Z6084 u6 6) u70 70),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2237,(R (R Z6930 u6 6) u70 70),Z2237,Z2237⟩,⟨Z3101,Z7634,Z3101,Z3101⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5314,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1783,Z6462,Z1783,Z1783⟩,⟨(R u112 Z2387 112),(R (R Z7030 u6 6) u70 70),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3322,Z7733,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5671,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2009 119),(R (R Z6722 u6 6) u70 70),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u113 Z2726 113),Z7241,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z403 u70 70),Z3849,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1458 96),(R (R Z5955 u6 6) u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2168,Z6860,Z2168,Z2168⟩,⟨Z2978,Z7382,Z2978,Z2978⟩⟩,⟨⟨Z617,Z4928,Z617,Z617⟩,⟨(R u32 Z1642 32),Z6138,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2269 112),(R (R Z6974 u6 6) u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3153,(R Z7654 u116 116),Z3153,Z3153⟩⟩,⟨⟨Z1042,Z5412,Z1042,Z1042⟩,⟨Z1839,(R Z6512 u116 116),Z1839,Z1839⟩,⟨(R u112 Z2429 112),(R Z7087 u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3359,(R Z7754 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z187,Z3656,Z187,Z187⟩,⟨Z1333,Z5732,Z1333,Z1333⟩,⟨(R u48 Z2039 48),Z6746,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2779,Z7267,Z2779,Z2779⟩⟩,⟨⟨Z502,Z3875,Z502,Z502⟩,⟨(R u77 Z1509 77),(R Z6008 u116 116),(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨Z2188,(R (R Z6891 u6 6) u70 70),Z2188,Z2188⟩,⟨(R u51 Z3007 51),(R Z7509 u82 82),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z690,Z5042,Z690,Z690⟩,⟨(R u96 Z1658 96),Z6192,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2312,(R (R Z6992 u6 6) u70 70),Z2312,Z2312⟩,⟨Z3203,(R Z7677 u116 116),Z3203,Z3203⟩⟩,⟨⟨Z1096,Z5441,Z1096,Z1096⟩,⟨(R Z1870 u116 116),Z6570,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u48 Z2471 48),Z7123,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3428,(R Z7782 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z300,Z3704,Z300,Z300⟩,⟨(R Z1385 u19 19),Z5788,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R u112 Z2076 112),(R Z6797 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7312 u82 82),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z530,Z4396,Z530,Z530⟩,⟨(R u96 Z1549 96),(R (R Z6062 u6 6) u70 70),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2217,(R (R Z6910 u6 6) u70 70),Z2217,Z2217⟩,⟨(R Z3047 u115 115),(R (R Z7533 u82 82) u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z748 u13 13),Z5192,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1753,Z6292,Z1753,Z1753⟩,⟨Z2342,(R (R (R Z7010 u6 6) u70 70) u116 116),Z2342,Z2342⟩,⟨(R u119 Z3252 119),Z7702,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u119 (R u83 Z1181 83) 119),Z5480,(R u119 (R u83 Z1181 83) 119),(R u119 (R u83 Z1181 83) 119)⟩,⟨Z1920,Z6618,Z1920,Z1920⟩,⟨(R u113 Z2507 113),(R Z7162 u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,Z7811,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3555,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1235 96),Z5624,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1975 u70 70),(R Z6672 u116 116),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2647,Z7227,Z2647,Z2647⟩⟩,⟨⟨Z346,Z3817,Z346,Z346⟩,⟨(R u32 Z1430 32),Z5866,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2150,(R Z6842 u116 116),Z2150,Z2150⟩,⟨(R u113 Z2934 113),Z7361,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z581,Z4808,Z581,Z581⟩,⟨(R u96 Z1602 96),(R (R Z6092 u6 6) u70 70),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2241,(R (R (R Z6949 u6 6) u70 70) u82 82),Z2241,Z2241⟩,⟨Z3108,Z7641,Z3108,Z3108⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5323,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1796,(R Z6469 u116 116),Z1796,Z1796⟩,⟨Z2401,(R Z7039 u82 82),Z2401,Z2401⟩,⟨Z3326,Z7738,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z161,Z3619,Z161,Z161⟩,⟨Z1293,Z5697,Z1293,Z1293⟩,⟨(R u119 Z2017 119),(R (R Z6726 u6 6) u70 70),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2750,(R Z7251 u116 116),Z2750,Z2750⟩⟩,⟨⟨Z471,Z3860,Z471,Z471⟩,⟨Z1484,Z5963,Z1484,Z1484⟩,⟨Z2172,Z6867,Z2172,Z2172⟩,⟨Z2991,(R Z7387 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u77 Z653 77),Z4932,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1646 96),(R Z6145 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2279 112),(R (R Z6979 u6 6) u70 70),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3158,Z7660,Z3158,Z3158⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5418,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1845,Z6534,Z1845,Z1845⟩,⟨(R u112 Z2433 112),Z7109,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3392,Z7762,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3665,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1340,Z5747,Z1340,Z1340⟩,⟨(R u48 Z2047 48),Z6759,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2783,Z7276,Z2783,Z2783⟩⟩,⟨⟨(R Z507 u73 73),Z3881,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1514,(R (R Z6030 u6 6) u70 70),Z1514,Z1514⟩,⟨Z2193,(R (R (R Z6895 u6 6) u70 70) u116 116),Z2193,Z2193⟩,⟨Z3018,(R Z7515 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z697 u6 6),Z5053,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6206,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2320 u13 13),(R (R Z6996 u6 6) u70 70),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3208,Z7685,Z3208,Z3208⟩⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z5455,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨(R Z1893 u33 33),(R Z6580 u116 116),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u112 Z2475 112),(R Z7131 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3437,Z7794,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z308,Z3712,Z308,Z308⟩,⟨(R u83 Z1395 83),Z5809,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6804 u82 82),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7333,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R Z534 u9 9),Z4728,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1559 96),(R (R Z6068 u6 6) u70 70),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2224,(R (R Z6915 u6 6) u70 70),Z2224,Z2224⟩,⟨Z3052,(R Z7538 u82 82),Z3052,Z3052⟩⟩,⟨⟨(R u77 Z765 77),Z5214,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1758,(R Z6374 u82 82),Z1758,Z1758⟩,⟨(R u48 Z2352 48),(R (R Z7015 u6 6) u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7706 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u119 Z1190 119),Z5497,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1925,Z6628,Z1925,Z1925⟩,⟨(R u113 Z2516 113),Z7171,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3491,(R Z7821 u116 116),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3512,Z7831,(R u1 Z8 1)⟩,⟨(R u32 Z1206 32),Z5506,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1950 u6 6),Z6636,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u113 Z2556 113),Z7179,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z320,Z3756,Z320,Z320⟩,⟨(R u83 Z1403 83),Z5834,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R Z2131 u73 73),(R Z6823 u116 116),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R Z2865 u55 55),Z7342,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z548,Z4746,Z548,Z548⟩,⟨(R u32 Z1575 32),(R (R (R Z6077 u6 6) u70 70) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2229,(R (R Z6922 u6 6) u70 70),Z2229,Z2229⟩,⟨Z3074,(R (R Z7546 u82 82) u116 116),Z3074,Z3074⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5279,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1763,(R Z6396 u82 82),Z1763,Z1763⟩,⟨(R u48 Z2364 48),(R (R Z7021 u6 6) u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7715,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3566,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u96 Z1244 96),Z5646,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1990,(R (R Z6713 u6 6) u70 70),Z1990,Z1990⟩,⟨(R u113 Z2713 113),(R Z7232 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z353,Z3829,Z353,Z353⟩,⟨(R u96 Z1445 96),Z5871,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2158,Z6849,Z2158,Z2158⟩,⟨Z2958,Z7369,Z2958,Z2958⟩⟩,⟨⟨Z594,Z4867,Z594,Z594⟩,⟨(R u96 Z1607 96),Z6102,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2249 48),(R (R (R Z6954 u6 6) u70 70) u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7646 u116 116),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z1002,Z5369,Z1002,Z1002⟩,⟨Z1818,Z6488,Z1818,Z1818⟩,⟨(R u48 Z2406 48),Z7057,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3335,Z7743,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z179,Z3639,Z179,Z179⟩,⟨Z1307,Z5706,Z1307,Z1307⟩,⟨(R u119 Z2022 119),Z6736,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2770,(R Z7259 u116 116),Z2770,Z2770⟩⟩,⟨⟨(R Z484 u9 9),Z3866,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1499,Z5994,Z1499,Z1499⟩,⟨Z2181,Z6877,Z2181,Z2181⟩,⟨Z2996,Z7397,Z2996,Z2996⟩⟩,⟨⟨(R u77 Z664 77),Z4970,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1651 96),Z6160,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2287 112),(R (R Z6984 u6 6) u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3189,(R Z7667 u116 116),Z3189,Z3189⟩⟩,⟨⟨Z1082,Z5434,Z1082,Z1082⟩,⟨Z1857,Z6551,Z1857,Z1857⟩,⟨(R u48 Z2456 48),Z7115,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3399,Z7771,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3675,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1355 u82 82),Z5760,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u112 Z2064 112),Z6772,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2821 119),(R Z7282 u116 116),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z517,Z3886,Z517,Z517⟩,⟨(R u32 Z1523 32),(R (R Z6038 u6 6) u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2204,(R (R Z6901 u6 6) u70 70),Z2204,Z2204⟩,⟨Z3031,(R Z7523 u82 82),Z3031,Z3031⟩⟩,⟨⟨(R Z723 u70 70),Z5089,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6222,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2333,(R (R Z7002 u6 6) u70 70),Z2333,Z2333⟩,⟨(R Z3233 u55 55),Z7690,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5468,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z1901,Z6594,Z1901,Z1901⟩,⟨(R u112 Z2480 112),(R Z7146 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3455,Z7800,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3522,(R Z7841 u116 116),(R u65 Z30 65)⟩,⟨(R u32 Z1215 32),Z5581,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1956,Z6646,Z1956,Z1956⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7187,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z330,Z3761,Z330,Z330⟩,⟨Z1413,Z5852,Z1413,Z1413⟩,⟨Z2136,Z6829,Z2136,Z2136⟩,⟨(R Z2892 u116 116),Z7346,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4776,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1579 32),(R (R Z6081 u6 6) u70 70),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2233,(R (R (R Z6926 u6 6) u70 70) u116 116),Z2233,Z2233⟩,⟨Z3081,(R (R Z7556 u82 82) u116 116),Z3081,Z3081⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5309,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u51 Z1773 51),Z6457,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2378 112),(R (R (R Z7026 u6 6) u70 70) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3318,(R Z7720 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1255,Z5652,Z1255,Z1255⟩,⟨Z2004,(R (R Z6719 u6 6) u70 70),Z2004,Z2004⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7237,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z378,Z3842,Z378,Z378⟩,⟨(R u96 Z1452 96),(R Z5930 u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2165,Z6855,Z2165,Z2165⟩,⟨(R (R Z2967 u50 50) u57 57),Z7376,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z612,Z4903,Z612,Z612⟩,⟨(R u32 Z1636 32),Z6126,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2259 48),(R (R Z6971 u6 6) u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3141,Z7651,Z3141,Z3141⟩⟩,⟨⟨(R u83 Z1021 83),Z5381,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1828,Z6504,Z1828,Z1828⟩,⟨(R u48 Z2410 48),Z7065,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3351,Z7751,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z184,Z3652,Z184,Z184⟩,⟨Z1317,Z5714,Z1317,Z1317⟩,⟨(R u48 Z2032 48),(R Z6742 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2774,Z7264,Z2774,Z2774⟩⟩,⟨⟨Z499,Z3871,Z499,Z499⟩,⟨(R u77 Z1504 77),Z5999,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2185,(R (R (R Z6887 u6 6) u70 70) u82 82),Z2185,Z2185⟩,⟨(R u51 Z3004 51),(R Z7505 u82 82),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5020,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1655 96),(R Z6180 u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2306,(R (R Z6989 u6 6) u70 70),Z2306,Z2306⟩,⟨Z3193,(R Z7673 u116 116),Z3193,Z3193⟩⟩,⟨⟨(R Z1093 u81 81),Z5438,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1867 u116 116),Z6564,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u48 Z2461 48),Z7120,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3422,Z7777,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3699,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨(R Z1359 u82 82),Z5782,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u112 Z2071 112),(R Z6794 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 Z2828 119),Z7290,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z521,Z4344,Z521,Z521⟩,⟨(R u96 Z1546 96),(R (R Z6054 u6 6) u70 70),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2209,(R (R Z6907 u6 6) u70 70),Z2209,Z2209⟩,⟨Z3038,(R Z7529 u82 82),Z3038,Z3038⟩⟩,⟨⟨(R Z745 u13 13),Z5178,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1750,(R Z6272 u116 116),Z1750,Z1750⟩,⟨(R u77 Z2339 77),(R (R Z7007 u6 6) u70 70),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u119 Z3248 119),Z7698,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R (R Z1174 u19 19) u55 55),Z5476,(R (R Z1174 u19 19) u55 55),(R (R Z1174 u19 19) u55 55)⟩,⟨Z1912,Z6604,Z1912,Z1912⟩,⟨(R u112 Z2484 112),(R Z7158 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3462,(R Z7806 u116 116),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3540,Z7848,(R u1 Z38 1)⟩,⟨(R u32 Z1221 32),Z5613,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1972 u70 70),(R Z6664 u116 116),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u51 Z2638 51),(R Z7208 u82 82),(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨Z340,Z3799,Z340,Z340⟩,⟨(R u32 Z1420 32),Z5863,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2144,Z6834,Z2144,Z2144⟩,⟨(R u113 Z2928 113),(R Z7356 u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z568,Z4802,Z568,Z568⟩,⟨(R u96 Z1599 96),(R (R Z6089 u6 6) u70 70),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2238,(R (R Z6931 u6 6) u70 70),Z2238,Z2238⟩,⟨(R Z3103 u116 116),Z7635,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5317,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u51 Z1784 51),Z6464,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2388 112),(R (R Z7034 u6 6) u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3323,Z7734,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z158,Z3616,Z158,Z158⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5679,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2013 119),(R (R Z6723 u6 6) u70 70),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2734,(R Z7242 u116 116),Z2734,Z2734⟩⟩,⟨⟨Z404,Z3854,Z404,Z404⟩,⟨Z1466,(R (R Z5956 u6 6) u70 70),Z1466,Z1466⟩,⟨Z2169,Z6861,Z2169,Z2169⟩,⟨Z2984,(R Z7383 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u77 Z647 77),Z4929,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1643 96),Z6140,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2273 112),(R (R Z6975 u6 6) u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3155,Z7657,Z3155,Z3155⟩⟩,⟨⟨Z1044,Z5413,Z1044,Z1044⟩,⟨Z1840,Z6516,Z1840,Z1840⟩,⟨(R u112 Z2430 112),(R (R Z7089 u82 82) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3384,(R Z7756 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3658,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1336,Z5743,Z1336,Z1336⟩,⟨(R u48 Z2041 48),Z6747,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2780,Z7269,Z2780,Z2780⟩⟩,⟨⟨Z503,Z3876,Z503,Z503⟩,⟨Z1510,Z6012,Z1510,Z1510⟩,⟨Z2189,(R (R Z6892 u6 6) u70 70),Z2189,Z2189⟩,⟨Z3009,(R Z7510 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R (R Z692 u6 6) u13 13),Z5047,(R (R Z692 u6 6) u13 13),(R (R Z692 u6 6) u13 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6198,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2317 u13 13),(R (R Z6993 u6 6) u70 70),(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3205,Z7679,Z3205,Z3205⟩⟩,⟨⟨Z1100,Z5442,Z1100,Z1100⟩,⟨Z1871,Z6574,Z1871,Z1871⟩,⟨(R u112 Z2472 112),Z7125,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3433,(R Z7784 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z302,Z3706,Z302,Z302⟩,⟨(R u83 Z1388 83),Z5801,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2083,(R Z6798 u82 82),Z2083,Z2083⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z7314 u82 82) u116 116),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z531,Z4512,Z531,Z531⟩,⟨(R u96 Z1556 96),(R (R Z6063 u6 6) u70 70),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2218,(R (R (R Z6911 u6 6) u70 70) u116 116),Z2218,Z2218⟩,⟨(R Z3049 u115 115),(R Z7534 u82 82),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z749,Z5208,Z749,Z749⟩,⟨Z1754,(R Z6356 u82 82),Z1754,Z1754⟩,⟨Z2348,(R (R Z7011 u6 6) u70 70),Z2348,Z2348⟩,⟨(R u119 Z3255 119),Z7703,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u83 Z1185 83),Z5482,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨Z1922,Z6620,Z1922,Z1922⟩,⟨(R u113 Z2508 113),Z7164,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3467,Z7815,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3557,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1236 96),Z5634,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1976 u70 70),Z6684,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2648,Z7228,Z2648,Z2648⟩⟩,⟨⟨(R Z347 u67 67),Z3823,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1431 32),Z5867,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2151,Z6843,Z2151,Z2151⟩,⟨(R u113 Z2936 113),Z7362,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z588,Z4809,Z588,Z588⟩,⟨(R u96 Z1603 96),(R (R Z6094 u6 6) u70 70),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2242,(R (R (R Z6950 u6 6) u70 70) u82 82),Z2242,Z2242⟩,⟨Z3109,Z7642,Z3109,Z3109⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5342,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1812 u115 115),(R Z6472 u116 116),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2402 48),Z7042,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3327,Z7739,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z162,Z3620,Z162,Z162⟩,⟨(R (R Z1301 u73 73) u81 81),Z5699,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2018,(R (R Z6728 u6 6) u70 70),Z2018,Z2018⟩,⟨Z2754,Z7254,Z2754,Z2754⟩⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,⟨(R Z1487 u13 13),Z5964,(R Z1487 u13 13),(R Z1487 u13 13)⟩,⟨Z2176,(R Z6872 u116 116),Z2176,Z2176⟩,⟨Z2992,Z7390,Z2992,Z2992⟩⟩,⟨⟨(R u77 Z654 77),Z4947,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1647 96),(R Z6146 u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2280 112),(R (R Z6980 u6 6) u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3163,(R Z7661 u116 116),Z3163,Z3163⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5423,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1846,Z6536,Z1846,Z1846⟩,⟨(R u112 Z2434 112),Z7110,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3393,Z7766,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3666,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1343,Z5748,Z1343,Z1343⟩,⟨(R u48 Z2048 48),Z6763,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2784,Z7277,Z2784,Z2784⟩⟩,⟨⟨(R Z508 u73 73),Z3882,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1519,(R (R Z6032 u6 6) u70 70),Z1519,Z1519⟩,⟨Z2200,(R (R Z6896 u6 6) u70 70),Z2200,Z2200⟩,⟨(R u51 Z3019 51),(R (R Z7516 u82 82) u116 116),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u77 Z703 77),Z5055,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1712,Z6208,Z1712,Z1712⟩,⟨Z2326,(R (R Z6998 u6 6) u70 70),Z2326,Z2326⟩,⟨Z3210,Z7686,Z3210,Z3210⟩⟩,⟨⟨(R Z1143 u82 82),Z5459,(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6581,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2476 112),Z7135,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3439,Z7795,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z309,Z3716,Z309,Z309⟩,⟨Z1396,Z5811,Z1396,Z1396⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6818,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2840,Z7334,Z2840,Z2840⟩⟩,⟨⟨(R Z536 u9 9),Z4732,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1560 96),(R (R Z6070 u6 6) u70 70),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2225,(R (R Z6916 u6 6) u70 70),Z2225,Z2225⟩,⟨Z3054,(R Z7539 u82 82),Z3054,Z3054⟩⟩,⟨⟨Z775,Z5229,Z775,Z775⟩,⟨Z1759,(R (R Z6378 u82 82) u116 116),Z1759,Z1759⟩,⟨(R u48 Z2359 48),(R (R (R Z7016 u6 6) u70 70) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7707,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u83 Z1191 83),Z5498,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1929,(R Z6630 u116 116),Z1929,Z1929⟩,⟨(R u113 Z2518 113),Z7172,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3493,(R Z7822 u116 116),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3517,(R Z7835 u116 116),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1209 32),Z5507,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1951,Z6641,Z1951,Z1951⟩,⟨(R (R Z2574 u82 82) u116 116),Z7181,(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩⟩,⟨⟨Z323,Z3758,Z323,Z323⟩,⟨(R u83 Z1404 83),Z5836,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R Z2133 u73 73),Z6826,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2866,Z7343,Z2866,Z2866⟩⟩,⟨⟨Z557,Z4750,Z557,Z557⟩,⟨(R u32 Z1576 32),(R (R (R Z6078 u6 6) u70 70) u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2230,(R (R Z6923 u6 6) u70 70),Z2230,Z2230⟩,⟨Z3075,(R Z7549 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5286,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,(R Z6400 u82 82),Z1765,Z1765⟩,⟨(R u112 Z2375 112),(R (R (R Z7022 u6 6) u70 70) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7716,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1245 96),Z5647,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1992,(R (R Z6714 u6 6) u70 70),Z1992,Z1992⟩,⟨(R u113 Z2714 113),Z7233,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z359,Z3830,Z359,Z359⟩,⟨(R u96 Z1446 96),Z5872,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2159,(R Z6850 u116 116),Z2159,Z2159⟩,⟨Z2959,Z7370,Z2959,Z2959⟩⟩,⟨⟨Z600,Z4877,Z600,Z600⟩,⟨(R u96 Z1608 96),Z6106,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2253 48),(R (R (R Z6956 u6 6) u70 70) u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7647,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z1004,Z5370,Z1004,Z1004⟩,⟨Z1820,Z6492,Z1820,Z1820⟩,⟨(R u48 Z2407 48),Z7058,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3337,Z7746,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z181,Z3641,Z181,Z181⟩,⟨Z1309,Z5707,Z1309,Z1309⟩,⟨(R u119 Z2023 119),Z6737,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2771,Z7260,Z2771,Z2771⟩⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,⟨(R u77 Z1500 77),Z5996,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨Z2182,Z6881,Z2182,Z2182⟩,⟨Z2997,(R Z7502 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4974,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1652 96),Z6162,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2292,(R (R Z6985 u6 6) u70 70),Z2292,Z2292⟩,⟨Z3190,Z7668,Z3190,Z3190⟩⟩,⟨⟨(R Z1089 u81 81),Z5435,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1859,Z6552,Z1859,Z1859⟩,⟨(R u48 Z2457 48),Z7116,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3412,Z7774,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3679,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1356,Z5773,Z1356,Z1356⟩,⟨(R u112 Z2065 112),(R Z6773 u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2822 119),Z7284,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z518,Z3992,Z518,Z518⟩,⟨(R u32 Z1532 32),(R (R Z6040 u6 6) u70 70),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2205,(R (R (R Z6903 u6 6) u70 70) u82 82),Z2205,Z2205⟩,⟨Z3032,(R Z7524 u82 82),Z3032,Z3032⟩⟩,⟨⟨Z724,Z5137,Z724,Z724⟩,⟨(R (R Z1736 u33 33) u50 50),Z6224,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u77 Z2334 77),(R (R (R Z7003 u6 6) u70 70) u116 116),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3234,(R Z7691 u116 116),Z3234,Z3234⟩⟩,⟨⟨Z1148,Z5469,Z1148,Z1148⟩,⟨Z1905,Z6596,Z1905,Z1905⟩,⟨(R u112 Z2481 112),Z7150,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3456,Z7801,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3524,(R Z7842 u116 116),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u32 Z1216 32),Z5583,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1958,Z6648,Z1958,Z1958⟩,⟨(R u51 Z2633 51),(R Z7203 u82 82),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z334,Z3762,Z334,Z334⟩,⟨(R u32 Z1414 32),Z5859,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2138,Z6831,Z2138,Z2138⟩,⟨(R u113 Z2921 113),(R Z7347 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4778,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1580 32),(R (R Z6082 u6 6) u70 70),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2235,(R (R Z6927 u6 6) u70 70),Z2235,Z2235⟩,⟨(R Z3099 u116 116),(R Z7559 u82 82),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5311,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1774,Z6459,Z1774,Z1774⟩,⟨(R u112 Z2385 112),(R (R Z7028 u6 6) u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3319,(R Z7721 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5658,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u119 Z2006 119),(R (R Z6720 u6 6) u70 70),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u113 Z2724 113),Z7238,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z379 u6 6),Z3847,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u96 Z1456 96),Z5942,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2166,Z6856,Z2166,Z2166⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7377 u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z614,Z4920,Z614,Z614⟩,⟨(R u32 Z1638 32),Z6132,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2260 48),(R (R Z6972 u6 6) u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3143,Z7652,Z3143,Z3143⟩⟩,⟨⟨(R u83 Z1023 83),Z5410,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1832,Z6506,Z1832,Z1832⟩,⟨(R u48 Z2411 48),Z7066,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3352,Z7752,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z185,Z3653,Z185,Z185⟩,⟨Z1325,Z5715,Z1325,Z1325⟩,⟨(R u48 Z2035 48),Z6743,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2776,Z7265,Z2776,Z2776⟩⟩,⟨⟨Z500,Z3872,Z500,Z500⟩,⟨Z1505,Z6002,Z1505,Z1505⟩,⟨Z2186,(R (R Z6889 u6 6) u70 70),Z2186,Z2186⟩,⟨Z3005,(R (R Z7506 u82 82) u116 116),Z3005,Z3005⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5030,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1656 96),Z6186,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2307,(R (R Z6990 u6 6) u70 70),Z2307,Z2307⟩,⟨Z3194,(R Z7675 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R Z1094 u81 81),Z5439,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1868 u116 116),Z6565,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u48 Z2462 48),Z7121,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3424,Z7779,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3701,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1360,Z5785,Z1360,Z1360⟩,⟨(R u112 Z2073 112),(R Z6795 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2829 119),(R Z7308 u82 82),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z522,Z4356,Z522,Z522⟩,⟨(R u96 Z1547 96),(R (R Z6056 u6 6) u70 70),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2210,(R (R Z6908 u6 6) u70 70),Z2210,Z2210⟩,⟨Z3044,(R Z7531 u82 82),Z3044,Z3044⟩⟩,⟨⟨(R Z746 u13 13),Z5189,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1751,Z6276,Z1751,Z1751⟩,⟨(R u77 Z2340 77),(R (R Z7008 u6 6) u70 70),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3250,(R Z7699 u116 116),Z3250,Z3250⟩⟩,⟨⟨(R u83 Z1175 83),Z5478,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨Z1918,(R Z6608 u116 116),Z1918,Z1918⟩,⟨(R u112 Z2485 112),(R Z7160 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3463,(R Z7807 u116 116),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3543,Z7852,(R u1 Z39 1)⟩,⟨(R u96 Z1229 96),Z5614,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1973 u70 70),(R Z6666 u116 116),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2645,(R (R Z7209 u82 82) u116 116),Z2645,Z2645⟩⟩,⟨⟨Z341,Z3810,Z341,Z341⟩,⟨(R u32 Z1425 32),Z5864,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2145,Z6839,Z2145,Z2145⟩,⟨(R u113 Z2930 113),Z7357,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z569,Z4803,Z569,Z569⟩,⟨(R u96 Z1600 96),(R (R Z6090 u6 6) u70 70),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2239,(R (R (R Z6947 u6 6) u70 70) u82 82),Z2239,Z2239⟩,⟨(R Z3104 u116 116),Z7636,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5320,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u51 Z1785 51),Z6466,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2389 112),(R (R Z7035 u6 6) u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3324,(R Z7735 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z159,Z3617,Z159,Z159⟩,⟨Z1281,Z5692,Z1281,Z1281⟩,⟨(R u119 Z2015 119),(R (R Z6724 u6 6) u70 70),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2748,Z7249,Z2748,Z2748⟩⟩,⟨⟨(R Z405 u70 70),Z3858,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1471,Z5958,Z1471,Z1471⟩,⟨Z2170,Z6864,Z2170,Z2170⟩,⟨Z2986,(R Z7385 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u77 Z648 77),Z4930,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1644 96),Z6142,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2274 112),(R (R (R Z6976 u6 6) u70 70) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3156,Z7658,Z3156,Z3156⟩⟩,⟨⟨Z1050,Z5414,Z1050,Z1050⟩,⟨Z1843,Z6524,Z1843,Z1843⟩,⟨(R u112 Z2431 112),(R Z7093 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3385,(R Z7758 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3660,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1337,Z5744,Z1337,Z1337⟩,⟨(R u48 Z2044 48),(R Z6750 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2781,Z7270,Z2781,Z2781⟩⟩,⟨⟨Z504,Z3878,Z504,Z504⟩,⟨(R u77 Z1511 77),Z6020,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨Z2191,(R (R Z6893 u6 6) u70 70),Z2191,Z2191⟩,⟨(R u51 Z3016 51),(R Z7512 u82 82),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R Z694 u13 13),Z5050,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6200,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2318 u13 13),(R (R Z6994 u6 6) u70 70),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3206,Z7680,Z3206,Z3206⟩⟩,⟨⟨Z1102,Z5453,Z1102,Z1102⟩,⟨Z1873,Z6576,Z1873,Z1873⟩,⟨(R u112 Z2473 112),Z7126,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3434,Z7788,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z303,Z3708,Z303,Z303⟩,⟨Z1390,Z5807,Z1390,Z1390⟩,⟨Z2084,(R (R Z6800 u82 82) u116 116),Z2084,Z2084⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7318 u82 82),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z532,Z4692,Z532,Z532⟩,⟨(R u96 Z1557 96),(R (R Z6064 u6 6) u70 70),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2219,(R (R Z6912 u6 6) u70 70),Z2219,Z2219⟩,⟨(R Z3050 u115 115),(R Z7536 u82 82),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u77 Z761 77),Z5209,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1755,(R Z6368 u82 82),Z1755,Z1755⟩,⟨(R u48 Z2349 48),(R (R Z7013 u6 6) u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3260,Z7704,Z3260,Z3260⟩⟩,⟨⟨(R u83 Z1186 83),Z5494,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z1923,Z6622,Z1923,Z1923⟩,⟨(R u113 Z2509 113),Z7165,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3488,(R Z7818 u116 116),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3559,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z1238 96),Z5638,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1977,Z6688,Z1977,Z1977⟩,⟨(R Z2654 u50 50),Z7229,(R Z2654 u50 50),(R Z2654 u50 50)⟩⟩,⟨⟨(R Z348 u67 67),Z3826,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1432 32),Z5868,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2153,Z6846,Z2153,Z2153⟩,⟨(R u113 Z2937 113),(R Z7364 u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z590,Z4810,Z590,Z590⟩,⟨(R u96 Z1604 96),(R (R Z6096 u6 6) u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2243 48),(R (R (R Z6951 u6 6) u70 70) u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3115,Z7643,Z3115,Z3115⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5362,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6476,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2403 48),(R Z7047 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3328,Z7740,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z164,Z3632,Z164,Z164⟩,⟨(R (R Z1304 u73 73) u81 81),Z5700,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u119 Z2019 119),(R (R Z6729 u6 6) u70 70),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7255,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z475,Z3862,Z475,Z475⟩,⟨(R Z1489 u13 13),Z5982,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2177,(R Z6873 u116 116),Z2177,Z2177⟩,⟨Z2993,Z7391,Z2993,Z2993⟩⟩,⟨⟨(R u77 Z658 77),Z4953,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1648 96),(R Z6147 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2281 112),(R (R Z6981 u6 6) u70 70),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3181,Z7662,Z3181,Z3181⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5431,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1848,(R Z6546 u116 116),Z1848,Z1848⟩,⟨(R u112 Z2435 112),Z7111,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3394,Z7768,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z194,Z3668,Z194,Z194⟩,⟨Z1349,Z5749,Z1349,Z1349⟩,⟨(R u48 Z2050 48),(R Z6765 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2785,(R Z7278 u116 116),Z2785,Z2785⟩⟩,⟨⟨(R Z509 u73 73),Z3883,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1520 32),(R (R Z6034 u6 6) u70 70),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2201,(R (R Z6898 u6 6) u70 70),Z2201,Z2201⟩,⟨Z3026,(R Z7517 u82 82),Z3026,Z3026⟩⟩,⟨⟨(R u77 Z704 77),Z5056,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1723,(R Z6210 u116 116),Z1723,Z1723⟩,⟨Z2327,(R (R Z6999 u6 6) u70 70),Z2327,Z2327⟩,⟨Z3211,Z7687,Z3211,Z3211⟩⟩,⟨⟨(R (R Z1144 u70 70) u82 82),Z5460,(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6582,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2477 112),Z7138,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3451,Z7796,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z310,Z3719,Z310,Z310⟩,⟨(R u83 Z1397 83),Z5813,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6820,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2852,Z7335,Z2852,Z2852⟩⟩,⟨⟨(R Z538 u9 9),Z4742,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1561 96),(R (R Z6072 u6 6) u70 70),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2226,(R (R (R Z6918 u6 6) u70 70) u82 82),Z2226,Z2226⟩,⟨Z3055,(R (R Z7540 u82 82) u116 116),Z3055,Z3055⟩⟩,⟨⟨Z777,Z5244,Z777,Z777⟩,⟨Z1760,(R (R Z6380 u82 82) u116 116),Z1760,Z1760⟩,⟨(R u48 Z2360 48),(R (R Z7017 u6 6) u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7709,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u119 (R u83 Z1192 83) 119),Z5503,(R u119 (R u83 Z1192 83) 119),(R u119 (R u83 Z1192 83) 119)⟩,⟨Z1930,(R Z6632 u116 116),Z1930,Z1930⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z7174 u82 82),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,⟨Z3495,Z7825,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32917 ok32917)
