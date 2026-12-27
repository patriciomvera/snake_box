import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s21835 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8043744272225569259548) (lf 286725) (lf 286725)) (node (lf 135252682399894) (lf 10066599958) (lf 135252682399894) (lf 135252682399894)) (node (lf 6241820701) (lf 1125984577425653786) (lf 6241820701) (lf 6241820701)) (lf 3473693)) (node (node (lf 82209907429036952849055752) (lf 8855220874082240544808) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 17114325175) (lf 15839010924) (lf 17114325175) (lf 17114325175)) (node (lf 13429734148749316948012) (lf 1126008766681628710) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3490125)) (node (node (lf 85837127663781805736280076) (lf 9150666020136072118318) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175256455500821782594) (lf 8781343808202534502408) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1684412239320891446) (lf 9076897070334237114436) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3473789)) (node (node (lf 1417261) (lf 9150566957436944203852) (lf 1417261) (lf 1417261)) (node (lf 134704470319301) (lf 9224416950041839468558) (lf 134704470319301) (lf 134704470319301)) (lf 115457138711704186097745982) (lf 9371720692151699734552))) (node (node (node (lf 9740205152083120300036) (lf 6862963501421172195358) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12416622745) (lf 17248239642) (lf 12416622745) (lf 12416622745)) (node (lf 6376054815) (lf 137447141064740) (lf 6376054815) (lf 6376054815)) (lf 3424553)) (node (node (lf 1237015) (lf 8855220876281263800364) (lf 1237015) (lf 1237015)) (node (lf 1564833) (lf 141302814277682) (lf 1564833) (lf 1564833)) (node (lf 13503584176538449985582) (lf 16778215474) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3440993)) (node (node (lf 52228882882575) (lf 9371783759039157452854) (lf 52228882882575) (lf 52228882882575)) (node (lf 130305886822541) (lf 9224254817156718952456) (lf 130305886822541) (lf 130305886822541)) (lf 66528305946681) (lf 1116988373153112110)) (node (node (lf 104465417232526) (lf 9372026973210245202010) (lf 104465417232526) (lf 104465417232526)) (node (lf 65426780905495) (lf 108861718052886) (lf 65426780905495) (lf 65426780905495)) (lf 3162371) (lf 6420178592157042720796))) (node (node (node (lf 9887797121270329483268) (lf 7600896314765679738910) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 137451571470490) (lf 1318950) (lf 137451571470490) (lf 137451571470490)) (node (lf 1777873) (lf 945863679390810148) (lf 1777873) (lf 1777873)) (lf 3359031)) (node (node (lf 10330428900450345598984) (lf 9298276000423524368428) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 680003) (lf 127554154201162) (lf 680003) (lf 680003)) (node (lf 9445818464107209818288) (lf 137452242026566) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3244397)) (node (node (lf 1319071) (lf 963872580610621498) (lf 1319071) (lf 1319071)) (node (lf 114363102445710) (lf 115458116829196) (lf 114363102445710) (lf 114363102445710)) (lf 67627146502203) (lf 9371648630159615164432)) (node (node (lf 11879653521) (lf 9127075848) (lf 11879653521) (lf 11879653521)) (node (lf 5973385241) (lf 9076897045045469675542) (lf 5973385241) (lf 5973385241)) (lf 3547567) (lf 756690504137375772))) (node (node (node (lf 43433863667727) (lf 8855355976573503766558) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091037) (lf 13154656324) (lf 16980091037) (lf 16980091037)) (node (lf 136355549880488) (lf 409638) (lf 136355549880488) (lf 136355549880488)) (lf 3211591)) (node (node (lf 10671595675) (lf 963865983540854830) (lf 10671595675) (lf 10671595675)) (node (lf 14362984647) (lf 1157562558757945448) (lf 14362984647) (lf 14362984647)) (node (lf 1675405039931916340) (lf 135255500439656) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3309943)) (node (node (lf 1324087980348203042) (lf 9298239979323086733370) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1522263958689046594) (lf 1125977980355772430) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 114852675792889672658419772) (lf 9150287705672744402968)) (node (node (lf 1499191) (lf 1157562552583929868) (lf 1499191) (lf 1499191)) (node (lf 67626341195803) (lf 107762474844186) (lf 67626341195803) (lf 67626341195803)) (lf 3277079) (lf 7527109337371195686940)))) (node (node (node (node (lf 4630585349) (lf 9371927859933582409756) (lf 4630585349) (lf 4630585349)) (node (lf 8120639543) (lf 1157540563022135318) (lf 8120639543) (lf 8120639543)) (node (lf 16980353243) (lf 9224263834251578359834) (lf 16980353243) (lf 16980353243)) (lf 3490079)) (node (node (lf 7674638256168252850316) (lf 8043618178033072422952) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 516153) (lf 16375513121) (lf 516153) (lf 516153)) (node (lf 132507057627309) (lf 1108000964973576230) (lf 132507057627309) (lf 132507057627309)) (lf 3277139)) (node (node (lf 14832345243) (lf 9372062977818008420398) (lf 14832345243) (lf 14832345243)) (node (lf 1679437) (lf 9127116808) (lf 1679437) (lf 1679437)) (node (lf 16712130743) (lf 9224471024023693590598) (lf 16712130743) (lf 16712130743)) (lf 3383707)) (node (node (lf 11068316686594672459788) (lf 9372081008709192351820) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16443482325) (lf 7305604289999667413014) (lf 16443482325) (lf 16443482325)) (lf 1153061709118619838) (lf 9371765728147973521432))) (node (node (node (lf 92369178460297) (lf 9371720695450234617886) (lf 92369178460297) (lf 92369178460297)) (node (lf 16711622809) (lf 141297579540506) (lf 16711622809) (lf 16711622809)) (node (lf 778333) (lf 606244) (lf 778333) (lf 778333)) (lf 3440941)) (node (node (lf 47832447049751) (lf 9371765739143089799212) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548449) (lf 141304022384690) (lf 1548449) (lf 1548449)) (node (lf 140203773255855) (lf 127556503011396) (lf 140203773255855) (lf 140203773255855)) (lf 3539297)) (node (node (lf 87421577519247) (lf 1116992771199664182) (lf 87421577519247) (lf 87421577519247)) (node (lf 8707854109071898083468) (lf 9002704739286475030540) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 113643749955257345633878072) (lf 1080983764853276707)) (node (node (lf 3288719405) (lf 9372063014101892137072) (lf 3288719405) (lf 3288719405)) (node (lf 119311441649815) (lf 130851950936086) (lf 119311441649815) (lf 119311441649815)) (lf 3227907) (lf 711654507863588892))) (node (node (node (lf 13758505101) (lf 8855274911780210950174) (lf 13758505101) (lf 13758505101)) (node (lf 4094124061) (lf 17247584294) (lf 4094124061) (lf 4094124061)) (node (lf 1712289) (lf 1107993268392067108) (lf 1712289) (lf 1712289)) (lf 3375425)) (node (node (lf 10268893321) (lf 7600878309163263246382) (lf 10268893321) (lf 10268893321)) (node (lf 46734412128261) (lf 141303753916490) (lf 46734412128261) (lf 46734412128261)) (node (lf 2056437) (lf 15972810826) (lf 2056437) (lf 2056437)) (lf 3408241)) (node (node (lf 303139) (lf 8855355991966666555450) (lf 303139) (lf 303139)) (node (lf 5436465169) (lf 135249326424076) (lf 5436465169) (lf 5436465169)) (lf 13946306040904549089338) (lf 9371720687753653223440)) (node (node (lf 1378133375302656034) (lf 1107974028146950152) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14564384981) (lf 882790193923653658) (lf 14564384981) (lf 14564384981)) (lf 3178765) (lf 8043555121041219354652))) (node (node (node (lf 10671497359) (lf 9298086841542593069086) (lf 10671497359) (lf 10671497359)) (node (lf 4228341791) (lf 606241) (lf 4228341791) (lf 4228341791)) (node (lf 8255283307) (lf 14093533222) (lf 8255283307) (lf 8255283307)) (lf 3342663)) (node (node (lf 14698127515) (lf 1135002771931070510) (lf 14698127515) (lf 14698127515)) (node (lf 48933166964805) (lf 1157562559026380908) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104933028053) (lf 134156391448686) (lf 139104933028053) (lf 139104933028053)) (lf 3424633)) (node (node (lf 57727112241189) (lf 1080976068271767624) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430150867) (lf 78070291939342) (lf 14430150867) (lf 14430150867)) (lf 139105067245805) (lf 6346391613663047041048)) (node (node (lf 34638307680295) (lf 141296774234126) (lf 34638307680295) (lf 34638307680295)) (node (lf 67626072629275) (lf 127553684439066) (lf 67626072629275) (lf 67626072629275)) (lf 3408153) (lf 8043618171436002656284)))) (node (node (node (node (lf 1122313) (lf 6641584558137745408030) (lf 1122313) (lf 1122313)) (node (lf 3825541145) (lf 1071945232067444758) (lf 3825541145) (lf 3825541145)) (node (lf 14832803997) (lf 9003074042152501477402) (lf 14832803997) (lf 14832803997)) (lf 3309861)) (node (node (lf 14295474329) (lf 954855485617012776) (lf 14295474329) (lf 14295474329)) (node (lf 499761) (lf 16509747233) (lf 499761) (lf 499761)) (node (lf 138554371571884) (lf 13288128562) (lf 138554371571884) (lf 138554371571884)) (lf 3424597)) (node (node (lf 1302559) (lf 954862082686779444) (lf 1302559) (lf 1302559)) (node (lf 59929625469003) (lf 108860778528776) (lf 59929625469003) (lf 59929625469003)) (lf 17114783959) (lf 3506559)) (node (node (lf 129754989985965) (lf 9298239990318203011150) (lf 129754989985965) (lf 129754989985965)) (node (lf 48934106587207) (lf 1125982378402283542) (lf 48934106587207) (lf 48934106587207)) (lf 1056895) (lf 981868287690866712))) (node (node (node (lf 10335928460) (lf 6862999530218191224862) (lf 10335928460) (lf 10335928460)) (node (lf 34638576115739) (lf 294945) (lf 34638576115739) (lf 34638576115739)) (node (lf 1056861) (lf 15972810788) (lf 1056861) (lf 1056861)) (lf 3457327)) (node (node (lf 1252047979033067543) (lf 1144008871808401452) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 2105529) (lf 1157560357318737988) (lf 2105529) (lf 2105529)) (node (lf 1144046262788145326) (lf 135253084520516) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3260771)) (node (node (lf 855771900802187414) (lf 9371900852629469298742) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 43435743043599) (lf 76970780295180) (lf 43435743043599) (lf 43435743043599)) (lf 9445854497302006923448) (lf 1135043453861691427)) (node (node (lf 7583703085) (lf 88520216551438) (lf 7583703085) (lf 7583703085)) (node (lf 135804116066455) (lf 1107967979624480790) (lf 135804116066455) (lf 135804116066455)) (lf 3293443) (lf 7895918118056491204636))) (node (node (node (lf 112710479126669) (lf 918821190503039006) (lf 112710479126669) (lf 112710479126669)) (node (lf 8389107765) (lf 141303619682342) (lf 8389107765) (lf 8389107765)) (node (lf 66528037642313) (lf 135247849668644) (lf 66528037642313) (lf 66528037642313)) (lf 3506497)) (node (node (lf 32437673631771) (lf 9150404811357684154414) (lf 32437673631771) (lf 32437673631771)) (node (lf 1671365) (lf 1157555960211685458) (lf 1671365) (lf 1671365)) (node (lf 2056403) (lf 127557442535506) (lf 2056403) (lf 2056403)) (lf 3506545)) (node (node (lf 29139809902597) (lf 8043735281518988918842) (lf 29139809902597) (lf 29139809902597)) (node (lf 5436416017) (lf 675618011847245838) (lf 5436416017) (lf 5436416017)) (lf 68727732084845) (lf 8855364976076177129488)) (node (node (lf 64325255864371) (lf 10805673996) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564368537) (lf 10335076378) (lf 14564368537) (lf 14564368537)) (lf 3244303) (lf 6862972507520915324956))) (node (node (node (lf 927837191354318991) (lf 9150566932148176764958) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8523341879) (lf 14093533217) (lf 8523341879) (lf 8523341879)) (node (lf 8255266891) (lf 16375513126) (lf 8255266891) (lf 8255266891)) (lf 3539273)) (node (node (lf 14698373275) (lf 9150512897748741242926) (lf 14698373275) (lf 14698373275)) (node (lf 57729259970569) (lf 1157562559563251828) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135043461982617780) (lf 137455329034356) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3539321)) (node (node (lf 89464347826477860678582280) (lf 1144027563506122824) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 48933972369477) (lf 9530064910) (lf 48933972369477) (lf 48933972369477)) (lf 2089087) (lf 711652308840333336)) (node (node (lf 65425170161703) (lf 1157555955648282638) (lf 65425170161703) (lf 65425170161703)) (node (lf 120960977617050) (lf 137449289236506) (lf 120960977617050) (lf 120960977617050)) (lf 3522841) (lf 9371783744745506291740)))) (node (node (node (node (lf 22541666230281) (lf 7527028273677414498334) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416639145) (lf 1125988427595989014) (lf 12416639145) (lf 12416639145)) (node (lf 8523604059) (lf 107756703236132) (lf 8523604059) (lf 8523604059)) (lf 3260711)) (node (node (lf 14228357272) (lf 9150512894450206359592) (lf 14228357272) (lf 14228357272)) (node (lf 96718788214909369626001440) (lf 17249026170) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 69826572574799) (lf 15838576690) (lf 69826572574799) (lf 69826572574799)) (lf 3359067)) (node (node (lf 34636696870927) (lf 8855419039062914973748) (lf 34636696870927) (lf 34636696870927)) (node (lf 100344827939109294114897932) (lf 134149546344456) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2039929) (lf 981870486714081308)) (node (node (lf 34637770711055) (lf 8855419057754612645974) (lf 34637770711055) (lf 34637770711055)) (node (lf 65426781003847) (lf 1062931982679588886) (lf 65426781003847) (lf 65426781003847)) (lf 2105599) (lf 9150539907251877609496))) (node (node (node (lf 42333143965709) (lf 8043600158137004769310) (lf 42333143965709) (lf 42333143965709)) (node (lf 11585104751533025091610) (lf 10805133348) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 106390194915959185433296928) (lf 107756703334436) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3309875)) (node (node (lf 117659959230615) (lf 8855364991469339918380) (lf 117659959230615) (lf 117659959230615)) (node (lf 9445588753034933305504) (lf 945864784204152902) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 111225898279995991730552880) (lf 127556637229126) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3211625)) (node (node (lf 270367) (lf 9372026953419035902006) (lf 270367) (lf 270367)) (node (lf 131405666967751) (lf 9395650572) (lf 131405666967751) (lf 131405666967751)) (lf 69827377979451) (lf 9371630615761105649680)) (node (node (lf 11879702697) (lf 141303753916449) (lf 11879702697) (lf 11879702697)) (node (lf 5973401685) (lf 9224416954439885979670) (lf 5973401685) (lf 5973401685)) (lf 3416479) (lf 9297870667660967264284))) (node (node (node (lf 1171471) (lf 1116979577060130846) (lf 1171471) (lf 1171471)) (node (lf 12685107357) (lf 409633) (lf 12685107357) (lf 12685107357)) (node (lf 1621361844068098088) (lf 1126027458379579428) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3195205)) (node (node (lf 1270046982769180699) (lf 9371783754641110941742) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 47834058006599) (lf 1157554862176436328) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727597867061) (lf 135254024044626) (lf 68727597867061) (lf 68727597867061)) (lf 3309941)) (node (node (lf 10773132750418740527108) (lf 9150566947541339553850) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027448465) (lf 9224047654872394416142) (lf 14027448465) (lf 14027448465)) (lf 68727732019261) (lf 5829873772398985314328)) (node (node (lf 11363716799950966136882) (lf 1157532865769537548) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 67626206978075) (lf 84667361706010) (lf 67626206978075) (lf 67626206978075)) (lf 3457297) (lf 6863008536317934354460))) (node (node (node (lf 44531361898505) (lf 9372026940224896368670) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819325103) (lf 15570108449) (lf 12819325103) (lf 12819325103)) (node (lf 68727060930605) (lf 945863679390810150) (lf 68727060930605) (lf 68727060930605)) (lf 3293515)) (node (node (lf 51129237069837) (lf 8855419035764380090414) (lf 51129237069837) (lf 51129237069837)) (node (lf 58829174317131) (lf 78074452492296) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528440148023) (lf 1126030756914511922) (lf 66528440148023) (lf 66528440148023)) (lf 3309947)) (node (node (lf 101166882300040) (lf 1144052852273938504) (lf 101166882300040) (lf 101166882300040)) (node (lf 12544308438262711230532) (lf 135249460641806) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 69826975227999) (lf 9371657641756916432920)) (node (node (lf 104465954168982) (lf 1157560353694859278) (lf 104465954168982) (lf 104465954168982)) (node (lf 8389369947) (lf 1044919782925025306) (lf 8389369947) (lf 8389369947)) (lf 3293467) (lf 8855355975473992138780))))) (node (node (node (node (node (lf 141841429446660) (lf 8855419025868775440412) (lf 141841429446660) (lf 141841429446660)) (node (lf 1515577) (lf 10805755926) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 8560181047596826542106) (lf 8389369933) (lf 8389369933)) (lf 3490077)) (node (node (lf 79724190736521) (lf 9150368779262130241576) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325167) (lf 17248911468) (lf 17114325167) (lf 17114325167)) (node (lf 13429788191944845393964) (lf 115454224449574) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3162451)) (node (node (lf 10478164998020239958028) (lf 9298239972726016966702) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12175328513094859710530) (lf 9002704737087451774984) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 1684415537855774774) (lf 9224480030123436720196) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3506557)) (node (node (lf 26941055082509) (lf 9150666036628746534988) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916741) (lf 9224443971639603740686) (lf 14295916741) (lf 14295916741)) (lf 115457138711701987074490430) (lf 783709902878392344))) (node (node (node (lf 92369178460297) (lf 774706002158518302) (lf 92369178460297) (lf 92369178460297)) (node (lf 16711622837) (lf 84665751052314) (lf 16711622837) (lf 16711622837)) (node (lf 8523604047) (lf 409636) (lf 8523604047) (lf 8523604047)) (lf 3506473)) (node (node (lf 30238650343447) (lf 9297942734051098345516) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105535) (lf 141303082745906) (lf 2105535) (lf 2105535)) (node (lf 140203907735759) (lf 108864805060676) (lf 140203907735759) (lf 140203907735759)) (lf 3473761)) (node (node (lf 52231030431767) (lf 954863182198407222) (lf 52231030431767) (lf 52231030431767)) (node (lf 1062970472298815684) (lf 9224479997138087886856) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 113643749955258445950943320) (lf 1144009971319988270)) (node (node (lf 130854635831471) (lf 9298276025712291807322) (lf 130854635831471) (lf 130854635831471)) (node (lf 103367511432038939215151126) (lf 10066935830) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3187075) (lf 6641539521041959993372))) (node (node (node (lf 9887797121271134789636) (lf 7822257243650597011486) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 137451705688218) (lf 1056806) (lf 137451705688218) (lf 137451705688218)) (node (lf 2105561) (lf 1044942872669356068) (lf 2105561) (lf 2105561)) (lf 3359035)) (node (node (lf 10330573028833030774806) (lf 9372080991117006307372) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1613893) (lf 141302814277706) (lf 1613893) (lf 1613893)) (node (lf 9445818464106941382832) (lf 14093533258) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3244399)) (node (node (lf 1319069) (lf 981886979388538938) (lf 1319069) (lf 1319069)) (node (lf 130855844044942) (lf 127552744914956) (lf 130855844044942) (lf 130855844044942)) (lf 13946306041455445885018) (lf 6862900443329807499280)) (node (node (lf 16174686377) (lf 1071945231127920648) (lf 16174686377) (lf 16174686377)) (node (lf 8120901705) (lf 9224470997635414523926) (lf 8120901705) (lf 8120901705)) (lf 3383707) (lf 8043537106642709839900))) (node (node (node (lf 1216014782356914191) (lf 9298077834343338311710) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1564735) (lf 17248583748) (lf 1564735) (lf 1564735)) (node (lf 16108036264) (lf 13153894438) (lf 16108036264) (lf 16108036264)) (lf 3227975)) (node (node (lf 102815008792731) (lf 981880382318772270) (lf 102815008792731) (lf 102815008792731)) (node (lf 1687751) (lf 1157559260491448428) (lf 1687751) (lf 1687751)) (node (lf 1675407238955171892) (lf 137454523727976) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3342711)) (node (node (lf 1384489) (lf 9372026955618059157562) (lf 1384489) (lf 1384489)) (node (lf 1522266157712302146) (lf 9529769998) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 114852675792889672658288700) (lf 9297861658262689251352)) (node (node (lf 31339772796967) (lf 9529729038) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 108861986488346) (lf 67626072694859) (lf 67626072694859)) (lf 3293463) (lf 7600896313666168111132)))) (node (node (node (node (lf 2483134469) (lf 9372026939125384740892) (lf 2483134469) (lf 2483134469)) (node (lf 3825639465) (lf 1044923634303172630) (lf 3825639465) (lf 3825639465)) (node (lf 14832853149) (lf 9002956948562189631514) (lf 14832853149) (lf 14832853149)) (lf 3178789)) (node (node (lf 7674638256168252850312) (lf 9297996775047603634216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 516145) (lf 16375881844) (lf 516145) (lf 516145)) (node (lf 139104127393965) (lf 1126015363751493670) (lf 139104127393965) (lf 139104127393965)) (lf 3293523)) (node (node (lf 12684861581) (lf 819754093060210740) (lf 12684861581) (lf 12684861581)) (node (lf 59928820162635) (lf 882780298319020040) (lf 59928820162635) (lf 59928820162635)) (node (lf 140204444672215) (lf 9224471042715391262824) (lf 140204444672215) (lf 140204444672215)) (lf 3408255)) (node (node (lf 11068532865974057410572) (lf 8855401038958056620110) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16443416773) (lf 10066624534) (lf 16443416773) (lf 16443416773)) (lf 1153061709118554302) (lf 837753098406936600))) (node (node (node (lf 1171597) (lf 6862972508620426952734) (lf 1171597) (lf 1171597)) (node (lf 1531963) (lf 1125984577425514522) (lf 1531963) (lf 1531963)) (node (lf 778321) (lf 14093533220) (lf 778321) (lf 778321)) (lf 3506477)) (node (node (lf 1252030385236410391) (lf 7527109346167288709164) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 2105533) (lf 141300398112836) (lf 2105533) (lf 2105533)) (node (lf 139654084813006) (lf 129755526299716) (lf 139654084813006) (lf 139654084813006)) (lf 3162467)) (node (node (lf 105014032031895) (lf 1144014369366540342) (lf 105014032031895) (lf 105014032031895)) (node (lf 1695823) (lf 76968364376076) (lf 1695823) (lf 1695823)) (lf 136905775554793) (lf 1117024657037197347)) (node (node (lf 3288719401) (lf 9372081028500401651824) (lf 3288719401) (lf 3288719401)) (node (lf 135804116164807) (lf 134150485868566) (lf 135804116164807) (lf 135804116164807)) (lf 3252619) (lf 7526983236581629083676))) (node (node (node (lf 11611119757) (lf 9150422816960100646942) (lf 11611119757) (lf 11611119757)) (node (lf 8389107771) (lf 141301337702438) (lf 8389107771) (lf 8389107771)) (node (lf 1153042465383121056) (lf 1126007667169984548) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3408193)) (node (node (lf 14563877001) (lf 7822239238048180518958) (lf 14563877001) (lf 14563877001)) (node (lf 11953832472922519257092) (lf 141304022384714) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2007251) (lf 16375513162) (lf 2007251) (lf 2007251)) (lf 3441009)) (node (node (lf 319523) (lf 9298077849736501100602) (lf 319523) (lf 319523)) (node (lf 5436448841) (lf 882782497342373900) (lf 5436448841) (lf 5436448841)) (lf 17114833147) (lf 9371765723749927010320)) (node (node (lf 1378133375436873762) (lf 1125988426656464904) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16711885015) (lf 84667361689626) (lf 16711885015) (lf 16711885015)) (lf 3244301) (lf 9297933718055750565916))) (node (node (node (lf 113810124972175) (lf 9371873817837565493278) (lf 113810124972175) (lf 113810124972175)) (node (lf 8523341883) (lf 1318986) (lf 8523341883) (lf 8523341883)) (node (lf 7315742795) (lf 15570108454) (lf 7315742795) (lf 7315742795)) (lf 3408201)) (node (node (lf 120409073885339) (lf 1144009971320029230) (lf 120409073885339) (lf 120409073885339)) (node (lf 57729259987013) (lf 1157559260625666158) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104933028021) (lf 135255903092846) (lf 139104933028021) (lf 139104933028021)) (lf 3449251)) (node (node (lf 57727649128487) (lf 1135019264605519944) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698602707) (lf 945833992576614414) (lf 14698602707) (lf 14698602707)) (lf 9445872513900345000124) (lf 6641539518842936737816)) (node (node (lf 30239992635415) (lf 1157552657113350158) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 130852219371546) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3424537) (lf 8855274910680699322396)))) (node (node (node (node (lf 13745036271621) (lf 6715371534432717832222) (lf 13745036271621) (lf 13745036271621)) (node (lf 8120639529) (lf 1098966829831716886) (lf 8120639529) (lf 8120639529)) (node (lf 14832738461) (lf 9224434971037418749978) (lf 14832738461) (lf 14832738461)) (lf 3326245)) (node (node (lf 14295670937) (lf 963862685005971496) (lf 14295670937) (lf 14295670937)) (node (lf 466993) (lf 17248993398) (lf 466993) (lf 466993)) (node (lf 1135039063399170220) (lf 606258) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3359063)) (node (node (lf 17044242358287) (lf 963869282075738164) (lf 17044242358287) (lf 17044242358287)) (node (lf 59928551710733) (lf 9127411720) (lf 59928551710733) (lf 59928551710733)) (lf 16577650871) (lf 3539327)) (node (node (lf 1062952877965025420) (lf 9372062995410194464846) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 48934106587159) (lf 10066640918) (lf 48934106587159) (lf 48934106587159)) (lf 1056893) (lf 1116976278525247512))) (node (node (node (lf 1155085) (lf 810734799177547806) (lf 1155085) (lf 1155085)) (node (lf 67624193450011) (lf 1318948) (lf 67624193450011) (lf 67624193450011)) (node (lf 1056857) (lf 16375513124) (lf 1056857) (lf 1056857)) (lf 3506479)) (node (node (lf 1252047979033116695) (lf 7600977387255553949740) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1450145) (lf 1157562556342026308) (lf 1450145) (lf 1450145)) (node (lf 62129856946281) (lf 137452107808836) (lf 62129856946281) (lf 62129856946281)) (lf 3309923)) (node (node (lf 855771900802187406) (lf 9150548930943806783542) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 52232104534031) (lf 945832893064970252) (lf 52232104534031) (lf 52232104534031)) (lf 9445854496202495295672) (lf 5756068777307456864272)) (node (node (lf 3288670225) (lf 141300398063649) (lf 3288670225) (lf 3288670225)) (node (lf 1108004270019068102) (lf 1125982378402398230) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3318163) (lf 8043492070646436053020))) (node (node (node (lf 112711552868493) (lf 954849988058873886) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094009373) (lf 141303753916454) (lf 4094009373) (lf 4094009373)) (node (lf 66528037642281) (lf 137447141359652) (lf 66528037642281) (lf 66528037642281)) (lf 3522881)) (node (node (lf 50029859676187) (lf 9297978763947629002798) (lf 50029859676187) (lf 50029859676187)) (node (lf 1736901) (lf 1157560358258262098) (lf 1736901) (lf 1736901)) (node (lf 137455464251602) (lf 129756465823826) (lf 137455464251602) (lf 137455464251602)) (lf 3539313)) (node (node (lf 10773132750418941878306) (lf 8043744288718243676218) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 7583965201) (lf 675618011981463566) (lf 7583965201) (lf 7583965201)) (lf 68727732084829) (lf 9150666003643397701648)) (node (node (lf 33538661834789) (lf 9396297740) (lf 33538661834789) (lf 33538661834789)) (node (lf 16711884953) (lf 84665751093274) (lf 16711884953) (lf 16711884953)) (lf 3375377) (lf 8043564128240474112028))) (node (node (node (lf 1187857) (lf 9298140884738121613342) (lf 1187857) (lf 1187857)) (node (lf 4228243487) (lf 14094180434) (lf 4228243487) (lf 4228243487)) (node (lf 13355992209000642732106) (lf 16509747238) (lf 13355992209000642732106) (lf 13355992209000642732106)) (lf 3195211)) (node (node (lf 981886983952629915) (lf 9371873826633658515502) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 99135754527527676485877828) (lf 1126035157578367094) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2023543) (lf 137455463252086) (lf 2023543) (lf 2023543)) (lf 3187075)) (node (node (lf 89464347826477860678565896) (lf 1117009263874179144) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 51132995625029) (lf 115458251046926) (lf 51132995625029) (lf 51132995625029)) (lf 69827243729007) (lf 8043492068447412797464)) (node (node (lf 65425170161687) (lf 1098966829294845966) (lf 65425170161687) (lf 65425170161687)) (node (lf 137453719216282) (lf 882790193923768346) (lf 137453719216282) (lf 137453719216282)) (lf 3195163) (lf 981870486714122268)))) (node (node (node (node (lf 40133852274697) (lf 7822176178857304195102) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639129) (lf 1157562553255018518) (lf 12416639129) (lf 12416639129)) (node (lf 6376087583) (lf 108856349081636) (lf 6376087583) (lf 6376087583)) (lf 3309863)) (node (node (lf 116560313417880) (lf 9298140890235679752232) (lf 116560313417880) (lf 116560313417880)) (node (lf 1564861) (lf 108862456250418) (lf 1564861) (lf 1564861)) (node (lf 69826572574767) (lf 15972810802) (lf 69826572574767) (lf 69826572574767)) (lf 3318163)) (node (node (lf 52228882915343) (lf 9372026952319524274228) (lf 52228882915343) (lf 52228882915343)) (node (lf 130306155323589) (lf 135249057988616) (lf 130306155323589) (lf 130306155323589)) (lf 66528440393833) (lf 1144000075715076124)) (node (node (lf 61026049777679) (lf 9150666042126304673878) (lf 61026049777679) (lf 61026049777679)) (node (lf 47834326425623) (lf 1107967979624382486) (lf 47834326425623) (lf 47834326425623)) (lf 2105597) (lf 8855419023669752184856))) (node (node (node (lf 42334217707533) (lf 9371765731446508404766) (lf 42334217707533) (lf 42334217707533)) (node (lf 104466222637210) (lf 134151224066084) (lf 104466222637210) (lf 104466222637210)) (node (lf 1810649) (lf 134148203626532) (lf 1810649) (lf 1810649)) (lf 3326259)) (node (node (lf 963870386419859607) (lf 9371873825534146887724) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 565315) (lf 1157554859894734918) (lf 565315) (lf 565315)) (node (lf 111225898279994892218925104) (lf 129755660517446) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3309929)) (node (node (lf 270365) (lf 9372062982216054931510) (lf 270365) (lf 270365)) (node (lf 114912858267791) (lf 107761535320076) (lf 114912858267791) (lf 114912858267791)) (lf 68727731871803) (lf 5829873768000938803216)) (node (node (lf 16174686383) (lf 141304022384673) (lf 16174686383) (lf 16174686383)) (node (lf 5973401625) (lf 9003074039953478221846) (lf 5973401625) (lf 5973401625)) (lf 3449251) (lf 9371657643955939688476))) (node (node (node (lf 25840603766799) (lf 1134993975838048286) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058221) (lf 1318962) (lf 12685058221) (lf 12685058221)) (node (lf 1621361843598065704) (lf 1071986461069115428) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3293509)) (node (node (lf 1270064574955225115) (lf 918829986596061230) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1468216364308684866) (lf 1157559260223012968) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 66528305913909) (lf 137453047332946) (lf 66528305913909) (lf 66528305913909)) (lf 3211639)) (node (node (lf 10846928735012546469922) (lf 9298140900131284402234) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1728595) (lf 693632410490978318) (lf 1728595) (lf 1728595)) (lf 68727329366109) (lf 6862891440528599253016)) (node (node (lf 11363716799950966136868) (lf 1157554856002420748) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 52232909905995) (lf 945840589646381082) (lf 52232909905995) (lf 52232909905995)) (lf 3490065) (lf 8043600157037493141532))) (node (node (node (lf 44533509398537) (lf 9298275992726942973982) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819325087) (lf 15570575464) (lf 12819325087) (lf 12819325087)) (node (lf 62129722466349) (lf 1062957271447273510) (lf 62129722466349) (lf 62129722466349)) (lf 3342667)) (node (node (lf 10478020867438799962124) (lf 9150566940944269787182) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 58829979623499) (lf 84671522357256) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826975031351) (lf 1108019656671526962) (lf 69826975031351) (lf 69826975031351)) (lf 3375485)) (node (node (lf 127555698294953) (lf 8855365009061525962828) (lf 127555698294953) (lf 127555698294953)) (node (lf 119311307530437) (lf 137448483930126) (lf 119311307530437) (lf 119311307530437)) (lf 115457138711704186634747998) (lf 6420223625954293252120)) (node (node (lf 135252682408119) (lf 1125988427059118094) (lf 135252682408119) (lf 135252682408119)) (node (lf 6241869853) (lf 1062934181702942746) (lf 6241869853) (lf 6241869853)) (lf 3375389) (lf 9298077833243826683932))))) (node (node (node (node (node (lf 872488965) (lf 9150566931048665137180) (lf 872488965) (lf 872488965)) (node (lf 3825655861) (lf 17248206870) (lf 3825655861) (lf 3825655861)) (node (lf 6241755165) (lf 8707755000186771390490) (lf 6241755165) (lf 6241755165)) (lf 3359007)) (node (node (lf 97316510998665) (lf 819747495990444072) (lf 97316510998665) (lf 97316510998665)) (node (lf 17114325151) (lf 15973228654) (lf 17114325151) (lf 17114325151)) (node (lf 139104396091597) (lf 134148203823142) (lf 139104396091597) (lf 139104396091597)) (lf 3195219)) (node (node (lf 10537361549) (lf 9372026949020989390894) (lf 10537361549) (lf 10537361549)) (node (lf 12175328519691929477186) (lf 74769341120520) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 17114800375) (lf 1098987168514785350) (lf 17114800375) (lf 17114800375)) (lf 3539325)) (node (node (lf 33538124849165) (lf 9372026965513663807564) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564368581) (lf 9224470993237368012814) (lf 14564368581) (lf 14564368581)) (lf 140204578889967) (lf 810731500642664472))) (node (node (node (lf 10201727113) (lf 7527046288075924013086) (lf 10201727113) (lf 10201727113)) (node (lf 12416524441) (lf 84671052791834) (lf 12416524441) (lf 12416524441)) (node (lf 6375989279) (lf 13153894436) (lf 6375989279) (lf 6375989279)) (lf 3522857)) (node (node (lf 47830836387863) (lf 9371729710346070769708) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548473) (lf 141303619682354) (lf 1548473) (lf 1548473)) (node (lf 140203907735727) (lf 13153943620) (lf 140203907735727) (lf 140203907735727)) (lf 3490145)) (node (node (lf 86441664369572614550798358) (lf 963870381587365942) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 990906280989720716) (lf 78074720927756) (lf 990906280989720716) (lf 990906280989720716)) (lf 113643749955258445950812216) (lf 981886979388497978)) (node (node (lf 1071961176731410574) (lf 9372063002007264231514) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 103367511432038939215052822) (lf 115458787917846) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3195139) (lf 6715326497336932417564))) (node (node (node (lf 10537279629) (lf 7896044219945569435678) (lf 10537279629) (lf 10537279629)) (node (lf 4094124085) (lf 2105382) (lf 4094124085) (lf 4094124085)) (node (lf 1777825) (lf 1062957271447273508) (lf 1777825) (lf 1777825)) (lf 3473723)) (node (node (lf 84628054252200188107210760) (lf 810743595270570030) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 46734412161093) (lf 141303216980042) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445818463007429755056) (lf 15570108490) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3285391)) (node (node (lf 1319065) (lf 1116994970222919738) (lf 1319065) (lf 1319065)) (node (lf 1071971074416623758) (lf 130851279847436) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 13946306041455445884986) (lf 8043492064049366286352)) (node (node (lf 32439284441139) (lf 1098966828892192776) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973286937) (lf 9224480004834669281302) (lf 5973286937) (lf 5973286937)) (lf 3178761) (lf 6862963500321660567580))) (node (node (node (lf 1216014783430656015) (lf 8043708244528061857822) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 4228341815) (lf 13288128545) (lf 4228341815) (lf 4228341815)) (node (lf 16644907176) (lf 13288128550) (lf 16644907176) (lf 16644907176)) (lf 3260743)) (node (node (lf 120407194837147) (lf 1080959575597318190) (lf 120407194837147) (lf 120407194837147)) (node (lf 1753287) (lf 1157560360003092588) (lf 1753287) (lf 1753287)) (node (lf 16980549845) (lf 135255768875116) (lf 16980549845) (lf 16980549845)) (lf 3375481)) (node (node (lf 26940786663461) (lf 9298276008120105762874) (lf 26940786663461) (lf 26940786663461)) (node (lf 1522266157846519874) (lf 78068681326606) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 114852675792889672121417788) (lf 9371648634557661675544)) (node (node (lf 31339772796951) (lf 17248141326) (lf 31339772796951) (lf 31339772796951)) (node (lf 50033349713947) (lf 10335371290) (lf 50033349713947) (lf 50033349713947)) (lf 3326231) (lf 7822257242551085383708)))) (node (node (node (node (lf 4630618117) (lf 6346436652957855711262) (lf 4630618117) (lf 4630618117)) (node (lf 3825639449) (lf 1157552657650221078) (lf 3825639449) (lf 3825639449)) (node (lf 14832804045) (lf 9224317877447106904090) (lf 14832804045) (lf 14832804045)) (lf 3195173)) (node (node (lf 7674638256168252833928) (lf 9371783751342576058408) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1056831) (lf 16375619700) (lf 1056831) (lf 1056831)) (node (lf 138554573168844) (lf 1071986461069115430) (lf 138554573168844) (lf 138554573168844)) (lf 3342675)) (node (node (lf 14832345229) (lf 9371765743541136310324) (lf 14832345229) (lf 14832345229)) (node (lf 59928551710789) (lf 9127215112) (lf 59928551710789) (lf 59928551710789)) (node (lf 140204444672183) (lf 9224471046013926146158) (lf 140204444672183) (lf 140204444672183)) (lf 3441023)) (node (node (lf 90673421238059478307602444) (lf 8855419053356566134862) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9003002018649834406084) (lf 1062931982679572502) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153061708850118846) (lf 8043618169236979400728))) (node (node (node (lf 1269901) (lf 7600842271570151194654) (lf 1269901) (lf 1269901)) (node (lf 33539064487963) (lf 1125984577896005658) (lf 33539064487963) (lf 33539064487963)) (node (lf 761945) (lf 15570108452) (lf 761945) (lf 761945)) (lf 3522861)) (node (node (lf 1252047977422454807) (lf 8043618180232095678508) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1515697) (lf 1157554859760517188) (lf 1515697) (lf 1515697)) (node (lf 139654084812974) (lf 130855037943876) (lf 139654084812974) (lf 139654084812974)) (lf 3195235)) (node (node (lf 7010483411371519295630) (lf 9371864823832450269238) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 52232104534087) (lf 9395535884) (lf 52232104534087) (lf 52232104534087)) (lf 9445854497302812360920) (lf 1135039055815114787)) (node (node (lf 3288719377) (lf 9372081032898448162936) (lf 3288719377) (lf 3288719377)) (node (lf 118211661586583) (lf 135249997512726) (lf 118211661586583) (lf 118211661586583)) (lf 3260675) (lf 7600770212876601507868))) (node (node (node (lf 13758603405) (lf 9297996769550045495326) (lf 13758603405) (lf 13758603405)) (node (lf 4094074925) (lf 141302814277670) (lf 4094074925) (lf 4094074925)) (node (lf 194620672196642) (lf 1126008766681628708) (lf 194620672196642) (lf 194620672196642)) (lf 3440961)) (node (node (lf 7969822190145161576584) (lf 7896026214343152943150) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11953868501719538221060) (lf 1157552661676752978) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056439) (lf 16509747274) (lf 2056439) (lf 2056439)) (lf 3457393)) (node (node (lf 417827) (lf 8043708259921224646714) (lf 417827) (lf 417827)) (node (lf 5436448785) (lf 882782497745174540) (lf 5436448785) (lf 5436448785)) (lf 1144052860663316666) (lf 8043618164838932889616)) (node (node (lf 1482805) (lf 88520081571852) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 945840589646364698) (lf 14564384921) (lf 14564384921)) (lf 3293453) (lf 9371720694350722990108))) (node (node (node (lf 113811198713999) (lf 8043744273325080887326) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228309039) (lf 1056842) (lf 4228309039) (lf 4228309039)) (node (lf 8255299691) (lf 15838576678) (lf 8255299691) (lf 8255299691)) (lf 3424585)) (node (node (lf 12550660251) (lf 8855355985369596788782) (lf 12550660251) (lf 12550660251)) (node (lf 40136939708425) (lf 1157560360137310318) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905641074869) (lf 137454926381166) (lf 136905641074869) (lf 136905641074869)) (lf 3473785)) (node (node (lf 57728185999399) (lf 1080977167783411784) (lf 57728185999399) (lf 57728185999399)) (node (lf 119861130461395) (lf 9529868302) (lf 119861130461395) (lf 119861130461395)) (lf 9445872513899808129212) (lf 6715326495137909162008)) (node (node (lf 65424633258023) (lf 1062938032275816462) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439131) (lf 134150754304026) (lf 121510733439131) (lf 121510733439131)) (lf 3473689) (lf 9150422815860589019164)))) (node (node (node (node (lf 22541129293829) (lf 6862945487022662680606) (lf 22541129293829) (lf 22541129293829)) (node (lf 8120639513) (lf 1157559254720086038) (lf 8120639513) (lf 8120639513)) (node (lf 6376087639) (lf 9224443978236673507354) (lf 6376087639) (lf 6376087639)) (lf 3211559)) (node (node (lf 14295670941) (lf 1116985074618269736) (lf 14295670941) (lf 14295670941)) (node (lf 1056825) (lf 16778215457) (lf 1056825) (lf 1056825)) (node (lf 1957999) (lf 14093533234) (lf 1957999) (lf 1957999)) (lf 3424599)) (node (node (lf 34636696870935) (lf 981883680853655604) (lf 34636696870935) (lf 34636696870935)) (node (lf 59928551661581) (lf 115457848393736) (lf 59928551661581) (lf 59928551661581)) (lf 140204310192311) (lf 711654507528044572)) (node (node (lf 1062952877965025420) (lf 9372081009808703979598) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 52232641470535) (lf 945838390623125526) (lf 52232641470535) (lf 52232641470535)) (lf 1056889) (lf 1134990677303164952))) (node (node (node (lf 24740152582149) (lf 8043591150937750011934) (lf 24740152582149) (lf 24740152582149)) (node (lf 67623924949019) (lf 1056804) (lf 67623924949019) (lf 67623924949019)) (node (lf 729121) (lf 16509747236) (lf 729121) (lf 729121)) (lf 3195187)) (node (node (lf 100066162573463) (lf 9150503889449974857772) (lf 100066162573463) (lf 100066162573463)) (node (lf 2105521) (lf 108862456283206) (lf 2105521) (lf 2105521)) (node (lf 62129722499121) (lf 13288161350) (lf 62129722499121) (lf 62129722499121)) (lf 3342691)) (node (node (lf 855771900802154638) (lf 9371909859828724056118) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 61028197556239) (lf 9395552268) (lf 61028197556239) (lf 61028197556239)) (lf 2056315) (lf 5829855753602429288464)) (node (node (lf 7583703081) (lf 17247584289) (lf 7583703081) (lf 7583703081)) (node (lf 1108004270019068054) (lf 1071939182068842518) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3326211) (lf 8855148809891132719132))) (node (node (node (lf 112711552966797) (lf 963857187447832606) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107757) (lf 137449758998566) (lf 8389107757) (lf 8389107757)) (node (lf 62129453998121) (lf 1062964968028782628) (lf 62129453998121) (lf 62129453998121)) (lf 3547567)) (node (node (lf 50031738724379) (lf 8043618181331607306286) (lf 50031738724379) (lf 50031738724379)) (node (lf 14228750533) (lf 1126015366369067090) (lf 14228750533) (lf 14228750533)) (node (lf 2007157) (lf 130855977467986) (lf 2007157) (lf 2007157)) (lf 3178869)) (node (node (lf 10773096719422698307588) (lf 8855401027962940342330) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027448525) (lf 9002686725987477143566) (lf 14027448525) (lf 14027448525)) (lf 68727732084797) (lf 9372026932528314974224)) (node (node (lf 64324987412517) (lf 17248124940) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 882790193923670042) (lf 1794139) (lf 1794139)) (lf 3408145) (lf 6862999529118679597084))) (node (node (node (lf 9346855575561) (lf 9371927861033094037534) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341871) (lf 14093918290) (lf 8523341871) (lf 8523341871)) (node (lf 1941613) (lf 16778215462) (lf 1941613) (lf 1941613)) (lf 3244363)) (node (node (lf 1286173) (lf 9150548926545760272430) (lf 1286173) (lf 1286173)) (node (lf 99135754527527676485877768) (lf 1157562559697469558) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69827109511255) (lf 1126007667169984562) (lf 69827109511255) (lf 69827109511255)) (lf 3219847)) (node (node (lf 128104984289417) (lf 1117010363385823304) (lf 128104984289417) (lf 128104984289417)) (node (lf 64327135158341) (lf 129751902421006) (lf 64327135158341) (lf 64327135158341)) (lf 69827243728991) (lf 9150296712871999160344)) (node (node (lf 65424633159703) (lf 1157559254183215118) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869909) (lf 891797393312727066) (lf 6241869909) (lf 6241869909)) (lf 3244315) (lf 1144000075715379228)))) (node (node (node (node (lf 40134926082057) (lf 8043537107742221467678) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622839) (lf 10335035418) (lf 16711622839) (lf 16711622839)) (node (lf 6376054863) (lf 115454224154660) (lf 6376054863) (lf 6376054863)) (lf 3326247)) (node (node (lf 14228553880) (lf 9371927866530652176424) (lf 14228553880) (lf 14228553880)) (node (lf 1564857) (lf 17247584306) (lf 1564857) (lf 1564857)) (node (lf 62129856700463) (lf 16375513138) (lf 62129856700463) (lf 62129856700463)) (lf 3375457)) (node (node (lf 52231030431771) (lf 837769591081353270) (lf 52231030431771) (lf 52231030431771)) (node (lf 130306960629957) (lf 137448081276936) (lf 130306960629957) (lf 130306960629957)) (lf 66528440393817) (lf 837756396606275614)) (node (node (lf 11142328850567662002190) (lf 9150666044325327929434) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 65426781003799) (lf 10066739222) (lf 65426781003799) (lf 65426781003799)) (lf 2105593) (lf 6198817663272125448220))) (node (node (node (lf 42334217805837) (lf 837756396941819934) (lf 42334217805837) (lf 42334217805837)) (node (lf 137451705696443) (lf 137447611514916) (lf 137451705696443) (lf 137451705696443)) (node (lf 2105565) (lf 137447141163044) (lf 2105565) (lf 2105565)) (lf 3391797)) (node (node (lf 117659959279767) (lf 9298140892434703007788) (lf 117659959279767) (lf 117659959279767)) (node (lf 581699) (lf 115459526115402) (lf 581699) (lf 581699)) (node (lf 132507192107241) (lf 134153707094086) (lf 132507192107241) (lf 132507192107241)) (lf 3457387)) (node (node (lf 270361) (lf 9372080996614564446262) (lf 270361) (lf 270361)) (node (lf 131405532684431) (lf 108861046964236) (lf 131405532684431) (lf 131405532684431)) (lf 69827243630651) (lf 6862891436130552741904)) (node (node (lf 11879686313) (lf 137449759055994) (lf 11879686313) (lf 11879686313)) (node (lf 5973385289) (lf 9076861016248450646038) (lf 5973385289) (lf 5973385289)) (lf 3482023) (lf 6420223628153316507676))) (node (node (node (lf 43432789811215) (lf 1144001175227007006) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685058205) (lf 2105394) (lf 12685058205) (lf 12685058205)) (node (lf 136905372803241) (lf 1126034055449444388) (lf 136905372803241) (lf 136905372803241)) (lf 3342661)) (node (node (lf 1270064576834273307) (lf 927837185985019950) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1468220762355195970) (lf 1157560359734657128) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1675407239156768852) (lf 130857453863016) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3252619)) (node (node (lf 1324083581899038754) (lf 9371927876426256826426) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 50033618231379) (lf 9529753614) (lf 50033618231379) (lf 50033618231379)) (lf 68727329366077) (lf 702645109585575960)) (node (node (lf 16443220149) (lf 1098966829160628236) (lf 16443220149) (lf 16443220149)) (node (lf 52232909905947) (lf 1125984577425555482) (lf 52232909905947) (lf 52232909905947)) (lf 3522833) (lf 9371765730346996776988))) (node (node (node (lf 82209907429036952849072140) (lf 6641611585233067819048) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292335) (lf 15570313320) (lf 12819292335) (lf 12819292335)) (node (lf 68726792233005) (lf 108856617779238) (lf 68726792233005) (lf 68726792233005)) (lf 3391821)) (node (node (lf 10478164982626875817996) (lf 9298140893534214635566) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 58829979639883) (lf 693629112761401352) (lf 58829979639883) (lf 58829979639883)) (node (lf 1684415537923154006) (lf 1126035154961088562) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3391869)) (node (node (lf 1044936280432255112) (lf 9298086866831360507980) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 121510330785989) (lf 9002893891570336563214) (lf 121510330785989) (lf 121510330785989)) (lf 115457138711704186634747966) (lf 6715371531134182948888)) (node (node (lf 1107989974287310998) (lf 1157562552718147598) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6241820749) (lf 1071941381091901466) (lf 6241820749) (lf 6241820749)) (lf 3391773) (lf 8043708243428550230044))))) (node (node (node (node (node (lf 2483101701) (lf 9298140883638609985564) (lf 2483101701) (lf 2483101701)) (node (lf 3825655833) (lf 141297310908438) (lf 3825655833) (lf 3825655833)) (node (lf 8389369885) (lf 9002902905366661087258) (lf 8389369885) (lf 8389369885)) (lf 3440927)) (node (node (lf 7674566190327676371080) (lf 837761894499958824) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 516157) (lf 17248927854) (lf 516157) (lf 516157)) (node (lf 139104396091565) (lf 137447141359654) (lf 139104396091565) (lf 139104396091565)) (lf 3227987)) (node (node (lf 12684861595) (lf 9298276001523035996206) (lf 12684861595) (lf 12684861595)) (node (lf 12175328519692063694914) (lf 9127100424) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16712130775) (lf 9076861042636729712710) (lf 16712130775) (lf 16712130775)) (lf 3359103)) (node (node (lf 59926403915789) (lf 9298276018015710412876) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832804037) (lf 84672461881366) (lf 14832804037) (lf 14832804037)) (lf 1153061709118619886) (lf 819738699897421848))) (node (node (node (lf 11275534473) (lf 8043555122140730982430) (lf 11275534473) (lf 11275534473)) (node (lf 16711622825) (lf 1157532866709061658) (lf 16711622825) (lf 16711622825)) (node (lf 8523603999) (lf 13288128548) (lf 8523603999) (lf 8523603999)) (lf 3391789)) (node (node (lf 47832447000599) (lf 9371756731943835041836) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548465) (lf 141303753916466) (lf 1548465) (lf 1548465)) (node (lf 132507191861423) (lf 115461874925636) (lf 132507191861423) (lf 132507191861423)) (lf 3514795)) (node (node (lf 86441664369572614550765582) (lf 981884780365283382) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1062970472298815628) (lf 82472767504396) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 113643749955258445145505848) (lf 1080976068271767587)) (node (node (lf 1071961176731410574) (lf 9298276037806919712880) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 119311441748167) (lf 127553416003606) (lf 119311441748167) (lf 119311441748167)) (lf 3219847) (lf 6862900449926877265948))) (node (node (node (lf 11611021453) (lf 8043618172535514284062) (lf 11611021453) (lf 11611021453)) (node (lf 4094124077) (lf 17247387686) (lf 4094124077) (lf 4094124077)) (node (lf 2105553) (lf 1098986069003108388) (lf 2105553) (lf 2105553)) (lf 3350935)) (node (node (lf 10330573028833030774792) (lf 819750794525327406) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 46734143692805) (lf 141303619682378) (lf 46734143692805) (lf 46734143692805)) (node (lf 2023669) (lf 15838576714) (lf 2023669) (lf 2023669)) (lf 3375473)) (node (node (lf 1319057) (lf 8043699252721969889338) (lf 1319057) (lf 1319057)) (node (lf 5436465229) (lf 134149814779916) (lf 5436465229) (lf 5436465229)) (lf 13946297033705294348346) (lf 9371657637358869921808)) (node (node (lf 1378131176279400482) (lf 1157559253780561928) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 8120901657) (lf 10335059994) (lf 8120901657) (lf 8120901657)) (lf 3211529) (lf 7527046286976412385308))) (node (node (node (lf 1216014783430770703) (lf 8855364983772758523934) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4228341807) (lf 17248600134) (lf 4228341807) (lf 4228341807)) (node (lf 7449976939) (lf 606246) (lf 7449976939) (lf 7449976939)) (lf 3293511)) (node (node (lf 12550643867) (lf 1116988373153153070) (lf 12550643867) (lf 12550643867)) (node (lf 44535120453701) (lf 1126029660020228204) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980549813) (lf 137454792163436) (lf 16980549813) (lf 16980549813)) (lf 3408249)) (node (node (lf 22542605918217) (lf 9372062984415078187066) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410953392339) (lf 882783596853903374) (lf 120410953392339) (lf 120410953392339)) (lf 114852675792886373586534460) (lf 6198817661073102192664)) (node (node (lf 65424767508519) (lf 1157532865903755278) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626072694811) (lf 115459056353306) (lf 67626072694811) (lf 67626072694811)) (lf 3375385) (lf 7896044218846057807900)))) (node (node (node (node (lf 4630814725) (lf 6420223629252828135454) (lf 4630814725) (lf 4630814725)) (node (lf 8120639541) (lf 1062938032812687382) (lf 8120639541) (lf 8120639541)) (node (lf 16980353237) (lf 9224416956638909235226) (lf 16980353237) (lf 16980353237)) (lf 3260709)) (node (node (lf 12147990681) (lf 927833887450136616) (lf 12147990681) (lf 12147990681)) (node (lf 499769) (lf 17248977012) (lf 499769) (lf 499769)) (node (lf 138554573168812) (lf 13153894450) (lf 138554573168812) (lf 138554573168812)) (lf 3391829)) (node (node (lf 8117414157133615939724) (lf 8043618184630142189620) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 42336231399437) (lf 107761266884616) (lf 42336231399437) (lf 42336231399437)) (lf 136905775308983) (lf 3473791)) (node (node (lf 103365905588364) (lf 9150666037728258162766) (lf 103365905588364) (lf 103365905588364)) (node (lf 1761367) (lf 1107967979624366102) (lf 1761367) (lf 1761367)) (lf 2105473) (lf 954846689523990552))) (node (node (node (lf 1269903) (lf 8043564129339985739806) (lf 1269903) (lf 1269903)) (node (lf 67624059232283) (lf 1157562553523453978) (lf 67624059232283) (lf 67624059232283)) (node (lf 761937) (lf 15838576676) (lf 761937) (lf 761937)) (lf 3359023)) (node (node (lf 10256777044239291973655) (lf 918828887084433452) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1515681) (lf 1157559257807093828) (lf 1515681) (lf 1515681)) (node (lf 131957436039342) (lf 134153572876356) (lf 131957436039342) (lf 131957436039342)) (lf 3228003)) (node (node (lf 720663361889681550) (lf 8855392018564662329398) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 61028197556295) (lf 882782497342259212) (lf 61028197556295) (lf 61028197556295)) (lf 9445854497302812229816) (lf 1135039055815114819)) (node (node (lf 3288702993) (lf 88520082333708) (lf 3288702993) (lf 3288702993)) (node (lf 135804116164759) (lf 137449020801046) (lf 135804116164759) (lf 135804116164759)) (lf 3285391) (lf 7822131141761518780444))) (node (node (node (lf 13758734477) (lf 9371783745845017919518) (lf 13758734477) (lf 13758734477)) (node (lf 4094074909) (lf 141303082745894) (lf 4094074909) (lf 4094074909)) (node (lf 1908841) (lf 115454224449572) (lf 1908841) (lf 1908841)) (lf 3473729)) (node (node (lf 1269787) (lf 8855256906177794457646) (lf 1269787) (lf 1269787)) (node (lf 11953868503918561476612) (lf 1157554860700041298) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 2023635) (lf 16778215498) (lf 2023635) (lf 2023635)) (lf 3482023)) (node (node (lf 29140078370853) (lf 8855364999165921312826) (lf 29140078370853) (lf 29140078370853)) (node (lf 7583965257) (lf 9076689873965052117004) (lf 7583965257) (lf 7583965257)) (lf 2072701) (lf 981863889644355600)) (node (node (lf 31339638579237) (lf 9395511308) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711885013) (lf 1125984577425539098) (lf 16711885013) (lf 16711885013)) (lf 3211535) (lf 6715398554930970476572))) (node (node (node (lf 13892968591) (lf 8855419026968287068190) (lf 13892968591) (lf 13892968591)) (node (lf 4228309023) (lf 2105418) (lf 4228309023) (lf 4228309023)) (node (lf 7449960523) (lf 15972810790) (lf 7449960523) (lf 7449960523)) (lf 3490121)) (node (node (lf 14698143899) (lf 8855364992568851546158) (lf 14698143899) (lf 14698143899)) (node (lf 57729259986953) (lf 1157560360539963508) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104664330421) (lf 135256305746036) (lf 139104664330421) (lf 139104664330421)) (lf 3506553)) (node (node (lf 57727112224777) (lf 1117005965339246664) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 107761669537806) (lf 1744981) (lf 1744981)) (lf 9445872510601273245884) (lf 6862900447727854010392)) (node (node (lf 65424633258007) (lf 1157554856136638478) (lf 65424633258007) (lf 65424633258007)) (node (lf 137453719216338) (lf 135250265948186) (lf 137453719216338) (lf 137453719216338)) (lf 3490073) (lf 9297996768450533867548)))) (node (node (node (node (lf 40133315338245) (lf 756691603649003550) (lf 40133315338245) (lf 40133315338245)) (node (lf 12416639157) (lf 1157560354231730198) (lf 12416639157) (lf 12416639157)) (node (lf 6376087631) (lf 311332) (lf 6376087631) (lf 6376087631)) (lf 3227943)) (node (node (lf 12080873624) (lf 8855364989270316662824) (lf 12080873624) (lf 12080873624)) (node (lf 1056817) (lf 16778535034) (lf 1056817) (lf 1056817)) (node (lf 69826572574827) (lf 15570108466) (lf 69826572574827) (lf 69826572574827)) (lf 3539287)) (node (node (lf 52228882915351) (lf 8855364995867386429492) (lf 52228882915351) (lf 52228882915351)) (node (lf 100344827939109294114947084) (lf 127552476479496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1144050661371592886) (lf 837755297094647836)) (node (node (lf 1433647) (lf 9372026969911710318676) (lf 1433647) (lf 1433647)) (node (lf 52232641470487) (lf 1044917583901671446) (lf 52232641470487) (lf 52232641470487)) (lf 1056881) (lf 1143997876692123672))) (node (node (node (lf 24740957921293) (lf 6863008537417445982238) (lf 24740957921293) (lf 24740957921293)) (node (lf 94905178124558541550665754) (lf 2105380) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1056849) (lf 16778215460) (lf 1056849) (lf 1056849)) (lf 3277107)) (node (node (lf 117658348617879) (lf 9371864818334892130348) (lf 117658348617879) (lf 117658348617879)) (node (lf 2105505) (lf 141300532330566) (lf 2105505) (lf 2105505)) (node (lf 111225898279995991998988336) (lf 115462009143366) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3178857)) (node (node (lf 1318945) (lf 9371927874227233570870) (lf 1318945) (lf 1318945)) (node (lf 61028197523471) (lf 882782497342275596) (lf 61028197523471) (lf 61028197523471)) (lf 69827377979483) (lf 6641512492847125954576)) (node (node (lf 7583703057) (lf 134151224172660) (lf 7583703057) (lf 7583703057)) (node (lf 1777753) (lf 1125982378402594838) (lf 1777753) (lf 1777753)) (lf 3350935) (lf 9150296715071022415900))) (node (node (node (lf 918828892453732493) (lf 981871586225750046) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8389107741) (lf 141304022384678) (lf 8389107741) (lf 8389107741)) (node (lf 66527500509225) (lf 1126015363751493668) (lf 66527500509225) (lf 66527500509225)) (lf 3178821)) (node (node (lf 50031738740763) (lf 9297996778346138517550) (lf 50031738740763) (lf 50031738740763)) (node (lf 1630279) (lf 1157562557281550418) (lf 1630279) (lf 1630279)) (node (lf 68727597867093) (lf 134154512400466) (lf 68727597867093) (lf 68727597867093)) (lf 3277173)) (node (node (lf 10773132748219717271556) (lf 8855419042361449857082) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 16174948559) (lf 9076473702282449567758) (lf 16174948559) (lf 16174948559)) (lf 68727732019293) (lf 9298275985030361579536)) (node (node (lf 11363464596172608782372) (lf 882794047046451212) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 51133398278171) (lf 891797393312628762) (lf 51133398278171) (lf 51133398278171)) (lf 3440913) (lf 8043591149838238384156))) (node (node (node (lf 26939175854089) (lf 9150666011339979096094) (lf 26939175854089) (lf 26939175854089)) (node (lf 8523341855) (lf 17248698450) (lf 8523341855) (lf 8523341855)) (node (lf 68727060930637) (lf 115454224252966) (lf 68727060930637) (lf 68727060930637)) (lf 3260747)) (node (node (lf 33537051025421) (lf 9371909855430677545006) (lf 33537051025421) (lf 33537051025421)) (node (lf 99135754527527676485861384) (lf 76974940848136) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69827109511223) (lf 1126027458379579442) (lf 69827109511223) (lf 69827109511223)) (lf 3277179)) (node (node (lf 128105521160329) (lf 1144050653250650184) (lf 128105521160329) (lf 128105521160329)) (node (lf 12544200349672429731908) (lf 134149948997646) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 69827243728959) (lf 9297870665461944008728)) (node (node (lf 93696104730989123407855638) (lf 1107974028549603342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869901) (lf 945840589646479386) (lf 6241869901) (lf 6241869901)) (lf 3277083) (lf 8043699236229295472668)))) (node (node (node (node (lf 9740061028098951421956) (lf 9150341752166807830558) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12416622761) (lf 10805788698) (lf 12416622761) (lf 12416622761)) (node (lf 8523604055) (lf 134148203528228) (lf 8523604055) (lf 8523604055)) (lf 3408169)) (node (node (lf 14228553884) (lf 7600842279266732589100) (lf 14228553884) (lf 14228553884)) (node (lf 1564849) (lf 141301337702450) (lf 1564849) (lf 1564849)) (node (lf 69826438094895) (lf 16509747250) (lf 69826438094895) (lf 69826438094895)) (lf 3408225)) (node (node (lf 34636696838159) (lf 8043618185729653817398) (lf 34636696838159) (lf 34636696838159)) (node (lf 121509793800333) (lf 9076680864566774104072) (lf 121509793800333) (lf 121509793800333)) (lf 66528440393785) (lf 819750794189783086)) (node (node (lf 91277957943850287122137102) (lf 9298239996915272777818) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65427317907479) (lf 107762206408726) (lf 65427317907479) (lf 65427317907479)) (lf 2105585) (lf 6346391615862070296604))) (node (node (node (lf 9887797112474236461060) (lf 7527109338470707314718) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1126004373065261210) (lf 311329) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1810593) (lf 107757106135076) (lf 1810593) (lf 1810593)) (lf 3424565)) (node (node (lf 1253401) (lf 9372026947921477763116) (lf 1253401) (lf 1253401)) (node (lf 614467) (lf 141301337702474) (lf 614467) (lf 614467)) (node (lf 132507057856721) (lf 135253218738246) (lf 132507057856721) (lf 132507057856721)) (lf 3178861)) (node (node (lf 270353) (lf 954865381221662778) (lf 270353) (lf 270353)) (node (lf 130855844044998) (lf 9395847180) (lf 130855844044998) (lf 130855844044998)) (lf 69827243499579) (lf 8043483056850111528976)) (node (node (lf 16174686381) (lf 725162012505718792) (lf 16174686381) (lf 16174686381)) (node (lf 8120901717) (lf 9224443976037650251798) (lf 8120901717) (lf 8120901717)) (lf 3514795) (lf 6862945485923151052828))) (node (node (node (lf 43433863553039) (lf 8043699237328807100446) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091061) (lf 13153894433) (lf 16980091061) (lf 16980091061)) (node (lf 16644964585) (lf 1126035154961088548) (lf 16644964585) (lf 16644964585)) (lf 3162439)) (node (node (lf 1270064576834289691) (lf 954858784151896110) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1468220762757849154) (lf 1126027460996972648) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1675407239156768820) (lf 134155988795496) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3277175)) (node (node (lf 1324087979945549858) (lf 9150666026733141884986) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 12470404365078758056002) (lf 882783596853886990) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 114852675792889672658419804) (lf 8043483061248158040088)) (node (node (lf 134153036562613) (lf 1157559254048997388) (lf 134153036562613) (lf 134153036562613)) (node (lf 52232909840411) (lf 10335174682) (lf 52232909840411) (lf 52232909840411)) (lf 3211543) (lf 837755297430192156))) (node (node (node (lf 82209907429036952849072136) (lf 783718698971414568) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819292319) (lf 17248878696) (lf 12819292319) (lf 12819292319)) (node (lf 13429788193594314408012) (lf 1098987168514752550) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3457357)) (node (node (lf 10478164998020239958042) (lf 9371927869829187059758) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 99740291233317385855918146) (lf 7305604282303086018568) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1684415537923153974) (lf 1126007667170033732) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3416479)) (node (node (lf 1044936280432255112) (lf 8855419052257054507084) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 14832804051) (lf 1125977980356083726) (lf 14832804051) (lf 14832804051)) (lf 115457138711704186634616894) (lf 756688305114120216)) (node (node (lf 135252279746710) (lf 141297310810134) (lf 135252279746710) (lf 135252279746710)) (node (lf 8389369941) (lf 1098962979258777626) (lf 8389369941) (lf 8389369941)) (lf 3440925) (lf 8043735265026314502172))))))
set_option maxRecDepth 524288 in
private def p21835 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17f42e185b90c86192c14c820903ca1e4c11b85350a7e14e43c8879509d610242b5441388261e5a3bac1410142016409a476d8b821aa231fc0e5012d104e2c887870f0a104c3c540e5828201cc0508017002a01dc03c813f00b2002400280070022039414e81348c4f12540d245df9a8a177a0f9c5bb0dd103f607e8179887217f437f869e81cb050405080cd07a20f4c1e6812f026a098c13d827f050a05e4072808f0c4e18f40f985910b2a25da0f9c63f07ea07cc48981bd124918fe48a81bd124d18f64b98911124616540de4627928a165449f8941128617ce1fa81f282f3098c0bc8887112a22143e082490b2a08242d3cd7301f50dde37f862682f30a7c0bc41f3882a0dda039c13f00f201dc00a8013022601cc31f80590142033c14e8d7903e61d9c1138775000e087c3b582190eda16542098d75054a08ea209c265037907ce1528203019e00240038221044a086c114879d1026204440f80911036136c1df81f3049a091440680d9082617cc40c85a707fa177c0c480ac83e716540ed863d0b72192c373829903e61492209c14308260154087437787720d7421c837710b71a7c347c6ff0d1d1a962df86a5087118fe08980130022001c0028009027e01e403b8015002e033c03982610c7e1dc2340c6a70d01214632487078e121c1a411c6f50bbd18fe06780a100b218a60a0812e83af315c1f28c52837b091410281c5053206f40eb45f58dfe18f2130c0a100b2051406683b70876110c1e883d3079a04bc40b885510a621643d48595011e20cc26d820f025a06241fe83ff10a2216c13082b9021e098c02a8823049a16be0ed8431853206f631e86ff0c9506262ca83790d1e16e434f86e708720e7c292412d837a208c12681db0c7e16ec314818880e7044c06780a10026005403b813f00b2001400380730a6a04b4101829d054a35e42d78767043e08643b5876d086208fc6ba45af854a0a741128d7d047e2052291c0df0d0e05fe36e85f4825b004400980a1025a044c00b8007000a002409f8079002a01cc0bf8770872f08d4647417f8a6a028406683b70876110c1e883d3079a0e5c40b885510a6216414d829f080216540bf844f05a616bc26a83790d1e16e434f86e708720e7c29145af8ad6311c26b885a80e700142d7807316691a461698b2e84b706f412d818e872f03d405080cd1af60edc1e883d3079a208c42a885310b2094c2008595020617f42ff85b90b761a7c348839706ed10c61278430831b05140668443057104b60678059028235dc09640738226033c0508013002a01dc09f8059000a001c0398203053a0a946bc823b1aea09246be8767043e08643b584310ed901ce08980cf0142005c009801500ee04fc03980590012001400380111b020a840c687711aef033c6bb418d81ea033421d844107a204bc04f885305a610046c280571046094c0c64d859b0613246254d81819e02846bc8d810ee1360e12d81de9b0303d40668d7b087611041e880571046214c169825308020636191810308ea180c0c685bf0c5535fe10f80969afb09241018221044a086c408881308630714132843103ad35ee0a280cd08860f4404f881704b606f415c4d79828204b26bbc2a100b204ba6bac815044a1dba6b9c603053216fc3284a4594ba296c15c4a419482291415c40cd828a033237cc6750d0d198e34d86f88ba317443314d718c2e174636e85d0872f0e5c1c984389adf1c2432145838b22160a6b6c6ff0bf91a662cb84b90bc30a6436686cf0c9d16be0898013002a00042f081eb0b5d17860038c228b5f02ac2f085af0c32057a349c4390d321c2434e468b8e121a4a2d9c68b09c616cc36c46bf8de61afa6b5c61502b91ab6356844c886318f431f85b90b76192c2ff82990862040a6b4c6c50bc126562cf859b0b32265424d89908ccf1a6c33345a98b52000a6b0c59f0b3a35826b3c0030b6316cc2d845b78b6e18726b2c5b70cd135761608d5c8b9f1bd42e74d41829635040b04d638b3e167422f4d5f8582357a6b0c45508ae266a6afc3991abb0b7c1b28d5b8cc21bd434246758dba19d26a6c59b0b320aac1518d4d1ab308ec2a64d57859e168e32b85a30b4316840014159801e056269ec14b1a79184e2db861286c70b041b14d559a521a0a692c0031a4a05626a3c14b1a8d354e16084d909ae07246a483629aa31a6c34546b1889a0d8c3588d4f8d8a1a226a6c4d1087a0fc230ac44d0c2a1bd43564d4b85820d940e58d498d161a6c31c4d47833605826a2c6f50c69350e0a581ed1a6b113469a81ca9a8318542d38635039534fe68c8634942f07ac50b4d3d83da072a69dc6b10899182e379860a9a7334e469a844c9a7307540e445c98de6172269bc2bf08d634b268dcd1b0ce934d635886378d8a18da699c305000619d436e85a89a630e0c16a48a388de29ba27dc4fb121116ae2d583068e43167c2cd88a30e4134be34d86789a5b0c142d5c5ab0ce934ae68f86729a531bcc32b4d27857e1132451c59f0b3611ec23e89028e43228c23b88a08e3f16742cc871f0e4613dc3904d258c161bcc2d04d2385560a8c11d4d218d5a347e37a86608b5716ac68ec6af0899346e36e86ae9a331bd430a4ab7857a0afc55b4d178296291268aca7f1a2705a451b4d11829605820e3c14d038d0d7e160835e9a1f0d3c0da84550971) (ReplayFast.packedGroup 6 0x102615882a3098e07ea1ffc0c901710efe55d8acf07322b921a7c59f0b3616641a783bf13550a0e5518ae505620a8c141427b8b3616641ff847708f609ec46143ff8b3e166c2cc89ab04f60d3a1e9cab1061a2b221e8c59d0b36024404784f0877f11ec461434f8b3e16641a743b7954e285c529434f88ee11f445f432987160b52181c5c10bb90966181825904f50c0e12c85990b3626242cf8985116e11e454142f39a421132141ca4f03f607b407f427d8d561132136c44d1a360c0a091c123092509862fe86ff0bd109662cd859f091906c62de86cc82470ad4155818e81ff167c2ce859b0b32163c49e8939127624ac1a783c308a209643c4813d042a09f445481b108f212ec36585bb0bd6031c07f80330b3209643c4892b088e0adc15a8011003602343a540ff8b32167c49c892b069e167449d84510b3624f413e88a908f2163c0d884bb0d9a16f4351864f0d9616ec2f586c90b7217f413680ff15c6136448682590f12085409e82610786025406181230fb909f607f827b856a0aac0c842798b82189212cc2610b32167449d80ff056a0aac13d82790126024448687dd041e09640ca427984c216642ce893b0b3609e449e427b84da09842cc859f1272167449d80ff0b3624f4454847915c609e626c827884db167c2ce845f04d9096601985990b3e24e42ce893b125611441e1859b127a163c12a825908ee1d2c029892c84db135413085990b3e24e42ce893b125611441e180ff0b3624f4223843d15b211e423b88a9125a09b4194803300a601543a587dd04b20854107878904f3024c486426d871609861698599126210f422380ff0b32166c49e859f127224ac13083231259098623b82c5155909662cd8599127a095c203859f12720d4c0db813f0b3a24ec2c782b70a521b9c37485b90b7617f42eb86a1020201f421c80cf0236016400b883a84530204102c5d70b7617ac06341238142166c2cc893d0b1e0adc151840704ae10e408082990246033c098883a83cb34a432f40ff8b32167449d80ff078624aa07fc1e50b36081423a85990b3a24ec49e858f088610f411484d509ae1364498890d071a024c04a82c30f121f74495813d080e095c12c85b90bfa1bf407f8565019e0fc449b83e707d22afa12cc5990b3e24e41a7859d1276085409e858f088617a433586e701860bcc29380a1074213cc1da89348453081423a85990b3a24ec2cf89390b3624f42c782290fba101c12b82550ace0a4c37e85b90d9212ec1a7892a8453167c2cd848d091e081423a85990b3a24ec49c858f04b214a437386e90dde16e42dd85bf0dfa1b2c2f782610f1204f4063801104521d2c131c1b706a612ea130c59b0b3224f42c78091011e24c448683ff04a2159a12cc215041e1e24047890c84ab095c20385290ace1b9c11bc6ff0df908a622382b7056a014c04642258c22088634d865a83cb167c2cd848f0b32167449d893d0562132c6c181e51219086e2e085f0840b167c2cc89390b3a24ec228892a84072b8456183e31599079626c8a8e837b113432b86f30d55063615f83028313167c2ce898108ee26720bcc365025b000c34486c50b59041e37985c481f718746b282dc81d70eb417040e5881603a408740cd88ba14ca03cc0790496091c3e540798f8a09543f7407783e61932039c1790205005e1518132802b005c009801501ca01cc03b805904d901de03b807900b61e0a03cc77100ef0164112826d102e016c43f407381ca005c0098015002201cc3bf80a1019a0f3440b889300b602a443f8189110901ce07d80e500e6005c009801500ee01e409f805900120014003801101d61dc402d81210f0604b40c6858f0b3616743ca8793012a041c3c7418d84ba06e40a182b904fa1e1c04a818d020a1a420c6c2d317e607ac5ea412d881209ea083c3bf09ae0ffc21c885b06f103f621c857f0e0e1a72075c0a1027e03340478091076e10ec22083d3079a03ac02d811f01fa06e40c68189020e04b4102820f1251062613e81f8825b041c09681890b2a25d40548928831b096413c818c831306f431e82451252136c2d7412d923a02a44a04107921602a448940fd827e237c47088c511ce136c1078595031217cc1fe88e311b603f408282d3064903f611b83f081d7028406683cd07a6024404780f510aa214c130883310b2136c083820f0b2a04b42f9818d10ae098c075883d048a16ba07dc0fb055a0a7407280730026005403b8059000a03f40f2876700b606843bd41e584060164110821b04520794136c2ad053a06820f2c13f04da016c08f887d0f7a0794441426d8f3a204440f8813101e093c2ca826d0b4d079612785950b4d03f607d82251afd03ee07280730142005c009801500f204fc002801101f61dfc40b87c1019a04841db83d107a6224444a84010b2a03f207dc0e500e6005c0098077027e016400281e50ee2016c08f8783012e09ec14d82a3050609e413e80fa898b275c4ec82b88827167c2624409850609e413e8412850b192c14c427b8372068211bc36d09a20fca0f2c011014201cc0048005000e079401680cd07a21a42104c2e50681079606683d105a62f22097c851053103960a080a100b20394070812e81cb1dd4142827f04f60a8c14d826301ca01cc00b801300ee04fc002863f01f71d743cb878b0f0e164412480fb0bf6)) (q (ReplayFast.packedGroup 6 0x5560a4815485bb0af416e41578292055a0a9c14902a5020609f808080fb04fc03e44bb8b2e12ea063c13d018d030e09e80c2818304f406040c5827a03122b1c5930ac5159e2c985668abf164c2af45658b261592182c2bf06090c0615f830085ff0afc17f4307857e0c1a25bc597096d18b632a862c8c8f1a9c33746098d4e1822001c647000518ee323863a8bcb191c2f245f98d3617e22f1c69b0bc5173634d85cc88e71b3c239467f8d9e19fa318c6cf0c611a5637586948cdb1bac336467d8dfe19f235bc6c50dad17de36285f68d671b7436045cb8dba172a354c6f50d71171e37a85c68d471bcc36a46a18de61ada239c6bd08e51136359844c88731aa421c469f8d4610e234ec6a10871194634f84388c9f1a7421c42998ca20a622dac64f0531000e2da80028b4b1694001436185820d821b2c2c106c9049609c812480ff04fc03f41c9829a07220afc14b02bd056e0a5815a82bb052c0ae42df857a0b7a093c139024d103e2cd840e8bc304fc2f042638b2e098a072c14301c91e4610f8d828edb12744ca4087828e021a045c147011502260a38088821f050c0874135828204d2098c1410261130e2cf84c28983167c260464d8b2e343a2b7c59b0add14ce2ce85328b1b16642c645318b3a14c2297c59d0a5d14b62ce852c82670504099458b8b32162a2c4c5990b11161e2cc85868adb166c2b6456b8b3615aa310c2990c9a1bac3104653853210e43b686528c93192414c478f85321954329478b867a0b823c4c47108d2331a3c3c43d088e0c8c4f489ef13ce0c3412c44a188da1282384c2bd0f0d18be384862e8f0f052c07d4785829a352a33cc59d0b32005c4c9845112e1198e2a486630cf11e0e00b859f0b36253c29c89908eff347c31a477b87420b7a3a8c75114ad1dd628d850089f7167c27d877508ae114c4b647758b3e16744c7845512dd1dc6464859d0b3223cc27b88f08ccb0af416f85010cca1b7e36286de82b305240ac46f78d8a1bda373c59d0dcd13ee2cf859d09f51ba63b88a928dcf1b9c374888308a221fa3b8ca770732299a0e5c14d0395198637a866105b70af416d47678b3a166400b89a508a622723aec59f0b36005c4cf853912ad192e2cf85990c951b0e36e86c28cb3346432c4755829a34d2373c59f0b3a1b9a0b0c1610b63000c2d8861a8ea32aa40f58a1a8e9714e46a046fd889a000c2d886b28d97264c478849b131d0ede36589ff076e07bc52346e988a6115447346e79202220422b88e48db70af416f86cd8006198437a85a48d970edc0f681f5140d185630a815e89f7225c44c8451111d12862b984a081ff16742cc80fe89f3167c2ce88f111de114446e40ff89f603fc27b84f5119903fe2cc859d09f603fc27c88f6807b0ac415181fb007a03fa35acaef09962b4a357c6b508991aae5278ae503da2a8a348c53f0a7617620c4c18913451a261868a268ce3228424c889e8cd722b429c88bc893f27841898ae8893b127c24e80168cb71abc6934657829635aa02fc05d00be20ba23ec59f0b3221ac433849b1059096612c859f0b3625ec24c88b308f225f2205c40b0b3e166c47788671322016c3a88049008e25ec23e88b88c9723744b8849b12d9190e00d81af006e08a227dc8d109f623d225cc5970971103e277840f0ad519062cd822309d614ba31fc2570ac9180e162834b0631171621c85c5024d040e09f8039080a040a2fec13b04a600dc08145c1842a0f1c21c85c1018503ee07d815e840b04fc10a83c7040a01fa2f8c9f513d6146c4fc4213842605ca2eec3c706a606dc09f84510036020417b85dd0caa19c22edc6a70bb517860db835300f917666b18a7f0b3616642ce89ad002e11444bc43d1880e17c42b38703069f1a9c301408d811a20243f880d70f750236046884f01a6257215bc5e109750a0e00b859d0b32259c229888c811b03540688874807b293456e81ed1541005e2cf8599088e10f415b82b50556005c01e880b021e023414183d1005e022401242838556005c21e82b70b32167c01e880b0bfa043c2cd89ab01ce03944b189a10a761534578408d8556005c21e808d088e0ad4193818f0bb102362cc859f088e0ad415b8017011a1d542fe843d055600f4405810f05060d3a2fec5990b3e00f4405859b135616744d484d709b217f21a7c9c713be01d401789f482470aac151823c807b16642cf8017056a0aac01e818f117d00f601e81810c7d00f600b859f0b320ad415582590246065445f834f007a276a091c59b0b3e005c091463f8b36167c00b8447087a123c193463d880e189609d810284c304f4130461d8532031432685eb8dd617aa249c64d0531102e15b802b0815005e2cf859b0b320adc15a82a3005600b430e81a1002e241443c805b0eaa0124023825909260d3c541461d8b3616642cf89ab087a0aac151802b005a353411f83f313fa258c29d89a080ef01dc14c4229827a08a2302c5eb0dd6175a2fec997012a246a2fdc7090c8117be35385ee8be7298c53382eb14fd17c612b81028b7f16fc09e85ef018d17662cf859b091d17162d7869c8b8710e42e0c5eb0dd61a822dec36f013116ee2de85d88b730dbc16945af8e121812130c0c704c2040a2d6c6350b4f1bd436d42838b36167c263848d050609ee2cf859b091a09ec12c44f18b5a000a205c02d002d) (q (ReplayFast.packedGroup 6 0x120c01e8a8308a2154426e8537151e14d415582a3047a14d421e854909960fba26ec535087a0aac1518a8f099608f41f78512890729bc2288535007a16742cd8447087a120c3a5847b130e0c8c16984dd07de268c1f18a7689bb0dbc2cd859d0e6211c415f84cb04fa1a8c26e8a8e8907120c3a5c03d1505120e2ce859b0e6211c415f874b10b6120a3a5c309061a0b445314679801e0b3a037c16902b900f601e82b50546068c0d0806f0cf11c8e6aa83608e3f133c1f746e78eda0722365c02f1a9919e62cf85990955196e2688a768cab0afc696464b85820afc55f85f189962b1a141c5f105061a443b345f18b3e16742cd85f10d2214dc4b0896508a6222a2f8c59b0eba1524229889b0a7222222a4c59d0b36268c29c89588a2716742cc89a50d22259a27dc4fb096d135e40682de893318e40e544098dee15221dbc19b02b90da611b865084db053422642039ac629fa07fc4990b3e16742cc86ca81e30f8c1b2403d8dce00f42cd859f091a0c2452e88a3093a053432d8a6e807b03c407f803d099e166421e8d6307de23fc101859d0b3224241368016807b16742cc80f11212005c6b1803d04db114447540ff8b3203c439180fe81e30ac415180f109a213340fd80ff05821c7c56940ff8b36167c2468d63099a1324373830911ba2a3c15882a303f609b45238a53149a29240a680fe84db16746a6826d153a2b2456181ed0a362342136c447152600bc1a1877109320cd42f840ff88de146c24c826c81e303c407f84090a260b9207fc0f10b3e16742cd80ff09ae0e3c1d883ad076e234446788d306d2358c46588c689af0b9407843b78dce166c078843d071e0ec41d688b9076e15cc1b48ac907de0f8c47e43b794ae2bd40f68aa886d31b9c45c82c10b3e10f42b98537154e05341f783650c9623e207fc6e70b36167c2ce8599087a03fc26784c70a2e0da426b8751076e240c29b83ef11f10ede3a8838f0b3e16742cd83b7120e117c4748451149a28340f58aa0876f167421e8537076e0fbc47d44d7954a28540f58a50876f14dc26b83b7153e291c160835f0296192e6a88782876f14dc32a8a0903d6292a1b4c59f0b3a166c46888cf11a6117c463845115c22b3456d8aa10a6e195207fc59f0b3a166c22183b711a2234c3a5857301fe0ed41b484cb0c9619e23a5c3b715ea2a9c3a58a52919711445704679925e126c46545138a2619e41d684d29177003c0aa48b995a615cc56b4783892e11323b6cd4906c5195629c86548cf30ac415181fc8ce7183468c815e8ce316c40af4661831a198433940f19ac603c2325c4d715e116fe2cf85990ce103c653788dd01e22a1a27dc1b10e1d13e62eb848f8bd6031a12dc5bf053103c622388dd067e299c19780f109f229fa078ca7f088e237419f876d14ce0cbc325859f05560a8c27d86790936096c54c85370f062634078823e84b716742cf898f0b36110c246848f09920c8426884cd04b60ecc48b898b09b213d45774499893a167c2ce859912021264484464b8dce111c46e833f0c95229624c88ec8dcf237454346718dce19c445246e7893a167c2cc88b9093622ea325c5f30c9513ee373849d09f5192e2cf85990c961274472849911d5237e15a82b105560a8c52048dd8b3e166425648db8952163210ec21d0a61218e09f869f0d3a16ec2f5807f0526031a3fdc86301a21fea366c6cd05b5233628c8500919335441b248c5865e0632461c39905bd1dfe3bf81c6917f283450582b8917b158c11b8284916f0e741b048b383da057a454c1f502bd22860f781ca913f13c42fb80da8dbb0afc36e489d83da056a44cc1ed038d225e28d84de837f06fc260489582c607840af48938aba0fe4329489181920092447c39905b904be0978580911b0e3c1b0488786c222161c782e4910700245824881875a0b9236ec6dd0b5121fe31b84f090fb0fd41674879843a14ba36ac33905c5080619886d483ff080414e81fe87030e04169486b87060b4a433c1770a5d216e35f827c8dbb19d436e45a38b460b2a32dc18d0cea196a42cc3570981215637c83628f2f0f943cb485383de204a428c2150ca51f2e0b387ca85e70bcc41dc32f05bd20ce0038d66905b07d468846098c120a6240fc2bf061a09b2206c2d305a20f24206844a9037118c22f822710330f2c2974817801e001c585481383aa071a22bc50108ae057a27ec2eb05b909c628084fd0b2209c4379858090230324013480f85de0b72270c51b09c11b5e36b844c901b356c1b0480b816220266b484f08fe3359c3eec639038d0c7e18f82d4808301d402046dd8dba0b8a3e5c00702a91f0618387bd871e0cac17047bb87ca0b8c172832b071e1e5e18386f90d711e561b08d49038d1e4e35686ff8b4e140237ac37506c11bce35287108dd718c42da46dd8656063236bcd5106c11b560c6830905a11b3e37c83048d8b0c4c0c646c18c7619ea35ec57109f91ae61f283648d4f0cc416f469b896e19be0d8869e80e704ec039464386a2190a2e0c13d0b810f4609d83d084ab164c12a4655829a354a104c02f0411180e1fe86028c7f164c31f40cd8b3a03320fcc21903f10b3e15d82ce8a53165429445278b2a149a080c13b020115fe2c8857e8b0316442c0457b8b2215ea2bec5910af90b3615d82cc85970aec16545258b2a14922b0c5930ac1) (ReplayFast.packedGroup 6 0xbfa025ca8700560ad415181a5088e0d0c0168051009611f44f281131441012e537833513c9005602880150e960bfc01e8447087a0ad415582a3002e11fc04880e501d2013402583f101c60d0c0d28a2105c20d9c16a8a870b7e020c02a87868107127439080828123166c2cc82ab05461534073823a8107167c24e88a480ab166c089840b08f221a2029c3f11ab1014605082a3026200bc09a404f8106009200bc08f1531005605082a3002e0054098803d088e10f43a5827b005a0c9a00bc447087a00f43a5827b06460c9c01980170bb211e4047859905a60244049805104ae101c312834f0e06158c26c804f114d014602787cc802b00f4223843d0e9609ec1938033002e176423c808f0b32163c1018051002a1de43b287810272095c203810100a618041a78d6d0e7216ec38181b706a617842b1811f02420a642908650802b0144101803d088e10f43a5827b064e00cc19180170bb211e42cc858f027a08541e38055047a047c09080150506095c2038101069e35b414c84b50ca10a0e3e680530e810056090811f14de0f1c10a813d088e10f401e874b04f60c8c1618327006615dc2ec801708d60afc2cc858f036e0d4c2ee805d031a19ec141869f0ca616ec12b80810e3600540014283880e1fd211ec2c3006620a402987470bba217202ac0510406111c21e803d0e9609ec193804f088e10f401e874b04f60c9c01980170bb211e42cc87cd04ae101c08086010b761784024874880a3111c21e803d0e9609ec19182c3064e00cc00b85d908f2166402a80510f021d242ee88b084071d2c00b82ff047a132c14182030a3612cc0718aea85070bfc267835b0e96358c00b8add0966038c1df423d847a29bc3a5846b0f760bfa11ec2ff0e96358c00b8acd01c612cc56841bd829206f2091c14b0c29023e6b1803d1506023c091823c811f08f42678a7f011e29bc23882bf0b3a166c2a88a930a361cc43568d3b0d521adc22d8897007a16742cd82b50556064451b814f118108f653f843d0a6a0fbc29a82b505620aac151823d02f60a0a17fcd6305fd03ee0a583a103ea03ea17fc2ff14fd1ad60f581c68d57256c0688806878700f41e18ae88d231a444c144c5856a0ac415582a30d560c4c262830d0d5700f4556830f13b51a462ce859b130e11e445a468987ca0d8a330c00f0595192e0f9869c8be734ec2f8c637038d15de00b84770bb1056630581588aeb211441b80a70edd152629b884e8a2711ec23c894a84b300f4223843d056a0aac0c9832713aa0c4c12c8a8689630cd454343bf95da133c568434b8aba194a17fcab714de1d2c1a582ff0b32167c258819708d6113c15a82b105560a8c5208d150cad0bfe53382ff14de1d2c235808f06560b4418486608697111c19f8a6f0e96023c533859f150e12cc197896c85ff023c3a58447087a00f41918a6f069600f415a82ab05fe0644457436b87160b4a17fc59f0b3625a423c896a811f167c2cc808f0a262adc1b582ff095a065c537803d0b3a110c15882a309a213342a483b3077e07ec35589328a9311ac68b8443056a0ac415582a309a2133435683b31a321ba45228a931482358444e451381c60bfe5438a6f0e96023c2ce859f09661cac15f82ff0d5a1aa422c8d1311bd0bfe2358467158906860f7879281c7167c2cc81a10955023e17f80e3011e2a641ea859b0b32153415582a30476111c17181a1005e0d0a0d0c59f0b320ad4151833d034212b226ec4f30afd120e26683b488ff10f4155802b005e043a17fc2ff099a0dae0478a9885ff023c54c8ab701c60f5422880170b3616642a6822b09920dac17f8a930a3613dc3aa8aa481c7038c3a5436b807a13242668ae30a362b92071c2ff01c60c24168836a87872b2c1868ab286d729bc1a5c30d14c50bfe2358a6e81c729bc15f8451089e038c69d844d1a9e34bc17f832b06960b8c2f9434b85a60dbc1b1838314ed038e01e859f088e10f40a68727060a0c8c169867706de353c1b18383153d023e01e859f088e10f429a8483002e1d2c234847f0a6e154404780e306960c8c4bf872707de19542f8434b85a60d2c547864b0b3e1ca469d8d4f06de132c1b5838f06be29da1b5c0170b3e266427a84c706c61ad21a5c535087a0fbc091c4cb151d038e01e859f0b3a111c21e899d13060fbc4358322811f11fc24180170a7214d42cf859d011e048c4af408f88fe120c00b85370a6a10f415582a3011e033c1f9823f0eb9023e241830908fe1d2c1688551002e023c2ba83d314c60c342638ac6811f1d2c184847f05a20dac26e83c30696155c2c78651011e35b407144dd93660c344da436b8d1228a2071c43d0a6a120c3a5801708fe14dc2ab855901c60fbc2a8836b061a17c21b5c43d07de132c55740e38612167c40182d102020c541898aaa811f1d2c23f85570786163c1a5864f0b5e1a9418485510906005c29b85350b3e110c21e808f06d60fbc3ae82d101c60f4c437857709ea04944cc80a107690dae07383090e9611fc24180170a6e14e42cf875d05a20f4c27a836b12a9023e3778535087a13cc2928215041e1c7c2cf879b011e246223fc4830a6a167c2cd843d05560a8c23f83ef133e1a4426e447f8b3616742cf8483134e1cb4397874b08d2133c265827d0d7e11fc18482d107a6146c563830d155d137611e89608907)))) (q (q (ReplayFast.packedGroup 6 0x1a9422786ef082614942aa86530aee034c39e81b70fd515de0a381410e8606dc424428d887e0aa429a856d00a2126c150858b092a16242798577051915ee0a081431096034c3f640518282050c0284577828e050c28980d304e61cf43e88353094a1faa289c14702821d0c1a983491092128c420449b8282050c0a2875b01a61dba146c28b05120a341f083d9028204dc0a1844905660f1c26286a5089e1bbc36884130a4a154425b884901a61faa0fbc535054201342c584950b1213cc21f82a90ada051c0a0813708920acc0a281f70826155c28988470e9a256c3c6895912ae164c12b8215078e06dc1a9849b04361e3c08a80c28a27051c0a08137045e08cc26c80d110e221cc3a2851310dd155e0a38137028605143f48807100a1cfc3af8803045e08cc289c593042a0f1c0db83530f1e126e37886d30a4a154425b41f78a6a0a84026858909e6162c21f82a90ada05040a1844f093608d411782330a2607dc29bc80501a221c20fbc4d909e6051c09b81430b2a08541e385270dca1bb437885fb03621e3c29b84c50aae03442128421022e1cfc3fe880103ee06b425485150f9d155e24a814702821d141ab81ad10de12944174537892a051c0a0852101a21d141ab834910de128c4324521892a051c0a1873f06ae0d2440184a30ff9144e21f82a90a6a15b40a0814309c2201c2ab8a8089c30344203887289b305040a181450ee603443af44c58b2a08541e3864b0a4d126e24a8147028204dc0a18145108e1d344ad87e90f1a25642c98407042a0f1c29386ed0dde06c41ab89570946253421283490d49013621f82a90a6a15b40a38141028611241598145011a164424f849d108e1d344ad87e90f1a109c203849b098a06bc0db81b3035a19ac4ab8889009a06fc209845d094e25644a1894d078e006c1a8805d10c513160a187e9087e0aa429a856d12b6101c12b8141108e109c13b81450f1a051c3a68591026e13144a18351078a194a262c141108e109c13b81450f1a051c3a68591088a0abc09b8211040e08541068889123e256448784b512ae0d4c2628531044613cc28789510b06254c1dc86f2898b113c25c89430da20f1435244b588920acc22e8412893710fc15485350ada05040a1808d093e127422482b3092a13044ab849b009a12c615982a1034512be03f85bb0b69049e05182070c12049a24fc141028614fc29c8052893b05040a1853700a3014442641bd88de08d41f481bd0ae6198a241c13d02720e6c056447f827604e444f447d82fe036a18cc00b001e0c6223dc4c90b11088e11184ed0a6511de0a580028897044c055444782fe037a141c0090505110e33d8306887b0dbc04f42cb85960be416d40938576024a21ac2c10d61103e0a38145004910360b184648817073404b43ef818617ac24943d384ae158a1e1c52b08c90efe43f81ca84430bc428d82cd0442116a1d0c3e706c90e4e19886da86cf11bc4624357836e0d4c25c4327842a0f1c062860500fd0c8e02d8273024d06e610c81b902f90c861f3836286230f24172425f84be103a110c2210d750c2e1cd836085ff0dbc04e42b9829a052c63042b586ea090a158c0ff0a990a06140858885570da42b1403d86c600f427042a380ea0082141c2ed0595080e28d820308b509ee37c8364843b142410e4259829a296a121c2cf1aaa0d8a120c39b1ab908f60a18145013108960a38145004503ee15e80fa83770d5c25381bb0985080e33386ba837b11c41f4830683270afc2d54189829607ac33841358a1221e2098c50f10f104862168433086a14e413588bc8217083c26c8524820315b407fc4c90add03ae085809681d30c8416840e3897a12ba00ac0150819024600a844a811f005415c406d84820a6c12140538d5621ca028c0d30fdd013646b88d90a6e2352023c4e306c600f66a886d8802f003c166822502ad005600b86cb009a00540168090802b0bfc00a8447068603ac151859b0b3210f41558052802b281400a806d0b3a166c028887b05fe0ad4155803d0e9603a42cf89a708f623040c980e3054600ac02380ff034a1d5c4f8805b120d01b6047806d0e9603a400a80a10b3e167423b8101133503f6213827701f9023e0748309002a1d2c0478a6f007a16742cd843d0786127c16a802d070628bc1f98ad707ca0622036c0e90612023c036839d02420f0c6988ad6824301b41ce865a823f09dc2c0406d81d20c243a5808f00da0e4c08f84cf05a20f4a08fcad7099a2b4a036c08f071e047c17f82e10e9603a42bb841f14de0c44189830b002a16742cd858f088e1a9434f87110b7615ec2bf8495051609dc13a834300b201f40908477120e01b43ab41218b3e167443b806b0ea5047e4dd84cd1371040622184d1090503fe24a8015088e0ad41518343034a03fa074c01501d20bfc1718447005601341a140e98e9600f42cf859d088e10f415a82ab064e06543484093837a0b3a041c7070b01012e3fb885f01a2251a00ac2ff00a200540258017010600bc0718091888e0d0c4f2874b14de12c412c4083856a0aac01e8193088e10f4193874b14de166c2cc8d230a9a0fc45108091098a020c16a40918b3e166c04880930a262522049c59f0b361fec23c886101a21fe2048c8ab0f8e0344412408394de0e0c262404b809a012a02ac79f104e0354410404d81c6) (q (ReplayFast.packedGroup 6 0x51c0a1873d06a606dc2cb81370d4a1b4425c84510fbd01ee0a3814300be034c39e87170936013412c8141051609dc08c811504e609bc04687d10fb2156423d87eb0af60d4c19380190026359c30d815b096229542c2859a80bf05040a1805f108e06fc4ab807b04ee09cc046855911a901ee0a1805f0fd205044238449056606fc4ab84c108421aac12b8407092a05143c6807b12b20f1c10a80ff028e1d3402681370556023421385810e221c4c352878f069206b44a684a711a90aae22482b30982051c3a68141108e04dc2ac84a311aa25340d684250692194a08fc427023d06fe0a2805f0f1a01ec4ac83c7042a03fc0a187e9028e1d340a08847026e0aa421f82b301fa1aac2b781bf023a094c0c888ac837f0504423814304ee06fc046411d823a0d4c0db8653053203e42ed85ef0bc2044c061411d836e047207ec1b7078e085412b80fd023b047408b83ee81fb095c2038353036e0f1c10a8653022a170203dc0ff00be05143c681430fd2051c3a68141108e013422282af026e0aa421f857900f60844103820d1112247c48784b508f6255c0468353084e0aac2b7852f0d5613cc4a18407078a03f2155c1450f1a050c3f48141108e04dc26a84ed09d62544355840107820aaa07fc05f0282211c0268143055210fc2c989bd01fe1aaa03dc05f0b3215e403d81450f1a051c3a681370532156c4a145998282211c0a1827704de023423d891e8af3050c02f87e90282211c154843f049e095c48785790d55156e2f783c50af901ee0a3874d036606dc44484b512ad017e0a084d900f6034402f850b878a215a257c445055e0a8428580a6884705040a1826504d620e412dc47b0119017e0a0807b01a2051c3a2824909b2050c211881d003206cc108825b011a017c4378353045205040a182a9056600cc01b819500a9017e0a381410e8a04dc22482b30982128c2ac886500e220bc1a4805f04ce26c4257425b89b208440a3814101a21d1412481370b2209ac12d4423828201ec06881470e8a1364026813702860aa421f855b08460a241038215041a20e44388835096a21bc1a9847b011a1434279850f10da107c2bf87110d4a13842bcc4eb0add14360a0814301a211ec04681470e8a0d4c1248445055e04dc320853110f21384439854d089e135457985630e021c0c0d886a50af20d5a23dc4450542143423d8878884701ec0688141009a050c211826704ca09ac4178839011a12c42cc859b855e0a840fd45998b0a2a5a2c7c1bf0add156622482b3094a1302211c07b01a2156c0a381410e8a013409b81430552112421f82b30ab206b40db882f10de130424a84a7094a215c432808d05620d44211856d0b0213843794559826e01ec068855b0492124c2f584d90ab2031a1bcc0c702060de400985a28b0711e40c880548afb006c063455b8282165c2ca886f096a21c22acc07b0282034426c81470e8a006c42b455589d613a404d425b803206cc12d407b828601ec21088068a432a1453d84b31501108621f82a9020106fe15084c708f501ee0a081430f6609a40a3873f09b211242a7824b00f6201410a83c7084215342aa844f0a4206bc0d681b70f921f4c40184a5037d14862a7854d078e08542c98143028e1cfc0a087b3026e0a843c786490de21b4c317852709e6163424a85210d32200c25184a50ffa1f4c02e819c8aab153c10a83c7084215342c98143028e1cfc09b844905660a842098803036e0d4c3c786f10aaa149c34c84f3092a16322aac14305661124209880308a21fca210c5930286051c39f81410f66013409b844905660a8457384210b1202342138555089e104c40181b7096604ba2aac14102861ecc2138593028e1cfc09b8555100606dc1a9878f0ca61bc42ad85288aab05040a187b3084e164c0a3873f026e112415984c1092a160438687110e2607cc3c78529035a156c3e986a5094e0d243fe44218b26050c0a3873f009a050409b844909e6108422785270dca1bc4383878f035e06b40db87c90fa6200c0df84a5092a15f4046442189e6013457385930286051c39f813708920acc2098adf100606dc22984790f1e1f0c3e486f10a4a042c26a87910fad01ee2a784d900f6153421044c589da1ffa210c04d0286051c39f840f13960e8e00d87f283ef00a400c89ca80f7111415782a100f6029e2c484c90a5d01ee0a081430f6613640a2850d0a161f6c05d80a3140501360a081430542051429a804d0b1207dc286850b017601ec1d184d9014e034440087db0152280a053c141028a02ec41c886d014e280a1d1c141028a02ec21f82a90a6a15b40a381370286112415988470e9a256c3f4878d12a6247c2c9840704ae02a41dd8421040e09bc5078551142614ac2098957036e0d4c329407b8a6a0a842c484f30b1610fc154856d028204dc0a283d907ce0f84146849b00a2164c03d80d30a2615d442283bb0d3a1a541d1407b8b2605040a280bb028e04dc0a187a70e7a1f643f380a3040e09bc1dd83a3141e1a5c345855904361924327807b01890a360a08143098907de026843f055214d42b68141028607dc14684c581ae035429d87b8851b14d4150858909e6162c0a381430af60a34262851301a61cf41a983490fd6128c3f144c589360f1c10a843f055214d42b680510b260f841ec8147026e050c22482b3098a) (ReplayFast.packedGroup 6 0x35439d807b0f6a0d4c2cb8137055210fc0cf810b06ae1b4435283f907ea1ee408a87ae8217017c03880d701aa067c05381910286051c0a0873b00f61ed41a98597009a11141578137055210fc227826f09e616142b68ae70f720fe412584790ca21a7402a823703e6158c26a85330f6e114c085879d0f221e8a137c44f0286050422282af0a6204043db4121891e1a72053c1910286017c03880d7028e050406a873b00f61ed41a981b70b2e05143ac804d055210fc090856f0f720fe4125826f011a09ac0538141028a050c3ac8445026e193c3298707040e08542bf87a50f6e13cc43c426f8286017c03880d70282035421f82a90ade1ee412583f90322051c39d807b0f6a0d4c2cb804d026e0acc0cf8651046e160c2b2419f828605040a2875907760f1c3d884af0f6d04860c8814300be01c406b81470282035439d807b0f6a0d4c0db8597028a1d64026813709aa067c3dc83f90496158c38186a507820eec1e387af0f621edc27684af0f4602341068120833f13540c8814300be01c406b81470282035439d807b0f6a0d4c2cb81450eb204dc0cf84eb09de1edc3d78215078e0fd434e81f30a52113c290419f82860514272809a8323017c03880d70286050406a82a1082a10641ef83dd082e1ec404687ad037e050c02f807101aa035c0a082a9087e064412582450f721e8c273856e832301c402f80d701aa05040a18419011a105c3d684a90f42099c24a81450eb210543d884af0f6e08540a3873b00f61ed41a981b7026e1a64080c4510f5101ee02f807101aa035c0a0814308920acc260807b0832105c04684a30f5901ee02f807101ae0354080807b0282050c22482b3098210843dc824b07f2164c0a3873b028a1d640268445055e04dc35284390e06086c2b184d50f52006c0c887b7096a14bc01489cb0b0a15320c8c141028a050c3ac8215018d04060a0814502861d64053c3c50f5101ee038814100be035c06a8143028e1cec1a887a880e3017c0268147028204dc0a182a9089210fc159849b00e21e9c3a1819f00f615ec10a80a708560d4c1a48849108213040c884a702021254046882b00a209d40d68257025d029e02f849b00f615ec1e38215033e05040a180710f4e0fec0a38743026e029c046841904a310e410d8250814f0504038819f00be126c03d857b078e050c3d383fb026e029c21c821b042a051c3a182518afa20f20bec1f7002205f20fbc21b018d029e02f807b0af6050403883df082e21040c88849014e050441e8451158106fe2c68449067e0eac55e40a780e2050402f84171082064424d807b0af60f1c10a81470e860a8422780a70b1a13cc29386ef032b156c41e40a7889e01c40a0884900be050c3d383fb028e1d0c026849508420d5c02886d10d920d3c11b80a68323112415984a3098101ee0cf814100e2017c0a18191032a01ec20a8419108a12bc046419f828201c40a182a9087e16442c9808d0b1e21320cac14100e2017c24d83c5107906460a081470e86056e1a8883c80f7017c0a0814300e21e9c1fd81470e86126c09b86a50ca210e43818d6d0d1e086c03d8849096a205441e82110af901ee02f8141028601c43d383fb09360134154843f00f613542b78051014f18fc23c80550282050c3d38257014e00cc31e40a785520acc0ca407b8282051c3a181430f4e1c7412c82a9087e0f4c426856f09d213ac4218831041a093c2be837880e3017c0a182a9087e0514038856f00f615542bd407b8286017c06980a70fd6056c03d852082b7146422f407180be034c038849b009a15340a381430e7a103c4e580ff80361f7a03dc1470286017c069873d014e1fac1a981b7028201c4046859100f6106c24d804d088a0abc09b82a9087e12542c0870f0e2206c425c844f023215b402883f90d4a0f1c2bd80ff0a650466154843f056103fe26a870b046e1c4409b814307f2158c352825107821f5427687e4814f05040a18071011a164403d814700be034c39e841b0936013422482b3028a13042098495089e10842c080510a9a1c34388871307f22b9c0f980a70af612d40fb87be814f051c0a1873d026e08541e385290d4a15741a4878f0fc606b425387d080e301ec0a3814300be034c39e841b009a11141578141026e112415980a70fd613042ac84a308421f443f18071023201440d6805b069227b44fd85930b0a13244fb852f13e615ec28e851f0695029e03d814300be034c24d804d088a0abc0a082a1028a03fc0ad81910af611ec25787d90176028c50c8585014d064624a81470286034c39e87d100b60d4c0db85970e2e106c24d8259026e0f1c08c86a50c9e10e431986d10b5e0c0c0cf84b9064601fc22980a302be004c2d8415b80be034c03d82a102b503fe03d805f01a60a8407f815b8b1a13cc0ad857b0232017c24d83c7042a051c0a180d30e7a0d4c0db859700f6106c09b82a9087e0acc32986a50dde149426a856f032201e20adc2a10b1a051c0a180d30e7a0d4c0db85970836126c1578141026e0aa421f82b3028a11ec25787d901761f9c0518207141e0eec50884b3117e14ac2b78a131126014207fc1470286034c39e83530b2e106c24d8137092a12a43f1805d023203fc2bd847b095e1f643f380a30776171207fc3c701fd04660a182a9087e0fe41fa87ef0fca0456272856e81ff))) (q (ReplayFast.packedGroup 6 0x504137807301a21d1402681430b2e164c1ab8873090a121c42f8057007226ba07cc147028209bc03980d10e8a0a840d681b7105e0d5c12a8147028209bc03980d10e8a06dc1ab804d028606bc02a848910be121c2708053049211d402f863f0e060d3c081401d828209bc03980d109b2142c0a0826f00e6034426c804d08ea050c07c8207042a083441c82b1106a11ec04680fd00a613842a6849f0c7e1c0c37d8707023a107c436850f003a14341ab411d828e0504137807301a21d1409b86a506a615fc1ab84f3003903f622282a9087e190427584cd0ad503e60a3814104de01cc06887450492136409b829901ef156c42b407384de01341578147028204dc0a182a1028a211c3c6874d01ee01cc09a8229056216541e380fd09920d2c0468277084e04744ab824f089e03e44a681bb11aa131c0d6805b024e07ec15540f9826e09bc0a08847028e1d340a2878d04520ac42ca83c7026a03dc0a1804d01fa13241a5808d04ee04744ab842700e611d41a4805d01f206bc456848700a6101c35287030acd03e62da86530b7603e403e40fd828a1e3411482b1078e165409a80f7028e1d340a0884704de04dc0a182a9087e054c4ab80fd023a256c13b856b04e7152c04641538282211c13781430542054c13b8273011a235412ac4a50447162c266858c82a705143c6822905620f1c2ca813500e603dc0a3874d009a11d409b814308920acc127844f0986054c3c782230e0a22b401b89dd00ae121402984070acd054e0a2878d04520ac41e3859500e603dc0a3874d0282211c137804d08ea04dc0a181af035a22b446a8153091212940298947011a101c2b3834d084e0da2127c59508ea0954294895b0de2121c3c781af115908a609a807301ee051c3a681450f1a09bc0268475088a0abc09b8599045226dc299844f056e255c0668889005200644e2422984de166409a807301ee051c3a681450f1a0504423804d08ea04dc0a184c9069602342c8822912ae06dc08e878f085a0f0438289510ace13a44ad42298282050c13784c906960eec046413580e603dc0a3874d028a1e340a0884704de013423a813702860a541038215041a0aac158890f08f60234213813509d613b40298951080e0f042b383d10e0600dc01c86a5115a012c1a9848912ad04d60a2878d042a0ac410382ab088a04d2039c1450f1a111426a8073040e08541558135056101ce0a3874d00e622b40d780f7028a1e341378137045210cc21683c70bfa0ac41a78599053108a60a3874d00e622b40a2878d0c86250a039c4d501ee051c3a681450f1a0504423826f009a1114157815300a6164c2038223052606cc0db888912ae033424482b1128e0f1c1a680390c4a01cc2ff81170bd6030a111c15300a6051c3a68141108e0134224822312ae12244a3834d007208a42dd807d00b2016c02e88d5129a129c1a14229828e1d34026815300a6088c4ab8489128e03dc30081028447101c2c980f7028e1d340a2878d0282211c137804d08ea11141578137028603f41a982b10a66166422782630da606c43c78207055611ec4a1808d078a109c34f415381ee051c3a6804d090e122c4ab8947007210140a986010c49054e0a3874d06a606dc0268475089216ec33f81b10bc20c5c25b8059066a12541a1894c81ef09bc0a3874d028a1e34026828f0522094c07b824f04ae22b4487895b090e255c111801902a6222426a87908447051c3a68353028a1e340268475088a020411485db07820f1c3688951056212ec227822282a7243c0a3874d028a1e3439282590032004c6b3861102a6139c51d44518ace0d341b442b7836e0d4c15b44218286051c39f87e904de01340d781b70f92121c1ab4413890a1272207c3530cde098a1bcc26f0802013426484d508ea05040a18145069602342aa814102861e9c13b841b028e1cf424d8445055e0514028849d07f2157c37d87010e0e06c42bf858109e61254298844f04c61fac22e83790f7d100602684c909aa09bc23a8445055e051c0a08143028a035406b873b0eb20d2c046853f083209ac1f787b90496158437d87010e0e06c42bf858109e61254298844f04c61ed422e83790f390fbe0a281430aa90f4e0a0814304de13241a5808d0f6609a426c84d5026e08bc24f823509d61f5c10682850bea07621abc1410286200c068886e803b05040a1826f054216240468445055e14c426c804d028e051425e845d00520f4c1ab8019003a1d3a1e9c14102861f0c068881c8777131c22282af0a62051c3a681450f1a013425e845d11120de6014801906af272c4e4857313850d2e15084c70b110ac613782b112b1014e13781410286014a19fc26b0afd0c8e69f815e856305040a18536855709bc0a08143123e20dc06987d884f707542d9836084eb153426688da84df05040a180f3143d07ce1958192832312f42564119836e12da08ac1b706a61a6a085c3c710a1029e2b98502809b05040a180f3009a287a03dc52b08bd01c613d830480bf017c29d853910e9017e2a48846809b11141578147028204dc0a182a9087e0514026805f00e2035c06a87590e7601ec3da8597036e0d4c0c880a7092a042c046811904d615b42c087b90e161c3c38383f9049608dc0d8864f0ac612e41e384d5089e14cc3db410b814e12540c8814300be01c406b81470282) (q (ReplayFast.packedGroup 6 0x17bc0604029828e11240a284bd00520d144df80d187620b92052c14702861cf43df80190422175c2f587df01470f14063407d855e111400983790a66113c02984f304de01340a381410286051406b873b0eb201f43ce82110366006405187b5097a00a43d489c3078a0d44052862302e2034427c807e81a305040a182b3054201640cd81a70f4102960a1814702821cec1a881450eb20f1422485db0c8e01fc17a805905ae0cdc1a287ac814705040a2814304de004c06b8759028e1cec00c804d08ea098c36386d10e0e028c0cf808d0a7e0cfa051c5ef0422031a00ec26f002601cc157844506f214cc227804d08ea00740518259028e050409b814309361cf438b87a70fd61f7c20d8597036e0d4c13183c500361b442ed86470d4a020417b83f707ea00346ab40a3855e111400983790a66113c137804d08ea09640a38141026e050c0a280d70e761c543ac87b50f52165c0db835304c60f1400d86d10362176c323808105ee0034001865d00fa1a7c1fb887c80fb004c13781410286106420a808d095e1ec2039c141028615ec06b87b680a7004c22282af06f214ba00ec013088a0abc0a1801d0fda0de4066401d802609bc22282af0282050c06b87b708020332009c26f088a0abc0a38143003a1fa439f8013036606dc3e1835700a60ac4066845d098e14c2029c01d0026050c0a3873f021606cc3e1829302821ecc0a2875f05420f1c02980c50142028c0fc87da80a70074009842100a6050c0a3873f035e1f24026826f0fd206dc1ab84890fee100c1a68291052e05043d98475026e17a42f582370d3a159421280730ff9012e089811b0b860312009c141028600743d981450ebe1fa4137807d0096044c068828f048a1f5c07e82b1078e030c0a1801d009601640a087b3028e1cfc02d87d300ba1ff407c87e904de0234009811b04d2179c38380a481a305040a1826f003a01f402580590f66051c39f805b0fa601743fe80f9011a1644009811b02261fa413481450ebe1114157813701a2040c15880f70c92124c38385eb0afe031427983c10a5e13a43ff4103878e085430e40f985660a8425481a481a3050c00e81470e7e05141d1875e814b0acc15086270b01004e0a18147003a1cfc0a087b3009609bc089807d0fd209a40a2875f0e32096409b82a9087e14d4117856b069602342c8853d07a60ac41e38215092617ac00980c4809701f40258143003a1fa413781410f6609a40a2875f028e1cfc38c8259026e0aa421f80a50a6a08bc2b5834b011a164429e83d3056208542da85bb00fe004e00986fc814b05140a1801d0ebe051c39f83a300fa012c0a1801d0fd205043d98269028e1cfc22282af026e01fc2ed80a501a20ac429780f70c8213243eb89bd048a0a62068c143028e007439f804b02821ecc0a2875f055e0a8419380a1014607f43ed40a58286051c00e873f009601fc2e987070bb61fa40a087b304d205143af826f09e6034415883270146029408b87db100215fc28a808c81a301f40a1801d0fd205043d98269026e03dc07c8299048a034207cc14304de05042c88273137903de0a28143003a1d7c10680d181fa1f5a03ec04b028600743f4826f02821ecc13481470e7e01f421480d101ee023407c810b00fe174c081870709b9042e0a281430ebe051c1d1873e820701f40688143003a1fa4029824b0b2605043d98269028a1d7c0268475088a0abc09b85d50bb608dc14c8561042a135429782b081f305040a1801d0f66051c39f82b30542016402d87d3034a00740a181410f66051c39f805d0ffa016c3e9826f01ee023403e80d100961fa40268475092a129c08f84fb06ad03de0a18141003a1ecc0a3873f01f21ff407b805b0fa612a425840f7803a050c029807d028210a43f4824b0b26012c3d98269028a1d7c0a3873f026e03da07cc143003a014c03e814108521fa4125859300961ecc13481450ebe051c39f813700ba03de09387db08f60ac410a85b50b760e8c03f40d180a605040a1801d0fd209bc15085350a72154c0468589098e2a2a03ec143003a1fa4029824b0b26012c0a087b304d205143af81470e7e09bc09b807d0a72023403987fd00ba1094093810b0fb611ec15840738a6a0a840a0814304de014c00e87e90a7202342c484f30b16125403985050aad01f60a1801d0fd2092c2c9804b02821ecc13481450ebe09bc0268475088a0abc09b85650df61c0c38287070f1e081c10a820d0fb60ac43eb847b011a109c2bf86a509e60f04262852e8097050c00e87e902821ecc13481450ebe051c39f826f009a11d42228137086e10bc1a683530692012c1ab87fd09121214029807900e61594382878f0422081c10a87c30fb60ac422e821c80e709bc0a08143054214d429c808d0946162a00ec26f00e603440a081470e8a136407c8103003a0a240268475046601f427080530c7e03dc381407d84de01cc26c80d101f2040c00e842305620f1c0a0814304d60234133882f04ca20e40a387450492013423a8137089204741ab8353026a0154245885f007210140d186d10bb61a04352807d062e0ccc02c886509520d0a0d1c14702821d141a982b3054204640a9c495034504d61a98037031618ac1bb85db0d92020425d80110032113c0dc881c823b05040a3874502861214243885f00ae00e44e84103828e) (ReplayFast.packedGroup 6 0x15412381af009610bc1fc83f70f721eac24287b5007212da025c70508ea050409b81430872159401487b8806f050c0a381410e7604dc01b8439069a0d4c3d584890f6900de0a08143009500d600e826f0026006406a8141028a050c06b8759042a051c39d8595009a04dc01b8055006a012e1fc83f70f72122c3d5403584de050c0a080130032035c09b801d0b2a03540a3873b028a1d6410a803700aa006c04683c7009a11d415080350f72121c3da8115007312542a5858a806f091c0d7878e806b00741378013003203540a081450286035c3ac8215078e051c39d8595009a11d409b824b0aca1e3c38181b7035e1a943da8055069a12243d5401b803a09bc009801901aa05040a2814301ae1d6410a83c7028e1cec2ca804d08ea04dc29f841904d6006c3dc83f90496159438187050d4a1e3c1a68353035e1eac3da848900a9006e00c826b0026007413780d5028205140a180d70eb208540a3873b0b2a013423a813700360fdc3d5848509161ed402a824702020ada00dc26f0026006406a80d70282050c00d87a88053050c0a381410e760d341a987ab090a1ed200dc01904d6004c20c853f003a09bc06a8141028a050c06b8759042a0f1c0a3873b0b2a0abc09b82a100360d4432784390e0e086c2bf80c509e613dc05081fd0f49006600e8595002609bc0a38141026e050c24d83c7042a0064264802901a60fec3a1834b011a1064029801304de00a40698141107900a613780130936051c0a1873d01fe05040a1826f009a0064264834b011a004c3d3841b028e1cf426a801d093608541e3859508ea04dc01a80390fd600a414881af0f8a122424387e108a20142014c143026e126c0a3873d02821e9c20d80390fd609dc01b834d0052104c3f04039836e0d4c01b403584de0064264801307b20f5c2658ad4803300741378013093608541e38595009a051c09b81430032106c069873d00721fac0db8353006a1f14025803707f20fdc028848b0fc1012e0a1801304de006406981470e7a03fc24d4035802609bc00c80d30936017c026826f002600640698143028e1cf401c87eb06a606dc38b801d093608541e3847504b2050402580590226016c02e80c50fa21f8c2f680f90b7606c40468081096e125c01a86fc80bf050c0a380ff0e79012e0a381430e7a0d4c0db82048073004c137801901a6106c00e849b078e165402681370072012c21c821b028e050c39e849b042a0f1c07f80c68097004c137801901a6050c0a380c10e7900e60a183f907ee014424287e0806f012c21c830300fd00a60a381430e7a11d409b842f069a1f84244848500f201443c787050ac9006600e826f0026126c10a83c7009a051c0a081430e861e9c1fd8039102a00640148073069a0d4c41f884909120154129803704c100a60a08039102a0074009826f009a0a840148513044500a624d8141028e1d0c00c81430f4e0fec10a83c70b2a11d409b82a9087e07dc382843907c200a201cc141028e1d0c137804d0286112415980390aee06bc0d680551056122441f834d00e6017c25284c28073004c0a081430f4e0fec0a38743003a09bc24d8215078e165409b8039011a1064029883c80e709bc00981410286023403984190f4e0fec00e849b078e16540268475088a0abc09b82a9087e0a840a286a50e0618fc028856b099a13442e080a103fa0ed42ba4073855210fc29a856b0939014e00d8351024100e6009814102861e9c1fd81470e860074137849b042a0f1c2ca804d08ea04dc01c8053089e017c207884880bf0a8425e822280a705040a38743026e112415980531092130c289825080a70abc09b82b306a605f421c4039828209bc009849b003a013423a82a108560f7c1ee8417082a2104422803900a621240df8141028e1d0c10a849502320654368405388920acc25184c28073050420a8845085611d4150844f007212ec42484bd0a22163201cc14107c2050c3d383fb08ea0aa421f86c9046e00a631f80510a9615aa00ec01304de013423a8445055e051c0a081370286051400e80d307f603543a1876f109600a401c8533019a20f4227815b10920f142cb82630da2156c35282070832096c15540398052004c137801d01a6050406a884b07f6013423a814308920acc26a84c906960fbc04680510832127412b85670df61c1c01c828b0aee160422e8495098500e626a801d04de004c06a80d30282212c1f7805104ae0fec02684750ace1c040d886fb0e0e050c264834b011a127420c8029028e1d0c22282af00720a242bf84f30a62113c22e815b0976212201cc4d5003a09bc00980d501a6050442583ef00a2095c1fd804d08ea159c3818141028a1dbc0a381950e8500a6009826f003a034c0a080d5109605143b781470e86050c40a8019005213241a583ef011a127411289ca805309bc009801d01aa05140a080d30ede051c3a180190366212c0268445055e050c297815b0052020401b803900aa20fc24580510a0a142428384cd00be15d405d8a18805305040a38743028a1dbc00c82110bae17ac051883c803b004c137804d028e050c039837900a6007403e849b0e7a00a405280c186a21f7a052c14702861cf43df80190366029403f4029828e050c39e87bf003208440a087a7055e1114299844f08ea0164089805d0fc600a43f582630da2))))) (q (q (q (ReplayFast.packedGroup 6 0x33ca063c0a9089e06cc1ba80c7001e002461a839d03de095c1b08231045a1a1434688231a32169c31d80b1069a071c1068c170a061404416815f0b2206ac3108212818f06cc1ba80a905760924063810b1851031e0a680c6836702a461982bb001e0a6467741218d0a208c5968b0705ca0e3c05980b1022602fc0278b5c8177003c61340a9899a02ec0908377051606cc26380a883a3221435c41b3824202ec145837703661a1434688231a3218ec1558c2103d60d340e581c7046208b40e88009089e057c68881ab02e628f431040a999e20f9411a847101520b2407f86770bee18dc6a780df064e072a054c0a900fe07ac60f428b8516131c0fe8cf086ef003c15d8885067d07f623887ba817704840fe80ba85570f9423880008177131c65e81b30d1a18ec15581cb046a02ea155c1eb183507f6090800f05760aac26381fc846f053411b42ab801e0a2a0fecd09055631fa090c4cd199e0484263837703fa0dd464281eb110a01fa0fec235064207f4346863b039607ac1288b6886ef08d4682837506421a3431d81cb03d631f2090c121199107f611a83e703f90486090837503f3131c66540a987ce08d4190868d0c76072c05481f88243333c0a681208177320462680bb1a11046e15d811a86d315a42484357897a117a063c07d199900a61758028818b031c0624001800210d4164865481af35a406b80b286a716b4280434f85d605a4384434d827204f4055434b8b22164c2a241c388ca070c260434987320d82163cb8308de2dfa08fc6671aa2047c163830a868b0b1416c8300867f0f9402a433385760034001411788d2045a193c0a907410c5e660847119690a461f282bb086a0a4432a430d88e23432182c46f08e233e2181c3e5060d0bee2378ba885eb11bc64d42f388e22eba16ec4bd08c5096e15d825a856f11bc66a42b1843207ea155c2350449042e1ce83750216214a14cc39d03de053427880551ad218dc05980d711410a5e0f7839d0f29029e23680a6852b16c46a3429383da351a071c19701c507ce2268d5103e50a4616486fc851f0fc400941f38d720f940f9428d998611c466d428b86ea09260a68248850f0a1c6784289999e11b4664428788e2332a13cc78919cd09de1f2885501fd08960a68224840f05fc31b820684eb053400180550cf61f02139c375110d07ce1c781f305c109be1ba843484cb0f94643426384c611c42368bb484c72edc2378bbe80ef01dc29242598226096427842618992332a12dc00d1acd09666b480b2814f34ec36f80a684af0e7408588a084ab0fa41824253871e1e2a128c33d05c5093e0a586fc849708d461b416183d60582124c2bb00f9091e15d814b1aad08de0f587f08467066c033422f801a2cca114c085011d08960f583be84470cec048422196c60cf4637419f833e072a10ec46f0899026e05f809a842b003c61142118576355a103c0df0152072a102cd510dc107f608981f98a460d8a0fbcd51110d079615d86fc836f11ac0db41b980061a340dc41b7861a06da0dfc33102b6110a0ddc5970b2a11620dcc39b0d7106de1f286cf03670dd434441b1801e003459841af86ea0c2a0d6cb2d001a30920d3c39b06ea203408f41a5838200720b8c64d02e209e436941a3817634fc0a941a18b9e018a0cfc0df0bf218e20cac61b1a21062e0b3817d8ce6055a0bcc2bd1acd054e0b4815282b70af4001415383d6057a0a4c7230cf104de0f68708826b002458340a582de0292098c375184904b617682da80fb0f9403e412788d61e5a090c3e708da10d208fc39b05b904761e68099008a009208dc46f05e5037607a80dc82332dc42358b74822f15442a341159132042e6a48360802f0bb400b405f8a36017a081c1450286025a080c1570be2183a07fc3e5060903f615d81490d5e003c00140f9874e0b9207bc3a905c903560ea889881a702fc04e40cd859a079416e40c5904602c2060c3e51a6502ee0ea86b4814b055c26d845a81471964166404d88d60c34026409380821aba046c2fb00f902061f18471086901fe11a83e70f0901f6096836280f300241104073829a17ca02fc14d0341017616086d680b70aec2d14055829a05e2029c1491a710146235881e809b003c049404b829220ca020c2bd08ed00e60028040806f0af43bd4035879604c2014c88f0732203200ec3590111006e25e846080331b0c30b40138282050c150804d08ea09bc009801901aa035c00d808d006a0074214842b082e1eb401487b90496159438081b10446050c0a381410e76125425181190f6900a60a0814304de006c046854b055210fc0144035855210fc29a828d00530d2c2b5401d8282050c137801b011a0074009801901aa051406b8759078e051c39d8595009a11d409b82a1006a0a1c13387a1007200a43dc85650e061a941a983490f6a1eb425282750b1500a6026801d0b2a09bc009801901aa035c0a0814502861d641e38035050e006c04682670f4200e4025862d0516051c39d8475026e0acc15080290d3e06c401b87ab00a2015424387b502a60452028c03b031500de01484750282050c24280370f6900e60a08143055210fc1fc83f50f721ebc2a584e50ad500de15982a102a612da01ac141028609bc00d808d003a004c00c80d5028a035c3ac83c7028e1cec2ca804d08ea0a8401a86d3006e) (ReplayFast.packedGroup 6 0x63e0c783258556004a02bc0130556015c016818e80af28cc00589d08027015c21f844900260c9213ec467038d051e23481c680af298413e800f001a27340a3814300ad06060c0836884fb08f41d1827d0cba0dbc1d782bb04ba0c3c51c43af8cf20c3c53543a3828e050c02b89d087270e740fd43838c2608421bcc03f0b96085a081c10314050dde23586c4832b052c0ca4333820e0872193c38f03f50c0e15e82b902b90b6e19a846f06050ae668c822083f70b040fd42b39a9e0832158cd1f03710abe00781568207040c52d42a185320d7a0fdc29906c903660a587dc80af036402b41038282040c0a282af016a0a8405b83af03f50aae0a1814507060262154c00702ce0a9e1458156802f0dd400b42a38b7a0d8a081ca730286051404c810306de07340a08145016a02dc0f0838f0f290a66001868c81d70c4c07542958eea1b7c106423b85b6000c334418f855210fc150823a81b30acc154818f002700b4009843f09a20fc406c4013887e0fcc009428f85820afc55e423b84760a3a148c2bf15690a2e0a58610850b0ae433841db8572076a0a6c2b90299046e15c811a84fb0ae419940a78572029a12dc2b904b5024e15c809283cb0ae40f241f3857207ca040c2b9010109be15c829084cb0ae4137425985720962063c2b9018d06fe15c81be84bf0ae46924179857205e20adc2b902b5097615c8d5681830ae4060407d857201f2046c2b90119095e15c86fc84930ae41c9423f857210d20c9c2b90325017615c805c84630ae432a422d85721b72028c2b900a108a615c880a84430ae42d2421d8572168210bc2b90b51084e15c84f084230ae4357420d857234ea103c2b904f9077615c8d1c838f0ae422641b985721ab20a5c2b91acd000e15c8002823b0ae436d40eb857234da066c2ed00b70ae402d401380260aa415080cc81c30ae410840d985520a84009802d04750336016823e81730e141c38090815f0bac066409584fe02e4314408f81c204ca011c0af140203240f080d900460dbc04e8a59039a28c41b58a5f001e0472022c163004d008e0f0808f14b202bc50080c90372011431c81c70c36008c51f814b01d628c409e813903c20a6c13f818f0ed2053c0af4045812a29c40478045152106e60f08a59012a29c40478a91039a071c31c80459aa20d841c7839901c9008e0578a010192023c011804504fe03ae0fd8219004d011609e813b027201143ac4023827a04fc09c8735004609fc158408f898e0362042c08501d60774047414b8192025c09e813f02720a9c08780270382038439a40d9815e280406c836f0192027404c821704ba077a077c47d0d0d03665448a5901b203ba075c0eb045103be0578a0103c2296404a8a71019228fc0e386391aa20d841b1838f016e078452c81c70c6a173c09e813b027e04e4077873300d2278c031832b05c22994082c33114d103be0f08a59038e18dc0a582c101de04144e784f1001628c2077ca1d07ca29a2057c09514e2078416080ef015e20241a640af815e297c00689cf005a28740008a5881df052c51f40af815e299424188230d0a03b62dc830a815f04f409c8885015e208c34280e78b720d82072c2e514c9025652c8095146207542658a8881b30754518409583c2296404a813d027e04e40dc8a010192025c3b5873700d201140708030812b296409e813b0272078406c820701ca02543ac80ed01de13443ad875f152a097c29d876281cb078452c80d9040e134404c8a9504ba02642688105021204f409c80e701c203943b78773099614ec2b58776837304f409c81b8840f073409e8139019206e450040d994b228740e6813b027207840e386390bf2036411a84d11529076e1608d6683af169c68c8d1f073207b422b888e8373071c2ef80aa821f025c04e8411021d04de1cc8136836706cc5e78bcd07c62f2a0d9c1d707d20f9c62741af835e322c5ed83e9190506be0d783e707c62f620d7c26517b9069e1ce81b3016505fe122820b0c9105ce035862882d7032405b414d85de1b32090c35905c5047e35c86f901fd047601381630201036e0a58294818f0afc10e40bf8792047202ac2c100a902c605880c7038d02a60828096800302a40078c170152003c0068b2d18520f940f5800108e230dc0158b5d017e0dd42648c32817f044c1b186850d0e1a34411817f0c76112c06d81c7017e03d420540a9857605cc090811f02e6048415d80a9029a0a642d28ce11a32054c61a41218576048411a816b099a31d20b6c22105c505ae15d8121045a08c411a83e50152053411b807d0b4a11fc1ba8d19034e054c0c4816d02d6076c2fa8a350509069e2668ce2813703d404d417398ce02a46628c29057605a40c44161829a0582090c3e5029a0cfc2d4820709e100ee178816f0545008601d8020823f0a6463940d7817e03161b781cd013902a605480d7089e0314085c00f182d0316004800f073607ac08f861b0c7234440af81cb038e06ac116820b02e6188c30f85ef0bea076c0d781a70d0a0ba406240d78152053415d81b918ce034e0f5839b029a13c402a80d70449031e0e680d2815302a4063810b001e083410981ef073a0024007800d1852048435c4213801e30d2106ccbf073a07bc03f84c91899042e06380a905760a6408541b390461a141b2410b98e60aec11282350992)) (q (ReplayFast.packedGroup 6 0x5a408042ef97de2f842648bc717a20aec00782cd029618e2166cbed01aa2f7a148c4d117cd09f60b3812284330ffc16683b282070e6408141f786ea07540fb829080930124448420387320bbc101880e81130aec1c1808883830e740fa88a902fa186c30c8d510dbe09f445b417b81920bfa013c8911022009c0e0821902f5009e013808482470aec0914325857601ca191cd19081a057a06dc2bb01b50b3e16782e284470d5c11185190d790c6e15d846b0419028e0af82eb01450c4615d8656859f0e9c0a040778b2a07540e980768087073402142c18a9e12320e4c23503910aee160886b05750b361e482d281bb037404f42bf897e206a15dc2bf05763292160c2bf0582330a099c46b02650af61b38d2b10750656003819481630dbc058422f801e08ba159ccdb0aa2335a14eccb3072e2f8214cc167055d00d601a82e482df0e6435340a58d42182c178816f014a01e2145c4710421087e047861a840b11c407e40978dea08143ba408f857e052a034c3310341009e0648891004e0704034817b053a087c0478096832b0a2c3e54061857a01840598d690425018615e80410cd20b7c030819484fb136c280426d8a360e740f7835310a509ae0f6826a834f044c0d341f3995a0b0423781f284d70c8c409418b83da062a11dc2bf08d60842115c30904ed021e1f180868387070c22f418b800e062a0abc00702ad068615e823a829b0af40a640cd801203320bbc4710455034e15e80d282eb0afc19f4171857a09f209ec00f059904ee00e8a70809f013c53240a5800e0292046c2bf0119024e15e809281830afc060407d857e01f209cc2c1053102260c387ca810f0acc1b24025804a02441e68089010e0704013401783aa005a098c33b05c504be16081db04d904ae5b58b5b16ca2d4c0008b66821b0fb41bf836c80af0c2402b40f588aa05c2021c5c91a52010c16780f5087904162c8812e81df0ff41de869f0cfe180a072cc2b026230ca041c59104d6020c0bf40b582d205f2056c2c1040d02ae15e81c68153199c063408b86fa0242031c3b505c90116022804f01c90116031804514bd018e03182bb009e299400e8a71075a022c5004099809e0b8c532404f808a297c0278063801e28c2027c09900c6013c4f1406380c600ac4e7409994d2018c4e783310056278a045c38f027a04e40564085819202d2031c04514be003415e813b027e0c44534404f857a04fc09c81a0808b00744358a70803b0074022801d009e299401789e3020a04fc09c80630ba20b7a035c4710219007600e8a5f027a04fc51f8a3100d627040038167003e171c306836b1512055c0ea8a5880d7013c532839b14020e3c1924045943a0114534404f803a005452f4045827604e41f280ef0d71008e23883310219007651f801d13820024160813d027e28c40b38333003d00760558a01019200741b7809d039a28c40078023008a0aba011c2c1051500760558a0100460ffc1c783610d0634a451880ab1402008c1ff838f003a299433c84d700ba0be4534401d804602ac50083ff015202ac50083b1152228c4011813d019202d40358a79003a28fc0b4877d03da296200ec023019202d400e8129004a013c0e0809902f5007601180c9016a032401281c105c6022c016801c80d703241718025004e01ac045817502ee00740958084815328c40558a0100462a241ba8325071e0ea41d883610d06182c06480b5004a009c18d816302ea0b8c157806b01160734054801c864b008c1ff431b952229e4161835b027a04ec544852d06ea146c3cc876108220e32055c0ab146102b61108823015902ae00782c1027a04e451f8221104602aa188c30f06f102ae05581eb14b10c2e1cc866505be135c26d877e859307bc08987750166179437142b1859208fa0dbccbb196a32dc5f18cbd036e328a155c441068108066978200834f07bc0d341a18342088205ec111071e02f2152c2c104410a8e1d582e4816335a431b80b085330a641b0411788d2083437b8116802b0b9400a82e2853f0c441694283862a0a0a0c6c33508de0c3c0c6429b819202540b542918c220aba147c16903da19cc157427f88e233c213cc169055d097622f8463044e2064172423d801a0972115c3e30461088e25e84aa84130af4158888e83bf1024106418f97622e3c0ea8bc082e70b8c19c8090828b0b4418d801305a5050e16a8cb082670afc12b412182ce001c1814095812a04ca087ccc7061e32aa05bc129016d0056168835500290266152821f021d022e035835902e604cc14d829d053e09fc045809907fd04361f1819281731e2413c846b199d01460288c5481330d64045808901320d641a04099819202e4086809701320e240ef40b981920ea404881210049004e00980b8810b004c04241418026088a00ac01300290246009809080e311c41f18070820716e402e40f388de015e1f282308027015c0098103028605141558099051e0dbc001868d01e60c2c14840f384120b8c0c7805700260aac147814b0c7205140a18097039a050411e83d501e608ac0e48a9a8413015c0c7801305560a3c001868d028a050c04c836f089208241c7836885430cc40c6429180260aac539423d80ae08f44428291000608f4442868d0026050c0a282ab05462ae211ec325051e08f41b78a7300ae0a821b4c36114e5) (q (ReplayFast.packedGroup 6 0x1861cd8060828706ec3244049993e22a45ce403189a200c40248b7282330e640a886b8809300c40a180bf00162dc40248b2481cf13345bc404985a20b4c074830906de012205fc00f16dd024600a84cd0401017602e82308093046413b4031828600c40078ca71986002c5a084c901d21334669831b0c6e0ba2009c2e5017e0244009831e8063050c0df80e707ca089c1988d5f0482001c067804900620cb2024c4cd175900c6024803081cf050c0df82411926050c1b0839902a2039a024c04905a10906003800f03a20cc41f282411aba0e3c0678b0f05362e7a113c331048108061f2800b05a20b4c184836f04ee0d8c2358151169e03a468341518d1a18ec3428d191166054444c41bf837e050c100801509921334007822707ca0b941c78365195e32c4199868c844f003c6474201801e328c26484cd0b720f941b18d4906d906fe0df814283a3003c65241bf801e057665a80151949050e266814282b708040e340e385ae0b741ab8163044e14bc071815c8287050c0ad417999a232541b98cd881c70aac071415b841a18dc19d414383a2050c2668b7107ca0a9c5bc414383a2056c33d866902f20cc40b7806907ca06fc180808d058a0dbc18484cd028502f60f080bc82f314d409d8c9302f20d862668ccc82f305e437086390c360e6415383dd06c106fe1f281be870b04cc669437f8992335a0e8c1d106f31324266837883a308346a7837f03a200541068d4f194a0e0e264827319950dfe0ed8639099213341b6437d899a076c31c84c906f909860ea826086fb324c66680d519950de60a5863905d108ae1b7822a86e705a4459436d992232f406a8cbe86d311bc08a40438086084a1b3c4c9099a0ba21b0c1ed052622cc69e88990a06059404143598a32145a17bc2f70cda181a1aac32502a2048a185c1ed061500165968005160d0d0626480e486771324174432d899a2c6a06ec36f06ba0372191c1ed01b103362648b468043002c10b85c702ce0bb40ca802101990bf66a882fc860f11cc2da42ff899a32c217ec5b906910be665880d5195d0bbe0058b2485d3325466c80d519ad08862648cde8087010c11042df8c3622ca166c1d500e505660ac81f0857b003c0058b3a8577066c25042b984be04b2154c1ef03cd0a9e1cc81fa852f232405541a185d6003c07e81a105f2016a14ac1d504e10a4637f81b884e307bc06c405d8612017416a425f9a3e06e2108c3070cea0842026c27117ca013412f84cd035e2fc212fc25f17c1055e0b38156850b11c408a425f84e2097c0268be5098e0a12145c1d506ea1b9a142c35917e20f8c1b0411d85fa047213acd2903e109c602684cf17cd097e5f083410521065615d819484b30aec153405f8576017a12bc2bb0529045e15d8116847b0aec11e41df8576077a06cc2bb01b1051e15d8146849f0aec14241618576058211bc2bb046d029e15d80a6844b0aec112424d85760962114c2bb049d088615d825e83130aec0c4421d857608a2025c2bb0095085e15d822084270aec10e42118576085a106c2bb0425082615d8210840f0aec10641f18576081a0eec2bb03b9071e15d81c683730aec0dc414b8576052a001c2bb0005079e15d875483b30aec6a141158576095a026cbd1009a2fba02ec36f047d013602e804d022a0dac1ad84d2835f07c41694115809a01745e382bb17ca0dac4358c0d18162fdc23882fe80bb2fbc5e3805d09922fa40b48bed04d62f7a02ec05d17dd01ce15d82a880bb01345e38be5035e01cc00a84c905a60dbc02e811508d60c6c31b80d502062fd208acc0517f60e6408a405d980e30441cc846b00b901ce264801500e60b4c074836f03b207b40f3826b03aa058c3ca829710220e645c441e7980e2ca41cc800b02710766168830905a600545fa8399057a2ff41c280a585ba219c1ab4073857602945818afd01aa07b40ea863500e634642d3846f06a902960b380a504d60762052cbff15f602945ef41d985762ffc5818167000e0ae445941af90d62f9a052c1d50315021e2d3833a809b2f845f782ef059a0d6c5f28bc7001e01345ee81af08e2021c5eb8bd3057609d2026c2bb178e0bbc1668be503b201340f3847107c602b414580870c1616dc601827902d207344548b89014a08fc0bd8afe83e30dbc04041e7981e30240b482eb026e3002026c2bb17ca013423883e30516083431d8d4f010e2fd40f6823f113203c413e836f039a0e7457f809d01922e22043c2bb08e2021a026cbe518120d6415d8399145a28ac22781b90412347c2d382e905ce0b7c41d832b065a30541118c13009a0dd41b982710d4a1464377832303ce14a20ecc2bb05de0b345f281f117e10296305816703b222cc0528bf883e311c41068d4f06cd076615d816704fa0a643e588b30cae079c0f8824d03b206a45128a2308610d9e172838f01e10d861328bec810f0e6404342cd859a2fba1aac3611601065e0b182dc8037065c00d42cd85de0b345e840538576014a166cbe506aa0d6415d82110c760b345e343619a22057c0c8c19702c6006e0c8801b0ae2146427f435988e22fc21aac4cb17cd0bc6178805a86832f1c5f284c906810d4e00783388683003c5f6833f86ea0ce219dc8cd06450b3e16782e48673079404680e0822b075408a43338c76035217fc1d503da01ca080c1ed03aa) (ReplayFast.packedGroup 6 0x1340ba838f025e11bc65c878b19b90086092804100422cec015803a80830104010803b00560ce41ba80cc808301cc010c049008e00841528d1902a608dc0ea82208043032c0248043042e00840d081d705fd008602180cb008e00ec5d38ca9008200840268085162d010e065804901e601d40718b0f059a010a071c169061e0bc458884c903ee2c6203ac03b00ea328c07182511959038e1b480ca80eb00ec065830f01c6094403a824681c7032c02380e3004e2ea2071c30f01c503ce01d8047197232a418780e304a23372071c03b01e6034a065c04901c605a40c480e30092032c073cb13194a0bc4166819506120c5408781811995032e5d18047004d012601d8109009102860158b42809304a406581690142052c30d84cd0091032e0738c93007600ac59c800b01a60f94065413b87320a5a020c00f07ca0102094c047192d019e0078b9e8083019c02081fa81cf011c01d81290016001c01580e7004e2bda094cc91192600ec017804d03b60f9406381fb04a6326a071c0471989034e017804c81231bac0ce40858296186c0948811112a021203ac37500e9011e01d802f0122011c01d80d310d600ec071809081a7002c04fc02b16810246048886b008e0de2048c4d1008e329c0238cc3070a3254048808d03aa0dfa048c2b701f902360cb8258808f013401d809f008e002c069813b01220464266808c8277011c092c03b01c700ac15e40d3808e01f6005807381c600ea023c04d008e0df42dc807c808f027c026837d008e034c03e817503b60e3c31c8041099232bc0ea881300e6078458783ff173d0106020865d0cf619a41f28093068a0b2a023c37d013e013401d81250992011c1288ca2808f0f94023878b071e05d2023c35b197a06dc0ea8375056a12f4023813386120b02092c4c9024a07cc651412587ca049423782650f7632f2092cce900560ad41878b4482430b4c11582d0813f00ec04f8109801603be0158b3881cf00ac59340e380562cfa04fc04d0076027c64940d186ea01f204fc3e5013e3244065c2a70375027e171825106560bd4108408d80562d22033c24300820234108868d0cba0d7c16c813c807700c4026802d00ce0bbc01d4079967a2d0c5a4836b01a22d1c0d18b2680d32d0c1b5816904d62d1a033c03b00f200c4026806900ce027c005802d10d62d0204fc02d013e0cc4065800b01c313345a440cb8732230c33380ca813f002c59f406980ce00ec0058031009a00540168b3c80cf00ec018804d00c300b415e403b807601e40188b7101ce14d4030406582960b7a030c1ed02960c8c30d863903a622cc6888d3d02ca0454133823908de06743188644807701e4018803b00c2019c07080e280c300ec04f8079006201840328069066213345d68ce1004e053458d4069806201e404f836100cb0e640a580ca807700c403c803b013e019403480e389a2133466c406989e6019c047863909a20cea033c4d11985019622782c301de01841b0833100d2023c1248041042e186c1c883950476173c032819b099a33ac67284c901c501960908d1100ce01940f4812506a20bda077c39905fa032e0f685350c3618e437088b31a22226469e850302ca06640e985910472011406540e1811e186c31c853503da0c8c4598d3d1a22074c0b28169033208e40228a7d019735bc0bf409f8076027c03c8031011e186c31c80cb002a133465f40cb8a6a07b419188b301aa34f468881d302ca066411c80451ade1324546817e813f00ec161815c8077027c01d8b6f019613445b940cb86720dd42648b76813f00ec5b8409d805a013201dc031009a00b401d403f85c622440d28810807700c401d8b3b167e00fc2688b40807f273c4e9853506b600fc59e824900d204cc19c839505ce03bc09d403f80061a342648273168d00ee018807902de00fc01d8ca902d209640ea8043899232ba01dc14b0c36000c32e804d0a6a0c3c33080e109a204ec01d8cd102f232dc0a980d1174900ee18780e10426041c0a5861106ea01d4021818500760882021c30f01c20dbc0218027029e0abc0e6809f013a08b408480cb02e6062417d414f82d2053c11b8ba680eb132465e403f80f2052c31c803f00e9026e408889507fd01d626484cd05f100fe018807902de084c2e48107029618e4001865d0cf614d4187818d0cc203841b784d10276060c0b3807500e6007c01f81cd013504ee09d83bd000619ec198824905ce0c0420a835d07ea0fac53a869283070c3c07084d103062c541ba818589922c620c1c031009a0c3c268807900860d9c070836f06ea060c11b814f0311060e0c18259039a027c04e81090192032c5d081731751060e0b1814f10220c8c5d683c3175505be65284d11986060c0b78b1283070984039416f8a6a05bc65a809303062e8c030c1eb00c1060e0a58611030605540b18810830729a4536814b0c36061c0c181851022058c12c8303076e073c0cc830682df000c346838280f300c40268079005a002c59c407980f2134464a4079899a05bc64b8169193e132464e81c1173a01e46488203037d01e664f8c9d00f20054647407986ea01e40dfc027161906ee2668c9e82df05bc6498133193105be64981bb09a206fc64a84cd16da132464f816f0cd216dc07141bf899a324c0dd8c91099212f412e41bb85ea04520a8c25f02dd)))) (q (q (ReplayFast.packedGroup 6 0x2e345de80d51731014602f80cf00a200c40078b95191204ac0668c7680bf017c0938c45006231ea01ec4c900f2024401e8099842a2e741f280d1072633ea01ec00107ca2e2c0088bab06ea07545cb803d1735024603c84c90036325400d8ba50036024461540838356020a048c01b001e0044644829519ad01e62648c8f00da2e7c1f28079012231246218b5f073a0b22048cca904da32c203ccb7d034e3402036c01b194d01a61ba81d50079019e00d8c2a80bf31e40088c40801b003c0068b2a80372204151801a80b3032c6524047830e305a00dc047193e011c5ce801b04a2011c64d804700b207d42688069194101666308047808e094400d404780be01646668ceb08de011c65880fd1869017e02f807903da006c07c81ff175203642c38baf0ae6019c08680a680cf2ebc0338b8680bf01e40ff810b03da13442c3806d012233246678be50ae6017a048c4d1011a132c084804c80f301e463940478702011a03cc0911725011e00d80f902620b8c03c82d5008e0b3a048c1ef03fe31bc2688c750ae6161c0858c7517a2019e036805f846a248202cc059173a016400d80bf0f160e3c6308c97193e324c0fa84d10116095c2658c9c80b3042c00d80bf0f160e3c26884cb00be01645d18bab175a2e9c17981ed04ad016605f801b0f160e3c26884cb00be0cf40f5805917de33cc666823500cd016604c838f092a016404880c70143028466240c781320e3c24a805901220a1c0d180b381c630a202fcc6718e22e4c6358c7301c2017a048c1eb03b20a4409181c7064a06e42ca85e31a3202cc68882690356024205fc86b017e326c05f801b191e324c063825b01dd02fe05f8ba9021602fc5d68b9303da2e1c5d1846f03ce08d45d780d980222e2a05fc0bf18de006c0178113002230c205fc10b09a203646398bef19e611b405f40d989a204a406c8ccf021e2f92094c46f0036049608a802b00f9046601d8c62817f07ac05f411399922fac6768ceb011a043a023c31d008d04361c782e1021a0502085c02f003504260f782a9064a092c11a81d519e1036624a846f0511006e435801b1926006c5b880d9003622045d140d9803630a4084801b022607ac085811901b1042e016810a823307542658cca8213006c614804d0232006c151823503a2052c08484988233006c08c82a3021222141264119801e134467f41138036319a087c2350551042e0d88b4d001630fa084c1ef1999018609a80608037134400d41059832002c59b401b8546006a080cc4b000e2c8205fc23503cd019e23881e68037220400d4061961e001c6124035902e018200dc015006a2d7401a80bf003500d600d803500cd03d60f6835480cf2e2c00a806680c3220c60c403590d6006c01a8101191e30940f58cb300c203d2080c0350036003c611800f01c630d403e802d009a092c0ec40f5809a044c11a80f4806b006c01a821519ea30e4238800b169600b4026829d02260fa422381dc806b04042658cb1003600d4016807c806b07bc026806d0c520a7408988a1106e18d414080351046213c42584f501650406085801a81eb0fa40cf40e7866a08ca048c2450416024206dc0111845006e268801a819711c4659408d88de11c4676404388e233ca00dc4cb0546006c02180cb1102039c04680db01e9032e00d80cb008622040808285187904060808169022a11c45d98cfd043e22a2080c28519ed032e00d88810195038e2388c368197010c071808d811a032c2388b81170a068c5b040e3892a038c08a8471178a2e445dc81011785038e0f58237044a023c10b82450c361b84411834d022a06240b08471041606ac0cc80e318b2317c62e851b0eea13fc1cf810481c7054c0ea8d0a8037133c440801b01c603d6131811481c7006c07180e7860a0452071c01b0086036c0718471058d038e065804281b707ac06d82371862075418681148037039c00d8b9c811b2d5c5aa8b5116b207b40ea84710649006e07180e7008602340f6801b08e22e445e180f383aa065c0be401b841206e409185b70b4e058c00d8d10811b2e3c0c7808c81cf038c0738043022a11c467e808f0c361b840fa882d032222a2073c0e701c5032e0f580ca81cf010c0cb818881c702e408a40a7975e029c5d440e188e231d2066c1ef0499032e1928b7703aa2d72050c47119c5022e2388ca0810b06d407a407d857a06b203cc37b011501d6238825480e70c3c11e4069910a029a023c25d03862164156852e808722041518c61172631cc60b81ef01b207542658c7080830044614403b80223092010cc2b00230074008803b0016003c4358048803b0044005801d013e00ea008c4d1008201a40398ba3008e00440138b1280230044010803b00e600ac59f80e7059a010a039c02100760164022807480d305a40c4802189a20082024c02b1675010600e804719a1008664a801d80760074005804900420104015802f009a0464070404180fa0076024837d008200ec02c801d00e901061be8021008e00ec017804d07ca0a9c2668ce080430084024804700760104005802b00d201e2020c01d00e60104024803b00b201d60b482590296073c0e986110c361aec063815500de057c0d481e9033a18bc0a1407380920084020816904b20754021c36b19950106023803b0082002c05040418076011c0248cc5005e) (q (ReplayFast.packedGroup 6 0x11c4137400197a22e4c0008c6280bb0084612404987320d2426b86850656169c1114041897a01ea01ac275050500960248b6e804321ac02e8025006a0044002802f178e0104010805f014e01dc03c812080bf00d40128011004200140178bc70082025c0904035806a00940088c2680bb036c012403580ba00bc0128011178e017c0a2801118560264090803480bf1334012405d804a0044002405780ea1b040e4402590d6051402e802506d60b4c1b780b9002a07c4351805719a632541598cd703aa138a02bc2071a9e08242db82d306de02b4026802f00ae223404d4025817200940318ce6804b02e400a805d004a32dc6618b1502b6022404f8b72804b0dac05c81f10c1602dc012805f012a01a401580aa812b33c41668b1c80bf324c65083e30056017a012c1f10c1602540128b130162332a012c103040e1bdc0f886a302b62dec57c8b7716f20f8c012827c812b02545b640b7997a2c4464880b183aa055a056c6890642333a055cb13198e022459f4057838e02ac69780ad00ae2e8c1688309035e0a845bd40ad998206bc65a40ab996e330c0ad8b7280271b540094077853e05ca031ccd300d2331a02ec0b3000a00bc0d98c2b00ba30a2012c1e1028e35442a88469022e0d942a181c5071e15c4012405780ae081a02fc0eb1671015e6a780ec807b00bc00240378036018a010c01b0079003600681048013083c03b400596ba02ac60b8021184e00242648c29016600dc0028bc700be002401b8005178e02cc02b8328800b000c0168004806f02cc08a40098042309c6148015006e30940728003160e002419c405f80be3092053c31d070e0b52010c0371856008461484c90159008605380370042305c61180a718520cc42668c33061630d2053c037014d02b6198806b186d02ae615803790d6006c61384d1099e02cc60b8c23184a30d40f6812302c630a4055866706620ae401b8811160d02a61798ba28087010c666403f807e2c4a053cc29186e008c6154099812e30a201bcb8b006e30d204bc46b185d02560ad8c92812307e4666408b83aa072203fc5f70c6e353c11a83e70742072c05e80de80e3140c2d381b880db0cbc1bb406987c60172033c6770bee0372031cc95003a330a028c08b1925012e0468288807b0074627402180423072012c35909bd0066618803d09a230dc01e8c23004a2d7460b8019099e30d2012c03d099e30a41978c23186e30d40de80d280330a4c00c8024807b30c4615804b007a2e2c1cd80631851012e6158c2908de012c01e8c25182e0144031838f01920ffc0b580b703c204445ae8d471ae2039a031c11b184901461378bc6809730c401e8c25160e30a419780a9025900f6618886b185630a4237803d02b62d7201ecc2908de0cbc017804d07ca064a01ac10318a1009619b82ba803f005401a8011003a0b5c01e804b004a33cc007833906e2059c23883e3015a09f40e382070622041c30581e903d6078c6a886f705321f2c07881d3038a06a40ef834b083e0e9434b821b0f1e030c09f801e804b003c0088025050a2c8a025c00f0096059c032404b8022009407e803f88e22c7201ec035002200fc6818471004a00f408a403f806a00940f68011019609f4587403d8022001c0808b1f08e2009a01ac025006a03840e3803b80962c2201acc63004a00d400e803189920cfc638401d803630ac00d8c69004a2c540038167059a085c66b8d191166131c66c40038006324c00a800300620074026803b007a323c187817718460044650403b805a2ce2018cc61000700540128c29004a00745f2803100a200b4007802f00061a3401d8ccd04e607e201dc03b007e2e8a028c025194900ee0f7839d041a02c409c402781ea0452012c01500ce00ec028802d00fa018c04680b9004e028417283570a0e0092013c0e3089e05a40c4802705e5019e00e804c8077014401d8011003a2f1c016801b0042004403e84c901ca0ce2031c02d038e01f4047403b80c600ec01680cb00fa045201dc03b00a1018e00e8be0804b00bc00d82e5007e018c220802480a3318c033806d005a014459a84cd00d231d2033cc6300da0144016802f18e62cd4187803f182e019c5c9406d803a2f42034c30f110a01c2033c00f073a07bc138814901ae0872012c3cd0876009200ec015003a324c0488067003a01a40368ca500220a240088001019e2e8c667823507ce0a2c66584c7199a07b403f838f02d603243c5809480d301a4048c01d185101b600e8c6680d303f400e8ca480cf0074018c01b1985007600a803104a2019c034801b04de11bc0468c31003a31ba034c1f300cf00c400d8ca700ce0a340108c6880cf006c015822f0229017e1f28231056208a201ec01b192900c6018803d00be07f401e8031186e017c00783e5064e0b9202fc067040a006c66d403d806201b406587ba8063133401e806901ee0b94171838f0656017c3dd812708de132404880a518da00c4617409185c60b941a1809118b600c4646409189920afa034c03d00be01a408c84c9012230ec10a80d08123033c61a8c17186630b40f68097071e0a6a034c05f002204641f284c918c231cc635806918e101e62378c3080bf006c615801100a3006c634403d803600f4172838f05c60cac031844106860f2c1ab805f0992014435c812701321a34000863b1776) (ReplayFast.packedGroup 5 0xc13b405d800603fa02cc0030181014e001805280ab000c11f40518006081a027c00303b9012e00184808087000c0ec404180060822013c003004d00fe00180fc8063000c137401d8006071a00cc00302b1005e0018114800f018c63240038006006401f804b000e00c40278059003a059c020828d002e0c5c0fb80650121005e0018167003a01641768137002e0242020c003099e010c0c581d509960a1a018c0030032012c003803f0012318c6338041001200c201fc019007e012e0598009182d00fe00c803f0012000c00384cd18ce007c6398c6500aa01062688c68807f0b0c03b804e80330144611801118c1000e02080030022308c02080030013004400c8c28800701040308003003600fc0598317001e002405080510096133c021404b85d602cc0b480fb0152003c14781ed039a05ec0514009816602e402584cb099e0a1c021808900a1000e1468061008a010401f800900060c5a004c0690166003c004838f073602a406483ff03c20174050806f02c6093a037c04b05ba02e202ec00f02d202d406280a2801302cc007805d014205a417580af069e13f41b8865f0cd2182c35085b700a209e445d845b00de07a40d4800880bb02cc05c804b097a01c41ba805d00a101c602580b9097a010c03d828680d301a466780b3073201440f6834f0142021c31a86851a7a15041b24069803a0142030c0770081017613d8133029101260078004808301045848c6700ba31a4070804918c600dc1a98c1680bb319c26880e0809301244358c68809300546328049009f03846334049899231c4633846b18da13346398c6107320124635804f16c6092400280e900e9013e639839918ce0b5c02786b9005e2f42027cc7306b61a142d3806880930b4c1ab83cf01490106637846f18cd00de1ba84c918e100a6002801d0042049200cc01d005200442688c2b00320b5c02784950a6a01241038637037234640f6813b0732076445988991a220f6c0418070805314d40318011006d0076238801d002200a40318037806e13240018c3300423094030833e805300a400e801109a230aa014c029003a004402e4029803a01041ad801105860d040148049899a30d2014c019009200a461640418022025a00ec0b908e201e467180770166003c00e8cc1011a0254146833f19e20154020804280ab0e6408e8054812b0234238807919c601dc059800f099e132c679827f011307b4079407980ee02cc00e84710342330200ec01d08e2008461b801f000601e402c84c7067e09fa03cc011001e001c0108b2080ef008402c407580162cd2034c77503c207bc10c8b9280c7309c0088cc080bf))) (q (ReplayFast.packedGroup 4 0x318c01b8054801b001c6344003800e000c634801d1a5e319c0068c75002600ac0178b3517a20c4c02e4013800e319c0058c6916c601bc2668c72801b001c001800b18d20f8c01180eb006a2d8a001c003002a2cd2001c00318c6001c634801d1a5e0034637801b00562d8c16d8c66801b004c01d4003800e319c0018b3518d200c400d400385860034023806d0006002c18a801d009e010400c805b0b9a1acc309804b02aa082c042803902d9000e18a8003009e010400c805b0d66184c025815504160212005cc27003e2cf40058016803f3194010801f00560012013c02100f9007e01f8ca2800f001c00f8027007a21ac0148c8e804f00f4435803f004d00f6435803c806b00ac59a4029801e0192013c027099e32c2006c00d0091006e0168bd0800f21ac00d8ca3196a001c05d8284803f007c60b400d8056003200fcc290052308a004c01f00220024611401f805a007c01a803d807e318a01ac01f001a018c60c401f899a00d40108c67007a01c400f8c6480e300846304035804200d4633406d802a31940b88d2f00da319a01ac02f0069005660b8071002a318a038cc67003631a4630801f00e60dd42638c70806b01c45b14003800600d203ac003024101c6001815a80df000c0a840698006047a032c0030125018e00181e480c3) (q (ReplayFast.packedGroup 3 0x1c0008c2a8007000c0008c24800700040108c16800300040018027002d000e0008021000600fc0168be100020044020863b1966323c04584c7195d000e0038003003a329c007808f1985000e0008011000632cc007801d011e333a001c003000200246668c93008608d404e400980be0272001c03300a2353c0128ca5004603c403587bd001500060018001001a290c022800918ea319c0288d4f010205dc03580f107fa10741a383b90ca219f418c80168003001c6348013000231845e8823500a631c41c582d50612319c02b805d00c201a40e68066800331845e88013000201fc028401398ea319c026807507ca) (ReplayFast.packedGroup 0 0x70006000460b8005005e00ac6148bc7004e2cb41878058800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21835 : (runProg 6 (evenMask 217) (s21835,get4 s21835 0) p21835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h66 h67 h73 h74 h82 h83 h85 h89 h100 h101 h111 h114 h115 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have good : Claims4 f s21835 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5178,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z6245 u21 21) u85 85),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2361 48),(R Z7443 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3455⟩,⟨⟨Z379,Z5336,Z379,Z379⟩,⟨(R u96 Z1605 96),(R (R Z6474 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2757 u50 50),(R Z7604 u83 83),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3677⟩,⟨⟨Z695,Z5581,Z695,Z695⟩,⟨(R Z1893 u5 5),Z6789,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7766,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3877⟩,⟨⟨Z1095,Z5808,Z1095,Z1095⟩,⟨Z2170,Z7162,Z2170,Z2170⟩,Z3235,Z4965⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5211,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1451 96),(R (R Z6304 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2408 48),(R (R Z7500 u82 82) u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3510⟩,⟨⟨Z512,Z5427,Z512,Z512⟩,⟨(R u96 Z1646 96),(R Z6512 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2813 u51 51),(R (R (R Z7642 u21 21) u85 85) u89 89),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3760⟩,⟨⟨Z742,Z5662,Z742,Z742⟩,⟨Z1969,Z6847,Z1969,Z1969⟩,Z3068,Z4411⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5865,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2209,(R (R Z7334 u21 21) u85 85),Z2209,Z2209⟩,Z3317,Z5059⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5260,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R (R Z6402 u21 21) u83 83) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2481 112),(R Z7524 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3572⟩,⟨⟨(R Z586 u10 10),Z5506,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6606 u101 101),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2890,(R (R Z7659 u21 21) u85 85),Z2890,Z2890⟩,Z3813⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5711 u100 100),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z2025 u101 101) u111 111),(R (R Z6975 u21 21) u85 85),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,Z3125,Z4767⟩,⟨⟨(R u96 Z1244 96),(R (R Z5981 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2255 48),Z7395,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3339,(R Z5078 u100 100)⟩⟩,⟨⟨⟨Z320,Z5281,Z320,Z320⟩,⟨(R u96 Z1561 96),(R (R Z6454 u21 21) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3644⟩,⟨⟨(R u69 Z646 69),(R Z5545 u100 100),(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),Z6672,(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7676 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3856⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5748,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z7094 u82 82),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3180,Z4918⟩,⟨⟨Z1360,Z6100,Z1360,Z1360⟩,⟨Z2311,(R (R Z7424 u21 21) u85 85),Z2311,Z2311⟩,Z3427,Z5139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5186,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1420 32),Z6268,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2377 112),Z7460,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3465⟩,⟨⟨Z403,Z5368,Z403,Z403⟩,⟨(R u32 Z1628 32),(R (R Z6481 u21 21) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2776,(R Z7616 u83 83),Z2776,Z2776⟩,Z3703⟩,⟨⟨(R u74 Z704 74),Z5585,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1924,(R (R (R Z6806 u21 21) u83 83) u85 85),Z1924,Z1924⟩,⟨(R u121 Z3029 121),Z7795,(R u121 Z3029 121),(R u121 Z3029 121)⟩,Z3881⟩,⟨⟨(R Z1116 u21 21),Z5816,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u74 Z2181 74),Z7298,(R u74 Z2181 74),(R u74 Z2181 74)⟩,(R Z3260 u111 111),Z5001⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z5221,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R u96 Z1458 96),(R Z6320 u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2456 48),(R (R (R (R Z7504 u21 21) u82 82) u85 85) u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3530⟩,⟨⟨Z531,Z5453,Z531,Z531⟩,⟨(R u96 Z1650 96),(R Z6532 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2833,(R (R Z7646 u21 21) u85 85),Z2833,Z2833⟩,Z3764⟩,⟨⟨Z761,(R Z5669 u100 100),Z761,Z761⟩,⟨Z1976,Z6943,Z1976,Z1976⟩,Z3078,Z4693⟩,⟨⟨(R u32 Z1203 32),Z5870,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2224,(R (R Z7339 u21 21) u85 85),Z2224,Z2224⟩,Z3321,(R Z5063 u100 100)⟩⟩,⟨⟨⟨(R u69 Z277 69),Z5264,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R u32 Z1522 32),(R (R Z6420 u83 83) u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2485 112),(R Z7529 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3614⟩,⟨⟨(R u74 Z593 74),Z5524,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1730,(R Z6624 u101 101),Z1730,Z1730⟩,⟨(R u121 (R u113 Z2924 113) 121),(R (R (R Z7663 u21 21) u85 85) u101 101),(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩,Z3827⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5721,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u48 Z2039 48),(R (R Z6980 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3131 u57 57),Z4812⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z6022,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2269 112),(R Z7401 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3372,Z5097⟩⟩,⟨⟨⟨(R u69 Z328 69),Z5290,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u32 Z1575 32),(R (R (R Z6461 u21 21) u85 85) u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u49 Z2686 49),(R (R (R Z7571 u21 21) u83 83) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3651⟩,⟨⟨(R u69 Z653 69),(R Z5549 u100 100),(R u69 Z653 69),(R u69 Z653 69)⟩,⟨Z1820,Z6688,Z1820,Z1820⟩,⟨Z2984,(R (R Z7682 u21 21) u85 85),Z2984,Z2984⟩,Z3860⟩,⟨⟨Z993,(R Z5757 u100 100),Z993,Z993⟩,⟨(R u121 Z2112 121),(R (R Z7099 u83 83) u101 101),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3189,Z4922⟩,⟨⟨Z1371,(R Z6140 u101 101),Z1371,Z1371⟩,⟨Z2315,(R (R Z7428 u21 21) u85 85),Z2315,Z2315⟩,Z3433,Z5143⟩⟩⟩,⟨⟨⟨⟨Z141,Z5195,Z141,Z141⟩,⟨(R u32 Z1430 32),Z6278,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2387 112),Z7480,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3495⟩,⟨⟨(R u74 Z498 74),(R Z5375 u100 100),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1633 32),(R (R Z6485 u21 21) u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R (R Z7634 u21 21) u85 85) u89 89),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3710⟩,⟨⟨Z724,(R Z5610 u100 100),Z724,Z724⟩,⟨Z1932,(R (R Z6820 u21 21) u85 85),Z1932,Z1932⟩,(R u121 Z3037 121),Z3885⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5833,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2191,(R Z7319 u82 82),Z2191,Z2191⟩,(R u48 (R u32 Z3274 32) 48),(R Z5016 u100 100)⟩⟩,⟨⟨⟨(R (R (R u69 Z244 69) u85 85) u101 101),Z5236,(R (R (R u69 Z244 69) u85 85) u101 101),(R (R (R u69 Z244 69) u85 85) u101 101)⟩,⟨Z1478,(R (R (R Z6353 u21 21) u82 82) u85 85),Z1478,Z1478⟩,⟨(R u48 Z2463 48),(R (R (R Z7508 u21 21) u82 82) u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3540⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z5472 u100 100),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1654 96),Z6564,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2838 u115 115),(R (R Z7650 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3771⟩,⟨⟨(R Z773 u111 111),Z5692,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1990,(R (R Z6951 u82 82) u101 101),Z1990,Z1990⟩,Z3103,Z4721⟩,⟨⟨(R u32 Z1216 32),Z5883,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2235,(R Z7351 u89 89),Z2235,Z2235⟩,Z3325,Z5067⟩⟩,⟨⟨⟨Z288,(R Z5268 u100 100),Z288,Z288⟩,⟨(R u32 Z1532 32),(R Z6440 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2645,(R (R Z7544 u82 82) u101 101),Z2645,Z2645⟩,Z3618⟩,⟨⟨Z621,Z5529,Z621,Z621⟩,⟨(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114),Z6640,(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114),(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114)⟩,⟨(R u121 (R u113 Z2936 113) 121),(R (R Z7667 u21 21) u85 85),(R u121 (R u113 Z2936 113) 121),(R u121 (R u113 Z2936 113) 121)⟩,Z3831⟩,⟨⟨Z897,Z5733,Z897,Z897⟩,⟨(R u48 Z2048 48),(R Z7054 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3163,Z4879⟩,⟨⟨Z1311,(R (R Z6054 u21 21) u85 85),Z1311,Z1311⟩,⟨(R u112 Z2281 112),(R (R (R Z7411 u21 21) u83 83) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3385,Z5104⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5304,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1579 32),(R (R Z6465 u21 21) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u49 Z2698 49),(R (R (R Z7575 u21 21) u83 83) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3660⟩,⟨⟨(R u69 Z664 69),Z5563,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨Z1834,Z6708,Z1834,Z1834⟩,⟨(R Z2998 u114 114),(R (R Z7686 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3864⟩,⟨⟨Z1014,(R Z5767 u100 100),Z1014,Z1014⟩,⟨Z2138,(R (R (R Z7110 u21 21) u85 85) u101 101),Z2138,Z2138⟩,Z3211,(R Z4927 u100 100)⟩,⟨⟨Z1378,Z6156,Z1378,Z1378⟩,⟨(R (R Z2343 u101 101) u111 111),(R (R Z7433 u21 21) u85 85),(R (R Z2343 u101 101) u111 111),(R (R Z2343 u101 101) u111 111)⟩,Z3439,Z5147⟩⟩⟩,⟨⟨⟨⟨Z158,Z5199,Z158,Z158⟩,⟨(R u96 Z1444 96),Z6290,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2404 48),(R (R Z7491 u82 82) u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3503⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5394,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1642 32),(R (R Z6492 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2795,(R (R (R Z7638 u21 21) u85 85) u89 89),Z2795,Z2795⟩,Z3733⟩,⟨⟨Z738,Z5643,Z738,Z738⟩,⟨Z1950,(R (R Z6826 u21 21) u85 85),Z1950,Z1950⟩,Z3052,Z4171⟩,⟨⟨Z1165,Z5853,Z1165,Z1165⟩,⟨Z2203,(R Z7327 u83 83),Z2203,Z2203⟩,(R u112 (R u96 Z3300 96) 112),Z5039⟩⟩,⟨⟨⟨Z262,Z5253,Z262,Z262⟩,⟨(R Z1490 u21 21),(R (R Z6370 u82 82) u101 101),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2471 48),(R (R Z7512 u82 82) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3560⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5484,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1658 96),Z6574,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2865,(R (R Z7654 u21 21) u85 85),Z2865,Z2865⟩,Z3794⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5704,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2009,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2009,Z2009⟩,Z3109,Z4750⟩,⟨⟨(R u96 Z1232 96),Z5946,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2243 48),Z7387,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3331,Z5071⟩⟩,⟨⟨⟨Z300,(R Z5274 u100 100),Z300,Z300⟩,⟨(R u96 Z1548 96),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7556 u82 82),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3633⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5541,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1770,Z6656,Z1770,Z1770⟩,⟨Z2959,(R (R Z7671 u21 21) u85 85),Z2959,Z2959⟩,Z3848⟩,⟨⟨(R Z908 u50 50),Z5744,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u112 Z2065 112),Z7067,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3167,Z4904⟩,⟨⟨(R Z1330 u10 10),Z6064,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2305,(R (R Z7415 u83 83) u101 101),Z2305,Z2305⟩,Z3395,Z5127⟩⟩,⟨⟨⟨Z360,Z5309,Z360,Z360⟩,⟨(R u96 Z1600 96),(R (R Z6469 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2749,(R Z7590 u83 83),Z2749,Z2749⟩,Z3668⟩,⟨⟨Z680,Z5577,Z680,Z680⟩,⟨Z1874,(R (R Z6736 u21 21) u85 85),Z1874,Z1874⟩,⟨Z3009,(R Z7729 u89 89),Z3009,Z3009⟩,Z3871⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z5788 u100 100),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R Z2162 u10 10),(R (R Z7116 u21 21) u85 85),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3228,Z4936⟩,⟨⟨(R (R Z1407 u83 83) u89 89),Z6164,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2351 48),(R Z7438 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3447,Z5161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z5183,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨Z1413,(R (R Z6246 u21 21) u85 85),Z1413,Z1413⟩,⟨(R u48 Z2362 48),Z7455,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3456⟩,⟨⟨Z380,Z5337,Z380,Z380⟩,⟨(R u96 Z1607 96),(R (R Z6476 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2759 u50 50),(R (R Z7605 u83 83) u101 101),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3697⟩,⟨⟨(R Z697 u10 10),Z5582,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1894 u5 5),Z6790,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7768,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3878⟩,⟨⟨Z1107,Z5811,Z1107,Z1107⟩,⟨(R u74 Z2171 74),Z7169,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3236,(R Z4969 u100 100)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z5212 u100 100),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1452 96),(R Z6305 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2409 48),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3514⟩,⟨⟨Z518,Z5429,Z518,Z518⟩,⟨(R u96 Z1647 96),(R Z6516 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2821,(R (R Z7643 u21 21) u85 85),Z2821,Z2821⟩,Z3761⟩,⟨⟨Z743,(R Z5665 u100 100),Z743,Z743⟩,⟨(R Z1971 u101 101),Z6883,(R Z1971 u101 101),(R Z1971 u101 101)⟩,Z3073,Z4419⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5866,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2212,(R (R (R Z7335 u21 21) u85 85) u101 101),Z2212,Z2212⟩,Z3318,Z5060⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5261,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R (R Z6403 u21 21) u83 83) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2482 112),(R Z7525 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3589⟩,⟨⟨(R Z588 u10 10),Z5508,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1712,(R Z6608 u101 101),Z1712,Z1712⟩,⟨Z2891,(R (R (R Z7660 u21 21) u85 85) u101 101),Z2891,Z2891⟩,Z3821⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5712 u100 100),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z2027 u101 101) u111 111),(R (R Z6976 u21 21) u85 85),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,(R Z3126 u57 57),Z4773⟩,⟨⟨(R u96 Z1245 96),Z6014,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2259 48),Z7396,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3341,Z5083⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5283,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1572,(R (R Z6456 u21 21) u85 85),Z1572,Z1572⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z7568 u21 21) u83 83) u85 85),(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩,Z3645⟩,⟨⟨Z647,(R Z5546 u100 100),Z647,Z647⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),Z6680,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7677 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3857⟩,⟨⟨Z989,Z5749,Z989,Z989⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R (R Z7095 u21 21) u83 83) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3181,Z4919⟩,⟨⟨Z1362,(R (R Z6121 u21 21) u85 85),Z1362,Z1362⟩,⟨Z2312,(R (R Z7425 u21 21) u85 85),Z2312,Z2312⟩,Z3428,Z5140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5189,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1424 32),Z6270,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2378 112),Z7471,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3488⟩,⟨⟨Z404,Z5371,Z404,Z404⟩,⟨(R u32 Z1629 32),(R (R Z6482 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2780,(R Z7617 u83 83),Z2780,Z2780⟩,Z3704⟩,⟨⟨(R u74 Z714 74),(R Z5588 u100 100),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1927,(R Z6808 u83 83),Z1927,Z1927⟩,⟨Z3031,Z7841,Z3031,Z3031⟩,Z3882⟩,⟨⟨(R Z1119 u21 21),Z5824,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u74 Z2182 74),(R (R (R Z7308 u21 21) u82 82) u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R Z3261 u111 111),(R Z5002 u100 100)⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z5224,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨Z1466,Z6345,Z1466,Z1466⟩,⟨(R u48 Z2458 48),(R (R (R Z7505 u21 21) u82 82) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3533⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5455,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1651 96),(R Z6540 u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7647 u21 21) u85 85),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3765⟩,⟨⟨Z762,(R Z5671 u100 100),Z762,Z762⟩,⟨Z1977,(R (R Z6946 u82 82) u83 83),Z1977,Z1977⟩,Z3080,Z4709⟩,⟨⟨(R u32 Z1206 32),Z5871,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2229,(R (R Z7340 u21 21) u85 85),Z2229,Z2229⟩,Z3322,Z5064⟩⟩,⟨⟨⟨(R u69 Z281 69),Z5265,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R u32 Z1523 32),(R Z6424 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 (R Z2487 u111 111) 112),(R Z7530 u82 82),(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,Z3615⟩,⟨⟨(R u74 Z606 74),Z5525,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R Z1735 u50 50),(R Z6628 u101 101),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u121 (R u113 Z2927 113) 121),(R (R (R Z7664 u21 21) u85 85) u101 101),(R u121 (R u113 Z2927 113) 121),(R u121 (R u113 Z2927 113) 121)⟩,Z3828⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5723,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u48 Z2041 48),(R Z6982 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u121 Z3132 121),Z4848⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z6026,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2274 112),(R (R Z7403 u82 82) u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3375,Z5100⟩⟩,⟨⟨⟨Z335,Z5291,Z335,Z335⟩,⟨(R u32 Z1576 32),(R (R (R Z6462 u21 21) u85 85) u101 101),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u49 Z2687 49),(R (R (R Z7572 u21 21) u83 83) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3653⟩,⟨⟨Z654,(R Z5550 u100 100),Z654,Z654⟩,⟨Z1821,Z6692,Z1821,Z1821⟩,⟨Z2985,(R (R Z7683 u21 21) u85 85),Z2985,Z2985⟩,Z3861⟩,⟨⟨Z996,(R Z5759 u100 100),Z996,Z996⟩,⟨(R u121 Z2121 121),(R Z7100 u83 83),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3207,Z4924⟩,⟨⟨Z1374,Z6148,Z1374,Z1374⟩,⟨Z2318,(R (R Z7430 u21 21) u85 85),Z2318,Z2318⟩,Z3434,Z5144⟩⟩⟩,⟨⟨⟨⟨Z152,Z5196,Z152,Z152⟩,⟨(R u32 Z1431 32),Z6282,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2389 112),Z7482,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3496⟩,⟨⟨(R u74 Z501 74),(R Z5376 u100 100),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1636 32),(R (R Z6488 u21 21) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2786 u114 114),(R (R (R (R Z7635 u21 21) u85 85) u89 89) u101 101),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3716⟩,⟨⟨Z735,(R Z5611 u100 100),Z735,Z735⟩,⟨Z1934,(R (R (R Z6821 u21 21) u85 85) u101 101),Z1934,Z1934⟩,(R u121 Z3041 121),Z3886⟩,⟨⟨(R Z1145 u85 85),Z5836,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2193,(R (R (R Z7320 u21 21) u83 83) u85 85),Z2193,Z2193⟩,(R u48 (R u32 Z3280 32) 48),(R Z5018 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z5237 u100 100),Z247,Z247⟩,⟨Z1482,(R (R (R Z6354 u21 21) u82 82) u85 85),Z1482,Z1482⟩,⟨(R u48 Z2466 48),(R (R (R Z7509 u21 21) u82 82) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3542⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5473,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1655 96),Z6568,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2841,(R (R Z7651 u21 21) u85 85),Z2841,Z2841⟩,Z3773⟩,⟨⟨(R Z774 u111 111),Z5695,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1992,(R Z6952 u82 82),Z1992,Z1992⟩,Z3104,Z4733⟩,⟨⟨(R u32 Z1218 32),Z5914,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2236 u111 111),(R Z7352 u89 89),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3326,Z5068⟩⟩,⟨⟨⟨Z289,(R Z5270 u100 100),Z289,Z289⟩,⟨(R u32 Z1533 32),(R Z6444 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2646,(R (R Z7545 u82 82) u101 101),Z2646,Z2646⟩,Z3619⟩,⟨⟨Z622,Z5530,Z622,Z622⟩,⟨(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114),Z6648,(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114),(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114)⟩,⟨(R u121 (R Z2942 u89 89) 121),(R (R Z7668 u21 21) u85 85),(R u121 (R Z2942 u89 89) 121),(R u121 (R Z2942 u89 89) 121)⟩,Z3832⟩,⟨⟨(R Z905 u50 50),Z5738,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u48 Z2050 48),(R Z7055 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3164,Z4898⟩,⟨⟨Z1312,(R (R Z6055 u21 21) u85 85),Z1312,Z1312⟩,⟨(R u112 Z2287 112),(R (R Z7412 u83 83) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3392,Z5110⟩⟩,⟨⟨⟨Z353,Z5305,Z353,Z353⟩,⟨(R u32 Z1580 32),(R (R Z6466 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2705 u21 21),(R (R (R Z7576 u21 21) u83 83) u85 85),(R Z2705 u21 21),(R Z2705 u21 21)⟩,Z3663⟩,⟨⟨(R Z667 u73 73),Z5565,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1839,Z6710,Z1839,Z1839⟩,⟨Z2999,(R (R Z7687 u21 21) u85 85),Z2999,Z2999⟩,Z3866⟩,⟨⟨Z1015,(R Z5771 u100 100),Z1015,Z1015⟩,⟨Z2141,(R (R Z7111 u21 21) u85 85),Z2141,Z2141⟩,Z3222,Z4932⟩,⟨⟨Z1379,Z6158,Z1379,Z1379⟩,⟨(R (R Z2345 u101 101) u111 111),(R Z7434 u89 89),(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,Z3443,(R Z5152 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z159,Z5201,Z159,Z159⟩,⟨(R u96 Z1445 96),Z6292,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2405 48),(R (R Z7492 u82 82) u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3505⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5410,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1643 96),(R Z6498 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2796,(R (R (R Z7639 u21 21) u85 85) u89 89),Z2796,Z2796⟩,Z3756⟩,⟨⟨Z739,Z5649,Z739,Z739⟩,⟨Z1962,(R (R Z6827 u21 21) u85 85),Z1962,Z1962⟩,Z3054,Z4185⟩,⟨⟨Z1167,Z5857,Z1167,Z1167⟩,⟨Z2204,(R Z7330 u83 83),Z2204,Z2204⟩,(R u112 (R u96 Z3306 96) 112),Z5047⟩⟩,⟨⟨⟨Z263,Z5257,Z263,Z263⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6390 u82 82),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2477 112),(R (R Z7519 u82 82) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3561⟩,⟨⟨(R Z563 u67 67),Z5487,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6584,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2866,(R (R Z7655 u21 21) u85 85),Z2866,Z2866⟩,Z3799⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5706,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2010,(R (R Z6972 u21 21) u85 85),Z2010,Z2010⟩,Z3115,Z4751⟩,⟨⟨(R u96 Z1236 96),Z5950,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2249 48),Z7389,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3333,Z5072⟩⟩,⟨⟨⟨Z308,(R Z5275 u100 100),Z308,Z308⟩,⟨(R u96 Z1556 96),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7557 u82 82),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3639⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z5542 u100 100),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R Z1788 u3 3) u51 51),Z6664,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2962,(R (R Z7672 u21 21) u85 85),Z2962,Z2962⟩,Z3852⟩,⟨⟨(R Z958 u51 51),Z5745,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z2083,(R Z7069 u83 83),Z2083,Z2083⟩,Z3175,Z4910⟩,⟨⟨(R Z1333 u10 10),Z6084,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2306,(R Z7416 u83 83),Z2306,Z2306⟩,Z3397,Z5133⟩⟩,⟨⟨⟨Z372,Z5310,Z372,Z372⟩,⟨(R u96 Z1601 96),(R (R Z6470 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2750,(R Z7592 u83 83),Z2750,Z2750⟩,Z3670⟩,⟨⟨(R Z692 u10 10),Z5578,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1879,(R (R Z6781 u21 21) u85 85),Z1879,Z1879⟩,⟨Z3018,(R Z7730 u89 89),Z3018,Z3018⟩,Z3873⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5792,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z2164,(R (R Z7117 u21 21) u85 85),Z2164,Z2164⟩,Z3232,Z4938⟩,⟨⟨(R (R Z1408 u83 83) u89 89),Z6166,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2352 48),(R Z7439 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3451,Z5163⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5184,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1414 32),(R (R Z6248 u21 21) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2363 48),Z7456,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3460⟩,⟨⟨Z391,(R Z5353 u100 100),Z391,Z391⟩,⟨(R u96 Z1608 96),(R (R Z6478 u21 21) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2774,(R (R Z7609 u83 83) u101 101),Z2774,Z2774⟩,Z3699⟩,⟨⟨(R u74 Z702 74),Z5583,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1896 u5 5),(R (R Z6793 u82 82) u83 83),(R Z1896 u5 5),(R Z1896 u5 5)⟩,⟨(R u121 Z3026 121),(R Z7773 u101 101),(R u121 Z3026 121),(R u121 Z3026 121)⟩,Z3879⟩,⟨⟨Z1112,Z5813,Z1112,Z1112⟩,⟨(R u74 Z2177 74),Z7171,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3248,(R Z4981 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z5213,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R u96 Z1456 96),(R Z6307 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7502 u21 21) u82 82) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3515⟩,⟨⟨Z519,Z5430,Z519,Z519⟩,⟨(R u96 Z1648 96),(R Z6524 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2822,(R (R (R Z7644 u21 21) u85 85) u101 101),Z2822,Z2822⟩,Z3762⟩,⟨⟨Z747,(R Z5666 u100 100),Z747,Z747⟩,⟨(R Z1972 u101 101),(R (R Z6889 u21 21) u85 85),(R Z1972 u101 101),(R Z1972 u101 101)⟩,Z3075,Z4535⟩,⟨⟨(R Z1198 u85 85),Z5867,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2214,(R (R Z7336 u21 21) u85 85),Z2214,Z2214⟩,Z3319,Z5061⟩⟩,⟨⟨⟨(R u69 Z275 69),Z5262,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨(R u32 Z1520 32),(R (R (R Z6404 u21 21) u83 83) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2483 112),(R Z7526 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3594⟩,⟨⟨Z590,(R Z5511 u100 100),Z590,Z590⟩,⟨Z1723,(R Z6616 u101 101),Z1723,Z1723⟩,⟨Z2892,(R (R (R Z7661 u21 21) u85 85) u101 101),Z2892,Z2892⟩,Z3823⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5714 u100 100),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z2028 u111 111),(R (R Z6978 u21 21) u85 85),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R Z3127 u57 57),Z4779⟩,⟨⟨Z1255,Z6018,Z1255,Z1255⟩,⟨(R u48 Z2260 48),Z7397,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3351,Z5091⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5287,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1573 32),(R (R Z6457 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z7569 u21 21) u83 83) u85 85),(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,Z3647⟩,⟨⟨Z648,(R Z5547 u100 100),Z648,Z648⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),Z6684,(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115)⟩,⟨(R u121 Z2978 121),(R (R Z7680 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3858⟩,⟨⟨Z990,Z5750,Z990,Z990⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7096 u83 83) u89 89),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3182,Z4920⟩,⟨⟨Z1363,(R (R Z6124 u21 21) u85 85),Z1363,Z1363⟩,⟨Z2313,(R (R (R Z7426 u21 21) u85 85) u101 101),Z2313,Z2313⟩,Z3430,Z5141⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5193,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1425 32),Z6272,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2385 112),Z7473,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3489⟩,⟨⟨Z405,Z5372,Z405,Z405⟩,⟨(R u32 Z1631 32),(R (R Z6483 u21 21) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7623 u83 83),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3706⟩,⟨⟨(R u74 Z715 74),Z5597,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1930,(R (R (R Z6818 u21 21) u85 85) u89 89),Z1930,Z1930⟩,⟨Z3032,Z7850,Z3032,Z3032⟩,Z3883⟩,⟨⟨Z1121,Z5828,Z1121,Z1121⟩,⟨Z2183,(R Z7315 u82 82),Z2183,Z2183⟩,(R Z3262 u111 111),Z5007⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z5227,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨Z1472,Z6347,Z1472,Z1472⟩,⟨(R u48 Z2461 48),(R (R (R Z7506 u21 21) u82 82) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3534⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5459,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1652 96),Z6552,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7648 u21 21) u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3767⟩,⟨⟨Z771,Z5679,Z771,Z771⟩,⟨Z1988,(R (R (R Z6947 u21 21) u82 82) u85 85),Z1988,Z1988⟩,Z3099,Z4713⟩,⟨⟨(R u32 Z1209 32),Z5872,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2230,(R (R Z7341 u21 21) u85 85),Z2230,Z2230⟩,Z3323,Z5065⟩⟩,⟨⟨⟨(R u69 Z282 69),Z5266,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R u32 Z1530 32),(R Z6428 u83 83),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z7538 u82 82),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3616⟩,⟨⟨Z616,Z5526,Z616,Z616⟩,⟨(R Z1736 u50 50),Z6632,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u121 (R u113 Z2930 113) 121),(R (R (R Z7665 u21 21) u85 85) u101 101),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5727,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u48 Z2045 48),(R Z6993 u101 101),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3155 u117 117),Z4854⟩,⟨⟨Z1307,(R Z6046 u82 82),Z1307,Z1307⟩,⟨(R u112 Z2275 112),(R Z7404 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3378,Z5101⟩⟩,⟨⟨⟨Z336,Z5298,Z336,Z336⟩,⟨(R u32 Z1577 32),(R (R (R Z6463 u21 21) u85 85) u101 101),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u49 Z2692 49),(R (R (R Z7573 u21 21) u83 83) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3654⟩,⟨⟨(R u69 Z658 69),Z5555,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨Z1822,Z6696,Z1822,Z1822⟩,⟨Z2988,(R (R Z7684 u21 21) u85 85),Z2988,Z2988⟩,Z3862⟩,⟨⟨Z998,(R Z5764 u100 100),Z998,Z998⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z7107 u21 21) u85 85) u89 89),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3208,Z4925⟩,⟨⟨Z1375,Z6150,Z1375,Z1375⟩,⟨Z2328,(R (R Z7431 u21 21) u85 85),Z2328,Z2328⟩,Z3436,Z5145⟩⟩⟩,⟨⟨⟨⟨Z153,Z5197,Z153,Z153⟩,⟨(R u32 Z1432 32),Z6284,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2402 48),Z7485,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3500⟩,⟨⟨(R u74 Z504 74),(R Z5379 u100 100),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1638 32),(R (R Z6489 u21 21) u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2787,(R (R (R Z7636 u21 21) u85 85) u89 89),Z2787,Z2787⟩,Z3719⟩,⟨⟨Z736,(R Z5612 u100 100),Z736,Z736⟩,⟨Z1943,(R (R Z6822 u21 21) u85 85),Z1943,Z1943⟩,Z3044,Z4123⟩,⟨⟨(R Z1147 u82 82),Z5837,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2200,(R Z7325 u83 83),Z2200,Z2200⟩,(R u48 (R u32 Z3283 32) 48),(R Z5019 u100 100)⟩⟩,⟨⟨⟨Z259,Z5242,Z259,Z259⟩,⟨Z1485,(R (R (R Z6355 u21 21) u82 82) u85 85),Z1485,Z1485⟩,⟨(R u48 Z2467 48),(R (R (R Z7510 u21 21) u82 82) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3555⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5478,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1656 96),(R Z6570 u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2856,(R (R (R Z7652 u21 21) u85 85) u101 101),Z2856,Z2856⟩,Z3774⟩,⟨⟨(R Z775 u111 111),Z5697,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1993,(R (R (R Z6959 u21 21) u83 83) u85 85),Z1993,Z1993⟩,Z3105,Z4734⟩,⟨⟨(R u32 Z1219 32),(R Z5922 u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2238 u111 111),(R Z7373 u101 101),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3327,Z5069⟩⟩,⟨⟨⟨Z293,(R Z5271 u100 100),Z293,Z293⟩,⟨(R u32 Z1534 32),(R Z6446 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2647,(R Z7547 u82 82),Z2647,Z2647⟩,Z3620⟩,⟨⟨Z628,Z5537,Z628,Z628⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6650,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2946,(R (R Z7669 u21 21) u85 85),Z2946,Z2946⟩,Z3842⟩,⟨⟨(R Z906 u50 50),Z5739,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u112 Z2058 112),Z7065,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3165,Z4900⟩,⟨⟨Z1316,(R (R Z6056 u21 21) u85 85),Z1316,Z1316⟩,⟨Z2295,(R Z7413 u83 83),Z2295,Z2295⟩,Z3393,Z5116⟩⟩,⟨⟨⟨Z354,Z5306,Z354,Z354⟩,⟨(R u32 Z1581 32),(R (R Z6467 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2734,(R (R (R Z7577 u21 21) u83 83) u85 85),Z2734,Z2734⟩,Z3665⟩,⟨⟨Z671,Z5574,Z671,Z671⟩,⟨Z1843,Z6712,Z1843,Z1843⟩,⟨Z3005,(R Z7696 u89 89),Z3005,Z3005⟩,Z3868⟩,⟨⟨Z1034,(R Z5776 u100 100),Z1034,Z1034⟩,⟨Z2144,(R (R Z7113 u21 21) u85 85),Z2144,Z2144⟩,Z3223,Z4934⟩,⟨⟨Z1380,Z6160,Z1380,Z1380⟩,⟨(R u48 Z2349 48),(R Z7435 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3445,(R Z5156 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z161,Z5203,Z161,Z161⟩,⟨(R u96 Z1446 96),(R (R Z6301 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2406 48),(R (R Z7494 u82 82) u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3506⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5411,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1644 96),(R (R Z6504 u89 89) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2797,(R (R (R Z7640 u21 21) u85 85) u89 89),Z2797,Z2797⟩,Z3758⟩,⟨⟨Z740,(R Z5653 u100 100),Z740,Z740⟩,⟨Z1967,(R (R Z6828 u21 21) u85 85),Z1967,Z1967⟩,Z3055,Z4211⟩,⟨⟨(R Z1172 u21 21),Z5863,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2205,(R (R (R Z7332 u21 21) u85 85) u89 89),Z2205,Z2205⟩,(R u112 (R u96 Z3309 96) 112),Z5057⟩⟩,⟨⟨⟨Z267,(R Z5258 u100 100),Z267,Z267⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6399 u82 82),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2479 112),(R (R Z7521 u82 82) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3564⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5501,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6602 u101 101),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2867,(R (R Z7657 u21 21) u85 85),Z2867,Z2867⟩,Z3806⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5707,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2022,(R (R Z6973 u21 21) u85 85),Z2022,Z2022⟩,Z3120,Z4757⟩,⟨⟨(R u96 Z1238 96),Z5951,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2253 48),Z7390,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3335,Z5074⟩⟩,⟨⟨⟨Z309,(R Z5276 u100 100),Z309,Z309⟩,⟨(R u96 Z1557 96),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2672,(R Z7565 u82 82),Z2672,Z2672⟩,Z3641⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z5543 u100 100),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1789 u3 3) u51 51),Z6668,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7674 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3854⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5746,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z2084,(R (R (R Z7083 u21 21) u82 82) u85 85),Z2084,Z2084⟩,Z3176,(R Z4911 u100 100)⟩,⟨⟨(R u74 Z1352 74),Z6090,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2308,(R Z7422 u83 83),Z2308,Z2308⟩,Z3399,Z5137⟩⟩,⟨⟨⟨Z377,Z5327,Z377,Z377⟩,⟨(R u96 Z1603 96),(R (R Z6471 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2754,(R (R Z7597 u83 83) u101 101),Z2754,Z2754⟩,Z3672⟩,⟨⟨(R Z693 u10 10),Z5579,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1885,(R Z6782 u89 89),Z1885,Z1885⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7732 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3874⟩,⟨⟨(R Z1040 u83 83),Z5794,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z2167,Z7134,Z2167,Z2167⟩,Z3233,Z4940⟩,⟨⟨(R Z1409 u89 89),Z6168,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2359 48),(R Z7440 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3452,Z5167⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5185,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1419 32),(R Z6252 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2364 48),Z7458,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3463⟩,⟨⟨Z401,(R Z5363 u100 100),Z401,Z401⟩,⟨(R u32 Z1627 32),(R (R Z6480 u21 21) u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2775,(R (R Z7611 u83 83) u101 101),Z2775,Z2775⟩,Z3701⟩,⟨⟨(R u74 Z703 74),Z5584,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1897 u5 5),(R (R (R Z6794 u21 21) u82 82) u85 85),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u121 Z3028 121),Z7789,(R u121 Z3028 121),(R u121 Z3028 121)⟩,Z3880⟩,⟨⟨Z1114,Z5814,Z1114,Z1114⟩,⟨(R u74 Z2180 74),(R (R Z7295 u21 21) u85 85),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R Z3258 u111 111),(R Z4992 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z5217,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u96 Z1457 96),Z6312,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3528⟩,⟨⟨Z522,Z5442,Z522,Z522⟩,⟨(R u96 Z1649 96),(R Z6528 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2823,(R (R Z7645 u21 21) u85 85),Z2823,Z2823⟩,Z3763⟩,⟨⟨Z749,(R Z5667 u100 100),Z749,Z749⟩,⟨(R Z1974 u101 101),(R (R Z6920 u21 21) u85 85),(R Z1974 u101 101),(R Z1974 u101 101)⟩,Z3077,Z4605⟩,⟨⟨(R Z1199 u83 83),Z5869,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2217,(R (R Z7337 u21 21) u85 85),Z2217,Z2217⟩,Z3320,Z5062⟩⟩,⟨⟨⟨(R u69 Z276 69),Z5263,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u32 Z1521 32),(R (R Z6408 u83 83) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2484 112),(R Z7528 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3613⟩,⟨⟨(R Z591 u10 10),(R Z5522 u100 100),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1727,(R Z6620 u101 101),Z1727,Z1727⟩,⟨(R u121 (R u113 Z2921 113) 121),(R (R (R Z7662 u21 21) u85 85) u101 101),(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩,Z3826⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5720,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2032 48),(R (R Z6979 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3130 u57 57),Z4783⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z6020,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2261 48),(R (R (R Z7399 u21 21) u82 82) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3352,Z5093⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5288,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1574 32),(R (R Z6460 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u49 Z2682 49),(R (R (R (R Z7570 u21 21) u83 83) u85 85) u101 101),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3649⟩,⟨⟨(R u69 Z652 69),(R Z5548 u100 100),(R u69 Z652 69),(R u69 Z652 69)⟩,⟨Z1819,Z6686,Z1819,Z1819⟩,⟨(R u121 Z2979 121),(R (R Z7681 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3859⟩,⟨⟨Z992,Z5751,Z992,Z992⟩,⟨Z2110,(R Z7097 u83 83),Z2110,Z2110⟩,Z3184,Z4921⟩,⟨⟨Z1369,Z6132,Z1369,Z1369⟩,⟨Z2314,(R (R Z7427 u21 21) u85 85),Z2314,Z2314⟩,Z3432,Z5142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5194,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1426 32),Z6274,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2386 112),Z7478,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3493⟩,⟨⟨(R u74 Z497 74),(R Z5374 u100 100),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1632 32),(R (R Z6484 u21 21) u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R Z7633 u21 21) u85 85) u89 89),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3708⟩,⟨⟨Z721,Z5603,Z721,Z721⟩,⟨Z1931,(R (R Z6819 u21 21) u85 85),Z1931,Z1931⟩,Z3035,Z3884⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5832,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2189,(R Z7318 u82 82),Z2189,Z2189⟩,Z3264,(R Z5014 u100 100)⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z5230,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨Z1476,Z6348,Z1476,Z1476⟩,⟨(R u48 Z2462 48),(R (R (R Z7507 u21 21) u82 82) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3536⟩,⟨⟨(R Z535 u9 9),(R Z5464 u100 100),(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1653 96),Z6560,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7649 u21 21) u85 85),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3769⟩,⟨⟨(R Z772 u111 111),Z5689,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1989,(R Z6949 u82 82),Z1989,Z1989⟩,Z3101,Z4715⟩,⟨⟨(R u32 Z1215 32),Z5879,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2231,(R (R Z7342 u21 21) u85 85),Z2231,Z2231⟩,Z3324,Z5066⟩⟩,⟨⟨⟨(R u69 Z283 69),Z5267,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨(R u32 Z1531 32),(R Z6432 u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2628,(R (R Z7539 u82 82) u101 101),Z2628,Z2628⟩,Z3617⟩,⟨⟨Z618,Z5528,Z618,Z618⟩,⟨(R Z1737 u50 50),Z6636,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u121 (R u113 Z2933 113) 121),(R (R (R Z7666 u21 21) u85 85) u101 101),(R u121 (R u113 Z2933 113) 121),(R u121 (R u113 Z2933 113) 121)⟩,Z3830⟩,⟨⟨Z894,Z5728,Z894,Z894⟩,⟨(R u48 Z2047 48),Z7007,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3158,(R Z4863 u100 100)⟩,⟨⟨Z1309,(R (R Z6053 u21 21) u85 85),Z1309,Z1309⟩,⟨(R u112 Z2280 112),(R Z7410 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3384,Z5103⟩⟩,⟨⟨⟨(R u69 Z342 69),Z5303,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R u32 Z1578 32),(R (R (R Z6464 u21 21) u85 85) u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u49 Z2693 49),(R (R (R Z7574 u21 21) u83 83) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3658⟩,⟨⟨(R u69 Z659 69),Z5562,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨Z1828,Z6704,Z1828,Z1828⟩,⟨Z2991,(R (R Z7685 u21 21) u85 85),Z2991,Z2991⟩,Z3863⟩,⟨⟨Z1005,(R Z5765 u100 100),Z1005,Z1005⟩,⟨Z2136,(R (R Z7108 u21 21) u85 85),Z2136,Z2136⟩,Z3210,Z4926⟩,⟨⟨Z1376,Z6152,Z1376,Z1376⟩,⟨(R (R Z2342 u101 101) u111 111),(R (R Z7432 u21 21) u85 85),(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,Z3437,Z5146⟩⟩⟩,⟨⟨⟨⟨Z154,(R Z5198 u100 100),Z154,Z154⟩,⟨(R u96 Z1440 96),Z6288,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2403 48),(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3501⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5393,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1640 32),(R (R Z6490 u21 21) u85 85),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2789,(R (R (R Z7637 u21 21) u85 85) u89 89),Z2789,Z2789⟩,Z3724⟩,⟨⟨Z737,Z5628,Z737,Z737⟩,⟨Z1948,(R (R Z6823 u21 21) u85 85),Z1948,Z1948⟩,(R Z3050 u115 115),Z4147⟩,⟨⟨Z1148,Z5849,Z1148,Z1148⟩,⟨Z2202,(R Z7326 u83 83),Z2202,Z2202⟩,(R u48 (R u32 Z3284 32) 48),(R Z5020 u100 100)⟩⟩,⟨⟨⟨Z261,Z5247,Z261,Z261⟩,⟨Z1489,(R (R (R Z6356 u21 21) u82 82) u85 85),Z1489,Z1489⟩,⟨(R u48 Z2468 48),(R (R (R Z7511 u21 21) u82 82) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3559⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5480,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1657 96),(R Z6572 u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2864,(R (R Z7653 u21 21) u85 85),Z2864,Z2864⟩,Z3793⟩,⟨⟨Z777,Z5701,Z777,Z777⟩,⟨Z1996,(R Z6961 u83 83),Z1996,Z1996⟩,Z3108,Z4738⟩,⟨⟨(R u32 Z1221 32),Z5943,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2242,(R Z7376 u101 101),Z2242,Z2242⟩,Z3328,Z5070⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z5272 u100 100),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1535 32),(R Z6448 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2648,(R Z7551 u82 82),Z2648,Z2648⟩,Z3632⟩,⟨⟨Z634,Z5540,Z634,Z634⟩,⟨Z1765,Z6652,Z1765,Z1765⟩,⟨Z2958,(R (R Z7670 u21 21) u85 85),Z2958,Z2958⟩,Z3847⟩,⟨⟨(R Z907 u50 50),Z5743,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u112 Z2064 112),Z7066,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3166,Z4901⟩,⟨⟨(R Z1328 u10 10),Z6062,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2302,(R Z7414 u83 83),Z2302,Z2302⟩,Z3394,Z5122⟩⟩,⟨⟨⟨Z359,Z5307,Z359,Z359⟩,⟨(R u32 Z1582 32),(R (R Z6468 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2748,(R (R Z7581 u83 83) u89 89),Z2748,Z2748⟩,Z3666⟩,⟨⟨Z679,Z5576,Z679,Z679⟩,⟨Z1844,(R (R Z6719 u21 21) u85 85),Z1844,Z1844⟩,⟨Z3006,(R Z7722 u89 89),Z3006,Z3006⟩,Z3870⟩,⟨⟨Z1035,(R Z5787 u100 100),Z1035,Z1035⟩,⟨(R Z2158 u10 10),(R (R Z7115 u21 21) u85 85),(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3224,Z4935⟩,⟨⟨Z1383,Z6162,Z1383,Z1383⟩,⟨(R u48 Z2350 48),(R Z7437 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3446,Z5160⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z5205,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u96 Z1450 96),(R (R Z6302 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2407 48),(R (R Z7498 u82 82) u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3509⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5423,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1645 96),(R Z6508 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2807,(R (R (R Z7641 u21 21) u85 85) u89 89),Z2807,Z2807⟩,Z3759⟩,⟨⟨Z741,Z5658,Z741,Z741⟩,⟨Z1968,Z6846,Z1968,Z1968⟩,Z3056,Z4375⟩,⟨⟨Z1173,Z5864,Z1173,Z1173⟩,⟨Z2208,(R (R Z7333 u21 21) u85 85),Z2208,Z2208⟩,(R u112 (R u96 Z3310 96) 112),Z5058⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5259,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1516 u85 85),(R (R (R Z6401 u21 21) u83 83) u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2480 112),(R (R Z7523 u82 82) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3566⟩,⟨⟨Z565,Z5505,Z565,Z565⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6604 u101 101),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2878,(R (R Z7658 u21 21) u85 85),Z2878,Z2878⟩,Z3810⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5710 u100 100),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z2024 u101 101) u111 111),(R (R (R Z6974 u21 21) u85 85) u101 101),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,Z3121,Z4763⟩,⟨⟨(R u96 Z1242 96),Z5966,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2254 48),Z7394,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3337,Z5077⟩⟩,⟨⟨⟨Z310,Z5280,Z310,Z310⟩,⟨(R u96 Z1558 96),(R (R Z6453 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),(R Z7566 u82 82),(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩,Z3642⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z5544 u100 100),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6670,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7675 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3855⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5747,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z2105 u9 9),(R Z7085 u82 82),(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z3179,Z4916⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z6092,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2310,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2310,Z2310⟩,Z3424,(R Z5138 u100 100)⟩⟩,⟨⟨⟨Z378,(R Z5330 u100 100),Z378,Z378⟩,⟨(R u96 Z1604 96),(R (R Z6472 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2755 u50 50),(R Z7602 u83 83),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3675⟩,⟨⟨(R Z694 u10 10),Z5580,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1892,Z6784,Z1892,Z1892⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7747 u101 101),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3875⟩,⟨⟨(R Z1041 u82 82),Z5807,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u74 Z2169 74),(R Z7151 u101 101),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3234,(R Z4942 u100 100)⟩,⟨⟨(R (R Z1410 u83 83) u89 89),(R Z6244 u83 83),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2360 48),(R Z7441 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3454,Z5173⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21835 ok21835)
