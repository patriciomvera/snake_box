import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s21271 : Store4 := (node (node (node (node (node (node (lf 17314365450) (lf 7600959370658021179432) (lf 17314365450) (lf 17314365450)) (node (lf 12819325083) (lf 135247849160712) (lf 12819325083) (lf 12819325083)) (node (lf 16577781959) (lf 9076897073632771997770) (lf 16577781959) (lf 16577781959)) (lf 3457357)) (node (node (lf 963870386419859607) (lf 8043681238323460374586) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 47834058006599) (lf 1098962979258581004) (lf 47834058006599) (lf 47834058006599)) (lf 139104933028053) (lf 7379382255796850196496)) (node (node (lf 1315075283132653602) (lf 141298384551944) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 14027448521) (lf 9076897040647423164430) (lf 14027448521) (lf 14027448521)) (lf 139105067032763) (lf 6715371531134182948888)) (node (node (lf 11879702673) (lf 17247387684) (lf 11879702673) (lf 11879702673)) (node (lf 999920078253801626) (lf 15570108452) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408145) (lf 8855419025868775440412))) (node (node (node (lf 42333143932939) (lf 9371864818334892130348) (lf 42333143932939) (lf 42333143932939)) (node (lf 16980091067) (lf 1125984577425457160) (lf 16980091067) (lf 16980091067)) (lf 136904835670185) (lf 3162467)) (node (node (lf 32437673615371) (lf 9150666026733141884986) (lf 32437673615371) (lf 32437673615371)) (node (lf 14564270279) (lf 134148203626508) (lf 14564270279) (lf 14564270279)) (lf 140204444672243) (lf 8043492064049366286352)) (node (node (lf 126456052433063) (lf 127554154201100) (lf 126456052433063) (lf 126456052433063)) (node (lf 16443482325) (lf 8707908120375079010326) (lf 16443482325) (lf 16443482325)) (lf 139105067245805) (lf 6346391615862070296604)) (node (node (lf 7852171301) (lf 11141390374) (lf 7852171301) (lf 7852171301)) (node (lf 14832804045) (lf 129753513033766) (lf 14832804045) (lf 14832804045)) (lf 3490073) (lf 8855220868584682405918))) (node (node (node (lf 9961593105864873598986) (lf 9150566940944269787182) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 17114325179) (lf 13556596744) (lf 17114325179) (lf 17114325179)) (lf 139104396091565) (lf 3309941)) (node (node (lf 6241361947) (lf 9150548944137946316878) (lf 6241361947) (lf 6241361947)) (node (lf 13826097355) (lf 1126029657402867724) (lf 13826097355) (lf 13826097355)) (lf 9372063017957968232630) (lf 7379508356586416799760)) (node (node (lf 12550791341) (lf 1107974028549603342) (lf 12550791341) (lf 12550791341)) (node (lf 9076798002144061472918) (lf 1062934181702942746) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1056889) (lf 7379454319987958022172)) (node (node (lf 105015642742935) (lf 1044943976006484038) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038111) (lf 1126010965704917042) (lf 14967038111) (lf 14967038111)) (lf 3326247) (lf 9150422816960100646942))) (node (node (node (lf 5704687641) (lf 9150485880549023481910) (lf 5704687641) (lf 5704687641)) (node (lf 1548465) (lf 747675606019325964) (lf 1548465) (lf 1548465)) (lf 1153054011328954544) (lf 3391869)) (node (node (lf 8191210140627843104918) (lf 9372063002007264231514) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 52232104534031) (lf 8707610878401625505806) (lf 52232104534031) (lf 52232104534031)) (lf 9445854496202495295672) (lf 9372026932528314974224)) (node (node (lf 11879702671) (lf 1125988427595989014) (lf 11879702671) (lf 11879702671)) (node (lf 16711884953) (lf 134150754304026) (lf 16711884953) (lf 16711884953)) (lf 3326211) (lf 7379535384781250838556)) (node (node (lf 12416639145) (lf 1157562558757945448) (lf 12416639145) (lf 12416639145)) (node (lf 1810649) (lf 9076707920249398837318) (lf 1810649) (lf 1810649)) (lf 3440961) (lf 7379481348182792060968)))) (node (node (node (node (lf 40134926082057) (lf 8855364989270316662824) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094124085) (lf 1044913185854963720) (lf 4094124085) (lf 4094124085)) (node (lf 1908841) (lf 135255500439656) (lf 1908841) (lf 1908841)) (lf 3277139)) (node (node (lf 1253401) (lf 8043699252721969889338) (lf 1253401) (lf 1253401)) (node (lf 179226167328839) (lf 111055640756236) (lf 179226167328839) (lf 179226167328839)) (lf 1135043461982863572) (lf 5829873768000938803216)) (node (node (lf 30239724216359) (lf 1318920) (lf 30239724216359) (lf 30239724216359)) (node (lf 16174948557) (lf 10066624534) (lf 16174948557) (lf 16174948557)) (lf 1144052860663316666) (lf 7379508360984463310872)) (node (node (lf 16174686381) (lf 141303082745892) (lf 16174686381) (lf 16174686381)) (node (lf 6241869909) (lf 16778215460) (lf 6241869909) (lf 6241869909)) (lf 3178773) (lf 9372026939125384740892))) (node (node (node (lf 42334217805837) (lf 9372080991117006307372) (lf 42334217805837) (lf 42334217805837)) (node (lf 16980091053) (lf 11140382728) (lf 16980091053) (lf 16980091053)) (lf 1117020816129196200) (lf 3309923)) (node (node (lf 10404224882845128286218) (lf 9372080998813587701818) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 15638143177) (lf 1044943972181000204) (lf 15638143177) (lf 15638143177)) (lf 140204444672215) (lf 9371657637358869921808)) (node (node (lf 57727112241189) (lf 134151224066060) (lf 57727112241189) (lf 57727112241189)) (node (lf 7986667591) (lf 135249997512726) (lf 7986667591) (lf 7986667591)) (lf 9445872513899808129212) (lf 7379409283991684235292)) (node (node (lf 134153036562613) (lf 1157560355305472038) (lf 134153036562613) (lf 134153036562613)) (node (lf 14832738461) (lf 9076897053841562697766) (lf 14832738461) (lf 14832738461)) (lf 3391773) (lf 7822230222052832739358))) (node (node (node (lf 113261375783055) (lf 9371765743541136310324) (lf 113261375783055) (lf 113261375783055)) (node (lf 17114325167) (lf 15570108424) (lf 17114325167) (lf 17114325167)) (lf 138554573168812) (lf 3277175)) (node (node (lf 17044242358287) (lf 9298140911126400680014) (lf 17044242358287) (lf 17044242358287)) (node (lf 59928551710733) (lf 1126034055449444364) (lf 59928551710733) (lf 59928551710733)) (lf 66528440393833) (lf 9371765723749927010320)) (node (node (lf 1523884) (lf 1157516373765963798) (lf 1523884) (lf 1523884)) (node (lf 5973385241) (lf 1125984577425653786) (lf 5973385241) (lf 5973385241)) (lf 2105593) (lf 9297933718055750565916)) (node (node (lf 855785096552431766) (lf 1098987171535028294) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 778329) (lf 1126027458379579442) (lf 778329) (lf 778329)) (lf 3359023) (lf 8043681222930297585694))) (node (node (node (lf 151738242203676) (lf 9371900852629469298742) (lf 151738242203676) (lf 151738242203676)) (node (lf 1515681) (lf 9529573388) (lf 1515681) (lf 1515681)) (lf 16846348531) (lf 3506557)) (node (node (lf 270367) (lf 9372081028500401651824) (lf 270367) (lf 270367)) (node (lf 122609439695047) (lf 1098956382189010958) (lf 122609439695047) (lf 122609439695047)) (lf 69827377979451) (lf 7379400274593406222360)) (node (node (lf 12819226767) (lf 88521021210650) (lf 12819226767) (lf 12819226767)) (node (lf 6376087627) (lf 9224480007033692536858) (lf 6376087627) (lf 6376087627)) (lf 3482023) (lf 7896044218846057807900)) (node (node (lf 12416622745) (lf 1126029660020228204) (lf 12416622745) (lf 12416622745)) (node (lf 1777873) (lf 134153707094086) (lf 1777873) (lf 1777873)) (lf 3547567) (lf 7822230227550390878248)))) (node (node (node (node (lf 1812045835) (lf 9298140890235679752232) (lf 1812045835) (lf 1812045835)) (node (lf 4094074909) (lf 1107967979624251400) (lf 4094074909) (lf 4094074909)) (node (lf 66527500509225) (lf 137454792163436) (lf 66527500509225) (lf 66527500509225)) (lf 3318163)) (node (node (lf 101165808427158) (lf 8043735281518988918842) (lf 101165808427158) (lf 101165808427158)) (node (lf 117661570236615) (lf 1098969576328445964) (lf 117661570236615) (lf 117661570236615)) (lf 1135043461982617780) (lf 8043483056850111528976)) (node (node (lf 1324087980348203042) (lf 88520215609356) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 22683500628) (lf 9224119716864478986262) (lf 22683500628) (lf 22683500628)) (lf 68727732084845) (lf 8043600154838469885976)) (node (node (lf 1378131176279400482) (lf 137449758998564) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 8389369941) (lf 9076689888258703278118) (lf 8389369941) (lf 8389369941)) (lf 3211543) (lf 7895963155152276619294))) (node (node (node (lf 1171471) (lf 8855337970971087274030) (lf 1171471) (lf 1171471)) (node (lf 4228309023) (lf 127550328553480) (lf 4228309023) (lf 4228309023)) (lf 1941613) (lf 3285391)) (node (node (lf 120409073901723) (lf 9371927884122838220872) (lf 120409073901723) (lf 120409073901723)) (node (lf 50033081278475) (lf 13556596748) (lf 50033081278475) (lf 50033081278475)) (lf 140204310421719) (lf 6715398548333900709904)) (node (node (lf 128104984289447) (lf 725162012908371982) (lf 128104984289447) (lf 128104984289447)) (node (lf 135804250415303) (lf 1098962979258662938) (lf 135804250415303) (lf 135804250415303)) (lf 14093889002893577273406) (lf 8043492070646436053020)) (node (node (lf 30239992635415) (lf 127554154201138) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523604055) (lf 13288128562) (lf 8523604055) (lf 8523604055)) (lf 3195173) (lf 7600878300367170224158))) (node (node (node (lf 82209907429036952849072140) (lf 8043708256622689763380) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 466993) (lf 15838576648) (lf 466993) (lf 466993)) (lf 13577380161132188991568) (lf 3449251)) (node (node (lf 52228882915343) (lf 9150566962934502342742) (lf 52228882915343) (lf 52228882915343)) (node (lf 130306155323595) (lf 6125012664882062114830) (lf 130306155323595) (lf 130306155323595)) (lf 136905775554793) (lf 7896134284241535614992)) (node (node (lf 11068532865974057410572) (lf 1157533965952270358) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14564384981) (lf 9076689881661633511450) (lf 14564384981) (lf 14564384981)) (lf 3195139) (lf 8043564128240474112028)) (node (node (lf 9076653869361651826838) (lf 1157552661139882058) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729121) (lf 1126029657402867762) (lf 729121) (lf 729121)) (lf 3277107) (lf 8855364983772758523934))) (node (node (node (lf 47832447000599) (lf 9298122883533751631926) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105505) (lf 10066509836) (lf 2105505) (lf 2105505)) (lf 68727597867061) (lf 3408255)) (node (node (lf 1319071) (lf 137449759055994) (lf 1319071) (lf 1319071)) (node (lf 8191291231262545068174) (lf 111060204470286) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69827243630683) (lf 6420178589958019465240)) (node (node (lf 3288719377) (lf 1157552657918656538) (lf 3288719377) (lf 3288719377)) (node (lf 67626072629275) (lf 108856349179940) (lf 67626072629275) (lf 67626072629275)) (lf 3211529) (lf 9297996768450533867548)) (node (node (lf 16711622809) (lf 16778535034) (lf 16711622809) (lf 16711622809)) (node (lf 1712289) (lf 127556905664586) (lf 1712289) (lf 1712289)) (lf 3293511) (lf 8855256902879259574312)))) (node (node (node (node (lf 5033385995) (lf 9298275998224501112872) (lf 5033385995) (lf 5033385995)) (node (lf 8389107741) (lf 1044919782924828680) (lf 8389107741) (lf 8389107741)) (node (lf 128108608430249) (lf 137455329034356) (lf 128108608430249) (lf 128108608430249)) (lf 3473761)) (node (node (lf 32437673631771) (lf 8855419042361449857082) (lf 32437673631771) (lf 32437673631771)) (node (lf 1646665) (lf 111055640870924) (lf 1646665) (lf 1646665)) (lf 66528440148023) (lf 6715326490739862650896)) (node (node (lf 100067236446375) (lf 17247272972) (lf 100067236446375) (lf 100067236446375)) (node (lf 729173) (lf 1125982378402398230) (lf 729173) (lf 729173)) (lf 114852675792889672658419772) (lf 7896134288639582126104)) (node (node (lf 3557187621) (lf 891803996489564198) (lf 3557187621) (lf 3557187621)) (node (lf 14832853205) (lf 9002920926362240368678) (lf 14832853205) (lf 14832853205)) (lf 3375385) (lf 6715398556030482104350))) (node (node (node (lf 43432789811215) (lf 8855364992568851546158) (lf 43432789811215) (lf 43432789811215)) (node (lf 8523341855) (lf 137447141163016) (lf 8523341855) (lf 8523341855)) (lf 68727060930605) (lf 3506545)) (node (node (lf 119859250954395) (lf 9372026965513663807564) (lf 119859250954395) (lf 119859250954395)) (node (lf 12175328513094859710474) (lf 1099005860212703244) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 140204310192311) (lf 8855220860888101011472)) (node (node (lf 127555161366694) (lf 88520215904270) (lf 127555161366694) (lf 127555161366694)) (node (lf 135804116066455) (lf 91269800181786) (lf 135804116066455) (lf 135804116066455)) (lf 1153061708849987774) (lf 9371657643955939688476)) (node (node (lf 93694038668630720082395158) (lf 2105394) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 17114587355) (lf 1062960569982206002) (lf 17114587355) (lf 17114587355)) (lf 3162407) (lf 7822257243650597011486))) (node (node (node (lf 936845490254913678) (lf 9372080995515052818484) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1564849) (lf 16778215432) (lf 1564849) (lf 1564849)) (lf 132507057856689) (lf 3219847)) (node (node (lf 87421577519247) (lf 9298276023513268551766) (lf 87421577519247) (lf 87421577519247)) (node (lf 15906611405) (lf 84671925010446) (lf 15906611405) (lf 15906611405)) (lf 136905641238745) (lf 9371873810140984098832)) (node (node (lf 1433647) (lf 10805755926) (lf 1433647) (lf 1433647)) (node (lf 14564368585) (lf 9003056027753991962650) (lf 14564368585) (lf 14564368585)) (lf 3260675) (lf 8043591149838238384156)) (node (node (lf 8120639541) (lf 1157554862176436328) (lf 8120639541) (lf 8120639541)) (node (lf 1827033) (lf 1108019656671526962) (lf 1827033) (lf 1827033)) (lf 3506491) (lf 8855419026968287068190))) (node (node (node (lf 118209782161559) (lf 9372026953419035902006) (lf 118209782161559) (lf 118209782161559)) (node (lf 1745097) (lf 891797393312530444) (lf 1745097) (lf 1745097)) (lf 1675407238955171892) (lf 963883575726948387)) (node (node (lf 303139) (lf 88521021014024) (lf 303139) (lf 303139)) (node (lf 5436448785) (lf 9003074035555431710734) (lf 5436448785) (lf 5436448785)) (lf 13946306041455445885018) (lf 7600770210677578252312)) (node (node (lf 3288670225) (lf 1107974029354909722) (lf 3288670225) (lf 3288670225)) (node (lf 138003676356811) (lf 1098987168514752548) (lf 138003676356811) (lf 138003676356811)) (lf 3326221) (lf 8043699236229295472668)) (node (node (lf 67623924949019) (lf 108856348868616) (lf 67623924949019) (lf 67623924949019)) (node (lf 1982694) (lf 9003074068540780544074) (lf 1982694) (lf 1982694)) (lf 3244363) (lf 8855274917277769089064))))) (node (node (node (node (node (lf 22541666230281) (lf 7896107275837910876200) (lf 22541666230281) (lf 22541666230281)) (node (lf 16845889723) (lf 137447140851720) (lf 16845889723) (lf 16845889723)) (node (lf 16577781927) (lf 9224480033421971603530) (lf 16577781927) (lf 16577781927)) (lf 3162451)) (node (node (lf 117659959230615) (lf 8855337977568157040698) (lf 117659959230615) (lf 117659959230615)) (node (lf 1468220762757857351) (lf 1107970178647539724) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 139104933028021) (lf 7600743184681767469072)) (node (node (lf 1315079681179164706) (lf 10804936712) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 16174948559) (lf 9224470993237368012814) (lf 16174948559) (lf 16174948559)) (lf 138005018534075) (lf 7379454317788934766616)) (node (node (lf 16174686383) (lf 111061479538724) (lf 16174686383) (lf 16174686383)) (node (lf 1126021967399051418) (lf 15838576676) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3440913) (lf 9150566931048665137180))) (node (node (node (lf 24740957921293) (lf 7896134299634698403884) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685058221) (lf 3355738120) (lf 12685058221) (lf 12685058221)) (lf 1117024664621465800) (lf 3195235)) (node (node (lf 50029859659787) (lf 9298239979323086733370) (lf 50029859659787) (lf 50029859659787)) (node (lf 15638012103) (lf 135247849472012) (lf 15638012103) (lf 15638012103)) (lf 136905775538391) (lf 8855148803294062952464)) (node (node (lf 1384489) (lf 141303082745868) (lf 1384489) (lf 1384489)) (node (lf 134155184308437) (lf 127553416003606) (lf 134155184308437) (lf 134155184308437)) (lf 139104664527069) (lf 6641539521041959993372)) (node (node (lf 12617973941) (lf 17248337958) (lf 12617973941) (lf 12617973941)) (node (lf 16980353237) (lf 134151559610406) (lf 16980353237) (lf 16980353237)) (lf 3244315) (lf 9150368773764572102686))) (node (node (node (lf 113811198828687) (lf 9298140893534214635566) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819292335) (lf 1098989367538040840) (lf 12819292335) (lf 12819292335)) (lf 132507057627309) (lf 3342709)) (node (node (lf 85837127663781805736280076) (lf 9298122896727891165262) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14631403723) (lf 16375513100) (lf 14631403723) (lf 14631403723)) (lf 9150697582724241866934) (lf 7822230214356251344912)) (node (node (lf 12483674284) (lf 725164212468531222) (lf 12483674284) (lf 12483674284)) (node (lf 5973401685) (lf 10335174682) (lf 5973401685) (lf 5973401685)) (lf 1056881) (lf 8043537106642709839900)) (node (node (lf 135802505322663) (lf 1062958374515998790) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114587343) (lf 1062977062656868402) (lf 17114587343) (lf 17114587343)) (lf 3522857) (lf 9297996769550045495326))) (node (node (node (lf 151736094523416) (lf 9371846809433940754486) (lf 151736094523416) (lf 151736094523416)) (node (lf 1548449) (lf 78068681129996) (lf 1548449) (lf 1548449)) (lf 9445818463007429755056) (lf 3416479)) (node (node (lf 8191210140627843104910) (lf 9372081016405773746266) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912858300615) (lf 91268994875406) (lf 114912858300615) (lf 114912858300615)) (lf 2056315) (lf 5829873772398985314328)) (node (node (lf 97318524477583) (lf 88521021095962) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794139) (lf 135250265948186) (lf 1794139) (lf 1794139)) (lf 3350935) (lf 7527109337371195686940)) (node (node (lf 12416639129) (lf 17248911468) (lf 12416639129) (lf 12416639129)) (node (lf 1810641) (lf 127556637229126) (lf 1810641) (lf 1810641)) (lf 3473729) (lf 8855220874082240544808)))) (node (node (node (node (lf 1188989886728896521) (lf 9150512894450206359592) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 4094124077) (lf 9529573384) (lf 4094124077) (lf 4094124077)) (node (lf 66528037642313) (lf 137454523727976) (lf 66528037642313) (lf 66528037642313)) (lf 3293523)) (node (node (lf 1677910025) (lf 8043708259921224646714) (lf 1677910025) (lf 1677910025)) (node (lf 118211393167559) (lf 294924) (lf 118211393167559) (lf 118211393167559)) (lf 1135043461982863540) (lf 6641530507245635469328)) (node (node (lf 10846928735012546469922) (lf 2105352) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 16174948553) (lf 7305658333195195957270) (lf 16174948553) (lf 16174948553)) (lf 1135045111048782010) (lf 7379517368183718068248)) (node (node (lf 11879653521) (lf 2105380) (lf 11879653521) (lf 11879653521)) (node (lf 6241869901) (lf 11140481062) (lf 6241869901) (lf 6241869901)) (lf 3277077) (lf 9372080982320913285148))) (node (node (node (lf 9887652997286160605194) (lf 7379508373079091216430) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4228341815) (lf 1125991174495322120) (lf 4228341815) (lf 4228341815)) (lf 8255283307) (lf 3342691)) (node (node (lf 10404368998033204142090) (lf 8855401035659521736776) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1044953874766045382) (lf 13288128524) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 140204444672183) (lf 6715371526736136437776)) (node (node (lf 57727112241161) (lf 135250735710220) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839052823) (lf 137449020801046) (lf 5839052823) (lf 5839052823)) (lf 9445872510601273245884) (lf 7526983236581629083676)) (node (node (lf 1499191) (lf 1157562554328760358) (lf 1499191) (lf 1499191)) (node (lf 6376087639) (lf 909835981346619442) (lf 6376087639) (lf 6376087639)) (lf 3359007) (lf 8043591150937750011934))) (node (node (node (lf 113261375897743) (lf 7822257255745224917044) (lf 113261375897743) (lf 113261375897743)) (node (lf 516153) (lf 1099005860212703240) (lf 516153) (lf 516153)) (lf 131957301805228) (lf 3375481)) (node (node (lf 34636696870935) (lf 9371927887421373104206) (lf 34636696870935) (lf 34636696870935)) (node (lf 100344827939109294114947084) (lf 1126035154961088524) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 113643749955258445950812216) (lf 8043618164838932889616)) (node (node (lf 1523886) (lf 88520752775190) (lf 1523886) (lf 1523886)) (node (lf 8120901705) (lf 8560181047596826542106) (lf 8120901705) (lf 8120901705)) (lf 2105585) (lf 9371720694350722990108)) (node (node (lf 1107989974287311014) (lf 1107994370789785670) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 761945) (lf 15838576690) (lf 761945) (lf 761945)) (lf 3457327) (lf 8043699237328807100446))) (node (node (node (lf 1237015) (lf 8043744286519220420662) (lf 1237015) (lf 1237015)) (node (lf 2105529) (lf 1107963581577674764) (lf 2105529) (lf 2105529)) (lf 137455464251635) (lf 3539325)) (node (node (lf 270365) (lf 10805583884) (lf 270365) (lf 270365)) (node (lf 113813078204559) (lf 7453376396575170412558) (lf 113813078204559) (lf 113813078204559)) (lf 68727732002907) (lf 7895909108658213191704)) (node (node (lf 105015105872015) (lf 141297579343898) (lf 105015105872015) (lf 105015105872015)) (node (lf 8255135819) (lf 11140382756) (lf 8255135819) (lf 8255135819)) (lf 3514795) (lf 8043618171436002656284)) (node (node (lf 16711622837) (lf 16375881844) (lf 16711622837) (lf 16711622837)) (node (lf 2105561) (lf 135253218738246) (lf 2105561) (lf 2105561)) (lf 3162439) (lf 7379517376979811090472)))) (node (node (node (node (lf 5033271307) (lf 9371927866530652176424) (lf 5033271307) (lf 5033271307)) (node (lf 8389107765) (lf 1125982378402168840) (lf 8389107765) (lf 8389107765)) (node (lf 1621357445551554600) (lf 9224471044914414518380) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375457)) (node (node (lf 972878685320454294) (lf 8043744288718243676218) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 126457663258823) (lf 1107976775717404684) (lf 126457663258823) (lf 126457663258823)) (lf 2023543) (lf 9371648630159615164432)) (node (node (lf 100617059377319) (lf 88520752545804) (lf 100617059377319) (lf 100617059377319)) (node (lf 22683533396) (lf 891795194289471510) (lf 22683533396) (lf 22683533396)) (lf 68727731888189) (lf 9371765728147973521432)) (node (node (lf 1378133375302656034) (lf 141304022384676) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 6241820701) (lf 8560199068592405823526) (lf 6241820701) (lf 6241820701)) (lf 3277079) (lf 8043537107742221467678))) (node (node (node (lf 17043571204107) (lf 9150485876150976970798) (lf 17043571204107) (lf 17043571204107)) (node (lf 8523341879) (lf 409608) (lf 8523341879) (lf 8523341879)) (lf 68727060930667) (lf 3375473)) (node (node (lf 102265185861787) (lf 9298239987019668127816) (lf 102265185861787) (lf 102265185861787)) (node (lf 58829174300683) (lf 1098989367538040844) (lf 58829174300683) (lf 58829174300683)) (lf 135805995245751) (lf 7600842263873569800208)) (node (node (lf 128105521160359) (lf 725164211931660302) (lf 128105521160359) (lf 128105521160359)) (node (lf 119311441649815) (lf 1107970178647621658) (lf 119311441649815) (lf 119311441649815)) (lf 14093889002893308837950) (lf 8855148809891132719132)) (node (node (lf 65424633258023) (lf 141302814277682) (lf 65424633258023) (lf 65424633258023)) (node (lf 8523603999) (lf 1098987168514752562) (lf 8523603999) (lf 8523603999)) (lf 3260709) (lf 8043600158137004769310))) (node (node (node (lf 82209907429036952849072136) (lf 8855392017465150701620) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 96718788214909369626001440) (lf 1126029657402867720) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 13577380161132188794928) (lf 3506553)) (node (node (lf 52231030431771) (lf 9298140915524447191126) (lf 52231030431771) (lf 52231030431771)) (node (lf 14832738507) (lf 693632411296284686) (lf 14832738507) (lf 14832738507)) (lf 136905775554777) (lf 8043708236831480463376)) (node (node (lf 15906250925) (lf 909815645481811990) (lf 15906250925) (lf 15906250925)) (node (lf 14564384969) (lf 9224263834251578359834) (lf 14564384969) (lf 14564384969)) (lf 3219847) (lf 6862999529118679597084)) (node (node (lf 1107989974220062870) (lf 13557309514) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1056849) (lf 16375513138) (lf 1056849) (lf 1056849)) (lf 3309875) (lf 9371873817837565493278))) (node (node (node (lf 47832447049751) (lf 9150566945342316298294) (lf 47832447049751) (lf 47832447049751)) (node (lf 9445588753034933305504) (lf 1098960780235292684) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 66528305913909) (lf 3473791)) (node (node (lf 1319069) (lf 10804625416) (lf 1319069) (lf 1319069)) (node (lf 999913480378728590) (lf 9002920913168100835342) (lf 999913480378728590) (lf 999913480378728590)) (lf 69827243630651) (lf 6641539518842936737816)) (node (node (lf 7583703087) (lf 10805788698) (lf 7583703087) (lf 7583703087)) (node (lf 104576584825608357357895706) (lf 129749620244516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293449) (lf 9371783744745506291740)) (node (node (lf 9150418326558640242840) (lf 17249026170) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9445732885817342951584) (lf 9003056054142271029322) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342663) (lf 9150404808059149271080)))) (node (node (node (node (lf 15944059559947) (lf 9372062974519473537064) (lf 15944059559947) (lf 15944059559947)) (node (lf 12685107381) (lf 10334978056) (lf 12685107381) (lf 12685107381)) (node (lf 136905372803273) (lf 137455463252086) (lf 136905372803273) (lf 136905372803273)) (lf 3490145)) (node (node (lf 50029859676187) (lf 9150566947541339553850) (lf 50029859676187) (lf 50029859676187)) (node (lf 57729259986953) (lf 127550328553484) (lf 57729259986953) (lf 57729259986953)) (lf 69826975031351) (lf 6862900443329807499280)) (node (node (lf 1035927981531660455) (lf 91270269943820) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 761941) (lf 108861718052886) (lf 761941) (lf 761941)) (lf 114852675792889672658288700) (lf 9372026936926361485336)) (node (node (lf 64324987412517) (lf 1157533967026012198) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832853197) (lf 9076707902657212792870) (lf 14832853197) (lf 14832853197)) (lf 3408153) (lf 7600842271570151194654))) (node (node (node (lf 43433863553039) (lf 9150512897748741242926) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819325111) (lf 13288128520) (lf 12819325111) (lf 12819325111)) (lf 62129722466349) (lf 3539313)) (node (node (lf 119859250970779) (lf 9372081008709192351820) (lf 119859250970779) (lf 119859250970779)) (node (lf 12175328519691929477130) (lf 1126027458379579404) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 135805189939383) (lf 9150368766067990708240)) (node (node (lf 127555698237606) (lf 891801246435426318) (lf 127555698237606) (lf 127555698237606)) (node (lf 1108007568621101254) (lf 9076545766473557393434) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 2105473) (lf 6641584557038233780252)) (node (node (lf 101717107859607) (lf 141303619682354) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967070879) (lf 13556596786) (lf 14967070879) (lf 14967070879)) (lf 3211559) (lf 7896044219945569435678))) (node (node (node (lf 114361021759633) (lf 8043618185729653817398) (lf 114361021759633) (lf 114361021759633)) (node (lf 1564833) (lf 1126034055449444360) (lf 1564833) (lf 1564833)) (lf 1153054011597586640) (lf 3244411)) (node (node (lf 105014032031887) (lf 9150666044325327929434) (lf 105014032031887) (lf 105014032031887)) (node (lf 1695823) (lf 9076491716680959082510) (lf 1695823) (lf 1695823)) (lf 136905641107641) (lf 9150566924451595370512)) (node (node (lf 1360121175547961382) (lf 17248206870) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14564368537) (lf 9076843004048964386842) (lf 14564368537) (lf 14564368537)) (lf 3285391) (lf 6863008536317934354460)) (node (node (lf 3825541145) (lf 17248878696) (lf 3825541145) (lf 3825541145)) (node (lf 1827025) (lf 1126034055449444402) (lf 1827025) (lf 1827025)) (lf 3350935) (lf 9150566932148176764958))) (node (node (node (lf 118209782210711) (lf 9298276005921082507318) (lf 118209782210711) (lf 118209782210711)) (node (lf 1745101) (lf 909811792090447884) (lf 1745101) (lf 1745101)) (lf 136905641320661) (lf 5829855753602429288464)) (node (node (lf 319523) (lf 10804822024) (lf 319523) (lf 319523)) (node (lf 5436416017) (lf 134149948997646) (lf 5436416017) (lf 5436416017)) (lf 13946297033705294348346) (lf 7895918115857467949080)) (node (node (lf 7583703057) (lf 1157560354500165658) (lf 7583703057) (lf 7583703057)) (node (lf 122610245001371) (lf 1107994367903711268) (lf 122610245001371) (lf 122610245001371)) (lf 3211535) (lf 8043708243428550230044)) (node (node (lf 11585104751533025091610) (lf 111055640559624) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16577798375) (lf 134153975529546) (lf 16577798375) (lf 16577798375)) (lf 3293515) (lf 9150422822457658785832))))) (node (node (node (node (node (lf 40133852274697) (lf 9298059825442386935848) (lf 40133852274697) (lf 40133852274697)) (node (lf 16845856923) (lf 78068681129992) (lf 16845856923) (lf 16845856923)) (node (lf 15503777959) (lf 9224435013918372233320) (lf 15503777959) (lf 15503777959)) (lf 3195219)) (node (node (lf 963870386419859607) (lf 9298059835337991585850) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 179225630408775) (lf 1125984577425457164) (lf 179225630408775) (lf 179225630408775)) (lf 136905641074869) (lf 7895891089861657165840)) (node (node (lf 1315079681447600162) (lf 127554154201096) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 14027448465) (lf 8559982887014198624278) (lf 14027448465) (lf 14027448465)) (lf 1144052860663513306) (lf 7895963151853741735960)) (node (node (lf 11879686313) (lf 127554154201124) (lf 11879686313) (lf 11879686313)) (node (lf 1126020867820175514) (lf 16375513124) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3490065) (lf 9298140883638609985564))) (node (node (node (lf 42333143965709) (lf 9298140892434703007788) (lf 42333143965709) (lf 42333143965709)) (node (lf 16980091061) (lf 294920) (lf 16980091061) (lf 16980091061)) (lf 1117024664621465768) (lf 3228003)) (node (node (lf 50031738740763) (lf 9298276008120105762874) (lf 50031738740763) (lf 50031738740763)) (node (lf 128107668906183) (lf 137447141163020) (lf 128107668906183) (lf 128107668906183)) (lf 136905775538359) (lf 9150296708473952649232)) (node (node (lf 31338833174565) (lf 1318924) (lf 31338833174565) (lf 31338833174565)) (node (lf 1761367) (lf 9003056025554968707094) (lf 1761367) (lf 1761367)) (lf 139104664527037) (lf 6715326497336932417564)) (node (node (lf 134153036562613) (lf 1157559255793827878) (lf 134153036562613) (lf 134153036562613)) (node (lf 14832803997) (lf 135251071254566) (lf 14832803997) (lf 14832803997)) (lf 3277083) (lf 6862999530218191224862))) (node (node (node (lf 95668115996815) (lf 9371927869829187059758) (lf 95668115996815) (lf 95668115996815)) (node (lf 12819292319) (lf 1107996566926999560) (lf 12819292319) (lf 12819292319)) (lf 139104127393965) (lf 3211639)) (node (node (lf 120958896832669) (lf 9371909873022863589454) (lf 120958896832669) (lf 120958896832669)) (node (lf 14631420107) (lf 16509747212) (lf 14631420107) (lf 14631420107)) (lf 9372063017957162926262) (lf 7379517363785671557136)) (node (node (lf 12483674284) (lf 88520752660502) (lf 12483674284) (lf 12483674284)) (node (lf 5973401625) (lf 1098962979258777626) (lf 5973401625) (lf 5973401625)) (lf 2105599) (lf 6862963500321660567580)) (node (node (lf 135802505322647) (lf 13288874054) (lf 135802505322647) (lf 135802505322647)) (node (lf 14966972575) (lf 15570108466) (lf 14966972575) (lf 14966972575)) (lf 3391789) (lf 9371783745845017919518))) (node (node (node (lf 151738242007064) (lf 9371864823832450269238) (lf 151738242007064) (lf 151738242007064)) (node (lf 2105533) (lf 891790796242665484) (lf 2105533) (lf 2105533)) (lf 16577896691) (lf 3441021)) (node (node (lf 8191210140627843072142) (lf 9298276037806919712880) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912858300559) (lf 9224119712466432475150) (lf 114912858300559) (lf 114912858300559)) (lf 69827377979499) (lf 6641530511643681980440)) (node (node (lf 12819226791) (lf 747686059164614682) (lf 12819226791) (lf 12819226791)) (node (lf 8255152219) (lf 137449289236506) (lf 8255152219) (lf 8255152219)) (lf 3416479) (lf 7600896313666168111132)) (node (node (lf 16711622839) (lf 1108015261510713452) (lf 16711622839) (lf 16711622839)) (node (lf 2105565) (lf 129755660517446) (lf 2105565) (lf 2105565)) (lf 3506497) (lf 9150368779262130241576)))) (node (node (node (node (lf 1188989886728962057) (lf 8855401018067335692328) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 4094124061) (lf 82466727706632) (lf 4094124061) (lf 4094124061)) (node (lf 66528037642281) (lf 9224471042715391262824) (lf 66528037642281) (lf 66528037642281)) (lf 3342675)) (node (node (lf 84628054252200188107210760) (lf 9298086856935755857978) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 127007486189767) (lf 909818389160312844) (lf 127007486189767) (lf 127007486189767)) (lf 1117027414004367540) (lf 6862891436130552741904)) (node (node (lf 1324083581899038754) (lf 134151224066056) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 6107619413) (lf 8560036930209727168534) (lf 6107619413) (lf 6107619413)) (lf 1144052310303523002) (lf 7600878297068635340824)) (node (node (lf 16174686377) (lf 134151224066084) (lf 16174686377) (lf 16174686377)) (node (lf 8389369947) (lf 108862791794726) (lf 8389369947) (lf 8389369947)) (lf 3293461) (lf 6715371534432717832222))) (node (node (node (lf 9887797121270329483274) (lf 7600878309163263246382) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 4228341791) (lf 108856349179912) (lf 4228341791) (lf 4228341791)) (lf 7315742795) (lf 3178857)) (node (node (lf 10404369013426366930954) (lf 9150548940839411433544) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1663051) (lf 1098987168514752524) (lf 1663051) (lf 1663051)) (lf 136905775440055) (lf 7895963147455695224848)) (node (node (lf 57727112224777) (lf 137449758998540) (lf 57727112224777) (lf 57727112224777)) (node (lf 7986667543) (lf 909811792090529818) (lf 7986667543) (lf 7986667543)) (lf 14093889002893577470014) (lf 7822131141761518780444)) (node (node (lf 65424767508531) (lf 108862456250418) (lf 65424767508531) (lf 65424767508531)) (node (lf 8523604059) (lf 1044943972181000242) (lf 8523604059) (lf 8523604059)) (lf 3490079) (lf 6863008537417445982238))) (node (node (node (lf 9346855575561) (lf 8043618184630142189620) (lf 9346855575561) (lf 9346855575561)) (node (lf 499769) (lf 1108013059601661960) (lf 499769) (lf 499769)) (lf 1135039063399170220) (lf 3408249)) (node (node (lf 52228882915351) (lf 9150548947436481200212) (lf 52228882915351) (lf 52228882915351)) (node (lf 12249124504285802504204) (lf 5682272792713718054926) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 113643749955258445145505848) (lf 7527172381168909221904)) (node (node (lf 1417261) (lf 141297310908438) (lf 1417261) (lf 1417261)) (node (lf 5973286937) (lf 108861986488346) (lf 5973286937) (lf 5973286937)) (lf 3162371) (lf 6862972507520915324956)) (node (node (lf 1107989974287310998) (lf 1157560357452955718) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 761937) (lf 1099008059235991602) (lf 761937) (lf 761937)) (lf 3162419) (lf 7896134291938117009438))) (node (node (node (lf 30238650343447) (lf 8855401025763917086774) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450145) (lf 693636807732150284) (lf 1450145) (lf 1450145)) (lf 2007157) (lf 3359103)) (node (node (lf 270361) (lf 2105377) (lf 270361) (lf 270361)) (node (lf 122609439694991) (lf 108861181181966) (lf 122609439694991) (lf 122609439694991)) (lf 68727732002875) (lf 8043483061248158040088)) (node (node (lf 855780697969049742) (lf 891801247240732698) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6107521051) (lf 1098969576328445988) (lf 6107521051) (lf 6107521051)) (lf 3547567) (lf 8855274910680699322396)) (node (node (lf 12416524441) (lf 17248977012) (lf 12416524441) (lf 12416524441)) (node (lf 1777825) (lf 137452242026566) (lf 1777825) (lf 1777825)) (lf 3211591) (lf 7600878305864728363048)))) (node (node (node (node (lf 1812062219) (lf 9298239969427482083368) (lf 1812062219) (lf 1812062219)) (node (lf 4094009373) (lf 84665750994952) (lf 4094009373) (lf 4094009373)) (node (lf 1621361843598065704) (lf 9224480052113669275756) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3408225)) (node (node (lf 118759605141657) (lf 9298122885732774887482) (lf 118759605141657) (lf 118759605141657)) (node (lf 126458200129735) (lf 1125991174495322124) (lf 126458200129735) (lf 126458200129735)) (lf 69827109511255) (lf 6198817656675055681552)) (node (node (lf 127005338443943) (lf 88521021014028) (lf 127005338443943) (lf 127005338443943)) (node (lf 22683533398) (lf 909809593067388950) (lf 22683533398) (lf 22683533398)) (lf 68727329366109) (lf 8043618169236979400728)) (node (node (lf 1378133375436873762) (lf 91270270042150) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 8389369933) (lf 8707773021182350671910) (lf 8389369933) (lf 8389369933)) (lf 3293463) (lf 6862963501421172195358))) (node (node (node (lf 43431850270731) (lf 7896134300734210031662) (lf 43431850270731) (lf 43431850270731)) (node (lf 4228243487) (lf 134148203626504) (lf 4228243487) (lf 4228243487)) (lf 68726792478765) (lf 3457393)) (node (node (lf 119857371906203) (lf 9372026963314640552008) (lf 119857371906203) (lf 119857371906203)) (node (lf 58829979607051) (lf 1107996566926999564) (lf 58829979607051) (lf 58829979607051)) (lf 140204310323415) (lf 7895990169053459496976)) (node (node (lf 101166882300070) (lf 88520215789582) (lf 101166882300070) (lf 101166882300070)) (node (lf 135804250415255) (lf 1125984577425539098) (lf 135804250415255) (lf 135804250415255)) (lf 9445881521099733975230) (lf 9150296715071022415900)) (node (node (lf 65424633258007) (lf 141303082745906) (lf 65424633258007) (lf 65424633258007)) (node (lf 14967070935) (lf 1107994367903711282) (lf 14967070935) (lf 14967070935)) (lf 3309861) (lf 7379535385880762466334))) (node (node (node (lf 82209907429036952849055752) (lf 9298113875234985246772) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564861) (lf 16375513096) (lf 1564861) (lf 1564861)) (lf 13577380161131920359472) (lf 3539321)) (node (node (lf 86441664369572614550798350) (lf 9371927891819419615318) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15906480331) (lf 7305604285601620901902) (lf 15906480331) (lf 15906480331)) (lf 136905775554745) (lf 8855364976076177129488)) (node (node (lf 15906349229) (lf 1044923634303172630) (lf 15906349229) (lf 15906349229)) (node (lf 16711885015) (lf 111061009776666) (lf 16711885015) (lf 16711885015)) (lf 3227907) (lf 7379508363183486566428)) (node (node (lf 3825655833) (lf 17248632906) (lf 3825655833) (lf 3825655833)) (node (lf 106390194915959185433296928) (lf 16509747250) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326259) (lf 8043735266125826129950))) (node (node (node (lf 1252047979033067543) (lf 9298140897932261146678) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 14295867593) (lf 747682203089190924) (lf 14295867593) (lf 14295867593)) (lf 68727329169461) (lf 3506559)) (node (node (lf 1319065) (lf 17247076360) (lf 1319065) (lf 1319065)) (node (lf 999913480378695822) (lf 127552879132686) (lf 999913480378695822) (lf 999913480378695822)) (lf 69827243499579) (lf 6862900447727854010392)) (node (node (lf 3288703017) (lf 17248239642) (lf 3288703017) (lf 3288703017)) (node (lf 138003542139083) (lf 409636) (lf 138003542139083) (lf 138003542139083)) (lf 3178765) (lf 7527172387765978988572)) (node (node (lf 1531963) (lf 78066265194504) (lf 1531963) (lf 1531963)) (node (lf 23757406242) (lf 9224416983027188301898) (lf 23757406242) (lf 23757406242)) (lf 3424585) (lf 7379535391378320605224)))) (node (node (node (node (lf 42332338626571) (lf 9371765739143089799212) (lf 42332338626571) (lf 42332338626571)) (node (lf 12685107373) (lf 1098962979258581000) (lf 12685107373) (lf 12685107373)) (lf 136905372803241) (lf 3514795)) (node (node (lf 50029725442059) (lf 9298140900131284402234) (lf 50029725442059) (lf 50029725442059)) (node (lf 12101532535098593320968) (lf 129749620244492) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1684412239320891446) (lf 7600770206279531741200)) (node (node (lf 126455515512999) (lf 10804936716) (lf 126455515512999) (lf 126455515512999)) (node (lf 958549) (lf 111060741341206) (lf 958549) (lf 958549)) (lf 114852675792889672121417788) (lf 9372080980121890029592)) (node (node (lf 7852171315) (lf 1044926383820439590) (lf 7852171315) (lf 7852171315)) (node (lf 16980353243) (lf 127554489745446) (lf 16980353243) (lf 16980353243)) (lf 3424537) (lf 7895990176750040891422))) (node (node (node (lf 43433863667727) (lf 9298086850338686091310) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819325103) (lf 1098987168514752520) (lf 12819325103) (lf 12819325103)) (lf 68726792233005) (lf 3178869)) (node (node (lf 1946378253) (lf 8043744299713359953998) (lf 1946378253) (lf 1946378253)) (node (lf 12175328519692063694858) (lf 15838576652) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 9372063017957968363734) (lf 9297942718657935556624)) (node (node (lf 1044936280432255142) (lf 10805690382) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 999917878962077846) (lf 891797393312727066) (lf 999917878962077846) (lf 999917878962077846)) (lf 1056895) (lf 6715371533333206204444)) (node (node (lf 135802102669479) (lf 135250735710258) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038159) (lf 1098989367538040882) (lf 14967038159) (lf 14967038159)) (lf 3260711) (lf 8043618172535514284062))) (node (node (node (lf 3557007385) (lf 7896107283534492270646) (lf 3557007385) (lf 3557007385)) (node (lf 2105535) (lf 1126035154961088520) (lf 2105535) (lf 2105535)) (lf 1153054011597586608) (lf 3277179)) (node (node (lf 105014031999119) (lf 9298239996915272777818) (lf 105014031999119) (lf 105014031999119)) (node (lf 44535523139599) (lf 9529753614) (lf 44535523139599) (lf 44535523139599)) (lf 9445854497302812229816) (lf 9298140877041540218896)) (node (node (lf 1360121175547961358) (lf 1107974029086474262) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 16711885001) (lf 9224416956638909235226) (lf 16711885001) (lf 16711885001)) (lf 3293443) (lf 8043600157037493141532)) (node (node (lf 8120639513) (lf 1157560359734657128) (lf 8120639513) (lf 8120639513)) (node (lf 2105567) (lf 1126035154961088562) (lf 2105567) (lf 2105567)) (lf 3375425) (lf 9298140884738121613342))) (node (node (node (lf 100066162573463) (lf 9372062982216054931510) (lf 100066162573463) (lf 100066162573463)) (node (lf 14228750536) (lf 1044919782924828684) (lf 14228750536) (lf 14228750536)) (lf 139104664576213) (lf 6420151563962208682000)) (node (node (lf 417827) (lf 91270269943816) (lf 417827) (lf 417827)) (node (lf 7583965201) (lf 135249460641806) (lf 7583965201) (lf 7583965201)) (lf 13946306040904549089338) (lf 8043492068447412797464)) (node (node (lf 11879702701) (lf 91270269943844) (lf 11879702701) (lf 11879702701)) (node (lf 138003407790235) (lf 13556596772) (lf 138003407790235) (lf 138003407790235)) (lf 3244303) (lf 8043735265026314502172)) (node (node (lf 12685107355) (lf 127550328242184) (lf 12685107355) (lf 12685107355)) (node (lf 15638257863) (lf 135253487173706) (lf 15638257863) (lf 15638257863)) (lf 3342667) (lf 9297996775047603634216))))) (node (node (node (node (node (lf 40134926016521) (lf 9371846801737359360040) (lf 40134926016521) (lf 40134926016521)) (node (lf 1126004373065261210) (lf 909805195020582920) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1108013067185733798) (lf 134155988795496) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3227987)) (node (node (lf 117659959279767) (lf 9371846811632964010042) (lf 117659959279767) (lf 117659959279767)) (node (lf 179226167279687) (lf 108856349065228) (lf 179226167279687) (lf 179226167279687)) (lf 139104664330421) (lf 8043465042451602014224)) (node (node (lf 1368103) (lf 141302814277640) (lf 1368103) (lf 1368103)) (node (lf 14027432137) (lf 84672461881366) (lf 14027432137) (lf 14027432137)) (lf 1144052860663513274) (lf 7600842268271616311320)) (node (node (lf 11879686289) (lf 141302814277668) (lf 11879686289) (lf 11879686289)) (node (lf 1126021967331803290) (lf 16509747236) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3522833) (lf 9371927859933582409756))) (node (node (node (lf 42334217707533) (lf 9372026947921477763116) (lf 42334217707533) (lf 42334217707533)) (node (lf 12684992669) (lf 134148203511816) (lf 12684992669) (lf 12684992669)) (lf 1080992019110232232) (lf 3260771)) (node (node (lf 50031738707979) (lf 9372062984415078187066) (lf 50031738707979) (lf 50031738707979)) (node (lf 15638077641) (lf 909835981346619404) (lf 15638077641) (lf 15638077641)) (lf 140204444672231) (lf 9297870661063897497616)) (node (node (lf 22542605918217) (lf 2105356) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973401671) (lf 129752439291926) (lf 5973401671) (lf 5973401671)) (lf 9445872513900345000124) (lf 6862900449926877265948)) (node (node (lf 134153036562613) (lf 1107976778603741222) (lf 134153036562613) (lf 134153036562613)) (node (lf 16980353229) (lf 137450094542886) (lf 16980353229) (lf 16980353229)) (lf 3375389) (lf 7379508364282998194206))) (node (node (node (lf 113260302041231) (lf 9150666020136072118318) (lf 113260302041231) (lf 113260302041231)) (node (lf 12819226783) (lf 1126010965704917000) (lf 12819226783) (lf 12819226783)) (lf 138554573168844) (lf 3252619)) (node (node (lf 1302559) (lf 9150566958536455831630) (lf 1302559) (lf 1302559)) (node (lf 1679437) (lf 16778215436) (lf 1679437) (lf 1679437)) (lf 2039929) (lf 7896026197850478526480)) (node (node (lf 1425580) (lf 747686058896179222) (lf 1425580) (lf 1425580)) (node (lf 8120901717) (lf 1107970178647736346) (lf 8120901717) (lf 8120901717)) (lf 2105597) (lf 8043555121041219354652)) (node (node (lf 135801968320663) (lf 17248600134) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 1099005860212703282) (lf 778333) (lf 778333)) (lf 3457325) (lf 7896107270340352737310))) (node (node (node (lf 151738242203672) (lf 7896134305132256542774) (lf 151738242203672) (lf 151738242203672)) (node (lf 1515697) (lf 1044913185854963724) (lf 1515697) (lf 1515697)) (lf 16846332147) (lf 3473789)) (node (node (lf 1318945) (lf 9372063014101892137072) (lf 1318945) (lf 1318945)) (node (lf 114912858267791) (lf 9529868302) (lf 114912858267791) (lf 114912858267791)) (lf 69827377979483) (lf 6862891440528599253016)) (node (node (lf 11745419407) (lf 1157516374034399258) (lf 11745419407) (lf 11745419407)) (node (lf 6241869851) (lf 9076897047244492931098) (lf 6241869851) (lf 6241869851)) (lf 3449251) (lf 7822257242551085383708)) (node (node (lf 12416622761) (lf 1157560360003092588) (lf 12416622761) (lf 12416622761)) (node (lf 1810593) (lf 9076861042636729712710) (lf 1810593) (lf 1810593)) (lf 3522881) (lf 7379508369780556333096)))) (node (node (node (node (lf 1006739467) (lf 9150548923247225389096) (lf 1006739467) (lf 1006739467)) (node (lf 8389107771) (lf 10066509832) (lf 8389107771) (lf 8389107771)) (node (lf 62129453998121) (lf 135255768875116) (lf 62129453998121) (lf 62129453998121)) (lf 3359067)) (node (node (lf 119309428007063) (lf 9371873833230728282170) (lf 119309428007063) (lf 119309428007063)) (node (lf 127008023060679) (lf 11140382732) (lf 127008023060679) (lf 127008023060679)) (lf 1135041812513849524) (lf 7379400270195359711248)) (node (node (lf 1324087979945549858) (lf 137449758998536) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 185823505596500) (lf 9076545764274534137878) (lf 185823505596500) (lf 185823505596500)) (lf 2072701) (lf 7896026202248525037592)) (node (node (lf 32439284441139) (lf 141303619682340) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241869853) (lf 9002902911963730853926) (lf 6241869853) (lf 6241869853)) (lf 3326229) (lf 6862945487022662680606))) (node (node (node (lf 9887797121271134789642) (lf 8043618181331607306286) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8523341883) (lf 111055640870920) (lf 8523341883) (lf 8523341883)) (lf 8255266891) (lf 3309929)) (node (node (lf 10404369013426501148682) (lf 9298140907827865796680) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 58829979639883) (lf 1044946171204288524) (lf 58829979639883) (lf 58829979639883)) (lf 136905775308983) (lf 9371720687753653223440)) (node (node (lf 89464347826477860678565896) (lf 141304022384652) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 65426780905495) (lf 10335059994) (lf 65426780905495) (lf 65426780905495)) (lf 115457138711704186634616894) (lf 7895918118056491204636)) (node (node (lf 65425170161715) (lf 111061479538738) (lf 65425170161715) (lf 65425170161715)) (node (lf 6376087583) (lf 1062958370958917682) (lf 6376087583) (lf 6376087583)) (lf 3178789) (lf 7379517371482252951582))) (node (node (node (lf 44533509398537) (lf 9371864822732938641460) (lf 44533509398537) (lf 44533509398537)) (node (lf 499761) (lf 1126027458379579400) (lf 499761) (lf 499761)) (lf 138554371571884) (lf 3424633)) (node (node (lf 34636696870927) (lf 9372026969911710318676) (lf 34636696870927) (lf 34636696870927)) (node (lf 14027432139) (lf 7453160223793056235534) (lf 14027432139) (lf 14027432139)) (lf 113643749955257345633878072) (lf 8043681215233716191248)) (node (node (lf 59926403915789) (lf 891801246972297238) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120901657) (lf 9002902905366661087258) (lf 8120901657) (lf 8120901657)) (lf 3187075) (lf 7379481341585722294300)) (node (node (lf 1107986675685179542) (lf 1044946175029739594) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1056857) (lf 1108015258624950322) (lf 1056857) (lf 1056857)) (lf 3195187) (lf 8043708244528061857822))) (node (node (node (lf 47830836387863) (lf 9150548930943806783542) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105521) (lf 1044917583901540364) (lf 2105521) (lf 2105521)) (lf 68727597867093) (lf 3383707)) (node (node (lf 270353) (lf 134151224172660) (lf 270353) (lf 270353)) (node (lf 999913480378728646) (lf 8560199055398266290190) (lf 999913480378728646) (lf 999913480378728646)) (lf 68727731871803) (lf 6198817661073102192664)) (node (node (lf 3288719401) (lf 1044923634571608090) (lf 3288719401) (lf 3288719401)) (node (lf 8255135771) (lf 1125991174495322148) (lf 8255135771) (lf 8255135771)) (lf 3178761) (lf 9150422815860589019164)) (node (node (lf 16711622825) (lf 17248993398) (lf 16711622825) (lf 16711622825)) (node (lf 2105553) (lf 9076897071433748742214) (lf 2105553) (lf 2105553)) (lf 3260743) (lf 7896026211044618059816)))) (node (node (node (node (lf 5033287691) (lf 9372026945722454507560) (lf 5033287691) (lf 5033287691)) (node (lf 8389107757) (lf 891797393312530440) (lf 8389107757) (lf 8389107757)) (node (lf 136905372803303) (lf 135256305746036) (lf 136905372803303) (lf 136905372803303)) (lf 3440993)) (node (node (lf 17044376608779) (lf 9371909862027747311674) (lf 17044376608779) (lf 17044376608779)) (node (lf 126458200178887) (lf 108856349179916) (lf 126458200178887) (lf 126458200178887)) (lf 69827109511223) (lf 6420178585559972954128)) (node (node (lf 127005875364007) (lf 10804822028) (lf 127005875364007) (lf 127005875364007)) (node (lf 1744981) (lf 10066739222) (lf 1744981) (lf 1744981)) (lf 114852675792889672658419804) (lf 7896107267041817853976)) (node (node (lf 1482805) (lf 141298384650278) (lf 1482805) (lf 1482805)) (node (lf 8389369885) (lf 111061815083046) (lf 8389369885) (lf 8389369885)) (lf 3326231) (lf 8043555122140730982430))) (node (node (node (lf 25840603766799) (lf 8043708253324154880046) (lf 25840603766799) (lf 25840603766799)) (node (lf 8523341871) (lf 135247849472008) (lf 8523341871) (lf 8523341871)) (lf 68727060930637) (lf 3482023)) (node (node (lf 981886983952629915) (lf 9372062992111659581512) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12175328519692063703115) (lf 15570108428) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 140204310323383) (lf 8043564121643404345360)) (node (node (lf 1044936280432255142) (lf 747686058359308302) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 122609976533143) (lf 8707610884998695272474) (lf 122609976533143) (lf 122609976533143)) (lf 1153061709118423230) (lf 9297870667660967264284)) (node (node (lf 65424633159703) (lf 1318962) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967070927) (lf 1044946171204288562) (lf 14967070927) (lf 14967070927)) (lf 3326245) (lf 7527109338470707314718))) (node (node (node (lf 936845490254913678) (lf 9372026952319524274228) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1564857) (lf 16509747208) (lf 1564857) (lf 1564857)) (lf 111225898279994892218925104) (lf 3187075)) (node (node (lf 86441664369572614550765582) (lf 9150666042126304673878) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 130306960629963) (lf 8559982882616152113166) (lf 130306960629963) (lf 130306960629963)) (lf 136905775456473) (lf 9150512881256066826256)) (node (node (lf 129754989985965) (lf 1157552657650221078) (lf 129754989985965) (lf 129754989985965)) (node (lf 14564384921) (lf 127553684439066) (lf 14564384921) (lf 14564384921)) (lf 3252619) (lf 7822230220953321111580)) (node (node (lf 3825639449) (lf 1157562556744679498) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 16778215474) (lf 1827037) (lf 1827037)) (lf 3359031) (lf 8043744273325080887326))) (node (node (node (lf 1252047979033116695) (lf 9150666024534118629430) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1679561) (lf 84665750994956) (lf 1679561) (lf 1679561)) (lf 1675405039931916340) (lf 3539327)) (node (node (lf 1319057) (lf 88520752545800) (lf 1319057) (lf 1319057)) (node (lf 5436465169) (lf 129751902421006) (lf 5436465169) (lf 5436465169)) (lf 67627146502203) (lf 7379409281792660979736)) (node (node (lf 3288702993) (lf 1098966830100152346) (lf 3288702993) (lf 3288702993)) (node (lf 121510733373595) (lf 13288128548) (lf 121510733373595) (lf 121510733373595)) (lf 3244301) (lf 8043681221830785957916)) (node (node (lf 33539064487963) (lf 3355541512) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990887) (lf 129755928952906) (lf 1990887) (lf 1990887)) (lf 3490121) (lf 8043618178033072422952)))) (node (node (node (node (lf 24740957888523) (lf 8043618180232095678508) (lf 24740957888523) (lf 24740957888523)) (node (lf 12685107357) (lf 1107970178647539720) (lf 12685107357) (lf 12685107357)) (lf 132506789159081) (lf 3539297)) (node (node (lf 50031738724379) (lf 9371927876426256826426) (lf 50031738724379) (lf 50031738724379)) (node (lf 14027399367) (lf 409612) (lf 14027399367) (lf 14027399367)) (lf 1684415537855774774) (lf 7895918111459421437968)) (node (node (lf 126456052383911) (lf 108862456250380) (lf 126456052383911) (lf 126456052383911)) (node (lf 16443449557) (lf 9002920917566147346454) (lf 16443449557) (lf 16443449557)) (lf 114852675792886373586534460) (lf 6198817663272125448220)) (node (node (lf 4094074917) (lf 1157552658723962918) (lf 4094074917) (lf 4094074917)) (node (lf 14832853149) (lf 9224416963235979001894) (lf 14832853149) (lf 14832853149)) (lf 3473689) (lf 8043564129339985739806))) (node (node (node (lf 9961593105863934074890) (lf 9371873826633658515502) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12819325087) (lf 1044946171204288520) (lf 12819325087) (lf 12819325087)) (lf 139104396091597) (lf 3277173)) (node (node (lf 4093878299) (lf 8855401038958056620110) (lf 4093878299) (lf 4093878299)) (node (lf 120410416455883) (lf 1099008059235991564) (lf 120410416455883) (lf 120410416455883)) (lf 9372063017957968363702) (lf 9371729694952907980816)) (node (node (lf 127555698294953) (lf 17248141326) (lf 127555698294953) (lf 127555698294953)) (node (lf 1108007568621101206) (lf 1044919782925025306) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 1056893) (lf 6862945485923151052828)) (node (node (lf 135802102669463) (lf 141303753916466) (lf 135802102669463) (lf 135802102669463)) (node (lf 17114587351) (lf 1107996566926999602) (lf 17114587351) (lf 17114587351)) (lf 3309863) (lf 8855274911780210950174))) (node (node (node (lf 5704491033) (lf 8855337975369133785142) (lf 5704491033) (lf 5704491033)) (node (lf 1548473) (lf 78067741605900) (lf 1548473) (lf 1548473)) (lf 1153054011597390000) (lf 3375485)) (node (node (lf 122606218043535) (lf 9298276025712291807322) (lf 122606218043535) (lf 122606218043535)) (node (lf 43435743043599) (lf 8560036925811680657422) (lf 43435743043599) (lf 43435743043599)) (lf 9445854497302006923448) (lf 9371927853336512643088)) (node (node (lf 11879702695) (lf 1157560354231730198) (lf 11879702695) (lf 11879702695)) (node (lf 14564270233) (lf 129752707727386) (lf 14564270233) (lf 14564270233)) (lf 3318163) (lf 9371765730346996776988)) (node (node (lf 12416639157) (lf 1126027460996972648) (lf 12416639157) (lf 12416639157)) (node (lf 1826977) (lf 111063962566726) (lf 1826977) (lf 1826977)) (lf 3408193) (lf 9371927861033094037534))) (node (node (node (lf 117658348617879) (lf 9372080996614564446262) (lf 117658348617879) (lf 117658348617879)) (node (lf 1630279) (lf 10334978060) (lf 1630279) (lf 1630279)) (lf 139104664576181) (lf 6715299469142098378768)) (node (node (lf 10773132750418941878306) (lf 91268122460168) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 14027448525) (lf 137448483930126) (lf 14027448525) (lf 14027448525)) (lf 140204713140467) (lf 6641584554839210524696)) (node (node (lf 11879702697) (lf 10804936740) (lf 11879702697) (lf 11879702697)) (node (lf 1126021967399051466) (lf 1126010965704917028) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3375377) (lf 8043744272225569259548)) (node (node (lf 16845873339) (lf 98312) (lf 16845873339) (lf 16845873339)) (node (lf 15638257831) (lf 137452510462026) (lf 15638257831) (lf 15638257831)) (lf 3391821) (lf 9371783751342576058408))))))
set_option maxRecDepth 524288 in
private def p21271 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x185e1ea859d0ca2185a2d5c66f0b5520a632c8644904307e443d443b81f203f44c044378a96151c2a28437087623a240ec411102d201e2068806887710ec41444378a96151421b443d937e311c4d44437886e10f441345878a8a32442a588b90a8e22ec132826f02ae208421c898904d620744da456d8ada161a40ec1a30332213a141c28318560fd23fcc20501091d7e31083f48e27004c31ac3f518460ae22b4c5690c691b2623681a88b8709bc13581368abf15b42e14347868e1b241f583e506450d1e1a385490a8e152c2af842307ee122c135826503450d1e2a2854b10f2152443e855f10c6102c2a3887f068e276421c87f910391b262a2854b10f2152443e855f10c6102c1a3854710fe21a423787f910922074364843913b11b262a585490a8e12241fb84228abf1514389886507de09c4137805b0abe1b22389c54507d60f94138826b04ca09d443480950e26017c650455f8a8a152c43c854710fe10dc1a38923004a26ec3af434b87d609c41358094868f15142a4887d0a96151c223855f068e0d2c434827510c532760bd82fd08ad084e109851e8abf15141f2827104ca157c64e8ca1818a1d7a64ecc9d086215142a4887d0a8e21fc29d83eb04e209ac65281dd1941157e2a2854910fa151c43f83eb07ca11b4237855e994b08641cb84cf0a3e1934651c6630cc1328604a8712993f0fbc138826f00b532762a2854b10f2152443e840b10c6151c64e844704ea151c2a2887f0a9221f4434846f109132762a58547088e151443c854910fa102c431826b04ca09d40d18490993716a4326498f8cae1882424c54504d609944c781a9109126ee1f2827104ca0312424c849033226ea64cc26504ba02141034c97862a156600086090c62156264ac0d9016915be32b856e98d7315c08845c18b8231ac1434c9383420412648c54b0a8e111a647c41d09c132360c281348e933234107820b0e9132363a282170ee1322e12e83dd01c532261ea852f0cda184a378c03b00721bc2643c46707f132161ee83df04e5118e2a584628e0f1be401b87068bbf177c1294c819902094a641c465097d130626083f70989193e2b6861e8c37044c0e445678ace193a2e2c6630b8915ae2b5861b07a9171e2e386370ccd32062ee866d8cde19b22c8c6590b212dfe1b68b7e8b47191c2d149938842138248cc919122e09ca4c8c991132609ca049c0f501260fac1394c7f88d20fe263ec223034931ee1ff83f898f3088c0c28272812303d404846ef81e203d4377409381ea024a63bc1910c0d31d6323857c8a6714f429945a98cc616a2471c2530c6a18dc2f1465b8c8e196a454cc570219154e2a987fb8c460fd22dec5bd0b2718c42c947f984de09940ab405787de09c4137805689ef151c2a288a909da13cc27b88e28feb152c2a487fb0fea102c3fc48a98a8e151463a889f09d622a263ac4f109ca22722e8c5d1050931ce30885f098e330fc2dc4c6f8aaa168a46bc54b0a92235a2b1c5630b8131b62e0828918d7158c2f94c698aa6319e2f682888af719642bd4c4d81f631340884c4981f606cc624860a8ba317c430885be8ab717442ad8c658ab2000243bc54b0a92103c208887691af103c20888d698bb0ca4622c289062a17e62f686590c09064632385f8810b151c2a281910a1214140fa83f708ce11a4042454d8a9a0002305c0fb1889157e1918868810b041c12e826b039603ec2a489b913da27bc0d981950b9e174c2a9855f0c8a182c62e83250652271c14b8295010a0a8c61389db099221ca62ec9ef0a9615242a383eb07ba127418884c908de276c438842305460cea042c3eb07ba09c4135825d064a0ca419689c712b60bac0718095010916de2b185b69867152c2a38c52832306444dc4589800230cc082454f8cae16220c8c36301f6151c2a2819107ee141c0fa854f18b902b600880bd015931762a4854713da12242458317032e31722a7c3630a9d318e1948c508a9f07d4631831d0626180c2a7863d033a11da631c0fb18be0c7418986030a9e18f40ce847898c3102c4ed4c5f88e211bc62ec19318b7313c1894c598c22182a313c62707e930ee1fa83130c4f189c281c6310c11064661d846708d2140c0c844738546108a0c8c9ed18aa041c12e826b039603ec1b181910ab616f40a58159022106462a485470ba218240c884730625315e1fa85bb0cb2188a62ac1b313dd314e16a844698770f941ee838106c615242a385450a0e07d461d81ab036612fc4f74c51862a0654627c60b0c22174a61dc0fb0a9215140ca85d30abe182c18a8c3b064a12f261dc0fb032a174c2af860b0ba2156c2ac8315064a25d44f78329138e0a5c175893f002a000243dc3f518760652239c47308ea21ea626c5bb0aa6173c0ca4c4b817a01a2624c1111842173a623c1b112bd31160d981949887189c1fa4c418b9a30fe32b85ae987b066c0c945758cae15d2611cc230bf130ee3138c398c6217422aac6470aa9309661282bc8bf718442fd45578aa616ec08642bb857617e42ab8c378aaa0002612cc250bf130b661685ba986b0fd4314855d8abe15740004c338b5e195c2a6402f817a00ba618c289185f17b4616c5530aa315440004c2b8c4630a632c85ec984f25d41b689d4984b155c312c62507e9308e3238624984319642dd4c1f81f6044260ec0fd0321) (ReplayFast.packedGroup 6 0x4ac48541098cc200c412e826f02da052c455866100620974137880902da052c1fd8265040e21642e1810913b615243f041098cc200c412e826f02da052c1fd89a30212276c25d880282130f741f7866100620bd41fd89db0fe2042440087e3007600f4162805701621a52400c54b0a922002404c8b5111d1f962a5854910111e7640689a88d6b152c2a388bf118610e44114059806209c41f7826f106a1e7401c80590d691f8e45989c68fc31f8c41887e508161f82406c3291335200e2a4880d100522ee1ee83ef00620bd44f989c713aa203c44ac2df1129203e19489c6901b152440688d7101d22ce16f89d4915b26e407e89ef138e318c4dc487f81fa0652439c0d9193e0112330c661080627bc20283eb07ba0cec1ff83f70a92151c13582650346122c43f4803901a22b420688028b5f04141fa898f0b5d19861fb85470a8a22cc330893f07fa170c200887305d60b044f788b98802097413581cb07fa268c4dc89db036609dc3f84873880227bc1f283dd06fe100412e826b039627cc1a3c3471345204e2a48545012623842068812868f26e44ea80fb03660d1c2a4854706d621d443984e9092a314245bc54b0a8e024c46e84e91131198633088b58a8a0fdc2a388b38a0e22ae1028085134522a60a08448912f31b460f48958a8e151446188c509ce22f2446c5d1183d202e2a385451016209444b84e711292196195895a9043195c2d781009017151c2a288651125198649f888f0cc215242a2882101b2202c26081ab1376327c059804503ea056444689a2914303f443d488d989a26e2405c4bb1015189e4f183150856189a410c3fb0a9215141f283dd04ca097410383830296056441081ab09820c944f989a309ee2284446896a9143155c4ed488d86de22322abc0fb0a9615244ba81f906de0c5444c889b0c0a10342ab402b817a00aa410c26504ba081c0a5815907ba0f941c189f309ee22844cb882112cd19862a4854507d60f7433047e38a9615243f148a7934626e40d8895a914303ec635489f83f225c2410c0fd1041223e1f583dd138e21c619d825d04d6072c2a389f3134627bc4dc80fb03660ca41a3887109d2211e2738c509037206c42389cc90370ca440d488d81f6217a441c15918991986330833d098121fe1f583e5064615244ed89c713da0ca418e84c91199211e1968950901b152c40647f3892e314221ec7f3129210f40da89969067201c2a58549102a13a43fa88a10822220a40ac54b0a92151c40a481b8656257a406c80d11ae22aa403c5490a8a024c403881b081e22da418c40d081e20ca3f1c8470fc61044418480b81b2202a43ec0d9010d21de15f844690c3036405d44ed89da13cc014485f8c4e0c523f8c54b0a921fc443b885f081a21823f9c43d036606dc4a6464d933e193462689b28fe3152c2a487f10fe6102c3f5487998ae043a405c27107d609ac04a807c901321b43f7840d10dd2006404880b0816200240dc5490a8a201c40d486981b2012a407c40b101d219646984e911a918ae31583f4902b239440a8411116521661f783eb0555209627a84ef00511e7e3cf88cb09d223223cfc5470a8a222c44784e711191ade40f84e9104915f607d88a88aab1554350803d0d6d155601c803b0f3d01060648041000215542be485788fa0fe2413c3b90a710c1e183839b07e511562a18454902f05cc22947ff8a8e07ac24184dc818b03cc062478b843214723c3c46908311dce0008c6f015116162348506805300a42a3854504e20fac1f2826b04ca03140d480950b0917062e0810e8e3b059c0a5471b8e361d2a2c2c5850e39161e2a5854907fa11ca2c2c78b00ba21622b2c61d0b0901460bd82fd00a110de232841987f60fe213dc41907f100a62b2854507de0f94138826f04ca031413d8587086e016c01444378a96151c21b85868e7311941fc45658aca09ee2a4854704d609940d1827b09211a4e34987870ee6029439c46938d261f1404d889e8f130bac162474b8a8e1514284471b87ca0f741c046e191c6115a357c0930a921514453840d0ffd1a4e04f80990fbd159613782650ac900a6370869300521aba370c025004e1d2a326c99f13ba06cc4d940938a9615141f2827104ca024c0628788886f113421b89228acb32440ab40938a9615143268093119d0d2e211813e812715142a5826f04ba0994135834b00d6024c38d83ef04e2016c3708279116a001447a80250aca161a330c26b04ba072420181cc8acb152c2a2827b0c9a233a1a5c5470a8a152c4748219072e1524473853b04d609941a585650cc2205c21882130a3e1b2442b481790ca152c2a288270c9a205c46782751169209e2a2854b04ca09bc0ab882707de09c4011886890cb152c2a2826f04ca161c6488157104e10dc01489228c9b152c2a283eb04e209ac02f864c902f15142a583ef04de09c402d86e107d609ac47a80050c9b025438d434b8a8a152c075854911ce0fbc138826f0b361934432885706961c6c1a781dd011a016c3708003102e14ec137826b04ca06a409f846d0812133a434c05b0dc121962a2854b00ba0d2c38d48638a92151464145e184a602342f0859d8ca21672427c5e104a520762ce86510b05175e33785d68b4318742d0421388e2084a403c54b0a8a201c205881c900f152c2a2880711692126137826b027d)) (q (ReplayFast.packedGroup 6 0x262c1b582df033621422a9c3e507ba0dfc275827113e60fac1ee833d07de0bd44ea893f10ca2252138c3ef07ba09bc1328167028e09c41778c3302ad141664f804889d704243d1826f04d604d2088c11109d627cc1ee83ef05ea0b0416a82c506c61fe421d867910bd13ae1f283dd06fe0fac19d89ef117624fa088c5bb0221042608489c6897b07d40a6814888eb059c025410988ea042402c85490a8e15141f583dd09d611a42ab8505097e12f40fa836303560c9419e81c7132e13b607e8c5089d718241ee83ef0aa60bd423a89f3137224fc275832509da17b41b182c48bdb03f4619862689db1f8c4ea836b188913ae4dc80fd13e615242a284c10356071c2758865104a13b442f455388ea0164304816709ee052c0d581c703ea13aa278c2c50162012a275c9f31372219407e8c5110f613c4275802888eb17b42a98475058a0d8c31189f306fa26e433c8975127e03f418a8645802a1562311c47504e2182608489a288eb01641ee83ef05ea0b6c23a84f70356059c0a581f50b76151c2a289db13de26e433c88ad01fa0d8c0ca85050b9e119c32c89ed0c8a19822ddc1670296099412e85bb040d11d6084899f08ea265a2f6c1090aa6268c4f985c393de151c2a2880f0b8624fc3f18c4506c61e7461345c387de0f74177805902ce13dc2e1814b0356309c0fa88ac8b870164135825d09ee16140e6427184e20fbc137816700b601222ddc05904d609740b384f710e607322c2c16710d1154e1f583dd0676138c08489a3137227bc33c80fd0aa61614405814b06c6059c18a893f0c12249c318800f18c916164dc80fd07de0f74135826504ba07d41038585035607346288363058a0bd40b388728b0b07d44dc80fd00b20fbc1ee84f705ea0b141b180b118a2021c34a455381fa138c2a4854507ca0f741bf89d510160dac0fa88d10fe6235227bc16702411316102814a810b02144f9444d881e1fd2088c3eb07ba21c2084c11100b20fe423489f3138e044402c810907f211a408385ed07ca0f74137825d089a052c0b684f7058a0e0c06c84c489ef052c0ac80fb05b616ec32c862307ea152c2a384f710ee1fe2226c1070222016408483f908ca03ec2a383ef07d609bc13589db13da113416d82c506c630cc4f186270a2204f4155890b050204ac40244c5993e011a226c1110212041c4dc85ed193207d407d85490a8a11341628363188a0c9426081ab10f630cc3fc444d81f6152c2a383ef07ba0bd406c89bb193e02d402282bf02b2050422685bb0ff2154a084c4c5022204244f985578a8e15142c241098212131608889db020e27541b589b907ca0f74271837f07de0bbc2f684c50c9a1f8c49f814b02b221842a4854512ea155c0fc85c2898b016408389d506d626e41f283dd09c60dfc1f782ef0bda03ec2a585490a8e1514132825d03ea081c3cf87e3127e21a40ac8141189a11240d584c50c4d1e7e02c85490a8e232446383f918be11944f6464d8a8e15143cf45f198aa26e2088c3eb07ba0cec083826f04d6097440081cb0c9a052c0ac816d10fa271c07d8107087a04442df86110be2097413581cb07d60f7419d8549103621bc2a5886d18c20a1a326c10707d60f7419d8085138e052c0ac864d13e60f741f280850706152c2a484f710160ca44bd89bf03f20dbc44d8899081a15f2400c1071932081444747f98856278a3f8c3630585197661485ce898b0c9426245c3864a170a2f6c0590a9215141f583dd04d609740e4833d098916ee2a485450bda16ec144865d183d1e76102850888eb26a407e899b0a8e15141f583dd06761e7414485ed0cb2173c302831506220d8c23a819303ea209428489aa88eb0c5c2a48547032e12444d284c908ea23623f2c05907f11f8661782848c9b278432689b28b5f03e42d747d3865e0a223d1c0590a96152421246d18f4600e435d46b58fa600dc36c4041802a0102326c89f0c991986264849c8cbb0c940d584c08c930a2424e85ef068f18c4324410581f2041208bc6310cb9016608b826b00b20ff4202826f0279045e02c86b50cc200c4202825d04de05b40a58117064a100413589ef13460cb44ad81cb193208144f98087117202c416083468d6b0164202826f07fa09ac14681370d6a016208bc059080a09bc1fe826b026e045c02c828f0d6b100420283fd04d609744f789a313b6072c4dc81b30fe1045e02c840504ba10041fe826b13de268c4ed81cb137206cc3f241098ff227ca02cc3eb07ba0424201833b0cc200c41fb85470a8a09c41f281170a0e14141028381191619e41ee83ef0cc200c417a82c107fe016408a88008d2b27bc4dc81b512b50166330803100b2015c34a87cd006e1b4208bc109080619e40848117029604541f583dd08060cec1ff88590fc1045e0848403022e19e640789ee822f0fac1ee810908060cec1f7866100620bd41ff854b0a8e19e408b81150282112435a87e30582200613b87e19006276a35ac5490a8a231446088670d6a125c4f3467984ca097410381f507d60f74084840306760fbc330803105ea19e43f182c500ae02c402c8695807600f434f46798a92151c2a288c50cf2230446189ef137227cc24b88468b8713040d58c4c821320241fd85450a92042419284c103561984018825d04de05b40a581f5134603ec4dc89db032a173c32c85bb021e) (q (ReplayFast.packedGroup 6 0x151401488e108e211bc62d8c1c80af01e423489f306d60f9415683dd06fe151402b8c9f0dbd015e2a3854b088e0ab403c846913e60dac0ad89b9085e11944f683e507ba0dfc163854909d201ec43f86db0ba6015c2fd850505b60ada0adc3e507ba11a41bf8547193e1b72084c5490a8e15144228841108601ee274861480f30ab4476854b0a8e021421880590a92151429d83ef07ba0d2c179893f00ae161c0838121023a0a5c19288c700d601e403d89b902b6042435986970d7a1aec33e86b90d7e0b741708239069e05cc2288409109105ce07e86330c7219b42b5852d071a13a462841098862151c2a583ef055a0f741a582f3127e015c2c38107010a01640908297118e01ac03c807b02b623b42a485450a76042416e82e1007a19ec35186a90d4a1a9c11b81dd069e144a084c4310a8e152c223844907de0ab41ee834b05e624fc02b8587020e021402c8121052e231c035807900f6056c4dc80fd002e053416385490a8a1b5434e86d70d061b640b981dd069e04242cc808d0c7e249a084c2390211144e0b986110c6618e431d866d0a25056e2a585450c26168401d86b5046e05c401b87d105fa114c31981098212056a2d0c8ed0a9615243cd82dd0da200e40ee834f0f4205ec22986390b42023402689268f37152c2a485470a8a14ec41f8839107a20ec17e817b08a618cc31c863b0cda1e6c0ee834f076608e4289c1950ad6144c29648c784d609740e6434b8a0a0d2c2c3c54b0a8e11240a680850b0e276c4d1898b118e234608088cf8b623084087434b80b204741a5808504de09ac3fa813e869702142a580590a9209bc135828b0695233602d8048919730b408748c98c2215a433948c7825a242a462c8c5120e04a448048c5824e04b44cf48c383ca137a071c24701c5230602388bf8302016a45ec329051122ee4ab895504e51a5619686948af315e42fe48b98a36328c2ef48b58356047a459c1b3021d22b60db810e915706d443f489f81c2012a44ac22302fa09ca447c1b3021521ee0d98c1c90ef062422f435780fa0d5c19d4817865a205a439c329050d21c6181829290df3204296486d864a0a52432c1b50c8d074e0f284dc839f074c12b81ce90c7126420a485f83ea182a42cc159183d2146095810e908f30fc404483587fe04cc0dd811e90630c0c22f4827853209f2411c1310239208618e831090370c5c1894817836e01da407c29f052520361fe82a30525202e18282ee9013049c08047f587fa1fd2402c1b7183d200e2c88076900316b412945d98b5a17623fac2a305291fce1aa84dc8fc70d8c18a449d83363072208c49d0822043a3d1c6270a591e7e14d82868f3b0db43c5c31d06251c1e26484768de317e41884695811601d42c98c648cf3174c60e466f83c20732331cc1d00c20c42330c4ff07f100b6026802c8cb30b7c6184657825a0402328c32505b60a5a327c36d05260a5416d8325057a31dc310464d98b216d2323c1990c6d191618e819d0622313c60e463f809a30dc2bb802c8c7b066c31bcc1d0c633104082462d83321622314c8290939189e2b586748c470b2415c462186da0c5230fc2df05111876229861b8ad2177230cc53f1949185607e8c5e8c271bc438346118a86205a307c53f0f15084e2a082128c131524647460183ce31e22fbc1e10c3514c62a48992899f150426744cd8a821332061c0eb018514be29e852e8a5b14f429845198a7a14b2265c5410995040e29f8518820303e408040ff81f2040a077c0f901fd0156077805488a3150c22844578a86115a046c0ed0119146e29f851a8a3f14fc28f45178a7e145a28ec53f0a39114e2a184528bb718742fb45ad8c3a16b2000c5db000117562ed85d48b2f176c2cb458f8bb6163a2bcc5db0af1165630885948b1b18442c645738c2215ca2ffc6370c01172e31b85ca8beb19442fa45ed8cc617fa2f4c66f0c1d179e318863e8b4b18c42d2458b8c62162a2bbc6470aed15c632c85708bcb195c31e45e38cae18b21fac62907e90f5630f83d48bbb18641ea45c98c2a0f522b0c61307a9094e2f2825281d3178c12940018ac2000206ac0e901a9014e07780528b8703f461e419381fa064a087c0fb021d042e07d810a821b03ec08640d781d2035a2e0c545104d014607780508b77150c64e455781f2324a2a9c1e7191914e60f38c7c80b703dc02d40e581e20392070c0f101c111862a5846088bf152c22f445d8a96117222dc54b08b5025607a80948a57151c29544e18a92138229bc5450a71137e2a484de89bb152426e40e381e2038a29ac5450a6d14a62a285348a4f151c29444eb8a8e149a21ec25307aa193c2f3443b87ea208431044258bba094a0cac2530bd2179a088c0d9008d042633785c8810b044404284690fc902164e381090222021421d83ef07ba26e433c819505ea24fc162836306fa0c543228974832b016427b871d035607d4628819506c6173c162865905b6319a138cc290b61042604285c3022102164e3811104ba09ac0e583eb07ba0cec271810900b2152c2a4826f134603ec0428205029605b4211842510fa0a64091881b087a1702088c9c7021201642a5854907de0f74275827105ea04441608277084506960ab8146822327cc02c811109d6154c0e3886307ca0f741bf83ef04e20bd4132826b034a26e44ea893f13da) (ReplayFast.packedGroup 6 0x18c231fc0f701e203cc07a863e8d3f247c007893a8c7f18fc00d869e803b03dc079801d0d9a006c3ba46c181ee03c417580468d1f0664318c63103251a0647b8127128915c610c851a8ab7156c43f402181ee03d43f5870b00061b12006c26901ee03c4079826d01ea23cc006868f0e521ba4045800312261d0403e8135022601142b8874e801b23cc01088f304d203dc078826304da03d4006808b00ba244c03e81a30d821e9c3f38135022601144158571806e2442006c8f30d6a09a407b80f104da03d434087030dee04d400685710aa200cc36b89108043008412d826d04d2098c48c80f5034624740cc8708804309a407b826300ba000c0d186c0803b03dc079801d00421a3a423c1e3023d21160f381df023d210e1b78314873f036443080b3073e031234fc69f00da1a12420c17b05fa115240ec1dd069e023440e8052907f00dc11a80d6907b07840bf8113027920ee0ee84ca86b30d641a882948d5f0bac16046a7861621c4230418383061abc18586a69073100c63f456f8ade002a0e0c1c1024120ce1958310904b0edc17a4649898e192240ccbbb05be2ec240ac527091d204e403853490230fec04947c5874e1f12403c2490482052a36dc2430db51ff612483c28ff314243f4c50d08ce14aa3e2c3f30f8a149a3f2c2c1058a0a4c14b8307876a0c1a1e0c3c101c51f8e28884788fa301ec28d43a987520312185c30b08c11f1611081488f43086c0a443c3878614da3cdc40502411e5e045800c8f2b132435484148e970dac15e473b87fe321a10ec14b043a051a390c1fd0166089c0a4430786a60c1a15ec2bd18ee0c5238dc8c3094a0fe20ffc15503fe052238cc2d3054209aa389c405023a07840a5823b0dff052c0a386f1830a087413246eb81fa03e45ba46df8626163c30646dd82321b6e11d814a8db303dc07886d782ce011236ac939001e2472368c3630d7f0cac62246bd85b6011a35dc127021a1ae642385b88d6b03f407c897e8d6703dc07880f50e321a1401c86fa8d5f0c0c0c184608d5331cc31746a7880a0a4a300c3bd04d508fe19280890356020a058c23f077602c40704371885e0dc415e45c5830e055a2a5c0fb0362232a0c0c05b0302051a2a3c1d3094a12b41fc43d187960f3c1e884e9045e22e2298c1ef0a6115162e2815083b3076423884ca88b70b5416043f38452111429341f186c207c404a43eb8dfe1fa402f873a87cb0aa4214402980522252183c029060d09ce014860084d700a41f94265805209ca049c46108b6060c042c153028d01660148147023a04840a981e104e500a602c808507f200a423489ee8053021402c83f908ce27b44dc831d0a8e02142a2826503ea14241b183130a0603f401489e318860674189860d0baa180c2f28c1d0d0611dc219849701250996042802913c603f402c83f908ce152c2a383eb07ca09ac132819d032630e46218323034e0c74429843310a91a960fa814a810b02144f980290ff2249c4c5814f131626e40cc85ae8d4711443ee469d81361dc234bc00f0ab91a0e23c831318b2190233ec64d062519161d98239191105060a083f88c7f1cbc03686ea8c6706ac19286448c5b1de43e58099111118563908797013e1e52309c0fd0c59184610281488be303ec43c457b82560432289c78d0fde01bc38044b38672072a228c89d01321e12226c57b007d10ee621840f987230721f7c159028d0f763dd87ad00e21bd2141c4e70f8909be63485b084bb12541414173892614ba0a0c469067d02164f180298a96151c0148c3308a20a642f8808513a205cc4eb844902822124403840f106613a422640858c26021401483ef0c2230cc1ee82f305b617c42a5854707ca21246488449058e0504289825d04de261c1bf84b284df02141f7861118660f7417980290a96151c224814d0be2059c30988c501f210ea12ec26f04d6099412e8991125e03e438945138052152c2a38449028230cc2894613810a00a41f7861118660f74179854b0a8e10bc22489f30282144e289871a8a9304a4086440f853215242a38815081e102c40c461188a20a6402c82928be3114414c80590a96152421145a1834203fa2c3cc5b03251146228817398660f941ee8173070208141f28c3307ba0e042c38513810a00a402c83e504ca144c14980c5008602ca2c3c085186601641f783dd05e6144c149453b82520404282cc710219114622889f2896712cc282445188a2144e13b8c908a0b1abc41288128967152c2a485470966209427388a3114a10343fe44b38a8e22dc259840d102213a43fb44b38a92151c46f84e911351146014854b0a8e12cc224814108a112ce2718c330052152c2a383e507ba11240a0837f0965114641285470a8a1142259c5470a8a220445884e9115d114644384e711090d2e378828885c30ca418a42dd8fc60b1211bc0c5016905ce014854b0a8e22a43a5415b8ba621fa084c0150ab900a601487e480f7328c2e4407986d60c52016c00f0059015e007863e805300a461989d48053021402c8029035604844d181ab0a9215142f888a706721302014c2ad0862152c2a483e507ba01e4249846908ca27cc1bf89b913da0dac07e810900ae00a411b815b09d201ec62888db07620bf4464853282b708dc249854b0a8e21d446e84b305fa234c30883b10c6619b429940298a92)))) (q (q (ReplayFast.packedGroup 6 0x26407b80f10d420fc4136847102f614e622f87d888e3014404c811501ee03c4350820d068609741f680e7032a094c33585650b1e1f2429c87ab08e21f6c298846d09061254243c51b0fb911c6028809901e214e43d5834301ee1a840738115041a094c2b2858f0f9219c43ec81950cd6098c1f384710a56121c02f87d48a73014402e834288e30144106809904ba03c407984950fba183c28d8471087211b43d585390c2919c61f8826d083e118a2c7c00505f6146605e8054822b03c42a185410fb2229c3ed4051868603cc13183e700a21e1429581150993120c24081f78eb201843be411587ce098c07980510f0a149c295846701e21cc4116834307e209b43c184c908c61e0428c858f03ee0fe408a8743081a26c208ac26904da04dc08a814a8b1f03cc07b869102f60d3c0ee854108da0f7c073825b032a1954449451981e601443c283e704c614563f4852689930f9c13185270a56119c28681d987be096c21b853680a303c40798731045a03dc348834307e2083c28c878300a21024338834f03ba14fc079826901ce098c0ca8655099e11b423881a70eb1014628781dd069e0764284853f01e603dc34883df01ce0fc4136825b08c61e040bd819504a619542b2805111161332028c66b0a1e142412e8051020613244f2846f88d2142a028c0f304da0fc423187810cd6195407b869105fa0d3c29f80f10e62097435a80e70866145428d83d508de11c4068862b00a2163c6254515869e0f7c12d8515112720ec445c4930a6d076629f80f301ee1a44078873104ba0f7c07383f104da096c4f481d90a521a4c1d9888b0812118c3c0817b10dd222e07880f30e620ecc29f80f70d22039c43b878102f60bf40ca843d0caa1454267487787e209b422f41d98a7e03cc07b869101ce0fc424981d90812133432a81950ce305dc0bd874710ee1e020ecc49304ba27a429f80f301ee1a4407383f104da118c4ef878102f6103421c81950e861d1c32a84cb03b211b429c87588a33083c29f850f01e203cc398822d01ee1a441a1825d07da09a407383f104da222c28486931126118c26f84e10f02124c236817b0a3219c433b8ca3032a146c0eb83910eb222a6242877c9127097407980f70d22243c00280030eee10843a1488b8a1e0fb41ef826904b6222c29484dd08ce142a445c50f01e203cc398834304ba03d425084ab09521d74040806d0a16258212ec3df04b6138c29a825c8dcf03dc078869b02f61efa35bc0f101e61f0404d876e8d3b03c4079869c8c4f03c407980f50dce026c37a4533817a0142272c78301321f6a24ac099072e1f721a1c0f101e603d437e80990dd909761f3826309c6149c07b80f101e60fc434988a511461b2c12e817702f61adc43b889884bb03cc3b583e704c6138c293889d072e086407887bd076608e407a871501ee1b2c29e80e707e209b41a18253032a19dc32a85330926189c44c84630812097444d841b11020bec1a6843c84bb03cc3b583e704c6138c293889d072e139407887bd076603d438a80f70d9614f435a80e7092a0d3c449856b099e0bec17b851111020974445828b1385189e07381950c7603d438a80f70d960fb413482fd108210f4204834f09be226a1a1c0f10f7a0ecc11c80f50e2a03dc365853d07da09a407381db03aa07740eb87f710b6226c42688a711320bf445484df10e2124c25788910a66224c1a18626915310242108455110218e41a6856a914f0fc4136841d08c5200603681d51002035a452c0f101e613d427486a2914703c407984e70d3b1a743e1489586522082444c35904d5221e124816d080614da442c17d02ad15662ac831290f3168c055487582ce0472438c1eb090a138242ac18700b5214e00a800086430c7c190826a90930b54161482b81f60002403c29506020a5a21ac0f90aae06841fa843508f11fe611181a28fd711a428647e785860bfc16247a788ce1484285474186061182374cc650b1630e4034809f03251a060b4816104c917660cc85c1820a109e25e8192861f162c2d942bf88b60edc161427988ce14842858507049217020fdc2550406201c3fc40d5845a07ec2ec80d4801b0f9c07980f107be00341c0813586fe0814059401d87fa0a8c213400d86c61d0415f801d026a0f9c1f6831705b609a4131826d04b61e9c13c8323001a0c3c19586cd11ee10dc14d88ba826b096c13680f304d2098c09a8919003a03c407a83630d021d3c05981f50daa06640c985d318b20c54192832b00fe244a340c13501ee007413f874105b60fb41ef80f101ea01140ac868100fe01f4192833b0356071c44b891a8d0304d400e874105b60d8c35f8912826b1d0400e82db06c61ba43d380f701e21b5c134826d026a03cc13180f5034631141958947128a252c340819907d51e9e07880f50fce01fa374c0f101e603d43a780b30daa07d437487a68bf3053c080430f851217e418747e7864a31123d3c00f04fe0fb41ef833d12620cac31f84ec8eeb09a4131826d04b624640078934803b27143a082bf0d5e0072259c26901e2096c07a807d096601fa3a7c74f001e005448a474f922200444994741803a03dc0788046803b007449e4709983e21fc381c1590d4900760078924801b007400646f981e203d437c80710f991ba603e807f03560c9427646cd86520cac4ae46c5833a) (ReplayFast.packedGroup 6 0x1c5420e87f709df000c48444e587e209b4268846089970f7c12d8529094e1ce2228c09d08a2226a258c09d01e203cc351446387da09a413183e700be01740d383231095114607880f309c910f604e80f101e6216c3d6809b0eb510e607880f500fd10ce20183f88787142c284846907850f4607b80f10f9e1b4c01b883686e7245402688f8850705ec17e861c84bb17a42d341d9871a13bc1b9411587be096c29a40b7816e13bc27487de816f0a0c3de409d81e203cc05b897280a303c407980b712e603c40798051013a029404f80f50dc60f7c12d811503b214dc25a84b701021cbc392807112b1045612e826307ce0f44295811507ce098c295878487a310cc0798051013a029407b80f1013e1a2443b873305fa05ec2a180f50dc60974073846d08721cdc1c6820f0a3619a42b58349068a0d3c396872f0e6a121425487230d26075c1e8443984c60f9c64385268867014404e80a501e603c404f83df04b60eac1d6872f087a1a4a069c72d00c21c8a04ec0f701e20fc413680d30d36027417e845f0f7d027604e81d984ba098c1f3851502290276028862708721adc1a781dd03b203c407980d30e4e02741c7825d0d6a0f7c073826307e20f9c136825b08a215ac329866908be14dc3df8493099611b4295869d0c1e10cc61a44558ada1462228c05101e2034c1d587bb07be096c21ec537096a12c41fc443983b203c4069805101e6114421e843907560eb43dd84a90d25076607880d301e6098c1f883e704da150c29e853f0f7e1a4c3e1846303b214aa21ec0f101a603cc39380510c4e0fb41a4834d0f721ed42b8843d10e214ca21ec43d0dce03c43df845101ee1a6c20484210f1e000c02a85650c7211522b8c0f101ee1a6c0798727004a09d43db443d87e209b421e445181e203dc34d83f104da0bf417d87bf0f6a10f620d84628873014407880f301a61c9c1c780f70d36189c07383f104da15ac1ea86690ada10e43df8463114e106c3c787b502f2163a21cc05101e203cc0698727071e189c12e826307ce10f4236852b0d3a183c21c84510c2914ce02e87a488a3098c1368156887b03c4079872704c60f9c2b887c30a560f3e240839380be1ee2069c0d307ce098c28a80d304ba045628489f081a703cc028809b07e209b4069845f0ed9034e028809b01e6034c3a680f70d1a0ebc31383df04c60f9c12d85370a6a0e4c24984690d6e0d3c1e7838d0ee214ac2368115107612d425b864b0ed21d6c2d58073107d034e0698051075e026c31383df01e6098c1f3826d04b614dc29a849308d20e4c35b834f079e0e343b8852b08da045441d84b5110e12dc325876900621d6c2d5807301ad0f3e0288627069e077407b80f301361a3417e8543075e039c13183e70ad6194c265846d0a56142a1c9c0f30136189c07880f5095612a43ad808100da256208ac0f304c60f9c1c683890ee21d9c42b852a81a703cc028809b01e208e411886930f061d6a028c05107e209b41e780f500a21c5408a889b069e077433b80f30ed603dc36580f10f7a039c13183e702f60bf410884510a56034c05f80c081a703d438a80f70d9603c43de80f30472033c065823504621a4c40e882f10b60764001883d0fed030606982fd02f6030421e40d382f6034a108c17b03ba086410880d381a6034412985650a65084610c839705fa05ec1a781dd087a0f54067856d0a65045633b805101ea1c54079876b01ee1b2c07887bd04ba0fb413480e704c60f9c108811503b607540eb87f710b6213445384ab11321a4c17e83b3072614ac26e853108a2124c4408397069a19121c9c0f50e2a03cc3b580f10f7a039c236848509062244228839306921f4233bc05107e209b42a183cf88be226208ac0510cea084408a80f50e2a03cc3b580f70d9603c43de825d07da09a4073826307ce09b412985df08e2328c440805f11220f3c29584e108a2106c1cb860f113210e40ab881e8ceb03c43de80f3047208c434984ab10b5084607980510ed603c43de826307ce084410c884d0fd21142338c05f112111c62b2858e879f11b42408451072e146a08ac0f70d9605e40bd87f7114e2262028c25d01ee03c407380f30686014404c820d0d4204541e483cf07960d241a2834d069e1f543eb87c90fb611c42548693090e159c0ca817902f61e4c33887d88acf0fb407881db03ae1e4c3d584850a61121e1f6826901e219dc335852f092613742368481090d12a61ef825b095214da238c0f101e608ac11787b309561a4a08ac0f100a2026407b86a1041a0d0c13480e701e6098c08a8793000605e40ed84710d2621dc3ec854305fa14e411587b309561f6c20680bd00aa01742c187ab0ace1b24267453983b605e400182530aca1462238c34303b603dc07880990d4205e4001820d01ce0fc4136853d045e094c05e856500aa0bf429c411581e2014404c80f70d420d0c12e80e701e6098c1f3811508e2092c0ea81dd03ae1ecc3ed87ab114e1f6417e84ab0d26074c24984af0fae0ec429786750ad612543f4c4830a55074e078809901ee1a8410683ed04d21ffc26f81d3092a1f74204846d0a36199c2b4884089570f7c12d84ab0a6d11c6028809901e203cc238822b045e1ecc34987838f061e161ef825b08dd1e0e1ef826307ce096c293852b0a6e12dc643446f8a6e11bc29a447180a2)) (q (ReplayFast.packedGroup 6 0x44c0b641d581e602fc0788731013a1dac05086b503a9035e07980bf0ed60274078873101421ad406b81d589c6045434984f31869035e07980bf0ed602740788731014203d437680f70d221ad40ea80030e8615742da80d7041608243a381010eb2154c38e893481af03d407980bf0dda040c07b869103aa000c3a180050eee08d422881dd0a821dac0788731045a0fb413480e707e209b412984250b5a19b417b80d709fe09ec155813d03af10141fc40d781e602fc3b580f10e6208b407a86ed013a09a4073825b0d261fac1d980d7100201ac0eb42f781e602fc3b580f10e6208b404e81150d260ecc296423581ea03cc05f86ed07da132429841d58206083407980bf0ed603c4398822d01ee1a4402883ed04d2039c029856503aa08d422884dd02e61ffc3d3875911e20824129423581e603dc05f8691041a03c439880f50dda09a412d881d00d601b40ebc1cd0eb9075607980f7017e1a4410680530afe19b42b2876b01e21cc411680f50dda027424981d508a22074036806f019a1d743bf852f09721a4a0eac10301e602fc3b580f10e6208b4073817303ae094c104875901d212840ea41d781e60274078853d11e21a4c27f81d5894e0fe20b9c0f501e602fc37681d503ae1d743ac84ab01d1040e10680f3017e1dac04e80f10e6208b407b8691096208d41e38395072218b43be81d30f0a1a4c17b834300a615fc081866d02e50d0e07a80f30dda03dc348800504ea1dda081c1d301e602fc3b584b1041e14fc0788731045a03d4376805108620fb413480e70b02159465182530206077423684dd08a10bde07880f3013a08d405f84b1072a18b439880f70d2201441ef83f1006200e43bd82d505e508d6258823503a7138c1ef825b01e203cc04e84b1017e074c3b5423581e602fc3b5820f0a7e08340788731045a03d4376809d00a210c41f6826901ce147432f86690cd619b40ca81d503ba075c3ae84510eb212ac34983b30a5e15ac249834911521372106c0f3017e1dac0788731045a03d437680f70d220274028843101ce09b41e983cd05f20bf417b862d0a361dec221843f09621d24106851d0cd606540ed81dd0e86114420e8740841b02741ef80f101e6096c27181d389d2030629a8692817f027405f809903a6083406080f101e608bc349822b0f6608c61ef825b0a6a14dc25b8c7e841b03dc078809d017e026435080510a8614fc28d87dd087e1f2c01288ea83a703dc078809d017e0264350805107be03cc12d817702f6185428d844108de03dc078809d017e0264350817b0a36014407981770c2a110c3e58025088212c428480b712590306078809d017e0264106834301ce03cc13183e701820f241e5834506920d3c1a687d70faa11443e484a90ace1a4c0ca848709c6229424084ea818303c404e80bf01320d0c028843101e603040ea81dd03ae1ecc22887ab09561a4c07484b1092a229430786690cbe19b411883b10fae12bc28c81d30a3508c607b80f1013a02fc04c86a101ce15ac17e852f0a36124c28c40e987da098c1f387ff09061fac27540c181ee03c404e80bf01321a84106834301ce03a42ef82530ad211c40608539013a02fc04c80f10f261f24028843107e209b4229851b0423107c23040c181ee03c404e80bf01321a841068051086203cc17c82fd0c5a146c22186150046151205fc09d00a203dc07880e701e60fc413680f50f7a1c5436580bf0a56151c28584510a820d3c10887a7022a1a4c11c80c10ae22262108c0f50e2a142c228834f0a82151c05f80f70d9603c43de809d01ce03cc13183e70b1e2264108817b05fa030444e8239019e032c11a823109d61a4c40e882f087a13fc00180050fee220413d883c8b1f03c43de809d07be03cc1f8826d04b6163c11c869308c214d43c385368b1f03d438a850b08a20d3c2a3852b017e03dc365805101ce0fc413685718ae2102423045718a8210c430c84cf113a1954220819502ee207a285c5470a5602fc07b86cb01ea1c5404e805108620fb413480e70cea142c47784e10812145c44c86090fee000c486450b813a19d42a3852b017e03dc36580f50e2a03c43de80510862039c07987a7022a1a4c29e850b113205ec060819507960d2433588910a3e120444e454781ea1c540ee81d708a221342a384850ce1151e07a871503ba11440ea843d07da151a295c26308da03d438a826900ba069c42640bf817e027203dc51f05f201ea28bc17b05fa1b8223ec0f301ee1a443b5809d00a205dc0bd87470882146a0fbc0f501e61bb423e847f03ed13be21f88a289970bf430d85ba85970be401285c90bda0b2a1e7c0f1013a034c030809b079e189a030c09d01a6189c02887a708da10c407880f309961a4c277848109061d9c030875289df03c4079872704720ebc07b868d0c4e0fb4134869d11460e3428b865f0cce19b42b4852f0926137c20485bb0eda1074277873e81a701443d3846d013a10c41f6826901ee03c407980f5013e029434486e309961a4c27a83ad045e034c39b820f0206197c333866d0ad214bc24984df081216ec399841d0a5313bc38f40d381e203d407986e30902120c069451b81e203cc3c080990fb1146604e83ed04d2137c1a180f7083a106c28a890900060024367451581e203cc3a180990f25142e27283ed04d2137c07b86cb01ea) (q (ReplayFast.packedGroup 6 0x1e9c08a869304720ebc236802303ba0d3c2a0843101ce009c02786530caa15ac0ca82f905fa1d8c3b68443087e1d22027c62f03ba0d3c2a080e7099e0a0c209402781e603dc346809d006e189c02980050ec2000c39f80f10e4e014401287a7022a1a4c11c83af00460d3c2a0843101ce05ec0bb8171009e1db43a2874d0ac215ac20f84410bae19a434e8213004d014e07880f3013a014401287a7022a1a4c01b8727075e03dc346846d0046189c0ee834f0a8210c4073806b01821db4029824f02ee1d1422184410ec601ec34e405381e6039c31380f70d1a03c439383af01821db411c805305f202fc2778762818305ec17e805280d703cc04e8051006e0e341c5869d0ec611140a44025806e02741b380f701e600dc04e806b01361a34012876d075e008c313834f0a82014421880e70505009e01b809d0146008c31381dd0d6a09a4136813d107a1574083843d0ba601b40c981b8804b03cc01b809d00d6026c1d780230c4e0d3c2a0805108620f7c07880e704b6034401285dd0ad617fc33480d30e8a009c3b1843f019e030434e40d381a203cc218826904c6110434e821303a5009e07b80f30d1a009c16640cf81a210c40798443087e1d2428e869c804b00dc04e806b013603cc067873f01ee1a3417d8761083e0092067c051013a00dc04d80d101ee03cc34683af0046189c0ee834f0a820f7c07880e704b6033c17c8763087e1a7406980c189c6139c06040d3813603cc07b868d01ce189c1d780d1019e0be43b1843f0d3a110c3a4800302f210c405f851d019619942ce808c81a303cc1c6838b0d3a10fc3b140cf800605e4029c0d107aa15b402940bf81ee03cc346843101ce0f3417c8763088610fc3a4869d032a19ac28e40b7881a16ea035c09d006e03c4079872708c6189a030c00505f6015622a83d4804b0fc41368460804700dc04e805108620fb413480f701e203d4030809b013e1a6c37a87c10046009429884e10c121ed420487bf0dce16ec2388638804b008c01b809d00c2026c078809f0f820fc413680250dce1074230402588da018404e8037013e026c07887c1079e1a7410c838f00a210c428f86670ad2197c33680f30f4e045434988a3075a008c07b869b07da09a4012824b0a5e124c26f8409083a01ac22b87be804b11b4030809d006e027c04d80f10f820f3c34e8219071e0144218851f0cd619a407987a7022a1a4c29e802301ce065401282330879009607880f50dea03dc34d83ed04d211c43da842109be12b438d4023806e0274030809b01e2027c3e080f50dea1e3c011805f0f7212142994023813a00dc030809f01ea03c404d86f501ee1a6c00181790f82014421883ed04d203cc26e84e107f601ac05f80550046009430a87b7088a0fe434e84a1094a128c23480b707ba02044b040bf81e203dc34d826907da1384035840901ea1bd400181790b0615942fa863908ae1efc20d80e90f6901ae17e82fb0f7e106c3da4061806e0274028843107da09a407b80f301a6018405f84e100d6035c313868d019e040c17e82fb0eda106c3b0410381ee03cc346873f000605e40818052819f03dc079868d0e7e000c0bc81db01e21c9c13483ed09c2102421880e704c600c40648039019e1d940b9876d0a8616ec28b863b0abe04bc0cf81d383521d4a0b9c3fb07be0fc420d82f511ee044e19c8294820703dc079868d0e7e000c0bc826907da138420485830aca17d431c84570eda106c3b080e9869a0a7206bc037013a03dc07880f301ea029434485290dc501ae04e803701a609a41f6806109c21024028843100d614c407480f701e6189c346876d01ae1d82074c26907da00dc03084e108120274028843101ee03c407980f5014a1a2437187330e52035e17e85bb069a001431c85db0539034e07880f30d6e029439a40bf806e0fb4134806109b901ae01b83ed04d203cc035876f00c21822035c037013a0fb413480f101e6029439a80d30c1100de04e83ed04d203dc07980bf0ed61a4401b817902f61d0c28d806b08a2182420e84e509bd01ae05f8037013a03cc3b580f70d2205ec28d80d702f21d0c0b8875104a203c439880f50dda096c1a780e9011a01ac03685f70eb903a605f803708fa12c407980f70d2205dc3a38051013a1dac0bd851b08861de41ca824f0862166c65181d30a39034606480d10c2e023206bc0f301ee1a440bc874301ea1bb41f8826d000a08443bb403781e203cc05f873101ea1bb407b86910ed60274134826304da040c06b8031019200dc3a8825302e60934104875901d211441a78113011a000c00287430eee04fc0d481f704f5044e02880f3017e040c06b803101e21cc407b8691006e1d44129876b02e608243ac80e908a2027410587470882146c34981d501a2083411684310b32167c33685690226115c206851482e703c4079809d017e040c06b80310e6203dc34880370ea2094c349853d03aa0344064876b045a03d437683ed04d2039c11a82f708a205cc212884f0cda1674297808d09260d2426e84810ef90bde1a781dd0bc1094e1ef826d04b6221c3308534846b075407980bf01e21cc407b869101ae00dc3a8809d01a200c4081876b045a03d437683df01ce09b400180050e861ddc11a84510a820774212866d05ee044c34984ff110e0fe2089c0f304da096c29784970eba) (ReplayFast.packedGroup 6 0x118e2008c7e88c306745bc4457829a184222ac1b10ab5114e096805288a310b45cb41a383461fe43d04283850621140d140018dd60002221c37d05850e9e09483a68883065408041798ffa0df40bc443f80222ac221ec14d02b214ea057c5a5015d10ee0a381f5110510d617586c10fc910c6051831486630cc414a4057829e015a212c6eb18690ac619582b087eb06c42ae83ee85630fd46398c5905ee0c541588c34869303f41a443cd81fa0f32210c14f0185107e157831487230e4443f441d86561882076c19b06e103ae07580ed00c50c3e07e830e8827158c2ea8708808f011c024440f83320f1e07c83c6878b0f1407043cd8aba0f32206c38f025216e461f8052878f15741e343a18c8216d41d0440b83422f32204c01100010fce62581930a9e17320dcc1b903620fbe2df85d30e110d2600a834887bb0c7441943d5802215721e9c5d303250f3e0d8817181f605c431543cd83360f1a1e5c37d05890f2646780fe878f16d42e985c0876706c413ac19904e90ec609480ff0b6216cc6108c390a921c0c0c94395865206cc1ca810e875f1bac1fa43ad825216d42df83a7820206542a443a1863a10d210ac21501850e5e2e985b50bb10e560ea85be87270b6c368438f82520e3a0dcc32b18e631640dc82f68723200c2e7403d85ee01dc01e8c1e871f06c4087438b86c613b21c4c1bd02410e1e00083858be618340e943718b6e17542e0436782ce00da1a7c11d0242078409f434d970610ac5c440a18c0a13b42c880a100ed084e2db8212861f310c3af8c3f18721762033c30f00cd0d2600086e90c1a0c4a1a2c12d03bb034c0ee43438c9a1682183c08b03420c740968067061e168217ec36d0032156217dc3d707c60bba17cc42b17c90bde1958288808f011c12380e085bb099464282cd87da0cf2165c129024e282215fc2c505820ed41cd838285771794152c6eb0ebd0a762b985b4852f0b041db8382826304c4132428384461e8213dc271050909d660e86370b9e05346108859028d098611d826484a70954130825f039a04fc08f42218a02088427542518c861c1a127c2c50fce1802126c07300e21bca107c20f03322ba2125c0ff081e16ca11cc2490a6908d62f38476846716dc2ea822c8463066c116422f8b6a174c116c0ff024622d460e422b8c06183461f82138baa1762108c0f90c5616dc0938809032a15f2107c19b15cd08361ba82c283ef0a94199829483bb16d407f41db87320e8416141d598e631640e9c28903730b6c16e419f824e20240868195829a0fba0c0cc3f0b9a170a0bdc36d00320aea0bcc2050a1905de415862a82e70dac2178c3a82e3158c450813b8e06307a09cc383004504de18382c4825f03f421d41158032193a081c0fd192d03a600b865881cf03f442940d7853e1c62069c0f90ab9034616a82be819f059436e40c190aa060205fc7130f3502de09d82670271027600c837080f70e5c307406b880a0a5a030c405052901561d383f280a7066407f4051870e0f5c1c2404f863a30ea01bc403038e0482013c39d09d5009618082c080470f7c07880f304b60274027869308de03c4079809d009e1a4c01b8025014a027c013802307561cbc0288661022901461ef825b096a14da013c4e30229008e04e8037004a027c05280f101e6008c0278693045608c4392402381e203cc04e8023006e009404f80f5014a1b8c0ee834f01ee1a242a080510862039c02980550c2a082c013838d07160e2439b872b0e5a10fc3998517081609d439440278cd610c407880e701e60f5428e80270e6d015607980f701e21a24073805507aa0be417e872b08861cca02ac0f101e60182029c023013a00dc012809f01e203d407980a50dc6077407b86890a82014407380550c2a014c030c38d07161cdc222872a80a7027407980f1006e009405280e70046150404f80f70d1203d437181dd00aa18540278693069e014421883df04d209b412d80530e6e009c2ee856908821ccc26580b708121c7c29a853709fe0fe4201813680ab082c0bb819480a7008c04e8037004a027c07880f501e6029437181dd069e03dc344854100a210c4073820f0a3a0654334817b02ee15ac399861505f2110c395404f8046027401b8025013e03c407a80f3014a1b8c0ee834f01ee1a242a080510862039c27a83ad045e013c39b838d041e1474334866b0ad6065417c82fd02ee1cac39984430c29013e012822f006e0eb427a8023013a027c07880f501e6029437181dd01ee1a242a0805101ce013c1c5872b087e1114399861502f6082c437404f80a2027401b8025013e0294013822f075a13d401180f101ea03cc371834f0a82039c3d1402781e603dc078868905f20bf4395843f0e6500960118541006e0274028843101ee03c407380f30c4e0d3c012846d0f4e009c04d838f0d36045434983ad009e001417d806100a615ac12781770cd2147c30a84410d39013e01b80f101e6027402880250f4e009c04d81150d260eb407b869b071e008c313834f0a8210c4073804f06da0b2a027c037013a009c04d804f0c4d014e07880f70d36039c3df86e705fa0152027c0f10f6e1ed413a8392804f027401b862701ee03cc3468053000a1d84013838b07121d8c13a8766804f00dc04e80f101e61c9c35a80f70d1a189c02980a30aba00140018051004a))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc07886d70ad50a2607b80f10dae242463985690a9a1af4144454d8ad60cbc2a689a68ad702644ae89470366252a2b4cc7301ee03c436b826904b602640e8856901ee03d4363870f000a0a1a2b4c0990d99156e04c8943065e25e2285c0f701e21b5c4d6850b004607d4102896d0132253c4cc81b10ab6056e287815a8ab7004448f450b921200342af800d0132253c07b80f10dae26644d681b110a227043c389cb0ab6142a2b3c42d094d15962af810c813302644db456192da02f448f45158ac214544ce4561824e04ac4c2455f8a1e16fa2a4c0f701e215222aecc290a35156604d8314815b02b42d1852e8977143c33c424b8332092a259c0f101e602d21f5c12703b90dce2ad85c2834f31fc2504099834e27ac04c827f07d60dca21cc12702190fae23280f101ea01f403f84bb07f10e2e352819286e70fb41ef80f101ea0cec03f4099938a026407880f5096601f403f81ab064a101407880f30ab202cc05a81f50715026604c83eb01e203cc07a807d00fe06ac1928c1d0ba6316418a83630169069e07880f500fa18cc03f409984c609a40d383e707da0c8c1ef80f7013225b44bb819d063a1b0c1b98381004607d40c985d318b20c44192843886e71b041b98932813302641f5c199033a263204dc0010c1902661318269034e0f9c1f6832301ee03cc13680f501320c744e4890d01361b943458003000a0fac3aa82a3027d026e05e8928813303c407987570f52026c04c85868ab7143c2e94559990e12861ef84a08aab03c407a85550e161bdc03987168aab155442e806f0f5d1556038806d0f8d0bc61ef83f105e203c42a886b310ce01b43e64553836206dc4de4551938a0b7c4e9454d836226f22a4c82d0d6200e43cc45478192151607886f90f610f4607b80f10aaa0f4209ac3df01e203cc1f381350169150e375869686c31bac1b043d58dd60f520bbc6eb02ed05ce375817288e31bac23842b18dd60ac22a0c6eb0b11042637581088a7f1bac429417b8dd605ea027c6eb009d03a637580e88a7b1bac61d45398dd6309229bc6eb0d2914d637586348a671bac2a845318dd61532297c6eb186d14b63758c648a571bac31545298dd6310a28ec6eb0c49146e37587fa80831bac02045198dd630c228bc6eb0ee500be48e802f12d102be37580ae819b1bac49b894712ca265406689a68a2b04b4095897c8a1f1bac2ae450d86c607d40114509877a0cfa20ac29b082a1aa41434505823e05fc09040e1810603821dcc1c9014e0732130c1df04c1085e18e86df1895054629087a70a0e0ee41cc838080f70c742d08557189601a423c8175042e05442e3807a882320a46108c29065206cc208887289ff071c08f44f987fa0fe2275c1270a0a03fa26dc4db166a0dac59644db86de2dfa1d1c88905e901461d18050878b142403b43a387060e6c1604227808a0f140244145844e05121c8c44b088e08a41d184ea86c30a6c3f0435187320d441da826a848b136c1b0808300fe09140e5438986d610bc27c424783be079424541f7877a0bca0b5c17d02d505e60bc83ca83af100439c40f995ee003c55e405781f2015a0cac3fd03ed044e200811282d702ec123816c8217049c0ca887f03ea052c0a48159029a1ae4085413189ee21d438e80a7047619ba07ec46703ad029e20181670db20e2427f40a582522342051c3ff10ea1b640b581330261028619581b1014a028405380a3072102960d8832b01fa319408180a508a913a61ff84e88a1316443028314832b049c2e785cd184230fc0858195101105760da80fd02ba16fc2e98509183d142e40285098e0622aa27fc87502ce05ac37f44e78366139a27dc521089d13d63c38bd489e7148422444ef90722e1a032c065018e022404044ed814e0c52267cc3f0356133c08044e98db2059c38e8875028e080c09986f08567143c1594413865206cc20983848567053422742af86560abc15982b50d7d0abe07e8c31055e040a273c4130be51396188840998b20eba1c3c6eb070d02962c980a500ed028619580a106290fd6375840881f703ec1fa4429898e10a20b5c1c302d6048222fc429031a117a271c3290621138600c836d020511b661c811708da064a267c123023111b623684fa8997119421940cd836a0cb4066417982f21312264c521088d05760ae855c897310bc5b244b7802e003c54c42fd8dd60bf225ac42f17ad12c60aa81fd029109d60d98274895f053421dc43b029112b60948440827704ec30544418882182c0fa8149029605340ac810118e2223a220c5cf0b9a308461f8441111d0576196859518b205721b8c70706e2190a255c32d036a03f463281030b2630e403b80a51155123e290848e87a70f4c07e855c89530e7422344a797ee10bc608445581fa1152252ca7b085e2a12250c25b07ce098c09cc2070271127e16b83770585125e595842f1639019e03380fe874f158c2db83a688630efc29a416f833221d427b81230356092a0aec431102d033600a80c9092e3192057c015019202bc63240cb865a205c40281b71086127c06580c9019a043c296816f0ce6172c0ae44978b2601da24ac01700262982249c011002a29a209bc6c105d604dc357448788562ffa242cc75007d120e0ce87e289031b640b380be88fb06cc1f74471803230d2237c42b16c911b62878197091d) (ReplayFast.packedGroup 6 0x1312071c1c7006e038c04342f3829a0292178c149028e08040fe815f005d0aee15d847685bb004429642ab83c200ba14fc2a3101a1fd40ca83bd05c602cc01982d304f908f6103823d028d0a3e0938440803b11cc00e81ef0fe61fd2139c2ab04f908ee1a9803280e708ec039426d96c62c1c0db8b3884d7086c11e802e84d30f2c1be8205078509962ae88728087037406c804302960874103426386ba0c0401942619746066c5c5425b973a04b45b5424f96160ca45874243824e15920e6c19903422f1a0e4c1990815069e1218028831310140358807076e00ca002c07f010e0d6c002415b81b201fa09ec1b1183e16f403b41398b9e181433141358206288c0ce8a26820706640d08a3481ef0dac29c40f5802e0b7c0a040f398da0432001c003049d03c6001835081af000c13040bf80060e8a059c003064102a600186808133000c37f407380061bc2038c00301ad01be00187e480db000c05f405980060162014c0030051017600182728067000c135402f80060992011c2cf0581008600182d504fa0a8c150829f01a22124135839d088e113c0c4830a80370bac22d400d81b221f4003c07f000b078c04a40038006001c00283630965001e0068363000d00362598002800f00340668006801b03c40798003001a02d2002c021005e003407880f3004607d400389c5003601bc00287308037003403680f1013209a407b825b01ea1c440e486d701ee03d4006868701e21bf401980f30dda006c02e86c1122101b600380f101ea01cc03886fc805f008401789c480bf0534309402f864a1fd4017805f03ea10141368269027e047c0d5815b136d017e00180f101e602ca02ec3250fea0f7c1f8802f05e601aa017c325013209a4136825b039204f40364021805e00842ac86c1001a1b5401181f5062a18342ea819303321dd2010c007013209a4131826d04b60b7448f80210c7e003434f86d9039221aa017c1350005008608189ac800b001c045805d00be0e02001c3df04c60f9c12d8139039a00bc001800512da156c0d383868007000c01783ed01320f7c0028341034e0bc41478021000e032407880f50a7e0cbc054860d0df6017c188428f834e00bc14742f1800e07340d3802f000a24ec4a0832f070d0a3e495828f1281073601783ed01320f7c002834104d2096c00181cd0e9e0bc417b4021800a25b42b080a91275001612d8099005e09a40e684a104d209b4002850b027e008408f806d867a01b217bc02f000e24e44a084ab126501b617b806d000d0cf628a890511f604a447e42f7800e03c407a851280db01b403980710ddd01b600380f101ea1c140368790834f000c3a740af8aba0bda017c33d094211a412d81a707be0fc413683f90006100417a82c102da0b14163814b028e0d8c0fa814d0e9e001c2978577005e0e3c4b280af126d0e3e22a8006867b0264134825b034e072400383ed07be12840018c7f08020cf41788937126624ec0508938834f100c0d342f18aa20f7c1f882f3000e03d42a282f100e601bc38643818b0e240a147c0bd01510a36045852d0b16018a145c42b075d02a6003852d0b4a02a20aec32b0a3102a606480a90a1a032443c852e828310bc3a540cd8656156201dc313050a0c5c41340398b6e14aa002c26d04b61014001816d098a1004002828f051a0ff40a082c50e9e09a4136825b02da02640e480cd00720f44299803b1842250c4b78969071e258a0a0c3df07ce0e0413b82c08077026401d836d12a500ee07b80f10aa6151c064854900761a6201cc099126224e4499815d1281001600283fd052a00141fe8020800b00142028061004302641f683df0281001604c8005120623dc47e8905081a23ea002c09904d2096c29d826304da00840028947117625141d6850f001a005401182051285001629d8515013209a412d81c9000a26dc04c826904b6072428a8039036a118c4d3400581ee03d4002403981ee03c40d8828b0f1a1aac01c87ec80431454001809904d203dc12d80f5126e24c40e489390362001601086ab000a1c0229dc26904da04f2003c09912b1000e00180070a1702641f683df0fea1e1c19f400781ee03c436b89a101ee03c436b890900061b04022826904da04f4003428b813209a407b80f104b603d40d881c90e021e34355806f000a1fbc1458020800f0264134826304da096c00389531176244c4a282cd8026025e28783ac800f14540ac8097139e001c490409782b2026413480f101e6096c16689170a7605340e4891d0c2206c42a589150f1a025c39e42cd82b20b344c1853b029a26bc0d8843a859b056400342898026143a0e8c013085a188a003c0130ac9000e04c8959000611a420c89090a16074407b80f10dae02641f683df04d209b409e8007067a0cac07b80f50d5a0014382400781320fb41ef800700120cf407b80f101ea19ec04c826904b61a1403981c90cfd0746001846903a20a242aa809907be0b32144c0f701e21b5c04c826904b607220e8c3ed07e2106415540039212142c07b80f10dae02641f683df06820a242df85d30a9a000c2a98995036a269a001c54d01ee03c436b800303ea052c0ac8c1f1341000e134825b01320744001887f1379000e07b80f5065e22ac363870f132a000c087454d81ee03c436b809912ba251c2a68c1f02b2052c42f894a8a9b)) (q (ReplayFast.packedGroup 6 0x11b65a6840516710c0e1818b56847b049c459405580aa08f2181c23907fe0c0c59c44279872109a181c23907f62d8c597827516850486232812084732d0c181823916aa11b45974475885e0f9a236c4b9026110f623a813e860708e441c830304722d545b1807315b210f45a64303847220e45978c87047212040fb8b5516860c0c00b8b5708da066c1a28a1a88db321c5b0430389022b620fbc01d0fea203418181f6887b0ca4074412189a204821a7c32d00f109c6138865680e713dc0b388750e3a01cc0a3416382c6208a117c19b043608ba116c199045d04c60cc822c80b30164098422d8a5214ac61c85b70459062e36b816710ea062c1a7405982ce070410e8058846314ac2db8529187208c220fc6290a350f9e10d83ae84732ce41f38b55083e08e459784b9074e2d645ae842f06d6013a11ccc7f0471107e39c8238882310b45af43e784722d5463f83e7086e10445b2842f06d6013c12f8a1c88232d241b5842f009e2d121f3cb55047231fc59a84db085e10dc25e4351802e0d4214ec81b08d908e659c84af04722ccc5aa8a1f168e2da4093842f08bd08e62578b2f16aa10f41f38239053a10bc2948503094d0a765a48b5316ba06cc194841102520974302841f0a3508e65aa8127053a10bc243823909f50f9e5aa84d3143228841f38a1489a72d54093829d085e121c15285290782178c28184a500f20a64431448788822cfa14ecb4916ba06cc14e83c0887b137c243843d0652134a21ec42f0879134e50b812709f60ca41b584d300f113ee2208b3c89bf0a8c24384df142a066443d85d318b2129226fc36b024e1fd4192831509a715643028013184222cc53b4487890e2882253c4a7142d0f9e217812907cd10a60918428898711045a04487824e121a25fc12708822d1225ec04f166112ce1948558895f2cbc5aa84af190e2d9c5a3819b09660fac50f44b380262a0a257cb2f16aa321c2578a1b024e08d2257cb45143a2a0409380130abe22ca253c32900f112962538294853b2d5414e85bf05121292253c32500f11266094845e80eb049c03a448788822d2222ec1290be10f9e0d985f08783049c2f84287862e088a132c07d0782020a11cc29b04c9048620184bf050e08e409042d985b209f21c5c4eb0b66056461c838a87930a8c08943b586520a6c3ca879e846b0c740d085a1091a0f242d9849904690e3601c841684830ca4120425f824e117a052c4af0149043e328855880eb043c2df85730b2a01d2033c19900cd08ee1da823a812b0f6404a424586aa134c122425d98da043a114c31705f9089614d85d10af50866181845a83d707e40c9402798a62124013844a83b30b941f340278452009a0e6c3fd012504de3a0845b08b9001e003808681870fdc06184df04be07ac40a40c387ee0e0424482250a4d027e10c838d013e076412e80c2808f008c3c482eb0d5e04dc1da837d039a011a1e1c3fd05460f7a001c02306aa00cc1da800280b722140a54047808e016c45f8259113d0e6e1fe8c8686430b4c1e142e385820b8c16142d78042008c0788848804b009413e426b918221a20f0c6af07361e220e6c2eb06420b3c14883330065040e16b82d10065022e0e6810280eb1e5c045829910da01d20b4c3290c3d05860f08487094d00a60b08169005209aa255c01514c110561df827184e21e7a120c12d082906f60de824089430c9443e448f86520e12222c5b50b7e067a1acc229088a22120c0c18106b10f9e1768032827706cc09d41df87ce1c7416d81f503bd04e609c807486930c741a4409188ea0242246c5a10c9a208223bc42b18150cc6150833088eb07b4423447386da0dbc5e04077865a06d403b405f80be1842135c26b029111860c984bd01dd117e01c805286870d0c3c5417b885a0b240bd43a7874e14aa22ac42d0a5511260a78540887b0dac20643e7858a11d4058871c87bf117c211439984ce097c0ab823d847a05221acc19b077d06261cc835903110efe09680fe82a30544111439d863a0f9a0f0c2ad0acd01ce0f0807284430e74110428789860efc25f415f82be02120c1c18307bd002661482871842164403a8009021d10c616780c0882f053c404440d88120c52205c19d08150eb61d68bb303422dc2205c19917090fc6290848a87db06c4125424f849e0cb41958b90875b0664230430982a600ba124c3790589088e1d6830908ce148424481eb0446054c01782030a0e052c12480288613119c1fc84fb08ce14842448449082e0c2404942e3876e0dd417180328387070c0de802e85670e3c15983e78cfa155a05fc43500462124068845b00420e6405f43df880a0472016c14f059200b20e6c12d0399096e1e8825b14510f46093812914910f2e009842487870b3c01943ad88ce123a1d4c3b70776012a011c2e300450e8e06880b305ca116a120c4c3097e0904218438f863a0684341438187ee12321adc2e50581087e14a85090525031664a8861043e031207bc42f01ed0d4621782df01ed086e00b850e815b004405640d78436035a0bfc17f04ce096404c4341893211da19ec19904590cde04d8310865f020406380aa86430cdc17482908617058c08c41df8fa6197445540b5817602d410f83a8834f077c0a581a70291047e202811e853b06cc428427b853609ec32b400b853a002a17bc611087a) (q (ReplayFast.packedGroup 6 0x5c1e6401d87fa00741e1883104ce1372173c42f174d08b610d822c82270ce4089815b06be003213ac2e7101d04e62f78c290b2604e211ac0d90e420e7a09dc13b04ea0bda09dc2f7046a04ec181430d8b6a174c230430386062adc0098228860727f4144c289072d0bde02d813b046a02945f8427580b6025c17b8019048108d613a830300b60bdc1868241046a27da13ac13b00b62edc54c8275145d0c3602d82f704820064114430382762f1213ac05b05ee0de4120426b885a294209dc78702761844262826b029a056435d827514ad0b760cc84ea84d704ec308814d098a056435d8a32847b32541d280c4842f0364135418f885a2f9209dc18f00b6090411e813b06da006410b84b30f0e0f3460b42178032138428783250b7e1fd41e68787042d04ee02d8241047a0db400c813b105612cc17e8455062e088c60783fb190d04ee02d8241047a04ec0c7411587fa045209dc01905fa000428783170b7e174c111839b0f0e04ec22a8be6847b063c02d824105ba08f40088787156a06cc21d814d0c7a23440938a42847b143c2df85d30f0e08f216ec43f08ce143c2e985bf083208a409d8a448487049c246411585460452114c50f0889063e02d824105ba00641b68229031e20ac259860d0f16090c11ac01910560db4306878b015a05ec0fa8bd302a22f2a114c0190451063e3c38a97145a2ed4093817b046a2ebc0c78bb285e7049c1a142dd80b609043c38a99145e2efc008812705ba143c11a85030b6a2ef42fc839b17720c0c5d540e9865603a20b5c36302d50b4e10d85b5059b066422b810482d70814262816b0c2109e61028279098909a62ae8168847b0f3409d8c008453026c31083250fe9085e5d98bef047a28f2106c1f502a3119c0a841fb8342085a0c7c229044504ae026829b025603ee2b785308113003c1b9403d83620e141f785970ac631cc01e405b8102016c59780810111028609388d08113016c07d80a1011229dc20983b48113063c50d808916862d7c0cc814f09d61c0c3184089824e0b54044884906b60d8c049834318a614845ac418f8f0e063c5b18127046a074c25f85b5082e1054261418f942a104c50f40fb80b602840238a17167a066409384fb16a211a420c8b4b07160efa052c1990761028604080a100b629fa050c0810142016c207800f15b1028604080a100b62b4c0078001012e2cfc3c3848f168d028602d80a1010207ec0c780a514da06c4001843b05e629f2052c18f01f62b3400181b1014a2b5a07dc18f001e025c00180fb1609000e001824883f7063c0fd8249032a0a8453e81130252110454141fb831e07ec124819505422b5c089812908822b6a0fdc18f001e0fc404b8249032a0ccc15082cd0529063e53c8ad5001e0fc41e6809716a22d3c21b8b4a81430284040c44305aa0b4c1be8443098a18440fd80808143016c5a1408186b209a2032c1b302e1016e106805b01420204584808100ca2a2a044c2d51092116c1ad82db0126089462981590a02052a032c05b041a004428783ef10560e140d58325002214b42c58083017a0194044818f00c502160ff802f0152021202dc05b041a02040238a870022104212ac2d508b621242808741088d05f6200843480b70834243808107a2143c415860d0be60284083803b070a0fbc0d58a8b1612016c0fa806480b7052c0a4817d02da095402d4065817a0c94298854f015a145c1868064890f083404083d108230fc4208447d86421fc2208cb7708c62e1a1e8c011002a297a197c3af03a73164639832903a50b8e1fe8434841b02045ba410982120e5a040c08105c6083419783b5876a06641d88ab6876b1e1c562432f87e2123c19481b308fa175443f8c5909d9083654f808181020b8c008852d0b1614bc2d180010c1a143c2da8097041a0ed405083ef070a06ac1928b23017a0cba01dc2d51092116c1b182db00750ed61da8bc3082e28c21dac2d510920d6c1b180930f16111c2908bc6841b0044000848f0c1a143c2da839704190cbe0cc8c4b00c60c34044832e841b1e1c1068bcf082e28da106c78705aa0344424820d06b600cc1b182a90f1609f41d18bd8872b212422d836305b631721b9c1990891090e551843715410206171824301020dcc5338493012d0dce00a8097156d090e0088081081e004404b8bc4810302043c3824314c629ac1ca812713e9090e00a80810f0e103c55180ab8a7e123a040c0110a5a162c29785a30a1e174c4158787091e0dcc05083ef070a06ac1928199017a064c625806303ea0c34044814b015605640638243010228421b9c0111056123c27a430384460c5c27142e3876a011c18183b5049309241714303876a000c24380150606143c2e984110802321c1e88bc5180e07741b9818f093910465e284111811000e1fe83e907c202fc1e180030fe9121e24980970a1e1114504437987aa1112171c32105c5011e3c4837903c20bac357804700e20a421dac4870769129e0cd83ea890f1e1c24343b595560ed45f1448797d62aac00883f1176110561d18222882300541f8424985d209221f8c50f08f90ed600880968607005404b42cd969610045ad424184722d541818b2f059a2d0c187846d167210442018b6314360ca41fb812d04820ed420a84c716c2065c1f842cd86062d5459782cd14fd109e29484270b5d) (ReplayFast.packedGroup 6 0x2b7407a8b8900622e1c41c8b6b036204e430f4031865606d409c816880132c241958b750062289401f8b6b036200242e7860510fe307420e8079062a08245978b8906d203542628159027900fe5128b0916ea2a2c00980a7083e2e1a01ec005007a2df456e82df144a00fc597836d18ba2e1c0388b6b015a11a420c8b8102562a2a038cadd05be2cbc1b68c5d170e01c441c832501ea2e2201fca2516fa0b7c5ba803f16d602545c380ad098a11a40ac8419044a2e02056cb7d002e0b7c07b8b88812b139c0b4403f944a005c5458001009a17cc01f8169170d00f60028b7d16ea2a2c009852d0a0600f4597836d02f604543ce80ad17062e241068b84807b2df4545803d16d6004c28785d3012a2e1c11a81f5040a064c1d28b8908160dac23280ae812b2df403bc411151500f65be827f06ce05045c38b2f06da06ca002cb75000a2b740738b09065601dc01e8b6a80ef2b7404a8081165e0324277848f0b2e01da073c00515ba2dd40888b2f01ce2dac02d8b8903f20dbc0568a8a81cf00545128a8b01ce0134247803f170d04460408b891516003c287852d0002140c2f9803b05162e0a01fc52d0a0614bc63a8a25006e0c0c265815902462e1401f80fb05022082002cb75000a2c240888b6b00b60252088cb0903be029c5c3400596ea2a2c0028b2f022a00445c4800100b62dac1b3848f170d001604080d902220b9406086d716d6104c0028b8681c721241c9845a817320d41ff83d0815f20ac296860d0539028e0b380a303fa051405c4095812a0b6c35f836310920d34057409586560b1422d8363069a1032038c1c7006e0c0c071807104ca04cc04a408787c20f641bf40718806071c01b83030a0a10f4132405188b60344013821905e900a60078172800b072c02882db05ca010c17680c1008a01c41928005010e001c03f81ab037e0f840f8802907062124161834d0f8a12440b8819c80e305640e58385069631142ea831706c6212416183990f8a0c840148335010e01fc0d581f1183a225c248807080a30b1415f805107b20eec00341cb81b21c8408882db05ca0bb40608045015206fc43e8325066a11f46224111858210c408841758b0a0bb40ba41b3865212cc2708011151105060b381410b0a036402283a9101506be63d83ff026211aa0c8c2c1058a0dec190417581b20d5c43e409b81360f720b9c04d089a14ca0a0c0c507c60bec10b411583f20452098c3e9055213641ef4121838e0482097c31d0905047e110844e822b0dbc056410383b2040c160410b80c61004098406380b204ec08583730216018c02c813b022a049c08b80130fea0c945658079033231641864117800218342fe82a30fea203419282db022d045608a80131401045609d8a5d05460ff404d84a48217016409d81b3022a10bc0858a58822b01640d9810b084a004c4ff40eb865a0ec2031c0590276018c1b9842f0366042c09d8a5880c7018c02c825f09322932031c05903660f0402c81b308ba292202cc063174a018c02c840509020dcc075822f15f903ae6438c1680b30164031840504620f9c2408405190e2c02031c12f0fea20341de82db064a0a8c1fe811f00c606bc173811506d601e40a0804f0c0e004c24a8191152209d415b80b301d504563fa8325101a0b6c54a8013083e2c4415182ad04fe04540b982bd07de2b941b180d9047a02d413e40fd802603f2097c1af023e018c13f819902ea0b9c0cc82ad075e14ac0e5845f025e31642db83ef025a06ac0da83bf15be2c34250807882eb005c0ba41af823e01662028131045a10bc2168c1100b22bfa0b9c01701f9047e08f8173035e1fd4192822a835b005c0d641af86e22e720d6c21b09760cdc320834082e7047c03181ad002605cc1fe8c87152105ce0cc82ad061e10b45ce817308a506b608f8063035a0e6c5d141ad833205d61a28b9c82e716cc61c819303ea2e8c5d0827902a1047e0cc8405046618343218c87045a05cc18e88210e0e0c943fa811e82e7120457d40fd89ca03f429a411f89022bd208bc311057203f618b80eb858e09f2031c0fd00c602362178a5880c703f41d78529054a163462c8c39022e30fc0cc845f01d604bc0c98105024606ac0da81ad035e05d4105811f11fe28ac2ef884f06d605cc03c81eb194616a4027859d06360c6424d808d0712018c210851e81fb0b345148199055a10140fb823301fa094452442cd855a09fc1528c3f084a006416683ee8853005c087c10f0a71107e0da8536882f006428740fd885e295407e8a588823004c1f8423783fa08da0fbc3fd09d220e41cd81f687f7101419e43ef88da08e2115c22b10410dc60cd837084a30c741284371863a0dc21e8c02f02ca07020f1c42d1795072e1528529187e30e40f583be82b7056c43e81e30db6072a1dfcb6f173e0efc51543b5885a2e82146c50f0b6a195a05ec0bd05190ec62958563036e22b4214841e874b0d645be438b85ce2e5a1becba108562e9a0cec12f00e306640ce406b80c201ac174807080831014020806e86f3175443f404180da0b6c020433d8a6214b461f8c39067906760ce8b6c86e710bc60d4359885e2e22167c42d085e2f420d2c21d034901060ac80408257003c095402785aa009a012c2cf00490ce616a844e831310140c4433188020cc2181c40309fd0ace18e82b285ef)))) (q (q (ReplayFast.packedGroup 6 0x2bfc0428af0807318343c5401d880a2bfc05f802300720a8c3fa801d18f60f0c08e84a3043d00e620280bf15ee29a40a7842b14162bd401c8656808304b4007804080db10140364033806601ba042c42f021501be05d83fb00d7003c558405d801e053c1464033880a008c01982a30fea203400e80b907be0ba41aa833f09460fe2019c0030066101407a805d010a01aa036c06d016201ba042c405157a03e4036806f009a14bc0ac82db090901ae20280f514a2017616a802118a6215c1c840338006101402e89ff00ce2adc036806f02ca04b41748425002a29fc019809101ca29c4141806b03320e5c125836318b2093418a406788562b1a02ec40500b901862158a58809330fc0454041809a03ea001c049176201245ba8ae70082000c2028c8700c22d0c308814d096e0414045406197762a7c0428bd28083020412482a100c20ccc202806f05b601b40ac804114ee00a450a404180822c5a02cc1990145014e007840e809301245bb8add00a620e42028c8708162df45c38405190e2e1418e81ac80a710146438081165e2e14205834880930124202805900da000c64380bf04920a841988061064a0ccc1298885029207d4029820f0466064c30685cd15ea0c4461f80ff063a019a029c40500de0b6c0368159033208cc0c9860d0b9a30fc029882100ce292c0148ab880cf04b452a4059809210140018c87013e01645798a0715de0c74183812d00ce2b3c246823f0495027e02c8199080a321c001809f147e290c18e82330c861c1c2318a44813f1014643800303320fec0078015048218445598aaf029a0e5c109831d03020e742c68c590c8601a423c83110756027a05dc4050459012605d8aed033202040248b4d002a031c39d83cd1559031e4fc8345155101261568049081d02ee05d8a6501be0ffc5538c87002e031a06fc19901be005c5ef40bb95da066400780bb08ce31ec06fca3b068a2f8a063c3cd17d102ee5f4800f0799028e1118151062e07d41f9408586da07ea039c15900510176007833c80b3041c23180588093003c0088aeb01022b52018c4810146012401880a700ba059c0a3814d0e3a07d40398bb5018e2dea039c16709d21c740af8255014e080c0428073064a0cac59481bb010607b408c40a3809200c40518167028e053438e81f500ba02ea063c6c517d102ee5bb8be90d8a2ec2051c03100920ca405d807382ce13141208005028e053438e81f509d20174039808b0b6a316441080c680e71b14603827114a901760b3871d04060214051807307ee08742748521048e122c02e8118817700c4024815f0e3a13a412a40498062059c0a3814d043a029c27485c500920b6c08880df02562ed45f08b7b031e02ea06fc1670062087438e8203028e171436b84c5044e037c024811105de0c0417f813d027e13a40b384c50e3a07d40a3814d17c6087410185c50dae089c06f804905de0c0417f824104fa055c18b817f061606ac08a836d17bd04fe088803102ce131438e8203028e08742e282270dae037c02482ef06020bfc5bb813d82ce08740a385c500920b6c0a68005027a09ec194827d062e138c27286030c1a09ac61f85d50bb228ba09ec03102ce1c740fa821d028e13a413e8157062e05fc18584e3035618341bc8bc48223029c0888beb02ce00c40a3821d0b8a012416d814d014e13a4095c005181209ec52b41158626180c095860c822304440b38031028e087438e814d03ea13a40ab817f061606ac5bb8115027a195c2d98c3910fe2ec209ec647145904ae61f85d50cae21fc51641158c8e2eb2088c03109d20014088832902ce051c10e85c500920b6c0a6826f011504461948167028e08742e2804905ca0b6c262871d0406089c36b80df00e602cc0ab826702fe0c2c3fc81ab0c920e02082c0d30b69033e1b182b2811704040458104818f0f5455040bb82ce1c740a381f5029a0a9426788a0815b0bec05d40a383de079408c40318902033c0188139022a02b409580a30806062c27b80c7035605bc5d88b1717760dac088412b827200c4056811502ce051c0a6812b085e0dac294830f0a062ec41708bd482572eec5fe8865163904560188bed17ae04ac5958115055e2ffa09cc00516ed04ae5eb830f1711045659581df014e306a018c0310281033e0b3814b00e608741ff820704ae096409f80ce8147059c09580a3075204541bf412b87fe058a091c31f04f904761ff81af07d2135c15483de822b0f8c17d88cc82230cac1e240f787ae0f8419d800680bb079c09f805d035206342794003800607da07ac4050306063435340e785d61abc15f827705210356122848881770edc1bf40b5846e02ea035c0b5058500ce202806f05d2008c03582c306ee00cc150833300c101ae0358333064102c60ac82db005102b60b3871d09e20b9406086d701b202c442480ac81930dac214401d80461fd400e880c81730b5c42481890041007614f83c9032a0b5c00e40ad82ce02b40d240af860a0302056c71d0402059c0a38267030a0ee408c409582be02e2038c83507fe070404c811c807f07fc102839e807b06ac0df81c5061210ea018c167043a051c38e80310db606ec103802f01b2061c36b403180e60ffc0b3821d028e1c7405381750232081c0c28257027d0026194800f070d00165ba800516fa00f4584832b0012) (q (ReplayFast.packedGroup 6 0x12601d8396804300240108469009210645ce80590c2205345478a2900260a3202cc00908d210641568b3900b2098400c805c80b32ce402c8a8e80bb096c0ee40498012008423483b5174210645ce8455075e16dc20b8b390c22053432b8a2880430b9c1874009809a2e2c004804d061e11441c5802100c62e540318b9b033201245cc831d0426183432183110e0e0c943fa8b92809309fc13c83ef01462a32010c009009a2e5c004804d061e0e2c1da8ba5171a084c30684e3112a0a1c5d14009801201345c5400980120c3a007c00f01a500260268b8b009a00241be8a8f01022ce41ea83968013013401080d108b6212416a8363001202041ba804905ea105402e839516762a4c0088395079a2ea202ec2b3171d012616a83e9043200942648322801321241b1845b01a201340108a8f00120e5c62c8315064a093c0ad804301ee0e0a004cae3171a00245d24021809a2e2c0268091013205e427c8047004609240498021173a28a4547804915c2042459b404980ba2b8a010c84900420b541b18317063e112c189814d0092180a04cc04d06fa01060118041012b03440598020812301341fb8435017e0df4040840f01222b440078a7481230044255403b98e6316401d408b8856306a044c7210151021619a81d880fb1b6c155407b818a0f84006407381b6011201cc36d007101c616082d1042d01be17c8bec8017002c593406d89722d52035c0a9005e0374025c04b015e0112033c0d900f9017e190835a80af11dc6024051824e28fa026c0310005000656e800316d600145bb800116ea2a2c00783f103ae2e1a01ac36b021d0006000803500b62df2000c03500b6000c00b8b85063a000417e860d048205ac3c54039905600e201acb8908ea00d2020c023008100d65be8139004600d41a68041817e07340134035875e150c5454033806e003c016400b88562caa001c00300160012016c0671579007625a8bba8017002c00e8ae680532f5c2158bca803b002c00e8029006600d4016883904f100d6019800b03c60f9a019c003001600a40198a331776057c13f82d500de116c09b82db0896053413d8bc4806700a4005801d000600cc2658a33006a10940078057065e2a8a01ac161009a003c0208035178a0b6c1ff8131032101360338a9c806b14641948bd4806700a4005801d08ce00d45dd402d896a0f9a014c02d000600a4005801d006612c400b82df146603a41b08b17012a2f12019cbd717962f4c288836b071d00b6016800300520b7c00b800b003a1844262815f096205340b28a33005e057413d8b17106a2f12016c00b000600a400e82df0c2205340f18269146609ec0198787179e00b45514033978600b454d402980160074001827f005200cc0288bba806709fc0408611098a057c2588a2f103205340b284b7005e09ec0ae8bb7106a2c52014c029000600740058a3300662eec5e98bc5153e04740c882db009a2c5c0398070809b003c04d403380822a7a014c00b003a02045dd400b801600cc014403795fe10ac57b4029800600a400584cb15e2013457e402b8552048a005c00b0006007401482d3002e14cc6148169084a132c1b9400b8056002c01b405780d6109201bc06b081d002e18780030052103c007800b086e00da005c003003a00a4207800f13fe2adc007800b029a0bc40a4804d158a100c23284d5037901360e98396806f019c55e8395158900ae00180290056007201ac43302f100ae015805f001e119c308814d13f6002c63d8bf0801709ec32b812d053600d4005402b88ce132c0bc4029805200ac5788033851229a2014c02900560bdc03583cc80530074001802b00ae01ec01980850962057c026801705be14cc1b08c2902d203a460b81c3006e05640b28029005e29cc41a8ab8806f100c0a5803702360804592813301310136559800f00822fcc04a804d00d902165fc8351182501ee521835114b5015e52a84c502b201340148ac2809b0b7c5fd40339586015c1648bfa805700ac001827f003a02040288af70006007413f808100a200ac01980ed0c8604bc57f403381022be40428b028057000c13f801d01020144019802b033603e41e3402b806600740cd802b010203b4033852a8067000c13f801d010201440198abf001e07241e34033810202240428ac88057003c224401d803a2d0c015801d15cd00ae00e80030056013400a853f0be617f403d82df006628cc1b0808b179205a41ff873917b9022e2338c7b178901ee13f8a2f103214fc2f98015117a0d845df8bb7107211cc09080cd16290136015801d0a7e2f4c306879d177500ae015801d0006132c0558bd48057000c13f802b01a2116c17a83e307d20c8c012402b803a0054015850f0b6a190429f852d0c1a162c026404185360102026cbcd03921e2c1b7807a80570074519802b002a143c1d0402b802a14c42ba8aa1002a01340a7802a80db057458f403385be027200ec40f003a124c56c401d801e005453f4003803a2ddc001801d080a00cc1ac8b8901922b72019c01d16fa2b74512806d1515007600e8bb1003a00cc576402d83a215e4016408588560c3a037c3ff07f2034422d82f5004a0a9c10c847b084500ce00e805315550076019801d15cd00ce001801d006601bc2028bbb096a0322037ca3300da2a7a019c00317ae00760018033003a) (ReplayFast.packedGroup 6 0x2012c0190002006c010802900b6212422d80d105aa0b6c1728813004a009c0298811012611640a681550062040c1bb81db05b20a6402482850bd617cc61f855715420fd45a2404981322eca018c2d510920aa426b827d07ca03c403e84c0804b116c17282d50e7210dc1d1881104fa09cc225835306ba054c1c0806b09810086014805b0081006e014800100b6010400d87e706c6009418b80488037000416a8020802b0f8c16880088003006c01480150062000200dc01b002b00a402d810700ae04e45ba82e302fa10d435781e10f120fdc3e28363002a01240258b09062e2e1406a80c280af00a400c8031806200e461f8c21033e28ca00ec01d005100de01b855680a7014c161400b8016015a026c04d02b5007e00f821480db0074516406b81ae069a02ac52500a9004600880bc8007000c1e5406780060e9a032c00300c900d6001803480c7000c08b406180060aea02fc00307810166001845e809f000c158404b8006013a024c0030a79011e001851c8087000c27e403f8006109a01ec0030a55008e01188208077000c0bb40398006146a01bcc3f0063000c152402d80060eba011c0030811007600182108037000400cc003061d005600183ce801f000c238400b82760002003c4250007000c026800716d5000e0018007800e000400581390036001c5be806316e9001e00a800f027600f4003800b088a010401d8b1a802b003c1d9813b0016038c0208bb0801f04ec0038497076604ec00e4007802a001c007804d004601b41c583a5005a006421f4023800e003c00582230482012409d8a8b170a2df40098038802b001c00a8023009a0e2a011c031002b0c5c003800f002a090409d82fd16f9005618b8007001e0e9403682fd005a001c007843f00d9001e0058015001e001c020800b05aa00841f18008800f002c00a803d08b60b6c06882d5006e003c073810300be010c011813901ee012c003800310221ce40ac8325024e13ac07983ac806f0054007800b00670f8416a8008805b08a401e402380160b0c2548008802b013402c400f805a00a4007814d004604042d88c21021a05640a581f50b6a00543478543153d00560168029001e053401181010b6230840868159029607d400a868f15cd00b6011803d024e00a60268048802b0054011800f029a002c2588153093e01ac03881d9011e019c0d58003014200f2011c0150016000403882eb027100560078015007a008c093814d101216c4610810d02b2052c0fa813b0d1e0072011c00b000200fc1d24015809a00c41c5400f8c22051c0a481f50402003c1338159009a05b400a804d007a008c1d282dd0715008e06c804d001600f424f807103b2012416d82eb011e04e403f8067024e0c9419a81ab04ba31245f5401581b20134005803d003a2e2c5ba849f00e2049c0ec82db05d6023c03f8067064a06ac12e8bb0801f051c026800b096200f40548001002a2e2c2228ae7001e2a7a00ac00b0962051c0ac80a9000200f416e8002801701340458023001600540238b8d00060012011c00b0006000200ac00b009a0df2005c00b007a022c046844500b6008c030850f002a00dc073806e8047022c02d800b007a0234093802d00de0bac1718057004600a4215821707da0212016c08b00b600f40468445006e003c016400b807a022c046844500b6024428781d5064a0cac00580610066041c06c887d02b6012c0df8088812300f4045808d088a016c287801100590236045805b0699022e045804d0121022e0b0813b01162df2042c0a51641014e08f8148807b00f40008a331416014c4ff403d807a0232030c46f16bd00f604a806114a200f400d8a3a807b01345148a33012e286c01e841314ad00f604a806114a2127c25881b9141e00f4038808510f9025e04a8a25009a27fc5148a59146607e400883d307e2025c09a8a57086e292204cc84905aa033a046c095011a290204ac099006300c404a8000806300c404a8b6a813304ec51240958276000a048c4511741022e2168b7300c7018c03bc13b0272118c03b8b8680c710bc5c4819914b20fac0098ac680af015c5c48081012a084422f8a3880af015c04080951711015e045808100c62ffc21a8b89017e015c019809681172e24200806301020244020808b088200a2045c08b182902465c48bf5180612b45e040639712024403184b4812b04a40938a4e8123075c0408091181a293c5e48127094e0ad41a14091825202945ed8a3903420d0c15a83ea81032e2404084370122025403182cf01320a8c04a809107fa0a54149832505b603f456040998132020421b8b89012a018c1c68aa48133025404882a307fa294c21683af0bf60a4c16d81d11405025604a809101020a8c1fe8099148e294c14f806101d6284a04cc09501222e241478029171202541478081078206dc58c829f178102560488081086e2e2460a8a5d01160e345654091810210dc5c48091012a018c5eb4095948e300c1478bc08123008c04a4081983229641518b89024e0ff414a8325091901761bd82c480b3016c024c00316d5008616188250581002614b82c28007002401080a7000500865c580090042100402c80bf172e118c5d3838b151e004c01a402180b200845cb8049171901660108b9700120164234841903322a3c0408b390022017202cc37d061d))) (q (ReplayFast.packedGroup 4 0x2efa00ac019170e0036000801516ea2d0c0048029005a316409d821b006600845028079069e0c940068a0c806700a4023865b005a316401e85b70072308409d805f105610e4404801302b205340a181f5154a01e41b5849b008500c600e8a40803f00ec01e85b7005a31642c681a1006e1684025831d112a2084092836500c201a419384cd1936007a017c02106a22812015c0170069009e10b83e307b60dfc062400d801a021c03d4025827200a4036801902710086511813b1471006e0018aa2802b01940144011876600a2004c01d145d0006014805b000200240208138801300040108019004a002416a804900a6053401b839517b10026000801b001200441f4801501260b5401540158002006c004801107b20fa424f84b100520084012810718a6212422d82d50182112c0918153055208ec131835f080e02dc02683f9039e11fc0f980a900e600ba008c49f03b201740814009800200240088c52801300a402d852300aa0022008c0010052016c00a809308b2009c00d80210032009422d80d105aa0e8c19c80c105b60cec13e814d0532106c2488197034601ac0f4825701c2020c022815900622a5c59e8a2d00222c4a018c029020e223414285eb0bde17cc61f85930a060d1c2b180ef024e2f5450780cb04d9009e014805b0066) (q (ReplayFast.packedGroup 3 0x34200800b00562b9a004c009000e000c014800d08020014005802b05960162004c007000600a40068401000a04ec04084370012018c00b820f007d00261b58029006a005c57d82f31409001e00080310009000e0148001000a000c003801100b20022008c12900a1001e01480050002000c00684010472044c21b87f5064a001c0118a4300362c7a003c029145e090c5de4003800600340028001080208e454f80290226100409d8007014a004c00a836b0096008421b801114e5008653789fd003706c403a401581022aea002c00d00520004002802516fa10045ba807715162e240098034801b003400a80010036) (ReplayFast.packedGroup 2 0x1800f00ae00045be40038012000c0128029000a04ec00680071692019c00f8b3f086e2d12003c0030052001409d800b0002001c00480011776000c0128009009e2c5a005c00900022eec014800900060094017801d0009001e06c8007004d002600c8004800f02b417d80b4800700a40048003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21271 : (runProg 6 (evenMask 217) (s21271,get4 s21271 0) p21271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h41 h50 h51 h55 h57 h66 h69 h74 h85 h89 h98 h105 h114 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s21271 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z5374,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u85 Z1506 85),(R (R Z6729 u68 68) u70 70),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u113 Z2615 113),Z7815,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3675⟩,⟨⟨(R Z561 u73 73),Z5712,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1770,(R Z6943 u70 70),Z1770,Z1770⟩,Z2984,Z4741⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R Z5980 u68 68),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u112 Z2061 112),Z7170,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3141,Z4940⟩,⟨⟨(R u96 Z1235 96),(R (R Z6360 u82 82) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2343 u105 105),(R (R (R Z7553 u55 55) u82 82) u119 119),(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3393,Z5183⟩⟩,⟨⟨⟨Z256,Z5480,Z256,Z256⟩,⟨(R u96 Z1549 96),(R Z6792 u68 68),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2674,Z3765⟩,⟨⟨Z632,Z5747,Z632,Z632⟩,⟨(R u98 Z1846 98),(R (R Z6989 u70 70) u89 89),(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z3026,Z4779⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z6078 u70 70),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u98 Z2179 98),Z7383,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3189,Z5058⟩,⟨⟨(R u10 Z1327 10),(R (R Z6434 u55 55) u119 119),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u112 Z2385 112),(R (R Z7623 u55 55) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3437,Z5231⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5578,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1602 96),(R (R (R Z6859 u55 55) u68 68) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2775,Z3848⟩,⟨⟨(R u10 Z678 10),Z5825,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7030 u70 70),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z3048,Z4828⟩,⟨⟨(R u85 Z1070 85),Z6162,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2240,(R Z7439 u89 89),Z2240,Z2240⟩,(R u48 (R u32 Z3283 32) 48),Z5078⟩,⟨⟨Z1403,Z6578,Z1403,Z1403⟩,⟨(R u112 Z2434 112),(R Z7711 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3506,Z5265⟩⟩,⟨⟨⟨(R u10 Z475 10),Z5669,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1649 96),(R Z6888 u70 70),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2891 u119 119),Z3874⟩,⟨⟨Z773,Z5867,Z773,Z773⟩,⟨Z1992,Z7102,Z1992,Z1992⟩,Z3104,Z4900⟩,⟨⟨(R u85 Z1177 85),Z6290,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2287 112),(R (R Z7483 u55 55) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3327,Z5138⟩,⟨⟨(R u96 Z1444 96),Z6672,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2477 112),Z7774,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3616,Z5330⟩⟩⟩,⟨⟨⟨⟨Z161,Z5393,Z161,Z161⟩,⟨(R u32 Z1520 32),(R Z6742 u68 68),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2628,(R (R Z7838 u55 55) u119 119),Z2628,Z2628⟩,Z3703⟩,⟨⟨Z565,Z5720,Z565,Z565⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6951 u70 70) u82 82),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z2993 u114 114),Z4751⟩,⟨⟨Z941,(R (R (R Z6014 u55 55) u68 68) u119 119),Z941,Z941⟩,⟨(R u112 Z2070 112),(R (R (R Z7316 u55 55) u82 82) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3155 u117 117),Z4981⟩,⟨⟨(R u96 Z1242 96),(R Z6384 u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z7563 u55 55) u82 82) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3412,Z5189⟩⟩,⟨⟨⟨Z267,Z5508,Z267,Z267⟩,⟨(R u96 Z1560 96),(R (R (R Z6814 u55 55) u68 68) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2678 u114 114),Z3773⟩,⟨⟨(R Z639 u9 9),Z5752,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u98 Z1858 98),(R Z7003 u70 70),(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z3031,Z4783⟩,⟨⟨Z993,(R Z6090 u70 70),Z993,Z993⟩,⟨(R u41 Z2203 41),(R (R Z7393 u55 55) u119 119),(R u41 Z2203 41),(R u41 Z2203 41)⟩,Z3208,Z5063⟩,⟨⟨(R (R Z1359 u74 74) u82 82),Z6444,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u112 Z2389 112),Z7630,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3452,Z5240⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5597,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1607 96),(R (R (R Z6870 u55 55) u68 68) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2782 u114 114) u117 117),Z3855⟩,⟨⟨Z735,Z5830,Z735,Z735⟩,⟨Z1934,(R Z7035 u70 70),Z1934,Z1934⟩,Z3054,Z4848⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6244,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2255 48),(R Z7443 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3309 96) 112),Z5100⟩,⟨⟨(R Z1407 u89 89),Z6590,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2457 48),(R Z7722 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3536,Z5272⟩⟩,⟨⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z5692,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 Z1653 96),(R (R (R Z6897 u55 55) u70 70) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2930 113),Z3878⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5871,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2014,(R Z7125 u89 89),Z2014,Z2014⟩,Z3109,Z4911⟩,⟨⟨(R u85 Z1188 85),(R Z6306 u89 89),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u41 Z2306 41),Z7488,(R u41 Z2306 41),(R u41 Z2306 41)⟩,Z3335,Z5142⟩,⟨⟨(R u96 Z1451 96),Z6686,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2481 112),(R (R Z7791 u55 55) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3620,Z5345⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z5410,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1531 32),(R Z6777 u68 68),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2648,(R (R Z7845 u55 55) u119 119),Z2648,Z2648⟩,Z3756⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5733,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6968 u70 70),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R Z2998 u114 114),Z4763⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z6030 u70 70),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z7331,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,Z3163,Z4997⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R Z6398 u82 82),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2360 48),Z7603,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3424,Z5202⟩⟩,⟨⟨⟨Z300,Z5547,Z300,Z300⟩,⟨(R u32 Z1578 32),(R (R Z6833 u68 68) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2734,Z3823⟩,⟨⟨Z660,Z5782,Z660,Z660⟩,⟨Z1886,(R (R (R Z7012 u55 55) u70 70) u119 119),Z1886,Z1886⟩,Z3037,Z4814⟩,⟨⟨Z1022,Z6106,Z1022,Z1022⟩,⟨Z2223,(R Z7408 u82 82),Z2223,Z2223⟩,(R Z3235 u55 55),Z5068⟩,⟨⟨Z1374,(R Z6510 u89 89),Z1374,Z1374⟩,⟨(R u48 Z2407 48),(R (R (R Z7701 u55 55) u89 89) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3489,Z5250⟩⟩,⟨⟨⟨Z377,Z5627,Z377,Z377⟩,⟨(R u32 Z1636 32),(R (R (R Z6874 u55 55) u68 68) u119 119),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R Z2861 u55 55),Z3861⟩,⟨⟨Z739,Z5854,Z739,Z739⟩,⟨Z1953,Z7069,Z1953,Z1953⟩,Z3080,Z4877⟩,⟨⟨(R Z1119 u21 21),Z6260,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u112 Z2269 112),Z7459,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3319,Z5110⟩,⟨⟨Z1411,Z6608,Z1411,Z1411⟩,⟨(R u48 Z2467 48),(R Z7726 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3559,Z5288⟩⟩,⟨⟨⟨Z522,Z5696,Z522,Z522⟩,⟨(R u96 Z1657 96),(R (R (R Z6928 u55 55) u70 70) u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2959,Z3882⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5951,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2025,(R (R Z7148 u55 55) u119 119),Z2025,Z2025⟩,Z3119,Z4923⟩,⟨⟨(R u32 Z1209 32),Z6328,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2315,(R (R Z7513 u82 82) u89 89),Z2315,Z2315⟩,Z3352,Z5146⟩,⟨⟨(R u96 Z1458 96),(R (R Z6698 u55 55) u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2485 112),(R (R Z7804 u55 55) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3649,Z5359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z5415,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1535 32),(R Z6787 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2664,(R (R Z7850 u55 55) u119 119),Z2664,Z2664⟩,Z3761⟩,⟨⟨Z621,Z5743,Z621,Z621⟩,⟨Z1818,(R (R Z6984 u70 70) u89 89),Z1818,Z1818⟩,Z3009,Z4772⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z6048 u70 70) u82 82),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u41 (R u10 Z2140 10) 41),(R Z7352 u89 89),(R u41 (R u10 Z2140 10) 41),(R u41 (R u10 Z2140 10) 41)⟩,Z3180,Z5030⟩,⟨⟨(R u10 Z1315 10),Z6414,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u112 Z2375 112),Z7609,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3432,Z5223⟩⟩,⟨⟨⟨Z309,Z5562,Z309,Z309⟩,⟨(R u32 Z1582 32),(R (R Z6838 u68 68) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2749,Z3831⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5813,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R Z1894 u33 33),(R Z7024 u70 70),(R Z1894 u33 33),(R Z1894 u33 33)⟩,Z3044,Z4822⟩,⟨⟨(R (R Z1038 u68 68) u82 82),(R Z6126 u89 89),(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,⟨Z2235,(R (R Z7419 u55 55) u119 119),Z2235,Z2235⟩,(R Z3262 u119 119),Z5072⟩,⟨⟨Z1381,(R (R (R Z6520 u55 55) u89 89) u119 119),Z1381,Z1381⟩,⟨(R u112 Z2430 112),(R Z7707 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3498,Z5261⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5652,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1645 96),(R (R (R Z6880 u55 55) u68 68) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2879,Z3868⟩,⟨⟨Z761,Z5860,Z761,Z761⟩,⟨(R u98 Z1967 98),(R (R Z7078 u55 55) u119 119),(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z3092,Z4882⟩,⟨⟨Z1148,(R (R Z6278 u55 55) u119 119),Z1148,Z1148⟩,⟨(R u112 Z2279 112),Z7476,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3323,Z5122⟩,⟨⟨(R u32 Z1426 32),Z6656,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2473 112),(R Z7730 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3595,Z5303⟩⟩,⟨⟨⟨Z548,Z5704,Z548,Z548⟩,⟨(R u98 (R u66 Z1753 66) 98),(R Z6937 u70 70),(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,(R (R Z2971 u50 50) u57 57),Z4625⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5970 u68 68),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u48 Z2045 48),Z7164,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3126 u57 57),Z4929⟩,⟨⟨(R u32 Z1218 32),Z6342,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2335,(R Z7536 u82 82),Z2335,Z2335⟩,Z3380,Z5160⟩,⟨⟨Z1485,(R (R Z6722 u68 68) u70 70),Z1485,Z1485⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z7809,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,Z3665,Z5369⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5376,Z158,Z158⟩,⟨(R u85 Z1507 85),(R (R Z6730 u68 68) u70 70),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u113 Z2616 113),Z7817,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3697⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5713,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6944 u70 70),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2985,Z4743⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R (R Z5986 u68 68) u89 89),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u112 Z2064 112),Z7171,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3150,Z4942⟩,⟨⟨(R u96 Z1236 96),(R Z6370 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2344 u105 105),(R (R (R Z7557 u55 55) u82 82) u119 119),(R Z2344 u105 105),(R Z2344 u105 105)⟩,Z3394,Z5184⟩⟩,⟨⟨⟨Z261,Z5482,Z261,Z261⟩,⟨(R u96 Z1556 96),(R (R (R Z6795 u68 68) u82 82) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z2675 u114 114),Z3767⟩,⟨⟨Z633,Z5748,Z633,Z633⟩,⟨(R u98 Z1847 98),(R (R Z6990 u70 70) u89 89),(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z3028,Z4780⟩,⟨⟨Z989,(R Z6084 u70 70),Z989,Z989⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R Z7384 u55 55) u119 119),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3201,Z5060⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z6436 u55 55) u119 119),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2386 112),(R (R Z7627 u55 55) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3445,Z5232⟩⟩,⟨⟨⟨Z346,Z5579,Z346,Z346⟩,⟨(R u96 Z1603 96),(R Z6860 u68 68),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2776,Z3849⟩,⟨⟨Z695,Z5826,Z695,Z695⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z7031 u55 55) u70 70) u119 119),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z3049,Z4831⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6234,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u48 Z2243 48),(R (R (R Z7440 u55 55) u89 89) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3284 32) 48),Z5083⟩,⟨⟨Z1404,Z6582,Z1404,Z1404⟩,⟨(R u112 Z2435 112),(R Z7718 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3515,Z5266⟩⟩,⟨⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5671,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1650 96),(R (R Z6890 u70 70) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2892,Z3875⟩,⟨⟨Z774,Z5868,Z774,Z774⟩,⟨Z2004,(R (R Z7103 u55 55) u119 119),Z2004,Z2004⟩,Z3105,Z4904⟩,⟨⟨Z1180,(R Z6294 u82 82),Z1180,Z1180⟩,⟨Z2295,(R (R Z7484 u55 55) u119 119),Z2295,Z2295⟩,Z3328,Z5139⟩,⟨⟨(R u96 Z1445 96),(R (R Z6676 u55 55) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2478 112),(R (R Z7783 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3617,Z5336⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5394,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1521 32),(R (R (R Z6744 u55 55) u68 68) u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2645,(R (R Z7839 u55 55) u119 119),Z2645,Z2645⟩,Z3704⟩,⟨⟨(R u10 Z567 10),Z5727,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1796,(R (R (R (R Z6955 u55 55) u70 70) u82 82) u119 119),Z1796,Z1796⟩,(R Z2994 u114 114),Z4755⟩,⟨⟨(R Z958 u51 51),(R (R (R Z6016 u55 55) u68 68) u119 119),(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u112 Z2073 112),Z7323,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3156 u117 117),Z4992⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z6388 u55 55) u82 82) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z7584 u55 55) u89 89) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3417,Z5192⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5511,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1573 32),(R Z6817 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u49 Z2686 49),Z3774⟩,⟨⟨(R Z640 u9 9),Z5775,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R Z1869 u68 68),(R (R (R Z7005 u55 55) u70 70) u119 119),(R Z1869 u68 68),(R Z1869 u68 68)⟩,Z3032,Z4787⟩,⟨⟨Z999,(R Z6094 u70 70),Z999,Z999⟩,⟨(R u41 Z2204 41),(R (R Z7394 u55 55) u119 119),(R u41 Z2204 41),(R u41 Z2204 41)⟩,Z3210,Z5064⟩,⟨⟨Z1360,Z6448,Z1360,Z1360⟩,⟨(R u48 Z2402 48),(R Z7697 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3460,Z5242⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5601,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1628 32),(R Z6871 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R Z2783 u114 114) u117 117),Z3858⟩,⟨⟨Z736,Z5831,Z736,Z736⟩,⟨Z1948,(R Z7036 u70 70),Z1948,Z1948⟩,Z3075,Z4854⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z6250 u89 89),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2259 48),Z7455,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5101⟩,⟨⟨(R Z1408 u89 89),Z6594,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2461 48),(R (R (R Z7723 u55 55) u89 89) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3540,Z5280⟩⟩,⟨⟨⟨Z512,Z5693,Z512,Z512⟩,⟨(R u96 Z1654 96),(R Z6899 u70 70),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2942 u89 89) u105 105),Z3879⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5879 u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2016,Z7137,Z2016,Z2016⟩,Z3113,Z4915⟩,⟨⟨Z1191,(R Z6308 u89 89),Z1191,Z1191⟩,⟨(R u41 Z2312 41),(R (R (R Z7497 u55 55) u82 82) u119 119),(R u41 Z2312 41),(R u41 Z2312 41)⟩,Z3337,Z5143⟩,⟨⟨(R u96 Z1452 96),(R (R Z6690 u55 55) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2482 112),(R (R Z7792 u55 55) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3642,Z5353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z5411,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1532 32),(R Z6778 u68 68),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7847,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3758⟩,⟨⟨(R Z616 u68 68),Z5738,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6969 u70 70),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2999,Z4767⟩,⟨⟨Z967,(R Z6038 u70 70),Z967,Z967⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R Z7344 u89 89),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,Z3168,Z5001⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R Z6400 u82 82),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2361 48),Z7606,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3427,Z5203⟩⟩,⟨⟨⟨Z302,Z5548,Z302,Z302⟩,⟨(R u32 Z1579 32),(R (R (R (R Z6835 u55 55) u68 68) u89 89) u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2736,Z3826⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5784,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1887,(R Z7013 u70 70),Z1887,Z1887⟩,Z3041,Z4818⟩,⟨⟨Z1024,Z6110,Z1024,Z1024⟩,⟨Z2224,(R Z7409 u82 82),Z2224,Z2224⟩,(R Z3236 u55 55),Z5069⟩,⟨⟨Z1375,(R Z6512 u89 89),Z1375,Z1375⟩,⟨(R u48 Z2411 48),(R Z7702 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3493,Z5253⟩⟩,⟨⟨⟨Z378,Z5634,Z378,Z378⟩,⟨(R u32 Z1642 32),(R Z6877 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2864 u55 55),Z3863⟩,⟨⟨Z740,Z5855,Z740,Z740⟩,⟨(R u98 Z1955 98),(R Z7071 u89 89),(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z3081,Z4878⟩,⟨⟨(R u85 Z1125 85),Z6262,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u112 Z2273 112),Z7460,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3320,Z5116⟩,⟨⟨(R Z1412 u89 89),(R (R Z6614 u55 55) u119 119),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2468 48),(R (R (R Z7727 u55 55) u89 89) u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3560,Z5291⟩⟩,⟨⟨⟨Z531,Z5699,Z531,Z531⟩,⟨(R u96 Z1658 96),(R Z6929 u70 70),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2962,Z3884⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z5954 u68 68) u70 70),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z2027 u119 119),Z7149,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3120,Z4924⟩,⟨⟨(R u32 Z1210 32),(R (R Z6334 u55 55) u119 119),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2319,(R (R Z7517 u82 82) u89 89),Z2319,Z2319⟩,Z3357,Z5147⟩,⟨⟨Z1463,(R (R Z6700 u55 55) u119 119),Z1463,Z1463⟩,⟨(R u112 Z2487 112),Z7805,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3651,Z5360⟩⟩⟩,⟨⟨⟨⟨Z249,Z5416,Z249,Z249⟩,⟨(R u96 Z1546 96),(R (R (R Z6789 u55 55) u68 68) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2671,(R (R Z7851 u55 55) u119 119),Z2671,Z2671⟩,Z3762⟩,⟨⟨Z622,Z5744,Z622,Z622⟩,⟨Z1828,(R (R Z6986 u70 70) u89 89),Z1828,Z1828⟩,Z3018,Z4773⟩,⟨⟨(R Z984 u81 81),(R Z6050 u70 70),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u41 (R u10 Z2143 10) 41),(R (R Z7366 u55 55) u119 119),(R u41 (R u10 Z2143 10) 41),(R u41 (R u10 Z2143 10) 41)⟩,Z3181,Z5053⟩,⟨⟨Z1316,Z6416,Z1316,Z1316⟩,⟨(R u112 Z2376 112),Z7610,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3433,Z5227⟩⟩,⟨⟨⟨Z310,Z5563,Z310,Z310⟩,⟨(R u96 Z1599 96),(R (R (R Z6852 u55 55) u68 68) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2750,Z3832⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5816,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1896 u33 33),(R Z7026 u70 70),(R Z1896 u33 33),(R Z1896 u33 33)⟩,Z3045,Z4823⟩,⟨⟨(R (R Z1039 u68 68) u82 82),Z6134,(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,⟨(R Z2236 u105 105),Z7421,(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3264,Z5075⟩,⟨⟨Z1394,(R Z6524 u89 89),Z1394,Z1394⟩,⟨(R u112 Z2431 112),(R (R (R Z7708 u55 55) u89 89) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3500,Z5262⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5658,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u96 Z1646 96),(R Z6882 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2887 u119 119),Z3869⟩,⟨⟨Z764,Z5863,Z764,Z764⟩,⟨Z1977,Z7080,Z1977,Z1977⟩,Z3094,Z4895⟩,⟨⟨(R (R Z1170 u21 21) u55 55),(R (R Z6280 u55 55) u119 119),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u112 Z2281 112),Z7477,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3324,Z5127⟩,⟨⟨(R u32 Z1430 32),(R (R Z6660 u55 55) u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2474 112),(R Z7731 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3613,Z5304⟩⟩,⟨⟨⟨Z557,Z5705,Z557,Z557⟩,⟨(R u98 (R u66 Z1756 66) 98),(R Z6938 u70 70),(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,Z2975,Z4734⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5974 u68 68) u82 82),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u48 Z2048 48),(R (R Z7167 u55 55) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3130 u57 57),Z4931⟩,⟨⟨(R u32 Z1221 32),Z6344,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2336,(R Z7537 u82 82),Z2336,Z2336⟩,Z3384,Z5167⟩,⟨⟨(R Z1490 u21 21),(R (R Z6723 u68 68) u70 70),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u113 Z2603 113),(R (R Z7812 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3668,Z5370⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5380,Z159,Z159⟩,⟨(R u85 Z1512 85),(R (R Z6737 u68 68) u89 89),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u113 Z2617 113),Z7836,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3699⟩,⟨⟨(R Z563 u67 67),Z5715,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6945 u70 70),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2988,Z4745⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R Z6006 u68 68),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u112 Z2065 112),Z7301,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3152 u117 117),Z4946⟩,⟨⟨(R u96 Z1238 96),(R Z6378 u82 82),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2346 u105 105),(R (R (R Z7561 u55 55) u82 82) u119 119),(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3397,Z5185⟩⟩,⟨⟨⟨Z262,Z5501,Z262,Z262⟩,⟨(R u96 Z1558 96),(R (R (R (R Z6802 u55 55) u68 68) u82 82) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2676 u114 114),Z3769⟩,⟨⟨Z634,Z5750,Z634,Z634⟩,⟨Z1852,(R (R Z6991 u70 70) u89 89),Z1852,Z1852⟩,Z3029,Z4781⟩,⟨⟨Z991,(R (R (R Z6086 u55 55) u70 70) u119 119),Z991,Z991⟩,⟨Z2189,Z7385,Z2189,Z2189⟩,Z3202,Z5061⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z6440,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2387 112),(R (R Z7628 u55 55) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3446,Z5236⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5580,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1604 96),(R Z6861 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2780,Z3852⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5827,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z7032 u55 55) u70 70) u119 119),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z3050,Z4839⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z6238 u82 82),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u48 Z2249 48),(R Z7441 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u112 (R u96 Z3300 96) 112),Z5091⟩,⟨⟨Z1405,(R (R Z6586 u55 55) u119 119),Z1405,Z1405⟩,⟨(R u112 Z2436 112),(R (R (R Z7719 u55 55) u89 89) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3528,Z5267⟩⟩,⟨⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z5679,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u96 Z1651 96),(R Z6892 u70 70),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2921 113),Z3876⟩,⟨⟨Z775,Z5869,Z775,Z775⟩,⟨Z2007,Z7106,Z2007,Z2007⟩,Z3107,Z4908⟩,⟨⟨(R u85 Z1185 85),Z6298,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u41 Z2301 41),(R (R Z7485 u55 55) u119 119),(R u41 Z2301 41),(R u41 Z2301 41)⟩,Z3331,Z5140⟩,⟨⟨(R u96 Z1446 96),Z6682,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2479 112),(R (R Z7787 u55 55) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3618,Z5337⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5404,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1522 32),(R (R Z6768 u68 68) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2646,Z7841,Z2646,Z2646⟩,Z3706⟩,⟨⟨Z590,Z5730,Z590,Z590⟩,⟨Z1797,(R Z6963 u70 70),Z1797,Z1797⟩,(R Z2996 u114 114),Z4757⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R Z6018 u68 68),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u41 Z2084 41),Z7326,(R u41 Z2084 41),(R u41 Z2084 41)⟩,(R Z3157 u117 117),Z4994⟩,⟨⟨(R u96 Z1245 96),(R Z6390 u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2351 48),(R (R Z7601 u55 55) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3418,Z5196⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5524,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1575 32),(R (R Z6830 u68 68) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u49 Z2687 49),Z3793⟩,⟨⟨(R Z643 u9 9),Z5776,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1871,(R Z7006 u70 70),Z1871,Z1871⟩,Z3034,Z4793⟩,⟨⟨Z1005,(R Z6098 u70 70),Z1005,Z1005⟩,⟨(R u41 Z2205 41),(R Z7403 u82 82),(R u41 Z2205 41),(R u41 Z2205 41)⟩,(R Z3233 u55 55),Z5066⟩,⟨⟨Z1364,(R Z6498 u89 89),Z1364,Z1364⟩,⟨(R u48 Z2404 48),(R Z7699 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3465,Z5247⟩⟩,⟨⟨⟨Z354,Z5603,Z354,Z354⟩,⟨(R u32 Z1632 32),(R Z6872 u68 68),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R Z2784 u117 117),Z3859⟩,⟨⟨Z737,Z5840,Z737,Z737⟩,⟨(R Z1950 u34 34),Z7053,(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z3077,Z4859⟩,⟨⟨Z1095,(R Z6252 u89 89),Z1095,Z1095⟩,⟨(R u48 Z2260 48),(R (R Z7457 u55 55) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3317,Z5104⟩,⟨⟨(R Z1409 u89 89),Z6596,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2462 48),(R Z7724 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3553,Z5286⟩⟩,⟨⟨⟨Z518,Z5694,Z518,Z518⟩,⟨(R u96 Z1655 96),(R Z6917 u70 70),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2946,Z3880⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z5938 u55 55) u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2018,(R (R Z7141 u55 55) u119 119),Z2018,Z2018⟩,Z3114,Z4916⟩,⟨⟨(R Z1199 u119 119),Z6314,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u41 Z2313 41),(R Z7498 u82 82),(R u41 Z2313 41),(R u41 Z2313 41)⟩,Z3339,Z5144⟩,⟨⟨(R u96 Z1456 96),(R (R Z6692 u55 55) u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2483 112),(R (R Z7793 u55 55) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3644,Z5355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z5413,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1533 32),(R (R Z6782 u68 68) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7848,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3759⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5741,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6970 u70 70),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z3005,Z4768⟩,⟨⟨Z969,(R Z6042 u70 70),Z969,Z969⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R Z7345 u89 89),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,Z3175,Z5007⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R Z6406 u89 89),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2362 48),Z7607,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3428,Z5211⟩⟩,⟨⟨⟨Z304,Z5560,Z304,Z304⟩,⟨(R u32 Z1580 32),(R (R Z6836 u68 68) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2743,Z3829⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5785,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1891,(R Z7014 u70 70),Z1891,Z1891⟩,Z3042,Z4820⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R Z6114 u82 82),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z2225,(R Z7410 u82 82),Z2225,Z2225⟩,Z3260,Z5070⟩,⟨⟨Z1376,(R Z6516 u89 89),Z1376,Z1376⟩,⟨(R u112 Z2428 112),(R Z7703 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3495,Z5258⟩⟩,⟨⟨⟨Z379,Z5636,Z379,Z379⟩,⟨(R u96 Z1643 96),(R (R (R Z6878 u55 55) u68 68) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2865 u55 55),Z3864⟩,⟨⟨Z748,Z5856,Z748,Z748⟩,⟨(R u98 Z1956 98),Z7073,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z3082,Z4879⟩,⟨⟨(R u85 Z1130 85),Z6270,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u112 Z2274 112),(R (R Z7464 u55 55) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3321,Z5117⟩,⟨⟨(R u32 Z1419 32),(R (R Z6616 u55 55) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z7728 u55 55) u89 89) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3561,Z5293⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z5700,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u98 Z1749 98),(R Z6933 u70 70),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2965,Z3885⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z5956 u68 68) u70 70),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z2028 u119 119),(R (R Z7159 u55 55) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3121,Z4926⟩,⟨⟨(R u32 Z1212 32),(R (R Z6336 u55 55) u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2329,(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),Z2329,Z2329⟩,Z3372,Z5148⟩,⟨⟨Z1466,(R (R Z6713 u68 68) u70 70),Z1466,Z1466⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z7807,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3654,Z5363⟩⟩⟩,⟨⟨⟨⟨Z251,Z5453,Z251,Z251⟩,⟨(R u96 Z1547 96),(R Z6790 u68 68),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2672,Z3763⟩,⟨⟨Z627,Z5745,Z627,Z627⟩,⟨(R Z1844 u34 34),(R (R Z6987 u70 70) u89 89),(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R (R Z3023 u51 51) u57 57),Z4776⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z6058 u70 70) u89 89),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u41 (R u10 Z2146 10) 41),(R (R Z7373 u55 55) u119 119),(R u41 (R u10 Z2146 10) 41),(R u41 (R u10 Z2146 10) 41)⟩,Z3182,Z5056⟩,⟨⟨(R u10 Z1317 10),Z6426,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u112 Z2377 112),(R (R Z7619 u55 55) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3434,Z5229⟩⟩,⟨⟨⟨Z320,Z5564,Z320,Z320⟩,⟨(R u96 Z1600 96),(R Z6853 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2754,Z3842⟩,⟨⟨(R u10 Z676 10),Z5823,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1897 u33 33),(R (R (R Z7027 u55 55) u70 70) u119 119),(R Z1897 u33 33),(R Z1897 u33 33)⟩,Z3046,Z4824⟩,⟨⟨(R Z1040 u68 68),(R (R Z6154 u55 55) u119 119),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z2237 u105 105),(R Z7435 u89 89),(R Z2237 u105 105),(R Z2237 u105 105)⟩,(R u48 (R u32 Z3274 32) 48),Z5076⟩,⟨⟨Z1395,(R Z6526 u89 89),Z1395,Z1395⟩,⟨(R u112 Z2432 112),(R Z7709 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3503,Z5263⟩⟩,⟨⟨⟨(R u10 Z471 10),Z5666,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1647 96),(R Z6883 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R Z2888 u119 119),Z3870⟩,⟨⟨Z767,Z5864,Z767,Z767⟩,⟨Z1981,(R (R (R Z7091 u55 55) u82 82) u119 119),Z1981,Z1981⟩,Z3101,Z4896⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z6286,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u112 Z2285 112),Z7478,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3325,Z5133⟩,⟨⟨(R u32 Z1432 32),Z6668,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2475 112),(R Z7732 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3614,Z5305⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z5706,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6940 u70 70),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,Z2978,Z4737⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5978 u68 68),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u48 Z2050 48),(R (R Z7168 u55 55) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3131 u57 57),Z4932⟩,⟨⟨(R u96 Z1229 96),(R Z6350 u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2341,(R (R (R Z7542 u55 55) u82 82) u119 119),Z2341,Z2341⟩,Z3385,Z5173⟩,⟨⟨(R u85 Z1500 85),(R (R Z6725 u68 68) u70 70),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u113 Z2604 113),(R (R Z7813 u55 55) u119 119),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3670,Z5371⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5381,Z160,Z160⟩,⟨(R Z1515 u89 89),(R Z6740 u68 68),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2626 u119 119),(R (R Z7837 u55 55) u119 119),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3701⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5716,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6950 u70 70) u82 82),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2991,Z4746⟩,⟨⟨Z936,(R Z6008 u68 68),Z936,Z936⟩,⟨(R u112 Z2067 112),(R (R Z7303 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3153 u117 117),Z4971⟩,⟨⟨(R u96 Z1241 96),(R Z6380 u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2347 u105 105),(R (R (R Z7562 u55 55) u82 82) u119 119),(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3399,Z5186⟩⟩,⟨⟨⟨Z263,Z5505,Z263,Z263⟩,⟨(R u96 Z1559 96),(R (R Z6803 u68 68) u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z2677 u114 114),Z3771⟩,⟨⟨Z638,Z5751,Z638,Z638⟩,⟨(R u98 Z1856 98),(R Z7001 u70 70),(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z3030,Z4782⟩,⟨⟨Z992,(R (R (R Z6088 u55 55) u70 70) u119 119),Z992,Z992⟩,⟨(R u41 Z2191 41),(R (R Z7388 u55 55) u119 119),(R u41 Z2191 41),(R u41 Z2191 41)⟩,Z3207,Z5062⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z6442,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2388 112),(R (R Z7629 u55 55) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3451,Z5237⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5581,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1606 96),(R Z6862 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2781 u114 114) u117 117),Z3854⟩,⟨⟨Z724,Z5829,Z724,Z724⟩,⟨Z1924,(R (R (R Z7033 u55 55) u70 70) u119 119),Z1924,Z1924⟩,Z3052,Z4843⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6242,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2254 48),(R Z7442 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3306 96) 112),Z5097⟩,⟨⟨Z1406,(R (R Z6588 u55 55) u119 119),Z1406,Z1406⟩,⟨(R u48 Z2456 48),(R Z7720 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3531,Z5271⟩⟩,⟨⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z5681,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1652 96),(R Z6895 u70 70),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2924 113),Z3877⟩,⟨⟨Z777,Z5870,Z777,Z777⟩,⟨Z2010,(R (R (R Z7124 u55 55) u89 89) u119 119),Z2010,Z2010⟩,Z3108,Z4910⟩,⟨⟨(R u85 Z1186 85),Z6300,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u41 Z2302 41),Z7486,(R u41 Z2302 41),(R u41 Z2302 41)⟩,Z3333,Z5141⟩,⟨⟨(R u96 Z1450 96),Z6684,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2480 112),Z7789,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3619,Z5342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z5405,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1523 32),(R (R (R Z6775 u55 55) u68 68) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2647,(R (R Z7844 u55 55) u119 119),Z2647,Z2647⟩,Z3733⟩,⟨⟨Z601,Z5731,Z601,Z601⟩,⟨Z1799,(R (R (R Z6967 u55 55) u70 70) u119 119),Z1799,Z1799⟩,(R Z2997 u114 114),Z4758⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R Z6026 u68 68),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),Z7330,(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,Z3158,Z4996⟩,⟨⟨Z1255,(R Z6392 u82 82),Z1255,Z1255⟩,⟨(R u48 Z2352 48),Z7602,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3420,Z5197⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5537,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1576 32),(R (R Z6831 u68 68) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u49 Z2698 49),Z3799⟩,⟨⟨(R Z644 u9 9),Z5781,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1885,(R Z7010 u70 70),Z1885,Z1885⟩,Z3035,Z4812⟩,⟨⟨Z1015,(R Z6100 u70 70),Z1015,Z1015⟩,⟨Z2209,(R (R (R Z7407 u55 55) u82 82) u119 119),Z2209,Z2209⟩,Z3234,Z5067⟩,⟨⟨Z1373,(R Z6502 u89 89),Z1373,Z1373⟩,⟨(R u48 Z2405 48),(R Z7700 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3488,Z5248⟩⟩,⟨⟨⟨Z372,Z5624,Z372,Z372⟩,⟨(R u32 Z1633 32),(R Z6873 u68 68),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R (R Z2785 u114 114) u117 117),Z3860⟩,⟨⟨Z738,Z5849,Z738,Z738⟩,⟨(R u98 Z1951 98),Z7060,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3078,Z4863⟩,⟨⟨Z1114,Z6258,Z1114,Z1114⟩,⟨(R u48 Z2261 48),Z7458,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3318,Z5105⟩,⟨⟨(R Z1410 u89 89),Z6606,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2466 48),(R Z7725 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3555,Z5287⟩⟩,⟨⟨⟨Z519,Z5695,Z519,Z519⟩,⟨(R u96 Z1656 96),(R Z6926 u70 70),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2958,Z3881⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5943,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z2024 u119 119),Z7146,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3115,Z4921⟩,⟨⟨(R u32 Z1206 32),Z6326,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u41 Z2314 41),(R Z7500 u82 82),(R u41 Z2314 41),(R u41 Z2314 41)⟩,Z3351,Z5145⟩,⟨⟨(R u96 Z1457 96),(R (R Z6696 u55 55) u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2484 112),Z7794,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3647,Z5357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z5414,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1534 32),(R Z6784 u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2659,(R (R Z7849 u55 55) u119 119),Z2659,Z2659⟩,Z3760⟩,⟨⟨Z620,Z5742,Z620,Z620⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z6983 u70 70) u89 89),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z3006,Z4770⟩,⟨⟨Z980,(R (R Z6046 u70 70) u82 82),Z980,Z980⟩,⟨Z2136,(R (R (R Z7349 u55 55) u89 89) u119 119),Z2136,Z2136⟩,Z3179,Z5015⟩,⟨⟨Z1307,(R Z6408 u89 89),Z1307,Z1307⟩,⟨(R u48 Z2364 48),(R (R Z7608 u55 55) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3430,Z5217⟩⟩,⟨⟨⟨Z308,Z5561,Z308,Z308⟩,⟨(R u32 Z1581 32),(R (R Z6837 u68 68) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2748,Z3830⟩,⟨⟨(R Z668 u69 69),Z5787,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1892 u33 33),(R (R (R Z7023 u55 55) u70 70) u119 119),(R Z1892 u33 33),(R Z1892 u33 33)⟩,Z3043,Z4821⟩,⟨⟨(R Z1037 u82 82),Z6118,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2233,Z7418,Z2233,Z2233⟩,(R Z3261 u119 119),Z5071⟩,⟨⟨Z1380,(R (R (R Z6518 u55 55) u89 89) u119 119),Z1380,Z1380⟩,⟨(R u112 Z2429 112),(R Z7706 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3496,Z5259⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5649,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1644 96),(R (R (R Z6879 u55 55) u68 68) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2866,Z3866⟩,⟨⟨Z749,Z5857,Z749,Z749⟩,⟨Z1958,Z7076,Z1958,Z1958⟩,Z3086,Z4880⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z6272,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u112 Z2275 112),(R (R Z7475 u55 55) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3322,Z5120⟩,⟨⟨(R u32 Z1425 32),Z6628,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2472 112),(R (R (R Z7729 u55 55) u89 89) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3572,Z5298⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z5702,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u98 (R u66 Z1751 66) 98),(R (R Z6935 u70 70) u89 89),(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,(R (R Z2970 u50 50) u57 57),Z3886⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5966 u68 68),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2039 48),(R (R Z7163 u55 55) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3125,Z4927⟩,⟨⟨(R u32 Z1215 32),Z6338,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2330,(R (R (R Z7535 u55 55) u82 82) u119 119),Z2330,Z2330⟩,Z3375,Z5152⟩,⟨⟨Z1472,(R (R (R Z6720 u68 68) u70 70) u89 89),Z1472,Z1472⟩,⟨(R u113 Z2512 113),(R (R Z7808 u55 55) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3658,Z5368⟩⟩⟩,⟨⟨⟨⟨Z255,Z5459,Z255,Z255⟩,⟨(R u96 Z1548 96),(R Z6791 u68 68),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2673,Z3764⟩,⟨⟨Z628,Z5746,Z628,Z628⟩,⟨(R u98 Z1845 98),(R (R (R (R Z6988 u55 55) u70 70) u89 89) u119 119),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R (R Z3025 u51 51) u57 57),Z4778⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z6066 u70 70),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u98 Z2176 98),Z7374,(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3184,Z5057⟩,⟨⟨(R u10 Z1324 10),Z6428,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u112 Z2378 112),Z7622,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3436,Z5230⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5565,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1601 96),(R Z6857 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2774,Z3847⟩,⟨⟨(R u10 Z677 10),Z5824,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1899,(R Z7028 u70 70),Z1899,Z1899⟩,Z3047,Z4825⟩,⟨⟨(R (R Z1041 u68 68) u82 82),(R (R Z6156 u55 55) u119 119),(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R Z2238 u105 105),(R Z7438 u89 89),(R Z2238 u105 105),(R Z2238 u105 105)⟩,(R u48 (R u32 Z3280 32) 48),Z5077⟩,⟨⟨Z1396,(R Z6528 u89 89),Z1396,Z1396⟩,⟨(R u112 Z2433 112),(R Z7710 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3505,Z5264⟩⟩,⟨⟨⟨(R u10 Z472 10),Z5668,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1648 96),(R (R Z6887 u70 70) u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z2890 u119 119),Z3873⟩,⟨⟨Z768,Z5866,Z768,Z768⟩,⟨Z1990,Z7101,Z1990,Z1990⟩,Z3103,Z4897⟩,⟨⟨(R u85 Z1175 85),Z6288,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2286 112),(R (R Z7479 u55 55) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3326,Z5137⟩,⟨⟨(R u96 Z1440 96),Z6670,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2476 112),(R (R Z7772 u55 55) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3615,Z5306⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z5707,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1765,(R (R (R Z6942 u55 55) u70 70) u119 119),Z1765,Z1765⟩,Z2979,Z4739⟩,⟨⟨(R Z905 u50 50),(R Z5979 u68 68),(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u112 Z2058 112),(R (R Z7169 u55 55) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3132,Z4939⟩,⟨⟨(R u96 Z1232 96),(R (R Z6358 u82 82) u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2342 u105 105),(R Z7545 u82 82),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3392,Z5178⟩,⟨⟨(R u85 Z1501 85),(R (R (R (R Z6727 u55 55) u68 68) u70 70) u119 119),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u113 Z2605 113),(R (R Z7814 u55 55) u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3672,Z5372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21271 ok21271)
