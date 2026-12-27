import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s36894 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 918823944382414872) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 837755297430192156) (lf 1450033) (lf 1450033)) (node (lf 7583965201) (lf 8560172030501967134728) (lf 7583965201) (lf 7583965201)) (node (lf 1085498367919390896) (lf 107756703334426) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 96217938911371) (lf 810740302842593320) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825655833) (lf 1116985074618269736) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164759) (lf 945832893065084940) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727731871803) (lf 1044942872669356068) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 963870386419859607) (lf 918836589504331834) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228309023) (lf 82465788272662) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 1062927584633077774) (lf 16980353243) (lf 16980353243)) (node (lf 3522841) (lf 945863679390810162) (lf 3522841) (lf 3522841))) (node (node (lf 29689901285415) (lf 6420178585559972954128) (lf 29689901285415) (lf 29689901285415)) (node (lf 57729259970569) (lf 8707493781512778776584) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803241) (lf 1107967979624366102) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408225) (lf 9224480031222948347974) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40133852274697) (lf 819744752848519196) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686289) (lf 9298140883638609985564) (lf 11879686289) (lf 11879686289)) (node (lf 8929188018558074372242) (lf 9076842994153359736840) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68177573347380) (lf 1126007667169984538) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 97316511015053) (lf 94568939323436) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622825) (lf 7896161328929044070458) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 8560235083095773691916) (lf 5973385289) (lf 5973385289)) (node (lf 68727329366077) (lf 1108000964973576228) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 50029859676187) (lf 131952334995528) (lf 50029859676187) (lf 50029859676187)) (node (lf 1056831) (lf 8657453082) (lf 1056831) (lf 1056831)) (node (lf 14967070935) (lf 8781532962685419290638) (lf 14967070935) (lf 14967070935)) (node (lf 3506473) (lf 1071972167417741362) (lf 3506473) (lf 3506473))) (node (node (lf 89464347826477860678565896) (lf 8043618164838932889616) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7315628109) (lf 675614714251886600) (lf 7315628109) (lf 7315628109)) (node (lf 132507057873101) (lf 1062931982679687190) (lf 132507057873101) (lf 132507057873101)) (lf 3449251))) (node (node (node (lf 42334217707533) (lf 1134996726765027356) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363464596172608782372) (lf 9297942726354516951070) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14564368581) (lf 9076473701182937939980) (lf 14564368581) (lf 14564368581)) (node (lf 7986659382) (lf 1099005860212703258) (lf 7986659382) (lf 7986659382))) (node (node (lf 10537345171) (lf 954858789453594670) (lf 10537345171) (lf 10537345171)) (node (lf 12752224443) (lf 630578723279699976) (lf 12752224443) (lf 12752224443)) (node (lf 8255152219) (lf 7748308128972945932302) (lf 8255152219) (lf 8255152219)) (node (lf 16846348511) (lf 130849266090022) (lf 16846348511) (lf 16846348511))) (node (node (lf 17044242358287) (lf 1117005968225271886) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 8657453092) (lf 1515697) (lf 1515697)) (node (lf 729169) (lf 8707908115977032499214) (lf 729169) (lf 729169)) (node (lf 3522875) (lf 9224263857341322543172) (lf 3522875) (lf 3522875))) (node (node (lf 3020201997) (lf 8855148807692109463576) (lf 3020201997) (lf 3020201997)) (node (lf 1695823) (lf 1098953083653931016) (lf 1695823) (lf 1695823)) (node (lf 7517102158) (lf 8560235088593331830806) (lf 7517102158) (lf 7517102158)) (lf 878288798419763216))) (node (node (node (lf 918828892453732493) (lf 918841536971112478) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65424633258007) (lf 981871586225750046) (lf 65424633258007) (lf 65424633258007)) (node (lf 65427317907479) (lf 1044912086343516172) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955257345633878072) (lf 127550328455204) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 47832447000599) (lf 1116991674574110772) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 1098966829160628236) (lf 12685107381) (lf 12685107381)) (node (lf 137453853442267) (lf 78067876003854) (lf 137453853442267) (lf 137453853442267)) (node (lf 3375365) (lf 1098987168514752550) (lf 3375365) (lf 3375365))) (node (node (lf 8191210140627843072142) (lf 1117012565295038554) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630279) (lf 107762944606258) (lf 1630279) (lf 1630279)) (node (lf 999920078052524192) (lf 945838390623027222) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3457357) (lf 8560235114981610897478) (lf 3457357) (lf 3457357))) (node (node (lf 3288719375) (lf 7895918118056491204636) (lf 3288719375) (lf 3288719375)) (node (lf 1071978771065200838) (lf 1044909887320277000) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 62129722695729) (lf 127550328438810) (lf 62129722695729) (lf 62129722695729)) (lf 1116982327450206224)))) (node (node (node (node (lf 1597587) (lf 963859940656201752) (lf 1597587) (lf 1597587)) (node (lf 7583703087) (lf 7896044218846057807900) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 8560181037701221892104) (lf 16174948557) (lf 16174948557)) (node (lf 16846332147) (lf 129749620244506) (lf 16846332147) (lf 16846332147))) (node (node (lf 927828394321764490) (lf 918826693899681832) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639541) (lf 783720897994670124) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 1098955282677383180) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599027) (lf 1126007667169984548) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330573028833030774806) (lf 981886984287633466) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819325087) (lf 882787998994300950) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 882783596854001678) (lf 14832803997) (lf 14832803997)) (node (lf 3473693) (lf 1098986069003108402) (lf 3473693) (lf 3473693))) (node (node (lf 1384489) (lf 7526983229984559317008) (lf 1384489) (lf 1384489)) (node (lf 6107553869) (lf 639585916293333000) (lf 6107553869) (lf 6107553869)) (node (lf 16644907176) (lf 891795194289373206) (lf 16644907176) (lf 16644907176)) (node (lf 3514795) (lf 9003074072938827055186) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92369178460297) (lf 107212853280796) (lf 92369178460297) (lf 92369178460297)) (node (lf 16174686353) (lf 6862963501421172195358) (lf 16174686353) (lf 16174686353)) (node (lf 51132995625029) (lf 639588115450806284) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028021) (lf 1071965570347876378) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114910844559503) (lf 963864889196724268) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094124083) (lf 9150566947541339553850) (lf 4094124083) (lf 4094124083)) (node (lf 5973286937) (lf 9224317869750525509644) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672121417788) (lf 1108013059601661988) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 49481915809819) (lf 927853684363739212) (lf 49481915809819) (lf 49481915809819)) (node (lf 466993) (lf 127554154201114) (lf 466993) (lf 466993)) (node (lf 14967038159) (lf 7748524301755060109326) (lf 14967038159) (lf 14967038159)) (node (lf 3457327) (lf 1062977062656868402) (lf 3457327) (lf 3457327))) (node (node (lf 127555698294953) (lf 6420169582758764707864) (lf 127555698294953) (lf 127555698294953)) (node (lf 130306155323589) (lf 8559964864919107715080) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 1125982378402398230) (lf 130307900154029) (lf 130307900154029)) (lf 3375485))) (node (node (node (lf 112709673787531) (lf 774708756708950046) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443187381) (lf 8043600158137004769310) (lf 16443187381) (lf 16443187381)) (node (lf 16443416773) (lf 891789696731136012) (lf 16443416773) (lf 16443416773)) (node (lf 16712130743) (lf 1099008059235991578) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147990681) (lf 1080959579020197934) (lf 12147990681) (lf 12147990681)) (node (lf 16778772667) (lf 1044909887320236040) (lf 16778772667) (lf 16778772667)) (node (lf 67626341195859) (lf 9224047654872394416142) (lf 67626341195859) (lf 67626341195859)) (node (lf 16846151871) (lf 891820483057057830) (lf 16846151871) (lf 16846151871))) (node (node (lf 52228882915343) (lf 981901277938794580) (lf 52228882915343) (lf 52228882915343)) (node (lf 1614019) (lf 108860308766756) (lf 1614019) (lf 1614019)) (node (lf 663585) (lf 8781713106670514438158) (lf 663585) (lf 663585)) (node (lf 3473729) (lf 9076743947946906239044) (lf 3473729) (lf 3473729))) (node (node (lf 59926403915789) (lf 7896026202248525037592) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 882780298319003656) (lf 7449731143) (lf 7449731143)) (node (lf 16175194347) (lf 9076743922658138800150) (lf 16175194347) (lf 16175194347)) (lf 810737552788455440))) (node (node (node (lf 43433863553039) (lf 954870333990141982) (lf 43433863553039) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 8855364983772758523934) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 1107962482066227212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775456473) (lf 135247849373732) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 47282624069655) (lf 918834390481076278) (lf 47282624069655) (lf 47282624069655)) (node (lf 12685058221) (lf 78067741761550) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 945833992576598030) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 1071972167417741350) (lf 3547567) (lf 3547567))) (node (node (lf 270361) (lf 1135043456478969976) (lf 270361) (lf 270361)) (node (lf 5771952199) (lf 891820483057057825) (lf 5771952199) (lf 5771952199)) (node (lf 1990851) (lf 1098960780235325462) (lf 1990851) (lf 1990851)) (node (lf 3457359) (lf 9076743949046417866822) (lf 3457359) (lf 3457359))) (node (node (lf 7449600047) (lf 9297870667660967264284) (lf 7449600047) (lf 7449600047)) (node (lf 8781650092566125265038) (lf 1107960283042988040) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991730552880) (lf 135247849357338) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 734173610880778264)))) (node (node (node (node (lf 565257) (lf 1116982327987077144) (lf 565257) (lf 565257)) (node (lf 3288670225) (lf 9297996768450533867548) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 8707809033486695284744) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 137447141163034) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 981877088682983464) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 8043699245025388494892) (lf 12416639157) (lf 12416639157)) (node (lf 9076770979996205891734) (lf 7748515293456293724172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067163867) (lf 1071965570347876388) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 12416393367) (lf 1135009371618508858) (lf 12416393367) (lf 12416393367)) (node (lf 1564855) (lf 1098966829831716886) (lf 1564855) (lf 1564855)) (node (lf 9298154428528259072156) (lf 1062927584633176078) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3408159) (lf 1044943972181000242) (lf 3408159) (lf 3408159))) (node (node (lf 57727112241189) (lf 8855148803294062952464) (lf 57727112241189) (lf 57727112241189)) (node (lf 737356) (lf 7305550239107557474312) (lf 737356) (lf 737356)) (node (lf 1941613) (lf 1071939182068547606) (lf 1941613) (lf 1941613)) (node (lf 3441009) (lf 9224480056511715786868) (lf 3441009) (lf 3441009)))) (node (node (node (lf 92369178460297) (lf 954852741669879836) (lf 92369178460297) (lf 92369178460297)) (node (lf 3892740147) (lf 8043555122140730982430) (lf 3892740147) (lf 3892740147)) (node (lf 119311307530437) (lf 8707502790911056789516) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982863540) (lf 1044950569250865178) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 6493974569610265067656) (lf 1135001675037114412) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228341787) (lf 7896161338824648720460) (lf 4228341787) (lf 4228341787)) (node (lf 14564384921) (lf 9076861010750892507148) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245757) (lf 1108016358136594468) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10478164998020239958042) (lf 981896879892283468) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 96718788214909369626001440) (lf 135250735710234) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14966972575) (lf 9002902898769591320590) (lf 14966972575) (lf 14966972575)) (node (lf 3424565) (lf 1126030756914511922) (lf 3424565) (lf 3424565))) (node (node (lf 3959808045) (lf 8043483061248158040088) (lf 3959808045) (lf 3959808045)) (node (lf 121509793800333) (lf 9224047651573859532808) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 8781532967083465801750) (lf 139104127393965) (lf 139104127393965)) (lf 3473789))) (node (node (node (lf 95118293082253) (lf 810737553727979550) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339772796967) (lf 7527109338470707314718) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254355) (lf 1071933684510310412) (lf 65426915254355) (lf 65426915254355)) (node (lf 2039929) (lf 1108016358136594458) (lf 2039929) (lf 2039929))) (node (node (lf 98966516727954) (lf 837768497676632116) (lf 98966516727954) (lf 98966516727954)) (node (lf 4094124061) (lf 639588115115261964) (lf 4094124061) (lf 4094124061)) (node (lf 6107586587) (lf 882783596853805070) (lf 6107586587) (lf 6107586587)) (node (lf 137455464202462) (lf 1071964470836232230) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 86441664369572614550798350) (lf 981902377450422358) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 46734412161093) (lf 107762944606246) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 9224443971639603740686) (lf 1827025) (lf 1827025)) (node (lf 3375433) (lf 9003074065242245660740) (lf 3375433) (lf 3375433))) (node (node (lf 103365905588364) (lf 6346391615862070296604) (lf 103365905588364) (lf 103365905588364)) (node (lf 100949364644900102929432590) (lf 1062924286098178056) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191861423) (lf 9076870023447705403414) (lf 132507191861423) (lf 132507191861423)) (lf 918823943845543952))) (node (node (node (lf 42884040622095) (lf 981891931754414110) (lf 42884040622095) (lf 42884040622095)) (node (lf 135252682408119) (lf 8043744273325080887326) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804250415303) (lf 891789696731234316) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238713) (lf 115454224252964) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 100615985504407) (lf 963870386754863158) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091053) (lf 1044913185855119374) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 1098956382188896270) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 1062977062656868390) (lf 3457297) (lf 3457297))) (node (node (lf 1319065) (lf 6420151563962208682000) (lf 1319065) (lf 1319065)) (node (lf 14362927298) (lf 1126027460996972648) (lf 14362927298) (lf 14362927298)) (node (lf 1908841) (lf 82466727821334) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 9003056051943247773766) (lf 3359063) (lf 3359063))) (node (node (lf 131403519221903) (lf 7527046286976412385308) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465225) (lf 945830694041829384) (lf 5436465225) (lf 5436465225)) (node (lf 132507192107185) (lf 108856349081626) (lf 132507192107185) (lf 132507192107185)) (lf 878296495538143256)))) (node (node (node (node (lf 1170973288927690760) (lf 756694358065217564) (lf 1170973288927690760) (lf 1170973288927690760)) (node (lf 11879702697) (lf 7896161312436369653788) (lf 11879702697) (lf 11879702697)) (node (lf 6040485971) (lf 9224317867551502254088) (lf 6040485971) (lf 6040485971)) (node (lf 68727597867061) (lf 1062957271447273498) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907429036952849072140) (lf 783720904101576748) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 963870381587365942) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 9002893890470824935436) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 1044950569250865188) (lf 2072701) (lf 2072701))) (node (node (lf 12416393353) (lf 113260637044808) (lf 12416393353) (lf 12416393353)) (node (lf 516157) (lf 2550407194) (lf 516157) (lf 516157)) (node (lf 6376087583) (lf 7305793436785970806798) (lf 6376087583) (lf 6376087583)) (node (lf 3522847) (lf 1107994367903711282) (lf 3522847) (lf 3522847))) (node (node (lf 57728185999397) (lf 7527046280379342618640) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315529805) (lf 9076437670186895654920) (lf 7315529805) (lf 7315529805)) (node (lf 68726792233005) (lf 882787994900512790) (lf 68726792233005) (lf 68726792233005)) (lf 3539313))) (node (node (node (lf 1946296333) (lf 981874339434151964) (lf 1946296333) (lf 1946296333)) (node (lf 64325255864371) (lf 7600842271570151194654) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832804051) (lf 675616912335618060) (lf 14832804051) (lf 14832804051)) (node (lf 66528440148023) (lf 1108000964973576218) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7674638256168252833928) (lf 95668450951214) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8254873651) (lf 88520216551438) (lf 8254873651) (lf 8254873651)) (node (lf 1117012018962530456) (lf 675618011981463566) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 1139548161054572732) (lf 108856349179942) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14832345229) (lf 963883580894396494) (lf 14832345229) (lf 14832345229)) (node (lf 1564833) (lf 2550431777) (lf 1564833) (lf 1564833)) (node (lf 778273) (lf 8781596013080202592270) (lf 778273) (lf 778273)) (node (lf 3359035) (lf 8560181070686570725444) (lf 3359035) (lf 3359035))) (node (node (lf 1417261) (lf 6641539518842936737816) (lf 1417261) (lf 1417261)) (node (lf 990906280989720716) (lf 891787497707880456) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1135037413930401964) (lf 7748524306153106620438) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 734170311808974864))) (node (node (node (lf 774704907479523466) (lf 878304192522305566) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 34638307680295) (lf 8855274911780210950174) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003847) (lf 76969169682444) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440295513) (lf 3355754532) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 116560313417880) (lf 954862087988478004) (lf 116560313417880) (lf 116560313417880)) (node (lf 8389107765) (lf 88520081571852) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139091) (lf 1062927584632979470) (lf 138003542139091) (lf 138003542139091)) (node (lf 135255903944894) (lf 945864778902454310) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 855771900802154638) (lf 1135024764781297750) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 46184589230149) (lf 127552006717478) (lf 46184589230149) (lf 46184589230149)) (node (lf 1810593) (lf 82465922433046) (lf 1810593) (lf 1810593)) (node (lf 3490121) (lf 9076870048736472842308) (lf 3490121) (lf 3490121))) (node (node (lf 129754989961356) (lf 711654507863588892) (lf 129754989961356) (lf 129754989961356)) (node (lf 131406606491847) (lf 74770146443272) (lf 131406606491847) (lf 131406606491847)) (node (lf 1080995317913600174) (lf 3355738138) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 963877532305375248))) (node (node (node (lf 113809185431691) (lf 1134996726899245086) (lf 113809185431691) (lf 113809185431691)) (node (lf 135252682399894) (lf 9150666011339979096094) (lf 135252682399894) (lf 135252682399894)) (node (lf 135804653068499) (lf 1098955282677284876) (lf 135804653068499) (lf 135804653068499)) (node (lf 1121531563521802424) (lf 135247849472036) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 118209782210711) (lf 1116992774085738550) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341815) (lf 1098966829294845966) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 882783596853903374) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 1099008059235991590) (lf 3408153) (lf 3408153))) (node (node (lf 3557105701) (lf 6862891436130552741904) (lf 3557105701) (lf 3557105701)) (node (lf 40136939708425) (lf 630578717978099720) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 1044917583901655062) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539287) (lf 9224434995226674561094) (lf 3539287) (lf 3539287))) (node (node (lf 130853696299150) (lf 8043564128240474112028) (lf 130853696299150) (lf 130853696299150)) (node (lf 7583965261) (lf 1107960283043086344) (lf 7583965261) (lf 7583965261)) (node (lf 132507057856721) (lf 130849265991706) (lf 132507057856721) (lf 132507057856721)) (lf 819744752580083736))))) (node (node (node (node (node (lf 1335435) (lf 918841536568459288) (lf 1335435) (lf 1335435)) (node (lf 3288719405) (lf 7527109337371195686940) (lf 3288719405) (lf 3288719405)) (node (lf 14027448525) (lf 8707745983091911983112) (lf 14027448525) (lf 14027448525)) (node (lf 1085498367650955440) (lf 108856349179930) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 113810124955787) (lf 819747502097350696) (lf 113810124955787) (lf 113810124955787)) (node (lf 8120639543) (lf 7822338313941447966760) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 1044912086343630860) (lf 135804653068487) (lf 135804653068487)) (node (lf 8322506842) (lf 1062957271447273508) (lf 8322506842) (lf 8322506842))) (node (node (lf 963870386419851410) (lf 927843788759089210) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228243487) (lf 82465922490390) (lf 4228243487) (lf 4228243487)) (node (lf 14832853149) (lf 1071934784022036494) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 1044942872669356082) (lf 3375389) (lf 3375389))) (node (node (lf 3087335463) (lf 6641539514444890226704) (lf 3087335463) (lf 3087335463)) (node (lf 99135164195684672269221896) (lf 9076428662987640897544) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16644964585) (lf 1125982378402283542) (lf 16644964585) (lf 16644964585)) (node (lf 3440993) (lf 8781695129655400267858) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134926016521) (lf 837759151358033948) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686381) (lf 6641584558137745408030) (lf 16174686381) (lf 16174686381)) (node (lf 8929206032956583854226) (lf 9003083039456151584776) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664576213) (lf 945864778902454298) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114908697059469) (lf 918828892922937388) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622809) (lf 8043735281518988918842) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 8707809035685718540300) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658419804) (lf 1126015363751493668) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 50031738724379) (lf 136350381572168) (lf 50031738724379) (lf 50031738724379)) (node (lf 499769) (lf 107762944606234) (lf 499769) (lf 499769)) (node (lf 14967070927) (lf 9002893891570336563214) (lf 14967070927) (lf 14967070927)) (node (lf 3522857) (lf 1098993765584617522) (lf 3522857) (lf 3522857))) (node (node (lf 128104984289417) (lf 7896161305839299887120) (lf 128104984289417) (lf 128104984289417)) (node (lf 7315496973) (lf 7231799291609604079624) (lf 7315496973) (lf 7315496973)) (node (lf 132507057873069) (lf 1071939182068645910) (lf 132507057873069) (lf 132507057873069)) (lf 3473785))) (node (node (node (lf 42334217805837) (lf 1135014318951071772) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337380) (lf 6862999530218191224862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449557) (lf 76968230076428) (lf 16443449557) (lf 16443449557)) (node (lf 16712130803) (lf 1108013059601661978) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147957907) (lf 963865988708352046) (lf 12147957907) (lf 12147957907)) (node (lf 137451705696443) (lf 725162012505718792) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869851) (lf 8559964868217642598414) (lf 6241869851) (lf 6241869851)) (node (lf 16846348479) (lf 134148203626534) (lf 16846348479) (lf 16846348479))) (node (node (lf 34636696870935) (lf 1135020366734786638) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 107756703219745) (lf 1515681) (lf 1515681)) (node (lf 1056857) (lf 8781695092272004923406) (lf 1056857) (lf 1056857)) (node (lf 3375425) (lf 8560235113882099269700) (lf 3375425) (lf 3375425))) (node (node (lf 7315234853) (lf 9150296712871999160344) (lf 7315234853) (lf 7315234853)) (node (lf 5436465223) (lf 1125974681820807176) (lf 5436465223) (lf 5436465223)) (node (lf 7517102126) (lf 8707809041183276679190) (lf 7517102126) (lf 7517102126)) (lf 756694357259911184))) (node (node (node (lf 1171471) (lf 927831144039825438) (lf 1171471) (lf 1171471)) (node (lf 65425170161703) (lf 8043699237328807100446) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426780905495) (lf 1062926485121433612) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554793) (lf 129749620146212) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 47832447049751) (lf 1135006073083625524) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 675618011645919246) (lf 12685107373) (lf 12685107373)) (node (lf 137453719216338) (lf 78068681310222) (lf 137453719216338) (lf 137453719216338)) (node (lf 3449251) (lf 1107994367903711270) (lf 3449251) (lf 3449251))) (node (node (lf 1318945) (lf 1135026963804553306) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 107760797122610) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 1044917583901573142) (lf 1990891) (lf 1990891)) (node (lf 3490125) (lf 8707809067571555745862) (lf 3490125) (lf 3490125))) (node (node (lf 4228243495) (lf 8043492070646436053020) (lf 4228243495) (lf 4228243495)) (node (lf 999913480378695822) (lf 1062924286098194440) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 111225898279995991999184976) (lf 129749620129818) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 1134996725959720976)))) (node (node (node (node (lf 106663500726410) (lf 981874339165716504) (lf 106663500726410) (lf 106663500726410)) (node (lf 3288703017) (lf 8043618171436002656284) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 8707754990291166740488) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 130849266090010) (lf 16443662547) (lf 16443662547))) (node (node (lf 927837190414786698) (lf 927833893154439208) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825541145) (lf 7527109346167288709164) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571270) (lf 1107962482066341900) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599019) (lf 945864778902454308) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252200188107210760) (lf 981891933633462330) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564859) (lf 1044923634303172630) (lf 1564859) (lf 1564859)) (node (lf 16980353229) (lf 891790796242960398) (lf 16980353229) (lf 16980353229)) (node (lf 3490077) (lf 1107993268392067122) (lf 3490077) (lf 3490077))) (node (node (lf 26940786663461) (lf 7600770206279531741200) (lf 26940786663461) (lf 26940786663461)) (node (lf 6040436812) (lf 639585916427550728) (lf 6040436812) (lf 6040436812)) (node (lf 16040960235) (lf 945838390623125526) (lf 16040960235) (lf 16040960235)) (node (lf 3539297) (lf 9224435001823744327762) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10201727113) (lf 918823944650850332) (lf 10201727113) (lf 10201727113)) (node (lf 8855234388183685070992) (lf 774706002158518302) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 64327135158341) (lf 639588116256112652) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641074869) (lf 1098987168514752538) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 97316510998665) (lf 981879287706239020) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094124059) (lf 9298140900131284402234) (lf 4094124059) (lf 4094124059)) (node (lf 8120901657) (lf 8707908114877520871436) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792886373586534460) (lf 1071986461069115428) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286173) (lf 954875282128011340) (lf 1286173) (lf 1286173)) (node (lf 466977) (lf 129753177489434) (lf 466977) (lf 466977)) (node (lf 1827031) (lf 8560181040999756775438) (lf 1827031) (lf 1827031)) (node (lf 3506479) (lf 1071984262045827122) (lf 3506479) (lf 3506479))) (node (node (lf 127555161366664) (lf 6862891440528599253016) (lf 127555161366664) (lf 127555161366664)) (node (lf 114912724033677) (lf 8781325793804024987656) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091597) (lf 7305793441184017317910) (lf 139104396091597) (lf 139104396091597)) (lf 3391869))) (node (node (node (lf 95118293049483) (lf 878296495940796446) (lf 95118293049483) (lf 95118293049483)) (node (lf 16443220149) (lf 8855256897381701435422) (lf 16443220149) (lf 16443220149)) (node (lf 9003002018649834406084) (lf 945832893064888332) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775308983) (lf 1108015258624950298) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14295474329) (lf 1116988376039227438) (lf 14295474329) (lf 14295474329)) (node (lf 1548349) (lf 1071945231127920648) (lf 1548349) (lf 1548349)) (node (lf 6376087579) (lf 78067741704206) (lf 6376087579) (lf 6376087579)) (node (lf 16577847519) (lf 945863679390810150) (lf 16577847519) (lf 16577847519))) (node (node (lf 52231030431771) (lf 1080980469741125716) (lf 52231030431771) (lf 52231030431771)) (node (lf 1630403) (lf 127550328438817) (lf 1630403) (lf 1630403)) (node (lf 106390194915959185433296928) (lf 9224434964440348983310) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506497) (lf 9224317900536851087428) (lf 3506497) (lf 3506497))) (node (node (lf 90673421238059478307602444) (lf 8043618169236979400728) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302181903) (lf 891787497707962376) (lf 5302181903) (lf 5302181903)) (node (lf 132507192090831) (lf 9224317875248083648534) (lf 132507192090831) (lf 132507192090831)) (lf 819744752043212816))) (node (node (node (lf 43433863667727) (lf 963859941058854942) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 9150512888952648220702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 1125976880844144652) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456441) (lf 137447141064740) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 387339256781275159) (lf 927841589735833654) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 12685058205) (lf 882783596853862414) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 1044913185855143950) (lf 6241869901) (lf 6241869901)) (node (lf 3375377) (lf 1098993765584617510) (lf 3375377) (lf 3375377))) (node (node (lf 270353) (lf 5756068777307456864272) (lf 270353) (lf 270353)) (node (lf 5772001351) (lf 945863679390810145) (lf 5772001351) (lf 5772001351)) (node (lf 1990819) (lf 1107967979624284182) (lf 1990819) (lf 1990819)) (node (lf 3375445) (lf 9224317901636362715206) (lf 3375445) (lf 3375445))) (node (node (lf 7449468943) (lf 6862945485923151052828) (lf 7449468943) (lf 7449468943)) (node (lf 1071978770998018190) (lf 1125974681820905480) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 111225898279994892218925104) (lf 137447141048346) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 878288798956634136)))) (node (node (node (node (lf 303117) (lf 1134996726496591896) (lf 303117) (lf 303117)) (node (lf 7583703081) (lf 981870486714122268) (lf 7583703081) (lf 7583703081)) (node (lf 50033618231379) (lf 8781596009781667708936) (lf 50033618231379) (lf 50033618231379)) (node (lf 1126035163149394130) (lf 891820483057057818) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 9346855575561) (lf 1080956280485314600) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 8043618181331607306286) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061472918) (lf 8560172032700990390284) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250203) (lf 1098987168514752548) (lf 16846250203) (lf 16846250203))) (node (node (lf 14563877015) (lf 1135014320964337722) (lf 14563877015) (lf 14563877015)) (node (lf 12819226783) (lf 1125988427595989014) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 1071934784022134798) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 1062958370958917682) (lf 3440927) (lf 3440927))) (node (node (lf 31338833174537) (lf 9150296708473952649232) (lf 31338833174537) (lf 31338833174537)) (node (lf 737358) (lf 8559928836122088685576) (lf 737358) (lf 737358)) (node (lf 68727060930637) (lf 1098960780235423766) (lf 68727060930637) (lf 68727060930637)) (lf 3457393))) (node (node (node (lf 9597722763) (lf 954870333855924252) (lf 9597722763) (lf 9597722763)) (node (lf 3892756531) (lf 8855211861385427648542) (lf 3892756531) (lf 3892756531)) (node (lf 14564368595) (lf 8781289767206029213708) (lf 14564368595) (lf 14564368595)) (node (lf 1117027414004367540) (lf 1062964968028782618) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 7674566190327676371080) (lf 810743601377476654) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8254906427) (lf 8043744303011894837332) (lf 8254906427) (lf 8254906427)) (node (lf 16711885013) (lf 9224434963340837355532) (lf 16711885013) (lf 16711885013)) (node (lf 139105067180221) (lf 1126030756914511908) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127663781805736280076) (lf 1080976071694614604) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 137447141023770) (lf 1564861) (lf 1564861)) (node (lf 1826975) (lf 9076689875064563744782) (lf 1826975) (lf 1826975)) (node (lf 3359031) (lf 1108019656671526962) (lf 3359031) (lf 3359031))) (node (node (lf 376876) (lf 6198817661073102192664) (lf 376876) (lf 376876)) (node (lf 130305886822541) (lf 74769206820872) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399416012) (lf 9002893895968383074326) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3506557))) (node (node (node (lf 112710479126669) (lf 878300893987373086) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339772796951) (lf 7600896314765679738910) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426915254343) (lf 1107962482066145292) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440393833) (lf 1126030756914511898) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 116558702772370) (lf 98966985834548) (lf 116558702772370) (lf 116558702772370)) (node (lf 8389107771) (lf 675616912134291468) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694811) (lf 891790796242763790) (lf 67626072694811) (lf 67626072694811)) (node (lf 137455464202430) (lf 1098986069003108390) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 86441664369572614550765582) (lf 1080981569252753494) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5167980613) (lf 108856349081633) (lf 5167980613) (lf 5167980613)) (node (lf 1826977) (lf 9076897040647423164430) (lf 1826977) (lf 1826977)) (node (lf 3408201) (lf 9076861041537218084932) (lf 3408201) (lf 3408201))) (node (node (lf 129754989985965) (lf 6420178592157042720796) (lf 129754989985965) (lf 129754989985965)) (node (lf 131405666967751) (lf 1071931485487136776) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943823) (lf 9224443976037650251798) (lf 16040943823) (lf 16040943823)) (lf 927831143100301328))) (node (node (node (lf 42884040736783) (lf 1080953531370700830) (lf 42884040736783) (lf 42884040736783)) (node (lf 1107989974287310998) (lf 8855419026968287068190) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441649815) (lf 1044912086343532556) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641107641) (lf 127550328553508) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 118208171548823) (lf 963877534855512118) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091037) (lf 1062927584633036814) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 1107963581577854990) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 1071984262045827110) (lf 3490065) (lf 3490065))) (node (node (lf 1319057) (lf 6862873421732043227152) (lf 1319057) (lf 1319057)) (node (lf 117661570228418) (lf 1126029660020228204) (lf 117661570228418) (lf 117661570228418)) (node (lf 66528037642313) (lf 882787994900398102) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408215) (lf 9076843028238220197958) (lf 3408215) (lf 3408215))) (node (node (lf 131404458745999) (lf 8043555121041219354652) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965263) (lf 1044909887320375304) (lf 7583965263) (lf 7583965263)) (node (lf 132507192074449) (lf 115454224154650) (lf 132507192074449) (lf 132507192074449)) (lf 783715955561054232)))) (node (node (node (node (lf 1122313) (lf 774708756574732316) (lf 1122313) (lf 1122313)) (node (lf 11879702673) (lf 8043744272225569259548) (lf 11879702673) (lf 11879702673)) (node (lf 6040502355) (lf 8707908112678497615880) (lf 6040502355) (lf 6040502355)) (node (lf 66528305913909) (lf 1071964470836232218) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907429036952849072136) (lf 810742501865848876) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 981886979388538938) (lf 12416622745) (lf 12416622745)) (node (lf 5973401673) (lf 9076680866765797359628) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084845) (lf 1062964968028782628) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14563877001) (lf 116559171977288) (lf 14563877001) (lf 14563877001)) (node (lf 516153) (lf 10804838426) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 7748515294555805351950) (lf 6376054863) (lf 6376054863)) (node (lf 3375401) (lf 1126008766681628722) (lf 3375401) (lf 3375401))) (node (node (lf 57727112224777) (lf 7895981161854204739600) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241755205) (lf 675614712641273864) (lf 6241755205) (lf 6241755205)) (node (lf 68177238007852) (lf 891795194289471510) (lf 68177238007852) (lf 68177238007852)) (lf 3375481))) (node (node (node (lf 3020038157) (lf 981891931620196380) (lf 3020038157) (lf 3020038157)) (node (lf 33538661834789) (lf 8043564129339985739806) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470319301) (lf 675616913275142156) (lf 134704470319301) (lf 134704470319301)) (node (lf 8054038614) (lf 1126015363751493658) (lf 8054038614) (lf 8054038614))) (node (node (lf 1237139) (lf 918829992434565166) (lf 1237139) (lf 1237139)) (node (lf 67623924949019) (lf 10805583898) (lf 67623924949019) (lf 67623924949019)) (node (lf 1794139) (lf 675618012786769934) (lf 1794139) (lf 1794139)) (node (lf 1139548160517701820) (lf 115454224252966) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14832607389) (lf 963883583041880142) (lf 14832607389) (lf 14832607389)) (node (lf 1548473) (lf 10804838436) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 9002956941965119864846) (lf 761945) (lf 761945)) (node (lf 3391803) (lf 8781541999571487998020) (lf 3391803) (lf 3391803))) (node (node (lf 3288703013) (lf 6862900447727854010392) (lf 3288703013) (lf 3288703013)) (node (lf 1062963875027648652) (lf 945830694041632776) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1135039063399170220) (lf 8560181045397803286550) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 878285499884830736))) (node (node (node (lf 918820095555379338) (lf 89620801454110) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 65425170161715) (lf 9150422816960100646942) (lf 65425170161715) (lf 65425170161715)) (node (lf 47834326425623) (lf 882782497342259212) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440295481) (lf 107756703236132) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1237015) (lf 963869287243235380) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 882782497342234636) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356819) (lf 1071934784021938190) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056893) (lf 1044943972181000230) (lf 1056893) (lf 1056893))) (node (node (lf 999887088878010510) (lf 1135024766928781398) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 13691822274) (lf 129749620146209) (lf 13691822274) (lf 13691822274)) (node (lf 1777873) (lf 82466727739414) (lf 1777873) (lf 1777873)) (node (lf 3539273) (lf 9076897070334237114436) (lf 3539273) (lf 3539273))) (node (node (lf 1062952877965025420) (lf 7526983236581629083676) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 122609439662223) (lf 882780298319020040) (lf 122609439662223) (lf 122609439662223)) (node (lf 1974385) (lf 107756703219738) (lf 1974385) (lf 1974385)) (lf 981874338628845584))) (node (node (node (lf 96217938927759) (lf 1135014319085289502) (lf 96217938927759) (lf 96217938927759)) (node (lf 1515577) (lf 9298239963929923944478) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 1125976880844161036) (lf 122609976631447) (lf 122609976631447)) (node (lf 1121531562716496056) (lf 137447141163044) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 819742003801809042) (lf 1135007172595253302) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228341807) (lf 1107974028549603342) (lf 4228341807) (lf 4228341807)) (node (lf 8389369885) (lf 891790796242862094) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 1108016358136594470) (lf 3424537) (lf 3424537))) (node (node (lf 3557138469) (lf 8043483056850111528976) (lf 3557138469) (lf 3557138469)) (node (lf 57730333745223) (lf 7231754255613330292744) (lf 57730333745223) (lf 57730333745223)) (node (lf 65978214719528) (lf 1062931982679572502) (lf 65978214719528) (lf 65978214719528)) (node (lf 3359067) (lf 9076870049835984470086) (lf 3359067) (lf 3359067))) (node (node (lf 1071961176731410574) (lf 8043591149838238384156) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436448785) (lf 1125974681821003784) (lf 5436448785) (lf 5436448785)) (node (lf 132507057856689) (lf 134148203528218) (lf 132507057856689) (lf 132507057856689)) (lf 837759151089598488))))) (node (node (node (node (node (lf 1597579) (lf 927831143637172248) (lf 1597579) (lf 1597579)) (node (lf 3288719401) (lf 7600896313666168111132) (lf 3288719401) (lf 3288719401)) (node (lf 16174948559) (lf 8781532959386884407304) (lf 16174948559) (lf 16174948559)) (node (lf 1085497268139327664) (lf 115454224252954) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 113811198828687) (lf 837761900606865448) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639465) (lf 8043699242826365239336) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 1062926485121548300) (lf 122609976533143) (lf 122609976533143)) (node (lf 68177976049722) (lf 1071964470836232228) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 1253401) (lf 954865386523361338) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 82472029437974) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 1098956382188912654) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 1062957271447273522) (lf 3391773) (lf 3391773))) (node (node (lf 3624206375) (lf 6862900443329807499280) (lf 3624206375) (lf 3624206375)) (node (lf 99135754527527676485877768) (lf 5534662808028219293704) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136355549880488) (lf 82466727837718) (lf 136355549880488) (lf 136355549880488)) (node (lf 3473761) (lf 9076843034835289964626) (lf 3473761) (lf 3473761)))) (node (node (node (lf 40134926082057) (lf 878304192388087836) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653521) (lf 6862945487022662680606) (lf 11879653521) (lf 11879653521)) (node (lf 8929206034056095482002) (lf 639588114645499916) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576181) (lf 1044943972181000218) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 97316511015049) (lf 927836092177694764) (lf 97316511015049) (lf 97316511015049)) (node (lf 9150418326558640242840) (lf 8043744288718243676218) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973385241) (lf 8781596011980690964492) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658419772) (lf 1062977062656868388) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50031738740763) (lf 138549404860488) (lf 50031738740763) (lf 50031738740763)) (node (lf 499761) (lf 108860308766746) (lf 499761) (lf 499761)) (node (lf 1827035) (lf 9076680867865308987406) (lf 1827035) (lf 1827035)) (node (lf 3506477) (lf 1108000964973576242) (lf 3506477) (lf 3506477))) (node (node (lf 128105521160329) (lf 5829873772398985314328) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 7305586267904576503816) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 1098960780235522070) (lf 139104127639757) (lf 139104127639757)) (lf 3506553))) (node (node (node (lf 86321394720907) (lf 756694358199435294) (lf 86321394720907) (lf 86321394720907)) (node (lf 11363716799950966136882) (lf 6863008537417445982238) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832804037) (lf 76969169600524) (lf 14832804037) (lf 14832804037)) (node (lf 136905775538359) (lf 1126027458379579418) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14295441555) (lf 963877534318641198) (lf 14295441555) (lf 14295441555)) (node (lf 137451705696443) (lf 74769341095944) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626206978075) (lf 8781325797102559870990) (lf 67626206978075) (lf 67626206978075)) (node (lf 16846282975) (lf 135247849472038) (lf 16846282975) (lf 16846282975))) (node (node (lf 52228882915351) (lf 963886879429279828) (lf 52228882915351) (lf 52228882915351)) (node (lf 1450145) (lf 107760797122596) (lf 1450145) (lf 1450145)) (node (lf 729121) (lf 9003056021156922195982) (lf 729121) (lf 729121)) (node (lf 3408193) (lf 8781596042767016542276) (lf 3408193) (lf 3408193))) (node (node (lf 7315365933) (lf 9297870665461944008728) (lf 7315365933) (lf 7315365933)) (node (lf 7449747535) (lf 74769341120520) (lf 7449747535) (lf 7449747535)) (node (lf 61580100878382) (lf 8781596017478249103382) (lf 61580100878382) (lf 61580100878382)) (lf 774708755769425936))) (node (node (node (lf 25840603766799) (lf 927848736225869854) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633159703) (lf 8855355976573503766558) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 1071933684510392332) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775554777) (lf 130849265991716) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 29688827412503) (lf 837769597188259894) (lf 29688827412503) (lf 29688827412503)) (node (lf 12685107357) (lf 88520215707662) (lf 12685107357) (lf 12685107357)) (node (lf 137453853434066) (lf 882783596853886990) (lf 137453853434066) (lf 137453853434066)) (node (lf 3482023) (lf 1126008766681628710) (lf 3482023) (lf 3482023))) (node (node (lf 270367) (lf 1117024659922944112) (lf 270367) (lf 270367)) (node (lf 47284235075655) (lf 115454224252961) (lf 47284235075655) (lf 47284235075655)) (node (lf 1925315) (lf 1062931982679490582) (lf 1925315) (lf 1925315)) (node (lf 3359055) (lf 8781596043866528170054) (lf 3359055) (lf 3359055))) (node (node (lf 3154436111) (lf 8855148809891132719132) (lf 3154436111) (lf 3154436111)) (node (lf 1071971074416623758) (lf 1071931485487153160) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 111225898279995991999184944) (lf 130849265975322) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 734172511369134104)))) (node (node (node (node (lf 106505) (lf 981891931351760920) (lf 106505) (lf 106505)) (node (lf 3288702993) (lf 8855274910680699322396) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 8781541966586139164680) (lf 16174948497) (lf 16174948497)) (node (lf 16846348531) (lf 134148203626522) (lf 16846348531) (lf 16846348531))) (node (node (lf 927837191354318991) (lf 954855490918711336) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639529) (lf 8043618180232095678508) (lf 8120639529) (lf 8120639529)) (node (lf 8191327264458147414166) (lf 1125976880844259340) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599003) (lf 1044943972181000228) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330573028833030774792) (lf 1080966176089964602) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292335) (lf 1062938032812687382) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 945833992576712718) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 1126007667169984562) (lf 3522845) (lf 3522845))) (node (node (lf 31338833174565) (lf 7822131135164449013776) (lf 31338833174565) (lf 31338833174565)) (node (lf 6040436812) (lf 639585917232857096) (lf 6040436812) (lf 6040436812)) (node (lf 16846266603) (lf 1044917583901671446) (lf 16846266603) (lf 16846266603)) (node (lf 3375473) (lf 8781713156148537688168) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11275468937) (lf 927831143905607708) (lf 11275468937) (lf 11275468937)) (node (lf 32439284441139) (lf 7527046288075924013086) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544308438262711230546) (lf 7305550241306580729868) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664330421) (lf 1107994367903711258) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697043081) (lf 1080958479508570156) (lf 114908697043081) (lf 114908697043081)) (node (lf 67624059232283) (lf 1080976068271767624) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384981) (lf 8781713105571002810380) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245805) (lf 1099008059235991588) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 33537051025421) (lf 963882481382768716) (lf 33537051025421) (lf 33537051025421)) (node (lf 401441) (lf 130852689133594) (lf 401441) (lf 401441)) (node (lf 14967038111) (lf 8707754993589701623822) (lf 14967038111) (lf 14967038111)) (node (lf 3375413) (lf 1108013059601662002) (lf 3375413) (lf 3375413))) (node (node (lf 127555698237576) (lf 7526974227183351070744) (lf 127555698237576) (lf 127555698237576)) (node (lf 130306155323533) (lf 9002686722688942260232) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091565) (lf 7748515298953851863062) (lf 139104396091565) (lf 139104396091565)) (lf 3416479))) (node (node (node (lf 112710479093899) (lf 783715955963707422) (lf 112710479093899) (lf 112710479093899)) (node (lf 134153036562613) (lf 9297978755151535980574) (lf 134153036562613) (lf 134153036562613)) (node (lf 1761367) (lf 1044912086343434252) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1126029657402867738) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295670937) (lf 1135002774548742190) (lf 14295670937) (lf 14295670937)) (node (lf 4094124085) (lf 1098966828892192776) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195803) (lf 78067875921934) (lf 67626341195803) (lf 67626341195803)) (node (lf 16577847487) (lf 1044942872669356070) (lf 16577847487) (lf 16577847487))) (node (node (lf 86440483642843358226989070) (lf 1117009266760155220) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1728707) (lf 3355754529) (lf 1728707) (lf 1728707)) (node (lf 1827037) (lf 9003083042754686468110) (lf 1827037) (lf 1827037)) (node (lf 3522881) (lf 8781695121958818873412) (lf 3522881) (lf 3522881))) (node (node (lf 130304007577741) (lf 7896161310237346398232) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731087) (lf 945830694041714696) (lf 7449731087) (lf 7449731087)) (node (lf 16175194319) (lf 9076843001849941131286) (lf 16175194319) (lf 16175194319)) (lf 837759150552727568))) (node (node (node (lf 25290780835855) (lf 963877533244899358) (lf 25290780835855) (lf 25290780835855)) (node (lf 135802102669463) (lf 9298086841542593069086) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415315) (lf 76969169698828) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775325369) (lf 107756703334436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 47282624118807) (lf 927848737836482614) (lf 47282624118807) (lf 47282624118807)) (node (lf 16980091061) (lf 891790796242821134) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 1062927584633061390) (lf 8389369947) (lf 8389369947)) (node (lf 3408145) (lf 1108000964973576230) (lf 3408145) (lf 3408145))) (node (node (lf 1319071) (lf 5829855753602429288464) (lf 1319071) (lf 1319071)) (node (lf 117661570228418) (lf 1071964470836232225) (lf 117661570228418) (lf 117661570228418)) (node (lf 1597603) (lf 1125982378402201622) (lf 1597603) (lf 1597603)) (node (lf 3391829) (lf 8707908146763358076998) (lf 3391829) (lf 3391829))) (node (node (lf 61026049777679) (lf 8043537106642709839900) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 882780298319118344) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 3355754522) (lf 132507192107241) (lf 132507192107241)) (lf 756694357796782104)))) (node (node (node (node (lf 565261) (lf 734173611149213724) (lf 565261) (lf 565261)) (node (lf 7583703057) (lf 8043699236229295472668) (lf 7583703057) (lf 7583703057)) (node (lf 49483795300435) (lf 9002956938666584981512) (lf 49483795300435) (lf 49483795300435)) (node (lf 2007157) (lf 945863679390810138) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398537) (lf 1116985077504344104) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639129) (lf 8043618184630142189620) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 8707745985290935238668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 1107994367903711268) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715094462601) (lf 112161125400648) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564847) (lf 2416189466) (lf 1564847) (lf 1564847)) (node (lf 6376087639) (lf 1107963581577969678) (lf 6376087639) (lf 6376087639)) (node (lf 3473695) (lf 1071965570347876402) (lf 3473695) (lf 3473695))) (node (node (lf 57727112241161) (lf 9297870661063897497616) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 8707502788712033533960) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 1107967979624382486) (lf 68727060930605) (lf 68727060930605)) (lf 3482023))) (node (node (node (lf 9530605707) (lf 963859940924637212) (lf 9530605707) (lf 9530605707)) (node (lf 1482805) (lf 9297933719155262193694) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 9002650696090946486284) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135041812513849524) (lf 1071972167417741338) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7674638256168252850316) (lf 819750800632234030) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624193450011) (lf 9150548947436481200212) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368537) (lf 675618011176157198) (lf 14564368537) (lf 14564368537)) (node (lf 139104664527069) (lf 1126035154961088548) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478164998020239958028) (lf 1117004868713644108) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564857) (lf 137449758998554) (lf 1564857) (lf 1564857)) (node (lf 778333) (lf 9224263827654508593166) (lf 778333) (lf 778333)) (node (lf 3424567) (lf 1126034055449444402) (lf 3424567) (lf 3424567))) (node (node (lf 475180) (lf 6346391613663047041048) (lf 475180) (lf 475180)) (node (lf 130306960629901) (lf 74770146344968) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135039063399415980) (lf 9076680872263355498518) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3539325))) (node (node (node (lf 112711552868493) (lf 819744752982736926) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508531) (lf 7896044219945569435678) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426915254295) (lf 1125976880844062732) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528440393817) (lf 1126034055449444378) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 116560313385106) (lf 918833290969448500) (lf 116560313385106) (lf 116560313385106)) (node (lf 4094074925) (lf 76968028749836) (lf 4094074925) (lf 4094074925)) (node (lf 8255135771) (lf 945833992576516110) (lf 8255135771) (lf 8255135771)) (node (lf 137455464071358) (lf 1107993268392067110) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 105014031999119) (lf 1080981571400237142) (lf 105014031999119) (lf 105014031999119)) (node (lf 5704851525) (lf 108860308766758) (lf 5704851525) (lf 5704851525)) (node (lf 1810649) (lf 9224480000436622770190) (lf 1810649) (lf 1810649)) (node (lf 3424585) (lf 9224434994127162933316) (lf 3424585) (lf 3424585))) (node (node (lf 129754184654988) (lf 6641539521041959993372) (lf 129754184654988) (lf 129754184654988)) (node (lf 114912858267791) (lf 1107960283042971656) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943791) (lf 9076897045045469675542) (lf 16040943791) (lf 16040943791)) (lf 954852740864573456))) (node (node (node (lf 87420906365067) (lf 1080971123556745246) (lf 87420906365067) (lf 87420906365067)) (node (lf 135252279746710) (lf 9150566932148176764958) (lf 135252279746710) (lf 135252279746710)) (node (lf 135804250415255) (lf 1062926485121449996) (lf 135804250415255) (lf 135804250415255)) (node (lf 136904835801273) (lf 129749620244516) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 118209782161559) (lf 981884785264377910) (lf 118209782161559) (lf 118209782161559)) (node (lf 9298010295745849426076) (lf 1062938032275816462) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241820701) (lf 1125977980355772430) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 1108013059601661990) (lf 3522833) (lf 3522833))) (node (node (lf 29140078370853) (lf 5829873768000938803216) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 630578717038575624) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642281) (lf 891795194289356822) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424599) (lf 9224416980828165046342) (lf 3424599) (lf 3424599))) (node (node (lf 104465417232526) (lf 9297933718055750565916) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436465169) (lf 1062924286098292744) (lf 5436465169) (lf 5436465169)) (node (lf 132507192074417) (lf 127550328455194) (lf 132507192074417) (lf 132507192074417)) (lf 878297595049787416)))) (node (node (node (node (lf 1677860873) (lf 783715955829489692) (lf 1677860873) (lf 1677860873)) (node (lf 16174686383) (lf 8855419025868775440412) (lf 16174686383) (lf 16174686383)) (node (lf 120410953392339) (lf 8781695088973470040072) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329169461) (lf 1098986069003108378) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849055752) (lf 819749701120606252) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 8043699252721969889338) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 9224254819355742208012) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084797) (lf 1071972167417741348) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 7969822190145161576584) (lf 117658683621448) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516145) (lf 3355713562) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 8560172033800502018062) (lf 6376054815) (lf 6376054815)) (node (lf 3424553) (lf 1044950569250865202) (lf 3424553) (lf 3424553))) (node (node (lf 89464347826477860678582308) (lf 8043555114444149587984) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7315497029) (lf 675614713312362504) (lf 7315497029) (lf 7315497029)) (node (lf 61579966644268) (lf 945838390623223830) (lf 61579966644268) (lf 61579966644268)) (lf 3408249))) (node (node (node (lf 24740957921293) (lf 1080953531236483100) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325524299827) (lf 8855220868584682405918) (lf 64325524299827) (lf 64325524299827)) (node (lf 14295916741) (lf 7305586270103599759372) (lf 14295916741) (lf 14295916741)) (node (lf 8054038582) (lf 1062977062656868378) (lf 8054038582) (lf 8054038582))) (node (node (lf 1728659) (lf 927837191689322542) (lf 1728659) (lf 1728659)) (node (lf 8254873627) (lf 134151224172660) (lf 8254873627) (lf 8254873627)) (node (lf 6241869907) (lf 7231799294908138962958) (lf 6241869907) (lf 6241869907)) (node (lf 1139544861982818492) (lf 127550328553510) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 990895282853224588) (lf 981897979403911246) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548465) (lf 8657354788) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 9076743918260092289038) (lf 761937) (lf 761937)) (node (lf 3440955) (lf 9002902928456405270596) (lf 3440955) (lf 3440955))) (node (node (lf 7315267629) (lf 7600770210677578252312) (lf 7315267629) (lf 7315267629)) (node (lf 1062970472298815628) (lf 1044909887320178696) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1957999) (lf 9002902903167637831702) (lf 1957999) (lf 1957999)) (lf 734172510832263184))) (node (node (node (lf 918828891648401546) (lf 107212987498526) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 30239992635415) (lf 9297996769550045495326) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 891789696731217932) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950812216) (lf 108856349081636) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 30238650343447) (lf 981883685752750132) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 882794047046451212) (lf 8389107757) (lf 8389107757)) (node (lf 122060556427474) (lf 1107963581577773070) (lf 122060556427474) (lf 122060556427474)) (node (lf 1056889) (lf 1062958370958917670) (lf 1056889) (lf 1056889))) (node (node (lf 999903581619609750) (lf 1080983768276009050) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 14228693186) (lf 134148203528225) (lf 14228693186) (lf 14228693186)) (node (lf 1777825) (lf 882787994900316182) (lf 1777825) (lf 1777825)) (node (lf 3391821) (lf 9224471022924181962820) (lf 3391821) (lf 3391821))) (node (node (lf 1433647) (lf 7600770212876601507868) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 891787497707978760) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 108856349065242) (lf 62129856946281) (lf 62129856946281)) (lf 981891930814890000))) (node (node (node (lf 113810124972175) (lf 774711505823563816) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655861) (lf 9298275992726942973982) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 882782497342373900) (lf 135804116164807) (lf 135804116164807)) (node (lf 1121530463204868280) (lf 891820483057057828) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 963857191877664914) (lf 1135014320695902262) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228341791) (lf 1125988427059118094) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 945833992576614414) (lf 14832853205) (lf 14832853205)) (node (lf 3473689) (lf 1126035154961088550) (lf 3473689) (lf 3473689))) (node (node (lf 28590255439909) (lf 6198817656675055681552) (lf 28590255439909) (lf 28590255439909)) (node (lf 48933166964745) (lf 7305541231908302716936) (lf 48933166964745) (lf 48933166964745)) (node (lf 61579698176040) (lf 1071939182068531222) (lf 61579698176040) (lf 61579698176040)) (node (lf 3539291) (lf 9224444002425929318470) (lf 3539291) (lf 3539291))) (node (node (lf 1071961176731410574) (lf 6863008536317934354460) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965257) (lf 7305793433487435923464) (lf 7583965257) (lf 7583965257)) (node (lf 132506789224625) (lf 135247849373722) (lf 132506789224625) (lf 132506789224625)) (lf 878304192119652376))))) (node (node (node (node (node (lf 1335443) (lf 927848735823216664) (lf 1335443) (lf 1335443)) (node (lf 3288719377) (lf 7822257242551085383708) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 9076680864566774104072) (lf 14027448465) (lf 14027448465)) (node (lf 16577896691) (lf 127550328553498) (lf 16577896691) (lf 16577896691))) (node (node (lf 783713206245908618) (lf 92369916067880) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825639449) (lf 8043735271623384268840) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068439) (lf 1071933684510507020) (lf 135804653068439) (lf 135804653068439)) (node (lf 8255127610) (lf 1107993268392067108) (lf 8255127610) (lf 8255127610))) (node (node (lf 10330428900450345598984) (lf 963872585778118714) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819325103) (lf 882787994900373526) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 1125977980355788814) (lf 16980353237) (lf 16980353237)) (node (lf 3440925) (lf 1071964470836232242) (lf 3440925) (lf 3440925))) (node (node (lf 3624255527) (lf 711647910793822224) (lf 3624255527) (lf 3624255527)) (node (lf 99135754527527676485861384) (lf 639585915622244360) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16108036264) (lf 882787994900414486) (lf 16108036264) (lf 16108036264)) (node (lf 3490145) (lf 8781713144053909782610) (lf 3490145) (lf 3490145)))) (node (node (node (lf 92919001391241) (lf 89620667236380) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686377) (lf 8043537107742221467678) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 639588115316588556) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 1062958370958917658) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114908697059465) (lf 954857689941966892) (lf 114908697059465) (lf 114908697059465)) (node (lf 1531963) (lf 8855419042361449857082) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 9002956940865608237068) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658288700) (lf 1071984262045827108) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 49481915793435) (lf 138551552344136) (lf 49481915793435) (lf 49481915793435)) (node (lf 499745) (lf 115459526115354) (lf 499745) (lf 499745)) (node (lf 14967070879) (lf 9224254820455253835790) (lf 14967070879) (lf 14967070879)) (node (lf 3359023) (lf 1126015363751493682) (lf 3359023) (lf 3359023))) (node (node (lf 101166882300040) (lf 6346382606463792283672) (lf 101166882300040) (lf 101166882300040)) (node (lf 100344827939109294114897932) (lf 7748308125674411048968) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 1107967979624480790) (lf 139104127639725) (lf 139104127639725)) (lf 3539321))) (node (node (node (lf 95117487743115) (lf 878294296917508126) (lf 95117487743115) (lf 95117487743115)) (node (lf 11363716799950966136868) (lf 819741998432305182) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443482325) (lf 882782497342177292) (lf 16443482325) (lf 16443482325)) (node (lf 16712130775) (lf 1071986461069115418) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147990675) (lf 981880387217866798) (lf 12147990675) (lf 12147990675)) (node (lf 16778756283) (lf 74775448043528) (lf 16778756283) (lf 16778756283)) (node (lf 6376087635) (lf 9076473702282449567758) (lf 6376087635) (lf 6376087635)) (node (lf 16846282943) (lf 137447141163046) (lf 16846282943) (lf 16846282943))) (node (node (lf 34636696870927) (lf 963886881576763476) (lf 34636696870927) (lf 34636696870927)) (node (lf 855787295642878112) (lf 108856349065249) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1056849) (lf 9076842997451894620174) (lf 1056849) (lf 1056849)) (node (lf 3440961) (lf 9002956971651933814852) (lf 3440961) (lf 3440961))) (node (node (lf 7315234829) (lf 7822176175558769311768) (lf 7315234829) (lf 7315234829)) (node (lf 6375989319) (lf 74770146426888) (lf 6375989319) (lf 6375989319)) (node (lf 7449722926) (lf 9002956946363166375958) (lf 7449722926) (lf 7449722926)) (lf 783715955024183312))) (node (node (node (lf 43432789811215) (lf 954852741804097566) (lf 43432789811215) (lf 43432789811215)) (node (lf 93694038668630720082395158) (lf 8043708244528061857822) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 1098955282677268492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554745) (lf 134148203528228) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 47281013456919) (lf 100066497462326) (lf 47281013456919) (lf 47281013456919)) (node (lf 16980091067) (lf 78073982828558) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 891790796242845710) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 1062964968028782630) (lf 3514795) (lf 3514795))) (node (node (lf 270365) (lf 1135039058432458864) (lf 270365) (lf 270365)) (node (lf 5235081287) (lf 137447141163041) (lf 5235081287) (lf 5235081287)) (node (lf 1925283) (lf 1071939182068449302) (lf 1925283) (lf 1925283)) (node (lf 3440975) (lf 9002956972751445442630) (lf 3440975) (lf 3440975))) (node (node (lf 7449468967) (lf 9150296715071022415900) (lf 7449468967) (lf 7449468967)) (node (lf 1071978771065200782) (lf 1098953083654029320) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 111225898279995991998988336) (lf 134148203511834) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 878287699444989976)))) (node (node (node (node (lf 303113) (lf 1080953530968047640) (lf 303113) (lf 303113)) (node (lf 7583703085) (lf 9150422815860589019164) (lf 7583703085) (lf 7583703085)) (node (lf 1080978823360118928) (lf 8560235080896750436360) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16577880275) (lf 135247849472026) (lf 16577880275) (lf 16577880275))) (node (node (lf 927837191354310794) (lf 963862690173468712) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639513) (lf 918828887084433452) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571222) (lf 7305793435686459179020) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980598971) (lf 1062958370958917668) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893321) (lf 1116994973108994106) (lf 10268893321) (lf 10268893321)) (node (lf 12819292319) (lf 1071945232067444758) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 1044913185855258638) (lf 16980353181) (lf 16980353181)) (node (lf 3359007) (lf 945864778902454322) (lf 3359007) (lf 3359007))) (node (node (lf 22542605918217) (lf 8043492064049366286352) (lf 22542605918217) (lf 22542605918217)) (node (lf 639052) (lf 7231763262812585050120) (lf 639052) (lf 639052)) (node (lf 16846282987) (lf 1062931982679588886) (lf 16846282987) (lf 16846282987)) (node (lf 3408241) (lf 9224471044914414518380) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11275534473) (lf 927848736091652124) (lf 11275534473) (lf 11275534473)) (node (lf 3624304691) (lf 7822194193255813709854) (lf 3624304691) (lf 3624304691)) (node (lf 12544308438262711230532) (lf 7748272099076415275020) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1135043461982863572) (lf 1126008766681628698) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114910844559497) (lf 1116987276527599660) (lf 114910844559497) (lf 114910844559497)) (node (lf 4228341811) (lf 1135019264605519944) (lf 4228341811) (lf 4228341811)) (node (lf 16711885015) (lf 9003074034455920082956) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245789) (lf 1126029657402867748) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10478020867438799962124) (lf 963882483530252364) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1056817) (lf 134151224066074) (lf 1056817) (lf 1056817)) (node (lf 1827023) (lf 8781541969884674048014) (lf 1827023) (lf 1827023)) (node (lf 3391797) (lf 1126029657402867762) (lf 3391797) (lf 3391797))) (node (node (lf 1044936280432255112) (lf 7600761203478323494936) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 130306960629957) (lf 9076473698983914684424) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 8560172038198548529174) (lf 132507057627309) (lf 132507057627309)) (lf 3441021))) (node (node (node (lf 112711552835723) (lf 878297595452440606) (lf 112711552835723) (lf 112711552835723)) (node (lf 1499191) (lf 837756396941819934) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 1062926485121351692) (lf 48934106587207) (lf 48934106587207)) (node (lf 1117028513516011702) (lf 1099009158747635738) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 14295670941) (lf 819754099167117364) (lf 14295670941) (lf 14295670941)) (node (lf 4094124077) (lf 1125988426656464904) (lf 4094124077) (lf 4094124077)) (node (lf 8255135827) (lf 78068681228302) (lf 8255135827) (lf 8255135827)) (node (lf 16577716415) (lf 1062957271447273510) (lf 16577716415) (lf 16577716415))) (node (node (lf 86441664369572614550798358) (lf 1135023665269669972) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1613893) (lf 107756703236129) (lf 1613893) (lf 1613893)) (node (lf 1827033) (lf 9076870019049658892302) (lf 1827033) (lf 1827033)) (node (lf 3547567) (lf 8781713136357328388164) (lf 3547567) (lf 3547567))) (node (node (lf 130304812884109) (lf 6198817663272125448220) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197523471) (lf 1044909887320260616) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194287) (lf 9003083047152732979222) (lf 16175194287) (lf 16175194287)) (lf 89619861930000))) (node (node (node (lf 42882966880271) (lf 981874339568369694) (lf 42882966880271) (lf 42882966880271)) (node (lf 104465954168982) (lf 7896161313535881281566) (lf 104465954168982) (lf 104465954168982)) (node (lf 119311441748119) (lf 882782497342275596) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238745) (lf 108856349179940) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 100615582834835) (lf 954863187500105782) (lf 100615582834835) (lf 100615582834835)) (node (lf 12684992669) (lf 945844441963970574) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 1071934784022020110) (lf 6241869853) (lf 6241869853)) (node (lf 3440913) (lf 1126015363751493670) (lf 3440913) (lf 3440913))) (node (node (lf 1319069) (lf 6346364587667236257808) (lf 1319069) (lf 1319069)) (node (lf 13826056386) (lf 1108013059601661985) (lf 13826056386) (lf 13826056386)) (node (lf 133056612024482) (lf 82465922514966) (lf 133056612024482) (lf 133056612024482)) (node (lf 3424597) (lf 8781695123058330501190) (lf 3424597) (lf 3424597))) (node (node (lf 91277957943850287122137102) (lf 6862963500321660567580) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465229) (lf 891787497708077064) (lf 5436465229) (lf 5436465229)) (node (lf 132507192107217) (lf 107756703236122) (lf 132507192107217) (lf 132507192107217)) (lf 774708756306296856)))) (node (node (node (node (lf 565285) (lf 878288799225069596) (lf 565285) (lf 565285)) (node (lf 11879702701) (lf 8043708243428550230044) (lf 11879702701) (lf 11879702701)) (node (lf 5772050515) (lf 9076743914961557405704) (lf 5772050515) (lf 5772050515)) (node (lf 68727597867093) (lf 1044942872669356058) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82208726765350394861289480) (lf 1134999476013858856) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622839) (lf 8043618185729653817398) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 8781532961585907662860) (lf 1777753) (lf 1777753)) (node (lf 9298289549712696230074) (lf 1126008766681628708) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 119309428007063) (lf 112163272884296) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564831) (lf 10804822042) (lf 1564831) (lf 1564831)) (node (lf 6376087631) (lf 1125977980355887118) (lf 6376087631) (lf 6376087631)) (node (lf 3490079) (lf 1098987168514752562) (lf 3490079) (lf 3490079))) (node (node (lf 57727649128485) (lf 6862963493724590800912) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436448837) (lf 9002650693891923230728) (lf 5436448837) (lf 5436448837)) (node (lf 62129722466349) (lf 1125982378402299926) (lf 62129722466349) (lf 62129722466349)) (lf 3506545))) (node (node (node (lf 1155085) (lf 963877533110681628) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 6862972508620426952734) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206611) (lf 9076437672385918910476) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023543) (lf 1098993765584617498) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252850312) (lf 837765199141748782) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3959840795) (lf 88520082333708) (lf 3959840795) (lf 3959840795)) (node (lf 16711884953) (lf 675618011847245838) (lf 16711884953) (lf 16711884953)) (node (lf 1139548161054703804) (lf 107756703334438) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12684861581) (lf 1135019267223158860) (lf 12684861581) (lf 12684861581)) (node (lf 1564849) (lf 137447611514906) (lf 1564849) (lf 1564849)) (node (lf 778321) (lf 8707809036785230168078) (lf 778321) (lf 778321)) (node (lf 3506487) (lf 7748524331441874059332) (lf 3506487) (lf 3506487))) (node (node (lf 475182) (lf 6420178589958019465240) (lf 475182) (lf 475182)) (node (lf 1062970472298815684) (lf 882780298318921736) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1080994218401956012) (lf 9224254824853300346902) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3383707))) (node (node (node (lf 112711552966797) (lf 837759151492251678) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508519) (lf 8043618172535514284062) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907539) (lf 76968364376076) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393785) (lf 1126035154961088538) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 116560313417874) (lf 927840490224205876) (lf 116560313417874) (lf 116560313417874)) (node (lf 4094074909) (lf 88520081489932) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357961242) (lf 1044913185855062030) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 137454927200446) (lf 1126007667169984550) (lf 137454927200446) (lf 137454927200446))) (node (node (lf 122606218043535) (lf 1117010366271782998) (lf 122606218043535) (lf 122606218043535)) (node (lf 5704884293) (lf 127550328455201) (lf 5704884293) (lf 5704884293)) (node (lf 1810641) (lf 82465788215318) (lf 1810641) (lf 1810641)) (node (lf 3457353) (lf 9003083072441500418116) (lf 3457353) (lf 3457353))) (node (node (lf 1062952877965025420) (lf 6862900449926877265948) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131405666967695) (lf 1125974681820889096) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 2550431770) (lf 16040714415) (lf 16040714415)) (lf 963859940119330832))) (node (node (node (lf 96216999387275) (lf 1116982328389730334) (lf 96216999387275) (lf 96216999387275)) (node (lf 1107989974287310998) (lf 9298140884738121613342) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 122609976631495) (lf 1071933684510408716) (lf 122609976631495) (lf 122609976631495)) (node (lf 1121531563521933528) (lf 130849266090020) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 100615985488019) (lf 1080963977066709046) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 1071934784021995534) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 78068681326606) (lf 8389369933) (lf 8389369933)) (node (lf 3375385) (lf 1071986461069115430) (lf 3375385) (lf 3375385))) (node (node (lf 3020234789) (lf 6346382602065745772560) (lf 3020234789) (lf 3020234789)) (node (lf 57729259987013) (lf 630578717172793352) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 945838390623109142) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473751) (lf 8781713137456840015942) (lf 3473751) (lf 3473751))) (node (node (lf 130854635831471) (lf 6862972507520915324956) (lf 130854635831471) (lf 130854635831471)) (node (lf 5436448841) (lf 1071931485487251464) (lf 5436448841) (lf 5436448841)) (node (lf 132507191877809) (lf 129749620146202) (lf 132507191877809) (lf 132507191877809)) (lf 810737553325326360)))) (node (node (node (node (lf 22541666230281) (lf 810737553593761820) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686313) (lf 9150566931048665137180) (lf 11879686313) (lf 11879686313)) (node (lf 8043744303020015894674) (lf 9003056017858387312648) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 65978550091828) (lf 1107993268392067098) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 79724190736521) (lf 837764099630121004) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416524441) (lf 8043708259921224646714) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 8707754992490189996044) (lf 5973401625) (lf 5973401625)) (node (lf 68727732019261) (lf 1098993765584617508) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 32437673631771) (lf 119857706909768) (lf 32437673631771) (lf 32437673631771)) (node (lf 516129) (lf 10804936730) (lf 516129) (lf 516129)) (node (lf 6375989279) (lf 8707745986390446866446) (lf 6375989279) (lf 6375989279)) (node (lf 3457321) (lf 1062964968028782642) (lf 3457321) (lf 3457321))) (node (node (lf 89464347826477860678582280) (lf 9297933711458680799248) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5167947789) (lf 675614713446580232) (lf 5167947789) (lf 5167947789)) (node (lf 68177036410924) (lf 1044917583901769750) (lf 68177036410924) (lf 68177036410924)) (lf 3424633))) (node (node (node (lf 42333143965709) (lf 1116982328255512604) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412517) (lf 9150368773764572102686) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443416787) (lf 8707538819708075819020) (lf 16443416787) (lf 16443416787)) (node (lf 65978684325942) (lf 1071984262045827098) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 14161207443) (lf 927848737299611694) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 137449759055994) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278171) (lf 7305586271203111387150) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846348527) (lf 129749620244518) (lf 16846348527) (lf 16846348527))) (node (node (lf 1302559) (lf 1080977171206242382) (lf 1302559) (lf 1302559)) (node (lf 1548449) (lf 3355738145) (lf 1548449) (lf 1548449)) (node (lf 761889) (lf 9224317870850037137422) (lf 761889) (lf 761889)) (node (lf 3506491) (lf 9076689904751377694788) (lf 3506491) (lf 3506491))) (node (node (lf 4094009381) (lf 8043492068447412797464) (lf 4094009381) (lf 4094009381)) (node (lf 1062970472097415308) (lf 1071931485487054856) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856700463) (lf 9076689879462610255894) (lf 62129856700463) (lf 62129856700463)) (lf 734173610343907344))) (node (node (node (lf 918828892453707914) (lf 918823944785068062) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633258023) (lf 963857187447832606) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907527) (lf 945832893064970252) (lf 65427317907527) (lf 65427317907527)) (node (lf 113643749955258445145505848) (lf 115454224154660) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47830836387863) (lf 1080962877555081268) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 1062926486531309580) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051474) (lf 1125977980355690510) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056881) (lf 1071965570347876390) (lf 1056881) (lf 1056881))) (node (node (lf 999903581619609742) (lf 1080983770423492698) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 116561924366530) (lf 107756703334433) (lf 116561924366530) (lf 116561924366530)) (node (lf 1712289) (lf 891795194289274902) (lf 1712289) (lf 1712289)) (node (lf 3440973) (lf 9224480030123436720196) (lf 3440973) (lf 3440973))) (node (node (lf 3288719399) (lf 7822131141761518780444) (lf 3288719399) (lf 3288719399)) (node (lf 131406606491791) (lf 945830694041731080) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129722695761) (lf 115454224138266) (lf 62129722695761) (lf 62129722695761)) (lf 1080953530431176720))) (node (node (node (lf 113811198713999) (lf 783718705078321192) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655849) (lf 8043618178033072422952) (lf 3825655849) (lf 3825655849)) (node (lf 118211661586583) (lf 891789696731332620) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 945863679390810148) (lf 2056315) (lf 2056315))) (node (node (lf 963870386017198226) (lf 102265520717882) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228309039) (lf 88520752578582) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 1044913185855160334) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 891820483057057842) (lf 3490073) (lf 3490073))) (node (node (lf 30239724216359) (lf 6346391609265000529936) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 8559919828922833928200) (lf 57729259986953) (lf 57729259986953)) (node (lf 65977744687144) (lf 1098960780235407382) (lf 65977744687144) (lf 65977744687144)) (node (lf 3375457) (lf 9076897071433748742214) (lf 3375457) (lf 3375457))) (node (node (lf 130854635823246) (lf 8043600157037493141532) (lf 130854635823246) (lf 130854635823246)) (node (lf 5436416017) (lf 7748515291257270468616) (lf 5436416017) (lf 5436416017)) (node (lf 1085498367919587536) (lf 137447141064730) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 89620398800920))))))
set_option maxRecDepth 524288 in
private def p36894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xafc39c87b70e5a09143b2c6530c751d4622b845908a218e42bf857b07fa0e0c3a887b70eca1ce41e882bf21f313441c950f583ca3eb40c28d0f0312063c87a8bf2a1ef0cc415f8fdb0e8543d60098c8321e7027c0164e9383ca39dc6718e93083613446ec50f18e860cc2749c44d08b21b84737401980323a4c877c25f0ed543b6198874f0e9943a612f8fac9d273eac15b8de28033097c3b590e9003215a67d582b71bbd006612f8fab003206c40c343738066027c02e40199f560adc153825f0ed637940d981e50b1e006425d86410c7a113422c8653030a15d42cd86990d2e15a43048e9306e633c2875cddd0dc30d2c1b9401983ca106c1c8839308ae11641f783a3073a0f443b287b70dc206140ca801886e70f741b950e984be1dac7d582b71bc11dae0c28179045d0fae1c8841b07260f941f7845708b20f447e5876a87cb0e4420d841907420e74228842e83ff0fac2a883e483f307e419b81fea1cf1e34393c7b70e4d4396226841aa1c7107431750e1847e05f286fc46306d543760a08072a1b7194c31f47778ed21e543bb50d9838606d286bc69b0d09435626a8392a1a711341b550d184ba08ca867c25f030d43364f7803f132d2abe0e381b4955b019c0348a3a951f2abc54785951559428608683850e03428438050cb8042083401e90468c47188c2b750c98dbe084c2bb85eaa18f088405a50c58a4a1b62861c52b0915046608c80d4a183103411480b68bd31b7c2f450bf8412179a85ec62d2177141c35c50b9853a18a433c50b785be1aa285ac581005942ce1a883f7074d42c60b283ef00d641ae2a5906b02a51df60b382d1024604c238cc14f09ae1df438c50af893e037c084413582d600fc27c8134a15b059c16d803d026942ae36d84f30c3a1aaa854c60b069a02f421f84228de30a3c255854b0de20422853c027010d42960f18fd2a08b05ac14784ab208a026a851c28d03411bd637a90a18e9e1d6a84fc7970de71e24379509d842a100404c506f89f641bc84a86aaa1370d2c1ad509982d20a3c255810920ea198284bc4fb05be1aac09890958f661c2e3c4870aa127181c2b746e98dd21c62848c575051a423e7e885eaa11b0af40da508b82ce4232371c6e32115423608687050261422e3b7842ca1130b7c27d86a720761972843c2df210b13ec841c16702691c7e3ca871ea0c705a483150818422411a37dc7a10df541fe3a38330a0fb06240c15023a0460cc2823c169208d41ee37d87a10ddd1cce3db8732a0f3059c0908519200f401c0995077851e197408690758f4a1bfe3c486fea0e708242f5507181ea0472837c2df026941b605e8420a07f186481f46e78dce05a437f810ca0d71c3c3bf50698a961bc637d87a10f051b9637286f08efb1ba43be50678f1a1c3e3db870ea0cb02ec069435f86920d7a831c10d0e0a04d2830c2bb04651cc63988244a0bf043c05d80fea0bb160c0d4505b8692414a82cc4cf0835415e269841aa0ab033c317505388920d7a397c61905b20914330872f0f5a1e72828c6e90de93fd60b38ff4a09f091c7ff86f8a09b09647e947058e0a1eb437c47938dca1e4a825c7a30eaf1e543ab50498eaa1e843c847238dd21c8a061c0c30015411e04e90458dde1b8c37d810ca087005c0d05041842a10042f5503f85b21aaa81ec2df09f61984355903b8f3a1eae3d687aaa073185c25184f30cc210b4800879c8e631cc43d087aea06f1ba4380503584ba061a819c47f06d940c62978560a05f140c09e502d8612057a815c5810cf940a610f81a693eb40a416982cf13e940a64f782dd1421409e36e849d0a2a152a812c3310cbe408e3cf8746a043401c09a41cb859e072a801c54b200610ba80fc30d043207d280ec16f05ca406e1828346a0330c34137500da01a137280bc341066a07d280ac6090add404e17082c0a02313f427f835e8e8b1d14198500f83ba06ca806c41f08421844270435d86920d720adc16d02b5402e1a5800aa0131ba43c5479f8dc61e7a803c54b0e0a1eb43c0412f9fca04ba120c2f9048140160b7850d00ae04f2801c78120031eb43b647878dce1e1c2a5476389aa04a20e5c4f10b2e072a392c54f07c5072e0e583a70e4a1e243b14ffd89a23a8a120c2cd04fa08b41988ffd04813ffe3d6872e9ffb1cbc3d687449ff7134c20c4ff98b1a16e27fbc21f05d207427fac135048e1c1c7f9c7a10e613fc6306856e9fdf0ba41264fed853203427f5c2b709a204a27f4c2e9043e0d1a0acc16d02b13f9e2c6856e9fcb1c2c19886e70e953f8e28586bc9fc30adc75b4fdf860a0b027e6c3491f993f761a4800a823b05c408e4fd785be3f5a7edc7b70e713f662c7856e86db0d2c1b64fd78db613ec19881350e8a3f563d687049fa71b7c2f48fd186621e4c3ca87489f9f1b6c36f859a9f9b10f421147718f6e1dc27e5c7b70ec93f260f281829f8f07940db4fc58c7215e41b44fc3821e124a7e0c3c107253efe1e583929f7b11641b54fbb885610627dcc45908353ede15b8faa9f6b079c0d94fb38176002a7d8c0bb02053ebe0f681869f5b06440c24fab84be08ca063c0c700153ea611f82309f4b0d347d24fa78066022a7d2c43d06bd3e8e1e483929f430e741c84f9f856e08ca7cec0331f37027c0454f99879217127cbc03300153e560f381b69f270ff410985770bd1) (ReplayFast.packedGroup 6 0x44e61c4841aa26704a4899836f078244dc89a8e5aa26f0e741c7513586de0f048955133a132005c20b842706ba37ba898c35d06b612b42828560a25f161c2c182a1225b12bc33c512ba20a0e3a094c45908a2117422b912902523ae2894c44d06e1449e8938bc50022396a893c017001e2f6a892c23f045d448e138829501f944860ca8182a23f109c1ae511d869615ba88dce7d073a44661c884d11bb9445e1ce8ddaa22b43f41ae5113838e0e8c888c72d221f12ec1c8510d83ca06ca885c41b07120daa20ac42708291cb60da859f054e1cb2884c4d1220f0e4420c8395084e0d7a882c395220743f41af510186ee0da25dcc3811771187e329861ea1ff0f2c1c750fd884e105a87ac7930bd1432e2688390a19312dc06a50c78d1215ba860c79d0f561a9a1d8c3b106bd42fe0f08330a16f3a4422c90b0a16713446f250b1a1323792857c37906d142ae5ce80111ae5428622c845d1ae915ee1c9844d0af542762688fc106dd2fd60d9838f0b3a07745fa4b5585e21af25a6c6090d5e1a5a58cc1b30b3a1ce60ee87388edb0d2480a47538856105a3a0c3490add04a66f88b5509a20adc1c88393025206dc1d0873d860642c239bc10f01a5196e39487488af70f041b64197832e375c26890990726113422c83c106da39721f2c36d04cf0f041c74255871e06661ca835a832f1d4c12a867f03862d340d981b51f9e0bfc0cc90991bea2c641f2819702fa106c6f8836b06d20e242bb859c832f0bfc13e82cd04ce0afc3298fdb21e2065c104857a87cb19fc1a5863b2132194c32d82670cb605f4102841b098e0f92133c2cd057e1cf47f9824483331164228845d08ae18e475e8eb9069611341b683c10e820e4c1c7817d097a104c1ca839d0732066430f876d0f0e1cdc1334b4d84aa190422c8eb908ae1174228844d038606cc0da82fb1f9e1d040be800f03122d321f2c3e50aea0b4c2cd4b4d9b0a0e0c5ec47418cfe0b345a6836d07820e4c1c784d1097a0e6415f87410a954266268841a84ab09543a9c753083613446fb4fc587960daa3a9c44d08b20dc476e47478bce19663c9878284ab070c12a81b28707043c01742558706095412d8261038606d47e7822d055205f41028017001e1d1c3a9841b098e18ec7e283e506960d2476443e59f9e15d4329865907ca16723a9c24f089a116422884570c721d4c5ee905f1b111d4e226834b06da0f043a9438383860e0c0d950978952428238cc1650e3142461099090a043059c810412f82ce04ba0e5c20f039542261ff90caa0f31b6c84446f182d21bc2837c16720dd3fd616b8ff48e5f1b6c397503d8db640f283bc6dd20ed41ce2779078a0330a4c80c503f82ce425a81cc6db20713f5e0b38fd69fd31b7c85f47b78dba42623d6c169215d1e8627890b28f2b1b6c85b478b8dba40fa3c4c6df20e51e1614c8fe88e9f0a4c13746618dba198232fc6dd0cbd04ce0b381328263059c098409782d6025a32ec6dd0cb91a9636d86a4813b05ac04e409982d602622f2c6df0bc9178e36f85e28bd71b7c2f5410d82d20432084c1690211041e0b48106821705a408546a78db61a9a355c6db0d551a8e36d86a28d531b6c35445e78dbe179a3a0c74f0e811c363a7870c8eb31e243ac47178f121c5a3b4c7950ed11d863ca87608e531e5439447758f421dd23b7c7a10edd1d563d087548e6b1e8439a475d8f5a1d7239dc7ad0e751dee3db877a8a971e2c2a547838f0a152a3c0c7830a951dfe3c0854a8e971dfc2a543318e960cc23a4c749066141b61a48f96829f05940a7415182ca05420a6c1650299026e0b5809a82a705940a9505387fa4322820c173218d40be16c90aaa05b05ac84e477d89de1df2813c6df208140461a6906ca0130d24808500582de40ba7c9c16d20593ca614c90289d270a647f740b982e602e2059c173016502c60b980b0816f05cc05b40b582e602d209ec16f027905860b6816082bb05b40ae4421869a108220fc34d083d367e36f8f9286df0d2c1b74423869a108a212c34d0849057e0b6815e96bb05cc860435b86920d6a5acc2ef20091d4e1c9838f0826187c1f2474796ae2d640cf83310e8e1c763d0871c8e5b1a6434b43e587422d721c1c23305520abc15b822f046e08fc1f586410706113422b845908a22d6476d872d069633fc1f2836d03c212f41e08b5d071d0fae11982b71bf10f9620c839107d613c40f08b5c87070a9c0ee81c30b1e1904226845708b211443968383097a18f436e83e503c21d4c1a58b5d0b3a0e3c5fac5db078217625aec39507320e743b6874d8662152c804874c8edb2d3c8298b5c8ea71b7425d8ee116a6182419886970e9a1a643a7859f0f160e6481343e599f60dc61a58370870707741c8839307ca0e641ce83c10eda1eb400781790ea60e0c2be87398bb61762396c6e11be1006600c872d1e5239d478f8191030a093c1328da1001e2fd482f844d08361344704472d8e5a3c7473881c303663eb40f282650026003c6868d9d190243ec5f8472d8e5a1ce43a1c1c303651ce659f8b41036606dc0de81c5030e098c12b83310e861d343db874f0e721e2c15f84d1083610641c8845708a213c41cc854a8e5b078c0f28e93038606d487a825704ca05fc0be80170026003c3968d0f1b3e320c5f990fb821e1d4604f802a8e5b0b343a8841b09a2)) (q (ReplayFast.packedGroup 6 0x40ce1308f9e874332441d044578c22455a1d0c45700320e827e7c43b06b90e867e783a1229a3a121d0c1290cfe45341d0903306da35cc22682650c810e861e0914b071e0e4c0f28fc70742061c039826304ca049438cc5190e313f860ca81849f9f04a47a2d1051cfd115e00c8e6508ae396c648d11b226d2d461ac842722ad166e05e84390845115e0948e5f22562cec1ca836f07b20d7c1b7843508620f4c2b04019802e00621f2c25f17410d961e58fbf06d612ec2269118803304a45a8801906ca070c31b8457036607740f280131922166c1f28c971a423cec7ce83c106d60e4c86f844d097636c405f91188b37070c0da81b3002607940ee82a7001e166c25d8393078245848ae459b8b1e077430886970d32166c2ed85d90782456c8a34c9183863e941ca859d0bb60d74218843b17ff161c2c182a10cf1115e0948b5100320d9422b8b6b83863f840da4457838645548ac81b48733069433c43658ae2070c0d98fcf03ba0d947a2914916d63cdc2c7800f17ea2ffc00983a1073232447ce83c107260dac1b3849b0a2a0e1c3ab878286cb070c0d981dd22663ba400781e5182634e40098ca50332099c7ce401996a200641b2845721d244d621e835c88af070c0d981e503ba06d4308858f08ae444c1ca8fa5226a12ec1c983c122be45868b08f9d188e0adc63e516199a20adc684515f8386003c0da915d976e0adc5f651358c22163c0e181b3036a0a9c34b86990b36176c308858f03ba0d342ec83c1226a456e226864104be0dac77f4365838606d41b291599bf20adc76044db89b2136c2b0436583862d440d981dd036a0a9c00c86110b1e115c88991551d9a3b24637800f17b6456425d83890d2e437c34c8d870b3602fc88c844d0c7615cc1b2515987263efc1e08f9d19f145562c78611229e115a89ad1192253001c2b740198252164433f912900323b2a894d13322692d461b8912902522d448aa915908fe44147688db104ca1dac7835159a20a3d128abc0bd08453f867f08deea2ab18ec328836f0b9a160a5a8cb51226a4534874509b872a426a8a9c3330db145461328faca29b0dbc1e0915096a30dc4894836f07ba0f4c29483c10b1e070c0da81b3054e4534235847f22a2190431d8b5103ca099465e4b519d9a194c5a85151871e453e1ca8fa4a29b070c0d9812904aa45225a8ced316a2158426c8b4ca2933b2c0f28d1aa28f184405e8424a28318442b750e99e0e3b448748f4ca26b04a42c8867f00323ba288cc6110849445e0508058a1ef092431950b78b1e4052859c011178d42c60088b9c9fb70f241c74b19880a18023b6c58f0ed91056226864087cb003c602419789a21062094d0b10252065c58c867f082a3f6c0f383e5213206cc0db81bd038a170c36f864104be098c12b90f687cb11341f29118a163065c20a812916323f6c85b839d089a11641b88e7c9fb73a141ce90b307212db613280ec9633065c09484150cfe070c0d981b51f9e079c0f181df16320e442cf84d105a642c4320825f04ae0afc7ed801716da43c2858c19716320e3c0e183c10366079c0948415089a116400b836d1e752c660e181970366079c0f281dd001e04a420a83a3073a325c6908c050066027c04583c10726134470d419782522c6472d839d032d2c660948415038642c40d9873f073a445c76483c908b22c6288bc39d225242646f750b1802e3b42094c4150252445c8589135228242dc88cc38f079244628a0d1352281450e2ee85c2a2730a3c3a65135a25242dc895c38f22370f041b750b783ce06cc2cb91390b8942c688b90b7225242c488bd115038644140d981e708b20d6c1ca839109a238a2882c36f21d70f0412a50e783d606ca094c4150252439c72e84592132375a873d1292269065e1c884d11bad04a609481c3220a06d40d982fb032e15c48758edf03320e3c2ce90ff078608242f490e703dd44461e4836aa20b04a489a4197838606cc2c8819721d7441439fc38f0b7e167222bc1c3222110568959143082911461328186882b452422b8451038a105422c844d036e1cfc8a6911a8e7f1164226867f030e097c39f83c106da39ba39fc39309a21cfa7cdc7170661115e2c7841508a2071c8a381e503ba113422c914d18ba39f46738033226e43ac1e08f9b1795114620a845708a12da625d839288af116422b4451882a163c22884578b1e426488b8bf488a31134228845716d244348a6c36d22970f041ee913719c9450e8959143229310548a3d099228d43de59f90f6a28f19048a2c25f1bb11cfe039818707260c0412f8265098e0afc0a787170e7d450e20a844d06e245061ad839508b24462885c1e5030d43ae22c8b471692115c228844d16d206f40e2911903270e841cc90eb030e06140f181930e9943ae13182570e992da65a38b490b7a06cc5fa81e507420e64673874b1f960f441c984d121d510562c781c3036607945fa8b69073a426420a91412216384a8a0c36f07ba334289fc00f176d2da62c781c317ea0e641d081b303ca3f3c2de844d08b2114422b801722660dc45b4874b1f960f441c984d11c2544ee0078b8ea267163c0e1819917e944ae09491332256397489d8e5b227b105c1aa8368a27704a488a512b8b1e070c20a913b163344dc1b58ec8882b070c2c7912b07822c641ca8389082a0d7a89dc3c11632) (q (ReplayFast.packedGroup 6 0xcf40ec5229800a089410c808aa44f085420085e8a44b0d2c2e6840507c141ee18985330b9e1b6224ac28f0956042c83d809a892312542a78490a4470d341a5852907c6156c245522180ca0c0c0a9439b872e0e6c3c0521f851e197290ec4ad06e1486e188852b0c9a1b6285ec2ed217948663968602a42f180c90ac40d0059484e22d8416a417482c1e683cb1e29484618b853302bd483e28086baa41b18646d2520b9a260f246855209843601fc05a517b862a45ea903c3110da9481610e8604a4070a541375201899e10628ffcf1106f23c0a1dfc40307cd0eee1df8557077547f629786d6a2f714bc8bd51fb899e0e4a8fcc5230a5210928fbc4ad01a919168bc86450add47d610f82e3068d47ce26a8686a3e300dc0e851ef88b60daa8f6c52d02b547ae1d086451fcd47a632583a0a3b716548ed51e7895e19ea8f2c4ad083a123a8f1c0bf0902183c210419d8e4643b412c819ca3c30be413e8744a3bf13ec02185990266425435451dd8512186432e51db841e179a8ecc52b23b103e629680f9061e05728ecc3110c9a1b528ebc6bb0b1e475680a86bca3a712241b647058e0a04228e8c4b70cf9189631282ed0ade163c35d51cf823600aa8e6c3b306b5472e2f685d8a39313fc2828422859317b42db42c7858e0ccc16451c7838643828e2d1a714ed470e0908a10a383225c449859510f946fe50a8a63023e2a728deca8b13e2047c5164a3193a228c40918a28a377107426e51b98e1604c28dbc067071d46d6099902d23671b9438451b1851e12ac32f91af8bd243963c987a287170e2c1e090e506d946b60da85990d0946ae2f4909f013546a612e822ea34f2aac08f8a209f9b02f47e651a589aa0e4237ac6f50709468e3cf8780a343295452280e11375467e21f8420a33b008482346a18d421d328cdc3cb06cd46661e08366a00f059c16d8043200d1ba60a786e90a95465e0c88182a32b0f048c051938b1615ba8c8c37706cd463e20e844aa31b07b40c1472f85121cba8c5c7ab0efd4626813909f2059461e2708424a30b079c0c35183857208ca8c0c395071d45fe37786fb02191b9e3738330a2fb0304005517b8bae1b628bcc2970cf545de09e82eb01a945d628482e5027945ce27e84e0a2e30c4c0af516f8bba16728b6c30d052a09c28b5c1e7219d45a629783e096172c2c1a3516783ce060a8b2c2d30d4e458e3d58744a2c3117420b515b879a07ac86fd0df03653e967d2839522b5457e12f8184a2bb0c24160515b872212ec05e86111f9945661328184a2af09841195155869a454e2c79140a29f0f2c89b4b27964e0d1a2bfc37f0afd452e329857ea287097c117418184be0602899c3a3073a31f288ac3a3073a31ba84dc2230c0141f622c91149f330f047ce4b6b8d4213b43a64b51821e00aa5a4c37917792d1e22c83688e5b10141b743c58bb208a40454129a21237c200cc72d02522dac00c8b51213606cc0db81bd038a3e648a1838f07220f241e284bb168e2d2473e907d0c224464211844d084e190431d835905f20a0c253801121da1d6c1c24f99873a165c7cc8e7ca25700445e550df871e165c2e2507d817e41f25a8c0190e5a04a45b585bd0b2218dc84d81b3036e071c15390df071e0e441e483cd0976339c62e8e5d225602fc5a89154a25741b42b3914ea1bf165c2e283c92266397284dc0190e5a04a45b581e71cba437c8a54415882a0db2396c72d22552cee12f8d708e5b1cb400c812916d60e7472d81e721d211446b9472da256006439681b30b2e170a396c019025218445b581dd03ce07ac6708b3b21be06641c783910e7e0f0425d81c70846315c21a84311f4e028c396412996d60064094909b1d160f2489b82551cfd426e5b58129220a324473f4b6b8032426c0e181b30e7e0e740f38b6aa29f184421191190d2e10d421d86bd0a56454a88dc1c3223606ca8a5c3c9072612ec88c844d2221446e0e181990e7d426e84d8019038606cc8a7873ea13700640e181b30e7e0e740da812922960064094909b2236070c0da8e23056e3c3a8a5cf01056e385288dc3c904a9426e00c81c30366426c39f50e988fe0dc283ecd7516a337748198e6e968b07740db472d89b6158423b91188ad31a5c18890c487870bb435e43a1852e19e21bac3d306dd09e61e5825484eb04dc0684263872a0d7a0c9c279066a09d200cd0e90032064c1ce913707220f0425d85690c220e841e5826316a233bc1bc8bd3002a319404f8f9d005a077483e4263a1d2064c89b83a1078615a4308839d072212ec28b80190b1e1cb40de81c5168a0dd412f825704c62d0459f8dd909861d325a2c641168a118c05f9154874343a41d08019223637747cf8e6e968b105488c437586ea114c1b442ab80222f320c9d0e9074200642b491351d0a39f40c980bf1bb635cc8a58e6c8327064c12f8e6c83270d946728bf518b62d0c5a281870c8207740ef844d08be114c88c84bb07220e4c6ed83c11f3a2f240c982ab038a06d28aacd571f6e35c28a5c2651f3d451e0f29133830e446e12f8e6e97eb163c0e383a317e915a600c90e9025215a473851139f3e377a874c3a1003204a472f8e651cba18442c790e91cb60e7489b90df079633841c891130976315c211872d006606e40088bc5013e00ac0658058a1d304a489a8e5ea1bf02fc6eb8d6f1cb2) (ReplayFast.packedGroup 6 0x272c5108281241146862628909121605b452b82ad02de0cfc2ac86db157e469c34591d49443131492891a1144205c44e581731342058c1988a7115354946484890b02da295c180920987422a5a8d0c16f098a282c0b68a57067e156416b82df152a46848d34a718dfe12a45524a2182e62684108821514fe496c55344c582da26fc262811f10e221bc510849f095629c453a8ab98aba154c1a183390c8e289e9288678944305b4262811f02e6263c16889bf1442289c00f821105162ae45398401208e05b40b7833f068a00dc01e81db1461287e1458a1e957305cc0b6898f02c6157c1a286010b9a2dc4533808d14760fd455682fb15724962510c16d098a047c4378871137e2884140828f14920e8453a51a18c521af21d0c55d0aa60ce43249251074128861588a20a1370d0c19c8270a0ff0d1419c81f696e71a7435e4b718abe0d145b84a21898a047c0b9816d131e157c1a28a21040e085451d8a7316e3173c3004a21898a047c0b689bf02e6263c0b18a2105a241fc37d8aef803a0432552c021021928860b686df0dba29cc92d8a748ef305bc0b89208898b05bc19f855902e2131451086bd0ef218a431380d8943f007c10886e68ef3156419f816f098a288435e816d13c60bf44df855f068a287c14784ab0ef2181450e8aa5059e27cc19f834503a52a960b7817312f60854255828f0dba18540b190ed0f4e2a94330477982de287c36e8559067e1aec35e861502da278c17e817312f620ec41c81630abe0d142b890b70cc218043d38a1d042a43b416781d313e51a762a983390d16424c92844c582da05bc4f182fd02e625ec4df855f05a6131450f828f09561a745b885710ef21a64255828f0db605bc0b9897b02da278c2a98163067243b419887a70f321bfc32f86370db216f42c7925f1fa61a5c50e86110b9a173c50b808d00ce2bbc3d6909896e30a3c25586db02de05cc4bd855302c6157c1a283390c0a287410a840121da1e9c5b8865f1fa618dc2de86d896e305bc1a2855f0c0a2874552c57314251a762a983390daa1b6c0b7817312f6058c2af86370d3a15c432f87a721da1de61068207042a27cc4fc8a1d0b9e426a34ec637055a2dcc36d816f02e625ec0b1855f068a18145b88a1d042a15d42ca90ed13da27cc3d3865d23ba185474989fa898b1a642ae855306860ce426286d90daa19e42c786090d2d131616986db02da05bc4f182fd02e625ec4df82ad02c6157c1a281710c6e192432389ff020203741408b130d7e180450e8215056e43c43998268855b154c19c867f0daa0ab43248647098a0af40b681710202156419f867f0d7605cc0b1816f0abe0d1452b89a11556282c4e58aa5152e1b6c27d82df01c6127c28e828106022c3434d8b110cc61814553821508021d32262c67f0aa60ce436a86370dae156419f86bb02da058c0b884c509a6133415a925d23861b6c34e812124c6468452a849f0d3f1e043ba84668d3b1b6c0b68171020205cc0b1816f13ae25e44fe8a0901ba0a04180849f08ce2c343bc87710d3e40dc878874b012a042a15ac16d02de1a72156c559067e19fc35d816d02de0ab415a869d824a048c34089e8856b19fc2a983390daa18dc36b817302de49a415a869d24c604844bc840107ea28342e68a048d3b4974255828f0ab20cfc33f86bb23861b6c26684c502e6058c0b7855f068a468c3c385710f4a181432e869d0e9a49940908979042a2832932c17302da261410a8a58856b156419f867f0d76470c92e855306721b5c2de86d50c6e499415a526982da05bc52d8121141d470e0b6816f238549960b9816f24c60484181897913ee10042e78a0ca4c705cc0b6898508020fd452c85cd14a549760b6816f02e226ac09089ba856b0c7418d8321099a13140b6816302de157c1a284ab23461e1c2b887a50f2e181432e869b0bce29640908a0c855b19fc2a983390dae16f436a86370ab20cfc35d817302da058c2af834502e249743029267055a295c4d08aab13962aa455386db05be0a3c25582150802498c81b90ed02860422156c17302da058c15682b5137e047c53a8a77131e4994539526782e6058c0b781711416288450f897b1362287415682b524cb1b6c14784ab042a100487692638f4e1e6432e869b0bcd497633f855306721b5431b86d70ab20cfc35d8571057a4972930ca1f023e29d292fc5bd02e605bc4bd922707ea28742e68a16937f05b40b78171137e047c4d851a38dba0a3c25591a30cbd49762de817302da058c0b7817114ae26845558a0b13962aa436d84fb051e12ac32f87a30f4a1e4c9138aa70b9a2a7c28f83f50f0d496e2af83450b02181292cc09b24af1b943a4525581ba0a047cd8152a387470c52e4b5795ae0e8c5954b4d89fe2d32564c16702ca2762562cb57159206445624b57831e066c5ab52538026005c1d352518daa42dc36c524f8936146c2a5524d805e02da925c29d0c5619f2924c2210171491e0a080e4a48b0bc410b81d0a487163430486ad0d2d49062028602a47f0754451523d8a661b5230fc42b0c3d48ee0fb8086a47305cc0b7805aa46f116c20d523583121622919c17302da0222918c131029e1c3c381522f82da05c407e8afea45b0424382c6fb20fd0c6618c831b0e0a420a915c2df0d4d482621380d8a377101c90441d989fa14848dd41d583aa)))) (q (q (ReplayFast.packedGroup 6 0x1a5c3048679109e173452989bd13161cac535484f85be13ec0b9816d02c605c44e08a59132229e4395c2fb040e0a3c311d1b906611316156816d0aa605cc19f855f068a180452c8a69098a0f9a2e0c5c11659131604381b10066075c51942ad828e0ab41e0817302da157c1a284c50c022dc40468ae50c4626540348a408c4705cc0b6833f0ab21af431180690f7e1f048ea4623909e213485b44c5878205cc0b6899114f61a2c2628a3d0b87023431144c58ab20cfc0b68a7b0d7a21d4439817102de07742e180d916590ab61e0814702da157c2ac8345055a18045968a7307120f345328ae5077a00cc91942ad8d320f040a3816d0aba0d0c0b986bf0b1e2cc434b8609163e19e41568ae5011a2dc458d909b04be292a156c16d028e013c55d8173098a0ab44c28a5900d22dc451b44c582e605b44c78a7316e22ab2156c2df09f605b40b181710a2e0ab426283f513262dc44db872b147d264e16f84fb02da058c0b889c114f21cae255877f0c4b3f5409844c582e605b44c08b7113210ab616f817302da058c0b882fb00d2264c4b6828f0efa1c2c85f404f828e05b40b781730abe0d144ba804f13ca18045b885cd0c49013e0b6816f028e2cac2af8559055a2cb426289e90b2616544ed89d1077a013c1c783c1079a48cc57244c582da05bc40b8815067e15645b986ba855b05bc0b682ad098a27a2312c9d3011a2774311c06915c913162ac833f0d76163c35e816f02da205c0b8881501b3189406c42ad8bb605b40b789e313ae051c595855d06861a643408595166a274435f858f0d2e2cc43048679165e279c30c865313aa076e5948e930b09051e311816f098a051c092816d0246156419f86bd13d20b4c276872b02e625d40ed89e508021b7c1568163068a27dc3bf87ab0d5216540e98a308c471cac0b784c5028e04940b9816d024625d40ed89e508021b7c40b8171134a205415681630c2a188c4f484ed05a61a9c3d98787093e12ac4f08ab913cd188e0b784c5028e04940b68123102e205419f85590d761824345856e81b3188c06c41db898a051c091812502da05bc2af83450c02076c28b85cd13b9076e2628147024a048c4fb81db02da05bc40b88150abe0d1430091d513d20b4c27686db02e625d40b889a5055a15741a181630f0e152c3d990370d4e18544ec80211412279c92d867900621afc5674a0982da05c40b789a5051e04324fbc16d02e205bc4d284a913b1076e0a3816d098a0494091816f02e625d41fa869d13b9051e0b9816d028e26140ed840107ea296434e8a5283b727dc262925d03b649a4255816d02de051c4eb84ef02c61cac2a5828f02e6261400e8a07a06e0432395c4cb09891a8684986bd0d2d1a762af83450b9a18020edc9f702da051c42b8859098a1a7439581db0a2a1a824fbc16d028e215c42c82ad067e156436d8abf16e62972395c16d028e215c42c84c524ba127c350cab914a91a760b68173130a0c761ff8a4e83b713140b6816f028e275c2778173130a49740b187870efe152c3d98fd5206e076c52c925b144a293c1458aa483b713140b6816f028e275c277925d055a0cfc2ac831d0c2a1af48e187950b2a28c40b6816f13ae0b7c0ed80372109076e19f834503b50c760b68173130a05bc4eb833f0ab248ac52e86bd0c52290c1438aee828f051c0b9816f098a04844bc882510461464156855d068605b40b1855f068a0c74506860116e217342e491d513ee2814046869d2386081c03283f515ea2bf436d86bf216e2bec33c8af924d2195432b86a0863b051c0b784c502422094411925d055a15742a9834302da0ce40b8831d140e1cac93483a1157227f408080dd16261afc513472b8b7a05cc0b7812112f227dc0328401042a1b7c28c925d02c612ac50487870e961cac3cb870f03de17a4910857501ba0612504c16f067e15642768a1114421aea503c4c5024205bc0a385530672281a18ec147098a04842a9816f06720c74503c6d90dae18dc5039269141213b45088a218d161a72504c4c524ba12ac147817302de04844bc8401042a1b7c0a3851902c60cfc2ac83450e9a1e1c3d2865d0c2a1af40e989f4940f154c19c86d902e605bc09089790802085436f88251046146492e834302da058c19f8559068a05c41d08ab913fa040450480dd05022c3424f8b0f0bba2c2c33186bd16222dac8e1431d82e605bc090897908021b7c41288230a3249740b185bd0baa175c50280670d3a0c7493483a1157227f450480dd093e41aa18ec4ab06391a760b7882510460cfc2ac84ed09d2284450386230d790c760b9816f12f2100410a86df02c61e1c3cb85e90ae628020a3c17302de13140908979104a208c92e831d028e050c181830113ee27f45b883a1141a49a4200801d092913160b684c514ae1a745538a2106062dc45494a2182de1314505816d14ae242c484855f068a1a74553860123aa469c16f84fb02e2272c5108aa909560a3c8d0855f068a18040b989a102da295c0b18b710b9a2a4c54f82070a3e0fd43a651d7a18219828eac33f0ab2475a34ec171098a272c5108aa9234205bc5058173134205b452b8163067e15640a591a70d761af4484890b0d39052e10a84ab051e0b7c8ea814b028a48b2904c6ff0211475616f84fb08020854255828f0e9a050c3784a21a3421314484890b02e2) (ReplayFast.packedGroup 6 0x409c3cc90ed0e8f0a041d080948e5704b40b989a1009e16b42d88aa7153a00fc27c872b0e12420a395c1731342100410a804f0b22154c2af86e50f2640b42f38063079a16f41f38a9e825b02340278323064a0b6c09682d705be2a3454a8aab0b5a2a9c3958173134210040b889cb009e16442ae809d208e1bcc25284ab0f2e2a8c09785eb0ae2492a395c173134205c400e89ca8d430854200908e8d3b05bc0b9897b14160234027820d042a27cc2d686208d1313b435146598802196481346578c4a013c921816f0cab208c41285c28c4b013c921808d02da05bc0918125102a205c2e1462182da05bc50e811f14e517862af83450c0e198c8c986028b87154c19c86d70daa115e2c59092825f02340978aa883af02340b6816f238904be0b6816f24c10256046816d02de2a5c522812113f9023602781d70b1a023430686970d32490c19f8343165e2c5c58f824d047e1de4310408d812a075c308804f02de023456b858d0d2e04bc21184270d32490c597817101a208d4310412f82e605bc00080590b62016a04ac3430aba013c0eb92430cf22cc419f834506722c9c2e185e115fe117404a812f22062c8a097c16d02de013c0eb808d24862cbc55d855d0ab205c41a7845708962ac44e68ab514de2a845598a19072e12ac1689072812b0ce419f816d02de0d0c1a28b270b86178457f8b3108ba157402781d7248619e40468ad7165e2aec0b9855902e20ecc20d8b23089612f42638457156a268c5378aa11432273432b865505fa0b448459021012a04ba2f0c16f011a2b5c027817301b6178402d83b3162e005c59145e1800248ba2e1c55d0aa6123c2ae816f009e075c921808d15ae15640b891cd0896419226bc58d218d115e1a1833f068a0ce4213842b08ae2c9a046c4d7071e2c6c2e183c102e605b488681b315ca077404645c383822c5a26bc39f03322c8a133c6890e81075e0eb8b35163e0ae434341d78bc2135c59a855306860cfc1a283390daa18940eb85c304cd075e0eb88b68c4b189434e8267809e099c8c9469d86860cfc1a283390b87183c2e1462582e605b40018b1b010e079457245e18aa60ce436b45d58c1e11f421244d783ba2cd458f83bd857206da156c2150bcd099e1a1833f068a0ce41a685c283b708542008746828f12ac89c404f828e2cac0ed833f068a074c02741d785722c7a027c1d7006e099c0a3816f009e15742a9817302e201844b78997133a25dc1ca82fd0a320ab427782d1026619fc381870f0ef605440a784d70bc2036c06f8411165a266c35f848e83af099c0a38b2b02e60cfc2af8559068a2b5c0eb81c7077a2d5c4cc42ad82e60cfc2ac86bb166a1a044cf4267828e013c133839502e605bc5ab80610372016c0198ae500ca06ca133c16f028e2cac027817304ce06e40e38ad7055a0162133c147009e157c2ac85d5077a46dc1338ae48bbf46cc04e45d5828e05bc027833f068a17540eb89f115222a2c277851905fa0b448db81510c4a1c422ead239055b00cc8db8ae481b3198c2c2404f809e0ab406c81471656175435f8019166117562ac833f0d7a176c595855306722cb436c85dd16521706331858283b7070c58b404f809e076c16880d9028e2cac2e08b2d0baa177c2c985e115ca1a74133c03304ce48ca34ec16d067e157c2ac8345077a075c51645e1879a0e3a2efc55302e605b419f855f068a29dc4ca8a3509de075c01b91b500c60f341f38a6c8bab0b440b9816d068a0ce42ca81b1038e29dc4ca8a4109de46d403181fa8b930a3c25590248b83013c0ed82d1055a03640b6814716562aec2ae834302c605c435f858f16621a5c3048679165e170459486530bc2177c53a89c309de18f43b282f90502145424f874c8b83176c2c144c58e161df20edc2ad01b2176c0b68147165615741a184c50d7e163c59885c114ba1a5c2ca8609145219e45978a5b0c32194c0ed8a428b8313140b6885710b24752262c04f02da295c277885702e6261442c82ad01b2051c59585530abe156419c8b2d0db213143458a5d05be164c528838f077a0f3401b91b4898b183419f85590d410ab62a983390dae05b40a38b351656131434d8b2f0aa60ce415685c910b2215c2e08a368b93154c0b683390d0221c44378a3b0b831b542ea9092855b05b40a38b351656131434d8b2f0aa605cc19c85c90d0221c44c7886f055a1b542e08a668b9305b40a38b351656131434d8b2f0aa605cc19c8859130a215c1568a530daa17062e99092898b05b40a38b2b166a156419f86bb01b2013c55d8a7714ba13bc16884c5056617022e1c4cf164d17060b68173132a08540b183310e1604cc01e803f0b3d13160b8816d138a21e443d8281051e29341d08a7c855b07740b9816d0782170a06cc14702da05cc19f855f0ab20d1406c86bb166a0ab430084c5132a2dc42e6884f0b862902262c3450abe05b42ac833f01b21aec0a38b35055a1804595855306721a6c59785c110b2215c26245c18aa605b419c868110e221bc262c6d50b92424a156ca5914e61a0453d40d982da051c15680d916e229a42eb85c081b30ab40b680d914721a7451e40d9855a013c0a3816d02de0cfc2ac8171098a163c395884f10e621d453d80d90d79213e0b685cd10ca218c8ea8a6c8e57163c35f816d157615741a1817302c605c434c84fb05be)) (q (ReplayFast.packedGroup 6 0x1644031814100ce28140188a0d204e1e5c37f81068063154c0b9855f02e217b401883e915860c96244837084e705cc0b7897913d6007c14586ef0df628040fec4a90219075e1a1855d012a195c33e8571011a013c0b9816d02de05c40928975134a273c1458211003e075c4f285ed0062276456584a907fe09cc390819f03fa45fc04d41fd82da05bc1a2833900c607b40fe89d284e705bc0b9816d12ea0ffc0b889a50952154c2af86f30eb2026c1c2806306c20f3c1f489dc83af05b40b8816f011a025409289a502e625d400f804f0b22409c3cb89f70dfe0a2c086412f811a02540a383430aba195c33e8571009e1644097827302e605bc92e8979141a075c50042738686157404a86570cfa15c4046804f0b2205cc0b6816f02e204944ba89a513ca27640ebc2150802409c25480210f2e1bcc3ac809d002a0e1a0a3c16d02de49a409289e6828b02542ae83430cae19e2097c0950aba0d0c0b7812f141e195c815412f812a02342ae834302da05bc09289e70c4a40aa04ac08d009e15741a1817302de025441d8839141625ec0a28211042a27b43108147025e40ac2c085e10cf5051e04a814502de05cc4bd8147042227b4194816d13c605c44d883390956075c08580db01ba1d3c4ff41d7812a051434e81d702de05cc4bd820d13e6013c0468a0b042a18842d78a1509ee0fec192832f02da278c2c881630df21bec3d587810d52147c2d18a16829305040a490690215051e0b7817312f605c40a389b0828b05b40b7809513c605cc4bd814500c6019403389f9142e0d1419c85d703f505160a2816f012a20e441d804f067e1564139867f0743170c35c427382e205bc04a89b102e625ec00e81450a8e05bc04a8a0b02da278c17e817312f6013c2ae834302c6026c37985d304e604bc33c83a12172490c4fd8abf059a0cc2139c16f02e602544bd854702da278c0b889b106860ce424a80db01ba09cc4ff45d382de05cc04a897b0a8e026c379816d13c605c44d885d3025e125406e80df13fe193450d45d3828a05bc04a8a0b02da278c17e88391076013c0b183a10ba60cc416789f30b4e190a2e9c16f012a20e441d804f09ae2afa1d0c17102de02544d8883910760a041d089fe828b05bc0b6809513c605cc4bd872b142e051403289f90bae41fa0a2c09502de075c0a2816d0a6a282c16986db0a8e278c17e8171136205cc4bd88391076058c2e9472b82de02540eb814502da14d450582d30db6151c4f182fd02e226c40b9897b107220ec0b180670ba749544ff83a1025e0a3c3a486e50136051e0108a12828b05bc04a8a0b03ae0b4c36d854702da278c17e8171136205cc4bd88391076058c39585a3142e019c28f9255028e05122d1c67f0aa60ce40b7808d012a1b5431b86d70b7a20e441d85a30ba6499c321c6430add1cae0b7809514160b4c36d816d13c60bf40b889b1107220ec027859102c61aa43da90ed05020a3c0a2c14513fd151e0b78095141605b44f182fd02e226c40b9897b107220ec046804f0b2215740b185470a7a0fec20083f5237e188450b85af0b4216ac0eb89f50b461aa43da90ed05160a0414789ed13fe04bc2c086448b47154c19c867f0b9a1b5a04ac08d012a168c3bd82b10e551dee0b9816d011a025408f898f009e05bc36f86db0c4229dc2d585ad14c6018401f8ab68b4705cc0b6808d012a047c4c7804f0aa605bc19c820d040e08545188a3b0c42168c2d685cf0dae1b643bcc60d0d2d1cae0b6808d012a047c4378871137e1cac140828f028a2922395c17302da023404a811f131e0b444df8163066229c4530414b8b7a1b5a04ac04f1216242418c817113961cac09786dd02e626840b68a571212242c046804f02c60cfc2ac8095154e052c555876589ae1ae204ac16d14ae2424485804f0aa60ce404a83031526173c0a1c6d70db204b63068fe6812b05c44e5872b025e12ac36e8095028604b40b989a1009e16440b1816f0abe0d143b285710c061dec87687790f6a2a3401e8ae100c216ac0eb84fb0d551dee0b989a1040e173c54947658dba164481e866115561e9c2d690ed041a2a32395c095028604b40b989a102e2272c02785910aba0d0c0b192510e562af433e85710d422a9c8158a7f0062007c566472b9212242c2a1c04f0633490c2e1409582e2272c484890b05020a3c04a8145874204ba0a1c17113962424485804f0aba0cfc2ac861502862aac35c814505020a3c04a91eb025d05160b989a1028a2a34106812d02e2272c0b183190a8614ec25590ad025e1c2c9288330863305cc4d08145151a05c44e590891535050e0b989a1028a2a3401e820d02e2272c0b68a57011a13ec395812f09560a3c7eb814306311cae30a817313420514546820d0eca2a9c36d812d02e2272c2ae834302c649448158a7f15360a2c5388330828b18540968173134205c44e5816d14ae0234027855d06861cac0eb86db09f61de41948211042a29fc553902b0b5e04bc54e84ab07f600fc84190210e0e051437d81088ef31cac0eb8173134205b452b804f0aa6157c3b28aa70b5e2a741fd803f0ef21b9404c806300ca019c5498a9f0ba20f9a3bcc1731342013c39581d70eca2a9c2d78a9d025a1c2409a47658db604b40b989a102e2272c0b68a571212242c046804f0b2215741a18163029604bc33e92510ae2) (q (ReplayFast.packedGroup 6 0x1ed250cc19f0e461e6250bc0bd1e012856231826101d9284e0f29034942307ac0db4a0f8386281a506ce21056e3c32505c19113fd28261bb9198940f0adc0da4a058176355a501c45b227928063a98de693ff09740c249fd857206d24fdc0bb1ac527e61bb8bce93ef0a640d449f39ce6065472c49f1817635ea4f7c0bb1afd27b610d834693d300044f449eb83ba3e724f4c09f1f3a02244f1c31302b9276e22d8368876b0ed42b049bf937e034a4ecc52322e52736111822900b9272e17481d2938b093417580d2938712c406980450055270614e867c937f0a6c258811c937b05bc0b9805893470b8412649a18536034a4cfc13901a526761da813900bd266e1b18cbe9333149c0ad499799b60f24669499399760adc65a498b8272035a4bdc21b016d25e6201836e92ef0adc0db4875862a1b5a0e7c1cf039a0d1a432c2b71f511cae256872a909f12c4017483b856e08c2228c1e708a120960f391968f2b116420b477b84ba46123bcc47306e11d9625986768e9f08fc8a14747817e11bc219c43308411cae25880d48de30ddc5a346a1847e46a234ec45b2201196615c8fa8833b09fc0ce465782d24952083c4a5020d19560b586a08b9305a42e4464382d6287a312c4f9200d18860b490968bc31b7484841cb87f2072a046c2f90119050e0b581428ba705a48d145c387e2493a2d5c2cd23c116a636e86f08b4f0b7c83745a382d241da0edc21503b5013e104804e8b43163c7f8455d85ba477a2a3c6db207d00c62558030855b1004156454389f648aa0d6c44906b906ae0d68341035514f6255921e8a6f162c8e544e58a424792271c4fb0f29135e150902a899b12cc92543a18a5e48921a1c31724790cbe18b815886530a8c8e8431d895e47a218cc4bb089a109215ac407016909ce2f6858483fb0cdc1a0826e83b7100404c909f0559075e272854d09c506be19b81d08293118c1b44147894e15cc32f412f842e07d204ac2090bd10236166827d0e91013e2df85e88077149436b4031851e197a00ec55302da05bc19c804f0b22023404a801d0246049401d80310a6a14dc28b89dd025e27a416986a90f621e4c0a386d70db216343bc414782de05cc0b689750b7a173415689e4825f05b40b7808d012a00740928123009e205440b84d7067e15641d0403b82da05bc0918125102a205c19f85590cfe0e8415a4031811a0074158816d02de02340188095003a048c0b88125134a12ac40a817312ea205c36e804f0b22154c19c812f0f32051c51882cf041a00ec29e84ed09d627a44ed85ab13ca179c2de84d70dad00ee3da859102da058c0b7854b0d5200ec4f4414782de05cc0b6897502c6051c2a583fb0802276c2d789e4828f05b40b78146825f00c40468095003a048c0b6817102de04944d2828f02e625d436e804f02c6050c518812f028f13b427589e90b62276a097c08d02de05b404a801d024a058c01886dd024605cc4ba8171134a0a3c0a18a310956205440b804f0b22154c19c812f13d2169c2d689e503b616f486386d682870b3c10690ec825f00c40468095003a048c0b6817102de04944d2828f095605cc4ba86dd009e16440b182d30d5243b43d98215041a1e1c4f28a3107f616bc4ed403b82de05cc0b6897507f610044ed85ab13c9007604a816d011a013c00e92430076048442b88590b85041e086842f20021be201dc16f009e00749218654803b00c4046809524ba0a3c25586dd009e05cc0b1816f020e146409089790286283410a8401007627bc00e812f09da13ac8e185b1140500760b78095011a041c090817312f2007492e403b812a0234083812124ba05240468095020e04840b7817312f2050c5068401042a00c492e828f0956051c0a0810b0dfa1b9401d809c829305bc0b9801d12f1051e0b9816f12f2100410a904482870254046810702421464018925d09561b7402781630286051c2a5903702e605bc4bc925d051e12ac08680211401051e04a808d020e04840b7817304e625e20a2c6fb0215050e0b784ed09d6470c2d58a02825f05242a590510135041e0b6812f144a05cc4c28031012a023402785530672041c1fd840124c6294452c86d90dae16842d58778820f49740b68173130a007c0b789d709de216442b828f09561b742c88163067e156450387b50a961334083412f812a05b40b789d709de216442b8173130a00c4046925d051e12ac36e804f0b22058c09781450ae2050c32c8a588287154c19c85ed028505160b68173130a058c2af8345028a296430192630a9640dc5528a4e828b0d0c0b183450802152c503801b035d04be04684cb0129041e3ca8765238500c604a808d009e16442ae834302e605b40b880310242048c4c288571376216452d8107025e19f48158a4f0ae2296481387970e8e29c2097c095011a00c4090816d0246216442b8542820f02540468031024205b4091885910ae013c5128319011a0254018812302e205b409089bb02e6261400f821114b6216442b804f0aba0d0c0b78679063a041c04e803d007e28c452885a90c85041e0b68173130a05c44dd801f05161bbc37d81fd149d00c604a808d009e05cc0b781470cae051409781d724ba25e4018810704e70ffc500410782e605bc4bc89eb003e0844139809a806305cc0b7897913d6007c145816d13ae0d0c2ae867d0ae2) (ReplayFast.packedGroup 6 0x407458a8b3f056e2162425c8491096002a42cc85710b2002a0e5c1cb02d60594025897f22c2093c08780c90196260c80f898103622614172813d130e14344c4498382ca05ac4c1897f02d225f40ba8b1515d2491c58041cb82d605943e087bf22c2072c4c4804d22f9072e0b2816b039642e44c2498782d605944c68395130e0d7c1a88aeb03ca2d3a0e5c04b006e05ac0b2897f22c20a540b181b11302407c4be80c9019604dc4c1898d202a05d44c883570395012e8b082ef2082263c0258ad582d605943e087bf22f926565ad81e515e5263e0b58165200a04f406480cb131e143c4c1898d132a2b547ef898495ab18742a2853f06560c9c34086a70f5e3fcc3b78245085e0adc00a8ad4a2c305a40b5816512da4584820c2ef00a241042ab813ca2c305ac0b2816912da26d485c89bb036226dc186913d843607d289cc175162a0adc59f511385ca0b02820c0512081440e8ba80d4a08b014c82250d1813e4342869c0290526426a868c30f02b2431e07b800aa07740ec33050c586a241d2815c40d205542fe0ba8ffca1770c3c57d509b85de0d1c10f909aa1730b947ef509b844200a221bc4372049422614a9088a0e30a5483850978f26079c7f450918606054280dc2912035423e921852509fa1372845c0d101aa142409e5089896241c2842c4fd0a4a158283fccd509aa34fa83ad07520ef134426a8f4aa0eb38842678e149ffb3ff46f584cf1bbd3ff626a8ffca0df41bc77784d51be541be26784d11bfd41a622e80eca0cb378c34d8de6a0a30dbc2484a21810e2884045504f881a180a825c50f02794116286813ca07f14c403e815aa07b043c07e502b845202d2812c60b08454056186821d068d401e2f685b70b660bc485d4ffb89fa12b429085609ff33fdc2c34ff5880e0dba7ddc00701a93ebe09c85109e3b16242c18227034d370618782709af7133c3414cc385220a5c3184cbb8c6203343174979895e14ac323856112f2122a5ebc299053a16225b9c8d311ae0d8c46d4b71849e417a5b5c2ed04992d5e46488990b2a23325a3c2b91785195e18086568e7b147c39e49c3895a270a32ac6df0ca9169e36d85a6809f0fcc0274b3585360932598c3cb23dd2cbe1a58f96965b0b8c1604871828221c2595c3c906cd2bbe577864096531ab47fc4b278bda160a58fc0bb1b351906320818296370cdc1604acb8c122b2a501d04f021904b65328017140a005c532812d1406377258bc4ad0c9d03960b2816901c92c4e11386009623055c0444b0f8c0e198c3174a77846229dc3424b0d88b64442532c4d114ca106257fc3c921f104b6208812c94771ab42d9438b8a561b42096c42915fe42741c584d31c2204b45728e0f147638321c5c38b1c112c2e19b90c495ff10a484e8a4895fb17b42c346418312161a214c01708522bf41308641222510a632084291d412bf63208a29802e28a257dc29304e12be618b86d895eb00bc01582250351190684e864095c3005c6eb464195c210a400b864095df176c2e246419bd2098422e864095cb00240038ad695c3427400b8a0495af163480a4acf8d2e2b3618582c094fb29f49214acb8d5a18d2561c25f1f5d2aae12f910a93df079c72349e989ba0072214c42913de2aac00a80170022036c15b8c5f179a397c3bd8fc71d3a27a46744aab93de2a2e00b8dde8b4712ac2d149efa13a27ba4f8cfbb1bcd27be00b89ef025a134c6f549ef8716378a2bdc1c10369134e267857a8853005c5148017000e0024214856f0c1a181c50289ef08563fec5454429802e28144f88aab002e2a2c15d84d3002e00541198fbb0832094421481271fea08c2555c017155527c600b838b0b1a27c255fc77108d115ee2bd9058825b0024003812c957b0ae46b64abb8442272a55cc09f175d2ade811865c956b14ac36b4a7984c229e2559c25d04c23bb2558c0bd1c692ab615c8e448717005c1c545c18cc617042c4822716312aae05d8d6e955302ec6d34aa78176368a552c0bb1b212a8e05d8cc6954302ec6b54a9f85722f5a52cc0bb19850e2e1c58a591bad2a7630386630c652a6e2238634951702ec6c14a3b885645821c5ca3b151629641ce838b099e37ac6f28009000e168400c8de894772a2c54d839d14760e2a54dca59152f1dec6ec4a5995160e7452c4a95889a1b82549c3dd06dd2a4615c8dfe951b0c441374a8b817a28de51b8a2894fb0c2c36c4a7b853a479a53ccd6b04ba37f253bc699046a18d253ac0bb017a36e2539c3150bae47f2538c0bb198929be00a8c5e94db09fc0a14a6b856e2842534c65f14cf412c1c24a379ce228dc6ef43b5875a0ed21edc3db07aa1582532c3570721298e19b81d294c3425427149e98dc20f7424189e894bb0f342e24a5b8d4e42548434a5989a20e2a52bc2b71f2929560fa85d894a70c340fa4a51856e4342527c25d1f5d29363278a4b862247f2524c0bb1ab527ae1e089eb199d289e05e8a26946f0adc51b8232948b02ec05e8dac948702ec6ac4a4188b6426251fc0bd1be528f605e8e14947713445024a31817a28c251cc72703dd28de12e8e5e946b146c34f4a33806241d40854a25817a2892514c0bd1451065e2158196946302ec6e04a29817635da513c0bb1b39289605d8d60944314c40ae4a1f8782434a50ec0bd1e39196e05d8d98847b08f432d4a1ba06e))))) (q (q (q (ReplayFast.packedGroup 6 0x388a023c4d1099e38ba022c0470fea012c023804502ce05ac0b28975102e2054036807700de002a03cc363070901be077830d240501b60b3804502ca011c0b58975004e273c02580a7014a027c40a8ac9102e018c2a48545065a0cac29c801b13a601b44f280c30ece01bc04a863701ee02044ee8079001603bc0c940f7902a205c0318295070a1d6c391819f03ce0f444ee8079001603bc13b8333060a03044eb81b113a101be14a857102c601bc30189e113ba16f4075c36307a102560b28167008a011c025816b12ea205440b809513ba01e400580ef052a2a3204ac0c30ece01140b3816513a6011c0b58975004e273c0258ac900c615242a2832d065614e400d80eb0f46197c4f380950eb61c8c0cf81e707a219240404095870a02541b1864b13c103ae3ab8385012a0d8c32689e0818705940b380450036011c0258ac902d625d40538027139e01b44f280a50a921514195879f0eaa030c4ee80950c6e19244f385790cbd030e0b38165102a205c0b5897500f2002c06289df018601be40a88170ae215e403740c38ede1d5438e816702ca205440b85490a8a14fc196832b03420e1c09680c3017a10b44ea823f16c9025604083850ae215e44f384b722f102061b189e101ea064a036c16702ca274c2a48545065a0cac2bb806d033e06840f385e90f2e1d6400b838680db15dc390871d0eb21e441c2804f1b3e0d844ee85bd22d1012e02380450a920cb40b3816b02ca006c025808112ea2b24013902b139e27942bb806d13ba0ad48dd822113a6274404a871d0f22367c2f581eb038e2b4204ac32d0656067c0d081e503822b42036c57702d605940b389750a921514188806d009e367c4e985bd043607ea036c311052a1e5c3ac838506c6278407a864d04ed012e023804b00da0c3c078853102c101b60258047008a059c0b5816512ea205c5648815004e02b405589cf00da15c42bb857913ca01be4f38603096e172c322406d82ce01140b2804702d625d401389cf01562b2402583c1003601b452989d303ca079c037825515d501be196832b00de1c74821406f95ee2bc40b38165078215243c8809513ca17b489b899480db059c0b289cf0a921514196832b033e1c6c390871d0e4e1d643c8838506c207fc0b38165139e0f04196831f02d616f46cf89e50ba2274c03781ee80970dbc07b806d02ce05940228047009627744f080f501d5058e2b8857913ce192c8f340eb82ca05a412783cb01d62b8a07bc44d06da01140b3816501022b244ee836300db2bb40b5816500da07945a94081808e012e18780f102b1011e022816902ce05944d2830f00960564022804b02ce05a40b289a5061e1f940b5896b0fce03dc0058081134e08840238860810305a40b380450fca1f9c0b289a501ee012c005816b12d600bc112901f135206c44d58f930aa2149c29880b5136226bc02483891359012e0b38169008a1f940b5896b02ca26943f38075218e059c0b4804502ca2694187815d02ce05a40b2853313490116025830f008a03dc3f5404580960c3c022808105d6058c14883470f7602940af854d02791eee3fe804b05d605a40b590b9061e058c148834710a6426c42340818ffa0114845885d109620343fe804b061e05a40b582e504de1fc43dd87b9108e02047d947f1901a1ff43f8804a90bb20343fe804500960c3c0b4816b10ba0cf41728a53108e218605a855102bd21763fe80452115214e10c802890971ff4149802e8fe301ec03a81690f83072c3e087f10015211e4b8896f036225ca406c7fd008a012c187816305de426c1a081d0900f067c401c7230f4d1ff602587f5861e03923f5c53302b90116025830f008a039614a80f104dd0116025830f02d205ac022809f00661eec01487b9001603dc0ae853120323e72022c04b061e05a40728051008a02ac02990b902b2057c07b85270a62072c3fa90d10fde294c3f547f582d2200c4068389100d1fc63f787eb83621fca3e0c7f103621fd20e5c7fb0ffa002a072c04b061e05a40b1816b21a600a44b7901f12e206c485c8972818f0c344f640c184420742025c0e5018e012c0b280c110961f04177822100a20742025c0c7009605a40b5816512da26d402880a506a9031e072816902ca072c06487e90fd6031a0e5c0e5009605a40b581650396027c56a896c8397039402588530182032c3e080a70396211a3e0c16b02ca1efc3e0800a908f05941af884710ba21a41a8885f10c2002a434c86910ce002a42ec85b10ba002a429c0e502ca05a485c89bb036226dc4dc87eb0fd23ecc80c913913650396025816902c605ac0b2800100660394429896d014a01dc4db81b113760b9480d910290a70a540878a8c908f2b6c0e08b4281cb012c019816902d60594072896d12fe0bbc4c740e5809600cc05280e506ab0bbc0e840e58096029c019816902ca26d407281cb8a1a0ee4065835c81cb05940b489b5009600cc1278a2d01ca043c569839f06b62c1a025c165049e458402581cb004e043c06480cb06aa01144238a2b145e214c1af8a2d06a22b6c0098b4290a7102c822833d0169211e0b2884702f605dc511484781ca2c021aac04b22c2072c01380c9019603040b2884b13020d24434884710ba214c0ba8355168526060b2804b22c2072c060884b004e032408782950016214442281fd02ea) (ReplayFast.packedGroup 6 0xa7407a86150072155427383370402088410f87e70b0e19ec384894f12ce1b7c20086e3101b191c4ac4709a10e1c2438586e50f66150c33f86810586221448688ff0802008c04e47e78fc6421c38587b30a8619fc34082c30f991a2667780171a4103663af850d01ea12ec30a82e90aaa153406c8591076a3fdc0e883370d110366286875f107a210436d839710620ba42b5862f053a03d430a84e703aa272c02a8337042e087c3de881d103205ac20086e3106a203406c82710fce2082406c5550c8e19ea3afc2230b5e272a07ac0f50ebe143427f88388ebf0ba41cb86150072139c0a5813910c220c441585910ebe209a07ac2e9072e185401c84e7025603d44b1894f09fe24dc0a588610b2224943afc4a106a21e84217876f0ebd052e2b3880d03a903d609580390a9a169c84385910e1207544e586e510c20cdc1108217044613fc3ed88c712ba40b4031806502be21ba01cc2e90a9a139c2b380371fee075406081d10b220cdc10083410446093430a86b50b66143427f8689007225744b187db05be100435587b105821e4c5a6814b0bcd00e617480371fee03040ea859103a20cdc10b82230682093430a86b50ace16cc28684ff0d120e5c00380d30ad6472401c8547112e253c46680f511f61f9e0bf87e68dc7145420984990dc61e023f3c56b000e47242b382c1169a41ba07ac8cd0fc6000c0fe80f501e2256404388790826019466a403982460b0401c87cc8d1320e44208819107a21a434487b10f26414c41343978ace1414283884b0fce00dc1cb81d505d220362d9822303a11f9e3f38447101923b600d810a8fcf142428285910fce217643081d4901b033427e885d0a12141c28285670006001c40685b905d23fbc749833504f60a7414888ed12d6245c4058813210e1c2c3d984e30cfe1a044b7c2c3039525ae4b08969210e1c2c3d984e30cfe1a04161890e922f139c2b585670956245c44b896b12db0b0434b496b92c60b0c4888ffd20de0b440c79062922f153427382df210e418c383870b0df61ecc08484e301b619fc161815d122e23d406e886e922f19fc3408ffd20de063c44248ed89ce20e442087e5103220fc43488ed0f5e1aa416982c1104523b625586fb021a009441348698cfe1a041618822901b1424282880d10c3000c02d8abb00bd21762b5859a9097155c2a6831e872f0e5c284881b0a0a228c01f87c50fce13f445585670a0e16e4001805f073e0e2476788a5237622640f28d1f00fa21240908e188fcf14241cb850709fa1414451800300be155c2a6831f074622c42c988ad115644541ce8389114a3ed42e68c96872f000c284850500be13f428384270aae15342738447063e10e40668397038e070c62f8c5b18ce065c62143978ace16e4001805f046a0e5c41587e7108f070441dc39f1d050e5e2b385b90006017c11a82db072e2034021893103823a6c26884cf14c204c2406c2350fcf321441d8c4e872f0b6c0b3893712c6204c0218adf192a328c3f38397098e105c7ea849f0efd1ff60e08ffc8fe321042cc882a8fcf321441d813286130c248094791800e48741b884af096211cc23888af11421fbc0c9889d0f2200bc0158225023306a414c81188f772ebc0078d808f2306ac43e8579004a1e165f08c2104be2fca3b3c28d0aea197a3adc21501351d6600280031fb11d5605d903c8e4f307c5e7823f17e51c8e201835a8e4310844ec842480c30d34030464b895a122a187c53100fa101c81f815f06660cd419b830f016e192c82f471d802e1c6e89b8e9a8deb38ec15c8e048c97101c05b80b50c96101c1f1464b821e02ec325813901a2034c223824c8d6f23ac476800a8c97043c239832d1fea00aa1acc37706b119161e591fa8b97245448b856e8ac30b84195401d803a25e2063c01d018d0c7e00e831e814b0074052455f803a42122acc01d1ff5151600e901a876b00741da43db803a0f6a0e7c01d039d14fe00e91f489b700748984347803a136a19fc01d20610ce600e8784865b00742b0432b803a0d1a162c4cf072105ce02a924882e30d242d0416f8f9605fc3e3401d803a05c4196416d817a10a200ec55f0ab200741dc83b70656151429f82c480c318447f3401d8656172c0308add16c205cc0b6816f067e0ce400e8b2305820adc86691bc803b172c5b0833f06722c8c16082b7003a12ec1c88043024d172e00b801515b201860b9816f00c1154e0e08a068a93079444c4545800626f229fc005137905c605e817082fb06440be4539879a43e2030c32b00c105c60b78171087a034a220c4ab086f0a3c32e83d1a4121e921c2c3851532037c523438581c2037452f434583d6171a196c553067e156419c838486570cb41a2833f03a2074c0b9816f00b6000c00282c5858a16342b782c50aa6156430884dd06550e1e0d38586858b154c2ac84e105890e1616089e8858b007419f833905890cae19f833906550cb60dc8395036a0a9c887801c86570b0400e431f888211142b042b58a52123a13bc4b32191091625d90a883f719ec8f384b30841067e35b920f086e1aea0b1c4b1096a10820adc225017103de68183c919f503be15e80c385723762052c4ad0a0e158204ac30f01fe056a040c0ff02b901de32786d480df1a3c1a1406d84fa08b4122404b894e008c2bc86f50135011e0238f6b09aa)) (q (ReplayFast.packedGroup 6 0x135465946b58ad6001c21185670b720d7c35a88b112ea25aa35ac5670b7215ac003842306be1ad44b58869108e1ff449846b58ad6001c211835f0d6a22aa357c0f500720e5c273856b000e159c35782eb0a1a140c09c80c9049a16e4211833504f60a7414c82c10d2e1d7c45888ab0fde229c44f88af10fa41bc7fe8681094a0b4c30b819123ad1d7e2b3856b0d2e001c211835f0fce25ac4ba875f10d21ebc42386fb125624c4400888920de3ff4252818f021925d649b8963108e07247fe496b922e25e44b5893712c60e7483a496b8b3225aa3f3c35f1202260c3f38847195d1d7e167875f10d2211c354896b8d0224c2434c1c90b323ff4498475f859e245c4ba869b12f11abe07a8039072e155c2b580070006159c069829b049a0cf417086af0d2e13fc02f85b90ebe22c44a78937122221a42cb89670c02173c0d888cc8ebf000c01c8567072e001c069829b049a0b842b580f50d5e1a5c27f805f0ebe0b2c19e83330aae1534273896b0f661c2c843813101b2261402189010fa2047c05c897f10bd26162ab854d113e1f1408f80b9109225fe087815c92d7159c01c80f5072e001c069829b049a0b842b586af0d2e13fc2dc867f0ebe0cf42ab855509c6150c4bf88a3114e164c30b88ad115e25ac300497f8aae15542cc8595125624cc30b8601126a25ae35f86788d5f1d7c3578397000e034c14d824d05c20b2c19e833301ea00e4273896b20120ec41af83af12c622ac48486db130a1f6c01e90ad122e1c2c4bc87b312fd25ae3af81670d5e0e5c00380d30536093417082cb067a0ccc07a80390aaa1534273856b000625ac8e484ff12c622ac4a489090db6261c01b83b500b2420c386898910de047c37a885d20ca1404215869b1c3126262a684e702ba057c03e80f3127a25442e1891e930f1b6c2a684e7130a1f6c01e820d215a1c2c3d98975130e047c437815d021e03c40d388f511220be413f8fd6930f311c2158c4a930b059c2ab854d09ce02e4087802704de057444888f510de082c17c827f12e7047c311496b872e001c069829b049a0b8407a80390006017c4b589731306071c4c0c98112f1260e4888599120126060e182b918b125fe34d897492f3070c63549758d4e0ae4644497392d600e407a800300be0e5c45188b1114e25c44b98351114125ce64c869b193925c61d188a292d7159c01c80f50b720e5c00380d305360934170896b1146229c44f88a106a23d5415c8f0492d7159c01c80f50b72000c02f83970ebe001c069829b049a0b8419e83330aaa25ac4808905008632bc64a8c8518ea1f9c21586791946478c1378c3f04ba23924b5c5570a9a245c01e80430fa202e4425810f023e057442f491799660ae4642475f8d5e0e5c00380d30536093417080f50072000c2b3881b107220c441184ff2012017c2dc882b0fe221a43af884a90d3402426c8847195e32542158ca2909710bc6f1475f9056211c65982bb19091c1e032881c8d5f0e5c00380d30536093417082cb067a0ccc07a80390aae1534273856b0006159c25d84230a221a5c3838591133a0ebc7fe90750d5e206c42088311046212c36d8681024a1aa440a87b502ba043c07881a70172208440c87bd05f229b2357c56b072e001c25d84230ace0a6c12682e101ea1a5c2aa80030a9a41bc7fe80390b6a26742c8833d06661d7c406889f10961abc4e085ed0dad212e384842b0382312a406c1230ede10ac37a475f929e24143be868114c11c1e003839701a60a6c12682e10976159c2b580f50d2e0cf419980390a9a1c1c3af880d114e253c48281230d022172406c555053619e42b3824d05c215ac07a84bb0d2e0e5c00384231096244409186f508262032425c555053619e42b3824d05c215ac07a84bb0d2e0e5c0038423067a0ccc01c854d0006212c44f8869024221640ae810f034e22140bb8ffc90d3217483285010c8e1a6c48384131c65212e2b580070976108c091876f0d021bd46f5842b1c420ec40098c548ebf001c25d85670ad61a5c21180d31036210441888230d022174092881502ba043c07981a7106a20642098eef1d46063c60c4707800e0e5c069829b049a03d43af8707107e210430b88308e0f0e5c07a82e10fce159c2b584bb0d2e001c21182cb067a0ccc01c85570a9a059c091877d0e0e1c2c3cf884b116225a44a786dd09461b5431b86f5082625648ec88fb05060be4198865f041e15c4302896690bb39340e18dea90971a047268deb0386229c30b88ae8fcf2444487861712091d7e003839701a60a6c12682e101ea0cf419980390a9a1d7a3b7c1231caa0ae4706475f800e12ec2b3856b0d2e108c0698ffd20de1c24357881b1082208c34081c31f1d1abe00380030242048c42c815d021e03cc07881a70d5d1c2671b84cf1ca91abe488890f120a241c472888508260a0c0c890388a03070c72440f5872e001c176850f01ea268412640f58ad60e5c00385010846142c1af86af09ce00e428786150c5203d435ad075002e3ff2217c1c10386313a07ac8ab12c22524498883905b6128c02190830e0e1dbc2178351123d036601e803f114500e606c80390a16143c35a885c81b30ba41cb80071fde0d0414d899f03a100e6174839701ea12ec01c8faf029500e617485550a9a00e44e583b503a100e606c81670ebe0e5c174856b0c5e) (q (ReplayFast.packedGroup 6 0x25342ac850512c224d428884e30cfe16b634082c7121d14463d8876124a50e5e16b84e70f160e5c3d984a70956128c38587ff12360a7c28281a7122a009c09a87ce856705e401c84e7103e0acc0c688410a2215c42c0883f104e14fe25383968a2305e41598039044e001c262c1a9053e03421cbc2890f16186481d42b38072207c0bc85550a9a15ac0038567031a210415985b30b6a14148e484ff076a087c31a88311072074430e82e30d2e208c3848681056e3cd2159c039103e063442082d9107a05e427387fd0a0a13f441582b310720fe4199833d067606a41ad8571098a1e3c3d586a90d561a0411f8823130a0b8c1cb44c58bc61e242de81f710390ace01c881f031a210416c883d02f2139c00380d101ae111c14f84fd10720acc16388230d023cbc11f8f8e856720ac1fc88410ad6000c2b3867f0d2e1aa418587b10a7e0cac02f881b0432070440e909718e905e601c800702f2141c06b42b185e216b40f1c22303a50636283884a82f300e426281790562238c40f888105be059c0c5818d03220acc163803911c61b6c273867f0d520c2c3d887b50f2643b40f188b303ee16f42e785e511bd0ace19b8510856305e442584fd0a0a159c26282b1031606340c88175091e16e4458881b114622ac0b3830b0566144619e82c085670b642ab830b05661abc45685cd0a211abe2de82d907f23f4c0f188990bae14461c488a4856718040fb88ad11320fe40f390a485630ac41598397091f0b8c56643978006159c2dc805f19090ace01b81c1091e21f20bcc84b09fa131401c856b0ace1a5c0bc8881112e2064442889102461a0470882b1847e0e5a0bcc18d031613f401c84e702f2238c40f88d105be144415785670ad61a5c15882b30db6144441c86810d522d9c8b145118db6059c3a287ab1faa138c15e8130856721044b1816702461df45908fe485630ac41598e10875f0ebc1af44c9842e07da1cbc89710320e5c2d382b7006e0704442887d035f0b8c0d782c0898b00e426284c90ffa14442238ec28a230adc27e84c9088e10e477584d11072258c2bd85a6899313244328ebe899300e400385670e0616e426480d70aae153418f84391d6e065c75d44c9837200e415b823f0992234401b848e898b00e42b58567098a1444357870302960b8c42584fd0d2e37fc6f682b910bb08fc468484b80721ff600380d68e0700e435ac0070a8d1abe01c85670d5e070444d88b1047e187475f88a70a0a16e2357c039000e159c63a85b90a8f141406b45119bee00dc2aa854d00060ed402f81b91bda132601c84e7047e238c40f82df21061c2c3d989fd09c5131601c800701ae111c6fd448f85c6052a01cc5670d5e14444348038872f225c2a3881881eb225c2ca889280730e5c26482bd0a2213fc07a839709921a0435a8839007213143578615091e16442a3448f806e123a264c51109fe13141638039000e15ac8e484c8891f071c4254397898a00e4003851109fe0b1c2b591c9072e123c264c7fd1211123e0e082b71cf50e5e0e08dea81eb03d41cb894f0a2213fc4b180070d6a0b1c2b591c91222210409186f5082625642628039007a1f8c01b86af0c5e155c2aa854d0c8e476436a8343091e0cdc07d810f017100e600386b50a2213fc16384c50ad6472407a83970d5e18bc2aa854d09ce00e4420894f1222258c16d812302661bd442e87030992104c38789590c8e123c36a834301b60bdc0a78878807300e400386b50a2213fc16384c50ad647242aa854d104620e4340885d13020ed47fe82b703863cba42ec511098a15542a6885d076a315201cc983131a001c35a851109fe0b1c262856b239203d41cb86af0c5e0a7430a80390496169c2c88595131e24240e18ffc931f000c340895d10de047c4b5805904520cac18a81b1118d26364c180030a2213fc262856b01ea0e5c357862f053a18542ab854d0496169c2c88595131e1a044c6895c931f000c163856b01ea0e5c357862f053a155c2a6890d131b48441a18317161e0cac36b9205045217340454983898a0b74357861509ce296a262c51109fe1ad4357861501ea00e445889830989261e84a854293071444357856710d32d341708acc898b1314163889e898b22ac40d86810a8613143d9451181ea00e41cb856706be16e428888691146227c4c389829313262479782bd1c11262615c82b71c99261e1d18985056e0e7c70c4985873e3c124c1c03901ea21a445886b510360b7c288889f0006017c357861509ce260433f8a5a9303260464682b718a9260615e82b9188921a62888567007203d42dc80030d6a017c1cb835f10d2210449b89110086245c4bfc1c312f30e7462d496b885e310a48bc975109521a62888567007203d42dc80030d6a017c4b5890112f225fc48b88690572070473a497f92f214444b586b5000600e402f81c7130224024bcc51112d6240435a882b09ce03d43578615000600e402f85670b720b7433f85430f661c2c4bc81c7210525e6425811f10be48444ba80d90fa201ec0d888ba92eb0adc642496b8ace00e407a85b900061ad402f839706be1664423875e90d3245c0e08eae8a23144416347e78b32151a288c0f5072e1ad434a85108ebf325400b8c628d6b03d41cb803905d614342818139159a159c2dc835f0ad61a5c35a8909113e24044c1884b108e) (ReplayFast.packedGroup 6 0x15ac0038432901b044c19647af80720dc423983da8f3b11bc0ae478b89a2247a3c4c68d0b651df614880d48edf00e43afc37106de14a43a2c3d306590ece1d9835e8e13001c381c0fd02060a54376c31104e11abe00380fd22da040a2f2cd8100060224009800f157231022a6c56b000e108429084228a8f15ac003847706da148c2124541802e36d2287c13f1b4e15ac0038527084a35ac7f58dc887f70fec27b80990d521eac376450981964032282c007000624240908858891f10242c14447800e046c0694445847211145e48bcb06ee0aca222c239032a396c1c082b3924615d44904239912622542b98886827300ac40887ff0fda15e45e780230f7104d64a083631245025604a815e8073000c2b381350072141428385090272123c02f85b9056608e449b88b10086318c28789788567159c01c85070a0a04e424785b90006142402f81351056206c3f88c63088a20ea11cc2390ace00e428385050272123c2dc81350aae1534159831f002a3a0a159c139091e00e428281c712e108e601c85050272123c001850900be04d411c844718cd08e609a8003007214142848139091e017c2b385070b72318c2878979247e06f462c8c57054e0acc11c8fd704b208ca287c445007104e601c8439027104ee1a183170902057209cc5670072141c27e81350ad61a5c09c82e3121100e601c80070a1e00e4003813b01ad065e73a839d1cd904ee2b58135000e159c286850306be108c0cb8e7f1cda1c0c09d8c5b1bb6052c15b84d10b7224c4557883a832f15042b580070a06108c2b3850d007218d409a87030276052c2dc8e9b1d5a065c6f145418ad6001c28184230a1a00e431a82b3026a0e7449b89311256187474f84d11bcd0ace2f28135007215ac00385670566150428188dd084604ec5678ffc8a8300e415987fc85c703bc73d82b71bd50ace09a80390ad6159c27e8509056623442a08697056e0ae46f542b38072141447185670566123c2dc42b38072142440f850511aa04d4001818d1136017c2cc804318c5063600181d505c60aca09cc56b0ace1a5c7fe4135807215ac0018567026a164409c8547031a070c44d81d50d5e13f4282850911aa016c11081d305c6234434b82b705720e742228e208d5f04d42c885470072070c44d870303a906362a381350b2200e42858507031a23541af81d5113607244bf45478072001c2a386af0e0604d42c886af031a15ac001856709fa142402f805b0442074c1718697002e111c27e8139047e11147ae84c51c391c0e01c800713151abe09a859103aa070c91f81390bca22c42c988ad047608fc01c84e709ae0e7435784fd0a1222ac40d83892106229438587b30a8619fc15c889f06161ad62e691fc8d5f15ac1af86351931179601c80070bc904e601c800702721796283850f8a1e035a2a3c50d0a8d1506468881f11c615ac2b388dd0d2e048c3408e1089af16440e483a3247d131626a8178831b000c287805f00b60bc40c64179857a242209cc1350072001c0bc80d7027204ec286814b06be44cc0e188a282f305e427e8505026a155c2a68447063e10e4262869b126e258c1ce84cf1e0113167848f23073a133c4984179826a155c2a6831f02f10ebe00b8f008567016c0c6c22103a505e60e180171d6e3c347da801902b73c1c35f8f0a826b159c09a850d0a1e056c2d985b9044604e41aa415b826a1434281856b0a12001c211835f0072143c31a8179027207540ad823f1f1232bc72481c109a222aa0bcc1350a1a14241af80390272075444d81c10ebd04d601c800701ae05e4159818d007204d447182df09ce13f41d7848f11360704841870b0f66138c33f82c6875f2374471856b0ace234434b81230d0239320bcc18d02f200e42b58567075e14142d985b9044e123c2628631054216040d444c5807204d4159818d0ace0ebc28281790b7206e427e88dd11c606242b588d10d2e048c340876f21c238421d7c2b3031a00e409a88e302f215542b585670c6a0ebc46c86af043e17940e8854106660cec0d484c50b66235426b85ed11c2234c0fb861706a222cc76981e71ead131601c856b000e472427f84c48bcb00e446c856b0c6a238c2aa854d0ace00dc1da85b309ae1792357c039026a23642b582b3031a18d447181790aaa159c2da889b09ae07042f2c8e10c2e169a2a0c21f0a230b8c0e844c591ba15ac2b388d10d2e203483a4135800e00e4068818d007215ac54d8135031a05e401c85570a9a13143fe8505063e14440ad823f1ea232bc0e0839f247d144614f800300be016c10f84cb804e069a262c039000e159c2a385b282b732140e08985247d04d6159818d02f2089c0ad84c5053e069c0d48925004e15c42c087e312d20ffc25382890fc60b5c27384cb0cc21e747ea9083026a42b401b8937116216bc0ea44cb8dba1f8c16b84e7000608fc30d894f0a0a13f449b805b12c600fc8108439098e3202262c039072f001c068415b82f2089c01c800702b615c4262415b82f2089c01c8007098a1b6c0bc8227056600e42c08397124614442a087af0f621ecc37d876102b61ad449a415b8e160b5c0b3855709ce0fdc3c3815b02661e84265894d09fa25820adc037007e1f840ad801b004e20442d6c2870219150681784e3129a19fc27e85ad12c11446159855709ce150424d84a112ae)))) (q (q (ReplayFast.packedGroup 6 0x220415187ed052e220c02b80390ad6001c196891b133a277c1b680ff111e26444eb8525084a21a412f89e19b3611646ce49df93b200e44eec52b0659267615089d91236191c4458039065a15ac003836d111e1b042928887112210944ce49d9800e0a7413b49d79b4e360411f8dd493ab101c4d7c7c3135b008444348019112224c3e180030ace017443e85b70082165c5c046e7937a1f2c47388f7042212a42bb8bcf02ea22748f890468ce3098412e8be88ccf199c5d44247848e1e14333cb9d03222e7a123c06d048e35bc321c19b1b19091e0c789ac80af015c4bc86670ce219cc150829d052e0a8c13d83350dce246c20384050c86091c4de88d311be2004467491b80720cfa123c3350ce6199c2a882470ede1b62400c5770f09091e3388979066a09ec1518297053a0a84339866700ae1b9c2038643137a157c201835b0d5608ec12346ab97aa2f144c6825f11cd190e02b8403080e0fb415186ab1001091e33383350aa21b642de805722f6100c1ad8405080e25e43388615052e09ec12386670ce6127c254891b123a10fc8614247937a043437c86fd1ffe1e4c123864311ce367c47b4643937a1e144d481910f9e22e456382ff0c851b9e01c88830fda22040b4833f0a5e45ec36c840707a61014201887f0f86221c449835b05fe081c2548021131a1b7c3c289ab04761b9a4d6c19504be3aa2036c9f3031e066c75e4057800e0a74151833b068226b403687b9100a0fd43558801135e1fbc0e8805701a126c601187fe935f0a8c03689ad0f720a843f6829d0fee0a5c3fc89790cce19c40ba836f0ffe008c4d789b08d570a8c15087ed053a1fdc14b87f90c2a001c355862701a91aae3dc821102d609ec19d834110261b6c16c84f713a61fbc0e981d10b2200dc35587b10f6a1b94876809905fe018c80b87f293a70e540018567037205d4020859900ba16e463149d191d6235c116890280db06b403649ab97da0ddc5f749a983222f6c1bb8bdc931b2f2c4fc8bc88abf26a45e3406d82d226b44bc86670ce219cc30a800705420a7414b82a304f60cec1a0833501aa189c4c6806d137a157c47388d3124a1f3c36d8211135626d616088fe935726ac120455f937a00e400380d101aa0dbc2b58567095226dc160813d006e157c34b89b50f9a240c1fa9080936b26d415b89a703222ef2036c8831102221c44b87c309520b64010810d0df23ffc03689cf858222124c6c00701aa10fc1b7861500720fb42a8848b01fe26340e982c101021374847898b070a26ec4de888b110e0d8c44749bd803e00943e749bb976213145cd498d86de26344de88d316e626ea4dec36f137a239c450891d0f9e05d4070801f173926f62548025021a1be47ff89bb131e05d416a8246937700945e58bdd032218824c6c36f131926b64bc86670ce219cc00382a1053a0a5c151833b06820cd406a80d1087e1124313836f137626f42a8840d081626b24c6c881110e26444c68984935b0dbc2b385b303a626b42b5856712da270601c84dc937b15ac2b380b900a20b044d6855f0d2d26ee3fc87f70fda001c001836f0ffe26dc4dcc22d0582072a4dbc9b1136626a248dc4a50952246a4d6c2c3135a233c44088d111a600944d389a9136a064412f8c20936b0ae45f549ad935a220c4438885045a26cc5f68bef06ee2fca4d9d1ff06fe0e0477f49b1978e39bc1bf8e72935b26b444f88e511fe05d40128bc7135f2f5412f8bc4935b26b44ca8025045a22840ba89f2935b269c0ba889d135708b44d4cbd903222fca4d3ca9f178d26962a3832c9343047c6ad499f90fe05d444c499d86c6011a4cac883004a239a4c8c88301c2223a4c7c8a506c622a24c6c98f06c6222c4c688a4931f223c454898d804a05d45ce43858922262c4c283849317262c47880dd10d5262e06f80e110a926166d58dbb07022e921c2c491070a221c48e88691aea063c5d24983904e20d41b1882c92f30a84151802e92e3220c41890bf11e921a66c48d9508b2362a425c7ed02fe1fca418c89d00a22082384c52d01f61242376c2930dd9186e113803909620a7c19685f30351179630d82890cb909566c0801704aa36d2287c50f0aa200e42a7833e8a1f15ac003854d0a560db438485e50a4e055c21281930a1e097447888f5106238b42688f689063097422d8f9f1c71143e2a685e502ae14ac28745e58a561534001808f0d5e1794001854d011e022410d870904ba08cc15b82b9062a07dc3628e568e1315340018e790a660224009800f1916027c5fc454d8a5615342b5800706da34cc0f28709117a0f347bd86c50a4a3e0421288c7099e3da2384c54d06da34cc78c81f90e12064c6df825d1062149c42a81411c5920c62b58007084a23d47b484cf0d8a3e022a6c56b000e20c40ee852b0e12153443483cb107624e4212884b08b6229e2a08d8090d333cc00b8d248a9b20c40ee856b000e15341e589391076109449e884b09a2116c6b587098a661c22425cf25036e0adc71c483b87962da22a6cd1519e620ec69e854d0876354c4328cdc9077345441d85270e12064c663825d08b623c241dc83b127a25441b1891e9077134466e48318ad6001c41881e503ce353c29986c50a5614943848d55084a331c69e84cf246d20c62b58007117a0f2c1e48d4f0d8a14ac2928d55084a231c2678d3c8867) (ReplayFast.packedGroup 6 0x182c21f90109537059c27d918b09c52a6625083512005299e179904494c315cc533814694bf0a2433049f9842a15cc7e949f381e605724f6c6690659276615c8f40936b0cf419986d70d6618024d8c66f065910be2178c43038e378a4c8c065040e026a4bcc0dd0502042a2f2c4a30bc90fd60b283f500ce25ba4b8c4130a2a1a7a4b7c51f20d5189608f851d0c49246e15184b7023920c62eb81f882e7102c0b9475b80660dcc177805a8e3f12dc151867887f30fe42f340eb8a3603aa373c16909561e1a35cc64722591a1628e80e3246119d6200875a8ce319b474781c718b919b60e181c1193d19ae06f810a850f0ffc143919c8b770e542cc83510b760d7c64a42c38462106430e8684852f1a040da4057802200545ba401d803a14bc02b41a1847e236a02bc29d052e015c46782a30ff2007448d8039000e0a8413d833b068200bc13b832d07da101c20285870dcd015e00e891b00ae00e4150829d052e0a8c4ec832d07da101c202840313e600bc2c3835b02de06843e488df058615dc46942c384222f844f6817f116506862af8039000e264412e80d50cce112c24080fe82df26f44b7412b8ce2157a00ec91b0072001c14b82a3133a0b0c095801d12f2157c0b7832d0cda12bc33880ff0ccd05be161812b123625e42af801d00ae0a7414b82a31362199c1b7825d13222f743fb8b7301ba14b4428401d8586015c150829d052e0a8c46789b505460a84017829711d60a74467812b0586246c02b8039000e0a8c393819101aa0dbc4738bcb131a0d8c1ad843d003a23c2095c2c3133a246c01c800705420a7414b82a304f60d042b886750cd60cb40b789b10d7200bc05c83e50ff2233c47384a901a2043409586fd10621c7c0ba820b03410f964b883e5175d26e6109820b11591ae6161805705420a7414b82a30d72233c4dac02f13211ae60b7899d007219d4196866b05860a8414b82a3068200bc35c47c1800e000c3e049b1800e03ec29680fe8d73001c05b8bd90ce22e7c0ab80fa82df267401c8675065a19ac161891b00ae000c150829d052e0a8c014816f17b2264446789f90ce2405c5888b9e82df267401c8675065a1ae40b749718ce209945fc416f92360a5c80b816f052e246c80b884b05460a8428980290ae20b0c02b829d04f60cec1a083f512e2233c45a8069172e2e2411f8b8c92e308444fc817f117212a408690470dfa00dc38f81d1133e0682425c8eb02fe22f2289c84b0ff10b0e4ce891b00720a8c4ec832d0586144c4b7c9b10f711ae600185330111144e4ce803913b20cb416189bd12350b0e1a0899d003602dc52f891b000e000c14b82a304f60cec19a89b505861fe440283f30a66023c3f481f702ca16f428986c512dd144e109822d05f20b3403685711fa50b0e1a0899d003602dc4da80b914be14cc295891b04261b7c2a7851300c600dc02b80390ad6001c00182a1052e09ec19d8341066a023c0fb85bd0d8a149436586b90586109433b85711372298447588f110aa23d44b883f3093e41ca530c1690dbe001c001865710c621641f982f91fa526e616682d9122126d652f891b05420a5c151833b066a298403689b9004a265411689b49373001c001833b066a26e43fc4a618682267400d80b70546298454c880e94c319ac1a0899d003602dc52f891b00ae0a5c1518a611533000c1a083350a66023c536c5cf03ed29862b5800711ee14ac1b680ff12a603844eb8525084a21a40c78b3a94bf246c14e82a314bd27968338152933b246c14e82a3133a279452fc7f7004a234a4cec2a3054200bc2ad891b00ae00e414e899d11ae0dbc4698a5f081a102c46f858706b623542bb8c0118120d445b9838911b2463c46e4a5f85460a74150802f133a234c14b88cf07da246c1a083350f9227e4108901703ee018c2de809b0de61e5c6cf85cf11bd27e63e488d7000622cc045817f00d22e2a4f6c341066a405c0fb80630b7a46aa4f2c9e505460a5c150891b13da156c02b833b066a291c33b806d045a27e2523c5f30b0d27e6523802513f223fa523c0070006072c4fcc6bf0585279615182970542246c4f68341066a07dc4f289f9144628b451787f30ffe16fc011880f081a1ee2517c025137a22e420685bf124128b64028025123128ae6708fa91a09288e779819b1cc927e619a855113f127b64ca87f893cb212c0bf8025117126762a8891b00ae001c14b82a306820cd44f280ff133a07dc4e789ed13f319ac36c49ed9322157c333825d134f079c45a499d800e0a8c14b89e501fe015c4c8855b12360cec19a899d0cee1c9c2af86670d7e064412e82c3134e23924cec55b00ae19ac4ce49e58ab6154402b83350c8e27924f4c8f723121f2a4efc5670be617624c8cbd917ce08fc5e2491b80ae0cd44f489910cee246c2a889de939f2f4c4f68bf69323273c14e82a11102015c14b82a3095e00bc4c849f38ab610142c3867693d30a84151802f139e0a74150888100ae0a5c15189e893db08fc61149e98c8e26424f3c7c30052222c3f68883000e000c07d8845011203740338b8493231fb400380ff13222e745d0823f1759273e15082a3053a220414b833b066a246c4f3866b0fda2754441836f110e00843e1840b06b626cc11689ce93cf246c2a889d900ae0cd44f2c67713bf1b644cec5f317fd246e4ec829d0542)) (q (ReplayFast.packedGroup 6 0xd1c88c4a7d860e2d2416049e7856e35aa4e9c0cb01f926c61a882f68a7714ec918499d89360d8c1f88abf0e9516662cb859912cd25f64be88ba931b224c49088ad13ce237a4bec87f116622643e389d31199256e3e380671179251e6a48c33074a3482250c4a109362512497c3d70659249e27b84f91081244e1d2897f15a223f601187c48a0b1414091811f10dd21ee00380d28bbf13e42ef45618fbe15cc3f043398dbe1b744b242f795120bdc0cd818f1d990bde27f8c00853b18243568acb0c5e0a742b082e905ee0ce4111832b06161634356860910861b0c36388330cde17e465948338c06156c33d44ff9352263219cc6ad0c1218bc27f8acb0ac20ce441948438a4a1a5a19cc66f0d5a163419c85b29067161c27f482f82ca05ac4be4555862e023a27fc6ad0aaa2b2c304862f14f620bc56585610c121ab4317829d202213fa417c6090d5a18bc565829d0aaa19ec2a7858d0b660bdc2b0830b039e1b644ce9192905305bc333455595961824356862f053a15842aa82e90d860caa2aac6090d5a18bc2c685b305ee155434b8b4d15ca1494323900c902f20f44c18827103a20b42df85771edd1b8e0328d428d0b23d4477856989d21b8a2abc13f089a262c07187f88aab15542b042f79596158430486ad0c5e0a741a682f70ad213fa2aac337165913fe2c686970a4a13742aa855709fe19ec2d986bf0b4f088c3014569959615841748acc85ef18243568acb0c5e0a742b082e91066088c195830b05ed139e36d83f709ee1dfc3d586a285ef2b2c2b082e91066088c30486ad0c5e0a740e8803706560bdc2fc85ed0b5e19bc587834d069616342c886150cfe1a5c2b485250742430c57c882f09ce140c49385a710da24bc4ad89471276059428f86db1531169e493849b0b4e205c0b288288b4f169c48988fd10f60b4408f8684906f05ac24d8c209067161c2b086ad0b1a16cc304862f0cde2b2c19cc3391fee1b241da482f9362180a414c833108620dc414882f0db613cc351851b07e2462a2f8c4ff0a420cb22b0cb290b1a1ab42da84090c1218bc2b085f1161e17b43378a7d09fe0cb22f8cb0b069a2ca42f884ff09b917c6594858d0d5a16d420486090c5e2b2c14e924305c20c2c19585f1163517ee54489a917c11586594858d0d5a16d420486090c5e307c59483950b1a1ab42da86090c5e2b2c14e85fb221e490c36485609a9f117413288f096172ca42c686ad0b6a1024304862f15960a746a784ff1615353e594858d0d5a16d4204829d0c12490c170830b065617ec2f88c1f14fa19946594c1f8a9e307a2a6c54d1dd92c2e292832d0cde199458586c70be2092c1954b0b9616180a699cdbf0796331a659c32d007215ba58dcb1b0c0532be1708fde8bd7083c1fe85ea96eb00945ba8c0103222f6a1e8cd6d0d7e359a018c03109560f421a2c3cf0689327e29084930aaa13824dfc9bf0841322621f80d4990b309c0e38cec8d17192490342678d16099a633c3a322dd313e0f583bc9887183c2124c41802e35ba61fc34d1b160d246c38a651ab10c3610c830d03ed2676304856700720d741dd83b915961ab42ad8403081218bc4ce85b51ff219ea4f1c08913c6022a611c34d0c1e464a080c15f020130861ff877e94370d8c0338d32930b0d8c4c244a5894a286c81749279052169c49345078c4e141c2254c1f8d821b1433d83410c0518a6176862893cf05d454449af820a26bc4f34c19844e06a2544cb75131a0e041bc8e8c8b5b082c1028a88894b12942d64b7597923a040ca8e5a95a32dd45bf819116ed271e25084a9138d1d963138764854712dc151867a95330fdc2788a98950f396c73083771cb92a161bb8ba295071aec5118be48d77063c0c88c1c8b4b169427584f1150d169654284e9150509060ba82408a17142c2d286ba8c530a74314824c930f261c5684bf9895e2c9a246c5510ab61232540c409065919de2b88653032219dc0d58a80886b11dc21a832c8bbf08342ef42b586e20ad41b74bef821e03ea3a2c3d90e8925ee203897a900715e42538a5f1006428a5f4c1b9201d2f9e0a08762978314842704bb994ca2c425d8c3cb23212ebe5ae80b7081616da5d6c033222d2e6e00c8e32970b0f2c5b4d18106bd1c962ad87248e77098483442bf859a08b42d5873b057d038614080e102112d9e090813096cb083427d85de8a8b0b842a24b618a46100c1964b5b8a52136a5a9c47d06e12c5e2598b16969f301c00c8c0296930ccc19e81f48ce71824339844321ed2d0e90e835c92f701fc4bd4b3f852209c4199824c96770894058426d803a09b43274b2386b60d74201831e9603043c5804b15976608fc5e04b1196220ddc5a44b1197723892580c0950ea927164e280d495ef0cf41a0824c95e73a2c11f8f6695e32f3411f8c1495db45dc0694aeb8962034a574c0a701112b8e305919e8fd70c5c3f54adf8f5a0bf428e80df0dee1c3c0a74add844e0a4c19545dfa15a00f42ef4adb8db60bf48b24ad9823e04c2135c27f02fe09aa56ac3ff132103ae1f880ea900f15d440387669433414c011857714312b4e14f81a693cb013c035830313c92b4627d82df02652b3e180851f02a52b2601082810952042a563c3150da92aee2d992450b6d0a862c18587054244b41b84675a44e427c33a4ab9801214c429480fc953f) (q (ReplayFast.packedGroup 6 0x14f431185fd0b09188e1e881e503d6288a1e8c3d1032a066c670453d800602a404344a183ca07ac77943d199d6063c67f42a7867a230c43580030ace2b74112821f0356254c3eb80871152123c032892d0b6e01742cb8041186109de461824f10d6000c13b8189044a1f5c0438065030a2e2a13bc8c306e221ac001888f04ee17f42028409123a24e4047835b09fe01ac5c94277911e255c4a985850aea3074134c1e717c1095e12781dd061a07dc10d821d111e08043eb8953123a0a342538023030e201a0f0c1e104d233da0f0c1e503d63b020d0c00307a1062e3aa80288263095c0fb402990d6059401c856b000e0684483802903161b0436186bf04de23c432781e101ba202425b891b06e20cb41f6827704ba08b457288db055218a406680c912b210844a288350db613cc6f98df102620dac4ed8fd50a3e12843bf4277800609dc76082a703ee230c0f58cf707a3029c04342a79d82000c0578257010e230c0f58cf684ef21ac06e8809000609dc0fb88c302fe07940f3888f214e344a13bc003015e095c461808703ca09a60f38d1284af02bc10c802c83c300a40c586c304de23c435f886b0342241c17e81e11ae236146d181e7118607dc264821904360874454888f0fae254c0e181bf04fe064432a41e18342241c15b81a1120e15ac0c580290d8609bc32788f1045a236c314895905a61b6c35f886b05fa059433f8d5904a2078441a83d109f6079c46181f70402188a0f0c16505d6093419580cf0c2a08044a284f315b5062e0d089070cfe064c478826912ae0784346827703160adc123418b8cfe0684134895703c21a3413b890712b20b4c36d8371032623c4014886b05fa05942b38da71ae236146cd82571ab6047c41a853d054e1c3c87882010376062c454888f16b20bbc0e981a90b0216ca29ec06303ca230c18a917b03ea086c49c80670fad0a9e0c988f110d62b3c1b54277920e2564169819311e221ac2b580dd10121c7c30a82770e62251431a84f301921a9c41a87b3023e46e213bc86b032623c412e826115ca37f20f0c19311e2241c435895103c214f413b4269832623c401481a1120e21ac15382690d1a25440f0853d824a29e2134c651032623c4483856b12b214f446d8631045a1864134453d92b221ac0c988f101ba202432889070ad6033419189450c5e20d430b811f14f23832153c65100520684483886b04ee1a3429e82a70646268441a42a792b219442b582a711b514f60c988f1120e21ac11688db064620d408f8246864715ac1759055049909de0c988f1120e21ac4a881e1024a091e6ac825f1ad500a643581a1120e0bf40b2856b066a0d0419d827b003a255c13b88090646236c148829911e2262c327888f0c3a14f416882cf05a620d4454895903a2014415880290b0a091a30ec2050426230c53689528a7b12ac36e922c864709dc404801d12ae1b741a0833510d6068448382fd059a0c8c0c982930c6e1afc44781f7118608142e4857912390c8e11a8277101200744ab81a1120e15ac478898b0c9e08b40f0868d12b20a9e318920c84ef00744ab81a1120e15ac14a829b11e2193c46d822d03c21a344ac86310c323694134cec304ca3cca0f0c90710d625440928e0f1ab609946f641a18d1e25640d081e104ee262c40482a7003a0a6c13442a783421a3c4ac81e104ee262c404861510d60c2c34a8951054e001c2b584250072268c46d861d0c3225144ab84b308961c7c1ad86c1065a2cb41d483ab085e22a20f0c86b06161a544a882a70a321a3c4ac84ed0cfe0c8c4ab801d04de23c4180901311b60b6413e81e086470684435830b0d2a254415385190d1e2564276867f064623c44c583010506202429e81e105b20b7c46d80c91069078636d81650d4e1ea43da870f21da0544100806303c2308229ec6db02ca0a6c14f88db111e0b6435387a90f6a1c3c8768151040a082c03188c3025e22a2191c68f12b21b6c1858165032607f413782930c6e1afc2a281f704f60a5444788db1186202416c8303040a408c29e4277832607f4324854504d3255c30c88da834321ac185869512a20a9c347895913ae09dc4788615034209a2153c12105820b9441a426986021464276867f029e1c4438987ab0e6a1a9c3518323003209a213bc86b13ae23c40d0830b1aaa36940038d850d1e256415382350c32255c13b801d0cf21afc7ca8da293af1a544a8868f12b213b418581650ad619fc0c981fd04de192435f854503ee09ec4ab88db0c62230c30c82d9060637246c941a18602093c34a89510d1e256427680070ad6109418581650cfe32cc0d082511aa6363446d89d705b21afc6e4823f0c3a105c6bb4dc98db61a9c6e787b503ce43b4461820103ed36362b589a3003a0a6c14c864f12ae20244478d81032200c26a9c51912b213b46a98d55a026236a6a9c61512b21b6c0b2856b046a0b6431886a7003a1ea43da870f21da054c10081df00c630861958b4911850686003856b0d2a109434782a71b2a362c327801d184235bc6c989a3034132ce153825f1ade32cc7d48d929967001c2b58695084a362c34782a7184308c411a90fd0c69307e00c8ee6969b366c1328eb88e631854313862b0196256446d883504fa0b6439885429637001c08980fc9617360400b835d1b692b9607182b7120d2b2e11f865c957f) (ReplayFast.packedGroup 6 0x15444e041278d2a1a340038103062203f414a82710c921afc06d811b00e200a420891e3024e051416888151082147441f84670ee21e6c8ee80cd103d0b4600389d2828b1274065883e824f036c1b883ed024e0b440a2851d023e0bf40a787130eea14ec233414582ce0fb443b88790dba127427d869f0a36218c2018405080e07fc42f887310b61efc03185930ae600fc8c4412782ce215c48789110a3a1b7424e84fb0d3d046e00386370e0618dc038837107da00a42b580070326046c2089119084212ec3468695024e095c231846108aa032c0a28b4d1c062154472811f1041051633f826111f61b6c41080191535049e31b83ed0cfe05141f48d891ab22c146c2845308be006415b89111536049a1f4c25f1ae200646d083e90752005c6cc43e98ace16cc2dc85ef03723ed46d1418b8ace100c20285b2828b064c001885511ca0514475917b080e22d43e5808700ca264a0a2c85505fa05144c9806b07d1051642a851d00c6054c473871309360d8c3ba8464823718dc0c9807106e200a4001856703f60a9c42a811b028a11640c588eb096a0224047840b081a028c55d867103aa227225accbf03ca0fa603388b50f960e1618a913c8317064c001917b080e22d404381e5197d05160fd8193000636e4473836311d645ec20388b5010e0794660411b80e20dc40148d4f08c63a2c00b8f3706b60ea400c8f6280e300a42b580070316040c0388371028a12dc0b184b50c9e0d740fd83850236353c2318e8b002e3cda08dc56b000e058c0fd82a711ce12d41ae84b707d236e46d6837902362e9a1f4c8ef0ad611642098dab11ea10ac346862f1b790e162b584b70c9e0dc425a8b0b096a0d741c28e95002e3cfa1c2c4b506ba15ac003816308b63a8400b8f4883f721a41c28ee308b63bb20a2c371000e062c0818029007215ac001832d067e1b0429286c90d8a1094273808f03f621a40a2838588ba118c76c4145828a15320fdc039065a1b0428780070ad600e41968525084a0cfc1b8818b020600a4153885503f623aa153c25f04ca27820fdc00300720cfc19686c90d8a139c0478525000e15ac21283710316040c014920b04be239c45a85c906c601ac6a78d28828b116c771407186e2062c0fd82a70ae200a412b8007020605141c2849d00e10e160a2838503f6160c0c582a70052095c00381030c460fa43108d888c470e140fd8583031600a412b80070206366c310c1350b9a45a21f4c25f1b7e04d48bd85cd1196079c6e840718c720a0c6d38d951b7e197c12c879b0e1e00c43f487ff0a3a0d8c0a9866703ca01c20a2c0070c46062c3fc838511f20a3c014849f10aa147447381fb0b12160c11382a70ae2095c003810310d217242a7862111d645ec2e688b50db20fa4181833500c6069c0a9801b028a1c4a310c28f06c60fc46ba800f0c41172601c832d067e23ac42a80030d921b1427388b5011e01ac2abc1e71989139e00184e6870b062c0fd82a70052095c0038103007215ac328838506e20cb4292842510d2143c4f0825f0c79139e0fb81f9043602221c2c01d000e12cc33789c4854f00e42b586c113da193a0fdc0290316001c01c856b054e00740fd86c1065a199458b89c483f7007412b8007020615ac0fd867b06e212cc434835d15ea06ac11d8385110e26cc5d04385835608ec44187ed110e0f9412f838506f236d2153c0290316095c00381030ad6193c15384e70356220c44a86390f75139e2b5818b0c9e00a412b8007020619fc2ab8b031b2a36146b7837110d2362488c845308be356425d868d0d2a0adc00c83911222219427388fe8aaf006c153856b0316193c0148257000e040c2ab85c91b4e37341b8802f005636fc11281a904f60a64335849f02161bfc3d286a30c8623e456588ce8d4721dc56588508cd71ffc1b18377100a43ac6da46438a3a127c321866a8ccf054c91080670fe645ec402464384b21bdc3878fc902a517260c582a70aae00a412b800702060dc4017802b044a06a414c85c91b3611646ce8623a23210cc1a345c98006097c42a87f911f2239c467823f0f6e15cc47b904f0b9e173445a808f11d601ac4cd4557803615ac327802904ae001c0818d811ae235e412f88550ff223e4441851d093e0a3c33586530dee35fc3878557044a06a41b88299214218c46bb868d2231155e42a80030f96488445a831522f6086404481f4854f062c0148257000e040c0c48277805e08ee333823b04ed095e2ab898b0fd1062e0148039000e0c440c5834104f600741498291052a03f40c986370d821afc19681f70b12125c3018257005e07a61538a8303d2199c11dc18f0c8507a656283390a7a08140f381e90c46037c43b885110e615d475e823b0b91188e19c87f71022203c2ba87671d7a1e9c11d90ec8a7b213406f87f2854f09dc29e80df10ee213415388728a7b204440787f3054f15d475381e71cc109de3338d6f032a35e212bc8450fda037c3f68895047200c20c5c3110072001c137827101fa1b0440640298072001c014810301fa0c4414a82710d82062c58d832c8317001c0148103062203f414a82710d7e062c435831104e218dc324895704ae230c18183ed0dba059413b832b034e0b2c447828d0c3a1d2487686e50f4e16241538953028e2472153d04f0fae2474011899084ef230c13b82a7111e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x261444544558b0e20a43f687c3110e1154010840317522e941ad8a84861b101420684e708a6246c186845502de2e7c5d28bab0792212a22ac9af0fd90c3600e830c88a7103400e9215216a30620f4c11d0c921afc361801d024e01c41b8802904ae246c00d8131034207a40138277061b160460c427784ee213442d87bf10e607fc43185bf06c601a4697427781c622d447b88e70f96019456a86eb1f9608140ff88ea840b16fc07541e98342006c1f68277242a051407188b511ee00b44738407093615dc47580792092013a0a2c855109a05fc439885b0b0e15dc2508cfe823b049c08d807106e200a42b58145061a047436186bf0c9e07e4137829304f60a4414a85890a7a00bc10280df093e21140f48405081a218c0b787bf10b60d8c0348b90840b00bc2c487ed102212740f4840508121034402835b02de04e43ff83631352302208ec30d028a049c08d807106e2156c014819304ae081414f811d0036009c22980e311ce1f2c22a8405143623aa22ac8e711f2160c47b81a90ae6086477a8d4703ca22d2229c4b510aa21dc42d828308aa160c439857308a63bd222ac3ed080a3064431857106370d8c53442058326162413b831b0036081442a8877093a1154426817f1dea15e442d445585060c540fc81f50b9e08044398575100e114e12e8f2c840b006c2c480e311f212742298205116a0c540fc81f522f616f42e7821b11d623dc3e5857500ce19d2102c28d0036154410284550596119436c8337242e23dc2ba880703ca351a232c6c7065602bc0164455840a0c0c14686dd02ca0fb43a490ed0dca1e9c4c887670f96103447b445382ca154419a834106760a6c80b86d9119e114c45a431b832609dc2c4855b0aa2047419a834106760a6c80b86d90636059407188b511f2233c229c30308a622740ba8e6903ca33ca229c3ed0ace07440e98591075a17bc2d988f70d1e178416688e486372154426812b02fe39a40cd8ef4861b0514093807106e2156c2a880290006159c12a8315061a1afc1eb81f10b9e064c044858304ae029c20580a3023a06ac1ad8abb0676074c13b845301c6216c431831b1091114e47588e7113a0c6e1b1866d151109de44180e310890516093811b00e21544001814504aa0c5418d4145824e046c0a2831503f207d435f85d70432086c6c08d95198e16246e68191108a222c03387c2828b0514093811b04ee369c23089e7116d09de0a28127005215ac36186bf0c9e09bc149827b052a1624017823b108a1fb4442887f03c20adc56f4145824e046c2b5830b08a6051422a88cb08c2193c1378293052a162413b889488c336540f28cc688ab114c0a2812702360dc40fc88310d7e34cc4a0445380e2000c18581270236154412a831b861a1afc1eb88a70112102c1ad430d8ad61b640fb81fd0c9d09560018087080e023a0a2c12702360dc40a281f90d7e34cc12a4145805212740a2851500e2159c2b5830b0d1e049c08d83710aa20fb418d830d0806102424785d908aa1b64276864f03fa09bc149854504f60a5401781e90fda08e42e9430d893a1b7428a893710be0c3445d84ed02ca1afc18181ff20d601ac494431b8052127436e81450ad60c2c093811b06e20e54275830d0d7e193c0ff826f05260a542c4802f04762114445873d10fd0c366c0835b0a81051634a830b0d1e046c03883ed005221bc4b0896302ca147436e849d028a24c427b87810f3e477480988dc828b00a434a886f0a3a258403880030616049c08d837108061024205893d08a6022427386bf1a65049e08d807106e20fb4014856b000e159c33f80db020603f4188829504e21afc3248127084a0c3434b814520261b6c18d886f12c223740b2851d093a477414486190f4a41e43c3883909e6032c4a4431b87da13b418d84b502ca13b428a86db0a961e044b8870d0f3e11848ee88d90196207c16f8b6688c313b44a688e105b2032c5b3883e863721dc428849d05b2477430c90c0861b159c001831107da00e4347846508c2101420381ff0672160c25a8063010e0c3426481f7026201742db833d0d7a412c30a853b0a2a13bc18d885f10b61efc42488450b9301042a6c02315a113be27784eb10550c6e0b2878120d61e7c18d82fd0cba243a29dc86f121224c4455862510711186232800307da139c047853b081a0ac402e846110de24f448f87db126222ac1b18067008230b2230c003011e0fa4230887710be216c43187bf0dba13ac0b5899c88c312d423086dd121e04d40928b248a770fb419c8003011e0fa425a853b08a6118442f838910c511860b28461120624a409282fd09d61ba2230c461071222ea29dc003011e258443b88cb08c22502232c3ed08061024205848f09ce119425ac49d0936248a232c3390006023c1f484b512c221dc2328940896b000c04783e908a612d442d886310e61efc426857306c601a469544b588ca240c3e988bd127e246409280650ae6335a232c461116e1f1c0928067132d11860b2830300d641ac261899688a721bc49e891f12ba114c463445f902e20620a2c55b07da15ac2b3869712c625a480985150dba12743188145080610242738454828b21e40b28039126e13ac4b8894f06b6112a093c071024e051222ac87912d224944a18967119a114e2b989e487d3147428d886285a313cc27b892a828b) (ReplayFast.packedGroup 6 0x104193805d0b6e1ec435e86e50b3202641568c7500c607940fa88c8893f0e5419d83410072127c15685930b22074c35e88b0893f0cec1a08567115a25743c481d2864f0e5401c80030ace06e4020805d0b6e1af42cc82ad18c6259c0df84f70d5103861ca816b06e20fb401c856b000e000c2b384bb0a2a13ac21287830ec20c9c0dc804100ba16dc33886bd01c216641a783a6864f00e4193859103a61af422ac8ad0b2622c2193c4eb0ab60fb401c82ad115a074401b83a7069e112c4a5835112410c360d0801d00520c5c2a88af90486007c19d83410b7a156c1f685670cfe1f5c3ef87e108aa1f140e981d10b220ed42d987d10d1a1f6c28a84eb061a1e5c7f485e30f8e15cc8bd838912310c3600e87e1093a0ce41f687870dce0c9c3dc8295053e162418687c288ab00743f087df067616f41f680390ace06e410784550fc61af42c885b70bce100c3c685d90fa61f3c7e5901700c603aa22ac59505ba476c3c787ab0d4a138c30c86170f7a1f2406787d48487103429d401f8052000c00f81e9880a41ec0a1c08b24210386020897f08a902be3eb87c50fa61f3c038c3630ce1007e30a81a1003a09ec19d83410aa200a457c85bd07da02bc35681d3003e1f5c3ef87e10f8a1274107806f0ae61f3a037d1af0cc1007e0d0833b068202bc35681d30d1a00a4037801d0672185413d855115f216f400f85710b0a0a4c14f82990a9601c44a98907115223c412188da80e3127433087a30f4a1e4c37f922711ee0384407401f83420cec1a081d3000e15ac212801d0aa200a457c85bd062e0dc40f4801f05220a6c14c80ff005e0cbc03183d700e1007e2de833b0682074c0f4816b003a0ce413d8029003e152c24e849f028623dc48688ad11be18e416682f9041a2ada0a1c1e904f600742a5849d06720fb410a85570c7219743d187a70f2617a42b985811136050c4684581842a05ac2c0889f059a0be48764581848623fa2abc551000e220c14f80808a970ce447c8965121e22bc12188e0893f152c47b890d115a237c116863902ea39e200fc33b0682074c1498295005e127c44988ad11be203c0ba801f0aad127e0c980db052a0a4c19d834103a6007413d85bd042a16042a588e1121e22bc1668175093d152e24e85750a9619822c0c02f003a0d041f68567112a1fb44d68801092a100c0318a54893f0a4c14a802f003a09ec2de849f0fda26b42abcbd500322f4224fc5571022127c00f8a028aaf12742ba8a5f0a97439491341e982d6007419c827b07da255c4a989071152085416781e911b6090c4788293052a223c01788090aea05d400f8bce84870b3c10a816b045a02342d587931ffe0ab40e1824283d300744ab827b05220a64478888f05f205162ba8fd2815f068400e856b049218c2038c00701fe05140fd823b00e202bc47c81e911ed06862a8802915f20c5c0038271034217cc3f592110102046c2c3810f034d151610f8a468a8317cc2ad8bfe8a7b261c2a180d90f6243d43ef453b8ace101c13b807b0bb1118617c82be834300a40d0921088bf15e477a44559962116465142778ace101c89e85d882870be40a141a18ab619ec014831704e2154457c85bd06e20fb403183d7023606a419582cb023a41ec03d81a111e2255c44789530fae0a0c30e857503d205ac22a41a187da051413b88f912ca1f8413f821302d6068422984559fa619d412d806c83430684229c57712450a9e12c925684ef0fb418682a711d609dc49f430d851a1f2c3ef86390aea084c5b78ef5209a3cb2153c3ed054e239c13b8920854f08441b1804a84ef18e40f4c57503433bd4754818f0ce905164418895111618e4443823906c63dca093c01b0ce904761eb80030ace022c20685d882370f5c00181f10152022a057c25d1cf20644796407181b6353c23182a71d163d840c88882805300a4038855b06e2046c093811d003a02bc0c9867b0cf2068412b891b0036114c2c380270346051418a917b026105161f6856b0006159c33f825504ee1b1c4ef832b08060b2c358824b0b6618d4065805b03aa05143df8879102a2d94424414582ca147407188f711ce23a447d849b028906860d08255198e118442681e9080a10344ad41e98c8236520d0c551062a45ec36c8a470263000c10c81a715d207d2057c11d003a049c038837100521b0c35f864903d20c34057813103420fa610c81f6834309540ff414589ee1b7c2c9918b0d5104c627382550262218c45e893f0dbe08240a287d300ca155c65c414591d622f417f8165044a24640d3832b0936006c01382cb100a25e414087048263139c12a83ed028a01a411281a703520cac00d80270ae20b2c098806b116a22e43f9849b00f21c044bc413190aa213443987e905fe08242df816905023f4a034c131109a01a43df4145997e0f2466240af80e20dc4093811d0d861afc32481e9061a00a422a80af005904c603580670f8d02be093811d00e200a41b886bf0c9207a4361830d08aa00bc09881a1003a046c2ad856b0ace102c20380af015a161c1f4832b0cfa1ac412586150b6618d40ea80cb05ea117c34a81670a76051429e8b730a820d8c4c7884b02ea35ba2a0c56b0ace247c49285cb114204843f3453d9b1235d40c88dba8a77221c449888b11121b7c493899c88ab246c22a840b080e161c1ad823b110e)) (q (ReplayFast.packedGroup 6 0x20aa0cdc02903364842186cc0d18161774604408d9126220c44288810dbe02320cdc26d003e036434680290d7e1a3c0cd426b8ab600e431385070d7a1c8c1d4840e833715ac327801d062e0bcc19580a900c60804314863706e215441f68039000e1fac825808101b600dc065810f033613245ac821f039a1af430a8663061a155c2ae816b01321bac37287330a121b7c19088c904d623da2aec35f0fa21f3c4d887d48aaf0d7c496891d13622512284c35f0d0a14242b489311362247a284c905011a2362186c7c31126223c4438889111a22440b586df0a2a2a620cdc0a90402000c2b5864f0c520dc42ad855107da017420183b50756022c7f182190c2a198c4c686df03361f0c447888d112205ac2b4419b8dbe066c16fc2f7002e2a22120c379031e3b6a0cdc7cf11ce228447f88d302d6090206cc56b00520c5c2a880070ace0364040819b22261a5a0cdc551007215b400385088203159c1ca85b306b6161c01681011242239c49288b90b2605fc7788be30336398a080c567072a16cc17b810105be1f7c46488f7004605fc2fd42df8aee164c102cf6d06f2306a080c9670fc623ec4668577004605fc5f040d98ad6007c327801d04da1afc31b8029062e0dc42ad80030cfe04040c4855d0aae036426481d5006e016c20380a30b0e205c197867d02ce036c30a85e312b2259c49b8943124a1b7c493830c81b319fc014801f0d7e09b42b5864f0202155c2ae81890006017c10284070b0e0b7c2a680d90b33010c3e8454d831200b42c385c908aa2a3c2a687d088ab166422a45c998ea318c0c78b8085bf0624016800300be1ef440d882b0b92209a021c0d900861f12102c67f0052007c35f826d0ad6193c08085570312103c10280a707060cba102c67f005215ac00f864f003a1afc13681010aae0dc42ae800300be063429d855b0312161c33e86150bc613ec30a82df0d4e1ec43c987a91f9606242c3835b081e0c5c1b8921100c602a403d832b0496263430c88a9114a228410288988c33010c2ca90531229178e27d82df14b5155e2ae8189003a0dc42ad80030806102c2c3867d0c2a155c02c80af0a76063436d84fb0a861ecc3d5870b215a152e454854b1149155e18b80030aad157618b80030ace062c2d985b50816155e2648142820309b401483170ace155c0808b2d0b69040600185570d2a15ac00f864f04da1afc014831706e219fc0808403081613b40a1430d8a3626720c6c1d5061a250a080c0070ad6109400e837107da000c0c6805f020215743e88933125a24dc4158931247e1b7c2ca80d90a2a19c4651844f1535157600e800300be0404003856b084a0dc42ae85e303fe018c042861910362104106859900820b741fd461981b2186445688b1042a164c16f83fa8c3308342cc82db195a31d41fd81e71199178e00e800300be103c080c31706e21544203858101c20cbc0808027167515763ef87e30f7a1f6c3e28593008615742688ca28aaf09b401480030cfe155c20184070316016c9088063010a174c48088bb036248fa2e9c00300b607542f185d3103627d442080410c31174e0ea80d90ba622c44888599122d174e0ea80d9124e0b7c30c88ad113e174c2c989748c3308342cc83fa8bc707543e387cd03621f122e9c8ad103603648da45ab8f8a00843f745578ad6007c327801d04da18dc01483170aa2159c2ab840b0b661604197810101b6132c449888f1112222c44388190dbe146c49381671339132e11284ca8b030dc405480a70146069c0ea80e08aaf0dc40148317003e1afc13684ed0006050a2a5c8a10a3620da29dc81b130619c2276c56703ee07e42648219175a16d4070430d92b222c4038892484db007c35f8029062e000c202840d0096050a121c56b04d9087601182f7151226a45688a831812306c1d28fda83d315e454481a18386306a070c88f10fa222c0388886809708740fb401f80520c5c2a8800315f2090c0f4802909da068400e804b12ca0c3419d83410aa200a457c85bd003e22bc0e981d10b2200dc0ed401f834200740258965061a00a418b855115f2090c2de80e1126a007c24792271246127c6cf823881c301042cb81da809700a418b855115f2090c025839501c20f5c20740e1a42200a2025c04b061a068401483170aa22be4121833b068216f400f80e1114624cc0e981d10b2200dc0ed84ed80c64842070c7970de61e347e5801d0b7a0fb42b38403091e176480b806301c2127c156888e81c30cec1a082110132026c01b802303a2228200fc78f0f561e5c379830d00520c5c2a88af90486007c0d0801d06760fb401c85670cfe08340708403091e176480b80630132026c01b803d003606ac09e88190046209a156c88b01d6221a070c1b90072000c2b3893300ba16dc35e89370b2a0b7427186a9105613b4802893080970c34014855115f216f40258953244e15cc48e404b861a00a418b855115f2090c00f81a106760d042de855b093a0384025853b03a607442c883b5055a24ca29dc8ad244e15cc450404b867616f41f68039041a012c91382ad23b615cc2c886bd1249012e00e83ed0ace24cc201848f0bb224fc490901706c6018c0258893093f0a7c193c02b0355038618681a1003a0ce401483170aa22be4121801f06760d042de83ed0072000c2b3867f072a038424f81b9041a) (q (ReplayFast.packedGroup 6 0x20443f987ff0fca1fb440787fb05ea059c1fe82fb0bc10f1618b84b70c92020208bc0071b82045a1d4c7eb00510e6e3f287ef007a1ee2193c16b02d21ee2189c66513890ab60018221042e022a121c0030ace07c41e2413589d225c208bc11301fd01e62998028809f013c19a801f005200e4299832d022e0572027c01d003e00a401c8533065a12e418f804e80df05bc3e189ad0fd9013e0148533003e00e41968433003a007c01c802906764574299832d066a001c04082930b1200bc1b8804f052201bc0ae824301b6057c03184970ad6159c068908b09ba1a5c36c8079026a0a2c393855f1356221a145c9b300da221a09ac5bd04f60d0409a83130fda223c443810900421bdc3e18fcb05160ab2189c01d0b1200bc1b8834102de0a2c0288a67145a0c4c0128a8902ea1fba189c56b0ace172c1c4891e826b00742c4802f06e209ec3938b1515e204d43f68895111e221c11c889102d2042436e85cd097e40dc2e1888a826b13fc3c54079803a1624017837104f6236c47087f71102234c46e86dd02d20424012857905ee2c4428a86fb181e0e6c865406f8ad61ab4318404f866a00a40038533009e0a4c040404f803e00741a0804f0b121812027c33b003e00a401c856b0ace013c35e853322ba0cb434b843309b9013e19a8029000e013c14985330101013e124801d0b0a185419d834103a60c4c0178321010a26e400e827b00de04d4027866112a6248449f880f0f4600941f8875700f104d624e84a7123901be1b689571246204409a80251811013e027891911ae229451681751005013e13d86610f461e4c3ab8341066a0fcc027806f0b7a07dc45c88c30fe6009403c4321803a09ec3f6888b10fa2254449823907e6083c255806f06820cd42de85bf03ee21fa189c01f005200e4298867306590ace017858502de0acc186cc01002e2f3a159c44513520aca17ac80f0fde1654409428b80fa4932091c1231111042e541810b1cca0654753426d867a07da135c33314c509a663281c31959010e19080431145092e2b38a3a833700ac2b385b7000601740d5814302de2f3c5bf84d71835050e203802d04d61fb206cc18f22cd02be54184451d4d026e18983e8810b01c4229896480e315d42bc8920803f0dc40148317003e18dc35f826d01b2192405787eb2422039406d824301361614017808500e204e444a87ed047200c61478030827305bc08583c917ba30240c88bca82172f4c35d8be480e30f04017858506e20fb401c856b0ace102c05180a900f60d6c09e835505d60bcc2db898d0c621604038821303360f041868b730792273a04dc09b044a417204dc583064d021609c806306e20fb40018585005e092c042808b013622543e1889313aa085424a4085810a050a04dc06307da26f404d87e10fbe1f3c2b08213021646c2125c0a301520d54125410b80c60fb44de809b0f9e1f1c2b0826881370a2c108809b092a1bbc4ab86fb096a042a09cc8091022203c402849d080e02142c1802b0f721fcc0d582150fda04e40b7828d1506079c403426b88062754400424b8b0a159c205840712320d6c2db8941111622940f4c02503d1066e0128a2f124606362ba91b080e320243ff80710fdd050e4a08805127e222c1468575006102be00f80d90c9209b42c180ae81c30ea41ad40af815e038406c801f0d7e00a418b8551007215ac001856706b6100c1d4835d2422022c0fb833d1fbe050c34b843d09b9050e01c84490d79048e449859710f9010e1908043103503c668f839f186102be09180e1003e036413686bf00520c5c003867f015e44643f5921101ca1a3434a824300c62b8c01581ab06e2001c2b380d11fde2bdc2da81f70776174c3e88889043a2452057c0d900520c5c2ad8039000e02bc22587fd052209bc07889c4815f03640148317000e02bc07280d0815f185409180e104da007c06c864906721afc014831706e20fb400385670cfe0a4413780f1005606ac0a1824b065608ac06981f9010a18b42da84ed015e14ec0c6816f16ca13ec2a187ab0a95050e0708029062e048c00f86bf000613240ea86ad0316050a091c0e1003e1afc01483170006016402d84c908063e9c90840e180520384051921081c3007c06c864902461a34014863704da038420585670b661a5418b800703aa0bd4072908a81c3159c20584070b660dc41ad85830672093c18b855107da00e411a829110c209bc0c681d501b603c429d8af502ce13ec0d580e109ba10440cd891d1246246424e8a34833708bc4db4123803e0364324840b06b600a418b856b000e159c21281230d2e404c2ad80390ad6001c318844b01ad048e003856b084a007c06c840b06b600a418b855b00721fac90880e5048602a419586b10896271206cc01f0ab615ac003864f01b21a3431484250336048c205835b0a0e035a091c00701b21a34347819b0ad6109400f864f0c5209b433f850902460bc41354123857e155c201882d0fa624fc48188eb127a235c0b3820d0dbe048c23042bf915a227440d889f0f8a226c45586df042a0be40b38123057d155e2b385b70006016421783210aae134465181c318bd155e498890912ba165c4ba450980520c5c003800301b21a340cd92110ad6109400f864f0c5209b435f83c1011607dc19e826b84d6035a190c321007a1662190c7bd0082) (ReplayFast.packedGroup 6 0x6ac3f580f3090213740b0839706121a5c176832b018216dc35e8615064208440578a2d145e1f020b0c03d003e14b401c832d08160d6c2b5813d05d63eec1798631089505762c18085040a0bda09cc5830356172411c8caa807b007c01e80cf81e61faa04ec75d0f41026e3238492807b007c2968039007a026c17580cf013a0074257832d062e01e4908811b0655027618b835d0056026c0d181ab00de00f4175804f003e14b401c809d0f3a0cb40b0813d02ba057c0b791e30db21aac08e83d70b9e103c1da8017169d02761ae802b0136068c0d5806f003e14b401c809d065a066c0b0848b0d7e0844202820d02722462108c085042105862968039065a1dbc0148af909120582108c1ab003e11342458c090d7e4444057420d803e14b401c832d005606ac037804f080a0dbc24584ff0d7e2f8409c804b1095066e1ae801f0a5a00e4196816f0356013c443888d138e066c204840511120dbc445835109162ff435f83c9180905be0d5855f17e6221c11c872d135502761ae802b0136068c0d5806f02de02745f68017178d068e5eb8f1c813b027424b855b007a026c175802b009e007c296867306560c340d185ff0b9a090c0af41a3810a066e0d587ed1106225411c828f041a2f8204ec55b007a026c175804f003e14b401c8af7078609344e5829917ae04f40ae8605013a11cc15991c082df00f404d82eb009e007c01c8591053a09345eb809d0279050e6148c2b04be30da04ec52d000600dc0ae815f08ea018c36c81430b9a02720a1c02b050e05bc042878513d103960158583081e06ac0a180850335026e18b801f0a5a0394003803d05e6412c06a80a5095a00e40ae815f01361af41da8281239a103c22583d709022be204dc01f0a5a0394003803d01aa02940af802902ba036c25680590056013c00186150d5a10fc313848b0c6e1afc0d181ab0136170404541a3800e035401582a50b1208440b7855f03461fe43fd822d0fed068e2d189230952068a108c7ed08822252072cfbb003e15ac2b381d90d2e016618b8288807b001c0688003007a016402d8039000e08442d880e516a9084600f856b000e159c1848697242208442ac80d284230eb420182ad139500f600f80390ad6001c2b3839706122bb401e81d90d2d00f600f852d0072001c1cb821115da12b4196802b05b600f4027862905da0f0c2c4824d0b220cd40af8281050e05bc0428ad103822f3a140c003080a17bc025808a84230e5c00380e5003e14b401e81b9064e0e5c184802b05b6013c2b585670d2e0c5c9088211050207643174281807212bc03c832d0b9e0472108c58702ce191c53d410d803a12bc1c3867c813b173c045403d813a00f4015804f003e14b401c8007113a22843e285ab050212a41ff810d072e0b6c43e821115da411c2568043065a10240b38587099904360158007021a21f416d80d0821b16443e288a107fe12a414085ab003e00e4003821115da411c08684ad00861bf419687930812414c4564327803e00e42b386ad053a2ca42da84ad15010276003809d01a100f60158327009e19fc3fc87ff0f721f9401e87ef03aa164404e87f704fa0b5c1cd81d10a220cec35987fb034e204c17c87ed0db6138c10891628737080410f821704461fb42898a19101d02760ea801f0a5a00e400182e922ba074419b8af7042e088c0af829d2486092c045844316c100f63ff87b907fe1f940158327007a0e5c16d87ed02de09fc04e42db8072001c14c82f5034e2bdc3158aec813b2b0404e42a7978a07045bb420d84ba097c519409d85b6083401e809d16ee0a9c5bc431b91f215e447342878056160c0d58883110e1fb43e18239112600848138be117e61e5c12e86ff1591059e0158583035607540b388870fda21f43e182391032008401e8b7e82cf07542c1802b02de26e42af8ad1073602145f08c1b038e22bc45088ad113a0ff412f91b1038e3ed208bc209042a1f1a089c1d5186609a42a48c7681f32e0400c8b8281cb18b406940798c8e1b62038c04112fe1722027c0f9003d0116001840b00b20eea014c3d506dd007e022801f007201e4196804f00521afc6e0807102261faa038c029000e03fc3f54045803e00e403c832d08660dc4014804f00f2007c01c832d0752045c31b80db092e15ac003831724220f1432780e5008a059c221831b00e20a1c4914071806215c457a81ab07d201c411c43e98006012c301822922d2022a18dc029062e15ac0278079003e00e419683a9022e001c1e2864f01ca0a242b3830f89ba1a5a144c00705820b9417080d0850f001c0d18b6b01a1068e01c82f3019e0cac09e88e10402028401b82870fc1059e01483170ad6013c03c801f00720cb41d48117000e0f1432780e50c6e036c24b89c50c2a18bc346843712c2253427489570a2a104c0b34045805215ac0278079003e00e419683a9022e001c1e2864f0c6e036c022416788ce10b48008772808b0c5c07288110dba20249088039065a125c25c87ff063e110c0b382f500562bd402281a306360c3c2c1832b051220144da87f70a360c8c409899d09f61f920b3c7ff102200bc2c487ed0af226dc17b8a8907d21fdc12689a3019e3fbc57b82cb05da07dc301816687d31c9c11f83791ee10c6e3ff801b00562bd403e8571100a0fc418d42f5834e06ac113858282cf)))) (q (q (ReplayFast.packedGroup 6 0x12bc258802b02e6162401e8003078202240b0887f00d202740e8c8b9119615e443f41cf911621fc2e8823882e712bc0d5902917f2160c19d81e2825f079c67040a9802e3ada02dc01f01520ac402d858305e2161c10f81d30d5a023600e86b880b705cc05482b1007e023402d812f066a09ac3568fef239a0c54016810b066a19f4042803d0006021c111830d0d1e0c440f5820d00da22d411688b2825f016c04680a9056200f4264812f005a02d2097c02d0072007c294832d07da042c01e8003010e1b6403c8637044607fc0f5836111921f1c45c88cb00460a342538a6080b7023405482b1007e06e401e801f007215ac00380030ace1b1c060812f0bb21afc346833f005a1dbc20190c300b6108c3b280cb010a088c037910d17c1030604483df125d023605482f1056200fc01b803d105e1f0c4498215039e085c0e985910d5a16c406088890b7a0fe40ed879300c604bc80b8a53060e3fbc04641cf9126100410a803d108a21fc03280990dd61c3c347868d110a224428c81252121073667f81e71a85062e5ca8d410702347a060c0a90562224c3e1803d108a00fc01b801f0b22073435680c110fe13240fc833500c619f411c91888183224c3e18065231200b40868238815300fc01b803d0072000c33f81af065a02a420489cd080a016c04482ef03a616442f785f903f2030419a849f242e02d4160818a816b000c04481f9021602d41e8809d171206445c5418b908a1f0c43f889711122214103806505a60fea060c0a9007e000c01c81af065a102402d82ef018200f42028089139a074c2f781f90bf2164401b867f039e0c8c0d492170d86062c42287c310fe225c4448881040e019416c83fa8317000c04481f9021602d41e8816f171a2e647db8b8a818300e40d7832d007e000c20489cd03a617e42f7801f003a191c41940a9807206bc196803f007a007c0018567015209ac0608403011204bc2ec80790806159c2ec848f049605ce10f849f0351030601f81af015209ac01c832d07da00dc01e801f000619fc02d82ef03a608041a0821f042e05cc03c83230296000c043856b0b0a18c40c581d10502030449a88d50aea0752140c33910e625943ef88df12ce0594181828d01320b6492b40c18ad618c406088e311c2164c2ba8d40818307542ba87e1018225a20eacd0f19d608fc6a241d19166232446687c7018222ea0c5c05903d622cc46488cd1176232c45c808509ee164c29f4173807a000c01f81af0152016c17781d3042e021c10f8341040209ac01c832d006e007c00385670cfe15142ec86bf07a6119413891e709260c8c07d80cb02961574111810110be019445d414b908a1f0c43f88971112224c440806501830b642c983fa8153159c1da85b2807f00f401c80030ace075401f85af0b6206bc05480c102960cb40c580890bb2058618a812e8297075400f84ad09620a740a5887b15ee0d520a5c161003d030611080c103a20d54174814a815300fc00f80a9050205cc42781d0850302a401f81af003e00e41408403042102a67fb80a88503000c01e808903f200fc0ea85af003e161c125801d095e19f414e862b0151092e1218058849311c41964243805a16140018087016a088c43f88930b7e222a108c4db077102a610880a88447021404e421196b200fa0d7c52b003d02a601f81d50b6206bc05441d183aa00fc2d880390ad6159c110840b0a22210c196414b803e001c25680d6807f00fc1588223029614441aa82e90153159c2b58697000e02a400f403f803e14ac01f40a580d2218c3e98065117900fe0ea85670b660bc40e883410496007c01c8007007e0cb4052819b8962271201fc1d50496159c2d982f103a22bdc10f8201066e00f455d80030336021c2c8801f00720fb42ad8b2d027a00b4069803f041a084412187bf0f8e1f7c3e4816505fa07ac36f8248848716440b5824305fa019440e88b311920b5c14286550aee22e2121c03d003e19fc43988510dbe0e5c230907110a90846121816b042221cc42688510dbe07ac17d8249850a0b347e885e684871efc08f87bc8423047c383420d90ae1f3403288b6807f07542b385b305e200e409e8337165a066c0b7820d184e338c15b88230f9a00fc480420d95ee087c1a081d907a21ae42c441d9971a2e5c15b885c82df33345c3818f1995034e42287c310fe22244498881110a206403282cd023e13e401f91b4816b01a40f588bc816735344328cee8153076406b409d87a22e4a02cc587005a01640428a831d4d01662c38003010e21143e1887f04721b8a027c32d096202d40598225005d00f6908801f009e00f403e807b015205bc258875101420164347868d006e0c5c25884af095a125c01c800701a6035409b805300a2068c19587eb035609ec12480db08ea0f0c2c8820d0f82042410886f91246253404e893484231b740b481090df21bfc3ae8243004a15e4108878511d1090e47388ff114216b417c82cf066108463d080250af21e14477420d912a221c44587ed111222442d283f70a2e16a202cc01f0a5a02a418b879d096200e42b5856700b20c3a102c0390279066e17880c082df007c0548039096212b40038aec82c312c42568fba815f068c06a40a98ace00f403e801f0a5a00e4196840b06b601ec08e8029014e028c054840d0ad60c5c03c8af90b06) (ReplayFast.packedGroup 6 0xc54136410d860e09b416040b390a2226c40f88dd024225aa02cc08d0072007c013812f0a5200fc01e805900360434059832c821b159c1f68407080a095402185b7022602e444c881d0f8e177c45d40b983d6079c6144059811a04bc00f80270a5200e401f803d02320164059832d080e101411540598a5200e402c840524820cb4257858880b314a42b385b70b0e043405c8085080e010c02c8c6118e604e40aec1c31f6902e601c832d017212c40b34119811a001c08c8ad31fda069a08cc01f06820462046c01f033602340ae81198d720bd2046c01f033600e40138007011a101c015829f080a046435c858283a3079473241cd909201943e24119833600e400f8027000e0234203802b053e07440d4408d8a520cb425684b10056089404681188337007c0138529007205740cd84af0cfa0cb420285868337001c01c801f004e05740cd812f007e00f400185670b1207540fb8087040a0bac179897d0b722c64042805903d607320fbc31503ed075601c81d1867a04f20ddc88710fa22343e18889112e01042dd419b8a52101c0b9c32d02c312b40cd415d80720cec09e412f803e009c2948039000e100c19684ad096205748bb815d000e007c01385290072100c19684b1095a014c4e2803d00060cd41a0923b025d0576003801f004e14a401c840303a104be00f8529077d02ce25684b110f5009e01e802701630c5427340a383ce348203cc12f19dd009e001803d011e007c01c8007035e009c03c80a5081a2d74114832d0c0612b425784b10b1202360d289c480f3000c01e808f00f20dbc05140798162000c01e808f007e02cc03c808d1132213445e88b50a3e0c040b282cf056e33346658ae702a209440dd8f9a811b0adc0f38ccc80f322dc0f38a2a804f02c4001803d011e00fc0138079011a0574059408d800600f4047803f0ace338c68981e1199e023444c884d024a070c4638d110d1a16d20aec08d02ba22940d888bc82bb0ce40ae88ad036223220aec5bf1132213446588b5059e083c0b2851f06020a0c11683310cae22cc38b87f302a2032408f881c811b243445b85bf120501e6046801e804f007c04680790072007c058803d014a00fc00385670b06057411281ab0352009c14c81610d7a16dc53380d082c300f400f803f0162029403c815d044a160c0d48299000e06ac013856b0ace1a5c0b080ad21150586003855901a905762c1836f00a20294001808f0072001c2b3808503aa05cc59a8af701f600bc926848d175e042c89a83c3117221fc5ab815c80f3007c05881af007a02941b78003011e00fc2b5856706660cf419d821105da0bac2da869700f2160c0d4808502c2102c2f884b124990586001805f014605840f58899117a0f3c33842118676007c058803d00a200fc0b986b906760cf42c181a9010a075625088b7133e08b473940b1800600f4047803f003e159c0588211035e08e42db830b0d1e01e4160833d06760b842c181a9010a07340b981eb16ae267c75241cd83aa073445942418006017c04780a5008630ac6138c31141e309211cc003011e08e402f902b014a010c6158c35184e219461242398072001c00182e5058204f419a805d13461034110c72b0659087e12f850e842f000c047805f2056029402181428423007c29580b1007a007c01c8007042e0cb425684b10422087c03482c0843f001c1708274842f102c204830b00f20b042478243067a0cec0d440b181620dbc001803d011e007c01c80a30166029420581af065a084425684b100a621ea0b9c8b311ae01ac42840b38166336a05bca651bc902c6001803d011e2b3401f80030ace0ccc19e833b05ce0b942dc805f0226010c81580b70161058671f8ea7141e3e3205bc03f0ace16e400f82890d72009c2c480851f1a135c753405584be09846c8405190aa23ac03588b4809706bc196403f807e012c02a80ad00a2007c01c81af065a12b422340a3a416078445e405580aa058401f804b0146014400f8039000e14ac0e84055807e012c02a835b044200f42b3821716ba02dc0b980af0b0e101c1b785d9021622e4464887f151215dc17b82410619042e0f5810b111601ac4224217807e012c028803d003e00e4003800304aa023c29481d1865a073e2568aea82e701541ad82210ace2d7405b840706de1764344805b117222f407b80af10fe161c04e819509fd02be0d59029003a160a02dc36f03a2016c057837903ce33e2057c1e719f5016e49085bf1231012e01e801f000e016c2ad84ad095e12c4015804b02e602bc0e741d183ce2e2a0e7c00303ba021c0d585a700b202140f581cc82e700f4001804b03ba021c00f805b096200ac2a7855b09b612bc256856b02e6162403781cf03a2021415885cd0c5e0dbc05286bf17222e3c5c48b971732078e1bb8191229507460f28b92839f007c02d84b1005605cc03784af0b1200f4001804b03ba021c5f08b8b014a17340424069866a2712025c01f00b612c4015854f0ab6136c25784ad00d2073c10f81ab20523ca42c183350562180402588cd0b221f1c45c88c10fe622cc01084a4839f00ac2c4806f061a16240e882170c060216042823880d3007c02d84b1005612bc01e800302e601a40f181cf03a202142e8808902c1078e00f805b096200ac0b9806f095e16242a7855b09b60c32034c01f00b6)) (q (ReplayFast.packedGroup 6 0x7c01c80070a561b1c35f86ed065a016410c917b03ea04c4014829f01f6124a02cc039003e14ac196856700b217644ef840d093e306202cc03d0072007c295832d0d7e1bb436385bd000e1734203840307a6430c24980fb00b2043c5694059807e000c02e8039067a04f419e8201000e00f437680fb007e000c02e8039003e14ac19683ed004e0c9c30a867f00860b0421f90a9021e1a340d5857100b2212440d889f1162047c29e405992d6017c4ba805908aa217a02fc8ff120a24442dd890080b3047c3f88974806305940b487e8804f00c4013803d003e00e4003852b0d8e1afc02c8341053e0a6402f4059803e009c35f80310a56001c0b080390ace0cb42a080590bee06ac10c80690bb1017e02f91f7065901a61e98fc315e9017e2ad8afb000e016414f80fb0ede124a02cc541035100c6013803f007a007c01c856b000e159c33f805915ee00c40d7805f049a268c19982cb05d60bb434b86bf0d7201a425880cd065a01b406d80a110ce211443b885510f2128c279861704fe04048eb857510e502861f685bd0ace028408085b5016621f444a88851032225c07a888d023e185c72440b386020594069827f01ca02cc4dc8145115902ce0b2820b0e9243c419887930e1e1c2c05985750bd102ce41e80b3121904062e685cf0812085a072c16501a620fc457894d121e25a410584f312e5034e36d86dd12d102ce08f814f029a14d403181b115b207d440e40a182ca227447c888311ca2084477820b0dba0a3417e84f512e501b600f8007007a0164018805f0ad6159c12682ed13461a5c01386bf021a01a607d84e51389017e02c8031004e00fc01e800704f6007414d86bf01f600bc5eb805f00d22274441831b0ff226540bb8bce80d3059401f830100ca221c43e88950fda129c36e80dd02121bfc034833105ba0b3c44b868f110901a610782031126173c43f4065847604ac06e806d10221ffc130825d08bd017e003829b01f6211442a829b0fd22f5c42d823b004a04aa02cc05900be0d0400f8039000e14ac0b9405980be0d0419b8059004e16f401f803d003e0fb42a8855b148e04bc2fb811b0ede19f404282770d7e08ac24581dd226a019403480a1119e234c3e480230f09028616a872711fa2282034c88105aa21f2032c98d01a6220c4408887108a22543e1882f04fa0c044fc405f80b2009c2de803f007a007c01c856700d212c43b7811106660b2c0d780a1065a036c1f68a4706521afc245812f226a017c08b808500ca101c2ec81dd01661a3406988831102221c44a8897110a08b4253872e81a7021419c80e48167102c2b59135000e108c065813880cb02140978a47003e12c43b7803f007a00e42b580070006159c33f80c103ea176420185b700ba019421180cb0086034c15f80b302ea3182032c03f0006017401e801f083a1a340dd897d04461574080806510bd045e02f80690222007c2588027066600e40d7832d025e1dbc02c8a4706521afc24580a101b600fc01e8003081a102420285ef018207d40528117083a1a344be812102de0f440ec8b888243220c4438845112a222c44b87c305fe129c36e82d107e9045e2b580070846032c120405f804e007c03484b10ede04440d7805900720cb452383290d7e122c1999135000e028406d82cb007e00f433f82e705ca035c20e805f0b9a048202fc12f148e1dbc01c80030ace26342da804500be04e4060804314fa153408b814a8273021419c812f148e0fb42de8567080e09dc2ec806303ba04e4072c0e504fe0a3447c41399106221c42288951122222c2538165060213bc4b740e5931a26e42f4879902723f4c07281670f0a0a2c12c825b1de9059e44e8175119d0396739819d01c904e65628b4a825f00b490a80a704ed0446013811102331b1c195411180d2044408c4121881a10242e785ef0481046600f810d8962043400f406980b200f400f800701f601a44e284ad021b14ac050c027003e1dbc35f849280d300741524059804e1b1c00f800700d2422402c80d480d300bc1c1920280b3007c256831d004e00fc01e80390006159c838806908961074050827103260cec23d832d01a201642ec810d202e102c0444059807e007c18e907101a2009c02c8589007a00e400185ef081a01bc0608b4f202e02945c98b8917162e5c5c88b9906ee19da086c03f007215ac2b385b70d7a25b2072c1871cc103462038403080a0392050c6bf004d01a600f802700b244d432690c3003d01663b7847108e6064a013c01f2436009a018c01f0c9a2cfa013c03f003e00e40038003004e14a4097805900ba101c19684ad096200c406a89c515ee0a649264031803e009c2948039007e000c097805900ba101c19684b100be001c01882eb04e900c602c8039003e009c294803f000604bc02e8407065a12c43a880a1011a001c01e80fb095e0d6c034832b01a2068c14c9241051202143e086d90c6e11c423680310476043442d80dd11cd00c64418845112a0374018410d804a2dd45dc8c0e81a3009c01f8003025e016402e8007003e14a401c8407044101a602c8039003e009c294803f000604bc02e8407065a12c400384ad00d1023603f81f880b301640468af703ed023600f803f004e04bc046805900720d6c294856b000e159c06880d70962112c196841d080a16dc08686970d7a) (q (ReplayFast.packedGroup 6 0x6ac021808f03ba481419c8085008a306c0078ea4808b06ac1b7804510fa0b7c450404586de070c7468bcf1cc23a040e281bd06f2216c48c87ff030e147c32b404383562d7403680851a82070c675404186de153c2ad84db096212bc00180890056068c0d5806f008202940368b9503862e22020c4af034606ac2a7855b09b600a690280850619008e013803f007a000c02c8029004601040218b29008a103490a805d06de0d6c02d86710096017c42385c90796222a02fc92910be019c3e8404b838e012a02dc849114a019c3e2404b8ce225fc1e58928808b00e402540438082007c01c80788083007c01c89dd0046154402f86bf0052018c01e8069202e1b1c1388277004e00fc1938059003e15ac003836f0b0e103c245849301723f3c07d80450192032c31940238052018c02d8059004e00fc00f8039000614a41968327080e1014201805d005a008c0fc887f113222ec46487c70b2e01042e4402388060d6c2028587080e00b4001805d07a6010c43e88a10f8a22b445182f7004615dc4898c1a8087161c016800300ba19c40218587005a000c02e88870f8620040c1809306fe31ca021c67106b6010c48a80710f9d010e17b8a8906f20ddc0e08b7e8053016c02c8027007e007c01c8003005214a41968327080e1014201805d005a161c1ad804307a60f5c04c4043880a161c203802d008607e443f88c9117215dc04e404388060d6c2028587080e00b4001805d00720f6c021887d114208743e240438b0e00b4001805d0ce202840218893110e1f0c444880106fe01048c4404386b61724423804281430d6c2c3802d00060174091804300e2165c3ef404386b615ac2b385cb043a1f42014c01f0052010c295805f80b60164013803f007a00e4001832d064e017c205802d0b0e022405a81f910fd017e001805f0162023a02fc1f9019a2262021c02900b60164013803f007a00e400181af065a0c9c2069215081202241ad81f900bd00a600f80390052010c03cc40913b9010e0148059004e00f400f844d0072000c29586bf065a1b1c205836f025e161c060848b01723f3c0428b931a5642bc68e402980b2007c01c804300f214ac35f832d0052161c24580a10172034c34680b281a7009c00f856b0ace438c34b40b9803a479a059d0a9004d02860138695215101e6001803d008600e4060840d0095010e02c80390096009c01f8b290ace000c01c80a10d7e17643639017169244f4138805d00f222740a1813d008501e603c8c848143000c90a840d0be60dbc1ad805d013302cc03680798382070c618406d90fa228404e83d109fd017e001805d10fe226445d80710f8d016e02c8027007e00f400f80390ad6000c2b381dd00be02e4047805b0a56176419683270d7e485420684090be60dbc1ad805d0131016e00f803913ba000c01e81dd0172023c02f807900b2009c01f8551064e016c204840b0b0e0dbc01680b510fa0284445405b800601b402e80ad081a0d6c02d868880db0d6c03640b980be077402c8027007e00f400f8039000614a4196832704aa101c201805d06b601b400f840306b610142c38407005a00fc001805d007a09540138529064e15ac2b383d30d7e0266059809901e2062c2e540b399ca32146738b8906f2228204cc03f0386135c43e8c29031e03e202fc1dd00b200fc01e801f0072000c02f852b065a01a42038403148e017435f803d007e073401681dd004e15ac0f281b1054e0834037868f054632ea034c5670bb21034052405f803e14ac0f2805f03d6009c01f803d00720cb41938ef7038621240e6806b080e229202cc01f0a56016202fc1eb03a1016601e805f03ba00e41968255004e00fc1938059000601a4203840300ba0d6c03681cd03d609a40e081c71d5501b60ee807900da02e40e088a3074603c2036cd4909ae044a034c069007a017c0ee8039065a0954013803f064e016400f844d06de034c04c80b30b2e01b40ee80a500d6102c42f4099803e113401e803f004e016402f8039065a0c9c03480d303ba026405281eb081624a42cb81e51ded026600f844d007a00fc013805900be00e4196832700d2034c0ee82550132102c49485971a02079c6a4409980b200f402f81dd00720cb412a8079003e009c01f832700d2113406981ad0412176c0f083ed081e1f4c02283bb006e0264379879701ca06ac24f802b0352043c0648137066e0b040fe89d081cb24642b881c30bd5034e1b781dd04aa212445088a500d616fc6a48d2f01a6102c3e280e51a420d747e78427082e34e2072c37906ee19d2069c35b11460e746904069807a017c0ee8039065a0954013803f064e01640c4800301a60394202840d06b60dbc052805d00f201a445188a5128e079c07b4069814224a43e98069128d03960ee82550312000c43988ad12660394203835b00ba1f7c034804104d1039649f806b00f20dbc05040d383ba09541df8409081624fc456836f014a01b6050807880bf007c295803f00be226402c8027007a00e4196832704aa01b4205840d080e033645d88c9117a0dbc2cb80b381660f2c1e68f7681670284676406d84aa226403683bf117a02941b780a119de0f2467340a18142070c69640a183860f246a4406d8f8e22640c4800300ba22ec020826906b601a6020897f1862463463a405f80b208640fb4059807a) (ReplayFast.packedGroup 6 0x1c2b584bb084a108c25680c1003e00e415b82b919be37fc12e88eb10aa0e241e5806711d2050c3e5840b134901460dd84bb0346030400f8007056e0ae466f8dff04ba079402888bd032617541e581428377030415b80c1003e2af20d7c1a1034606bc4c981bb037a24f443780670fb60e1403588c6837b007c01c8bc08377068400f80390ad6001c0b08424835f068400f8039035e13842a38521028606840d180c1003e0adc15c8cdf1bfe07941e5816f013a22f20d7c1a10346007c2b58007084a202c43780dd23b223d20d1c56b000e26648f68424834348440cec01f03ae0b1c0038003032e06564848859032a13540cdc4d11a7e05046e54195803e0b1c0eb890902e603040ca84cf19aa284c6b0419782e6030400f82b7057206566b68a1319bd05ce00f81d701820b1c8378909056e2a420b7c98b04ba095c4e4413980062884015813882cf000c19b8229144103060b3801f058e15ac00380c102e6062c0b78721032a131470141958ad6001c21184ad003e00e42ea87450715062e00f80390a4613820b9c0c10ad6001c00f816f143e1c820b7c16702de3f04060c18b0182005c0b9418b803e00e40b0417b802e05e2060c0c102ce007c16380391c0213140b0c52509c10306060913502c2007c0eb800f02e505e600f82e282c3059c00f82c7176a0584262416f899e135470240c1803e03040b0d13503ad03060b0854f02ce00e40019135220a05cc009816f1c0a380c62284cf127a0f241e58e0b199e027c06081570a5a05e46ad416f82ce007c163816e82f3116c4a8417382ce007c16384c51bb1058689a8039003e13840b0416f813205e20b0c167003e0b1c01c800302de38146ec84cf0026242449e8981220a380c1e58161199d05be0b38169803e0b1c2624161813e473c0b089e282cf007c01c80031cf638440098017001e32347868bfb226a441478d809903ae3f0449e83c907963cc468b809f239e030429987eb02c30cb4053c10f014d025604a80fc82bf12ec53b408b881a022a0a6c25f2305052e00f9154828b10d455f872106d9050e0a182b7057a3c6a0a1ce03057238ba09dc0bd083d04e619a81a6814f029c015413583864432097c483049104ae00f80608247184426c859a824317e4897411f8c220cb41a3847b0849046e1e783668233005c8584117802e29ba083d1210e72041a089ca0d02230af415c8e00821b0434009800d1791043662d800f16f5042e00b82aa821334240f28eb6820f06542be41018cf21c7c25780fe81f3447c90940f582f608c2078c1911f9101d60878b51005e089403a81a9066a057a072c2b91f8d035e21e8b8481a711347e240cd88b603b2063c01f0b4102e61d5835e816b14b44f940b385723442058c537232a02962c582c88147194c31e40a1857a284204ec1fd14a5026626884d51e4d024e5078df0811b0c7c1d8832c80f3070c4fe4071801e2e8a036c1c718cd009e12e802680d301a40518cf880d307940f58ed080cb26fc06b403b8cc6193c188803a80bf007c1a58609232501763188635096645e202dc48923a61d540878531012901660f68a5c80af126409a4053a11e0a72027c043048d012e2c590068087036c53c40418a6604ea01fc001138500f600b80568063002489440298cc6181c31782ed1539009e1308ed48047381c12e8df4803f00c402080270ad6007c01184af095a18cc01f854f064e156c26d84b10ce600f44bd82f500de00a201ec02b15ea02342e885828053068c17a80288063009c00f8023007e153c193855b09b600e4018803d076e22ea01ec01f004612b401888c109e222e41a884b10fe612bc465828f004e185433981070036009417a887e80630104013856b003e008c25784ad096218cc01f854f064e00c414c82f500562bd411285830b9a2c62018c03d003e008c2588031095e125c0138615007e1624017804b08e211cc3c881930406013c19c80850086211444a87ed11060c0c147866101ba1e9c6bc81bf21d9010e013803f0046153c19380590406007c25884af007a014c012804280b306845e7405383261fa403287f8809f008c00f847108e6064c01f84af0b121e44258854f007200bc01383270ab6136c001860504520edc037805d054e0c341f2831b1105012e025801f004612bc2b58027095a18cc31784b1007a001c35f86c70d1a409424880fb052209c2025c0230ab6153c1f080408087007c01184af067200f42588031004e15ac256862f092e185442d89230ffe0c0c14786610f4e1a3c87682cf11fd0106013856b003e008c25784ad0c6600fc2a783270ab6136c258803d0ace0dbc020804300c6012c0278589005e2d7402985d90215014e2c4889911961fcc45c81e910fd013e00f803d007e008c013854f064e12bc2b584ad0c6618bc35880410ab60a6411281a90656160c3638b12809700e400f80230ab600f401f80270a9e0c9c257856b095a18cc31786b10082010c031804f09b612c400381dd03f2405c10d80c7249a1afc07d81cf0312014c025897700b21d0c0c18dd680b3060c6fb404b809601643a180171e0901660cb8e791ae20994474404b9d6e011600b8e588087007c01e803f0046009c2a78327095e15ac25686330c5e1ac4020855b0962010c2c1858917ae089c08c8b128087136c021802f05322bd2021c36f0006))))) (q (q (q (ReplayFast.packedGroup 6 0x11a04ec6490085011e0238051003e0b1c04e8a730b9a22dc104890c813b010c02886cd008e008400f82c7000602743f5826f011e0a4c2e788850426243204ec01f058e240c0218051120e127431b85bd0042018c06d809c80df0144010801f058e173c03d890d042a1f32023c043003e0b1c003800323b21924483890f008e1fd40e587eb01b6127402180510c6e16f40108063003e0b1c0378903013b23fc28d836301d61ddc234406f808618dc02885bd003e0b1c2e6890d00de23fa023c01f058e010c324890f23b2241c24e802100a21b343658039000e011c13780fd013a0474406409d808618dc02885bd0042007c16380030bae173c4818089121a132c1f988850ece15d48d74047800e000c00f82c710b2010c324890f23b2241c31b80510b7a0084031827b052a0a4c0e58047110a027418188b70bae173c481890d07e6063204ec51d02a61c4c37d87ac8087007c1a180c1003e0b1c2b5800700862b1c18a852b0a4a0dc4483809d0d5e1094472821f03f5010e00f82c7000e000c42c80510042030401c88b7011e021c12a83df0b9a0cfc0c592070daa243424b890911ca0cd419b82090a32032402180dd15ca12c43fd40c9803e0b1c47288b7060601442de802100c60304003800302a61c4c38a86fb0e5207bc128817f110a132c0d388ed0395014600f80c90da203240288021003e000c29986d3062a023a064c0510042000c06485330d9e139c04740c980a202be010809b803e000c36b88750aa9014604d8021003e00e42b580af01922934539852f23fa0c5c12a832d096e0142064c01f0a5e1b42057c01f1495027600391230325026e295801f058e026c43a88b68137007c8ec81dd0042007c163809b0ff612c406780390006023c12a85290659026e00f8021000e041404d80fb02aa2ad204dc01f058e23940038003013603743f588588137030404d82311ade0414060823f1b2605cc00382351911026e22681e7003e374c6be8d67002e36c482b91351b890216060801f0261011e0038003008e072a037c3fd0ae646c2028c56b000e2c5c327801d062500860798020808f241c06f885880430084023818b00a2007c16380390ad6001c001833f24220684392921d084601bc0dd819480df15ac023818b000e00e4010833f0e4a4874211817300a20684060801f058e097403791d9032e2392037c00700a2068490880c102de1df45464021808e062c02880c1003e00e42b580070aa2156c2039211034202743a2806f0d16008404d872102de05ca010c02b003e0b1c0038003037626ec0e588ff00421f32037c051008e101c01584050316030400f82c701a2160c057806f010a26ec5f08a13172502762a880470316007c00381ff013a1754368409d82e6011c201818b003e0b1c0b088b703ce0272028d2110196011c00f82c7000e000c0c580f30336216448488b702ca1464181819d19be05446668ae7099e130438781e720fe336c02881330192334c1f68407080a23fc3a587cd121a0df41bd8674833b03cc00f82c7033622dc023820d03ca101c0b980510191066e02380cb033603242018161803e0d6c0b081128337007c023814f0182014429480070572065c66f8103049e442a0b0c01705c5053e060801f152104ce1ec83d3019103ce023801f14e5032e02380c1003e0b1c2b58007056e03cc0c580c91212100c47f835b1202484428288230196108c862890481e7007c16380470a461314023805102e6001c001801f058e030415b853110b2148c48485290336040c127910b09a241fa064c039065a0f8c258837080a315ac00391f8808f0584023801f00a2050c06082b919be007c171801704f2044a028c0510a8e0db429684850339014602380c1056e014400f804701820ae466f83cb06de050a028c039003e13840238051018224f40b080f302e63ff437a82af05520ae40cb8b3319be2cdc06d81e5098e12f445e801322e2218c0a787110e2e3f54099882d01920c5446b81f5046e080419840f38072007c2708161127a011c060856b000e108c21281a319be37fc0f288bd00a200e400f84e101e6001c2b58425008e476456381bd090206ea0d1c01f000e000c340894323b242f435b822d11ad058602382b7018104c615b86f4808f007c01c8161000e000c00f82c72422216448180510072242402384b10a560cb409888b700d6068c36886d70c8e0cd419b83891202123c204840b0352092a0d1c03909620cb42b385d90c36277c2048885242a0f441ad836f11fe13fc5c941318a56001c00188591206007c0fc90170b9e2b1c18a85bd121a191c89e8131121e16240d187cc808f007c1638903120e001c2b5842512120db4023836311fd068e442806707a215d433a40f38ad6001c0d180f3084901460d08050813b007c16381e5013906be00f80390a4e13820d0c01f000e484407e91d901f505a6060801f056e0ae4729409d99b613146a84051803e0b1c01c80070006068402881cb013a0584484409d803e0b1c48180070006068c42c809d0ad612ec2128169037e239406e84c5035d06fe00f80070ad647642124169920622dc035801f199203748ec88e4813b12ec0038003003e0b1c0d18859013a239406e81af02d2360c89a80171b6d06be0608007009e32d41e585d51abd01460d081a3035e06ec028809d037b) (ReplayFast.packedGroup 6 0x376c6f78a3d000603c40098cd1165e311a042c085013502d600c8df6810b005c001858d069645046ef40838116020c05a8083010a030400b80c99bae37946f38dd904be442c3a98a951995030604880b59c3a376c6f780af8e9e380204dc0170139024600b8dd722d63762042c085011737a400b8e1e810b020c0458091013600646fb8e47010a442c66c83dd0829027600c8de2813704ac6ef8e351c0a10a40078bbb06e22fe45938afd056a0694080408b8116024670a812b0101022e04580191bee38cc87484511ac9022e001812b1be6377c7da8e05038210a45618c4b165e3352041c003069601f485b808b01063942045c08b0032391a045c0191bee378c0f38fb51c12450c0ba8180810b37dc719826521d23592041cde91bfa057472540818032386203fc449053901f60018ad680f7109c3ca401d80060d240878fb3017611241af873701aa0bac00e407780060d24224909306be2c3c01482670a1501260248b5080df2d44037838280b72d441c1805b00df089414981a880b7000c805905f17de121403a405780064472028c0030c1e0d3405f91e3188615bc292869322e5013e001856e809b149c3aa4007800e0dba021c48923a6016c0418754808301041e48de480832c9c328863a807300e43a98417223e376a01cc44d08b6355c01c804120be2eca020c45b0072355c22686150ae20dfc1b38b2b0782379450280ff1bae0ca408385630c9d00e66ab824f1bae06147f0818907062eca016c35907124642010c3cd226d007e1ca8fda803b1434026813c800f11ac1ed40038042000c003807f0086077403781830312063c0168038800f001c127801e800f01bc020800303ba030400390350375001e00e800303ba01bc01080c1000e055c0818487219e143c037401f800607740c3806e803b010c00181dd00de00748cb801e808705e4020401f8082030400f82b7155900e602080c1003e0adc5a3401d803a062400181dd030601ba00ec039003a162201cc0af0072010c0278a470659013e001802103e6001c2c484af0cd212dc13880808087000c01080af03e600e4523832d008609c433485888087000c03780410182010c2578669096e1abc0b781ba8087000c2e785848007008400185670086013c04785d90a66026a027c52f0082014400f804f00ee015c0a14077803e0104171802100720f6c5a180170225015e00f8041078205a486f898906c201f41f080e1022501460208021003e0f7c03e8b230225013e03780430082008400f856705c6079c0b480170bb2044c1ef8b22808f003c5e140438082008400f80390ad6000c0288043008e0cb403d81bb009e023c0aa805700ee1fd425c807d063e044a03ec17b0081015e0018021009e010403d81bb011e00e40288047065a007c23a8342809f010403d81bb007200840288047065a010c03e804f08de015a03ec04100f606ec010801f02aa1ad203dc03900420144023832d0086010400f856b000e036c0b3808500f6050c90e83dd2432062c1b88589084612c409c807d009d021606d802100061fac047407b8072011c020801f0ad6001c03d844d08b6461c042407b80de0d84060825d01b600e40108051008e0cb40218041003e15ac003800313fe03b40c4813f011e013c02b846d02c62d6c0c9802f0b12044c47382b7162101be02080c1056e053a027c02100a2010c0238003011e0f0402b8041003e00e41968b5b022601ec25880c1000e021403780fb09222994549814f009e269c0b4406f8042014402180470006023c1e080570082007c03d844d03261ebc037407b80721134020801f025e01be1b5814280af007c2b585cd149a1b42023c021000614cc297808e8087011c29980470042014401c804280a3000c202808a808f011c01080390006023c04382550452413c19f801f0a9e19a436840478042000c02385cd011d011e010811d007214cc021c32d095e007c00383c506850106010801f058e00e42b580070006014402180470d961b34020811d065a015c48685cd011e1fac23a83c500ed015e00f82c7008615ac023803900a21b2c0108041023a0cb458b8905092e239445b82ff0c6e018c06080070006159c2ed82090bb2062c484842302e609740bf888500ae1f3403e822510b214640a980c90e26007414c879f121e17944684057803e0b1c02388e50182014401080410ace176c2ec856b008600e4365811d065a2c5c003818b084605cc12e89090dbe24143668637000602440b584011442015c23a89068083010c02886cd0d96007c163804711ca16f40108063018215ac00385cf03e2243436f804100ee007419582cb016a01bc03d87cd02d60274065888504fe1d2412c81af084a05ca065c1a9034e15c4093409d803e0b1c01080510082175c48189070b7a018c04e40b5803e0b1c02885d712060104483851b008e23942de802100c6001c00188590602038c0a98715013b1da407588fe8083007c16380510bae240c2e7890d07e61b7c02186cb008e239431b802100c600e400380030c8e243c141804110b2059428f830111fe051c253879b0f4a1c3c3c38151098613844844041803e0b1c0218647121e01442eb89030b9e24341f986cd0d9600840318039000e000c3f5804100de01ec05a80db09be1f340e584951212003c7fe4047803e0b1c04e890f23b2)) (q (ReplayFast.packedGroup 6 0x394a079cddd1bc637940f383c921bd03be6f08e3d02ba38fa061c059005a0d240618ddf1c6238140c8818504ba3584512800f17760326037809a818744d40164091a20a00b203bcc510206336a030c0bb0005016603b8061008200b402c8091220a030c05880c8819f003c5da40c99c9a384472a91c70e8605fc89240c38192033c15c8fa9018647ec1e08b450a6d033e0648e0300ea382c162839500960d7a064c013239a3152048c059069203cc82d84490052142c587407780c20104016805908223ff46ec80591bd603bc03b82c31bcd01de1c8839520b501661a4860d018e020c0488077220a0324067805900ea04f2067c0bb04f201d466d80df00263142064ce2902ba389a061cf951c9d02466f28de303ce437c03a83c106de3772030c02d0082018404891351c7638140618e370d42358419280c900f238ca064ce3b00f604ca061c6070186032c04e8e34818738cc0cc80ce812344d46ef406186921834063808300c244d404840618692031c6ef8de516a601d46ee402d805a018406180c91bb638840a38e008193005c09c40c380c200b406480410c0e030c6ed8e211c2e38040c88a0b20b2357422683251c263eb4127864f20be19442bf8bb6818701043038061005a005c2088deb1ffa376420c8427018629da09cc4111ffa27c2064c02d00c201040648ddb1c42380409c81479c3a08fc117824f04ba41646ae844d20be44fa09cc1391c4104f670586a11acd04e69008427161e1a646bd40c980c200b400b8deb058a0d5c9004061805a01040308e211c2a376c064860f069a040470d81e7022606da030c02d00c2005c6f58de3073a00445d98dd901de0e3c1de8fc7036a0f040ee8ccb1f3a10ba030c041002e0182099ce3500a6388a030cddf00c2377402981311bc901868748d5702622a5c6f2402d80820184099802c80bb06440e18183030a077c0be8461036900b609c8e19005a1afc02e4139805a04e470b8e01002603c46238cd11416357400790fb176d04e62c6860d00ae384c35f80751c3504ce0208061002e00b2001c0031fb904c60018c22825f000c3b64127800605c208ec003165d04460018ff0820f000c22b410380063e5a080c003232503fe00190b681fb000c7f340fb80061d02079c003212503ae001900a81bf000c836400b8006002a02cc5011f6a393a016cddb01be37840168de3073a01646ee8fdb01e5016609680031bc60d2c2d08de50bba079c02c81b319962cbc217402d81be03ec6f0841901d600b46ee40eb80061634306911c81bf037c0758ddc81f7109c215829d1bcd03ce35f8de481d71afc03a8de481bf000c306834b1fce32446f1406180c2034203ac1e707922bba030c0410006018406f834d22a601d400b805c81bf376c00180611bc60e741a691531bca2d4c7ed8ddc81a32a2c70a40919c66057471a408b80060d347f8843f21521a445874075802e386202ec15d1c35010602e8dfd008244141ae8df1084e03443ca8df280bb010402e80751cae44d40588e3880eb0174020808b012206b40588e110e9e3952037c06f00e902c6058835c80eb2fbc82f852d00e9024602080910115034689a8040812306b489a8090819f03441c840cb80060d248c9408b80ba022a048ce370e9e381202ec00300ba01040488fa51c724414716835d04f2109c66e921300262a848368c528123010402e8091220a06b41ae842701961d3c83e8e0281971e5471540b595fa0e6459340919f4a2e6c8e680de80bb0174020408380060d247f3405d9bd201746ef910520fa377202ec0cb1bd10106020808300ba388470f84d30122384a02ec0831c3e37bc0208ddb1c2a02d4709805d019e385a02ecdef1c3e38846ed8e0100ba032670c811121b1017612f805d019103460e182970b3d03260298e1a816b02d470b819122b243a46ae40b59c02097c1b8844d08fe18fc6ae8651246a4562058c427240102be5df8bb5013b079c1de409188b24162041c0910105026e0018fb2812301045708017011737ac8a291831bb102160018090810303bc0db407b85720ef40da81dd037202c202ec185031209cc328863c80a7079c1e485c6808301ec02080531bde376c02e8e1680a7010403d808100a6010400b8de1013a026c6eb4053808201ec02980819bd2390c6fe805d849e3eb2029c04100f602140298085049e020402e80b48103000c2c680811be60d348a04081800616341278081011615ba048ccd31f2e3122045c6111c0a449471b408186960d347188e2303c638da029c053016a093c02ec0191f5a38f2029c6090d5a01f402e834d195e014a020c07b0116010470f8ddb010237bc70f80eb015e3872020c083002e00646f180eb0122377422c804106d5024604880c88117034404540eb8006018430486ad00a60c14661827081bf004c6254007800e0dc203dc07b0115020e00b8de880f7020c03d80dd9bae005c6f7409d9bb637843788ddc80f7034403d801721de380203dcddb1bba027422c8a0100f60a72068c00301a23854030808081a3005c042c003010a377a065c003010b018404e408381060214045834b019637d46eb8def1bda03446fd807d0169034611f861e8197032c70b8ddb019f06448af8e008197005c04d8de08183113482f409b9bb2097c1a580191bc601f40518de6810b022c04180851c2e) (q (ReplayFast.packedGroup 6 0x1d440098c80819300fc06780c381860324520801c8193030c01f80c91491030e01f80c301e64414701910501b2037408440f3807e0074096909d1dfd036622e9098818700fc05c9105163d02e6096865a814f2fc41a480d91e42031c053403f807e007401a80b9226a00d400b8013003a00fc05c834d020631f452b814b192d02e600980b906920d740818c810892219465340b9802e047c78040a797e23c940618d9c814b048c3088747014e02e204dc033013501d64328f46807f007408f801d2212007420880350026005c00780f3007e134463e8bed013e01d4783839107260e541e083730eb602947ce81f103a503ce88280f1823a31f202bc60900ad037607a9166814b14dc5f480a4815f064402c8183030a08b40d8817c811b07940794035806a0072024c5ed03ca190201ac035017a03b401a80490222005c04680dd015e346a06ec4d1025e03747d18a0b00122a8c0638a7081bb002452c8b0d0265023608880dd01e200245188a4f011a03ec7c141118222343452080c995fe04bc0644111801204d45138a1d02820644088918d1e42031c7924135879614e45988fbd019104260048f15018e3c6207dc0c71f0903b601a80bd006a01240768017002603ec68d8c2f02a6343207dc11f001204bc03a8d13018e3452076c01701ba03b45098279148903b606e801704f23c02064c009154e031c5544049802e01240648d2922123462064d105213a346a024c035002e01248828091213a29141b8814104ba11340764091a13a3c02024c03f0122442453a8049149e163c7b2409180123cdc29c80bb1e7636ac06381410e763cfa01fceff22123c3a01ac017012200d401f91351a1203244328d22819344d41a680ff00463482048c017006a00fc1a680910016057489a8d1d00d2465a048c017019202441b8812b1a3e11ac091875f038601a40d940c9a26a346201ac035007e005c0079135025604d460140918256184407d8b530b1e0d7421d8431054205142fe8b1906dd00d601f86110212005c01a8091079603245558161087a3f3425d8263071905860b0814104ba293c076844d153e058c35f86a11ead058e3508f5a82c336bc6da8191231a1afc6d84091807e042401a8013002e18440648aab02c210f4210844d220a02440a0825d01d902466df8091187905860b08a4f02c603ac0ae8b531eb1058e5058f3882c336ac5a98db481930d340644035802e18440b080351556058c0a0825d01da113441d842482c744d46da808b10ca36ca0b0d135002e2aac01a816101d60dc40ae847d1eb2293c6da4161a26a36ac79f86a101163cf20aec6110eb105561a680c6821300fc00b9135021104462318b6c821304ac08487431e0902b623f8754806b048c308834d01361d1c01a80b9015a2d4201fc017007e044468d8d0d220a34a4057c349056e21947d58d3b1a7a02bc06383c91a71054e8e68a0f1a6d04be22c90988223047c01f801722123422065c391072610641f783c709e22a641b4844f200502360a08a1480930d248828111035a3da45799142807f04e401f8fbf03ca0f2c0398125036d00fe065800f025e01245f88f0f01d60dd41b7803506e20f6401f808c8093032c097800f17e201240a98155026a3e1a0a9c1ed079a43740a940498692002c024803482a744146dc412f802e4524079c0f30305032e06580dd89a23efa024c04906b5032e065909d0b1e004c00b815301f604bc30680dd10ca31fc78c91cd00323c4a0a9c1391dfd032e065860d002e14e409a81530b1a020c02b8f3a82ab0d2400591cd0069032e0aa8539220a032a0aac017213a3cfc7db8efe82a73d3c8828f7682a31afc783414f95563a820a3c00f17d904f6741801518c504e615b8fc68267351c0638d42823f0adc02c40f582ee3ed2079c177221903be00b80131925037678b8f7f155634c2067c017142d032e78a8f7b155634ba061c18f22b102e605f811e815f11245b440918c1a10f48088fcd08da02e41a3405d85720162028c48100a1016607a81b4808f044c11940418226455a01cc033005b02f40054023879209141c9401d803a008c0168039016237fa01cc01d005a44d46f9402d803a0372011c01d008218346eb80171bde0d2404180c71bee446c6fc401d8186104402c8041003a00b40eb8091004600e40118191008e017450580af20b2113432c8d6916e20612057ce5503063ea40d890e080bb064470884cf0306077407880130726333c7cc8c44808f011c011cde11c823914703823f099e08bc12780231ac6106c226905f001e2ef2016c0c3003a00b4020809100ba00e435f860d010619fc0c88183028e27bc0c88825238e393a02ec02d0082183404180590d7e03ba00ec0c3008200b402c8607012203cc20881d7027204f400e80cb008e02bc02e84cf2402109c15c8a7680bb2ccc59b805d1c9902be7088e09099e004c0788743072627ac622404783220b1c0d58047099e29fc15c80ce803b02bc00e8132815f02bc023413d882237646f58ffd07220ae47ca8de5019646b46f141399c4a391470384cf057248dc7ca8e3f019638f4557813913f6037c62640f38cfe020c09780ef01e604f40a38a0b003a20946b3414796422c7402e8e08827b20940078bbe815f003c05741399c4a39143228cd68073377401c8de6826702c47178d6d161a) (ReplayFast.packedGroup 6 0x1ba021c05f006a3a62010d105213a00840038e71002e008400380908043427401080070086047c73f4043800e10a408e811680430084021909d000e3c9c04c80a68087015c010909d000e005c72f8ce91d4601d46bb8aab00863a8203ac25d20c1015e0038057213a39fa02bc021213a001c780800700ba3d2a010d09d00421834003834b06de03f41e0811501461c6a010d09d01f60dbc1e0805706e212143bc80070696008473f807501fe02d438d4075800e0f9c03e80a0804303ec02b8779000e0d2c076802101fe3bb405a8c1e804303ec1b783c100ae0dc4242800707ce01f477380751dd2008467e407d869601f409040fba13a001c0518e9900be397a051c017000e045202bc00700ae0dc41b783c1056a156c29483e7095e2c9c84e871d00eb43e408a405781f6427403a8057000e04d400380a31aee21946e340a3800e005c74f8ea101463a6203ac057000e024484e800700ea39fa02bc58f00ad03ee00380fb0266299409ac0171ce104ce07d909d002e001c75090331aed03ee00380fb006a42740038eca822b3b2c01a8e7e81f73a1473f853919c903ae72f80171d9502866748e9d00423a6a003d0e9000d01de00b801518ad001e5a9800680cb44dc73140558872166c28180648083070c8464003817a000a003c00715260102003d105000e01546c28da31ab63e5415e8da9006a35c202ac00700aa3c1c7608e0b008203ec01a8e7680ab001c02a8451008202f408e80ea80ab001c02080bd023a0282003c00700aa36446e88fb71acd015600380551ad6295c6ca4055a2d603d2003c00700aa39445288efa80ab01541f581150082018c208834b006a01dc7424115a3063eac15b8e5280ef00547db8ab100ed001e00381150ef63bf46fe8123857647ca08ac45104c240cc8c18dfe800f048c00340fb9e620af48d28011036a0e541cf8bf703720dcc6434007800e0102073c39f234902b6744801518d5013e307804e80832d4c89a80ad022a03ec020812306e243a4226846b08ee0cb41b7840700560414073801c822b338c00b8d0881cf045400b80e71ae104566cc80e78282039a056c0fb0082052c0568115021200d4097c01d1f6e33ca08ac01d022a005c0348976822b045407a8aab1b01045608a8a4f15563ac208aca6b1cc9044672d801318dd03ee08880fa80e301c4855404196a60102056c47f015a417c85d8382808343a40204111a24e0444086c10d002e42ca088c11115563a1c0078c068223005c0088aab17a904360a38e6c808301040868cb7002e441465e410da20a010400e810d19c633d467982bb22ad04360208017023e3422084cce1002e33e207dc0fb1712005c5c740fb801e004467240f59882361a075cf0b002a322a050cc6d002a453475b400d97d6003463d4041808202846b88017220a3662050c0a101d603946c140eba20a005c5558db48143030c6b7404181d6010488280f51cee028473d40f5802e3c1c78680a181420072075c041018603ac75980f394d60072075c01d02820aec3b140a384c2028a020d105008203ac786801d02262f9a075c0171cf600740a082bd0ec501061a580eb0082182c080804704c23a1c7af80791ea501060208e871ebe19647ad40f18026326a075c017003a050415b91570ec63ad2021c0bb008500f601e810c819f02ec5f74065817a019205ccfa11a0102be26a80a7857a1a1a037c6e10d7e414202fc03500be3a7402d8e7080bf01bc01a8e7100be33a40a7834b018d017e01a806f06961b84226805f018e3a8202fc0351ce201bc12f90db00323a7c02f8e9a80df00d40378e7f1d16029c5d88ce8814f00d40378e7f0216045c7388e8b003a0adc0db81dd14123e72037c0351ce201bc02d8e9c80df00d473881271d42097c7cf801c80c3006474d405b94ae007201fd109003900e61a68038806b01bc009801700c2016c01f8035014e0d340578fa5019d02be05e80a78026005c05c80a7146101be057806180c201bc02d803f143a02f407588251e4103ae0c88009018e45647924061806a01841a68017002644d406cc10318f9033e0818c928173328406f8f4280df016c513806f00c20d3401a8013020630ea037c061002600d41a68017013644d463e406180b600d40098c8101be0eba02dc01d00c22944030805b007e01bc7038191001245448b38e0f018e382a037c06f14820182037c06100b601bc41280b9220a454408440b9825a002478380c722a23c2a037c06100b600fc70380d901ba01ba030c0b9015e018205cc06100b600fc08f89fa80df002479680c71e55018602d80b92212292202dc0c300b600fc01a80610692004c037819122ce45640818c8b0d7e321a037c1031905018602d803f002e3c0c0c891671e0606440c2826502b5016e009806f00b60184412803501be321c83e86bf191501be030803f006a037c0098c8280c3016c01f803500de004c00b8d9918fa00cc007800b17da0184785882502a101be01f80171e05018622c836b07821d448798115245206a202dc03f006a004c0078061023a30ec02d8b7880c3033c1a4800f002600fc01a8061020630f2030c0df00c201bc5be40cf8026005c01a80f11dfd0326268801c818b427400e4043808603aa01fc03f0187047c00e40a784ba1daa01fc0c3007e00d451380c901b602f4053835d018a)))) (q (q (ReplayFast.packedGroup 6 0x75c83786cd01ed018600e802b000a16f4076834d069600dc00d8491032607ec462809500c6027c030409586960d340fd8491187e02e40a0832f10d9022655c80090ea2488c04a4061869a0d2c24881fb0fb223cc103809705fe28e4375402b8bae001607680050056043c030809f01d60f043f5808881d703b41a68349003a0e4c26880ea805703b4015809f00c300c400b81f9069607fc05c834900d2018445f40f7817230fc0ac887081db03b487d80f681ab0d34004834b021e0e0c08480d50e120a4c01580ab035103561a680090696192c01580d5015627da084d05f21761d52050c2b704663edc05040f781ee021c076c03100ea03b2043c005013e1fac04340ed81060d340eb801d058e0adc485834d069203b207bc1dd003a25dc04140ed802e41da05cc109017233f48848ccc80cb03ec07680651a2d03b609180fb006202e400b80ec8173333467b800701f6341c07b810d01723412086c2bb1f5200c205cc0fb1a0e13541a6860b226a040405c8cf881ef03dc86a40fd880e2d4207dc0bd00ea001c67d8611029604cc68140f380a62ff2077c34d017a01ca076c0531a4d038e0298db681c339f401a8f4080e7005c03940d99d1a00d47ba40bf9d6e1bc476240b580ba020a056cd8b20fa365204ec07d1b11024e0588d968117024c76e4029817a10fc0458028813302f409940918392319a041c02d0042014c086407380620054048402d80e6005c0398031010600cc6ec8a65005a39c2041c0fb00e501ee018810318d501ce039803100a60234684407380f6020c0298eff006a3c345b18b5f1e020b14267801308324164278844f00e6032a041c0bd069a014c06c8e6d006a044c2bd407b80a639b201dc0bf007501ce26782c523f60fbc1e387830ec201cc1d34065857a13548d691a480771204305803b0849013605191e3090201348b9404f869a013a030c3cb079a3cea029c0531f4a014c01a8061220a00fc745406180a600d402d807b007e3a84032806080f7014c01a807a80cb0384362806480eb00d40184053a26a00fc04c8075010644148e6805301da02740098ca480a73c840298f0e810701d40708065035a0d2408086cb0c2501d604181ad00ea02641a4803f1f123c7c7c58f6304f21a840608d371b86026c65140838132070c01f801d141e423479340758132031403a80ad010501d603a8f1e815b070c846801c814309746c04099813202c47fe81350d0d02667518ffd220d020e00380fc8077181c01d408181de045a03bc115015901c608c807080af01dc0884043800e015a018c0830062010c674834d010218440038ce70202016a041c0310102010c674800719ce016c1a68ced0032031c6794081806202040218ce9000e339c02d834d0106182c0804083806233b4040804319d244d48548ce509763e82040c03119ea338c0408031008633a40038ce700b63384098812e810300c46788ced19c60ae486b84d5199501ce34d8682808700c40218ce514ca332a021c0312212332a018c031008601cc05a8e8a80e701cc02180c51cb901ce02180c51cde04e46ee40498ce23ed2021c05b006201cc13c80a11cbe39fc1e58043226e012474d407b824e016a039c03107960262032c31f06b900c600380731cba00c4208806500f63a54737843d23c6284c0a3407b800e184400c808280cb01cc0038e9700ca3972039c2790063001c018805b1d2203cc7374065800e01ca018c34d0062031c00380651d2e001c03280731cb9019603281550061019603d83cb00ca079404083bd1d1244dc75740818796038a03dc1310063001c0188e5d228e3a52039c0e51cdd00c603986110b1e00c2039c07303ca01ec0408e7a81c739b489b8e7480e701cc72d914f1cc501ce1a680730c22040203dc1e515560ef475a407380e60124735807b1cb101ce1e5800708223f141c783930a2a13ac8cd8a8707ee126c0f28183221a3f1c0c3807304fe082c16782f902ca0494071874d0e3203945a0406580ca396a0a3cd77000e35d209ac2bd1bbd020e0418e8e806300c409a4145817a04d2050c3cb014104d61e58fc506320e4a099d11106323e8a014c6630c1618bc014819e81a7034c54f4121887a0eca08dc0170026323a08bce81002a318208ac01700263272078c01701e103f603a8f2681db004c65440c1857215ea05ac0751ce1029602d8e90814702fc060405b80b602f4051405b80b639dc05a805b014602946778e6502723792052ce85069a040c00a8c6480b7029405a80fd01da338c02d8ce081fb39b40798ce4814b028c05a80a5069a040c07e8077002a316461c80ff94a2007207ece6d00b6396a05bc1030079029e1a6809a814b028c05380a5016d03ee00a8c58816f028c1a68103016a00741e490d50159029e051834d016a026c01e40a381463a7405a80b71d09028e05180a71ce103b67ed835302350326532801c816b44d405a8e9d22123792060c481188502d600f80b51ce202d457f8dd8816b02d400fc43d003e0d7a05ac0a3014f016c72f40a387920286064839281333ff41c9409182063172016c34d005901f606280758042001c03a8bcd000e00447a24075803a01d400782b70042001c1a58bdf10ca3e547d58c151826041c60b4075800e008400e800f141e3042010c021003901be12780c080bf0e948b7405787ba) (ReplayFast.packedGroup 6 0x4ac00380431e8239f405a8ec8808700ac021404d9cba3a5c0a68e94805b0d3404d8030805700b40159135025600ec02580611d11012e00a800100620d3403f807b0136013415c8fab18d100ee02b8030805b04ac003802d001a013c76291351d6e0d3401d80b900ba2f641bc8015029231b404d809c807700ec305812b000e00b489a8eb7068a0f2c7df8fc521fe3b048c884bb089a0e5475e804b027501760028c6d01ce37b201dc007005a44d475b8081002a00ea027c007005a04c4760860f013100ae015808300e200ac0278017226a04ac089404f9f563ea402e858b02560d34080804f0c163e42038c02b016a00ac89a812b0016005c0468d2680d306440c1801700d100ee0a2807318d900ae89a80a90256003415c8fa90056182c01d4061815e007202fcbd9000a31b202ac00b006500ee21f815f215100ce89a8056801700ec02d834d001600cc89a90ef01e100ee02880008013016c00b805b0076015402f800f17b600240098b7680bf014c02a803b069a01fa02ac03b00b6017c02a80532275015602d808d00bd00ee01d805500bf02e402d801d10ca034c01540558076000402d803500a601a4089804d030e097c6928a111eb100ee02a805300b6015401a80050002044c877857b1f52326c01d8c9880ab001402d805506b60e5400e855300c1015602d800518de154c00e4029838e017a011c007069a018c08d40018046001c0148e5d0052008c003834d0002004c7648c710112022a014c023005201c401a8007069a000400780f3000a014c00389d900a901c60118007069a000403740298046001c1a6800100a6046c0374023812603fc01485bd0046024c015807104f2007415b811f140e06dc1198231167a2ce410182ff03de094c11e407180ae01c400e40298186016a011c029226a008c04ac01700b5008e0118ed08127024c00b803100222e7400a80948127024c89a8d868127024c01a805d01c502560028c3880df001c208808f00dd02060088bd8805344d400e8029006201c404180a880e3047c018406b800e011202acec91f8e3462021c00701dd00a689a805700aa0d340038001003a0154035834d020e44d454f8029089a010c00291010101010e021807080d7015400e8017226a015c00380a10059015600e913500aa39b472d8a511ae5015689a801d00ae020c15b857b006a182c89a8007087e2a7c854806b08f2138402a80b5000a3272038c05300e1024e0298d72811f014c73e4085800e342a035d011193e01aa02bd127000a015a039c00501710006000807280f7000403d407f800202da03ec001010901ae000902480c70004081400580020012005c001001500be63883a51db90096000836501710036735800d002e3b5a006c001001a00940038ee504f202e40028dff18f639ac2a98ec6801b000401280071dca2fac0088ed704f202e406f800c804b39ac031802f1dca09e405c8009004900be01780639dae3bbc5328dfe808f0394041404394a2020a017cdff000e442477740098002037a001c11d0003018c03e8009000600bc0008ee480130024000800300c63974045800100c601fc02188650055010e00080031be100260008003001204b4764402f8002000c004812d01623b22001c0090126000a012c01318f5000e0018009000204b40128ec9148237ba012c0010042449a000c063000609740c381e70006018c12e80530002009401a8009025a011a012c009025a000c06d80311cfa3a143708043089a4164744400180c6000c12e8187030a06240ee80030012116c031825d025a00041b491ef019a03a41e0813f00d60414012808f005e2e3a031c083012a3ae40418009082244140314095810600242088063012703e40014009817a28dc0048093023e28fa049c0090006294402980d08013020c75d40038176002400180931b5600840384093812a0026004812d1451002600180f500122c245838d73148a357401a84d11b6e0aec7d480ca8013000c6cc812d144d000e0298003012e35ba001c0930002000c02980091ab2362c57f8aa4813b020c6c240098012024e029809d1b0900260008053000602b40048131018e024c6c540979b0a363c5078a42812b04b404a816d14e902566ce80071b35021e72e80871be1022609081291db1021e00b91091d9101be72f80071cb9019e0078bd880c73aec0968eb680c33f6c63b404581063ae2015ce670056005c0098ed318f20ecc1a49105087a3b8477580f91b2609e401bc09b017100ae6fd8ec3141e3be2013d05700de08ca002c103004e0014076801d069a0d2435f82c703ae41bc4858113056e0112013c02b000a16f4076834d06920d2c00d803700c6027c7ce8061187e12440c981fb11e61f642e789550cea009c75c82611dc5009e0338ab30d3a009a033c0bf1d75018687d8037806e00ac0028565021e035403085d90bea019c18b8311019d019e087802f069a00241a581a502120cac8618137039d018618a81f50156214a01bc0ed069a02e4015834b092207ec197893b10da01ac03388c50fb20c5405581f4805700ac01b810f011100de00280ed006e0184031809f0b7a0d341a483a10d7e075c163906f12161f744af81131f42076a030c02b00c2021c2998754810f002458040618696121c07e83e280570074015800501da0184043834d0d7e)) (q (ReplayFast.packedGroup 5 0x1fa005c05300790026000800b00120314003400986c20024000800b81863aea004c0c30026001c6368ded09a2008c7df80b8800f001c005808f00120054006400b80a6002c00b80e08017002400f800c8013001c029800b001239f2005c007002e002c002800f17f90036638805302363172005c031011a3462004c031000a44aa003c001010e3b62000c007001602340038009001600b4000807500ca337a004c0010056001c03a800b001234446a580b300b10026005808d000f00a4005801d000e01040064007800e000401240078016070c00e8033000e3b8c00c8008805300bc0148001017200ac13c8ece8067183c0178001028a02e2017c00b0056001c76e8df1141e0112014c017001700c4000c00b005200040198035007201dc016c07901050006000802d0066020c000867f001600e40258c5a800300a401c8001005e31ac00c815518d100be0058029000200545fa8e88805b00cc04182b9155e00a60198053005600a401c813c805300a400580390056005c64a4029801600cc01a802b003e00547aa401f8182020a005c05300650026846800c8003002c00080090106002c0008009003e44d475b4023800a019a00fc00100160024015801f1d7e0054636914f017200440028bd8803f0004005800901050006015800700023ddc76f8083014a00d403c8f7c8003007c0118083000203740164023803e001c015834d1dba01ac000915b006d007e00f802b000e3b7463881c707461cfc0d9401f8056001c024400b8056001c005801f1eee3db476e81e7232e3a3a00fc0070016007c01180531dbd008e005806b0046007c1a7800b00dd008e003834d141e070c00990e700f9007e0058007003e008c78880071e2a00ac78985dd069a018c04281eb24161712011c01f001600ac0038f131dfe31fc78a80291e21007e00f8001001600ac00380231db63b7c76e8ec90bba029c638802f038e1672011c001001600ac00380230cfe00d406c80a5005a3a3c0368c5c8047001c00f800b0086008c02640438002001c24080a323c613f40a18233049e3ec40ab84e0803f002c00f804301f607ac4bb80fb0056001c8ad8e2680870004005802b000e3ddc02880191ef5007e0058007003e3df469780471dbd007e005801f0056001c6278d2d00f200c200fc02b000e3de48ad8d348017010c04a800b009e01540058043012a00ac02b801f1d9d015e0058043012a013c02d8ebd001e024402f404f80b602e40f5802b0e86035c76740438016037402d400b80b600ac005804f00a6010c5078df8809f014c77b400b812a3d34768808300b6002c034404381063b02015c02b226a) (q (ReplayFast.packedGroup 2 0xc01f8e5e800700ec00080031cfe00045378001006200140854003819200740018bc90042001c0068083056e13447dc92371d0e35cc01386bf1d11000e006803100360074268800f0022002c00180071f721afc743400f800200742688083056e075c163890b003601fc018400d80b6001c1a580310042) (ReplayFast.packedGroup 0 0x301860002001c0830012000600180530002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36894 : (runProg 6 (evenMask 217) (s36894,get4 s36894 0) p36894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h82 h83 h85 h89 h100 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s36894 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4086,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1201,(R Z5138 u100 100),Z1201,Z1201⟩,⟨(R u48 Z2050 48),Z6842,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2890 u128 128),(R (R Z7434 u77 77) u89 89),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z340,Z4262,Z340,Z340⟩,⟨(R u32 Z1419 32),(R Z5379 u100 100),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2231,(R Z6985 u89 89),Z2231,Z2231⟩,⟨Z3115,(R Z7525 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R Z563 u67 67),Z4518,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1578 32),(R Z6237 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),(R Z7102 u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3439,(R Z7690 u89 89),Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z4770,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1834,Z6726,Z1834,Z1834⟩,⟨Z2672,(R Z7318 u82 82),Z2672,Z2672⟩,⟨Z3759,Z7796,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z159,Z4142,Z159,Z159⟩,⟨(R u96 Z1241 96),Z5185,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2133,Z6872,Z2133,Z2133⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7452 u77 77),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z382,(R Z4330 u100 100),Z382,Z382⟩,⟨(R u96 Z1457 96),Z5732,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),Z7016,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3176,(R Z7550 u82 82),Z3176,Z3176⟩⟩,⟨⟨Z622,(R Z4574 u100 100),Z622,Z622⟩,⟨(R u32 Z1631 32),(R (R Z6307 u77 77) u89 89),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2428 112),Z7133,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3514,(R Z7714 u89 89),Z3514,Z3514⟩⟩,⟨⟨Z1015,Z4854,Z1015,Z1015⟩,⟨(R u37 Z1932 37),(R Z6768 u89 89),(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨Z2763,(R Z7348 u89 89),Z2763,Z2763⟩,Z3861⟩⟩,⟨⟨⟨Z263,Z4182,Z263,Z263⟩,⟨(R Z1328 u10 10),Z5233,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u74 Z2177 74),Z6930,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187),(R Z7476 u77 77),(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187),(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187)⟩⟩,⟨⟨(R u74 Z486 74),Z4394,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5955,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u37 Z2303 37),Z7061,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨(R u127 Z3249 127),(R (R Z7584 u83 83) u89 89),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z735,Z4638,Z735,Z735⟩,⟨(R u96 Z1652 96),(R (R Z6359 u82 82) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2465 48),Z7158,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3596,Z7740,Z3596,Z3596⟩⟩,⟨⟨(R u21 Z1101 21),Z4933,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1977,(R Z6790 u77 77),Z1977,Z1977⟩,⟨(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183),Z7377,(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183),(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183)⟩,Z3984⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4220,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1376,(R Z5272 u100 100),Z1376,Z1376⟩,⟨Z2208,(R Z6953 u82 82),Z2208,Z2208⟩,⟨Z3078,(R (R Z7495 u82 82) u83 83),Z3078,Z3078⟩⟩,⟨⟨Z522,Z4458,Z522,Z522⟩,⟨(R u96 Z1546 96),Z6090,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z7082 u82 82) u83 83),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3329,(R Z7602 u83 83),Z3329,Z3329⟩⟩,⟨⟨Z775,Z4698,Z775,Z775⟩,⟨Z1765,(R Z6494 u89 89),Z1765,Z1765⟩,⟨(R (R u112 Z2487 112) u128 128),(R Z7300 u77 77),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,⟨Z3675,Z7776,Z3675,Z3675⟩⟩,⟨⟨(R u21 Z1151 21),Z5067,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2024 u101 101),(R Z6812 u83 83),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2853,(R (R Z7405 u77 77) u82 82),Z2853,Z2853⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4098,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1210 32),Z5142,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),Z6850,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2924 113),(R (R Z7439 u77 77) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z348 u67 67),Z4278,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1426 32),(R Z5421 u100 100),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2235,(R Z6989 u89 89),Z2235,Z2235⟩,⟨(R u127 Z3132 127),(R Z7530 u82 82),(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩,⟨⟨(R Z588 u10 10),Z4534,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1601 96),Z6255,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),(R Z7118 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3455,(R Z7694 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z989,Z4775,Z989,Z989⟩,⟨(R u37 Z1873 37),(R Z6734 u82 82),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),(R Z7323 u83 83),(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,⟨Z3763,Z7824,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z4152 u100 100),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1247 96),Z5211,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2141,(R Z6888 u83 83),Z2141,Z2141⟩,⟨Z2985,(R Z7457 u77 77),Z2985,Z2985⟩⟩,⟨⟨Z389,Z4346,Z389,Z389⟩,⟨(R u21 Z1471 21),Z5744,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2260 48),Z7021,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3182,(R Z7555 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4590,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1636 32),(R Z6326 u77 77),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2432 112),Z7138,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3540,(R Z7718 u89 89),Z3540,Z3540⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4907,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1962,Z6773,Z1962,Z1962⟩,⟨Z2770,(R Z7352 u89 89),Z2770,Z2770⟩,Z3873⟩⟩,⟨⟨⟨Z277,Z4194,Z277,Z277⟩,⟨(R u74 Z1349 74),Z5253,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2182 74),(R Z6937 u77 77),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u127 Z3032 127),(R Z7480 u77 77),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R u74 Z497 74),Z4406,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z6005,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2307,Z7067,Z2307,Z2307⟩,⟨(R u127 Z3253 127),(R Z7588 u83 83),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z739,Z4654,Z739,Z739⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6367 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2469 48),Z7163,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3617,Z7752,Z3617,Z3617⟩⟩,⟨⟨Z1114,Z4996,Z1114,Z1114⟩,⟨(R u37 Z1989 37),(R Z6796 u82 82),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R u127 Z2815 127),Z7381,(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z3998⟩⟩,⟨⟨⟨Z310,Z4228,Z310,Z310⟩,⟨Z1383,Z5288,Z1383,Z1383⟩,⟨Z2214,(R Z6957 u82 82),Z2214,Z2214⟩,⟨Z3086,(R (R Z7499 u82 82) u83 83),Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4478,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1556 96),(R Z6113 u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),(R Z7088 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,(R Z7614 u83 83),Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4722,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6533,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2518 113),(R Z7304 u77 77),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3684,Z7780,Z3684,Z3684⟩⟩,⟨⟨(R u21 Z1163 21),Z5071,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2028,(R Z6816 u83 83),Z2028,Z2028⟩,⟨Z2865,(R (R Z7409 u77 77) u82 82),Z2865,Z2865⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4110,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u32 Z1218 32),Z5146,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2083,Z6864,Z2083,Z2083⟩,⟨(R u113 Z2936 113),(R (R Z7443 u77 77) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z353,Z4294,Z353,Z353⟩,⟨(R u96 Z1440 96),Z5476,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2239,Z6994,Z2239,Z2239⟩,⟨Z3139,(R Z7535 u82 82),Z3139,Z3139⟩⟩,⟨⟨(R u74 Z594 74),Z4546,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6282,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨Z2399,(R Z7123 u89 89),Z2399,Z2399⟩,⟨Z3462,(R Z7699 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z993,Z4780,Z993,Z993⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),Z6739,(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨Z2734,(R Z7328 u83 83),Z2734,Z2734⟩,⟨Z3828,Z7852,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z4162,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5217,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2164,Z6896,Z2164,Z2164⟩,⟨(R Z2994 u114 114),(R Z7468 u77 77),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z400,Z4362,Z400,Z400⟩,⟨(R u21 Z1480 21),Z5796,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2275 112),Z7029,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3191,(R Z7562 u82 82),Z3191,Z3191⟩⟩,⟨⟨(R Z694 u10 10),Z4602,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1642 32),(R Z6342 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2436 112),Z7142,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3566,(R Z7729 u89 89),Z3566,Z3566⟩⟩,⟨⟨(R u21 Z1044 21),Z4916,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1968,Z6778,Z1968,Z1968⟩,⟨Z2780,Z7358,Z2780,Z2780⟩,Z3877⟩⟩,⟨⟨⟨Z287,Z4202,Z287,Z287⟩,⟨Z1362,Z5259,Z1362,Z1362⟩,⟨Z2192,(R Z6942 u77 77),Z2192,Z2192⟩,⟨Z3052,(R Z7484 u77 77),Z3052,Z3052⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4426,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1522 32),Z6029,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u37 Z2313 37),(R Z7072 u77 77),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R (R u127 Z3258 127) u128 128),(R Z7593 u83 83),(R (R u127 Z3258 127) u128 128),(R (R u127 Z3258 127) u128 128)⟩⟩,⟨⟨Z748,Z4674,Z748,Z748⟩,⟨Z1723,(R Z6410 u83 83),Z1723,Z1723⟩,⟨(R u112 Z2474 112),Z7169,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3652,Z7760,Z3652,Z3652⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5058,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2002,(R Z6801 u82 82),Z2002,Z2002⟩,⟨Z2823,Z7393,Z2823,Z2823⟩,Z4014⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4236,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5298,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2223,(R Z6962 u83 83),Z2223,Z2223⟩,⟨Z3093,(R (R Z7515 u82 82) u89 89),Z3093,Z3093⟩⟩,⟨⟨Z544,Z4490,Z544,Z544⟩,⟨(R u96 Z1560 96),Z6145,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),(R Z7092 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3395,(R Z7618 u83 83),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4737,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),Z6670,(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨Z2628,(R (R Z7309 u82 82) u89 89),Z2628,Z2628⟩,⟨Z3716,Z7784,Z3716,Z3716⟩⟩,⟨⟨Z1184,Z5093,Z1184,Z1184⟩,⟨(R u48 Z2035 48),(R Z6832 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2870,(R (R Z7414 u77 77) u83 83),Z2870,Z2870⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u10 10),Z4126,(R (R u2 Z61 2) u10 10),(R (R u2 Z61 2) u10 10)⟩,⟨(R u96 Z1232 96),Z5172,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6868,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2959,(R Z7448 u77 77),Z2959,Z2959⟩⟩,⟨⟨Z377,Z4314,Z377,Z377⟩,⟨(R u96 Z1450 96),(R Z5666 u100 100),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),Z6998,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,(R Z7546 u82 82),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z605 74),(R Z4558 u100 100),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1627 32),(R (R Z6297 u77 77) u83 83),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2405 48),Z7128,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3467,(R Z7703 u89 89),Z3467,Z3467⟩⟩,⟨⟨Z1004,Z4804,Z1004,Z1004⟩,⟨(R u37 Z1927 37),Z6746,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨Z2754,(R Z7343 u89 89),Z2754,Z2754⟩,Z3832⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4170,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1311,Z5227,Z1311,Z1311⟩,⟨(R u74 Z2169 74),(R Z6918 u82 82),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3009,(R Z7472 u77 77),Z3009,Z3009⟩⟩,⟨⟨Z405,(R Z4382 u100 100),Z405,Z405⟩,⟨(R u21 Z1484 21),Z5883,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R Z2292 u100 100),(R Z7055 u83 83),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R Z3207 u128 128),(R (R Z7579 u83 83) u89 89),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u74 Z715 74),Z4626,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1646 96),(R (R Z6349 u82 82) u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2460 48),Z7154,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3589,Z7735,Z3589,Z3589⟩⟩,⟨⟨Z1095,Z4924,Z1095,Z1095⟩,⟨(R Z1972 u101 101),(R Z6784 u77 77),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R Z2785 u114 114),Z7363,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3974⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4212,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1371,Z5264,Z1371,Z1371⟩,⟨Z2203,(R (R Z6948 u82 82) u89 89),Z2203,Z2203⟩,⟨Z3060,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3060,Z3060⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4442,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1532 32),(R Z6046 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2327,(R Z7077 u77 77),Z2327,Z2327⟩,⟨(R (R u127 Z3262 127) u128 128),(R Z7598 u83 83),(R (R u127 Z3262 127) u128 128),(R (R u127 Z3262 127) u128 128)⟩⟩,⟨⟨(R Z771 u77 77),Z4686,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6427 u83 83),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2480 112),(R (R Z7294 u77 77) u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3658,Z7764,Z3658,Z3658⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z5063 u100 100),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2020,(R (R Z6807 u83 83) u89 89),Z2020,Z2020⟩,⟨(R Z2836 u115 115),(R (R (R Z7400 u77 77) u82 82) u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z4028⟩⟩,⟨⟨⟨Z330,Z4246,Z330,Z330⟩,⟨(R (R Z1412 u83 83) u89 89),Z5307,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2227,(R Z6968 u83 83),Z2227,Z2227⟩,⟨(R Z3101 u128 128),(R (R Z7520 u82 82) u89 89),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z557,Z4502,Z557,Z557⟩,⟨(R u32 Z1573 32),Z6158,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2363 48),(R Z7097 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3433,(R Z7624 u83 83),Z3433,Z3433⟩⟩,⟨⟨(R u2 Z897 2),Z4757,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1822,(R Z6720 u89 89),Z1822,Z1822⟩,⟨Z2648,(R Z7314 u82 82),Z2648,Z2648⟩,⟨Z3724,Z7790,Z3724,Z3724⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5110,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2044 48),(R Z6837 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2878,(R (R Z7419 u77 77) u83 83),Z2878,Z2878⟩,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4088,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1203 32),Z5139,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2058 112),Z6843,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2891 u128 128),(R (R Z7435 u77 77) u89 89),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z341,Z4266,Z341,Z341⟩,⟨(R u32 Z1420 32),Z5383,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2232,(R Z6986 u89 89),Z2232,Z2232⟩,⟨(R (R (R (R Z3126 u53 53) u57 57) u63 63) u189 189),(R Z7526 u82 82),(R (R (R (R Z3126 u53 53) u57 57) u63 63) u189 189),(R (R (R (R Z3126 u53 53) u57 57) u63 63) u189 189)⟩⟩,⟨⟨(R Z564 u67 67),Z4522,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1580 32),(R Z6241 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2378 112),(R Z7103 u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3451,(R Z7691 u89 89),Z3451,Z3451⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z4771,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1840,Z6729,Z1840,Z1840⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),(R Z7319 u82 82),(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩,⟨Z3760,Z7819,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z160,Z4146,Z160,Z160⟩,⟨(R u96 Z1242 96),Z5195,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2134,Z6878,Z2134,Z2134⟩,⟨Z2978,(R Z7454 u77 77),Z2978,Z2978⟩⟩,⟨⟨Z383,Z4334,Z383,Z383⟩,⟨(R u96 Z1458 96),Z5733,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),Z7017,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3179,(R Z7551 u82 82),Z3179,Z3179⟩⟩,⟨⟨Z628,(R Z4578 u100 100),Z628,Z628⟩,⟨(R u32 Z1632 32),(R Z6310 u77 77),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2429 112),Z7134,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3515,(R Z7715 u89 89),Z3515,Z3515⟩⟩,⟨⟨Z1034,Z4883,Z1034,Z1034⟩,⟨(R u37 Z1934 37),Z6769,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2764,(R Z7349 u89 89),Z2764,Z2764⟩,Z3862⟩⟩,⟨⟨⟨Z267,Z4184,Z267,Z267⟩,⟨Z1329,Z5236,Z1329,Z1329⟩,⟨(R u74 Z2178 74),(R (R Z6932 u77 77) u82 82),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u127 Z3026 127),(R Z7477 u77 77),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u74 Z488 74),Z4398,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5966,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u37 Z2304 37),Z7062,(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨(R u127 Z3250 127),(R (R Z7585 u83 83) u89 89),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z736,Z4642,Z736,Z736⟩,⟨(R u96 Z1653 96),(R Z6361 u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2466 48),Z7159,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3614,Z7748,Z3614,Z3614⟩⟩,⟨⟨(R u21 Z1102 21),Z4934,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1978 37),(R Z6792 u77 77),(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183),Z7378,(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183),(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183)⟩,Z3986⟩⟩,⟨⟨⟨Z300,Z4222,Z300,Z300⟩,⟨Z1378,Z5280,Z1378,Z1378⟩,⟨Z2209,(R Z6954 u82 82),Z2209,Z2209⟩,⟨Z3080,(R (R Z7496 u82 82) u83 83),Z3080,Z3080⟩⟩,⟨⟨Z531,Z4462,Z531,Z531⟩,⟨(R u96 Z1547 96),Z6105,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z7084 u82 82) u89 89),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3333,(R Z7603 u83 83),Z3333,Z3333⟩⟩,⟨⟨Z777,Z4702,Z777,Z777⟩,⟨Z1770,(R Z6495 u89 89),Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R Z7301 u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3677,Z7777,Z3677,Z3677⟩⟩,⟨⟨(R u21 Z1159 21),Z5068,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R Z2025 u101 101),(R Z6813 u83 83),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2861,(R (R Z7406 u77 77) u82 82),Z2861,Z2861⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4102,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u32 Z1212 32),Z5143,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),Z6851,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2927 113),(R (R Z7440 u77 77) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z349 u67 67),Z4282,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1430 32),Z5455,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2236,(R Z6990 u89 89),Z2236,Z2236⟩,⟨(R u127 Z3133 127),(R Z7532 u82 82),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨Z590,Z4536,Z590,Z590⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6270,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u112 Z2388 112),(R Z7119 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3456,(R Z7695 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z990,Z4776,Z990,Z990⟩,⟨(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R Z6735 u83 83),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165)⟩,⟨(R u113 Z2708 113),(R Z7325 u83 83),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3764,Z7826,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z4154,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z1250,(R Z5212 u100 100),Z1250,Z1250⟩,⟨Z2144,(R Z6890 u89 89),Z2144,Z2144⟩,⟨Z2988,(R Z7458 u77 77),Z2988,Z2988⟩⟩,⟨⟨Z391,Z4350,Z391,Z391⟩,⟨(R u21 Z1474 21),Z5745,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2261 48),Z7022,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3184,(R Z7557 u82 82),Z3184,Z3184⟩⟩,⟨⟨Z671,Z4594,Z671,Z671⟩,⟨(R u32 Z1637 32),(R Z6330 u77 77),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7139,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3542,(R Z7719 u89 89),Z3542,Z3542⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4910,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1963,Z6775,Z1963,Z1963⟩,⟨Z2774,Z7353,Z2774,Z2774⟩,Z3874⟩⟩,⟨⟨⟨Z281,Z4196,Z281,Z281⟩,⟨(R u74 Z1352 74),Z5254,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2183,(R Z6939 u77 77),Z2183,Z2183⟩,⟨Z3035,(R Z7481 u77 77),Z3035,Z3035⟩⟩,⟨⟨(R u74 Z498 74),Z4410,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1519,Z6014,Z1519,Z1519⟩,⟨(R u37 Z2310 37),(R (R Z7068 u77 77) u82 82),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨(R u127 Z3254 127),(R Z7590 u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z740,Z4658,Z740,Z740⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6377 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2471 48),Z7166,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3618,Z7753,Z3618,Z3618⟩⟩,⟨⟨Z1121,Z5007,Z1121,Z1121⟩,⟨(R u37 Z1990 37),(R Z6797 u82 82),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2816,Z7382,Z2816,Z2816⟩,Z4002⟩⟩,⟨⟨⟨Z320,Z4230,Z320,Z320⟩,⟨Z1385,Z5289,Z1385,Z1385⟩,⟨Z2217,(R Z6958 u82 82),Z2217,Z2217⟩,⟨Z3087,(R (R Z7500 u82 82) u83 83),Z3087,Z3087⟩⟩,⟨⟨(R (R Z537 u3 3) u139 139),Z4482,(R (R Z537 u3 3) u139 139),(R (R Z537 u3 3) u139 139)⟩,⟨(R u96 Z1557 96),Z6129,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),(R Z7089 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3392,(R Z7615 u83 83),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4733,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6541,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2519 113),(R Z7305 u77 77),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3707,Z7781,Z3707,Z3707⟩⟩,⟨⟨(R u21 Z1164 21),Z5077,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2029 u101 101),(R Z6817 u83 83),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2866,(R (R Z7410 u77 77) u82 82),Z2866,Z2866⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4114,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u32 Z1219 32),(R Z5152 u100 100),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2084,Z6865,Z2084,Z2084⟩,⟨(R Z2942 u89 89),(R Z7444 u77 77),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z354,Z4298,Z354,Z354⟩,⟨(R u96 Z1444 96),Z5537,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2240,Z6995,Z2240,Z2240⟩,⟨(R u127 Z3145 127),(R Z7536 u82 82),(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨(R u74 Z595 74),Z4548,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1606 96),Z6290,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2401,(R Z7124 u89 89),Z2401,Z2401⟩,⟨Z3463,(R Z7700 u89 89),Z3463,Z3463⟩⟩,⟨⟨Z997,Z4781,Z997,Z997⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),Z6742,(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨Z2748,(R Z7329 u83 83),Z2748,Z2748⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4164,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5218,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u74 Z2166 74),Z6897,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z2996 u114 114),(R Z7469 u77 77),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z401,Z4370,Z401,Z401⟩,⟨(R u21 Z1481 21),Z5838,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2280 112),Z7030,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3193,(R Z7563 u82 82),Z3193,Z3193⟩⟩,⟨⟨Z695,Z4606,Z695,Z695⟩,⟨(R u96 Z1643 96),(R Z6345 u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7143,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3572,(R Z7730 u89 89),Z3572,Z3572⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z4921,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1969,(R (R Z6779 u77 77) u82 82),Z1969,Z1969⟩,⟨(R Z2781 u114 114),Z7359,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3878⟩⟩,⟨⟨⟨Z288,Z4204,Z288,Z288⟩,⟨Z1363,Z5260,Z1363,Z1363⟩,⟨Z2197,(R Z6944 u77 77),Z2197,Z2197⟩,⟨Z3054,(R Z7485 u77 77),Z3054,Z3054⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z4430 u100 100),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1523 32),Z6037,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2314,(R Z7073 u77 77),Z2314,Z2314⟩,⟨(R (R u127 Z3259 127) u128 128),(R Z7594 u83 83),(R (R u127 Z3259 127) u128 128),(R (R u127 Z3259 127) u128 128)⟩⟩,⟨⟨Z749,Z4678,Z749,Z749⟩,⟨(R u2 Z1725 2),(R Z6413 u83 83),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2476 112),Z7170,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3653,Z7761,Z3653,Z3653⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5059,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2009,(R Z6802 u82 82),Z2009,Z2009⟩,⟨(R u127 Z2827 127),Z7394,(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z4018⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4238,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R Z1409 u89 89),Z5303,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2224,(R Z6965 u83 83),Z2224,Z2224⟩,⟨Z3094,(R (R Z7516 u82 82) u89 89),Z3094,Z3094⟩⟩,⟨⟨Z545,Z4492,Z545,Z545⟩,⟨(R u96 Z1561 96),Z6149,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),(R Z7093 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3397,(R Z7619 u83 83),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4740,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6686,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2645,(R Z7310 u82 82),Z2645,Z2645⟩,⟨Z3718,Z7785,Z3718,Z3718⟩⟩,⟨⟨Z1194,Z5097,Z1194,Z1194⟩,⟨(R u48 Z2038 48),(R Z6833 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2872,(R (R Z7416 u77 77) u83 83),Z2872,Z2872⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨Z141,Z4130,Z141,Z141⟩,⟨(R u96 Z1235 96),Z5178,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6869,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2962,(R Z7449 u77 77),Z2962,Z2962⟩⟩,⟨⟨Z378,Z4318,Z378,Z378⟩,⟨(R u96 Z1451 96),(R Z5712 u100 100),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2247 48),Z6999,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3163,(R Z7547 u82 82),Z3163,Z3163⟩⟩,⟨⟨(R u74 Z606 74),(R Z4562 u100 100),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1628 32),(R (R Z6298 u77 77) u83 83),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),Z7130,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3508,(R Z7704 u89 89),Z3508,Z3508⟩⟩,⟨⟨Z1005,Z4807,Z1005,Z1005⟩,⟨(R u37 Z1929 37),(R Z6764 u77 77),(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7344 u89 89),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z3858⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4172,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨Z1312,Z5230,Z1312,Z1312⟩,⟨Z2170,(R Z6921 u89 89),Z2170,Z2170⟩,⟨(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187),(R Z7473 u77 77),(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187),(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4386,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1485,(R Z5895 u77 77),Z1485,Z1485⟩,⟨Z2295,(R Z7057 u89 89),Z2295,Z2295⟩,⟨(R Z3208 u128 128),(R (R Z7581 u83 83) u89 89),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u74 Z716 74),Z4628,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1648 96),(R (R Z6350 u82 82) u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),Z7155,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3591,Z7737,Z3591,Z3591⟩⟩,⟨⟨(R u21 Z1096 21),Z4926,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1973 u101 101),(R Z6786 u77 77),(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨(R Z2786 u114 114),Z7364,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3976⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4214 u100 100),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1373,Z5265,Z1373,Z1373⟩,⟨Z2204,(R Z6949 u82 82),Z2204,Z2204⟩,⟨Z3061,(R (R Z7491 u82 82) u83 83),Z3061,Z3061⟩⟩,⟨⟨Z512,Z4446,Z512,Z512⟩,⟨(R u32 Z1533 32),Z6061,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2333,(R Z7078 u77 77),Z2333,Z2333⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7599 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z772 u77 77),Z4688,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),(R Z6429 u83 83),(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨(R u112 Z2481 112),(R (R Z7296 u77 77) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3660,Z7766,Z3660,Z3660⟩⟩,⟨⟨(R Z1147 u82 82),Z5064,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2021,(R Z6808 u83 83),Z2021,Z2021⟩,⟨Z2840,(R (R Z7401 u77 77) u82 82),Z2840,Z2840⟩,Z4030⟩⟩,⟨⟨⟨Z334,Z4248,Z334,Z334⟩,⟨Z1413,Z5308,Z1413,Z1413⟩,⟨Z2228,(R Z6970 u83 83),Z2228,Z2228⟩,⟨(R Z3103 u128 128),(R (R Z7521 u82 82) u89 89),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z559 u67 67),Z4506,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1574 32),Z6162,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2364 48),(R Z7098 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,(R Z7628 u83 83),Z3434,Z3434⟩⟩,⟨⟨(R u2 Z900 2),Z4763,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1826,Z6721,Z1826,Z1826⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7315 u82 82),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3733,Z7792,Z3733,Z3733⟩⟩,⟨⟨(R Z1198 u85 85),Z5122,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2045 48),(R Z6838 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2879,(R (R Z7420 u77 77) u83 83),Z2879,Z2879⟩,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4090,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1206 32),Z5140,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2064 112),Z6844,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2892 u128 128),(R (R Z7437 u77 77) u89 89),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z346,Z4270,Z346,Z346⟩,⟨(R u32 Z1424 32),Z5385,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2233,(R Z6987 u89 89),Z2233,Z2233⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7527 u82 82),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z565,Z4526,Z565,Z565⟩,⟨(R u96 Z1599 96),(R Z6243 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),(R Z7104 u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3452,(R Z7692 u89 89),Z3452,Z3452⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z4773,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1843,Z6732,Z1843,Z1843⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7321 u83 83) u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3761,Z7821,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z161,Z4148,Z161,Z161⟩,⟨(R u96 Z1244 96),Z5197,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2135,(R Z6886 u77 77),Z2135,Z2135⟩,⟨Z2979,(R Z7455 u77 77),Z2979,Z2979⟩⟩,⟨⟨Z385,Z4338,Z385,Z385⟩,⟨Z1463,Z5738,Z1463,Z1463⟩,⟨(R u48 Z2255 48),Z7018,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3180,(R Z7552 u82 82),Z3180,Z3180⟩⟩,⟨⟨Z634,(R Z4582 u100 100),Z634,Z634⟩,⟨(R u32 Z1633 32),(R Z6315 u77 77),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7135,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3533,(R Z7716 u89 89),Z3533,Z3533⟩⟩,⟨⟨Z1035,Z4904,Z1035,Z1035⟩,⟨Z1943,Z6770,Z1943,Z1943⟩,⟨Z2768,(R Z7350 u89 89),Z2768,Z2768⟩,Z3863⟩⟩,⟨⟨⟨Z275,Z4190,Z275,Z275⟩,⟨(R Z1330 u10 10),Z5247,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2180 74),(R (R Z6935 u77 77) u89 89),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3029,(R Z7478 u77 77),Z3029,Z3029⟩⟩,⟨⟨(R u74 Z489 74),Z4400,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z5977 u83 83),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2305,Z7064,Z2305,Z2305⟩,⟨(R u127 Z3251 127),(R (R Z7586 u83 83) u89 89),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z737,Z4650,Z737,Z737⟩,⟨(R u96 Z1655 96),(R Z6363 u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2467 48),Z7160,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3615,Z7750,Z3615,Z3615⟩⟩,⟨⟨(R u21 Z1104 21),Z4935,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1980 37),(R (R Z6793 u82 82) u83 83),(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7379,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z3990⟩⟩,⟨⟨⟨Z308,Z4224,Z308,Z308⟩,⟨Z1380,Z5281,Z1380,Z1380⟩,⟨Z2211,(R Z6955 u82 82),Z2211,Z2211⟩,⟨Z3081,(R (R Z7497 u82 82) u83 83),Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4470,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1548 96),(R Z6110 u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z7085 u82 82),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3335,(R Z7604 u83 83),Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4710,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z6505 u89 89),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u113 Z2516 113),(R Z7302 u77 77),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3680,Z7778,Z3680,Z3680⟩⟩,⟨⟨(R u21 Z1160 21),Z5069,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2026 u101 101),(R Z6814 u83 83),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2862,(R (R Z7407 u77 77) u82 82),Z2862,Z2862⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4104,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u32 Z1215 32),Z5144,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),Z6852,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2930 113),(R (R Z7441 u77 77) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4286,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1431 32),Z5459,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2237,(R Z6991 u89 89),Z2237,Z2237⟩,⟨(R u127 Z3134 127),(R Z7533 u82 82),(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨(R Z591 u10 10),Z4538,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1603 96),Z6274,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),(R Z7121 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3458,(R Z7696 u89 89),Z3458,Z3458⟩⟩,⟨⟨Z991,Z4777,Z991,Z991⟩,⟨(R (R u37 (R (R Z1893 u5 5) u33 33) 37) u165 165),(R Z6737 u89 89),(R (R u37 (R (R Z1893 u5 5) u33 33) 37) u165 165),(R (R u37 (R (R Z1893 u5 5) u33 33) 37) u165 165)⟩,⟨(R u113 Z2712 113),(R Z7326 u83 83),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3826,Z7833,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4158,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1255,Z5213,Z1255,Z1255⟩,⟨(R Z2159 u10 10),Z6892,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2991,(R Z7459 u77 77),Z2991,Z2991⟩⟩,⟨⟨Z392,Z4354,Z392,Z392⟩,⟨Z1476,(R Z5757 u100 100),Z1476,Z1476⟩,⟨(R u112 Z2269 112),Z7027,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3189,(R Z7558 u82 82),Z3189,Z3189⟩⟩,⟨⟨Z679,Z4598,Z679,Z679⟩,⟨(R u32 Z1639 32),(R Z6334 u77 77),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2434 112),Z7140,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3563,(R Z7721 u89 89),Z3563,Z3563⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4912,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1966,Z6776,Z1966,Z1966⟩,⟨Z2775,Z7355,Z2775,Z2775⟩,Z3875⟩⟩,⟨⟨⟨Z282,Z4198,Z282,Z282⟩,⟨(R (R Z1355 u82 82) u89 89),Z5256,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2189,(R Z6940 u77 77),Z2189,Z2189⟩,⟨(R u127 Z3044 127),(R Z7482 u77 77),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u74 Z501 74),Z4414,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1520 32),Z6018,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2311,(R (R Z7069 u77 77) u83 83),Z2311,Z2311⟩,⟨(R u127 Z3255 127),(R Z7591 u83 83),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z745,Z4662,Z745,Z745⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6405 u83 83) u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2472 112),Z7167,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3619,Z7755,Z3619,Z3619⟩⟩,⟨⟨Z1137,Z5036,Z1137,Z1137⟩,⟨(R u37 Z1993 37),(R Z6799 u82 82),(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R u127 Z2821 127),Z7386,(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z4006⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4232,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1396,Z5290,Z1396,Z1396⟩,⟨Z2218,(R (R Z6960 u83 83) u89 89),Z2218,Z2218⟩,⟨Z3088,(R (R Z7512 u82 82) u89 89),Z3088,Z3088⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4484,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1558 96),Z6133,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),(R Z7090 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3393,(R Z7616 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4734,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1812 u100 100) u115 115),Z6553,(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨(R u113 Z2520 113),(R Z7306 u77 77),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3708,Z7782,Z3708,Z3708⟩⟩,⟨⟨Z1167,Z5083,Z1167,Z1167⟩,⟨Z2030,(R Z6829 u89 89),Z2030,Z2030⟩,⟨Z2867,(R (R (R Z7412 u77 77) u83 83) u89 89),Z2867,Z2867⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4122,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1221 32),Z5160,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6866,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2946,(R Z7446 u77 77),Z2946,Z2946⟩⟩,⟨⟨Z372,Z4302,Z372,Z372⟩,⟨(R u96 Z1445 96),Z5603,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2241,Z6996,Z2241,Z2241⟩,⟨(R u127 Z3147 127),(R Z7537 u82 82),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨Z599,(R Z4554 u100 100),Z599,Z599⟩,⟨(R u127 (R u96 Z1607 96) 127),(R (R Z6293 u77 77) u82 82),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2402 48),(R Z7126 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3464,(R Z7701 u89 89),Z3464,Z3464⟩⟩,⟨⟨Z999,Z4782,Z999,Z999⟩,⟨Z1924,Z6743,Z1924,Z1924⟩,⟨Z2749,(R Z7330 u83 83),Z2749,Z2749⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z4166,(R (R (R Z244 u77 77) u85 85) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨Z1307,Z5220,Z1307,Z1307⟩,⟨Z2167,Z6898,Z2167,Z2167⟩,⟨(R Z2997 u114 114),(R Z7470 u77 77),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z403,Z4374,Z403,Z403⟩,⟨Z1482,Z5840,Z1482,Z1482⟩,⟨(R u112 Z2281 112),(R Z7053 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3201,(R Z7566 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R Z697 u10 10),Z4610,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1644 96),(R Z6346 u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2456 48),Z7144,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3575,(R Z7731 u89 89),Z3575,Z3575⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z4922,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1970,(R (R Z6782 u77 77) u89 89),Z1970,Z1970⟩,⟨(R Z2782 u114 114),Z7360,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3879⟩⟩,⟨⟨⟨Z289,Z4206,Z289,Z289⟩,⟨Z1364,Z5262,Z1364,Z1364⟩,⟨Z2199,(R Z6945 u77 77),Z2199,Z2199⟩,⟨Z3055,(R Z7487 u77 77),Z3055,Z3055⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4434,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1530 32),(R Z6041 u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u37 Z2315 37),(R Z7075 u77 77),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R (R u127 Z3260 127) u128 128),(R Z7595 u83 83),(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨Z767,Z4680,Z767,Z767⟩,⟨(R u2 Z1727 2),(R Z6415 u83 83),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2477 112),Z7172,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3654,Z7762,Z3654,Z3654⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5060,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2010,(R Z6804 u82 82),Z2010,Z2010⟩,⟨(R u127 Z2828 127),Z7395,(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z4022⟩⟩,⟨⟨⟨Z328,Z4240,Z328,Z328⟩,⟨(R (R Z1410 u83 83) u89 89),Z5304,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2225,(R Z6966 u83 83),Z2225,Z2225⟩,⟨Z3098,(R (R Z7517 u82 82) u89 89),Z3098,Z3098⟩⟩,⟨⟨Z548,Z4494,Z548,Z548⟩,⟨Z1570,Z6150,Z1570,Z1570⟩,⟨(R u48 Z2361 48),(R Z7094 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3399,(R Z7621 u83 83),Z3399,Z3399⟩⟩,⟨⟨Z894,Z4751,Z894,Z894⟩,⟨Z1820,(R Z6717 u82 82),Z1820,Z1820⟩,⟨Z2646,(R Z7311 u82 82),Z2646,Z2646⟩,⟨Z3719,Z7786,Z3719,Z3719⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5100,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2039 48),(R Z6834 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2873,(R (R Z7417 u77 77) u83 83),Z2873,Z2873⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4134,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u96 Z1236 96),Z5183,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2110,Z6870,Z2110,Z2110⟩,⟨Z2965,(R Z7450 u77 77),Z2965,Z2965⟩⟩,⟨⟨Z379,Z4322,Z379,Z379⟩,⟨(R u96 Z1452 96),Z5720,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),Z7000,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3165,(R Z7548 u82 82),Z3165,Z3165⟩⟩,⟨⟨Z616,(R Z4566 u100 100),Z616,Z616⟩,⟨(R u32 Z1629 32),(R (R Z6305 u77 77) u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),Z7131,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3510,(R Z7712 u89 89),Z3510,Z3510⟩⟩,⟨⟨Z1011,Z4808,Z1011,Z1011⟩,⟨(R u37 Z1930 37),(R Z6765 u82 82),(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7346 u89 89),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z3859⟩⟩,⟨⟨⟨Z261,Z4174,Z261,Z261⟩,⟨Z1314,Z5231,Z1314,Z1314⟩,⟨(R u74 Z2171 74),Z6923,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187),(R Z7474 u77 77),(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187),(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4390,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u21 Z1486 21),Z5943,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u37 Z2300 37),Z7058,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨(R Z3210 u128 128),(R (R Z7582 u83 83) u89 89),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z721 u77 77),Z4630,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1649 96),(R (R Z6351 u82 82) u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),Z7156,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3593,Z7738,Z3593,Z3593⟩⟩,⟨⟨(R u21 Z1099 21),Z4929,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1974 u101 101),(R Z6787 u77 77),(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2787,Z7367,Z2787,Z2787⟩,Z3978⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4216 u100 100),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1374,Z5266,Z1374,Z1374⟩,⟨Z2205,(R Z6950 u82 82),Z2205,Z2205⟩,⟨Z3075,(R (R Z7492 u82 82) u83 83),Z3075,Z3075⟩⟩,⟨⟨Z518,Z4450,Z518,Z518⟩,⟨(R u32 Z1534 32),Z6062,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z7080 u77 77),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7600 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z773 u77 77),Z4694,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R Z6437 u83 83),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R u112 Z2483 112),(R Z7297 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3672,Z7767,Z3672,Z3672⟩⟩,⟨⟨Z1148,Z5065,Z1148,Z1148⟩,⟨Z2022,(R Z6809 u83 83),Z2022,Z2022⟩,⟨Z2841,(R (R Z7402 u77 77) u82 82),Z2841,Z2841⟩,Z4032⟩⟩,⟨⟨⟨Z335,Z4254,Z335,Z335⟩,⟨(R u32 Z1414 32),Z5310,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2229,(R Z6982 u89 89),Z2229,Z2229⟩,⟨(R Z3104 u128 128),(R Z7522 u82 82),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z560 u67 67),Z4508,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1575 32),Z6166,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),(R Z7100 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3436,(R Z7632 u83 83),Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z4768,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1827,Z6722,Z1827,Z1827⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7316 u82 82),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3741,Z7793,Z3741,Z3741⟩⟩,⟨⟨(R Z1199 u83 83),Z5127,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u48 Z2047 48),Z6839,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2885,(R (R Z7421 u77 77) u83 83),Z2885,Z2885⟩,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4092,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1209 32),Z5141,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),Z6846,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2921 113),(R (R Z7438 u77 77) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z347 u67 67),(R Z4274 u100 100),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1425 32),Z5398,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2234,(R Z6988 u89 89),Z2234,Z2234⟩,⟨(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189),(R Z7529 u82 82),(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189),(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189)⟩⟩,⟨⟨(R Z586 u10 10),Z4530,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1600 96),Z6253,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R Z7106 u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3454,(R Z7693 u89 89),Z3454,Z3454⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z4774 u100 100),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1844,(R Z6733 u77 77),Z1844,Z1844⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),(R Z7322 u83 83),(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩,⟨Z3762,Z7823,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z184,(R Z4150 u100 100),Z184,Z184⟩,⟨(R u96 Z1245 96),Z5203,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,(R Z6887 u82 82),Z2136,Z2136⟩,⟨Z2984,(R Z7456 u77 77),Z2984,Z2984⟩⟩,⟨⟨Z386,Z4342,Z386,Z386⟩,⟨Z1466,Z5743,Z1466,Z1466⟩,⟨(R u48 Z2259 48),Z7019,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3181,(R Z7553 u82 82),Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z4584 u100 100),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1634 32),(R Z6322 u77 77),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2431 112),Z7136,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3536,(R Z7717 u89 89),Z3536,Z3536⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4906,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1950,Z6772,Z1950,Z1950⟩,⟨Z2769,(R Z7351 u89 89),Z2769,Z2769⟩,Z3864⟩⟩,⟨⟨⟨Z276,Z4192,Z276,Z276⟩,⟨(R Z1333 u10 10),(R Z5248 u100 100),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2181 74),(R Z6936 u77 77),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u127 Z3031 127),(R Z7479 u77 77),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R u74 Z491 74),Z4402,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z5979 u83 83),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u37 Z2306 37),Z7066,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R u127 Z3252 127),(R (R Z7587 u83 83) u89 89),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z738,Z4652,Z738,Z738⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6365 u82 82),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2468 48),Z7161,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3616,Z7751,Z3616,Z3616⟩⟩,⟨⟨(R u21 Z1105 21),Z4945,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1988 37),(R (R Z6795 u82 82) u89 89),(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R (R (R (R Z2813 u51 51) u53 53) u63 63) u183 183),Z7380,(R (R (R (R Z2813 u51 51) u53 53) u63 63) u183 183),(R (R (R (R Z2813 u51 51) u53 53) u63 63) u183 183)⟩,Z3994⟩⟩,⟨⟨⟨Z309,Z4226,Z309,Z309⟩,⟨Z1381,Z5287,Z1381,Z1381⟩,⟨Z2212,(R Z6956 u82 82),Z2212,Z2212⟩,⟨Z3082,(R (R Z7498 u82 82) u83 83),Z3082,Z3082⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),(R Z4474 u100 100),(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1549 96),(R Z6111 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2348,(R Z7086 u82 82),Z2348,Z2348⟩,⟨Z3337,(R Z7613 u83 83),Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4714,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6529 u89 89),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2517 113),(R Z7303 u77 77),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3683,Z7779,Z3683,Z3683⟩⟩,⟨⟨(R u21 Z1161 21),Z5070,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z2027 u101 101),(R Z6815 u83 83),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2864,(R (R Z7408 u77 77) u82 82),Z2864,Z2864⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4106,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u32 Z1216 32),Z5145,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2079 u100 100),Z6863,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u113 Z2933 113),(R (R Z7442 u77 77) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4290,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1432 32),(R Z5464 u100 100),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2238,Z6992,Z2238,Z2238⟩,⟨(R u127 Z3135 127),(R Z7534 u82 82),(R u127 Z3135 127),(R u127 Z3135 127)⟩⟩,⟨⟨(R u74 Z593 74),Z4542,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1604 96),Z6278,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),(R Z7122 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3460,(R Z7698 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z992,Z4779,Z992,Z992⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),Z6738,(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R u113 Z2718 113),(R Z7327 u83 83),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3827,Z7847,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z4160,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5215,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2162 u10 10),Z6894,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2993 u114 114),(R Z7460 u77 77),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z398,Z4358,Z398,Z398⟩,⟨(R u21 Z1477 21),(R Z5759 u100 100),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2274 112),Z7028,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3190,(R Z7560 u82 82),Z3190,Z3190⟩⟩,⟨⟨(R Z692 u10 10),Z4600,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1640 32),(R Z6338 u77 77),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7141,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3564,(R Z7726 u89 89),Z3564,Z3564⟩⟩,⟨⟨(R Z1041 u82 82),Z4913,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1967,Z6777,Z1967,Z1967⟩,⟨Z2776,Z7356,Z2776,Z2776⟩,Z3876⟩⟩,⟨⟨⟨Z283,Z4200,Z283,Z283⟩,⟨Z1360,(R Z5258 u100 100),Z1360,Z1360⟩,⟨Z2191,(R Z6941 u77 77),Z2191,Z2191⟩,⟨(R Z3049 u115 115),(R Z7483 u77 77),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u74 Z504 74),Z4422,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1521 32),Z6026,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u37 Z2312 37),(R (R Z7071 u77 77) u89 89),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R u127 Z3256 127),(R Z7592 u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z747,Z4666,Z747,Z747⟩,⟨Z1712,(R Z6409 u83 83),Z1712,Z1712⟩,⟨(R u112 Z2473 112),Z7168,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3620,Z7759,Z3620,Z3620⟩⟩,⟨⟨Z1141,Z5057,Z1141,Z1141⟩,⟨Z1996,(R Z6800 u82 82),Z1996,Z1996⟩,⟨(R u127 Z2822 127),Z7392,(R u127 Z2822 127),(R u127 Z2822 127)⟩,(R Z4010 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4234,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5292,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2219,(R Z6961 u83 83),Z2219,Z2219⟩,⟨Z3092,(R (R Z7513 u82 82) u89 89),Z3092,Z3092⟩⟩,⟨⟨Z541,Z4486,Z541,Z541⟩,⟨(R u96 Z1559 96),Z6142,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),(R Z7091 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3394,(R Z7617 u83 83),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4736,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),Z6665,(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R Z7307 u82 82) u83 83),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3710,Z7783,Z3710,Z3710⟩⟩,⟨⟨Z1173,Z5091,Z1173,Z1173⟩,⟨(R u48 Z2032 48),(R Z6830 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2869,(R (R Z7413 u77 77) u83 83),Z2869,Z2869⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4124,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u96 Z1229 96),Z5167,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6867,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2958,(R Z7447 u77 77),Z2958,Z2958⟩⟩,⟨⟨Z374,Z4306,Z374,Z374⟩,⟨(R u96 Z1446 96),Z5658,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,Z6997,Z2242,Z2242⟩,⟨Z3156,(R Z7538 u82 82),Z3156,Z3156⟩⟩,⟨⟨Z601,(R Z4556 u100 100),Z601,Z601⟩,⟨(R u127 (R u96 Z1608 96) 127),(R (R Z6294 u77 77) u82 82),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2403 48),(R Z7127 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3465,(R Z7702 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z1002,Z4802,Z1002,Z1002⟩,⟨(R u37 Z1925 37),Z6745,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2750,(R Z7331 u83 83),Z2750,Z2750⟩,Z3831⟩⟩,⟨⟨⟨Z247,Z4168,Z247,Z247⟩,⟨Z1309,Z5224,Z1309,Z1309⟩,⟨Z2168,Z6899,Z2168,Z2168⟩,⟨Z2999,(R Z7471 u77 77),Z2999,Z2999⟩⟩,⟨⟨Z404,Z4378,Z404,Z404⟩,⟨(R u21 Z1483 21),Z5879,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2287 112),(R Z7054 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3206 u128 128),(R (R Z7578 u83 83) u89 89),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u74 Z714 74),Z4614,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1645 96),(R Z6347 u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2458 48),Z7153,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3578,Z7734,Z3578,Z3578⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z4923,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1971 u101 101),(R Z6783 u77 77),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R Z2783 u114 114),Z7361,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3881⟩⟩,⟨⟨⟨Z293,Z4210,Z293,Z293⟩,⟨Z1369,Z5263,Z1369,Z1369⟩,⟨Z2201,(R (R Z6946 u82 82) u83 83),Z2201,Z2201⟩,⟨Z3056,(R Z7488 u77 77),Z3056,Z3056⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4438,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1531 32),(R Z6042 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2318,(R Z7076 u77 77),Z2318,Z2318⟩,⟨(R (R u127 Z3261 127) u128 128),(R Z7596 u83 83),(R (R u127 Z3261 127) u128 128),(R (R u127 Z3261 127) u128 128)⟩⟩,⟨⟨Z768,Z4682,Z768,Z768⟩,⟨(R u2 Z1730 2),(R Z6425 u83 83),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2478 112),(R (R Z7293 u77 77) u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3656,Z7763,Z3656,Z3656⟩⟩,⟨⟨(R Z1145 u85 85),Z5062,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2013,(R Z6805 u82 82),Z2013,Z2013⟩,⟨(R u127 Z2833 127),(R (R (R Z7398 u77 77) u82 82) u83 83),(R u127 Z2833 127),(R u127 Z2833 127)⟩,Z4026⟩⟩,⟨⟨⟨Z329,Z4242,Z329,Z329⟩,⟨(R Z1411 u83 83),Z5305,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2226,(R Z6967 u83 83),Z2226,Z2226⟩,⟨(R Z3099 u128 128),(R (R Z7518 u82 82) u89 89),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z550,Z4498,Z550,Z550⟩,⟨Z1572,Z6153,Z1572,Z1572⟩,⟨(R u48 Z2362 48),(R (R Z7096 u83 83) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3432,(R Z7623 u83 83),Z3432,Z3432⟩⟩,⟨⟨(R u2 Z895 2),Z4753,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1821,(R Z6718 u83 83),Z1821,Z1821⟩,⟨Z2647,(R Z7313 u82 82),Z2647,Z2647⟩,⟨Z3721,Z7787,Z3721,Z3721⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5104,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2041 48),(R Z6835 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2876,(R (R Z7418 u77 77) u83 83),Z2876,Z2876⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨Z158,Z4138,Z158,Z158⟩,⟨(R u96 Z1238 96),Z5184,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2131,Z6871,Z2131,Z2131⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7451 u77 77),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z380,Z4326,Z380,Z380⟩,⟨(R u96 Z1456 96),Z5727,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),Z7004,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3167,(R Z7549 u82 82),Z3167,Z3167⟩⟩,⟨⟨Z621,(R Z4570 u100 100),Z621,Z621⟩,⟨(R u32 Z1630 32),(R (R Z6306 u77 77) u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2410 48),Z7132,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3512,(R Z7713 u89 89),Z3512,Z3512⟩⟩,⟨⟨Z1014,Z4811,Z1014,Z1014⟩,⟨(R u37 Z1931 37),(R Z6766 u83 83),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7347 u89 89),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z3860⟩⟩,⟨⟨⟨Z262,Z4178,Z262,Z262⟩,⟨Z1316,Z5232,Z1316,Z1316⟩,⟨(R u74 Z2172 74),Z6927,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7475 u77 77),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u65 Z447 65),Z4392,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1489,Z5951,Z1489,Z1489⟩,⟨Z2302,Z7059,Z2302,Z2302⟩,⟨(R u127 Z3248 127),(R (R Z7583 u83 83) u89 89),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z724,Z4634,Z724,Z724⟩,⟨(R u96 Z1650 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2464 48),Z7157,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3595,Z7739,Z3595,Z3595⟩⟩,⟨⟨(R u21 Z1100 21),Z4932,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1975 u101 101),(R Z6789 u77 77),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z2797,Z7368,Z2797,Z2797⟩,Z3982⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4218,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1375,(R Z5271 u100 100),Z1375,Z1375⟩,⟨Z2206,(R Z6952 u82 82),Z2206,Z2206⟩,⟨Z3077,(R (R Z7494 u82 82) u83 83),Z3077,Z3077⟩⟩,⟨⟨Z519,Z4454,Z519,Z519⟩,⟨(R u32 Z1535 32),Z6083,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2344 u77 77),(R Z7081 u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7601 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z774 u77 77),Z4696,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6493 u89 89),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2485 112),(R Z7298 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3674,Z7768,Z3674,Z3674⟩⟩,⟨⟨(R u21 Z1149 21),Z5066,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2023,(R Z6811 u83 83),Z2023,Z2023⟩,⟨Z2852,(R (R Z7404 u77 77) u82 82),Z2852,Z2852⟩,Z4034⟩⟩,⟨⟨⟨Z336,Z4258,Z336,Z336⟩,⟨(R u32 Z1418 32),Z5368,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2230,(R Z6983 u89 89),Z2230,Z2230⟩,⟨Z3105,(R Z7524 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R Z562 u67 67),(R Z4514 u100 100),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1577 32),(R Z6234 u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),(R Z7101 u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3437,(R Z7688 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z941,Z4769,Z941,Z941⟩,⟨Z1828,Z6725,Z1828,Z1828⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7317 u82 82),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3758,Z7794,Z3758,Z3758⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5133,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2048 48),Z6841,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2887 u128 128),(R (R Z7422 u77 77) u83 83),(R Z2887 u128 128),(R Z2887 u128 128)⟩,(R Z4082 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36894 ok36894)
