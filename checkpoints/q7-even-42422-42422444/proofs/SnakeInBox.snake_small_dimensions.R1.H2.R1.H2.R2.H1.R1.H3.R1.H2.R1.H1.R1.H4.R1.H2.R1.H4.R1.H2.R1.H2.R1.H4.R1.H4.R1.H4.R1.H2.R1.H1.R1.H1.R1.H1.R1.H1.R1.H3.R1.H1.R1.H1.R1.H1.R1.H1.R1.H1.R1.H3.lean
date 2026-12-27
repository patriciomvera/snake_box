import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s22262 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 8043483061248158040088) (lf 548875) (lf 548875)) (node (lf 135252682408119) (lf 74775447896072) (lf 135252682408119) (lf 135252682408119)) (node (lf 778321) (lf 135249460641806) (lf 778321) (lf 778321)) (lf 3293461)) (node (node (lf 29139004497941) (lf 8855274910680699322396) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325179) (lf 10805788698) (lf 17114325179) (lf 17114325179)) (node (lf 69826572574767) (lf 127553684439066) (lf 69826572574767) (lf 69826572574767)) (lf 3293511)) (node (node (lf 846764701413228684) (lf 927833887450136616) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 114362968211596) (lf 17249026170) (lf 114362968211596) (lf 114362968211596)) (node (lf 69827109511223) (lf 130855037943876) (lf 69827109511223) (lf 69827109511223)) (lf 3187075)) (node (node (lf 4094009381) (lf 9150512897748741242926) (lf 4094009381) (lf 4094009381)) (node (lf 119311441748167) (lf 76973061865484) (lf 119311441748167) (lf 119311441748167)) (lf 114852675792889672121417788) (lf 1135001672419401772))) (node (node (node (lf 92369178460297) (lf 783709902878392344) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416622761) (lf 725157614727577612) (lf 12416622761) (lf 12416622761)) (node (lf 1925349) (lf 127550328553492) (lf 1925349) (lf 1925349)) (lf 3440925)) (node (node (lf 118209782210711) (lf 7895963155152276619294) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564833) (lf 141303216980004) (lf 1564833) (lf 1564833)) (node (lf 1144046262788374702) (lf 1107994367903711268) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3539287)) (node (node (lf 855771900802154638) (lf 8855220876281263800364) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 5436465169) (lf 1157560360539963508) (lf 5436465169) (lf 5436465169)) (node (lf 66528440393833) (lf 9224416980828165046342) (lf 66528440393833) (lf 66528440393833)) (lf 702640711203520528)) (node (node (lf 104465417232526) (lf 8043708259921224646714) (lf 104465417232526) (lf 104465417232526)) (node (lf 8120901719) (lf 76973062111244) (lf 8120901719) (lf 8120901719)) (lf 115457138711701987074490430) (lf 954863182198366262))) (node (node (node (lf 11611119757) (lf 7526983236581629083676) (lf 11611119757) (lf 11611119757)) (node (lf 137451705696443) (lf 88520215904270) (lf 137451705696443) (lf 137451705696443)) (node (lf 1621361843598065704) (lf 1071984262045827092) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3227943)) (node (node (lf 828750302635278472) (lf 8043600158137004769310) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1613893) (lf 10805411890) (lf 1613893) (lf 1613893)) (node (lf 16846332147) (lf 7248166950) (lf 16846332147) (lf 16846332147)) (lf 3342691)) (node (node (lf 1324087980348211239) (lf 8043618180232095678508) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1522266157846519874) (lf 9224065665972369047560) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9445854496202495295672) (lf 135255500439656) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1116976278525206552)) (node (node (lf 11879686313) (lf 1135026961187029064) (lf 11879686313) (lf 11879686313)) (node (lf 67626206978075) (lf 9003056020057410568204) (lf 67626206978075) (lf 67626206978075)) (lf 2105585) (lf 1135043453861691459))) (node (node (node (lf 927837191354318991) (lf 7822194192156302082076) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685058205) (lf 1318932) (lf 12685058205) (lf 12685058205)) (node (lf 16846282987) (lf 130851950936086) (lf 16846282987) (lf 16846282987)) (lf 3359031)) (node (node (lf 120409073885339) (lf 9298140884738121613342) (lf 120409073885339) (lf 120409073885339)) (node (lf 57729259987013) (lf 1044943976006484038) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104933028069) (lf 14093533234) (lf 139104933028069) (lf 139104933028069)) (lf 3178869)) (node (node (lf 3959808045) (lf 8855419034664868462636) (lf 3959808045) (lf 3959808045)) (node (lf 102762974726248130400518164) (lf 130851011411976) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204578791611) (lf 1126035154961088620) (lf 140204578791611) (lf 140204578791611)) (lf 86866250981406)) (node (node (lf 134153036562613) (lf 9298276022413756923988) (lf 134153036562613) (lf 134153036562613)) (node (lf 6241820749) (lf 9529769998) (lf 6241820749) (lf 6241820749)) (lf 3547567) (lf 6862963493724590800912)))) (node (node (node (node (lf 1613965) (lf 7600770210677578252312) (lf 1613965) (lf 1613965)) (node (lf 135252682399894) (lf 88519813251080) (lf 135252682399894) (lf 135252682399894)) (node (lf 1056861) (lf 9224443971639603740686) (lf 1056861) (lf 1056861)) (lf 3293463)) (node (node (lf 1243039680132481045) (lf 981870486714122268) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 17114325167) (lf 10804838436) (lf 17114325167) (lf 17114325167)) (node (lf 13503521126143666798638) (lf 135250265948186) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3539273)) (node (node (lf 34636696870935) (lf 9150512894450206359592) (lf 34636696870935) (lf 34636696870935)) (node (lf 131405666967751) (lf 1157560358258262098) (lf 131405666967751) (lf 131405666967751)) (node (lf 1684415537855774774) (lf 8781695121958818873412) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3416479)) (node (node (lf 59926403915789) (lf 9371765743541136310324) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804250415255) (lf 693631310845132812) (lf 135804250415255) (lf 135804250415255)) (lf 140754468946108) (lf 1080959575597277230))) (node (node (node (lf 1812062219) (lf 7600878297068635340824) (lf 1812062219) (lf 1812062219)) (node (lf 16711622825) (lf 882782501436162060) (lf 16711622825) (lf 16711622825)) (node (lf 16443580645) (lf 1107993268392067092) (lf 16443580645) (lf 16443580645)) (lf 3359007)) (node (node (lf 963870386419859607) (lf 6862963501421172195358) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1548449) (lf 108862456250406) (lf 1548449) (lf 1548449)) (node (lf 1974385) (lf 884772) (lf 1974385) (lf 1974385)) (lf 3375457)) (node (node (lf 270361) (lf 810742495758942252) (lf 270361) (lf 270361)) (node (lf 7583965201) (lf 630578721870413832) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950943320) (lf 9076897071433748742214) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 79169669586960)) (node (node (lf 3288719405) (lf 8855401027962940342330) (lf 3288719405) (lf 3288719405)) (node (lf 5973385241) (lf 9002893890470824935436) (lf 5973385241) (lf 5973385241)) (lf 1153061709118619886) (lf 116553870278723))) (node (node (node (lf 25840603766799) (lf 8043492070646436053020) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124077) (lf 9530515470) (lf 4094124077) (lf 4094124077)) (node (lf 136355549880548) (lf 1126034055449444372) (lf 136355549880548) (lf 136355549880548)) (lf 3162411)) (node (node (lf 972878685320454280) (lf 7896044219945569435678) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1459212463588810818) (lf 135250735710258) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 16846315731) (lf 1071965570347876390) (lf 16846315731) (lf 16846315731)) (lf 3342697)) (node (node (lf 1384489) (lf 1080958476085690412) (lf 1384489) (lf 1384489)) (node (lf 133605361377491) (lf 882780298319118344) (lf 133605361377491) (lf 133605361377491)) (node (lf 69827377979451) (lf 16509747308) (lf 69827377979451) (lf 69827377979451)) (lf 756690503801831452)) (node (node (lf 16174686353) (lf 1144050653250650184) (lf 16174686353) (lf 16174686353)) (node (lf 12765570287955625000986) (lf 9224443970540092112908) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3219847) (lf 6420151563962208682000))) (node (node (node (lf 26939175854093) (lf 8043564128240474112028) (lf 26939175854093) (lf 26939175854093)) (node (lf 16980091037) (lf 10805411860) (lf 16980091037) (lf 16980091037)) (node (lf 59930564993069) (lf 9224416954439885979670) (lf 59930564993069) (lf 59930564993069)) (lf 3440961)) (node (node (lf 981886983952629915) (lf 6715398561528040243240) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 99135164195684672269221896) (lf 14094180434) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905641074869) (lf 16375513138) (lf 136905641074869) (lf 136905641074869)) (lf 3162487)) (node (node (lf 7181131821) (lf 9298239971626505338924) (lf 7181131821) (lf 7181131821)) (node (lf 134704738771141) (lf 9224416946743304585224) (lf 134704738771141) (lf 134704738771141)) (lf 9372081034555501002938) (lf 810740296400142376)) (node (node (lf 134153036562613) (lf 9298239996915272777818) (lf 134153036562613) (lf 134153036562613)) (node (lf 8389369885) (lf 107761669537806) (lf 8389369885) (lf 8389369885)) (lf 3326221) (lf 8855211853688846254096)))) (node (node (node (node (lf 40133852274697) (lf 6641584554839210524696) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639541) (lf 17248092168) (lf 8120639541) (lf 8120639541)) (node (lf 1777873) (lf 1071941381091704852) (lf 1777873) (lf 1777873)) (lf 3424537)) (node (node (lf 47830836387863) (lf 9150566931048665137180) (lf 47830836387863) (lf 47830836387863)) (node (lf 516145) (lf 1318948) (lf 516145) (lf 516145)) (node (lf 140203907735759) (lf 108856349179940) (lf 140203907735759) (lf 140203907735759)) (lf 3162451)) (node (node (lf 52231030431771) (lf 9371927866530652176424) (lf 52231030431771) (lf 52231030431771)) (node (lf 130855844044998) (lf 1157559260223012968) (lf 130855844044998) (lf 130855844044998)) (node (lf 140204444672183) (lf 115462009143366) (lf 140204444672183) (lf 140204444672183)) (lf 3359103)) (node (node (lf 12617883788) (lf 9372080995515052818484) (lf 12617883788) (lf 12617883788)) (node (lf 135804116066455) (lf 9224065668171392303116) (lf 135804116066455) (lf 135804116066455)) (lf 69827243728991) (lf 98960878886964))) (node (node (node (lf 24740957921293) (lf 9372080980121890029592) (lf 24740957921293) (lf 24740957921293)) (node (lf 67624059232283) (lf 945844441829752844) (lf 67624059232283) (lf 67624059232283)) (node (lf 1908841) (lf 1126008766681628692) (lf 1908841) (lf 1908841)) (lf 3522847)) (node (node (lf 31337759301653) (lf 6715398556030482104350) (lf 31337759301653) (lf 31337759301653)) (node (lf 2105529) (lf 127554154201126) (lf 2105529) (lf 2105529)) (node (lf 111225898279994892218925104) (lf 16778215460) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3490145)) (node (node (lf 1319065) (lf 7896017206044386557996) (lf 1319065) (lf 1319065)) (node (lf 16174948557) (lf 9224011622776840503304) (lf 16174948557) (lf 16174948557)) (node (lf 136905775554793) (lf 14093746258) (lf 136905775554793) (lf 136905775554793)) (lf 1134986279256612880)) (node (node (lf 3288702993) (lf 9371927876426256826426) (lf 3288702993) (lf 3288702993)) (node (lf 14564384981) (lf 115458116829196) (lf 14564384981) (lf 14564384981)) (lf 2105473) (lf 139646433034307))) (node (node (node (lf 9961593105864873598986) (lf 9371657643955939688476) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4094009373) (lf 1071945231530573838) (lf 4094009373) (lf 4094009373)) (node (lf 136355549880488) (lf 10066624534) (lf 136355549880488) (lf 136355549880488)) (lf 3309867)) (node (node (lf 50029859676187) (lf 9297996769550045495326) (lf 50029859676187) (lf 50029859676187)) (node (lf 1630279) (lf 1071964470836232225) (lf 1630279) (lf 1630279)) (node (lf 66528305913909) (lf 15972810790) (lf 66528305913909) (lf 66528305913909)) (lf 3285391)) (node (node (lf 57727112241161) (lf 9150503889449974857772) (lf 57727112241161) (lf 57727112241161)) (node (lf 133055538446547) (lf 9076680864566774104072) (lf 133055538446547) (lf 133055538446547)) (node (lf 13946297033705294348346) (lf 137454926381166) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 837755297094647836)) (node (node (lf 168229171806259) (lf 8855401037858544992332) (lf 168229171806259) (lf 168229171806259)) (node (lf 16779010258) (lf 1098956382188765198) (lf 16779010258) (lf 16779010258)) (lf 3285391) (lf 6862891436130552741904))) (node (node (node (lf 82209907429036952849072136) (lf 8855247889082935050268) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341883) (lf 10805755926) (lf 8523341883) (lf 8523341883)) (node (lf 68726792233005) (lf 10335076378) (lf 68726792233005) (lf 68726792233005)) (lf 3547567)) (node (node (lf 51129237069845) (lf 7822230227550390878248) (lf 51129237069845) (lf 51129237069845)) (node (lf 59928820162629) (lf 17248878696) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298276040563618513108) (lf 1126027458379579442) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3342711)) (node (node (lf 7181033483) (lf 7600878309163263246382) (lf 7181033483) (lf 7181033483)) (node (lf 134154915848388) (lf 9224470989938833129480) (lf 134154915848388) (lf 134154915848388)) (lf 2072701) (lf 1116985074618228776)) (node (node (lf 65424633258023) (lf 9372063014101892137072) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376087583) (lf 108861181181966) (lf 6376087583) (lf 6376087583)) (lf 3408145) (lf 7822230214356251344912)))) (node (node (node (node (lf 1188989886728896521) (lf 8855193843688383250456) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12416639157) (lf 88519813726216) (lf 12416639157) (lf 12416639157)) (node (lf 1712289) (lf 311316) (lf 1712289) (lf 1712289)) (lf 3244315)) (node (node (lf 1252047977422454807) (lf 9372080982320913285148) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 96718788214909369626001440) (lf 141302814277668) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 140203773485231) (lf 1044943972181000228) (lf 140203773485231) (lf 140203773485231)) (lf 3391829)) (node (node (lf 87421577519247) (lf 9298275998224501112872) (lf 87421577519247) (lf 87421577519247)) (node (lf 1712209) (lf 137449758998636) (lf 1712209) (lf 1712209)) (node (lf 1144050661371822262) (lf 134153707094086) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 3473791)) (node (node (lf 7449468967) (lf 9372026953419035902006) (lf 7449468967) (lf 7449468967)) (node (lf 1108004270018969750) (lf 76973061996556) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 115457138711704186634747998) (lf 1080962874132160564))) (node (node (node (lf 9887797121270329483274) (lf 6641539521041959993372) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8254873651) (lf 725162012908371982) (lf 8254873651) (lf 8254873651)) (node (lf 66527500509225) (lf 15972810772) (lf 66527500509225) (lf 66527500509225)) (lf 3309861)) (node (node (lf 84628054144109948558278664) (lf 8043591150937750011934) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9445588753034933305504) (lf 108862456250418) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1153054011731804336) (lf 1099009158747635748) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3195235)) (node (node (lf 160531650773029) (lf 9297969755648862617644) (lf 160531650773029) (lf 160531650773029)) (node (lf 50033618231379) (lf 9224047651573859532808) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641238745) (lf 137453047332946) (lf 136905641238745) (lf 136905641238745)) (lf 810731500307120152)) (node (node (lf 11879702701) (lf 9372062984415078187066) (lf 11879702701) (lf 11879702701)) (node (lf 14564368537) (lf 134149814779916) (lf 14564368537) (lf 14564368537)) (lf 1056881) (lf 1135023662652096579))) (node (node (node (lf 113811198828687) (lf 8855193845887406506012) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107373) (lf 84671052595220) (lf 12685107373) (lf 12685107373)) (node (lf 893035) (lf 9224263832052555104278) (lf 893035) (lf 893035)) (lf 3195187)) (node (node (lf 50031738740763) (lf 8043708244528061857822) (lf 50031738740763) (lf 50031738740763)) (node (lf 1468220762757849154) (lf 13288874054) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1675407238955171892) (lf 13153894450) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3457393)) (node (node (lf 127555161366664) (lf 9298086849239174463532) (lf 127555161366664) (lf 127555161366664)) (node (lf 48933972254741) (lf 9224263824355973709832) (lf 48933972254741) (lf 48933972254741)) (node (lf 139105067229403) (lf 9224444021117626990696) (lf 139105067229403) (lf 139105067229403)) (lf 1080949679992627228)) (node (node (lf 64324987412517) (lf 9298276018015710412876) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241869909) (lf 84671925010446) (lf 6241869909) (lf 6241869909)) (lf 3350935) (lf 7526983229984559317008))) (node (node (node (lf 6493974569610265067656) (lf 7600896313666168111132) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8523341871) (lf 88520753250326) (lf 8523341871) (lf 8523341871)) (node (lf 1957999) (lf 9002893898167406329882) (lf 1957999) (lf 1957999)) (lf 3342661)) (node (node (lf 85837127663781805736280076) (lf 8855274917277769089064) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13960323268) (lf 17248927854) (lf 13960323268) (lf 13960323268)) (node (lf 9298262528114529304756) (lf 9224263857341322543172) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3449251)) (node (node (lf 1342130966160048138) (lf 9371783754641110941742) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 65426780905495) (lf 76968230027276) (lf 65426780905495) (lf 65426780905495)) (lf 68727732019261) (lf 837764093187670060)) (node (node (lf 93696104730989123407757334) (lf 10805583892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8523604047) (lf 127552879132686) (lf 8523604047) (lf 8523604047)) (lf 3522833) (lf 6346382606463792283672))))) (node (node (node (node (node (lf 17314627594) (lf 6198817661073102192664) (lf 17314627594) (lf 17314627594)) (node (lf 1107989974287310998) (lf 725164211529007112) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1056863) (lf 137448483930126) (lf 1056863) (lf 1056863)) (lf 3326229)) (node (node (lf 46731190542357) (lf 9150422815860589019164) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292335) (lf 17248239642) (lf 12819292335) (lf 12819292335)) (node (lf 62129856700463) (lf 10335649818) (lf 62129856700463) (lf 62129856700463)) (lf 3342663)) (node (node (lf 103364831715468) (lf 981877083783888936) (lf 103364831715468) (lf 103364831715468)) (node (lf 1695823) (lf 1044950573076250706) (lf 1695823) (lf 1695823)) (node (lf 69826975031351) (lf 134153572876356) (lf 69826975031351) (lf 69826975031351)) (lf 3219847)) (node (node (lf 3020201997) (lf 9371873826633658515502) (lf 3020201997) (lf 3020201997)) (node (lf 119311441748119) (lf 1098955282677137420) (lf 119311441748119) (lf 119311441748119)) (lf 114852675792886373586534460) (lf 819750794189783086))) (node (node (node (lf 1006739467) (lf 7822230218754297856024) (lf 1006739467) (lf 1006739467)) (node (lf 12416622745) (lf 725164211797442572) (lf 12416622745) (lf 12416622745)) (node (lf 1990885) (lf 7248166932) (lf 1990885) (lf 1990885)) (lf 3473693)) (node (node (lf 100066162573463) (lf 8043537107742221467678) (lf 100066162573463) (lf 100066162573463)) (node (lf 2105535) (lf 134151224066084) (lf 2105535) (lf 2105535)) (node (lf 1080995317913600174) (lf 1126008766681628708) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3359067)) (node (node (lf 1318945) (lf 9297942734051098345516) (lf 1318945) (lf 1318945)) (node (lf 5436448841) (lf 1126035157578367094) (lf 5436448841) (lf 5436448841)) (node (lf 66528440393817) (lf 1071965570348187718) (lf 66528440393817) (lf 66528440393817)) (lf 756683906732064784)) (node (node (lf 130854635831471) (lf 8043735281518988918842) (lf 130854635831471) (lf 130854635831471)) (node (lf 5973401625) (lf 1098955282677383180) (lf 5973401625) (lf 5973401625)) (lf 140204578889967) (lf 1135007169977540662))) (node (node (node (lf 13758603405) (lf 7600770212876601507868) (lf 13758603405) (lf 13758603405)) (node (lf 1126004373065261210) (lf 891801246435426318) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 136905372803301) (lf 1126027458379579412) (lf 136905372803301) (lf 136905372803301)) (lf 3260711)) (node (node (lf 972865490711134344) (lf 837756396941819934) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 46734412161093) (lf 17247862834) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443662547) (lf 13153894438) (lf 16443662547) (lf 16443662547)) (lf 3178857)) (node (node (lf 161631296618535) (lf 8855274919476792344620) (lf 161631296618535) (lf 161631296618535)) (node (lf 120410953392339) (lf 9127100424) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056315) (lf 137454523727976) (lf 2056315) (lf 2056315)) (lf 1134990677303123992)) (node (node (lf 16174686381) (lf 1144034160575987784) (lf 16174686381) (lf 16174686381)) (node (lf 52232909905947) (lf 1098955282677858316) (lf 52232909905947) (lf 52232909905947)) (lf 3162371) (lf 1144050653250650179))) (node (node (node (lf 113261375897743) (lf 8043555121041219354652) (lf 113261375897743) (lf 113261375897743)) (node (lf 16980091061) (lf 115459526115348) (lf 16980091061) (lf 16980091061)) (node (lf 16779165931) (lf 134150485868566) (lf 16779165931) (lf 16779165931)) (lf 3350935)) (node (node (lf 120409073901723) (lf 9371927861033094037534) (lf 120409073901723) (lf 120409073901723)) (node (lf 40136939708425) (lf 1071965573770756166) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104933028053) (lf 15570108466) (lf 139104933028053) (lf 139104933028053)) (lf 3277173)) (node (node (lf 3154485259) (lf 9150566939844758159404) (lf 3154485259) (lf 3154485259)) (node (lf 119311307530437) (lf 134149546344456) (lf 119311307530437) (lf 119311307530437)) (node (lf 138004481663163) (lf 9224471046013926146158) (lf 138004481663163) (lf 138004481663163)) (lf 1080950779504255006)) (node (node (lf 134153036562613) (lf 9372081013107238862932) (lf 134153036562613) (lf 134153036562613)) (node (lf 8389369941) (lf 9529868302) (lf 8389369941) (lf 8389369941)) (lf 3178761) (lf 774698305577123856)))) (node (node (node (node (lf 13154484360) (lf 7895918115857467949080) (lf 13154484360) (lf 13154484360)) (node (lf 3825655833) (lf 9127075848) (lf 3825655833) (lf 3825655833)) (node (lf 1056857) (lf 10066509844) (lf 1056857) (lf 1056857)) (lf 3326231)) (node (node (lf 1243039680132513813) (lf 8043708243428550230044) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 17114325151) (lf 17247289380) (lf 17114325151) (lf 17114325151)) (node (lf 13503584177088541343790) (lf 137449289236506) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3457357)) (node (node (lf 52228882915351) (lf 8855419032465845207080) (lf 52228882915351) (lf 52228882915351)) (node (lf 114912858267791) (lf 127554154233960) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204444672243) (lf 9224416979728653418564) (lf 140204444672243) (lf 140204444672243)) (lf 3441021)) (node (node (lf 12617908397) (lf 8043618184630142189620) (lf 12617908397) (lf 12617908397)) (node (lf 135804116164807) (lf 693631311784656908) (lf 135804116164807) (lf 135804116164807)) (lf 140754468896956) (lf 1116988373153112110))) (node (node (node (lf 122891) (lf 8043618169236979400728) (lf 122891) (lf 122891)) (node (lf 16711622809) (lf 891801246301208588) (lf 16711622809) (lf 16711622809)) (node (lf 15638241477) (lf 13288128532) (lf 15638241477) (lf 15638241477)) (lf 3408159)) (node (node (lf 117659959279767) (lf 7527046288075924013086) (lf 117659959279767) (lf 117659959279767)) (node (lf 2105533) (lf 1318950) (lf 2105533) (lf 2105533)) (node (lf 62129856946281) (lf 15972810788) (lf 62129856946281) (lf 62129856946281)) (lf 3408225)) (node (node (lf 270353) (lf 7527082324569524437036) (lf 270353) (lf 270353)) (node (lf 14027448525) (lf 9224002615577585745928) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445950812216) (lf 9224471024023693590598) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 954842291477438480)) (node (node (lf 3288719401) (lf 8855419042361449857082) (lf 3288719401) (lf 3288719401)) (node (lf 8120901705) (lf 9224254819355742208012) (lf 8120901705) (lf 8120901705)) (lf 1153061709118619838) (lf 131948912115779))) (node (node (node (lf 43432789811215) (lf 8855148809891132719132) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124061) (lf 17248141326) (lf 4094124061) (lf 4094124061)) (node (lf 1117024664621449384) (lf 1126035154961088532) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3195179)) (node (node (lf 1269787) (lf 8043618172535514284062) (lf 1269787) (lf 1269787)) (node (lf 1459212463857246274) (lf 13154656324) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 2007157) (lf 14093533222) (lf 2007157) (lf 2007157)) (lf 3178861)) (node (node (lf 31338833174565) (lf 1116987273641525292) (lf 31338833174565) (lf 31338833174565)) (node (lf 119861130461395) (lf 9127215112) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727731871803) (lf 16778215532) (lf 68727731871803) (lf 68727731871803)) (lf 774704902311346204)) (node (node (lf 32439284441139) (lf 1144052852273938504) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357961242) (lf 9224470992137856385036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227907) (lf 7526956208386795044880))) (node (node (node (lf 44533509398537) (lf 6862999529118679597084) (lf 44533509398537) (lf 44533509398537)) (node (lf 4228341815) (lf 17247862804) (lf 4228341815) (lf 4228341815)) (node (lf 68727060930637) (lf 9224443976037650251798) (lf 68727060930637) (lf 68727060930637)) (lf 3473729)) (node (node (lf 119859250954395) (lf 783718698971414568) (lf 119859250954395) (lf 119859250954395)) (node (lf 99135754527527676485877768) (lf 14093918290) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104664461525) (lf 16509747250) (lf 139104664461525) (lf 139104664461525)) (lf 3211639)) (node (node (lf 7181017099) (lf 9372026947921477763116) (lf 7181017099) (lf 7181017099)) (node (lf 1098997070630109380) (lf 1125974681821478920) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 9372081034554964132026) (lf 92363809120296)) (node (node (lf 1499191) (lf 9298276025712291807322) (lf 1499191) (lf 1499191)) (node (lf 6376087639) (lf 8560172033800502018062) (lf 6376087639) (lf 6376087639)) (lf 3211535) (lf 9150359758868735950864)))) (node (node (node (node (lf 40134926016521) (lf 6715371531134182948888) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825541145) (lf 945844441561317384) (lf 3825541145) (lf 3825541145)) (node (lf 2105561) (lf 108856349065236) (lf 2105561) (lf 2105561)) (lf 3473689)) (node (node (lf 47832447000599) (lf 9298140883638609985564) (lf 47832447000599) (lf 47832447000599)) (node (lf 1056831) (lf 2105380) (lf 1056831) (lf 1056831)) (node (lf 140203907735727) (lf 409636) (lf 140203907735727) (lf 140203907735727)) (lf 3277139)) (node (node (lf 86441664369572614550798358) (lf 9150666016837537234984) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 114363102445710) (lf 1126027460996972648) (lf 114363102445710) (lf 114363102445710)) (node (lf 136905775308983) (lf 127556637229126) (lf 136905775308983) (lf 136905775308983)) (lf 3383707)) (node (node (lf 103365905588364) (lf 8043618185729653817398) (lf 103365905588364) (lf 103365905588364)) (node (lf 1108004270019068102) (lf 891789696731217932) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 69827243728959) (lf 918833285130903604))) (node (node (node (lf 42333143965709) (lf 6198817663272125448220) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228341787) (lf 141296640294924) (lf 4228341787) (lf 4228341787)) (node (lf 66528037642313) (lf 14093533204) (lf 66528037642313) (lf 66528037642313)) (lf 3178789)) (node (node (lf 31337759301641) (lf 6862972508620426952734) (lf 31337759301641) (lf 31337759301641)) (node (lf 1450145) (lf 17247862822) (lf 1450145) (lf 1450145)) (node (lf 132507191877809) (lf 115455969345572) (lf 132507191877809) (lf 132507191877809)) (lf 3514795)) (node (node (lf 1319057) (lf 8043591158634331406380) (lf 1319057) (lf 1319057)) (node (lf 14027432081) (lf 9126969352) (lf 14027432081) (lf 14027432081)) (node (lf 136905775554777) (lf 130855977467986) (lf 136905775554777) (lf 136905775554777)) (lf 1143993478645571600)) (node (node (lf 3288670225) (lf 9150666026733141884986) (lf 3288670225) (lf 3288670225)) (node (lf 16711885015) (lf 127552744914956) (lf 16711885015) (lf 16711885015)) (lf 1056895) (lf 1080976068271767619))) (node (node (node (lf 96217938927759) (lf 6641584557038233780252) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107757) (lf 1098966829294845966) (lf 8389107757) (lf 8389107757)) (node (lf 1925227) (lf 1125982378402283542) (lf 1925227) (lf 1925227)) (lf 3326251)) (node (node (lf 50029725442059) (lf 9371783745845017919518) (lf 50029725442059) (lf 50029725442059)) (node (lf 47834058006599) (lf 1157559257807093828) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727329169461) (lf 16778215462) (lf 68727329169461) (lf 68727329169461)) (lf 3309935)) (node (node (lf 57727112224777) (lf 9371864818334892130348) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 9224254817156718952456) (lf 1744981) (lf 1744981)) (node (lf 140204713140467) (lf 135256305746036) (lf 140204713140467) (lf 140204713140467)) (lf 85766739353628)) (node (node (lf 1482805) (lf 8855419052257054507084) (lf 1482805) (lf 1482805)) (node (lf 14698561690) (lf 1107963581577723918) (lf 14698561690) (lf 14698561690)) (lf 3293443) (lf 8043483056850111528976))) (node (node (node (lf 82209907429036952849055752) (lf 6863008536317934354460) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309023) (lf 17248206870) (lf 4228309023) (lf 4228309023)) (node (lf 13429788193594314408012) (lf 10335174682) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3178821)) (node (node (lf 51129237069837) (lf 7896026211044618059816) (lf 51129237069837) (lf 51129237069837)) (node (lf 59928551661581) (lf 1319020) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298276040563618513076) (lf 134148204101682) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3375481)) (node (node (lf 7181131787) (lf 8855256906177794457646) (lf 7181131787) (lf 7181131787)) (node (lf 1761367) (lf 9224479997138087886856) (lf 1761367) (lf 1761367)) (lf 68727732084845) (lf 1134999473396146216)) (node (node (lf 65424633258007) (lf 9372081028500401651824) (lf 65424633258007) (lf 65424633258007)) (node (lf 6376054863) (lf 8781541969884674048014) (lf 6376054863) (lf 6376054863)) (lf 3440913) (lf 8043618164838932889616)))) (node (node (node (node (lf 1188989886728962057) (lf 6641602569237720039448) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12416639145) (lf 1071945231127920648) (lf 12416639145) (lf 12416639145)) (node (lf 140751985574048) (lf 130849265991700) (lf 140751985574048) (lf 140751985574048)) (lf 3277083)) (node (node (lf 1252047979033067543) (lf 6641584558137745408030) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1564861) (lf 10805411876) (lf 1564861) (lf 1564861)) (node (lf 131407411798191) (lf 108858899480612) (lf 131407411798191) (lf 131407411798191)) (lf 3424597)) (node (node (lf 720663361889681550) (lf 9372062974519473537064) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5436465229) (lf 141304022384748) (lf 5436465229) (lf 5436465229)) (node (lf 1117028513516011702) (lf 135253218738246) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 3506559)) (node (node (lf 7449468943) (lf 9372062982216054931510) (lf 7449468943) (lf 7449468943)) (node (lf 1777753) (lf 1098955282677268492) (lf 1777753) (lf 1777753)) (lf 115457138711704186634747966) (lf 1116991671687995444))) (node (node (node (lf 9887797121271134789642) (lf 6715326497336932417564) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 67623924949019) (lf 725164211931660302) (lf 67623924949019) (lf 67623924949019)) (node (lf 1621361844068098120) (lf 16375513108) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3326245)) (node (node (lf 84628054252200188107210772) (lf 8855247890182446678046) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 565315) (lf 1318962) (lf 565315) (lf 565315)) (node (lf 1153054011731607728) (lf 1126035154961088548) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3228003)) (node (node (lf 160532187643941) (lf 9371756731943835041836) (lf 160532187643941) (lf 160532187643941)) (node (lf 12470404365078758056002) (lf 7305604282303086018568) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9445854497302812360920) (lf 15570141288) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 819738699561877528)) (node (node (lf 11879702697) (lf 1080977167783411784) (lf 11879702697) (lf 11879702697)) (node (lf 16711884953) (lf 135249326424076) (lf 16711884953) (lf 16711884953)) (lf 2105599) (lf 1117024657037197379))) (node (node (node (lf 95668115996815) (lf 6641602571436743295004) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685107357) (lf 10804822036) (lf 12685107357) (lf 12685107357)) (node (lf 8255299691) (lf 115458787917846) (lf 8255299691) (lf 8255299691)) (lf 3277107)) (node (node (lf 10404224882845128286218) (lf 8043744273325080887326) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 14362984647) (lf 13288611910) (lf 14362984647) (lf 14362984647)) (node (lf 139104933028083) (lf 107759387836466) (lf 139104933028083) (lf 139104933028083)) (lf 3482023)) (node (node (lf 127555698237576) (lf 9371873825534146887724) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327135043605) (lf 115457848393736) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067163867) (lf 9224471042715391262824) (lf 139105067163867) (lf 139105067163867)) (lf 1116978477548462108)) (node (node (lf 64324987412501) (lf 9372081008709192351820) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241869901) (lf 882783596853886990) (lf 6241869901) (lf 6241869901)) (lf 3449251) (lf 8043492064049366286352))) (node (node (node (lf 7674638256168252850316) (lf 7822257242551085383708) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8523341855) (lf 1071945232067444758) (lf 8523341855) (lf 8523341855)) (node (lf 69826572574827) (lf 108861986488346) (lf 69826572574827) (lf 69826572574827)) (lf 3162439)) (node (node (lf 85837127663781805736230924) (lf 9150422822457658785832) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 114362968211596) (lf 16375881844) (lf 114362968211596) (lf 114362968211596)) (node (lf 9298276040562678857908) (lf 115461874925636) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3473785)) (node (node (lf 1342130966965354506) (lf 1080959575597318190) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 103367511432038939215151174) (lf 882782497342128140) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 68727329366109) (lf 954857684640227372)) (node (node (lf 135802102669463) (lf 2105377) (lf 135802102669463) (lf 135802102669463)) (node (lf 6375989279) (lf 9530343438) (lf 6375989279) (lf 6375989279)) (lf 3178773) (lf 6641530511643681980440))))) (node (node (node (node (node (lf 1155209) (lf 6641539518842936737816) (lf 1155209) (lf 1155209)) (node (lf 135252279746710) (lf 88519813136392) (lf 135252279746710) (lf 135252279746710)) (node (lf 761945) (lf 1044913186124136462) (lf 761945) (lf 761945)) (lf 3211543)) (node (node (lf 46732801155093) (lf 9297996768450533867548) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292319) (lf 1044923634571608090) (lf 12819292319) (lf 12819292319)) (node (lf 69826438094895) (lf 130852219371546) (lf 69826438094895) (lf 69826438094895)) (lf 3424585)) (node (node (lf 1302559) (lf 1144006672785145896) (lf 1302559) (lf 1302559)) (node (lf 61028197523471) (lf 1098993768604794962) (lf 61028197523471) (lf 61028197523471)) (node (lf 1684415537923154006) (lf 135253084520516) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3277179)) (node (node (lf 7315234853) (lf 9150666020136072118318) (lf 7315234853) (lf 7315234853)) (node (lf 135804250415303) (lf 1125976880844013580) (lf 135804250415303) (lf 135804250415303)) (lf 139105067245757) (lf 837765192699297838))) (node (node (node (lf 1812045835) (lf 8855247886883911794712) (lf 1812045835) (lf 1812045835)) (node (lf 16711622837) (lf 141296639705100) (lf 16711622837) (lf 16711622837)) (node (lf 1990891) (lf 137447141163028) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 117658348617879) (lf 6420241643651337650206) (lf 117658348617879) (lf 117658348617879)) (node (lf 1548473) (lf 137449758998564) (lf 1548473) (lf 1548473)) (node (lf 1144046262788145326) (lf 14093533220) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3391835)) (node (node (lf 270367) (lf 6715425585324827770924) (lf 270367) (lf 270367)) (node (lf 7583965257) (lf 630578717978099720) (lf 7583965257) (lf 7583965257)) (node (lf 66528440393785) (lf 1126008766681940038) (lf 66528440393785) (lf 66528440393785)) (lf 774698305241579536)) (node (node (lf 1071961176731410574) (lf 8855392020763685584954) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5973385289) (lf 1125976880844259340) (lf 5973385289) (lf 5973385289)) (lf 140204578889919) (lf 1080966172667043898))) (node (node (node (lf 918828892453732493) (lf 7822131141761518780444) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1548349) (lf 9529729038) (lf 1548349) (lf 1548349)) (node (lf 132506789388457) (lf 130849266565140) (lf 132506789388457) (lf 132506789388457)) (lf 3309863)) (node (node (lf 972878685320454294) (lf 7600896314765679738910) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 11953868503918762827842) (lf 130852689133618) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 16846348531) (lf 1071964470836232230) (lf 16846348531) (lf 16846348531)) (lf 3211625)) (node (node (lf 161631833489447) (lf 963864884029227052) (lf 161631833489447) (lf 161631833489447)) (node (lf 133605092925651) (lf 1125974681820889096) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827377979499) (lf 15972810860) (lf 69827377979499) (lf 69827377979499)) (lf 1143997876692082712)) (node (node (lf 11879653521) (lf 1135039055815114824) (lf 11879653521) (lf 11879653521)) (node (lf 67626341195803) (lf 1125976880844734476) (lf 67626341195803) (lf 67626341195803)) (lf 3187075) (lf 5756068777307456864272))) (node (node (node (lf 1187857) (lf 9297933718055750565916) (lf 1187857) (lf 1187857)) (node (lf 12684992669) (lf 127554154201108) (lf 12684992669) (lf 12684992669)) (node (lf 68726792478797) (lf 135249997512726) (lf 68726792478797) (lf 68726792478797)) (lf 3375425)) (node (node (lf 102265185861787) (lf 6641602578033813061672) (lf 102265185861787) (lf 102265185861787)) (node (lf 57729259986953) (lf 1098987171535028294) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104933028021) (lf 884786) (lf 139104933028021) (lf 139104933028021)) (lf 3309941)) (node (node (lf 7181033517) (lf 9298140892434703007788) (lf 7181033517) (lf 7181033517)) (node (lf 134704738771155) (lf 135249057988616) (lf 134704738771155) (lf 134704738771155)) (lf 9372081034555501134042) (lf 1116979577060089886)) (node (node (lf 16376070325) (lf 8855419057754612645974) (lf 16376070325) (lf 16376070325)) (node (lf 6241820701) (lf 1044913185855258638) (lf 6241820701) (lf 6241820701)) (lf 3211529) (lf 7895981161854204739600)))) (node (node (node (node (lf 1122313) (lf 8043492068447412797464) (lf 1122313) (lf 1122313)) (node (lf 8120639543) (lf 10805641224) (lf 8120639543) (lf 8120639543)) (node (lf 729121) (lf 1125982378402168852) (lf 729121) (lf 729121)) (lf 3375385)) (node (node (lf 1237015) (lf 8043735265026314502172) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 10804936740) (lf 516157) (lf 516157)) (node (lf 140203907735787) (lf 108856349081636) (lf 140203907735787) (lf 140203907735787)) (lf 3539277)) (node (node (lf 34636696870927) (lf 9150566937645734903848) (lf 34636696870927) (lf 34636696870927)) (node (lf 131405666967695) (lf 141302814310504) (lf 131405666967695) (lf 131405666967695)) (node (lf 136905775538391) (lf 1126007667170312260) (lf 136905775538391) (lf 136905775538391)) (lf 3473789)) (node (node (lf 11812577420) (lf 9371864822732938641460) (lf 11812577420) (lf 11812577420)) (node (lf 118211661586583) (lf 8559982881516640485388) (lf 118211661586583) (lf 118211661586583)) (lf 2089087) (lf 1144009971319988270))) (node (node (node (lf 221195) (lf 7896134288639582126104) (lf 221195) (lf 221195)) (node (lf 1531963) (lf 10805673996) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 1071965570347876372) (lf 16443547845) (lf 16443547845)) (lf 3440927)) (node (node (lf 1253401) (lf 7600833264370896437278) (lf 1253401) (lf 1253401)) (node (lf 1515697) (lf 2105382) (lf 1515697) (lf 1515697)) (node (lf 111225898279995991998988336) (lf 16375513124) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3440993)) (node (node (lf 1319071) (lf 7600869300864496861228) (lf 1319071) (lf 1319071)) (node (lf 16174948559) (lf 7231763262812585050120) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445145505848) (lf 9224480031222948347974) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1080943082922860560)) (node (node (lf 3288719377) (lf 9150566947541339553850) (lf 3288719377) (lf 3288719377)) (node (lf 5973286937) (lf 108861046964236) (lf 5973286937) (lf 5973286937)) (lf 1153061709118554302) (lf 136347495497795))) (node (node (node (lf 43433863553039) (lf 9150296715071022415900) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107771) (lf 1044923633766301710) (lf 8389107771) (lf 8389107771)) (node (lf 131957033566376) (lf 84672461881366) (lf 131957033566376) (lf 131957033566376)) (lf 3244331)) (node (node (lf 17044376608779) (lf 8855274911780210950174) (lf 17044376608779) (lf 17044376608779)) (node (lf 14295867589) (lf 17248583748) (lf 14295867589) (lf 14295867589)) (node (lf 68727597867093) (lf 15570108454) (lf 68727597867093) (lf 68727597867093)) (lf 3211631)) (node (node (lf 22542605918217) (lf 7600977387255553949740) (lf 22542605918217) (lf 22542605918217)) (node (lf 133055269994707) (lf 107761266884616) (lf 133055269994707) (lf 133055269994707)) (node (lf 69827243630683) (lf 134156391448686) (lf 69827243630683) (lf 69827243630683)) (lf 783712101566103580)) (node (node (lf 168228903354419) (lf 8855365009061525962828) (lf 168228903354419) (lf 168228903354419)) (node (lf 12765696389844770185242) (lf 78068681179150) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3252619) (lf 7895891089861657165840))) (node (node (node (lf 82209907356971112272592904) (lf 7822230220953321111580) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4228341807) (lf 130852689133588) (lf 4228341807) (lf 4228341807)) (node (lf 68727060930605) (lf 10335059994) (lf 68727060930605) (lf 68727060930605)) (lf 3506497)) (node (node (lf 119859250970779) (lf 8855220874082240544808) (lf 119859250970779) (lf 119859250970779)) (node (lf 99135754527527676485861384) (lf 17248698450) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139104664461493) (lf 16778215474) (lf 139104664461493) (lf 139104664461493)) (lf 3252619)) (node (node (lf 3959808011) (lf 9298276000423524368428) (lf 3959808011) (lf 3959808011)) (node (lf 118761551708356) (lf 9224443968341068857352) (lf 118761551708356) (lf 118761551708356)) (lf 9298289549712696230074) (lf 918826688061136936)) (node (node (lf 34638307680295) (lf 9372063002007264231514) (lf 34638307680295) (lf 34638307680295)) (node (lf 6376087631) (lf 8781532962685419290638) (lf 6376087631) (lf 6376087631)) (lf 3244303) (lf 6715398548333900709904)))) (node (node (node (node (lf 40134926082057) (lf 756688305114120216) (lf 40134926082057) (lf 40134926082057)) (node (lf 8120639529) (lf 1044923633363648520) (lf 8120639529) (lf 8120639529)) (node (lf 1777825) (lf 294932) (lf 1777825) (lf 1777825)) (lf 3490073)) (node (node (lf 47832447049751) (lf 9371927859933582409756) (lf 47832447049751) (lf 47832447049751)) (node (lf 466993) (lf 115459526115364) (lf 466993) (lf 466993)) (node (lf 132507191861423) (lf 13153894436) (lf 132507191861423) (lf 132507191861423)) (lf 3293523)) (node (node (lf 86441664369572614550798350) (lf 9298239969427482083368) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 130855844044942) (lf 141303216980076) (lf 130855844044942) (lf 130855844044942)) (node (lf 140204310192311) (lf 13288439878) (lf 140204310192311) (lf 140204310192311)) (lf 3408255)) (node (node (lf 1433647) (lf 1144014369366540342) (lf 1433647) (lf 1433647)) (node (lf 972895731106496662) (lf 9395535884) (lf 972895731106496662) (lf 972895731106496662)) (lf 69827243663423) (lf 954862082686738484))) (node (node (node (lf 42334217707533) (lf 6346391615862070296604) (lf 42334217707533) (lf 42334217707533)) (node (lf 67624193450011) (lf 1071945231396356108) (lf 67624193450011) (lf 67624193450011)) (node (lf 66528037642281) (lf 15570108436) (lf 66528037642281) (lf 66528037642281)) (lf 3195173)) (node (node (lf 48929945346057) (lf 8043564129339985739806) (lf 48929945346057) (lf 48929945346057)) (node (lf 2105521) (lf 135250735710246) (lf 2105521) (lf 2105521)) (node (lf 132506789224625) (lf 1099005860212703268) (lf 132506789224625) (lf 132506789224625)) (lf 3539297)) (node (node (lf 29140078370853) (lf 8855247897879028072492) (lf 29140078370853) (lf 29140078370853)) (node (lf 16174948497) (lf 1125974681820758024) (lf 16174948497) (lf 16174948497)) (node (lf 136905775456473) (lf 134154512400466) (lf 136905775456473) (lf 136905775456473)) (lf 756688304778575896)) (node (node (lf 7583703081) (lf 9298239979323086733370) (lf 7583703081) (lf 7583703081)) (node (lf 14564384921) (lf 9396125708) (lf 14564384921) (lf 14564384921)) (lf 1056893) (lf 1080980466318344259))) (node (node (node (lf 113810124972175) (lf 6862945485923151052828) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107741) (lf 1107974028549603342) (lf 8389107741) (lf 8389107741)) (node (lf 7449976939) (lf 107762206408726) (lf 7449976939) (lf 7449976939)) (lf 3506479)) (node (node (lf 50031738724379) (lf 981871586225750046) (lf 50031738724379) (lf 50031738724379)) (node (lf 1468216364308684866) (lf 1157560357318737988) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1675407239156768820) (lf 127550597431334) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3342703)) (node (node (lf 101166882300040) (lf 8043708252224643252268) (lf 101166882300040) (lf 101166882300040)) (node (lf 46734814781461) (lf 108860778528776) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204713140459) (lf 137455463252086) (lf 140204713140459) (lf 140204713140459)) (lf 927827290380328988)) (node (node (lf 33538661834789) (lf 9150666036628746534988) (lf 33538661834789) (lf 33538661834789)) (node (lf 137453652033690) (lf 1125977980355641358) (lf 137453652033690) (lf 137453652033690)) (lf 3318163) (lf 6346391609265000529936))) (node (node (node (lf 114908697059469) (lf 8043600157037493141532) (lf 114908697059469) (lf 114908697059469)) (node (lf 8523341879) (lf 1044923634303172630) (lf 8523341879) (lf 8523341879)) (node (lf 13429788193594314407980) (lf 107762474844186) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260741)) (node (node (lf 85835946946058649289785356) (lf 837761894499958824) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12249052440094493409292) (lf 2105452) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9298276040563618382004) (lf 108864805060676) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3408249)) (node (node (lf 1342104577880981514) (lf 8043618181331607306286) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 65426781003847) (lf 78074720927756) (lf 65426781003847) (lf 65426781003847)) (lf 68727732084797) (lf 810742495423397932)) (node (node (lf 65424633159703) (lf 9372081032898448162936) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523604055) (lf 9224263827654508593166) (lf 8523604055) (lf 8523604055)) (lf 3457297) (lf 9372080975723843518480)))) (node (node (node (node (lf 10268844169) (lf 7527046284777389129752) (lf 10268844169) (lf 10268844169)) (node (lf 12416639129) (lf 1098966828892192776) (lf 12416639129) (lf 12416639129)) (node (lf 876611) (lf 108856349179924) (lf 876611) (lf 876611)) (lf 3375389)) (node (node (lf 100615985504407) (lf 6715371534432717832222) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564857) (lf 17247862820) (lf 1564857) (lf 1564857)) (node (lf 140203773255855) (lf 1071965570347876388) (lf 140203773255855) (lf 140203773255855)) (lf 3359063)) (node (node (lf 855771900802187414) (lf 6641611587432091074604) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5436465225) (lf 1099009161767583854) (lf 5436465225) (lf 5436465225)) (node (lf 1144050111280234678) (lf 137452242026566) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 3539327)) (node (node (lf 61026049777679) (lf 9372080996614564446262) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973401685) (lf 9395552268) (lf 5973401685) (lf 5973401685)) (lf 115457138711704186634616894) (lf 1135006070465912884))) (node (node (node (lf 10537279629) (lf 6862900449926877265948) (lf 10537279629) (lf 10537279629)) (node (lf 8254873627) (lf 88520215789582) (lf 8254873627) (lf 8254873627)) (node (lf 1621361844068098088) (lf 16509747220) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3162407)) (node (node (lf 84628054252200188107210760) (lf 6863008537417445982238) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 581699) (lf 2105394) (lf 581699) (lf 581699)) (node (lf 1153054011328954544) (lf 108856349179942) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3260771)) (node (node (lf 160532187676709) (lf 837764093523214380) (lf 160532187676709) (lf 160532187676709)) (node (lf 1522263958689046594) (lf 84671522357256) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9445854497302812229816) (lf 130857453863016) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 83567716098072)) (node (node (lf 11879702673) (lf 1117005965339246664) (lf 11879702673) (lf 11879702673)) (node (lf 1117012018962530456) (lf 137448349712396) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 2105597) (lf 1135039055815114819))) (node (node (node (lf 113260302041231) (lf 6862963500321660567580) (lf 113260302041231) (lf 113260302041231)) (node (lf 16980091067) (lf 17247272980) (lf 16980091067) (lf 16980091067)) (node (lf 909419) (lf 127553416003606) (lf 909419) (lf 909419)) (lf 3309875)) (node (node (lf 10404368998033204142090) (lf 8855419026968287068190) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1687751) (lf 17248600134) (lf 1687751) (lf 1687751)) (node (lf 139104664576213) (lf 13288128562) (lf 139104664576213) (lf 139104664576213)) (lf 3506545)) (node (node (lf 1044936280432255112) (lf 9150539918246993887276) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 102762089264516544363790356) (lf 127552476479496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139105067032763) (lf 9224480049914646020200) (lf 139105067032763) (lf 139105067032763)) (lf 1134992876326379548)) (node (node (lf 64324987297813) (lf 9150666037728258162766) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369947) (lf 9529753614) (lf 8389369947) (lf 8389369947)) (lf 3482023) (lf 6420223621556246741008))) (node (node (node (lf 7674638256168252850312) (lf 7896044218846057807900) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819325103) (lf 1098966829831716886) (lf 12819325103) (lf 12819325103)) (node (lf 62129856929871) (lf 8560181047596826542106) (lf 62129856929871) (lf 62129856929871)) (lf 3211591)) (node (node (lf 87971467575436) (lf 9297996775047603634216) (lf 87971467575436) (lf 87971467575436)) (node (lf 13960323212) (lf 17248977012) (lf 13960323212) (lf 13960323212)) (node (lf 2023543) (lf 127556503011396) (lf 2023543) (lf 2023543)) (lf 3506553)) (node (node (lf 1342130966965370890) (lf 1116988373153153070) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 103366625961301253300994070) (lf 891789696731086860) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 68727329366077) (lf 1080958476085649452)) (node (node (lf 135802505322647) (lf 137449759055994) (lf 135802505322647) (lf 135802505322647)) (node (lf 8523603999) (lf 130851414065166) (lf 8523603999) (lf 8523603999)) (lf 3195157) (lf 6862891440528599253016))))) (node (node (node (node (node (lf 1613961) (lf 6862900447727854010392) (lf 1613961) (lf 1613961)) (node (lf 1107989974287310998) (lf 88519813152776) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 761937) (lf 9224416950041839468558) (lf 761937) (lf 761937)) (lf 3277079)) (node (node (lf 46732801187861) (lf 9371783744745506291740) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325175) (lf 1157555956453589018) (lf 17114325175) (lf 17114325175)) (node (lf 13503584177088541573198) (lf 134150754304026) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3457353)) (node (node (lf 17044242358287) (lf 8855364989270316662824) (lf 17044242358287) (lf 17044242358287)) (node (lf 100949364644900102929432590) (lf 1108000967859552338) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1684412239320891446) (lf 137452107808836) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3391869)) (node (node (lf 7315234829) (lf 9298239972726016966702) (lf 7315234829) (lf 7315234829)) (node (lf 119311441649815) (lf 82472767504396) (lf 119311441649815) (lf 119311441649815)) (lf 140754468946164) (lf 963865983540813870))) (node (node (node (lf 106507) (lf 9297969744653746339864) (lf 106507) (lf 106507)) (node (lf 12416524441) (lf 88520081686540) (lf 12416524441) (lf 12416524441)) (node (lf 16242262244) (lf 13153894420) (lf 16242262244) (lf 16242262244)) (lf 3522845)) (node (node (lf 117659959230615) (lf 6641602572536254922782) (lf 117659959230615) (lf 117659959230615)) (node (lf 1548465) (lf 141304022384676) (lf 1548465) (lf 1548465)) (node (lf 1144045712696787118) (lf 15570108452) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3318163)) (node (node (lf 270365) (lf 6862999537914772619308) (lf 270365) (lf 270365)) (node (lf 5436416017) (lf 76974940848136) (lf 5436416017) (lf 5436416017)) (node (lf 66528306077753) (lf 9224444002425929318470) (lf 66528306077753) (lf 66528306077753)) (lf 810727102260609040)) (node (node (lf 1071961176731410574) (lf 8043744288718243676218) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120901717) (lf 107761535320076) (lf 8120901717) (lf 8120901717)) (lf 140204578824383) (lf 1116994970222878778))) (node (node (node (lf 1171471) (lf 7895918118056491204636) (lf 1171471) (lf 1171471)) (node (lf 4094124085) (lf 10805690382) (lf 4094124085) (lf 4094124085)) (node (lf 136905372803241) (lf 134148204101652) (lf 136905372803241) (lf 136905372803241)) (lf 3326247)) (node (node (lf 7969822190145161576584) (lf 7822257243650597011486) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1459208065542299714) (lf 134151224066098) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 16577880275) (lf 13288128550) (lf 16577880275) (lf 16577880275)) (lf 3309929)) (node (node (lf 161631833538599) (lf 981879282807144492) (lf 161631833538599) (lf 161631833538599)) (node (lf 133605361361107) (lf 9127116808) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827377979483) (lf 16375513196) (lf 69827377979483) (lf 69827377979483)) (lf 711654507528044572)) (node (node (lf 16174686377) (lf 1144046255204073544) (lf 16174686377) (lf 16174686377)) (node (lf 67626072694811) (lf 9003083041655174840332) (lf 67626072694811) (lf 67626072694811)) (lf 3195139) (lf 6346364587667236257808))) (node (node (node (lf 9346855575561) (lf 6862972507520915324956) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091053) (lf 141302814277652) (lf 16980091053) (lf 16980091053)) (node (lf 68726792478765) (lf 137449020801046) (lf 68726792478765) (lf 68726792478765)) (lf 3408193)) (node (node (lf 119857371906203) (lf 8855211866882985787432) (lf 119857371906203) (lf 119857371906203)) (node (lf 57729259970569) (lf 14093533217) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905641205973) (lf 15972810802) (lf 136905641205973) (lf 136905641205973)) (lf 3342709)) (node (node (lf 3959791627) (lf 9150666019036560490540) (lf 3959791627) (lf 3959791627)) (node (lf 134704470319301) (lf 137448081276936) (lf 134704470319301) (lf 134704470319301)) (lf 9372081034555501134010) (lf 774711499381112872)) (node (node (lf 16376103093) (lf 9150666044325327929434) (lf 16376103093) (lf 16376103093)) (node (lf 6241755165) (lf 1098956382189010958) (lf 6241755165) (lf 6241755165)) (lf 3293453) (lf 8043555114444149587984)))) (node (node (node (node (lf 22541666230281) (lf 6420223625954293252120) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825639449) (lf 9127862280) (lf 3825639449) (lf 3825639449)) (node (lf 106390194915959185433296928) (lf 10334978068) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408153)) (node (node (lf 30238650343447) (lf 8855419025868775440412) (lf 30238650343447) (lf 30238650343447)) (node (lf 516153) (lf 108862456250404) (lf 516153) (lf 516153)) (node (lf 132507192090799) (lf 311332) (lf 132507192090799) (lf 132507192090799)) (lf 3359055)) (node (node (lf 52228882915343) (lf 9298140890235679752232) (lf 52228882915343) (lf 52228882915343)) (node (lf 131405532684431) (lf 1099005863232700520) (lf 131405532684431) (lf 131405532684431)) (node (lf 140204444672215) (lf 9224444001326417690692) (lf 140204444672215) (lf 140204444672215)) (lf 3506557)) (node (node (lf 103365905588364) (lf 8855419039062914973748) (lf 103365905588364) (lf 103365905588364)) (node (lf 135804116164759) (lf 693631315676971020) (lf 135804116164759) (lf 135804116164759)) (lf 69827243729007) (lf 819754092724666420))) (node (node (node (lf 1155085) (lf 9372026936926361485336) (lf 1155085) (lf 1155085)) (node (lf 4094124059) (lf 17248124940) (lf 4094124059) (lf 4094124059)) (node (lf 134155989721284) (lf 1098987168514752532) (lf 134155989721284) (lf 134155989721284)) (lf 3473695)) (node (node (lf 13745439023113) (lf 8043555122140730982430) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515681) (lf 115459526115366) (lf 1515681) (lf 1515681)) (node (lf 111225898279995991730552880) (lf 16509747236) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3473761)) (node (node (lf 1319069) (lf 7822230229749414133804) (lf 1319069) (lf 1319069)) (node (lf 14027448465) (lf 78074452492296) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955257345633878072) (lf 127557442535506) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1116971880478695440)) (node (node (lf 7583703087) (lf 9298140900131284402234) (lf 7583703087) (lf 7583703087)) (node (lf 8120901657) (lf 891789699281633292) (lf 8120901657) (lf 8120901657)) (lf 1153061708850118846) (lf 138546787188803))) (node (node (node (lf 9961593105863934074890) (lf 9297870667660967264284) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4094074909) (lf 88520216379406) (lf 4094074909) (lf 4094074909)) (node (lf 136355080077480) (lf 891795194289356822) (lf 136355080077480) (lf 136355080077480)) (lf 3260715)) (node (node (lf 32437673631771) (lf 9150422816960100646942) (lf 32437673631771) (lf 32437673631771)) (node (lf 125358554316997) (lf 945863684692525124) (lf 125358554316997) (lf 125358554316997)) (node (lf 68727597867061) (lf 884774) (lf 68727597867061) (lf 68727597867061)) (lf 3244399)) (node (node (lf 57727112241189) (lf 8855355984270085161004) (lf 57727112241189) (lf 57727112241189)) (node (lf 133055538430163) (lf 8781532959386884407304) (lf 133055538430163) (lf 133055538430163)) (node (lf 69827243499579) (lf 135255903092846) (lf 69827243499579) (lf 69827243499579)) (lf 810733699330375708)) (node (node (lf 168229171789875) (lf 9298086866831360507980) (lf 168229171789875) (lf 168229171789875)) (node (lf 138003407855771) (lf 9529622542) (lf 138003407855771) (lf 138003407855771)) (lf 3260675) (lf 5829873768000938803216))) (node (node (node (lf 82209907429036952849072140) (lf 8043591149838238384156) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341791) (lf 141303619682324) (lf 4228341791) (lf 4228341791)) (node (lf 62129722466349) (lf 84669643391002) (lf 62129722466349) (lf 62129722466349)) (lf 3522881)) (node (node (lf 15944730714125) (lf 9150368779262130241576) (lf 15944730714125) (lf 15944730714125)) (node (lf 1679437) (lf 15570575464) (lf 1679437) (lf 1679437)) (node (lf 139104664330421) (lf 127550597431346) (lf 139104664330421) (lf 139104664330421)) (lf 3277175)) (node (node (lf 7181131823) (lf 9372080991117006307372) (lf 7181131823) (lf 7181131823)) (node (lf 134154915848402) (lf 9076897037348888281096) (lf 134154915848402) (lf 134154915848402)) (lf 9372076526007534436538) (lf 1080956277062393896)) (node (node (lf 30239992635415) (lf 9298276037806919712880) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523604059) (lf 9224254820455253835790) (lf 8523604059) (lf 8523604059)) (lf 3293455) (lf 783705504831881232)))) (node (node (node (node (lf 1188972293469110281) (lf 7895963151853741735960) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 8120639513) (lf 1157552656710696968) (lf 8120639513) (lf 8120639513)) (node (lf 2105553) (lf 7248052244) (lf 2105553) (lf 2105553)) (lf 3522841)) (node (node (lf 1252030385236410391) (lf 9372026939125384740892) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1056825) (lf 127554154201124) (lf 1056825) (lf 1056825)) (node (lf 140203773485263) (lf 13288128548) (lf 140203773485263) (lf 140203773485263)) (lf 3342675)) (node (node (lf 86441664369572614550765582) (lf 9372026945722454507560) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1071971074416623758) (lf 134151224066156) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1144050661371822294) (lf 130855172161606) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 3441023)) (node (node (lf 3154436111) (lf 7896134305132256542774) (lf 3154436111) (lf 3154436111)) (node (lf 1108004270019068054) (lf 945832893064970252) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 69826975227999) (lf 963869282075697204))) (node (node (node (lf 42334217805837) (lf 6420178592157042720796) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959840795) (lf 88520215658510) (lf 3959840795) (lf 3959840795)) (node (lf 62129453998121) (lf 884756) (lf 62129453998121) (lf 62129453998121)) (lf 3260709)) (node (node (lf 48932092846101) (lf 6862999530218191224862) (lf 48932092846101) (lf 48932092846101)) (node (lf 2105505) (lf 137449758998566) (lf 2105505) (lf 2105505)) (node (lf 1153054011731804368) (lf 1126027458379579428) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3162467)) (node (node (lf 1315079681447624741) (lf 9150395803058917769260) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1728595) (lf 82472499068936) (lf 1728595) (lf 1728595)) (node (lf 136905775456441) (lf 135254024044626) (lf 136905775456441) (lf 136905775456441)) (lf 774702703288090648)) (node (node (lf 7583703057) (lf 9298276008120105762874) (lf 7583703057) (lf 7583703057)) (node (lf 16711885013) (lf 130851279847436) (lf 16711885013) (lf 16711885013)) (lf 1056889) (lf 1117009263874179139))) (node (node (node (lf 113811198713999) (lf 8043537106642709839900) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107381) (lf 1125988427059118094) (lf 12685107381) (lf 12685107381)) (node (lf 8255283307) (lf 108861718052886) (lf 8255283307) (lf 8255283307)) (lf 3162419)) (node (node (lf 50029859659787) (lf 7896134291938117009438) (lf 50029859659787) (lf 50029859659787)) (node (lf 1468220762355195970) (lf 13288128545) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1675405039931916340) (lf 130849266565158) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3441009)) (node (node (lf 127555698294953) (lf 8855364991469339918380) (lf 127555698294953) (lf 127555698294953)) (node (lf 64327135158293) (lf 9002902895471056437256) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204713140443) (lf 9003083092232709718120) (lf 140204713140443) (lf 140204713140443)) (lf 963856087936163868)) (node (node (lf 29140480991253) (lf 9372026965513663807564) (lf 29140480991253) (lf 29140480991253)) (node (lf 16779010202) (lf 82472901722126) (lf 16779010202) (lf 16779010202)) (lf 3326211) (lf 6862900443329807499280))) (node (node (node (lf 114908697059465) (lf 837755297430192156) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228243487) (lf 1157552657650221078) (lf 4228243487) (lf 4228243487)) (node (lf 13429734148749316948012) (lf 8560172040397571784730) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3293509)) (node (node (lf 85837127663781805736280084) (lf 8043618178033072422952) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 114912724033677) (lf 15973228654) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150688575524852891828) (lf 8781541999571487998020) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3424633)) (node (node (lf 1342130966965370924) (lf 9297996778346138517550) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 47834326425623) (lf 9224011624975863758860) (lf 47834326425623) (lf 47834326425623)) (lf 68727732019293) (lf 819749694678155308)) (node (node (lf 93696104730989123407855638) (lf 88520216551438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6376054815) (lf 115458251046926) (lf 6376054815) (lf 6376054815)) (lf 3490065) (lf 5829873772398985314328)))) (node (node (node (node (lf 92919001391241) (lf 7822194189957278826520) (lf 92919001391241) (lf 92919001391241)) (node (lf 16711622839) (lf 1125988426656464904) (lf 16711622839) (lf 16711622839)) (node (lf 23757406274) (lf 409620) (lf 23757406274) (lf 23757406274)) (lf 3391773)) (node (node (lf 118208171548823) (lf 6862945487022662680606) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564849) (lf 130852689133604) (lf 1564849) (lf 1564849)) (node (lf 1144046262788374734) (lf 1098987168514752548) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3424599)) (node (node (lf 855771900802187406) (lf 7600842279266732589100) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 7583965263) (lf 1126030759531855982) (lf 7583965263) (lf 7583965263)) (node (lf 2039929) (lf 9076843028238220197958) (lf 2039929) (lf 2039929)) (lf 684626312694005776)) (node (node (lf 91277957943850287122137102) (lf 981886979388538938) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5973401673) (lf 9395650572) (lf 5973401673) (lf 5973401673)) (lf 115457138711704186097745982) (lf 100060390514742))) (node (node (node (lf 13758505101) (lf 711654507863588892) (lf 13758505101) (lf 13758505101)) (node (lf 104466222637210) (lf 88520215805966) (lf 104466222637210) (lf 104466222637210)) (node (lf 1621357445551554600) (lf 16778215444) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3211559)) (node (node (lf 84628054252200188107194376) (lf 7600878300367170224158) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 680003) (lf 127554154201138) (lf 680003) (lf 680003)) (node (lf 16577896691) (lf 409638) (lf 16577896691) (lf 16577896691)) (lf 3309923)) (node (node (lf 30239724216359) (lf 7600896322462261133356) (lf 30239724216359) (lf 30239724216359)) (node (lf 1522266157712302146) (lf 8559982879317617229832) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9445854497302006923448) (lf 134155988795496) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 1080947480969371672)) (node (node (lf 16174686383) (lf 1080983764853276744) (lf 16174686383) (lf 16174686383)) (node (lf 1794139) (lf 945832894810177548) (lf 1794139) (lf 1794139)) (lf 2105593) (lf 1144046255204073539))) (node (node (node (lf 113261375783055) (lf 7527046286976412385308) (lf 113261375783055) (lf 113261375783055)) (node (lf 12685058221) (lf 10804936724) (lf 12685058221) (lf 12685058221)) (node (lf 1007723) (lf 10067214358) (lf 1007723) (lf 1007723)) (lf 3326259)) (node (node (lf 102815008792731) (lf 9150566932148176764958) (lf 102815008792731) (lf 102815008792731)) (node (lf 1753287) (lf 945864784204152902) (lf 1753287) (lf 1753287)) (node (lf 139104664576181) (lf 1098987168514752562) (lf 139104664576181) (lf 139104664576181)) (lf 3539313)) (node (node (lf 1044936280432255112) (lf 9298113870836938735660) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 102762974726248130400632852) (lf 9127690248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204578791643) (lf 1126034055449444460) (lf 140204578791643) (lf 140204578791643)) (lf 837756396606275614)) (node (node (lf 12617973941) (lf 9298239990318203011150) (lf 12617973941) (lf 12617973941)) (node (lf 6241869853) (lf 882783596853903374) (lf 6241869853) (lf 6241869853)) (lf 3514795) (lf 6641602564839673528336))) (node (node (node (lf 7674638256168252833928) (lf 8043618171436002656284) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819325087) (lf 1125988427595989014) (lf 12819325087) (lf 12819325087)) (node (lf 69826572574799) (lf 115459056353306) (lf 69826572574799) (lf 69826572574799)) (lf 3260743)) (node (node (lf 103364831715482) (lf 9371783751342576058408) (lf 103364831715482) (lf 103364831715482)) (node (lf 13758922892) (lf 17248993398) (lf 13758922892) (lf 13758922892)) (node (lf 69827109511255) (lf 13154222148) (lf 69827109511255) (lf 69827109511255)) (lf 3539321)) (node (node (lf 1417261) (lf 9298077843139431333934) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151126) (lf 9395404812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852675792889672658288700) (lf 1116987273641484332)) (node (node (lf 104465954168982) (lf 725157614459142152) (lf 104465954168982) (lf 104465954168982)) (node (lf 778333) (lf 134149948997646) (lf 778333) (lf 778333)) (lf 3277077) (lf 7526974227183351070744))))))
set_option maxRecDepth 524288 in
private def p22262 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20bc4b58103112d26364c68a3292d720bc20b896b05fa37fa307c1270c1d38361d38127042e020c307c0bf0c1e03da6fcc25507d215fc6fc852a92d720bc15a82ab12d63834519496b905e17042dd82b5055600dc4b54e0d831e26324b5c18f12d529ae0948a6a9c1716fc2de8367138f130c27846118df21842334c669053120be4e382b5056200140aa882e9c1310ac2244e07861e12926f2cde50531367e09480bf00e62b0e30886f90be519863898660938f104c15b82b1000a032248bc6fd0c2b1acc30a49058b8216ec4828433122d24162e085bb120a271a54ec6290d5117d630886f90d5917762ee85f48c531c4c314470b8e161a6a535c0bf0c1e03ea375c7030dd527ce6cf81cc93af16fc2dd83910a2d26362e085bd0b7626344eb89f293e3109427849178872245a482c4351209275e237896e931b17042dd898c905f17042df84510b7627c44178917138e10e400a8a16931b11ac238896a92a716ec2e089d70b7a276c4c6846d1332254a4c6cac3153a16ec702898d03ae29aa702c2b10556077a701cdf7027538062f085f89bff0ad42dd85bd13b617044eb82ab0326254c2368df09bfb35f420f499d83d6073227ac5bf0b7a104c27984f509860db235bc6730595187e35b841e8c1f187c384860e8db3177436c499b800a064a4ccc2b50556062a343c52f05da1bec27dc6db0d0d13d627d842309e92656003815e9313265457e89950b7616fc4cd85bd133a0ac41558988932b17042df8dfd0b7617044cc85bf133626542198af09bfb10a42244989899e26226fdc7870cf537e637a87078e121c1a6fbc6390cef1a9c33b498983d226226fac47903491c2e37c870a8c2f178430b4673883e19cc6f9c7010d6d37c6519818315392c5615b82ab0205081e264820695672c540cc8ab28d270d042e7c0030d261b442e74def8232039a2f1c7010bc536ce31f8146840f16f42dd8565079e081a323c6471b660b5a6f6c1ef130d37ae1c682da9bd3077409e486587be0fac358425384a60934124886484a7217412988849bcf0a642968de58bb619a2358c6b101f503fe09780fe9bc3103c6f0859c9bc7103c6e38de18e221aa26efc12f083529761a583d2837306e40c744bd8b8212f252dca5d14b60ae26eec4c50a31199e33382989ae3107c6b881789bb712ac244434b86960d3426483d69bab375414c4dd988c6109a6e8c4c50a2d366e1d086b08def178435a46059b3618122edc5db0ded1ac6207861f0e121aaa07acdd101e91a6638486988bbf177c358840e9baf0a646e38dd58cca1c463898710954f1c0c30246198dda1862552caa5154e0ae26e9c4c5084d097e12f81e0818304c40604dd18c4a0a642ef866c900704b409888028c9f1b4432740c78262031a6e7c4591951373637685ec9b97168c28e4dc988c2109a2d0c5b307f216826e3c5b30b413716384861e9b8716e4257897f85321b6436d866a8d3b1c4c34e468f8e261a3a365c7010d9523ee31f81428d731ae420f46078da2181a2e6c5bd0b9a25fa47cc2b5055600240c948f58b8216fc47d88f5086623e26e0cdb505a91a0635386809b7f00ac0cb817c8ca7363431e45d98bb2194a6dec5d30ca136ee2ec86469b73191c16c8db38bb21a0a2f5c7030bd5261e2e48146840f0a8c10384610b7a16ec15589871b65365e0f88d971b2136de2e085bf089136d634086a70c89174632d85d11b47173c00149878546081c23085bd0b760aac1e984c91b45081e2de85bb05560a8c10389871b6708fc2b54db18596171633985c50b87170c001463b8bb218ea6d7c45d1af136b66b98176867f0afc19f4dab827a19266c686489b531e1c3484d858006361409e45fb8e0217ea6d3c1f106ea368234ac6a70d2936963688692930f261c1e9463f883e18fc38186b89b4708fc2b34da1857e0d040e88d9f8d2a1a9c32e4d9d833a051a4c3c2070b7a16ec26489870acd366e38186589b3307c46b3c41f1ace07422e4c63f0b9219640e8408b81de022a6cbc1471b2b35ac32c4d938b9218fc0a24d9183e2074235ec6bd083d363e32b8d8d8e0218ca6c1cd7f1ace107a6bfc1d9039d359e35e8a878da2196a2e5c6ed0b9524866b9817a8b9b17042de85cd1241261e15582a3047d248e549814f15e11e362e58002840f16f42dd8425150e081c2b447878e0219ca3c1c5bf0b760e2c28b45cd8b8216f42378471130d081e1e982a3056a068c22984250b7e16ec5418af9005a06642e682070a2e14641c581eb1aca1aee0a3864d9afe18fa103c5bf0b760ac41518aff083e35943c6878b0f0613fc103838d0f0d173635d85cd0c9a360c11b8abc9243248c2358920950f0a8c15a81a308a610942df85bb045a2a1c28c8a8315f22bfc0cc8d670c9a173435d841f0f0716fc2dd87830f1a14043c54d8b88a6175620f86bf0ba717542e980029b1304ec6c3c0031b0b18cc38085c29b0700b40be4d8185b219f633e8d7f8b92171e2e38002950f35d45434d7d8d7235ee381867c950f114c5434d79883e35c40be4d6d8dda1932543c1eb045a35b4543802d0c9605f26b6c1eb045a35b45414d778d76107a6bac19915f135ce20f8d718c9a35be37686ba9adb06646b3864b828e192c6b5c7030c7d35a6016819908ba05f26b3c02d033205f26b2c2bd15b90cee15f833a836b0c940da8437095d) (ReplayFast.packedGroup 6 0x2cee1738b3a9afb148426b46e18dc2107a6b9c0af0136181c6d14d6f8ba619740e64c1d83b60732590c6f50e0e15fa01cc06700712c560e984f696230b8c16b4b0d8d2a18e2584c2670b1527ce0eb871293630d5c0ed886593e60cf2428c30305b91e0e0ca84a909451c4e0e687099b1e04f237bc2370ded1c0e26088508e031bac28346f98bbe1c6a371c2bf00051b8634a833c8db7171c6bd82d68da30afc2ea46b1824e1ac207ac12701e91b1609388648d8716d46fc46a782521e0a338c3a91361198e1f28e0c85970aec165452f8b6e14ba296c5b70a5914a62db852881f3049c07c40f7824e03da07dc12701f516762d9859c8b3f16cc2cf45998b6616622cdc5b30b3501b6095806c858b0aec16242c985760b22163c2bb058d14ae2db852a85af0af416b4073825601ca258c5b9096102fe09480be817304a405c40bb825202ea05ec129017915fe2da857e8b0716d42c145818b6a1602256c5b90959189e33886268007198c001465f8cc6197a305c6630c15180e33186028bd3198c2f446098d4e1822300c6a70c01179e35385e68d171b6c345469f8df21a7a34dc6f90d351a1637c86848d4b1c2435246a38e261a8a35fc6d10dc5186e368861a8bff1b442ff46b58e061b122f2c7030bc91abe38086e08d5b1c04361441f8d7e107a207c6b5081d1aae357840e8d531ab4207466d8d56103a335c6a9081d0a6633682988baf19ac14c40038bae000a1a0c5c10b76127a19ec2bf06790b6615f8340822704940894115824a0452038c12b00e1099615e82d8822f049408b4041808209924e5c5bd13951ace09886b2837309640dc406f825601ba44cc3df1131097e110825e80ff04cc03f4079826601e203ec13300f901ee099807a81fb04bc07e4101825e0402090c12d02410476096811c8977170425d44b98b8212e225bc5c1096d06d62dc81b4819304c406440c38262030a062c1310189162e2de858a8a8316fc2a045af8b7616ba29fc5bf0a7d14f62df853c8a7716fc29d411b825a046a08fc12d023d16b62dd85ac8b5716ec2d545a98b7616a22c4c5bd0b11161e2de858693b704cc4ed46f783a2193c0bd466f8532103c37b866e8ccb199414c49e7853219c4337465b83a205f4327c64f0cb5277608c805c937b0c3c16d49bb823203b2367c41f1ade1b3a4c1c19d060a172a4c0c45515e9191e15e86468feb35ec31a4137829e04da33ec5bd0b761fd216ac67d05a904de0ec813692fb16fc2dd85190a2e07ac1b989e68bdf1a9c2f745cb8052172a4bdc5210a0d24062e0890112f610e421a89ba92f717042df89dd086e26f2486c9710b7e16ec4c1850113011bbe36886ee8e0b1b4438248ef8b7e23ba480c5c10b7e2402481c5bf1205242e6b98dbe91df25ec4be88ef086623aa481c90b121a10cc4814a9d860a2b72537c2bd05a927b609e8633883e37cc31949118b7e16ec41789ed086a244250bc5c10b7a20bc4f485491355279e15e8a1693930af46e081468ddb1bb436749bf8e0218cc09c490b8b8216fc4df89e70872242a4bdc5c10b7e25ea4e2c36d09e1246e2e085bf0b7a2712482c5bf0b7620bc482891b086e27224c2c2bf1b6525f621a843712f92056057881492f72614476843912f529ae08c80aa94cf0af46c049098c7e0512483c2391bd9240648389090866240248dc5bf0b76241448d4a338232018a366c7030d99285e6dc814693eb2c84584889515a91b06360841e938b27bc48a8439138927362a7854b056d25964a0854912c912162428483105d254e025804d1169253620f8d7d05a917b64a985c10b7a273423f894d08da273a2e5c10700a2000c2e585ec93c71374275842684cb099408149db866a072403e49cb84d21622257c5b9095d26e6098809f024126462de822509ca14f2081c12f020525be2078a9d022d2266093824b01aa03da44bc12b00660f9c07d483183b2077460e4783842e0ebc2fac40f0bea02ea359c3b501890ade3c186b3000a0ada3c1c4170d660bec3c147f5898a159a3c1c5bd0b760ad415589db031e25bc44b8037162a2262323c64702891ace27a882f0b7a16ec2df89f5139610cc3c144f58b8216fc70442b789ea16f42dd82b708260ac415581e901921acc1b88991106229bc04289e28f0713d45888a990b7a16ec15882ab0fe91a2626387828bf317e433886889363020c1f28a6a8feb299c0f481dd13211ace27a85bd0b7616fc4fa841305620aac0f48371132213444f145f78d6617da037c1b7065201ba343c4bf0a2d13d62df84f51372170422444f58b7a16ec2df89f5105e0adc20982b1055613d40818687019220c44e58433142e004401e87f48d0f0aac15b84f5000a040a27ac5bb0b7a13d4702899089eb16f42dd88991372132c2df89f5105e16c415b84130562074c10884f5058226c441880c9001a272c192843307561a1a4d8c5bf0b7a16ec4fa882f010226c453349b98b7a16ec4dc899912dd26e6214842d082e0be42de85bb0b7e27d441789db08de2c344d8c4331395263654c8185161925fe25f896b8852109a469c38d0149225e4c68952912b10b470546258d661892443c4bf084d214621684268c6318c444a888701b22142318c89711a603444d845e18bc218c247fc97f0961238e41785bf0b7626e421a88fe912f035406788e2905f17042dd82b70556)) (q (ReplayFast.packedGroup 6 0x127c35c8b0104820f4457c86b51c42238a2c8c5bf0b7638cc28b452795ea11646b28dfc868f010457a845915ba35944a6433b8472359a020c4310082165456e82e5067501060208b010b2217042dd846109420b7c1b98341061e06541a38af508b22bb452582bf0056149a2c8caf9068e2bb415f885115ea126c2bbcd770dda376c0cc8aac8937115457c434795ea116424d8af5068e15dc57c843d8b8216fc25588510f7635dc35c86ed0d6a1bac16f8ddb087a0dcc283813f155915de3448afe8a4f16f42dd86c10d7a17646d2817d11de0b6224dc5c10b76118424d849e88eb0afc15d8aed159a1a244874347868e0b74020843308620ad4158815708721704155818b11ce11d41a382a30936068c4768527030a2aca24dc5c10b760ad4151830f08c206842504475856a0ac415582a31636061455244739be206140c38a24868f2b7417284310b2a0cee0038a1082c31bcc388859c81c3040c07240418b8216fc2de84170a8624144178af508ae05842a385730082038419d82f913a60f441a389c715f90d1e2e0841705f21ecc30f878713a60f4441785bf0b760d4c1a38e7b0a2e274427f82cb15a90cee239847515fa39d435e8da506a60b0444a849b06e60cec576449b905e17042df85bb13ca13fc343833f13e911d62a1891107a111ce20b8413859e05fe00482fc81c317042df841713aa037e17e800905f101060b08905105e15242a185c10b7e01044e189b280830584482882f0a8e150c15582a30082032c1eb8243142d010657a8431120a0584238843901c220bc020859115fe15cc2df85bd0826165457e8689097e2712020caf5086224140b084710872038454189fb07560c8c2bb85b10cda01046e280de81c3170447c899511cd037e2a1890515ea20bc0b085470aee15e421c80df07a215cc21885bf0b7a165457e84c309e239ec16f40df88621704481888f132a03e41798acc80832bd40b08577075616c4191866b0c52177c2b98905105e151c2a185c1082605fc02083d1142e037c57f88dd0b2613fc08989e5011a0e5a020c16115ea11c4482882f0a8e170423980e100822582239c43915ea05842b98905105e151c2a48543086217042df85bd11ea285c4ca8aff09fe26a41a48e7b09e226941618ad282ff1bf438d882f0a8613f4295828f0422371c23c817f07a2131c6ec417f8b820ac415581df131d058648285430b8216f415582a302c20f444f489cd02fd05862de85bf0b8224144f7891b086225440b08427098623f457f4161884a16f42e089050a860aac151816102ff09044da41618b7a170448284270a86118c57a87bd08ae187c365847308ea24640bf82ef05ba126c0b085cc9233246c218891892a31a2448cc9950b291abe357861e920b10cc2a184310b7e16f420b82ab054624142ca8acd05f20b7c48c89d90586278473d89eb139a09044db491995ea16fc236846b13322542482c433086224644b189951209246621889951231258e57a85430b7e151c236857315fa22541e888f912c539fe0a78142923316fc2de891b086e10cc48c4dbd9b7a160a73ec1dd027539ee1a183d09cf3053c09c86538ca6050a73bcdbb0d9139d615f8aed1223225457e490f857e2bb457f889511fb148457e48e391fa238c4e6891091fb17042df85bd121e27342a389b5136e10d447e490f8b7a285c73a8435121e152447b4e758b7e16f44f585491359270e15582a3048127062de85bb133e270c2a489c08a0b14842824e73820e0142738c45d0b0539be0b28639027139b60ce81429cd700a42e94e698ce60b22733c19902853996383866c9b2706640a34995856a0ac44ca4039804600e223dc47b083d35c66c98634954319340a24a99833235c2545c6d90e3123be1df822d0ad116565788add05c22b322c1c02702f1149e5458a991542066447744b1836e0ca412a83e9024e1c3c36e85810b0612b425885270b2a0a62731c49d0b5d398609586ab0d5217743088071052a02fa716c3b105b511de2558e2d08ed384626483cf069d29de290843c8c97192c6b441bd837a01fa53ac2371c210ae653b8a750571397e1da80c88ccf15fc38386669cbb07c40a24e5b83ea051272cc3731caf0d4c1a64e2786e6186e1e78e2681bb368c30d80dc9cab07c40e644d58a421352729c33109790e4e1c980a48387070c25d4e518dde190a727c57d07ba19ba59fc2e3167d39361ba82d69c970cb416e4dd59baa167a724c33d1c8f0dcc16f4e4586e60992721c5d90da939061c682de9c7f0cac1674e3d89920d341c0841a9c77361c09c4e398ade159412e858a9c6f087c29e4df786120b72104cdf702710816104829d0409364611b8d909c6b0b841634e3386e60b5a718c151028938be2b6858b053616ba716c6cb0c3d38ae6c68e189c530d9c1a64e2789920d422e2c5c5058d389619684ba9c4305247104e2388c21c0a710c4ab087d377e6ef80e69c3f0d5c19e4e1d898225aa2f7c5ef0ca117a62f486789c3706f40d1456b842e19ba2b4c56b084a15a270cc14d0271385e0cd81789c2b0bf41674e1383ea051a708c1f10cb5383e2ed87169c1b065c0a34e0b9bfa0b5a704c44d089208a4702c3b30a7937fe21584269bf3053447d4df38a0e10e40a24ded832e05e26e0c185027936fe17082d69b731be42cf4d8f84c6162a6c0c2e505ad) (q (ReplayFast.packedGroup 6 0x904072480b829a050c715863c8f9b04cc0968131105a1f34025880a91db0cb418846c78d021b1a473c3b103cd0cee22f833a91c7168c28b48bd9af617946b582d7003605141b988a9815a07ac05340e384fe038c08e489d8a2638da44ac3b30a7d199e1d88343072d10362308e1c88171014205840d0a9209c43334853871e131c1a6409d813a0312428c211099e14aa28ac2870a2a16aa2c1c4590b0520be133858890270eec11580c88393072403f47b382a2110473b81448f130eec062448f891e12ea3c2c4bd09761b3e2c484610d9738742c546898192001c1b8468787220b6a33ec3bb0a81190e40888f10106214a26fc4df04c6109c2308588808301046ef441b808238f20f3c041083507960f382a503c918ce21e88e08bf3034444245ed8046174a2e6c97712f2151c4ba45c18cbe073a2dfce03059116f615d85d48b770ff413d8de08b63076c2c8459583d60dcc4d84577879e039a2b2c835115e035445444f586860f4a252c0f9093701bc2ee862288eb085c1d7852d095e1b6437d441782a2050a1a0c18502710ad644e88f30122204a158c1ef03990aae2ec817a8547361c70c42078a4212ac3dd404180820ad415181a305620104155830f05b60dcc1a08453032a2ab424d8aff040e37ac53981f5028e190c6b58dbb0dde1ae420b850708ea2bc2103c2b100820aac187834108a6065455682070b8216fc57682bf11f60524225892289370ac402082ab061e0d042128453032a2ab42df85bb0d12146457681eb1309105e27a848515990ac610382b08083081c2e085bf082e0102242c2bb0d81105e1558417155a35d42e085bb1c0d105e10385c10b7e105c020c04108922bc220bcaf508b20b74556841715f2081c2e085bf090a2bc422584f502922b3415d88fa890b0c0c57a85c10956376c3c486ce882f0aac10385c10b76129418782b1808236dc57842ab955a2bd415a82ab0546292c0d08459032e0ac45808241157a08e43c2890a8563126c55e8aad1496065c15a82a30342105c158842508c22be418a8485040207fc4eb8add153a25f224dcabd149600ac556819715ea116415a82a3034217042dd84170562128457c8315090a07ac100865b045a19f2242c5bf0b7612146ee8afe890b17040f8890d131211fc4b944778722080221ec9af019e224a15bc0291ce5081e2dd85bd0842108c1038567160210f457f8477056e170424f830f149616fc28c81eb15ea115c250819500562af411c865a88ef10f457f84210b8216ec15b84a1032a127c181842315ba25f4556443d856e16ec21085c1093e11dc1878a4b005616f421182070ace2c0457a84570942065455e823902fa35b421e44778b7616f42108423040e159c5808af508ae170415b84a1032a359455686c11b76051c0f88abc840f10842e085bb056e12840ca849f0606108c2de822d138615941df847714960c3c56e8aad12fa081c57f8aed1b4e2af223bcaf5138611642dd8421045a170415b84a1032a127c20b804700560c4c0be85951ada2bfc21ec43d159a0aec6bb443d95ea11642df82b5055610ac2168a9303162bc457e81850a421dfc6bb442f871a0d4215bc99915ea126c57c85c1082e2a4c0c282b705de0be42158af109561df423b42b795ea2a4c0c2849b15f20adc0a485c10b7e16f415a82b1090a2bc40af84ab000a10bc4b489670efa28bc57a82f3159a10f42168afc890b2bd45498185056e05242158acd057604e46c68af50936187a239c5f905d511466c6813a887b133c319813a885f0adc15a82b102be17044a7800508e50ade57c82b715ea12ac2e085bf08a22bc215bc2b70b8216fc228891b15e10ade15b842f08522be457a8af1159a0aec24289810aed10be15b85c10b7e10ba15bc2b715ea2be44c0842b085a2bc457e85731602165457f8521087916562dd85bd0842108c2b3822d0aca0efc2df85170a321a241b981eb15da368455e45938bb61aa2217c451085d121618182dd056f2bd457c8981084610842de85bb1aca0adc2b3822d0b26121454981851b59164e15582b50316105c1888af515f217042de859312b2277c255846f139e0be4215898c8b270aac15a818b082e0c4457a8af90b2611c42f682f9085624044c6459385560ad40c5841706222bd457c85c112ae12ac23585ed05f210ac57842b785560ad40c5841706222bd42de85bb05462a4c5808185056e25644ad8549048224fa15bcaf51526061458082ab056a062c57c85c1056e15cc57e842d08522bc42ca84ab12910ade2e085bd056e11fc4b445918d7a149e54381cc84130824164404f8056013a281c2bd0ba910ee2f78050868f232445e8093100d0b162be866e8083359457a845915ba0d1c181852715fe16fc2de82b505561ae46bd86b50b262be41a084611602010457e85730a42062c549818512d901060208add0a4e2bfc57a84591aca1ae46bd8d6b0d6a0d1c18185910b262be42e085bb094a10ec1a084611602065420f86771aee35b42df85bd09e20d4c28182b708d611b41628177159a08b44e6889507a22702281c19515fe2b7455681470a060b5a2c9caf5008212ac21dc82f087613fc16b459195ea17042dd8425093e1ae457c86b5095610ec41785210b1e2bf42608b008a4f0d1c1818add15ea11646b280410b8216ec15582a30a4e164421284c5098e) (ReplayFast.packedGroup 6 0x70a2a3c3af042e16d409782af02460aa44f386ff0a5e132c26781e310dd0f1e2b88217075e0a4c2b485b5025e04cc3e9812308320acc15084bd111e06dc19489e70dfe0f1c2968dc309fa11e42d743c7825e0acc20c84bd111e0f162198888852716d409781330fa604b4424806b0246106415982a116320a4c2d5863107fa0f1421884bd111e06dc2558dd4878b04b4097884907fa16d409987d302460f1444781b70652279c33786ff0af614ba1e2c12d025e21241fe85b502661f4c0918419056612ec23c859f0e2e1c6c38e85db13ce14bc0d6857b10d2177c24a832111150a4e2da812f02661f4c035812d0246106427e8293086214b437986ff0e22279c0d881ad036e218c434888f0386124c23c859b0c610a4e27e806b163216d409781330fa6048c20c82b3097a2c4c44781b7086a11b44f3885710c61bfc29588510996097c43741f78ae217340fb856900d62c6409781330fa60a4c447846d10c60d1c50f83c1802222221a3c2a90566266a149c12f02661f4c09889d310ae08c6010800f143d07de2b88415055e0a840fb85af0b5614f423084c10ad907de12685b5025a04bc424826f02661f4c2e6806b02461064159813109fa144428788750152023c1058a7f0b4612ec44781b7046e199433081f680d70a842a185470b5608c4288850f00d608f4096813101520aa42a185890266048c09784190566232c3f989af10fe20ac4d389930b6a0fa412a809507460fdc105827314f215cc53e8531097a26ac0db83290cdd01ae2a182a10b5613f42d682a90b1204b4091813107820f1c1e28293095a17e42da806b01a215241a388c907460dfe354869f06fd01ae2da812d026202a40998123025e20f43e8887310fa023c105827307460dfc53c86a10d3a15e430b86650cd601ac05e4293825a04bc2a542318a8e0aa42a18589025a04bc11882930a97036406a854b109d0a4e2a182a10b5613f42d68133025e1ff414985750a9203443e883290642220424888788aeb12b41d782170552150c2c485f90b6a0f141e08133024604bc20c82b30b26177c21886fd097a14ac2ba866f0dbe03443e881b711011b7e099812d0fae06dc46642938552150c2c485f9095a0a842d684790b5613f436f82928ffb04b409788cf01a2220a2fcc12d025e17e236fc133025e152406882770fa2219c194849311011526099812d0fae0ca419088cd09222312256c12d025e04c43fe80d1100d0a4e148828f05260f141e0812d024604bc20c82b3075e164c2ef84310dfa1b7425e852b0ae612b446680d1110108c62a182a10a8e16b423c85ab09fa0aa42c48133025a048c20c82b30262152425e88010462232c3f989af105626b44d585b504aa085c1d781b706521b7c700861713ce0434084823580de03bc05d4231826604b40918231046a173406788df11c21f6c40688dc900304cc091812f026221fc44988910fa620044478231046a20362da8217075e06dc19489e70dbf1bfc36f852b0ae612b22a4c5430542151c2d584fd0b5a0aa42c48431047a152237dc0cf07d223822e6c12d025e04c440680cf1001164e2db8217075e164c296454988f204cc0968123025e04c446587f3135e21fc41589ad0b6a0fa410b83af0a5a1bec37e86d9124626ac24889a107f60c842ef45478552150c2c48133025a048c0978419056604c431885b30a92151c46587f3135e21fc41583fd07d227444ea81b1036e06cc0d68965135623dc2e681c3097a111c24a89ad133e26841d78011064e012c3558e610bba03bc03649d5825e21fc15485430b1226bc1f48255025a232c1fe827b026220ac09987f30b66048c4ea899f064e0eb433749d5825a232c1fe827b026220ac09987f30b66105415781230426082c10b820f11ee264c4d6898b13a626ac19489d50a7e26a427e85131346371c4d3839d0df1275621884af133e1b741d685de93a7106415984470979274615485430b1204b409786310a92151c20c82b308f212ec4d584810b9a18ce15982a10345175e03885dd0bad1526096812f0a9e15243194547825a04bc2a385f98bf223424e7c2a90566062a4e6c19914e9271e0c18138938b00ac6f649c3857a0b8470549c18336117424449b78b5610342d749b5814204724d9c39f07e6103a4d4c22509d215021b4c36903cd26960c28968933300b400149959b5605ea233cde903ba107c21dc46709b105f621d817c931f26e41da809f053a03124c6c45d083d26260c1808b027a26162ff86368d6f0aec35b498192b225e6004897892fb10ac2264979826604bc154841905660be40c5804492ef062409c4477855e04b41508131014611dc0524809825a04c4404809311ad25ce0a4844e92d31c240e7482d8aee20b2469c12d0262234a4b3c02d1501258e29884f292b707bc5544959804e28b24abc133025a016a4a8c6110cd1253e12a857e929b10a4298844e927f17440e841918f0e363416480850275038608c80e0831b06341538190924706dc19484ae9237085c1d780bd158601c208bc04904ee045a0aec21b0376057248cc2bb19e924461d882de921f36a4164490d876614ea482c3770679240e19684b685130a24731456f8ad215bc260858a920339942bf48fd8722029a47cc5190a3a0ecc2a048f5820603a2479c28501420482478c35b059123be0158002905b)))) (q (q (ReplayFast.packedGroup 6 0x3443e883f1095a01ac20c82b3026212ec25e8479086203c42cf85f90ad21c5c38d871d07ba2c642ed80d70ffa274c118885481af04cc09787d10246085c1d7852f0bbe15f419089e710f206b424a886681530424099812f017603443e883f100d61054157812d0246106415980a9110212ec25e854709221234078886710f2018408785f9035a01241908a4f14ae16d42d1840d14aa14f452987fd0a46149416240a9821204bc05d80d1095a01ac20a82af025a0a84098810d0222035c3fe848f052621cc054808f14fe168c14740d788f204cc09780d10fa2219c0248329036e16e43a880d707e212b409183af0282177c33586550dba18a40cf84af022e10d40478aa0828304bc15483dd110a05742c4411181760344097810905420442086c1090176034409782a1021a04462d785ad09fa04443fe814107ba22140aec555021d050605d84ad075e085c099812f01a21f4419481b70b7204241f8812305520acc33785df0dfa14ac265858b0316094a088c2a10b5e04cc09780d10fa20ca40db85b907e212b4157812d02460aa41598131091e0a4c43980a910fa023c1058a79074629ec25582b90a62162c53e8e4f0bf10436099812f01a21f4419485b907e212b409184790932127443c804b021e04343fe848f052621cc43e808f074625ba086c3af0219043e09782a907ba0f64442887b13c6162a086c133025e1f4419481b70b72048c2ef86dd095e042e2198876821304cc09780bb01a21f443a880d7095a01ac096829104f60434084827704e618c443388730a8e123c44087fd0652246c00785d30c8a05043198ab70b46080205dc12d025e06c446580bb1356042c13d82770c62151c4ba410b825e06c443f812d1196106415980bb135612ec25e80f1087a09541f48479026220ac0fb89ad075e085c2a581330fe601ac091810b0c620ff42cf871b0e3a177c4f38321035a268424a89748217106415984bb02661fcc09688cb0246151c2488975134206b41fd83210cdd03ce590852e81e30aa436740bb826206c441581f7135a0ebc10b854b025e21fc09987f3025a232c09182a9056606dc194810f087a16242c580f1017609440c5894081e304c441581330fe604b4465812f04f60434084827704e618c448d89751326070c006800f02ba23da05dc10b065206dc337829901e203cc2fb861500de041c05d410b836e042a087c1b7075e085c12a854902170444087810b053217dc30a82348a9309541f48329036e0ebc10b866f081e04340848e0100de03bc35341f78a9606c4098882b025e21fc09987f3025a232c0358415055e048c154854903ee084c105820f11ee264c4c589d3091e26ac318832907fa15d42c5853d087a13f44cf83e9075a16ea2bac131105604bc43f812d1196048c26584e909ca268c21e83e5075224022a5c1b1025a232c035812f0552106415985b90b6616d44fe89ab0c6210f42aa86cb097907de0d8854b0a9207dc098882b025e21fc09987f302460a64288899e8a9704b4465812f04f609cc318848f1325152609781b110fe04b446582a9049e09544c585490879144630a85f7075a0f020fbc1330fe606cc0db88f713a626aa0d8c12d0b9a06c406781f7075a2352149c415055e0a84287828f8a7e08ce4db853c83ef04b40d880cf02661f6c12585cd00d60abc091812f055207dc451800f0366084c1198631051e23742dc8329052609ac460848f11be10d42888d9f00e602042f988b90bb614bc26581e88a2304b409782a9056600bc01881930ac90a4e10981b3001e0a6412485f705250a3e099812d0fb6048c20c82b3097612442a388d900c222d4190895304da27dc2eb42338b9a084c099812d019e1f6c0d9800f0496048c20c82b30b6609c412489e7053203bc38e85f700e61004194859f11ba11e425d41f7825a06c406781330fb617340358123025e0aa40fb8233051e082c10b820f1182237c45c89d311ba0ca424786310a2213f428988db07ea167438d85df0df61526272858a8a2304b409780cf091e18c409987db0652092c20a82af0246264429f8e370df623842b4843109962c8c2bf870d0e1e1b642ef85971245123e20a82af0542144429f89b71c6d08ce119848e84030abc15082008a8f106415984930975123e0d880cf03ee04cc09687db00d6048c09782a908320acc2a381ad036e22d446e848f097611e424a849311aa2364318856f064e0fe42c4859f0df61be22a3c1b1019e04b42e681330fb6048c0fb824b0cd2184414c85f7078223521e3c083112e17141b043c588da062c2b243c180220c9c05f829381de01ca0fbc12d0b7216dc46e89d311bd06c62e68133025a048c09782a910921f4c13781b11126162c0fb84e509c621bc4468247041e02141d489f90492215c4e9888f036e19a430883c1017d092600781b312a202fa0fbc2a9025e06c4449858b025a212413785cd08320acc4488217075e07dc25e888f052609244e78862852704bc09987d3036e0ebc10b85b70996048c4f386ff078a14ba0fbc12f112216dc15485890b16132c096884904de04cc3e9812308320acc218840d0a5e12ec37f888f036e279c124818b10c5070e150855512fe26da0d8c12d025e212413781330fa6173420c8571049a07dc4488217075e0a4c2b483c70862151c0d881ad036e218c434888f0926) (ReplayFast.packedGroup 6 0x682087c0bd03f21984306410d842e14b2084c54f0211042e0db832911fd0426138859c81e7117454c40f19aee35b44e240e98aa637fa06cc3af0ad5035e2c7850881a7004449e40d18426092205dc4290a621122054c4290a62112a035c12d025e03a40358a8080df085c1d78de680d710541578133025a048c09782a9026201ac05d80a901b203543fb87cf01a2212c2dc81b7065203c4037847901a618c408482710b12167c42787150e321c441ee824d0e0e1b64335857f095e0ebc26584310a822132069c06f08f203c409780bb01520364099812d01aa1f3c068884b065216e409182a901e6034c49186dd0bbe0f741ec884f108a16242c5855513c5034e05d80a901b20354079806f01e204bc099812d0f9e034442583290b7201ac20a82af02460aa421880d309fa168c2c48b19109e0f74126846d0cda1aa42b287070bb615fc2658541109a10d4428883304be20e2069c431025e04b420a82af0a7e035c426406f81e204bc05d80a901b204cc09680d50f9e03444258329036e16e409887f700d60aa4037858b109e0f74126810b0c6209c4069812d026204bc3fb8415024619ac33787110416085c2ce883b109a13f471b410b825e02ec05480d9025a0354154858b109e09341ee80f102661f3c068884b065216e40358123056603cc3368707078a1602079c12f025a04c43fb83a3075e211c149884c80df03c409780bb01520364099812d01aa1f3c068884b065206dc2dc81310fee01ac09184cb00de213c1ee824d0afe1c3c2ef83a907460ebc4228847109a13a414988390c62083c205406f81e204bc05d80a901b204cc09680d50f9e03444258329036e16e409887f702460aa42c484c100de139427784ed109a21142138217075e0f642aa85df0c6209c4117829880df0aa4078812f017602a406c8133025a03543e780d1109606dc2dc81310fee01ac091841905660a8441c8247041e03cc31882710532279c2fb871d0b3e120441b81a5008e01bc01782fd031e210401a856481e704bc09688390552162426081330f9e0ca409887f702460a842d7855509fa109c4f184e1108a21341ec808514d2164c2558a6c81e302ec05480d9025e04b406a82a107d60fbc1e183ed108e18c442180f3025e02ec05480d501b204b415480f1049a091c42788390b1613b426f40f1815202ec06c80d5025a04bc1f7863107da210c24e883704da11e409887f707d6211c149884d042e04cc3e780d110960ca40db81231b86035e219883e81a302ec05480d501b204b40978419056612ec06883ef07da18c4248884281a302ec05480d901aa035c068812d025e106415984bb097a03c4427824d07ba16d421881330f9e04c43fb806b082a0abc09185df0d521c3c342857f099620fc00882ed0582042c42689d30a7a008450f85a30ad1042e265812d025e105426683711089035e0968131025e1fdc069c3ad107d0346054812d0176036406a812f02661f3c193883e815302ec0358133025a048c09782a908320acc25680a9107a1f5c08880d10ffa085c069840106520c8446688c50976043424a878508f218c445985f904f206b412a8dd481a702ec25680d10ffa0ebc10b8111025a04bc054883d07be04cc3eb806b0246106415980d70c620fbc2ef840f0e36380430b80d3097611e42cf82910215034e05d84ad01a21ff41d78123025a04bc054883d07be044406b863107de177c36e870f0e36034c09987d70ebe01ac15488cd0ba6045c08784790212167c2cc8589051a14842bf85f8822f11ec491410f825a04cc05487d7017612b4097883d01a21ff41d7811107be048c06b863107de23342ef80d30ebe01ac154810f0b12362c2b7410f825a04bc31885f90ad212c42558b1e81af044405d84ad01a21ff41d7812d025e02a441e83df0246035c20786171c02085c09987d7021e151c45981ad0215043e09680a9022202ec25680d10ffa0ebc097883d07be048c06b840f0c2e380410b81330fae1b7c08540d7817603443fe812d01520fb4462810d119a035c09688c308662bba079c5af08320c441c58ae881af02a409680bb07da231408686df095a03443fe83af042e04cc3eb812f107a0a8421880d70b5e13f429686fd0a22230a06bc431015204b405d84ad01a21ff41d78217025e20f41ef806b01e217e412a80f30996133c06b88b6821b1064159849109750346088812d015202ec097810d021e03441f583ef11920a4c3184111825a02a4035812f0552106415985b90b6616d44fe88cd0c62234425e81c30b15043e09680a9017612b41d688c2821b04b409987d7064e230a068c0bb025a04bc054883d07be04cc3eb84ad0246177c336840f0e1e371434c8e010c2e034446689d3113e230c0d982130781034605d812d025e02a441e80d307be04cc3eb84ad00d606dc06884cb01ae22dc107810b8782230a06bc2af055207a2068c12d02661f5c097883d0ebe0aa44a788d10b16138c27288c7116e083c12783c1078d02a605d84ad025e0aa4068810d0b1602a43fe84e309ca21ec435808514c102a6154810d0b1202a42b78421025e02ec06880d71102043c0858aee821f147c224410d825e02ec06880d7110202a4256806b0bf215a458c846d10ba04cc09787d1068e287c008887682130aa4230856e81af04b409780a90c6216cc08481330176)) (q (ReplayFast.packedGroup 6 0x22e6099812d061e0172423c2a90542211a416c12d025e0aa4150882c8c9728fc5208a3b0c9628e2121c24307ae01aa404c12d101222fa45bc45d1c2d22d60ee81530c85211e11f884691670af456c48a38396051a44fc15302a22a2244ec1970285224e1df822d00d5121e2c784869123089c359488f8772030a363c2e508821b1c16b488d818a222e1da83b906990a160e2807e82370a14053811a91130fe42d981b708fe375a442c51b0b5511ce1d58013087211cc038488387b60f3633686a507990c1e1698306910311fc2578a8b0b3d21fe19c83ca90fb0984081487b857e174a427c6eb1ad635ec1ba81f11be63932329c2f3109d06460a686530275006e2f1814d0322006a0e3c1c702a913ce10c821f09e5095e12b81de858f380c16348799c961122434c1851cf1010e021810282df07bc0b7885110d105f622e817c90df0af42e94693857e1a4a085c5b902150b5615e82d48aa310a4437431f88521542091c31f0245119e372846690ef066422e8db290eb065c01586ba82df17543c4816f0d7521ce22c8cce90df12fc4b1486b83e23832226cd6b089a050a434c1ef0d7217546b38d6b02da051a433c6390cba19d2323c2e1029e191a431c51f089d21761d8851a9077113c0e384ba8e0b116441d4551897e14c427841d3950e1c140e781d30aa1215e25f88558a620a1a428c17302e2261a226c149089917ce15d85f285170a2c2d743c188ba0f02427c0271b611b2e11b86ca84ab117412a484d83e23672425c64d1b391b2e0f886ca909302bc04d484787a601aa302c605039921160f7884383ae073432f8696907f009c5ba483d88be34e241dc45f1a951ade0f782390d6d173631d865f027a17340e7483988be20e22e0c5c10d2d20e611c890a906f197c11c81ce8a57379429545118a2204ea232c4650b3120ce31d85488def11640c2802d0ded20ae29c8448901b076414848078a6202ec22781c71c49200628f8b1489ef12fc29884f68ffb14c428b47f786da13da3f9c30f05b90a1e28d82870a2d0a0614085ae83a715c40e984f88c9708dc0f781990c951aee0f786ba8fb7076c64f46e3872226f20cfc355033e1b8c33c4707829e1c1a3ebc6970cbe073c31d813d02d20f023e9c22d03a11a5e1aa86968fa307bc6b7478983de24fa2e5c1970b951e1e22e8d448f0b11742de475f83b626723a8c4551bb51c760c28178831711540c54719815e0222320c1490c811c3e0a985988e1b0e2c16d46a788b21a9a383c64d1cd91bfe18581e68df7065c73f463f8c7e3832245c58d09151be60128b748ddb009c5cf403b8312009417980ef00760b2a370c2bb11dd1b7e11b8d688d2f1a5c72446cf8d2a39221e0c35507811b2e0cb89868d6f06644c346a7830a151a143c2870b591a861c282de8d33053c71d418b8956062a327c4590c9d16ee2dd86c08c9f061411b85470c9e35fa344c6891a7e10ac6814689885210b467e437f87e60dfa2a3c02d0a8d19f60868917017919d609e8169039d19a62ed810c8bcf179c31c45e9990e10a4640403b8bd200ea332c02703063612330c3031c89195629f814f0c7a19066c685988c6707746794631830637a230ac1dd131118360c48de88bf3009c28145f783ae2e0a2f9c0250ba5175e1a38d950a7d174632e81ce8b9b059c00142b183b60ac20bdc45902f517166b885988b7f0af44c145bb8c7616622dac35b03ba0ae20bec3050336041c0be459983ae04ea2cbc1d70b2707bc2c1c14d0b0335c409d457d805617522bccdcd00a111ee32e847a8aeb0af4735456f829e04ea24ac459030a12522b5c23703ae26922a5c1d7052115260eb8dc08a7f053c29f4547846e05ea29fc1ef0289149e1df8da08a4b02b4044452388b21ae2288c985011113be17188f089130b8c537418b8912062c73f44ed815e2062095c357025513a61708d8d0f0e1ab409c8e3508de10fa272c90505c6243a270c2e109bf0aec734444b8846112a258c999095b11743604495805a08dc490404186e20102247c423070224441a6447b846e073a1b8c41106e111c61b8834c88a311445e881d717cd11a609d84658a4e18da228c1d903ba2f32225c5a30a3110f6114854088770e0416f440b85c60b221e0c3c105bd10060a783e983ea0514728897a87bb0e0c1a643d988b22fea1e3c2e3078b0b246fd82d687870aec47d86c10baa18ec0b1813887830dcc095434783b20ac2190c1cd029a114432b42e787220b7a162c1d905730ae416282cb0cf219d431d86bf087604f2162c46908ca04f4149c29309b10ae615d86bd0d821adc35f863b09b211c409e42938d7e18da148c23913490a3e01682370ba235fa146c14f05c216fa141c1eb04f7147c28d427985c605342df40d982520362095c2bf0dc1042e095810a80df04a403740d1825603420bec02b02f909de1dc868884bf04a42c94255805a2732129c31d136509462db86a6849f130c7144123835e048a126c2bd000509262308dd282b710ac227410d875e04320acc15b055a056204ec21d0139091e0c38582846b13146e54231898a238a117c285136908061db89a883f30a2c2d541f7857a24620e4c22b0cf9070e1d9889c83630cd40e441a584561e220cfc2e70591063e12b81e883171bb4320415d875610cc2964141835e12ba091c483095d045e0dd81118506) (q (ReplayFast.packedGroup 6 0x4c64a280110fc900d605280ab077200d2097c119014904b60138b9c81ff09a407f40dd828636d41324025804a239a06dc0250dfd033601283688167009420d40a7804a079a030c4e7076e07242a081fb014d00e61c582de806f046453580a5006b0874064402581b600240124031827a179c01c4025804a106417e4025945a036c0038a0d01b6273c01280070fda019c3e68133026200c401b8034804b036c0038025144227fc3f681330262273c51b80af01b90096012812d025e039c012882d08320efc03082d1026604b402e831106061fb44c081df082a0abc15088bf072a07fc11a87f080c301847238ad880c322c4012812d025e25e44ac857700c101ae1c5861a80c31a4c574402581b6002403088b301b6009405985d30c7201ac1b3834e804b02cc035835300c2009456c40b3805a0bca012c0250fda0ddc03088b31b46369419e8ae880d702cc323806a8167009420a81df00c20e6452e4061804a036c0ef841505520a84004823f00d6018416f83970cce0d240f18dfe80c3036c00382af0566057c12182a9054208fc03589810012077c0128203082a069c0668373072e199c1a481e30e06018405988b902fa06843ee8aab032e23a20f1c0db0832108470a417d8fda230c3e940cd819a05f2030c2a1004a150c0ef82af040604c406d80070fda1c0c2138061016607cc39d40cd819a1fb20d3c513142a28140a78a0682fb1fb409681310569033606680950126200a066c7ed025a04c440b808f114102d622c878681670abc159815f05520784097813114122a3455f8ac7116a297a030c2b30832036c21584bd055210b42c582af03c21fb4150813102be018405980b515362a5c54f8a0514b612ac0ed80af104902d61598419097a1fb4096812f0262076405a817d16162a1450a8a65015e201441388250ff61ce423680cd1b0905f60ec812d025e054c5018a19143611542558799117621c40678d82816b1fb40968131102211a4047889a81670abc159815f083212f43f6813114122a3455f8ac1158a297c0a984ab09d90186159841901b610ac25e82a9085a162c20a82af0a821fb4097813115462c5c58e8b0f143a12ac0a9881910b2245448980b3016a1b0a012c2a1055208fc03583d305660a84154823f00d6078c0d180db004a10ac20a82af085a150421181df03fe260428d8373026604b420c838b062201840be8393034d078e4c0802501b610ac20a82af085a150421181df054207fc28d83730566055c20c84bd08421fb422583d50716078c5728a8f15722aa42eb8ae083c71fb40998131057a165453383030042128c0f181950d7620520d3c1df055e0a840ff87ed1572256c0d3417d83be05f2012c025108d05f63258a50804b0aa4150823f00d6090c06d84190566002412481a312ae0c540128a5d05b60ac2012c967071622cc0be878d0c32009454042b183be036c4c088b30ba6197415782a103fe1fb41b384f5062628fc51b8a410562294a189c8c108320c543f6813110120c4c04a809110510bce0138a2281b7106417c80da81bb00c401a8033006f00dc3e34035826604bc09880310ff200d43e240db95961fdc06e80db05e62bca06ec02f12b1036e40788b10fda273c01880db0122023c54082bb025a04bc2bb8ae908ee2aea06dc7cf0fa900c609781310ffe04cc098881d00621f2a012c0250fda298452380ef020e036c44980dc8f9f04cc096812f0f9e210401887d88f9f04cc096812f006e00d43e7480f8fee273c0978a6115e603bc179818710bd1f56099812d025e22ac41a80330fa91fde099812f139e011451640dd820e03723f8c37714cd05f63f68a27144628d45108a2b046e05f23f6c1df14e11f760ef8a3f147229345208a530bae28f23e9c1f315691b6e0a6813a8c9b0af4321c64d0285144e289889f156118c647587dd0022203a0f1caa903c6281a289c14d02a22a5a18bc85b0ff2021443041df9576144c0ef88d315b1069e5218aa9026604b420c82b305422b8c0d38317033a1fb2289c981057a04b409880a303d6144a232c1d708c9165615e86da869f28b45308afb0c622a42166c2cd069d144e2e9865d039a29840eb8a908727230453341e385ca2ac20efc1df07262c1453181db05520abc0f1841506de2abc09681310b2a028c0f580070a25165654a8a13055e04bc1598131029a05543214527829a36221c9c3930b2a298223bc6930ba60efc32e87d300d50e4e57d81df88ee0b441c9812d0262211c05181eb097e11dc15e8527155e077c5098a95029a26045504527825a04c405180a506e607ac2934393882a04b4098839288ef11dc56c464785520a8411f4527825a04bc07280e7045a149a2cac12d0262028c2ca80a48a272b3c20a82af026604bc1548131160a0dac53181e3183a076c1ad865d10da1fc4411867705960b2401980111462001450941df882a0abc09682a90262028c05281eb0a260dcc1c88aaf15be001c5678a9503be191c3fb84291605231e28c88c5891a11221bbc37706f22c1a3e6ca0d015e2982189c419062604b446087cd132e023c46b473b941a2984057873b1ae5230e0f781f5159120560988ab914122afc52f82e502a22052460cad9060a2bda458c243105a22fa3e4c01500261f22121c2a90542090a3f6c9710fda012c45848bf85520a8412083d100d5) (ReplayFast.packedGroup 6 0x118422485390b0d02862ab85ab0176161a04ac92f074a0c9409380d507da177c20786dd0c4e06d4491889901f223943ef8081005e007c1424069834a099c131892904d2216c093825d124e0a94153829b012a24dc1d58069127605f423c848d0926124448e892d063a028425e843101f624c4089893307da047c20788a70c4e22640408115813e1aca089c5570b5625fc2c340fb863a0b4c1f986a90cd61a1434782eb05e60034023804d042502861338263125201a449d817d012a24dc0d282a7004a029c49883b91036085c25e826904ce098c42d812704ba249c122848d092612444f1891d125a161c13682530aa6279c21381ab088a2392034c26704c6025449b825d124e0a9c13880a7097a12ec218847900d200941dc893110360fd427f8dc71c1e0432034c2a704ce098c092892b097611e425e8431014e044c12e892704e224a404a893707560694134885b024e01a449883bd07ea13fc6f18dc7063a0c9c38b892d0fbe176c296821511ca007c01f829680d3099c131892f04ba249c138826910b60a94122829b076a206c04080fb0a02249405088a7019e0ff40348663022a003400880470427276c3ef40a18142080a07dc271021a1bcc37a87111b8a168407d892d005e0aba092c0a70226099c1318095126e24a4134885b048a0a9c177812507fa0fe41fa88a7125a24c401283b5125e206c04082c300aa24942808c29059e10ac25e405591e608bc02a80cb0fbe0044331412584ce098c4948323014e09744938271012a24dc1d581a504d2216c0938245081e19ac313871102fa11e46e384ff0a0224c44928025076a047c04088a701ee032c1174113814e163404a8263024a05f4089842909ee12fc012851682fb0a9c25d4113886213f4133825d04c6249c138858d126e11e42c385431ba2166c1da87170cd2206a04ac2a7097a0a9c08981a504ce098c494844711ca05f449d8213084e12ec230822b012a14e4053422b8a62161a109c26704c605f449d844711ca069449484db012a034629a80a6812b099c12e8263124e09c4134885b024e0a941228e050a7a08ac498839b076e206c04083f5125e005410980d10ce202fc3ef802f0c2206c404a86a882fb0a9c089829b02fa029a0d2c26304ce0a9c14d85b90b6616dc49a893b126e029c089812502fb14d42d585530aaa109a092c2a70979044e22184bc8183003400880c9103502f606580c08163229c48e80591259024635183ca80d3099c1318929048a012c133825d04c6249c134885b019e18ac6e280f9005e178401185b7024e0eac207832305fa24aa025c26704c6008c12e892704de09a442d80cf054e10141f283e7125e24ac01280a712620ee440d89290122085c089862d0c2202f400680110fbe00fc03f402384ce0974131892704de09a442d80cf0536008c1f383df125624cc1998331065624a43ef8935125a10cc02581150c5e1b64491847908fe24ec2ab85ac80470c64133825d04c609a442d85b7024e15c4011862900d219aa011c3190b6e049c0118dc50cda01a61d589288047249c13780cf022a044c18c811f06a616dc3ba824501f203dc011807b0ba6206c37280d9075e02c416880690dfa1f7c19a8935125210cc26c852e823f249c06785b7024e091449783a70cda103c6e285e101ee01ec040411789c614f2060c0cf023e229a04ac26704c60c64191892b000e0c0203dc92704de033c09282a5048a0a9c0898115011a011c06280c1034a1acc208839b126e24c449485b7012a249408b87df003e01ec472802f042a10e407c86210c4a189c2ed829904a614b40d5892d09fa13fc48e82891275045e2db8047124e09bc0678125048a0124193891d0cda371407c80690cde085408b88e48103020440d8083125d02060438081103d057e0af817c860f10844f8427f84fe0482115c3bb045614f2179c3f3060d0b4609483af0bbd0ad62878e048467143c1d9823280e30ca403842b38566326c0c38b92856706140c18bae856310b416742af86560bf205ec091017908ce119889485530d8c05342a18842382214bc32f0509094616f838701b5090e16e823f8612029a11ec14d0c9908760c18dbc8237046c08f417d82fa2e22107cc17030e2de20fdc1d7186d079e0f381d70c65079e61181d9188d078e61281d9189105f6017818702f9077e0ef8ba5046e2e420efc23d04722e2a0d3c185172905f6637815f830606145c7413387da0c6c441413180fa04c402a8057114904c64568053123d034e1cd841102520dcc0698081010624cc493892f125224d41f580d5076e16e420786a9126e189c30b85db0d0a085c21980f902ba00bc09880bd06f20baa069c39b082204cc00680d312c2057c2dc807d00fe00bc35883f707e622bc02a895481a700341cd841102520fac0be86c5081e00bc313807f1132034c3f0417d8b72250c06a80eb14b104ce1cd812902660fac0be840f0b720a5c4a180d50c1d05f63138617113202fc107892682670e6c09489411266251c4b0820f0b72183c05f80cb019e184c30b85650bba094c08f8955008e01543f38071836e01c2098c129001a01fc098813302be0f7c1f5817d0b6e19b46e281a7010224a400887de834f0944046809101ee032c08e856482fb252c00887ea82bf251c00887e6826704cc4a483290fc504ce00883250fd1))))) (q (q (q (ReplayFast.packedGroup 6 0x153c1f78057126e138c08b84fd0b3a1c54352805987960cdc1b7405787de099c12e8263124e153c138826910b60f7c2dc804b0632049c1528023114e015c38d85df05a20e8440d81151261015e2ce859f09fe140423f848112622494496891d00b223ca02ac04b082209a4133826310b609744938055126e015c2a185850aae24ec138806f12560f9c034893106860dba037c31906660cac3ef8929125a06dc21983f91101015e2c3826704c6012c03f832b125a24a402a89370b72104412e8269054a0914153829b09ba13ac1e883d706ce0d0c17f893100fa00141f980e50192206c02b806f127501fe133826300aa09a442d892b07ce161c26e84eb1cf601f61338263126e16e40258411063209744938245053624c4034893b0b5a22142d58887092e1264496891d07e609b40d7802301b2229c04e881a80d30e842dc804b063209a4133826310b6049c12e892704e20494219892880ab16e42718587054a012c208811709fa138c2a0831904d2099c131885b024e097449385430aae156c2ac893b1bfe09c41b58929066e0d0c498839f07ea167438b871b0d3e177c1bd83e705a624ac195892c8097098c133826910b601541f2892f009624dc1db80a68097099c12e8263124e01a449d827104d2216c02a83e5125e009449883e7125610241ff8245054e0a6c02584ff114e029c1dc881b00de24d4729807d0862150c0b0810c80df085c494893109fe249c138843302ba01bc37981b7035e1c443ef891d1b8e014c6fa407d8b0e033417c406984ce098c134885b00aa0f7c49983e712560f9449782a70536029c2ab83b7077216b449489371036015c49a8e53091a044a02bc29b04ce098c134885b07be24cc2ab85ad0b5613f423c83e5125e101c2198475035e247424c89e30b0d0156053826704c6015449d892900d224d4192826910b6097412282a70536015c1d983bb1262206c06985570b5614cc2c3405784ce098c03f892f0736015449d807d125201a449a8325034a09a442d8127053624dc21980570bbe103c33586fd0dba189c3518091126202842d685ab08f213f425782950a590286134826704c6216c12e89270a86155c49980d510fd0246134826704c6216c12e8927048a0a6c1da881b0102226405085571265015e133826300aa24ec14d809108f216b42d7855712660fac1f6893100ae24b2048c26704c624a40348935126e10cc03f8055127601f40d2826910b609744938245054e0a6c0488931076a206c04080a10aae24cc1f6811e814316ac62184fd021a1bd46108dc5047603da048c26704c624a449b843307360c9414d83eb07e60fdc499892d114e155c0fc85ad09fa127448e81410dae176c04a852880ff099c1318055127624a40348935064a0a6c01283b701f60ee449889370aae206c21985ad0b5611e427e847504be06bc1f9891d093a24b202ac26704c601a449a8929014e01541db89370866024202ac0a704ce098c4948069126a0c940d2826910b609744938245054e0a6c03f89370866015203fc39b024e0ecc1dd8931103602041fa86a9081e1ac43088627005e03dc06580cf114e047404680b9001a004403f87de80fb01f41338263125201a449a8325034a09a442d812704ba249c122829b014224dc05f893b04e2029c1cd853907660eec1db8587126202042a183f50bbe103c38d86270b3e03dc23f8481019e02c405e40bf853603442d740a180fa10c41338263125201a449a8325034a09a442d812704ba249c122829b0756015449d80a10b5a16bc49985530aaa13f406a80a71bfe02fc180802f01f218846e285db0cda04341f5881b076a24c205fc9271266035414d85ad0a8616bc1d58127125604cc49686a10621015e1c2831080ab029c1338263012224bc12e892704e224a41d58069126a0c940d2826910b6049c12282a70536049449883b51036020405f83f907fa24b44538055124a1404037810d036e06bc37a87df123a371402b80bd01ed02fe10b81270d5203643588611036e00bc05f87df001a01fa092c3f509fe177c38d86fd0b3a14a42a180958996161a048c26704c624a40348935064a0094053893107720fd427f825f103501f6218826704c624a40348935064a069414d8091014e049440d80a100fa24ec4978025076e24c449b83f509fe097a03ec26304ce06940348091014e049440d839b012a11e44948935064a09a442d812704ba249c12282a70536028449d827100fa14e41d985871262150c1fa8db880fb24ec1388479086224a449a8325024e24dc22482170842370c25081b70fbe015c03e80bd001a198a092c39b08f2099c1318929126a0c94134885b024e0974493829b07760ed449b8931014224ec13883f509fe378a048c0a704ce0974131892704d2216c49980d5012a0c0c23c8431125201a449a8325034a049c12282a705360e6c07d892f023e0eec1da8449126210a419c83eb0b0e19ac2a18090823f24bc1cd892710b624cc06a8929126a0c94093881b0102034c44c89310c4637141d986d90cda24dc491814107e2198c3ef800d026103ee1338263125201a449a832504d2216c12e8245054e0a6c012811e812b11e4218826704c624a40348935064a0694134885b04ba249c12282a7053624b407d8933012a0094053811f92620ee4069881a81f7029c050849f0842) (ReplayFast.packedGroup 6 0x30ba086c7db1825042618680a681430f8c05040fb8e1235fa02cc5950cf20162072c0e503b607645bc40e98aaa03a207cc4c706a103de2158449105614d401140f580561c72075c19b116e390c3a840e797b6053459640e5973617dc5d140d9834e2ed206ac55d0b11010e130804281a710441ca408b8116136430186e681a30c2c16d40cf829e160205dc531084202ec0e3844e818b0af420f40c1885a0d9c26182cd059d01f66f7807d137502fe30586f0817b28cc3308a6a817313246e440ab820a0dcc05540b7898e0e2c23840b1824203b2050c57f0e160d7a04fc66b0d3a0df204ec32b014d02561db885c81230edc118407f8b9e0cf203ec25b020501ee0ec81830e2501e60cc8e70803300640a14073838a01e2038c1f11c61018e02d829700c501be03782e1167d01be59d8c7c80db039c13f80ea80d3389c658405986e6395c164405785c605341634031831200c2025c24b0095015635784d680a70134632838d1a3501361c5838f18ad006602680188097033c07b404782520f9404185f4808b0534019c1f10b89008e215844912fa08a470282de803f099c1318269054a216c093804b06321044011892f07ca016401987df066a0cbc1998935125224b449585b90586011404080c5019201b4006801f0d56239427d843705d901161338263009600cc3ef8929004624bc199892b05860cd449a85b9048a0974493826910b601641f28319024e011420786a90c4e1a6c07b889906ba032c499833707a501161338263009600cc3ef832f125a24a419a893504d2216c011892f07ca0c64093825d124e0a94122829b07f20fcc1f683fb127624c449988a70aae08cc28a85ad0b5624dc492847909fa0834219826b02ba370c37a81af1b8a247407b8053017900ce131826712520a6c12282a504d2098c133825d124e012c0118057008a216c49783e50632011c05e80f70c42188c2ed868b00aa24d4034892d065624ac01982c305e901a61318267054a0a6c1fc83f307da0fec49d89311266229c2ab823311e616ac49b892509fa08340ae4055848a09a4133826310b6008c49783e504ba012c02b829b124e011c05e80f70c421a6c152804500b20cb4198892d12560fe41f682c3127624cc1b085570129011e14d8245054a09a4131826704ba249c025802300ae0114201831910b6049c0238055125a0fe41f983ed127624c44998557046614542d68937124a11e4106826b00d224d419884931256247401983d7035a032c07a4069836e10cc6e1405586560cb449589350066126c44b404590b6016449783e508220114064881b00aa2804008892880ab104418c8127081e189c07b80bd1252011c0608e60808b216c49783e50632049c0068045126a16e4355840f0bba189c038805501ed0116032892f10b60cc4494800712560114161803316f5015e032829b048a0a94493885b00b224bc1f284110632049c04080c5019200340348935065a0cc44948007125a24ac02282c300da00cc5148057081d01a604082a50822032400680c5011a09144938059125e0f9418c81270b7201a4019892b065624a4496806d0cd61aac314869d09f601ec453809f12620b4c174835506f901b61f983fb1262027c4534069836e24bc1f2831900e617c46e280f90196033c06a88a71266027c52e4059925e0e94494402384ce098c152892900460eac1d689371036138c13b402384d2099c131885b0096008c49a833112560f9c19a87df006624a4208831904ba249c15282450536030402b868d00b20b0417a405985360914131826704ba249c134885b00960c640118935066a1f7c198892b00660f9c15284111252030402b832d125a049c1b8836d09c624dc2db840f04a60fb449883431265015e3138e0101f201b402ac0470179008e0258411063209a4133826310b6049c15285b900aa24cc1ef802306660cac3ef8929125a0fb402b8931073e0b4c354868501820ba417582c108660dc4271893680af099c13180551266012c011832b125a0fb449483330fbe0974493826910b603541ef85b908220c64093829b00ae24dc1d584330bbe19ac36e86a3124611e423f893b0b5a150c2c2805880af099c12e8263124e09a442d80551266015c44c804b00460cac49683ed06661f7c1ef85b908220c6409382a5048a0a6c271811704660dbc27e850d12760e3c138847f111a22246f180b71035015e133826300aa24cc0258023065624b41f6892904d2216c1ef85b908220c64093825d124e0a9414d861d1b8a1c4433683ab126e045c11984fd021224ea011c26704ba098c493826910b6015449980d507be012c18c8245053624ac01183eb07da0fc4498892d114e0cbc3ef8929006606dc07c84a50c46011c2ee89b900e6004440d402384ce098c495825d124e09a442d8055126603541ef85b900960c64093824500d224dc01188a700ae1f7c019806f01f2366c49840578536098c133825d124e09a442d804b063210442dc80551266015c49d80d507be049c1978929125a0eac21985df0cd604cc36e86a30a86048c1e485ad123a0cdc24c89e306dd01be2dc8127006603e42528dc5008e19b44c783af103501a6133826300ae24ec02a804b08220a9414d84e3022e08cc285841106a20dba02bc26704ba098c493826910b6015449980d507be012c20882a504e2)) (q (ReplayFast.packedGroup 6 0x32240778c3c81ff34ec69f8ca7186a077407f4203855a0a9425c81930406047c10c8221000e085c62e8d41023a33340fa8776842f081410b8caf191e314413f8b42842f085c0c48d49199e100462f4217970e2eec2008b9c840b1df43bf84350ecd080e15282ad032612e46a38d3f1a9a32b45dc84ab03121df208fc25f01aa04742908d49195e06245dd411d9a76329c0c48bb281ab1edc3cd84d30f81023e15d8d0118ea023c682404b857631546828cc303ea0814025408f8576336412a8cc280971e8c3d084d30f1d011e05084c901da0e2c11183cf0702029c1c682bb1b1e2c242c5829b054e0a9408e8203008e37fc6818d0518aa33640f98c9503b21e3a023c0a101da0e2c1c0853d01aa047c1a18319071a12e410380090d6608b42db8081008e10cc3da87bf0ec61e943cc804b0eb1011e2db87b10e7a1ea43b087530f3e0ff410b808f008d020669d8ca7176630d40c48080845b1eec3b287a70f861edc3cd875b0f5a16e4025c3fd0095081e15d8cfd1a02340c682820719fd088e71c82811c5d06ee21581ba837f1e2c0df87ba836b1cac26884cd0e4e363c39840ed81da028415e81b51856325c15e8d191a2a077411181850449088e2b4822d044506d612b83cf0369095e15f82bd1a2103b615f82bd1a2203b42c680a105760af41b98cf51a32346c12b842b1a26325c28286e91b1a30ac15e8d131cfa053c663425781da06d41e7825701720a042d7828b053623d212bc2bd0576092e0048cf4836b0af463d82bb19ea30ac68a8009192e2eb407e818905d103b626284fd01420afc15e83731a22345468c8053036a0d0c61580ed192e07740c28223045a15b4112c01f0b15088e000841d030a2652076c2bd057633d46158d150ac233740ed822318f6001c15e8c2b06a62d5405787190bfa2a9c04c810501d9088e15e864f192d06d615e82bf1a22384463d80a11a32345464b864f19b9028615d82bd014206d41118cf506ce092c2aa8461060e143c112424b84460af415d870319e9089615e8223044a344c0da82bb19ea0d9c7088c7b1a2a028468b85af050212ac14f84b919ba08dc3d2422584460af40da82bb19ea0284260824b1bfd088e0da80a10b1a130415d8373071a0e2c11184290172109c2af80c10449088e05081b50576088c67e87030497157c0604223814206d41c5838d0b1a0aec1b982230b5e388c6828cff18aa32540d985090dd2363466c8549184d088e26080a1036a0e2c1c6858d05760dcc14e85a7112a088c2138555060e0d9c112cd0518aa330c68081990509088e15d842d192a341462a8cc3029e0a220afcc2708ca3362050c2bb02be309c0da81f7071634141c68c5501420dcc66c81f303f30aec0028b4d192a21240eb860482bf0024050c1b5098207e4216836702be13e427882250142095c2b440a1836a07e41b3842d0982057c27883b309f2384405380fd000e088c05085630e05028621684cb0a860af40c680a10e960acc089ce3f05b902860c682bf02261de43bd87810e6e092c04183a90141057e060855b0e05044e0af80d901de044a174c18d01de1d2a0fcc1b5057633fc0fb838d0716341462a8ba7057632540c48cd903e607e438941b5857e0af468882bb036a10441d88271085a104a168c4ab0e7d06d616881b5014e0b4e19582dc836b0afc69882bf085a001c16780cd194a00240c282dd031a036c19781b485a30aec13842c7829e00ca161c18d036b0abc39241b3857607cc66c400f964e2edc5ba8b9d033a003a024c2bd0e921d4c3ad87470e9a06cc02481b4856f02bc38f42af857e2ec45ad806717ed094612882dc853323ec30f8163137d0a5620b878304ed0a160fa82851c250a260fa8e5b050b3944284427f82a20fa213bc151087d09d60eb866484e30afc67d426f838e1fd46c0426d82a61b1a134c147060606545194267898e10a44bf81ad10aa14c4462426586e629aa03fc37506ae01fa131c2bb0b99049e0c182a280970f9409383a5010e103c313804a81a70b7406942238446032204fc3f305a60e7c04f415584360552130c02b0fa108ce01581970c85068601385d48223108c0888233034109760cd825c84bf097c130895d09a625b2130c4d1099e257a12fc939126e1334497425d81ea17bc15b42539cfa2c3470f42458956041c3b140ff8f321e543c9873908d6020c3ce80ff0e9d08ee48182dc837f06fc25c4233853a23e2117c0010d8205ce0b9816b12d108ae07a8cfe8453053c6c38598843b0afc258421583e2160a109c849184d083e0ec8320841700ac6d741f9984e075c64a41bb90761122007c6310f921fbc0078820826306ec0988bde8377065c0cd8cc482ab06ec0aa41c782a604ea023c3a9008d0716013821c836f1084463410f8416043a075c02b01d502060408316836b0c9c23941af8852201a07ac45901e906b625f87fc81ab097406a41ab8c72119a0d3c2bd12f635f42908a7709aa1414220832507c609d41d282650c3e11f41fc85451b71069629884bf085213c413184f682fb0aec329407f857e01fa0b0c02d190105760c380d8828306645f04133846e35e2098c19917d90426084805c82530e14053412583de07c433e412386160b72090c10d19be20c4648411f84d2162a08bc2a7034504560c28b968227083c0c181851701043608681d703b2) (q (ReplayFast.packedGroup 6 0x33d2032c2bd0092347400b8d151a32161c2b9806480e703ac04340658e621ebc009c0130ee500fe199803f05f6001c0de40638e5a1ca4219872e8087054c652401f803e2efc0c18cb2803f061c08a4017802e0aec00f807303ed005e040801f00920af4003801708220ec41c1838116aa315c06f82b1011d005e0048063057a010c0038083010a315c5aa8d15010205240248373175a325c4bb86350bca2a9c053808f085a30ac05780170132019408282cf06560172047c2bd1a2a031c68e408380c6001c021801f00920d9c041808581b60b72041c2bd0142315a031c043003e012415e838d1a3a34540318367068634642c38c2b0ae600245d6807d18f603f406a406380120af400f838d1a2a012468e808100c634642c385730e861ee46158083010a1d7443e879c80c7010c00f80070102012406083d70232028c0aa80628103089c1da80c9000e02b4021801f00920aec1b981f71a0e0e341c58c551a0a1fcc68081b301ae02fc04d4043803e010c0fb82bb00e70e2c682838d18aa05240d9815f1929010e0038043003e0e0407b80a7071a224402483670b0e0d14040808f00e603fc0718103023e04a408080af0222243407587410a4235542b98d4882531d0c00887ae823f034c088c42b084e0a84223887881a701245b38b5f0ae62d9448680d316b9040e398871f020202bc5b3857316bd040662f857318cd03fe5ff8b63177203b4033871e81c730dc61f8b7f16662f3c2b980e281ef010c00f800701ee0e0408980a681ef10ac0ac40ed98c62d8c0578c3a81d7350c69d85731a7d021e3a187c10e621ebc3de801108662d72021c00701d60af40478bad17e234540248d1d003e2d5403980670e56021c39885731a3210b426184f909e230ac409871f059e020c0218720810f1cac02482bd13961c84615808701061c9c38f82211cbd03ae15e808f175a2fc468a80491a3a007c1b38d190b0e15cc0038b5500e6038e03387308103001c04040d581de1d72040c2bd011e007c1c58bad17e201341c78b5500e6019c0408c2a811f007c15d82bd011e0e2c12540a1857a2d5468a8d1d1a3215cc4478587014230aa047c08f000a0aec0048b4c81a714843e0408f85760af4047824a818f161c68c8c2b0ae602860578742811f0aec00f8009071a3154682814906e6330c0fa8e5b0c8a1824109401f80920aec15f82bd1a72344413880a1000e2d6c0638d33003e34dc2d4858f011e002415780730e65023e3d8800700120b7414b830b0e6606ec00888130e89007e06382bf057609c415e8d110142001c5ad8d31009234e41c88c5b00122ec46198891015e023c16e81af061634d40dd8ca50ae6077429b81890e86007c0f48738811f0aec13882bd057e34440048391000e023c5ad40c7857e0aec13882bd1a22001c5ad87f3018e0e44004808f855e01cc04740c7857e0af468882dd057609c415e82bf1a2202843f98007018e276c2238d37029212440368c330e663294397850108ca3382063c2bf057609c415e8d11014203dc11f80b1857e0af416e8d108143052415f8d2f014202c469b82bb04e234c415e8d11009234e416e830300122ec414b8ca5031225dc31a86cd018e34cc18782c2818f1074255848681630aec003827081430aec1388007057a0afc688839118b634bc6988b5b01421fcc61988911a6608ec05782d081430afc5ad82bb04e202c403680a08163002403940a1857a0afc6888391011f0afc62d8c330103224415b406d857609c40048007055d012615d800f04e2028415f8d351996012469b800716b633840f8820f1949012e0cb88688093012409480ec8093003c15f8ccb01da02842088049072201b4699804b033a2fdc06d80d280db131415d82710b4611841248dff06121fcc24f84a709660442025c2bf001e34cc076804907220aec007827108220afc69880a101a60c0c652818b00da34ba024c4110576003c13880ed014237dc024804b00db10ac1b7811280970afc0078d331a6e34c40508d351a5e24342558521037d012615f800f01da37dc0cc8d32801f03b41c08243001d011e02387bb0f5a10dc3b84047808e1dac219876e808f10e421a87aa801f03b41c5838d07020284053800f00920d4c1a1804705ba0c0c06d832d05420024025808100da040c14d825b01610206004808117fe2f3c5ec8b750c2a2f72040c0811a76320469e825d194d0206004808f010235346428bb71956185461c408f99062ed46548d470c2a30da040c15d01d5012e62f8bd718c22e1c62e818701d5011e00780ed0702029c1c580468093003c21080ed0702029c1c58113008f03b405082dd065a0a844868206801f03b41c580a1001e16bc14d829d03c203b4007838b01421324111855706860e3415d8047086237fc213804b0d11011e076800f071616bc050829d056a0a7c14d84c90446155c1a183cf07020e3425c8207000e00240ab80c70202064c08f80811a8e32b45dc81890409003e05084c901da0e2c1118343079e0e341b980470ace023c6ff890d0012080c0c7800f04b2047c6748d47190e32b46318d5303e61bda007c3cf06860284076838d0702029c1b9838b121a0024101818f000e031c071800700120b7411d80db065e0cac07f800f1a8e35346438c63048a2ffa007c101023e03540da81b9032607042908049001e) (ReplayFast.packedGroup 6 0x23c644838f189a31cc0f785310852303c4b985c4811f00042148c7f0986109c229837318e607c436086bd1b761bbc0a285070292218a046c0011095022e000833a806300c416e4085810a31ca043c5b1181d021663f82df071a31c4000816f1899020e2e28c0e8103303c039c35b03ba0ae4641406d800203ca031c3030529017e28e855f01f101360cd8001041501260eb8510808f17240a24043800223ea018c38101b500862db81d903aa14aa00fc18503062e8200bc11b0149005622e801180021752007ca331c362772000c2bb0022336415d80111986005c20e800105760044007865b057a33d40f881ef1a0a004e1738c54801f0aec008801f046e08e463a8d07001e186a008c013057a337400982bd192e004468d80091a2a30ac5d6818913e607c466340118026007c00b82bd002201240268d1d198e241c66e4011803e004426382a90699004600f84c7069a00441a98013057a007c615824f1a32005c2158009192e2eb400a81491cfa18d46b58143198d00560ee82bd089e147c26b8d150dce18ec306401180260af468983530822007c615824f1a32131c64b81dd002a00440a48e7d0c6e2a1c66e875f0a35004600982bd192e011c19a8011015a02242ff8637038e020a008c2bd00422d540a987230ed6004439a4015857a344c1a98d1909fa147c21e85410392080410f84d70e721e5c3c887690f1e1b9c66e83a3002a053c049865f039e09ac0874013803e00e416e8013003e020404580070062030c01282df0092161c053832f065a25f429d80728063390400fc2bf0086007c15d8271000e017c00481b112f9007e15f801f0062010e6978d31002e32944348cca80630aec138800900621924021401f857e0aec138800900da063400f872480bf0afc15e808b1a21010e15f82bd1a220aec138801305ba10ac167800918660c2c65280cd176234c43068d348063005c00082bf083a007c0bc4025885a0d9c167401780c6010c15e8c9700be00c466e8085004a005c0f2824f00122eb40c48713198e07bc0f88052804b010c15e8c9703ae30aa00bc06300860094018801700260af43cc84ab1a2610ac167408580be010c012803100260af41b381e5021a1e4c3cc846b08de08943ce406380860af468a405f84ae010e0188025011625f400980430102001c02f82cf001200e41b3853b008e333469d8d3f186a2d74653811d029a0774112876f0eda11ac3b9405f811600c4012897d0026010c0038e410102030c031842d002e017c023853b0716034401f4063999a30d46538b5d18ba0534047405f802600c404380438062001c0188025011625f400b82bf00be34bc5ad80430edd017e15f8d2f095634c201fc19b0281009601f82dd007e0cb4018801708f2004c25b842b05be0094167403f8062001c00481b1002e11e40ca82bd198e06745f888ed00bd00c615d80170332330a00bc2bb002e34040188be9032e330a018c2bb057a1fcc67a4017800e00c415e8d17057e34440098b55192e00fc689815300c60b3c211842d069a345468c8049002e34742c385730ee5018e0a982bf057a34441a98367185634640ee8e7d0c7218dc30086bf0e3235f426b8d1b00a6147c263851b03d6033c663403f857a004c64b82bf1a2210ac16780b918560d4c1b380091a3a34645d68d1503ba15cc149860c8063021401882bf1a6626f401f4031800e02140318017009200c40468013057e34c46658b5b02a21dbc3b6846b08de1dcc4178766811b0afc69740878102029a042c0130102018c0188087059e0d9c042408b802e0b7a043c063085a004c0408031010b0b7c01c8017121a011c1218d3c81030d8c24782ce80c7018c018823b00cf10ec1214065965e065c5a34063857e34cc15f87f3007f2fdc0cb8cca8063004c21582cf05ba0b7c488801712fa0cb4053401380260afc01882bd05be3442018c2bf0026019401f801701020bdc198833312fa001c6978b5b055e010c3914013802600c4032803f010a005c1c5808105ee0cc4199897d000e019c5ff8bb9121a018a033c42d06ce044a031cd3f16c6019c0314013810a005c265803100ca01241c5808100260cc44be890d008e03aa042c2df0061004e265803100ca0e2c04083310666001c2c387af12fa1cc400980d2810305fc0324031857a337401f82bd17e201941778009175a30ac0038d15192e075c0188b5480f72d940578c3c80cb0aec15e8cf505a60be201fc03f06560be401f832b02fd00fe0588081007e0214032836300f60bdc053407b857a33741b38d1918ae2eb415e807b03de331a03dc2bd00f6325a032c03f057a021462b8cdd00ca0204127834d1a32325c2638d1b001207cc03d8bac810b019416d403f80ca0b6c0408065057a093c68c8cdd15b62b5c04682bf007e0c6417b83331a2a2eb44ee8c7b06960d4c61580fd01de076c3aa87570ea6022c2bd809e807f029c1b1834b1466046401f805c80cb02141c180a7010a0e340408049057a0ccc0038b5500ca03044ee83d6810b0af404282dd18ad021616e808480e7011c03940858102021c00b82bd08220cc404283990152325c61580071a262d540618153011f02bc39a408782fe0202042c2bd06660194041c00716a9020615d82bd19ea33643868d0501020dcc1c682ff18aa07cc15d81f9184d020615d82bd05b6)))) (q (q (ReplayFast.packedGroup 6 0xd9c1b18023014e12d471282dc812313241c580b701220d3204cc38b016e0d3420883151c5901ee0a68e7c80cb00a466e8e4100ca026408380eb0c0e01ec16f409980723192032c02902de03dc6b58e5b1c260534032407b86e60e2c03d809882df073459b415398c214fc69e414b81ee35ac0a5814f1cba062c61e414b986a07fc6a041119a9e07fc61c40ef981607fc6324017838e082c088802901ee005c02781c501de05140a5814f18ba065c0a9414b84920e3c4298061046103be01480f71ad6065c3658e7f1a81005e01480ef1ada13240658181002e052c0eb816f0852103410c821282df04140b78c62802f1324003838f016211c44458016830300a40758a87009e1b2c0c0840d1a9d08060c180d8838f00a40778d6d03d233920a5c02901de35b40a5419d8052031c1004111841600a40778d6d033a390416e830303d204420cec029032e03bc6b680f51a2902ae0a280aa823f2fe45f1802d03162f3a055cd3d031630e2028c02901ee17ac182819d0b7e047c0e38a6700a202ac62e41c5838a34f210cc5750da600a407b8305033a071c533844d03d60dcc254848b0a3901fe6758ce900fe307a055c1eb0155082e10c820b17ed086610582188403065c3228651040108660e08d30842f0f6400841a197f2053c5fd83d90341082e1058bfb07b200b40c2887b0ca2151c5f1420b841600a443d86510c8a07a437d8d3a8277339409d8c5e842707a46a2420b805221ec32881e919ca1b7c0828d45081a351a088c11118bd06066c881051aa5058e67081931865052e0f48c36828700a437c410b830a1164000818c811b058c0a1404f88ba03c4182818508ba066401580f1041603f40c480f7023e02340c082730daa052c2f589c10216013a107c45901d1035e22c80d68177116405d4155804e060c0aa81970c8a19440a381750396043a105c02b032e15e4077420785ca09da102c15103c9080e00d802d01e50376181819501b9080673f80f519dd07fe0eb815983e205620fac19903e900660a6848905c600620fcc237138e060c0e8813f02e907de016887b0c8a399a0fac45d02b507a60cb80f483cb066422e804283c3116400841138306044a0eac459034107360a68188839303f4094415d805a08dc0ae417988ba06640bc41c7805202320e2c14f0311069e0a681a71cd9070622c818501e106fe1718489003619ea0dcc0c70ca1061e0f88186836f06640a9406d830601b20abc23902ad06d638080da828b35ac6bd85a308c205140a181eb032a08d433084a6836718ec074417b830a03a42ec817a8363031c2e841af800e027a0d5c1ab168106b629884bf035e12fc4b586870722125c0d641af87220a1a0d5c0051721069e06386448343038c6c6834082bb06640ae400180020a620c9c00104e9063e00081a0831b0004151418b800208a20c4c0010465061e000863e82ff00042dd4179800237e2093c001024d05be000826082bf00042914133800204ca0aec0011b5d056e00081c482b300046b74157800235e20aac0010bd9054e00086ba828300043e8413b800221d2094c00109590496000878881e30004078411f80021c1a08ec0010929046e0008838822b00042d8411380021a62088c0010b95043e0008d84821b0004332410580020a3a081c0011331040600081aa81ff00044c640fd800223ba07bc0010b8d03ce00085c281df00043c640eb8002368a074c0010d81038e000861e81bf000420f40db80021ae2001c0010005035e00089ec81ab00046b340d380023662058c38f01620d42068c4291ba614c42628e41071606b428d85a50aaa13cc0ff40cf875e0492066c0010a4d02ce08980b2818f00042e940c38002360a018c03105bd02860f880a0817f053c04140bb829a020a04dc0010af9012604d8007009102b6000816e814b07642c9409f897e14c44bf80bb02b60a7410d82210a3206dc2a880e90b59026e0008c7318da303c0eb8b3d18e205342dd8d8902e20642040c13b0c6a18dc6c68d7b0d6a1bac35f81a6809331c404f8c7518da029463d80810092132c25f8c73181e075c1aa809b015a07ac64085e90a62146c1b9833d0d22190422740a598ea01246398c0f03ae0d5442288430d2e31340f586030a4a23f204fcc6d013e31d46448c7118e607c40248c7b06ea0294607409b8002026a052c1d706aa219204fcc7518da32246388c7303e201244218c0e810b147c04f408380022422039c0010ce613ba024cc7118fe020c0428c7b18da029463984c7069a0d4c0398c81181e075c0568c75049e321c0a785d7019e01244548c4c815b0a346384073810631fc05284c7069a0d4c07c8c7318da02c464381d900e631d46ff8453015a0a0c02a4073981e31fc04180a501f202c4643807318d902c613380af92fe157c0d640a5991231b46388c7303e2000460781d7013707346b786591ad6051c0e686571b1a058c09e408f84da2004137408780021642041cc71010e32040478c7318da053c041408f814a31c2043cc71013631d46398001011e321c052842b18fe320c0508c850172322c22b8086815b00040ec8c0f0b6227cc0b58d6e814b31fc0528c72815306640c840a583e207bc644838f189902860008876813f35ac4b9814480ab000402a409b98e231b404780818102321a049cb110fea1b6a047cc6d18fe) (ReplayFast.packedGroup 6 0x33645a58031078e337202bce1106a60f3c002807d00ae02b46058193170d015e66c805f173d00f608c8def00fa00f402d80dd00b901460a4894c803702b459b40198032006c00380570076014202bc00300ae0534011807f015a079462b87f318c101fe00482511759015e00380519666075c004810d164d00be04f8397076606ea00cc01b000e0b04028802f003101465a58023173d00ee04080968047009c093401b8046006c01d8cfb00a22d6c6198aeb15ce075c10a80571a6101465ad8003029a30cc68885990c6a35ac73387f31a6500ee670801b8046006c00b8003169a309c0a68cd90b8a07ac0f781f118aa341408c8a6b01460dcc1c482530192340c113894c8037008c00b803b0196150c00d8051010201fc3684081829a00040b8816b101501465998a0f141602c200dcc1f06aa2d2c0a682e30036082431e808d01e500ee01180170196150c01d805101222ccc61b814d021501ee5998c3d186e07c405d405196aa30ac56d8ad7029a0d5402885988077000c66e8b4b029a33940c28e190c6a35ac3f98e6719cd008e01d8023000a2e9a011c03b00f602040eb80228103008c03c85bd018e043c0b485d080f700ec0028b7e80f3098c117403b82c600ec613819319b100ee013803b03260d5402fc17d19c900ee01d86d0804700145cf401780be012400b8023085602e401680aa8047017c00b8023009230ac66e856b1a29017e03d8081009200b4063805f000a2d3403f80c480bf00b4063865d0ca218e45d3818300f23404206805f19b101ee00b8081009202d4016807a80af05340df81d70b8a015c13c809303de0bc41f0835906fd01ee264807b018e2d2c32886a716bd02d6002802d018e18e4328865d0156103402f81e119c9017e082805f177102ae05a8502814b0d341b98b10812f01fc00840178092005c0168ce1018e19443538d30810706e42a3408181020124001802d018e194436f86a71a2a1fcc6a2408199b2000c0418080810b26f40298c5b0dc634da041c7f319b90206024802d016a16f200bc017009200b411b811d10f619740fd81ce80ff06340b2823c80bf00b40fc403f83b203ea00bc049007e005c215802d043a339c711824900fd005e016824d0cf2307c66c835508162d2c0028017173d00fe024800300be33740038b4b0fe600fc673405f983e336466e83c10fe6339a027cc2700122dfa01fc14d03ed00ee22c8c36803333640048b9e802f00ec672400380be005c02480030032013c01f8083148a29245fb8bf9079e186c0a780c106e6025c2288bff01020e3c600408397f2053c0f28bfd010630040a2815f17f5020e0f8884f0106214407b403f809e0064001805f010a10ac5fb80b9007d021621580851802092401fcbfd17f600fc0c2880b000e2cba042c42b03e2085c428837503e2036c04281b4809f00640d080030032017c0278bf1000e300459782e7035e2f5c0528bfe809f0064001805f000e07c4597814d0b8a2f3a00cc00300be02ac027802b032e05540c48019029e2eca027c42b0056065c0aa804f10de08f4322865110d607a405982491a8902de5ae8005176502ce5dd800516c902ae02f802b018e1914328886b03d234546a482e70275000e00b804900be000c5f480ab17e202dc5fb861b06e602cc5ba8bcf03ae024c0028b2e816f29245228543179e02c60eb835504c602c443384848167064c5e740ab81562fdc72080ad17ad02ae5f48bcf0123075c3eb4051816218e2001c05f002e01240488003032e00ac06386510455006611e864d029e00145ae40038156065c0158003018e03cc34186450ca2178c43580f50166345400c800500a102ce698806b1a9102ae01580c70cba19443228639032e02ac44e81470cea04d40e58174816319dc34a82cb05920cf4058833e8123017c04881d700560554063863901b204f2058c3eb07b60e7c19183cc815700ac368409196fe055402fcbe30382339200bc01700be047a03dc2e30006165433c83731cae102a02fc017179e02440a680170416132403d8be917c617140f581ef03e22f5c600838f00be37fa03dc09100f60b8c1014091802e02445e78bd717c6075c0168140813339646df4091802e02445e78b2f17f22f8c04c818a8123005c1058bcf165e2f8c0488099800a050a048c1d70992031c0ac8c010162214c5ff835302022fea03dc0170416024403d4097979e2f5c5fc865517c502465f88e41179e2f5c2cb8be280f7005c597801717e2001c00b820b099200e46008bcf17d22f8c0eb81f108d2021c0a7845317f225ac5fd85b517fd01965aa8e41166d01460f48b5e805300d41a6401780ca005c0148091012e03dc028814b00f60534055409780ca0672048c029033a03dc063814b1ad618e403d814d0b3230ac61a82e70a7e302a03dcb5d03162cca032c065002e082c21880290992093407b80c70d0617946b586390122118420680b91bfe025c5a68c2700f61a2204bc01916662d7c2da8b62812300a407b8d6b0122053444e4091809e2d82032c0170416019401480c70c7203ac5438607016639040118099081a0244077810703de0d1c07680968133008c26480b701a2026205bc0b716ca069c08840b781ee35ac27e884d022102ce6158b55029a069c73e8d17081a3462032c01700ca082a011c4c91bfe10ac01c84610166)) (q (ReplayFast.packedGroup 6 0x2f92031c15105ca3604031844106e6109413d40d5805620fa010c2110041026e04d8bdc805f00bc65c407d86ce01f2068c1d704c5033e0ec810f027a05cc0d940cd88be033200cc1d9003102ae22f80aa819b08e40bd40cb80262d2a04dcdcf013503260638b8480bf003c64e40418c3638441e781190706017c02040c79066083a05ec23908be0242041c02d010502460138183012102ee693854b185901660ea8cda8067021c06a8239006500be23c80a9012e004c01781c917b900be04b80bb1686025c0178ca7040a323a017c45d194a0b7c128812306e600bc02c8c148177329460a83c1192902de0928c4e8153000c04bc00f192d01f618f81a50b11006e00d8a3280d300141c78853023200d202cc12b1959003e0078caa80a70d941ee400f801e025c0298c5100d2324c02c8b43000a01f202cc4c905c602a4024805d02060162054c61b06e602dc16b4069992632c435b8c8e80a7324c0548bdd03360c1422e800f00a601a2054cc93015201240ae8c8e8153003c054800508ba01b46588c8f033202ea054c09716860b8c054808d17b902a604b800f191e324c0cc8b4305c611740298049017602a465840bb80a6012411c89871b2e07ac657838f14d502a630d8e1106e60d4c1e2409f8332365a007ccab012e003c3c28027000a2e5204bc0a91929003e655800f194a012402e887b0ca2323c04f8c92801f02a464a8ca516860b8c0468bdd001e314404b84e4801f02a464a8b4305c632940078b4305c602ea007c37306ea29ac6578c8f03d607f40cc89c90606003a05dc2d70cfe369404b833c816f1a0407f408585c6021205ac1eb04c902a60548caa81670e3c07c4069809200ac026806914cd02a66478ca9033200240548b948163009c5ca40a9804e02a2055c83701d102a60dc8246811b0c1401582d480c70b940318a6e810b0d5426f401b837a2772009c01b0026324c0028b9f0026005c042818303ea339c3f980f117c5006e65f8013800e004c64a801b015200145ca8c1506aa05f46544013803602a40098005011a02ac05882df072202cc22f8239016a075c2e040b5831e2dfa059c017187e211463340b1977630040fa87f31a9d02ae00b81f10116210c61f408d802e055408d8bbc8027006c054808d00263412046c01b011a02a60018ca5002e001469c883d176208e40fa80271a6604943f98c5b05be2fdc1c881871a6d004e613801319fa0b7c1b9839118aa07bc23289b1029225346814013984e1954009408d984e075c00d80171a0e07c472a86590cba0b7c375869506e6142416c854f0a9a034a00dc0a91986323c0028b9d030630640468355003604f2054c0031995028e6e780170e09027e36f8caa81331b3c04bc3551829024e1638b4481230aac074408d811a323a042c45f19d900c60138b86800700c4001407b88be055a033c45f0021000e033800280732ef4382818e8007000c5f180030392339a001c03917fa00e46558039000639046304003807233440018084807307245ee81c9007239045eb4039839200e460081f300f6300c22d808703ae2f3a046c1d718310216042845f013502160568cd2809b08e4026407d972a323c01381b680f72f8400b8bdc80d707c404540658472034a02bc20d019d014e0168132809f074c075403d88c637fa019c1d703c5005e0198017007a34bc02b8003186a075c02783cf0c36014c62e838f00be35040358cfc80a707bc2e2814d032602da027c05703ae00f400b804902c2031c23d403d80fa023404284c900a6053c001803d029e00b408185030c9a0194341816500f6013a03ec05300fa302a046c07d00a6021460580030992015c615842f071a00e41e789bd187a012412a8c38810b0234029c07d0006005c0198057029e0b1c2cc8635012602140488d6b1af617140c58e7f03d600b40ca8049017a014c30d40859ad631940a98145010a315a048cc5b1a6e024469940938c7604a2048c1450dc63442046c033186501f6056805680f7053c1708099041100f602483cf0c360dcc01e406d879e01f2028c1d7036100ce0288033029e01fc063864d1cde0042019c0510066005c003803b16b90146019800900660144003814f03aa02340118b5e80a300cc00b80031a2600245d9802700a100ce02b80ad00da015c03d807f00662e9c0028b4d184e075c066403380fe053c01986d10c9a031c737407f829e00040b581711cf100ce02b814f03aa005c001807f1a2a00cc0cf81e50296302c3718c3880672cdc599803305ce02ca046c1d5176901fe02b807f000a2e1c5bf814f00660b9c5dd407f800a2eb203dc06d00ae005c62e807b1a2600ec05b407b816e30d40a6803305ce3502036c065002e015c0c98c3480cb009c089405d805a012202bc01719c6053c0ea8ce480a301b43f98d3c80371b3c31c4019830a035a00bc01700320f3c00180510856001c06080b900be015c02e801b029a17140f7817918c1017e004807c80bb2ccc0bc8c3880af307c5a58ce919ce07740544051802e0064001861b1c220d4c1b983cf00ae017402f806503ae01445a6814d0b8a00f40f78c5480a30dcc049806b16ca0e3c59b8b5f03de0b142c0805116c501ae03c815880cb309c1e38b3280bf017c0eb861b00ca164c0188b5480cb019410a805280bf30ac035807a80bb38441a9861b06e6) (q (ReplayFast.packedGroup 6 0x145c0fe85ac8033000c00d401581660e3c00780af01dd003e00780031a2a000c0078015001a024c00e80a90032041400b8d2a803b024c006800300a10056031800f0006331c00a8017015100560018015001e00740358068803b00c4059801d07ad006e05a8104802b00540768104802b003c001801519ee006c5f94015801e0054001804d17e100560018cf900362fd2007c105003e00840098199001e00540218017018603a40a780fd01ad007e00781050042007c0098199002a00ac017804d00f601fc5f5402f802e3434685804b17dd00ae009800d17fe00ac038806680430084006806f1aae0414009802f00b201fc033406f801e01bc06f8d8d030a37a460d8c41026e004a037ccd70026003c0088c448043007c6848ad1198a004c00780150041007e00f800f030a02340378105002a03c45fc408d99c601be00f800f020a053c27480de806f03a407e8bfa803f003c03782e1006e330466b808d003e2f82037ccef19aa00540818c0480d701ac01b80a480d708e402c80d31a3d01a66468ca300d63282032c0db013600c407d80b100ba001402b8b4280b703a407f8dbb04c605b44514021829e02fc02180e901be07b4098863b0d5a0b8408380f50ade04e4220839d03520082028c1210155007e0828015805a0054007801700a207c405f801f1a850146032800e806f01fc0364015805a0144082800f002e0074018885306a60e3c01b815d00290076018838f00d20464535812f01e607f400e805b0202068c15380e0802b000c0cc8109002a01fc63b8b8d021e00140374037806200340048363006e009c00b81df01862f0402c8bca806f001c01b40518062214c082800f002e0d4c016805103ae00440558d631ab200341468d0e80a300b400780170076009c620805916da00145e4402d80620144082800f002e03ec074802d000201e40138dbb0bb2034409a81d9013a028c608809f00d203bc5e340a38332364c0e580e2813f005c6a7801f1aa10276082800f00a203ec03c81d901d203446dd8103002e00c45ff80ef17a607c400f8d9318110146082800f00a20034004809d0472030c06c80fa813b005c01c4051801e005c6838031014602740078017047200b4061809100a203bc63c80691751014611c80c300762d3c04f80508147027400781050206028c596813101ce000411e40a3802e00345ff8451002200ec0558b34813b001400380eb01f500c608280870061019e00b8c490316019a018c031013a2cdc082803b18a102760018c56812f000403640318006315c00280e900620932014c2391789002e006802900a6002a049c0030145011e0f88046811f17cc062402183e20082043c0ad002501f60768bd480e7005c05340718236004a028cb6f001a2d42027c05d01f5011e0eb8086804b07c4043401b8dc203a2006c063000e0024012824f001a150c261842d06ce08e40238383018202741df83d7003603540274047801a08e40288071012203ec0968b87164e05340234071801a08e401284c3085a0d9c0588073009d014600180f900a202dc6464051800601440488b7c80c7004c082400d820a000c00680171c46025a006c013000600346518c3106ce018c052800716b201f40228d2c80c7000c65182c70caa34b44298c58801b00340038b66801b32c4006807d187e35540228cec801b004c0a6800d098610b41b3807110a6023c0eb85c503d607bc634811305ca1c3c34186c914de081c0c88635090635ac0318c6a811f310c60682e503de1ecc400858280e301c46258c4303e202fa038c367085a00340388683019636041b9824e80e301c46218d5d196e01145b440719b76130c1a6837300e22cd40498b7280e301c40478cba8227044c59a8b450caa2ce2089cdbb0c7638c40f78c0d0e1e314a051c013197901560518054809f028c027409181460242088c0a30bf102fe05180be821f028c26f400181460002085c0a302fd031605180c48213028c0ad410781461382078c0a301e1021e05180868187028c06140e3814605da069c0a301a5004605180c301c600446c681671bd10216051808481d3028c0744105999e323c60c80c7197d040e015806c8067028c01940438146010a080c27d022e090207fc0a30b79036e05180da804f009c03640df8146038a044c0a301bd004e05180128107028c0c28083011103ee0518502805b00b403640f58146270a076c017013501b60518010808301b40148040819733c40228d5c8147028c43940b5802e025a053c14f029a2da2032c0171aaa01646a0401f88be019400f40a59932005c6904067996a005c6ad405980fe019a00fc45f0027324c0098089019605341e140138112004c00f8c9300b22d2200fc0090112004c649801f01d218ec0c78e191649022666e8c9301ea00ec0028b4a80ef05341718e19041218d41a98d7b014901d60a682e3117901660a6805880a7130c0294029800a130c08c80290706029c03a810880a7046402980a700ee042201ac853071e02cc01a811907ad01ce1df82cc80af35ec07680b5162101560ed835b01c6045402a84df00e617ec1708057011103e60138bac81ef000c67a40f58dda140a079c4c7071e00a2077c38f10ad006e00d833313b903b66bd8d6b04d21222075c027174d011e0f7804681bb009c12640d9804e2ee206bcc070472) (ReplayFast.packedGroup 5 0x368063000604140098003020a00240008005000d00260018105001a00240408b348013018c001800d0012031c6b080630006011c08240098012001400740098012002a007c003020a025c003c0630006041401380e90bb2197c036800700b601e400781d0800f001c5d3400b80c60414001800b04720084048806d020a000c0408b288017003401c40098022002c0318003020a03a403680010076176400482390156003c0454009801a018c0018009166a03445a94011820a018c001800d00da00540008017029a004459a4017800604140068001010e05340398b39035a2dc200ac063000604140368013847203a400080ab01161764007c135003d003608280170007000c00480b100d9000e00680031949003664a800f00160034654400f81320222006c20f01ba2e540028c15010a2d0a005c1050016325c5aa8063029a042c615400b80c604140028bad192e005c05e8d1c8007041400a800f0016004c01080030206004403e40038006002c0818bfe8007040c261800d020a0054001800f0042061400580ed17de009c03b8b77000a2cc2001c01500160414076800f000600640108bf48033041400781c1002b002c01b400f8136002e0058003004e2eb400d8027002a00640c28105002e00c4005800f000600742618021175601dc0418b2b00a606aa010c185002608e4066808b041e00042ec801f827e038a00ec027002a00640c28105002e004c005801d101a0364066401d819e2f2a00dc027020a006400b8013002a002c00680e50522032200cc027002a002c0018b93041e02c412640158016000c00a8b990222326a00ac1050016004c00e81830032006c0ec8014803b002c5da4019803204140188017001e000c011801d1a1a2dac692808f00a6012200ec0bd0025006e0098017178602f46af4019820a00340f3800b0402351c00ac013002e00fc08680288017041400a80030016132c00980190242009468d40198032002c2658009002a004c01880fb001e01740208d05192a07c401940198016001400980db006203ec02a805d00ae2cca005c0090062006407b80fb001e01740058d02803300140188015001e000c00c80930036002c0248003046e034c68d401b985e327c694804516ad006600a8005001e0064005804e8033004c032801701b600cc03a81f116dd0056004800f000a00c401a838f10a602e411a823109ce0064030400f801e005401680628033131c0e1853508e1005600180151a463324009805f002e02ea00ac003002a041400980a11a35005600c84c7001e00f40188019098e0e3c429801b002a11c200dc3b7012a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22262 : (runProg 6 (evenMask 217) (s22262,get4 s22262 0) p22262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h66 h67 h74 h82 h83 h85 h89 h100 h101 h110 h111 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s22262 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4916,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z5963 u74 74),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2458 48),(R (R Z7150 u37 37) u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3418⟩,⟨⟨Z471,Z5144,Z471,Z471⟩,⟨(R u96 Z1602 96),(R (R Z6318 u37 37) u101 101),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2796,(R (R Z7462 u37 37) u101 101),Z2796,Z2796⟩,Z3649⟩,⟨⟨(R Z721 u110 110),(R Z5374 u100 100),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z6628 u37 37) u101 101),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3006,(R (R Z7744 u37 37) u101 101),Z3006,Z3006⟩,Z3866⟩,⟨⟨(R u21 Z1100 21),Z5563,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2217,(R (R Z6912 u74 74) u118 118),Z2217,Z2217⟩,Z3182,Z4363⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R Z4969 u100 100),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R u96 Z1450 96),Z6030,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2507 113),(R (R Z7242 u74 74) u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3454⟩,⟨⟨Z557,Z5202,Z557,Z557⟩,⟨(R u96 Z1646 96),(R Z6388 u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2835 u115 115),(R Z7537 u82 82),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3724⟩,⟨⟨(R Z775 u111 111),Z5427,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u48 Z2039 48),Z6704,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3054,Z7786,Z3054,Z3054⟩,Z3979⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5727,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2248 48),(R (R Z6987 u89 89) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3236,Z4487⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5064,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6126 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7279 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3501⟩,⟨⟨(R Z612 u74 74),Z5253,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1712,(R (R Z6514 u89 89) u118 118),Z1712,Z1712⟩,⟨(R u113 Z2924 113),(R (R (R Z7583 u83 83) u89 89) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3774⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5459,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6792,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3104,(R (R Z7806 u37 37) u101 101),Z3104,Z3104⟩,Z4111⟩,⟨⟨(R u96 Z1238 96),(R Z5781 u100 100),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2305,Z7024,Z2305,Z2305⟩,(R u112 (R u96 Z3310 96) 112),Z4723⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5095,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1557 96),(R (R (R Z6202 u37 37) u74 74) u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u113 Z2718 113),(R (R Z7373 u37 37) u101 101),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3572⟩,⟨⟨Z654,Z5305,Z654,Z654⟩,⟨Z1821,Z6578,Z1821,Z1821⟩,⟨Z2983,(R (R (R Z7705 u37 37) u89 89) u101 101),Z2983,Z2983⟩,Z3842⟩,⟨⟨(R u21 Z1044 21),Z5499,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2162,(R (R Z6859 u37 37) u101 101),Z2162,Z2162⟩,⟨Z3146,(R Z7848 u118 118),Z3146,Z3146⟩,(R Z4215 u100 100)⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5850,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2359 48),(R (R (R Z7099 u37 37) u83 83) u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3339,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4929,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z5986 u89 89),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2463 48),Z7169,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3428⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z5152 u100 100),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1607 96),(R (R Z6350 u82 82) u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2810 u51 51),(R (R Z7466 u37 37) u101 101),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3660⟩,⟨⟨Z736,Z5394,Z736,Z736⟩,⟨Z2009,Z6648,Z2009,Z2009⟩,⟨(R (R Z3025 u51 51) u57 57),Z7755,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3875⟩,⟨⟨Z1114,Z5597,Z1114,Z1114⟩,⟨Z2225,(R Z6932 u82 82),Z2225,Z2225⟩,(R (R Z3208 u110 110) u118 118),Z4407⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4994,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1457 96),Z6063,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2550 113),(R Z7255 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3460⟩,⟨⟨(R Z563 u67 67),Z5211,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1650 96),(R Z6414 u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2840,(R (R (R (R Z7541 u37 37) u82 82) u101 101) u118 118),Z2840,Z2840⟩,Z3758⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5433 u100 100),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2050 48),(R Z6726 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3073,Z7794,Z3073,Z3073⟩,(R Z4011 u100 100)⟩,⟨⟨(R u32 Z1203 32),Z5739,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2255 48),Z6998,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3258 u111 111),(R Z4563 u100 100)⟩⟩,⟨⟨⟨Z308,Z5068,Z308,Z308⟩,⟨(R u32 Z1521 32),(R (R Z6139 u37 37) u101 101),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2675 u100 100) u115 115),(R Z7291 u74 74),(R (R Z2675 u100 100) u115 115),(R (R Z2675 u100 100) u115 115)⟩,Z3517⟩,⟨⟨(R Z617 u74 74),Z5262,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z6526 u89 89),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u113 Z2936 113),(R Z7601 u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3800⟩,⟨⟨Z989,(R Z5469 u100 100),Z989,Z989⟩,⟨Z2121,(R Z6829 u89 89),Z2121,Z2121⟩,⟨Z3109,(R (R (R Z7810 u37 37) u101 101) u118 118),Z3109,Z3109⟩,Z4127⟩,⟨⟨(R u96 Z1247 96),(R Z5787 u100 100),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2317 u37 37),Z7033,(R Z2317 u37 37),(R Z2317 u37 37)⟩,Z3320,Z4737⟩⟩,⟨⟨⟨Z356,Z5110,Z356,Z356⟩,⟨(R u96 Z1561 96),(R (R Z6214 u74 74) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2744,Z7387,Z2744,Z2744⟩,Z3616⟩,⟨⟨(R Z668 u69 69),Z5328,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1840,(R (R Z6602 u37 37) u101 101),Z1840,Z1840⟩,⟨Z2988,(R (R (R Z7709 u37 37) u89 89) u101 101),Z2988,Z2988⟩,Z3850⟩,⟨⟨(R u21 Z1051 21),Z5504,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2176,Z6873,Z2176,Z2176⟩,Z3154,Z4263⟩,⟨⟨(R (R Z1359 u74 74) u82 82),Z5864,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2364 48),(R (R Z7129 u37 37) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3380,Z4809⟩⟩⟩,⟨⟨⟨⟨Z159,Z4939,Z159,Z159⟩,⟨(R u32 Z1426 32),(R (R Z6000 u37 37) u101 101),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2481 112),(R Z7198 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3434⟩,⟨⟨Z519,Z5184,Z519,Z519⟩,⟨(R u32 Z1629 32),(R (R (R Z6370 u37 37) u82 82) u101 101),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2821,(R (R Z7513 u82 82) u89 89),Z2821,Z2821⟩,Z3697⟩,⟨⟨Z740,Z5411,Z740,Z740⟩,⟨(R (R Z2024 u101 101) u111 111),Z6664,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨Z3032,(R (R Z7769 u37 37) u101 101),Z3032,Z3032⟩,Z3880⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5652,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2235,Z6945,Z2235,Z2235⟩,Z3223,(R Z4431 u100 100)⟩⟩,⟨⟨⟨Z261,Z5056,Z261,Z261⟩,⟨Z1476,Z6074,Z1476,Z1476⟩,⟨Z2628,(R Z7264 u74 74),Z2628,Z2628⟩,Z3467⟩,⟨⟨Z568,Z5223,Z568,Z568⟩,⟨(R u96 Z1654 96),(R Z6426 u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2866,(R (R (R Z7545 u37 37) u82 82) u101 101),Z2866,Z2866⟩,Z3762⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5437,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2070 112),Z6747,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3080,(R (R (R Z7798 u37 37) u101 101) u118 118),Z3080,Z3080⟩,Z4043⟩,⟨⟨(R u32 Z1215 32),Z5746,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2269 112),(R (R Z7009 u37 37) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3264,(R Z4587 u100 100)⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5072,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1533 32),Z6154,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2679 u100 100) u115 115),(R (R (R Z7312 u37 37) u82 82) u101 101),(R (R Z2679 u100 100) u115 115),(R (R Z2679 u100 100) u115 115)⟩,Z3524⟩,⟨⟨Z622,Z5266,Z622,Z622⟩,⟨Z1765,Z6553,Z1765,Z1765⟩,⟨Z2962,(R (R (R Z7608 u37 37) u83 83) u101 101),Z2962,Z2962⟩,Z3823⟩,⟨⟨Z999,Z5478,Z999,Z999⟩,⟨(R (R Z2135 u73 73) u97 97),Z6846,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z3130 u57 57),(R (R Z7814 u37 37) u101 101),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4147⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5803,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2342 u101 101) u110 110) u111 111),(R Z7050 u74 74),(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R (R Z2342 u101 101) u110 110) u111 111)⟩,Z3324,Z4757⟩⟩,⟨⟨⟨Z378,Z5123,Z378,Z378⟩,⟨(R u32 Z1576 32),(R (R Z6262 u37 37) u101 101),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2754,(R (R (R Z7415 u37 37) u83 83) u101 101),Z2754,Z2754⟩,Z3620⟩,⟨⟨Z678,Z5345,Z678,Z678⟩,⟨Z1936,(R (R Z6608 u37 37) u101 101),Z1936,Z1936⟩,⟨Z2993,(R Z7722 u89 89),Z2993,Z2993⟩,Z3857⟩,⟨⟨(R u21 Z1058 21),Z5524,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6882,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3158,Z4303⟩,⟨⟨Z1375,Z5870,Z1375,Z1375⟩,⟨(R u48 Z2405 48),(R (R Z7137 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3393,Z4831⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4948,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1440 96),(R Z6010 u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2485 112),(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3445⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5192,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1642 32),(R Z6380 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2828,(R Z7533 u82 82),Z2828,Z2828⟩,Z3708⟩,⟨⟨Z761,Z5415,Z761,Z761⟩,⟨Z2030,(R Z6686 u118 118),Z2030,Z2030⟩,⟨(R Z3047 u115 115),(R (R Z7773 u37 37) u101 101),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z3884⟩,⟨⟨(R u21 Z1161 21),Z5704,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z2240 u111 111),(R (R Z6954 u82 82) u118 118),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3232,Z4455⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5060,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u21 Z1484 21),Z6106,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2648,(R (R (R Z7268 u37 37) u74 74) u101 101),Z2648,Z2648⟩,Z3495⟩,⟨⟨Z587,Z5242,Z587,Z587⟩,⟨(R u96 Z1658 96),(R Z6498 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2888 u118 118),(R Z7561 u82 82),(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z3767⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5441,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2084,Z6778,Z2084,Z2084⟩,⟨Z3092,(R (R Z7802 u37 37) u101 101),Z3092,Z3092⟩,Z4071⟩,⟨⟨(R u96 Z1229 96),Z5751,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2281 112),(R (R Z7013 u37 37) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3284 32) 48),Z4667⟩⟩,⟨⟨⟨Z346,Z5084,Z346,Z346⟩,⟨(R u96 Z1547 96),(R Z6175 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u49 (R u21 Z2688 21) 49),Z7369,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,Z3555⟩,⟨⟨Z634,Z5287,Z634,Z634⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z6570 u37 37) u101 101),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7689 u37 37) u89 89) u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3829⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z5486,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z2151,Z6855,Z2151,Z2151⟩,⟨Z3137,Z7839,Z3137,Z3137⟩,Z4175⟩,⟨⟨Z1316,Z5814,Z1316,Z1316⟩,⟨(R u48 Z2349 48),(R (R Z7074 u37 37) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3328,Z4775⟩⟩,⟨⟨⟨Z400,Z5140,Z400,Z400⟩,⟨(R u32 Z1581 32),(R Z6274 u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2787,Z7450,Z2787,Z2787⟩,Z3641⟩,⟨⟨Z695,Z5369,Z695,Z695⟩,⟨(R (R (R Z1971 u101 101) u110 110) u118 118),(R (R Z6616 u37 37) u101 101),(R (R (R Z1971 u101 101) u110 110) u118 118),(R (R (R Z1971 u101 101) u110 110) u118 118)⟩,⟨Z2997,Z7740,Z2997,Z2997⟩,Z3861⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z5541,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z2209,(R (R Z6903 u74 74) u82 82),Z2209,Z2209⟩,Z3167,Z4327⟩,⟨⟨Z1385,(R Z5887 u74 74),Z1385,Z1385⟩,⟨(R u48 Z2409 48),(R (R Z7146 u37 37) u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3399,Z4906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4921,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R Z1409 u89 89),Z5970,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2459 48),(R (R Z7151 u37 37) u101 101),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3420⟩,⟨⟨Z472,Z5145,Z472,Z472⟩,⟨(R u96 Z1603 96),(R (R Z6320 u37 37) u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2797,(R (R (R Z7463 u37 37) u101 101) u118 118),Z2797,Z2797⟩,Z3651⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z5377 u100 100),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1977,Z6630,Z1977,Z1977⟩,⟨Z3018,(R (R Z7745 u37 37) u101 101),Z3018,Z3018⟩,Z3868⟩,⟨⟨(R u21 Z1101 21),Z5565,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2219,(R Z6914 u74 74),Z2219,Z2219⟩,Z3184,Z4375⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4984,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1451 96),Z6042,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2508 113),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3455⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5203,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1647 96),(R Z6390 u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2836 u115 115),(R Z7538 u82 82),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3733⟩,⟨⟨Z777,Z5429,Z777,Z777⟩,⟨(R u48 Z2041 48),Z6710,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3055,(R Z7787 u118 118),Z3055,Z3055⟩,Z3987⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5733,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2249 48),(R Z6989 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3248,Z4507⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5065,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R Z1516 u85 85),Z6134,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2665,(R Z7282 u74 74),Z2665,Z2665⟩,Z3503⟩,⟨⟨(R Z613 u74 74),(R Z5258 u100 100),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1723,(R (R Z6516 u89 89) u118 118),Z1723,Z1723⟩,⟨(R u113 Z2927 113),(R (R (R Z7589 u37 37) u83 83) u101 101),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3793⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5460,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2110,(R (R (R Z6798 u37 37) u82 82) u101 101),Z2110,Z2110⟩,⟨Z3105,(R (R Z7807 u37 37) u101 101),Z3105,Z3105⟩,Z4115⟩,⟨⟨(R u96 Z1242 96),(R Z5782 u100 100),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2308,(R Z7028 u118 118),Z2308,Z2308⟩,Z3317,Z4727⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5097,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1558 96),(R Z6206 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R Z7374 u37 37) u101 101),(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R Z2731 u85 85) u101 101) u118 118)⟩,Z3613⟩,⟨⟨Z660,Z5306,Z660,Z660⟩,⟨Z1822,Z6586,Z1822,Z1822⟩,⟨Z2984,(R (R (R Z7706 u37 37) u89 89) u101 101),Z2984,Z2984⟩,Z3847⟩,⟨⟨(R u21 Z1045 21),Z5500,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z2164,(R (R Z6860 u37 37) u101 101),Z2164,Z2164⟩,⟨Z3151,Z7850,Z3151,Z3151⟩,Z4239⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z5852,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2360 48),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3351,(R Z4803 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u66 Z87 66) u74 74) u82 82),Z4931,(R (R (R u66 Z87 66) u74 74) u82 82),(R (R (R u66 Z87 66) u74 74) u82 82)⟩,⟨(R u32 Z1419 32),(R (R Z5997 u37 37) u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2466 48),(R (R (R Z7180 u37 37) u74 74) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3430⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5167,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1608 96),(R (R Z6352 u82 82) u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2812 u51 51),(R (R Z7467 u37 37) u101 101),(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3675⟩,⟨⟨Z737,Z5408,Z737,Z737⟩,⟨Z2010,(R Z6654 u118 118),Z2010,Z2010⟩,⟨Z3026,Z7758,Z3026,Z3026⟩,Z3876⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5603,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2229,(R Z6935 u89 89),Z2229,Z2229⟩,(R (R Z3210 u110 110) u118 118),Z4411⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5007,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1458 96),Z6066,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2551 113),(R (R (R Z7257 u37 37) u74 74) u101 101),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3462⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5213,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1651 96),(R (R (R Z6418 u37 37) u83 83) u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2841,(R (R (R Z7542 u37 37) u82 82) u101 101),Z2841,Z2841⟩,Z3759⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5434,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u112 Z2058 112),Z6730,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3075,Z7795,Z3075,Z3075⟩,Z4023⟩,⟨⟨(R u32 Z1206 32),Z5743,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2259 48),Z7000,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3260 u111 111),(R Z4575 u100 100)⟩⟩,⟨⟨⟨Z309,Z5069,Z309,Z309⟩,⟨(R u32 Z1522 32),(R (R Z6140 u37 37) u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2676 u115 115),(R Z7292 u74 74),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3519⟩,⟨⟨Z618,Z5263,Z618,Z618⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z6538 u37 37) u101 101),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2946,(R (R (R Z7605 u37 37) u83 83) u101 101),Z2946,Z2946⟩,Z3810⟩,⟨⟨Z991,(R Z5470 u100 100),Z991,Z991⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z6831 u37 37) u89 89) u101 101),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3115,(R (R (R Z7811 u37 37) u101 101) u118 118),Z3115,Z3115⟩,Z4131⟩,⟨⟨Z1255,(R Z5788 u100 100),Z1255,Z1255⟩,⟨Z2318,Z7035,Z2318,Z2318⟩,Z3321,Z4742⟩⟩,⟨⟨⟨Z372,Z5116,Z372,Z372⟩,⟨(R u32 Z1573 32),(R (R Z6216 u74 74) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2748,Z7394,Z2748,Z2748⟩,Z3617⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z5330 u100 100),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1843,(R (R Z6603 u37 37) u101 101),Z1843,Z1843⟩,⟨Z2989,(R (R (R Z7710 u37 37) u89 89) u101 101),Z2989,Z2989⟩,Z3852⟩,⟨⟨(R u21 Z1052 21),Z5505,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R Z2183 u110 110),(R Z6877 u118 118),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3155,(R Z4275 u100 100)⟩,⟨⟨Z1360,Z5866,Z1360,Z1360⟩,⟨(R u48 Z2402 48),Z7131,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3384,Z4810⟩⟩⟩,⟨⟨⟨⟨Z160,Z4940,Z160,Z160⟩,⟨(R u32 Z1430 32),Z6002,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2482 112),(R (R Z7206 u74 74) u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3436⟩,⟨⟨Z522,Z5185,Z522,Z522⟩,⟨(R u32 Z1631 32),(R (R (R Z6372 u37 37) u82 82) u101 101),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2822,(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),Z2822,Z2822⟩,Z3703⟩,⟨⟨Z747,Z5412,Z747,Z747⟩,⟨(R (R Z2025 u101 101) u111 111),Z6670,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨Z3035,(R (R Z7770 u37 37) u101 101),Z3035,Z3035⟩,Z3881⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5658,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R Z2236 u111 111),(R Z6950 u82 82),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3224,Z4435⟩⟩,⟨⟨⟨Z262,Z5057,Z262,Z262⟩,⟨(R u21 Z1480 21),(R Z6084 u118 118),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2645,(R (R (R Z7265 u37 37) u74 74) u101 101),Z2645,Z2645⟩,Z3488⟩,⟨⟨Z573,Z5224,Z573,Z573⟩,⟨(R u96 Z1655 96),(R (R Z6432 u83 83) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2876,(R (R Z7547 u82 82) u118 118),Z2876,Z2876⟩,Z3763⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5438,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2071 112),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3081,(R (R Z7799 u37 37) u101 101),Z3081,Z3081⟩,Z4047⟩,⟨⟨(R u32 Z1218 32),Z5747,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2274 112),(R (R Z7010 u37 37) u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3274 32) 48),Z4607⟩⟩,⟨⟨⟨Z334,Z5075,Z334,Z334⟩,⟨(R u32 Z1534 32),Z6158,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2681,(R Z7319 u82 82),Z2681,Z2681⟩,Z3525⟩,⟨⟨Z627,Z5267,Z627,Z627⟩,⟨Z1770,Z6560,Z1770,Z1770⟩,⟨Z2965,(R (R (R Z7611 u37 37) u83 83) u101 101),Z2965,Z2965⟩,Z3824⟩,⟨⟨Z1005,Z5480,Z1005,Z1005⟩,⟨Z2136,Z6847,Z2136,Z2136⟩,⟨Z3132,(R (R Z7815 u37 37) u101 101),Z3132,Z3132⟩,(R Z4151 u100 100)⟩,⟨⟨Z1307,Z5807,Z1307,Z1307⟩,⟨(R (R (R Z2343 u101 101) u110 110) u111 111),(R Z7051 u74 74),(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R (R Z2343 u101 101) u110 110) u111 111)⟩,Z3325,Z4763⟩⟩,⟨⟨⟨Z379,Z5127,Z379,Z379⟩,⟨(R u32 Z1578 32),(R (R Z6264 u37 37) u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2755 u50 50),(R (R (R Z7436 u37 37) u89 89) u101 101),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3632⟩,⟨⟨Z680,Z5357,Z680,Z680⟩,⟨Z1943,(R (R (R Z6610 u37 37) u101 101) u118 118),Z1943,Z1943⟩,⟨Z2994,(R (R Z7724 u89 89) u118 118),Z2994,Z2994⟩,Z3858⟩,⟨⟨(R u21 Z1062 21),Z5528,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z2189,Z6883,Z2189,Z2189⟩,Z3163,Z4307⟩,⟨⟨Z1376,Z5871,Z1376,Z1376⟩,⟨(R u48 Z2406 48),Z7141,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3394,Z4854⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4953,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1444 96),Z6014,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R (R Z7223 u74 74) u83 83),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,Z3446⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5195,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1643 96),(R (R Z6382 u82 82) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2829,(R (R Z7534 u82 82) u118 118),Z2829,Z2829⟩,Z3710⟩,⟨⟨(R Z772 u111 111),Z5416,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u48 Z2032 48),(R Z6688 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3049 u115 115),(R (R Z7774 u37 37) u101 101),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z3885⟩,⟨⟨(R u21 Z1164 21),Z5706,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2242,(R Z6956 u82 82),Z2242,Z2242⟩,Z3233,Z4459⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5061,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1485,Z6110,Z1485,Z1485⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7269 u37 37) u74 74) u101 101),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3496⟩,⟨⟨Z588,Z5243,Z588,Z588⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6502 u37 37) u89 89) u101 101),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2890 u118 118),(R Z7566 u82 82),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3769⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5442,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z2105 u9 9),Z6784,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3099,(R (R (R Z7803 u37 37) u101 101) u118 118),Z3099,Z3099⟩,Z4075⟩,⟨⟨(R u96 Z1232 96),(R Z5764 u100 100),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2287 112),(R (R Z7014 u37 37) u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3300 96) 112),Z4711⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5089,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1548 96),(R (R Z6178 u74 74) u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u49 Z2692 49),(R (R Z7370 u37 37) u101 101),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3559⟩,⟨⟨(R Z639 u9 9),Z5298,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R Z6571 u37 37) u101 101),(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩,⟨Z2973,(R (R Z7692 u89 89) u118 118),Z2973,Z2973⟩,Z3830⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z5487,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z2156,(R (R Z6856 u37 37) u101 101),Z2156,Z2156⟩,⟨Z3139,Z7841,Z3139,Z3139⟩,Z4179⟩,⟨⟨Z1317,Z5816,Z1317,Z1317⟩,⟨(R u48 Z2350 48),(R Z7085 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3333,Z4779⟩⟩,⟨⟨⟨Z403,Z5141,Z403,Z403⟩,⟨(R u32 Z1582 32),Z6278,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2789,(R (R Z7453 u37 37) u101 101),Z2789,Z2789⟩,Z3642⟩,⟨⟨Z697,Z5370,Z697,Z697⟩,⟨(R (R Z1972 u101 101) u110 110),(R (R Z6618 u37 37) u101 101),(R (R Z1972 u101 101) u110 110),(R (R Z1972 u101 101) u110 110)⟩,⟨Z2998,(R (R Z7741 u37 37) u101 101),Z2998,Z2998⟩,Z3862⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),(R Z5547 u100 100),(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z2210,(R Z6907 u74 74),Z2210,Z2210⟩,Z3175,Z4343⟩,⟨⟨Z1396,(R (R Z5922 u37 37) u101 101),Z1396,Z1396⟩,⟨(R u48 Z2410 48),(R (R (R Z7147 u37 37) u101 101) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3412,Z4908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4924,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z5974 u82 82),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2461 48),(R Z7158 u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3424⟩,⟨⟨Z475,Z5146,Z475,Z475⟩,⟨(R u96 Z1604 96),Z6326,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2807,(R (R Z7464 u37 37) u101 101),Z2807,Z2807⟩,Z3654⟩,⟨⟨Z724,(R Z5381 u100 100),Z724,Z724⟩,⟨Z1996,Z6642,Z1996,Z1996⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7746 u37 37) u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3870⟩,⟨⟨(R u21 Z1102 21),Z5581,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2223,(R Z6916 u74 74),Z2223,Z2223⟩,Z3191,Z4379⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4987,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1452 96),(R Z6048 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u113 Z2515 113),(R (R Z7247 u74 74) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3456⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5208,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1648 96),(R Z6398 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2838 u115 115),(R (R (R Z7539 u37 37) u82 82) u101 101),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3735⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5431,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2047 48),(R Z6720 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3056,(R Z7790 u118 118),Z3056,Z3056⟩,Z3991⟩,⟨⟨(R Z1198 u85 85),Z5734,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2253 48),(R Z6991 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3250,Z4539⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5066,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1519,(R (R Z6137 u37 37) u101 101),Z1519,Z1519⟩,⟨Z2667,(R (R Z7283 u74 74) u118 118),Z2667,Z2667⟩,Z3505⟩,⟨⟨(R Z614 u74 74),Z5260,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R Z1734 u2 2),(R Z6518 u89 89),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u113 Z2930 113),(R Z7593 u83 83),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3794⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5467 u100 100),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2112,(R Z6805 u82 82),Z2112,Z2112⟩,⟨Z3107,(R (R (R Z7808 u37 37) u101 101) u118 118),Z3107,Z3107⟩,Z4119⟩,⟨⟨(R u96 Z1244 96),(R Z5784 u100 100),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2311,(R Z7030 u118 118),Z2311,Z2311⟩,Z3318,Z4733⟩⟩,⟨⟨⟨Z353,Z5100,Z353,Z353⟩,⟨(R u96 Z1559 96),(R Z6210 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2742,(R (R Z7375 u37 37) u101 101),Z2742,Z2742⟩,Z3614⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5314,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1828,Z6590,Z1828,Z1828⟩,⟨Z2985,(R (R (R (R Z7707 u37 37) u89 89) u101 101) u118 118),Z2985,Z2985⟩,Z3848⟩,⟨⟨(R u21 Z1046 21),Z5501,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z2165,(R (R Z6861 u37 37) u101 101),Z2165,Z2165⟩,Z3152,Z4243⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5853,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2361 48),(R Z7122 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3352,Z4807⟩⟩⟩,⟨⟨⟨⟨Z141,Z4932,Z141,Z141⟩,⟨(R u32 Z1420 32),(R (R Z5998 u37 37) u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2467 48),(R Z7187 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3432⟩,⟨⟨Z512,Z5173,Z512,Z512⟩,⟨(R u32 Z1627 32),(R (R Z6358 u82 82) u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2815,(R (R Z7492 u82 82) u83 83),Z2815,Z2815⟩,Z3679⟩,⟨⟨Z738,Z5409,Z738,Z738⟩,⟨Z2013,(R Z6656 u118 118),Z2013,Z2013⟩,⟨Z3028,(R Z7762 u118 118),Z3028,Z3028⟩,Z3877⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5624,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2230,Z6940,Z2230,Z2230⟩,Z3211,Z4419⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5030,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1466,(R (R Z6070 u37 37) u101 101),Z1466,Z1466⟩,⟨(R u113 Z2556 113),(R Z7261 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3463⟩,⟨⟨Z565,Z5214,Z565,Z565⟩,⟨(R u96 Z1652 96),(R (R (R Z6420 u37 37) u83 83) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2864,(R (R (R Z7543 u37 37) u82 82) u101 101),Z2864,Z2864⟩,Z3760⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5435,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u112 Z2064 112),Z6738,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3077,Z7796,Z3077,Z3077⟩,Z4035⟩,⟨⟨(R u32 Z1209 32),Z5744,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2260 48),(R (R Z7001 u37 37) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3261 u111 111),(R Z4579 u100 100)⟩⟩,⟨⟨⟨Z310,Z5070,Z310,Z310⟩,⟨(R u32 Z1523 32),Z6146,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2677 u100 100) u115 115),(R (R Z7299 u37 37) u101 101),(R (R Z2677 u100 100) u115 115),(R (R Z2677 u100 100) u115 115)⟩,Z3521⟩,⟨⟨Z620,Z5264,Z620,Z620⟩,⟨(R u66 Z1756 66),(R (R Z6540 u37 37) u101 101),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨Z2958,(R (R (R Z7606 u37 37) u83 83) u101 101),Z2958,Z2958⟩,Z3820⟩,⟨⟨Z992,Z5473,Z992,Z992⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6840 u37 37) u101 101),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3119,(R (R Z7812 u37 37) u101 101),Z3119,Z3119⟩,Z4135⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5792,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2319 u37 37),(R (R Z7042 u74 74) u89 89),(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3322,Z4745⟩⟩,⟨⟨⟨Z375,Z5120,Z375,Z375⟩,⟨(R u32 Z1574 32),(R Z6218 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2749,(R (R (R Z7403 u37 37) u82 82) u101 101),Z2749,Z2749⟩,Z3618⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5336,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1844,(R (R Z6604 u37 37) u101 101),Z1844,Z1844⟩,⟨Z2990,(R (R (R Z7711 u37 37) u89 89) u101 101),Z2990,Z2990⟩,Z3854⟩,⟨⟨(R u21 Z1056 21),Z5506,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R (R Z2184 u74 74) u110 110),Z6880,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,Z3156,Z4279⟩,⟨⟨Z1371,Z5867,Z1371,Z1371⟩,⟨(R u48 Z2403 48),Z7133,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3385,Z4814⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z4942 u100 100),Z161,Z161⟩,⟨(R u32 Z1431 32),Z6006,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2483 112),(R (R (R (R Z7207 u37 37) u74 74) u82 82) u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3437⟩,⟨⟨Z531,Z5186,Z531,Z531⟩,⟨(R u32 Z1636 32),(R Z6374 u82 82),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2823,(R (R (R Z7523 u37 37) u82 82) u101 101),Z2823,Z2823⟩,Z3704⟩,⟨⟨Z748,Z5413,Z748,Z748⟩,⟨(R (R Z2027 u101 101) u111 111),(R Z6676 u118 118),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨Z3044,(R (R (R Z7771 u37 37) u101 101) u118 118),Z3044,Z3044⟩,Z3882⟩,⟨⟨Z1148,(R Z5671 u100 100),Z1148,Z1148⟩,⟨(R Z2237 u111 111),(R (R (R Z6951 u37 37) u82 82) u101 101),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3226,Z4443⟩⟩,⟨⟨⟨Z263,Z5058,Z263,Z263⟩,⟨Z1482,Z6086,Z1482,Z1482⟩,⟨Z2646,(R (R (R Z7266 u37 37) u74 74) u101 101),Z2646,Z2646⟩,Z3489⟩,⟨⟨Z574,Z5230,Z574,Z574⟩,⟨(R u96 Z1656 96),(R Z6442 u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2885,(R Z7554 u82 82),Z2885,Z2885⟩,Z3764⟩,⟨⟨Z894,Z5439,Z894,Z894⟩,⟨(R u112 Z2076 112),(R Z6763 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3086,(R (R Z7800 u37 37) u101 101),Z3086,Z3086⟩,Z4059⟩,⟨⟨(R u32 Z1219 32),Z5748,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2275 112),(R (R (R Z7011 u37 37) u101 101) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3280 32) 48),Z4659⟩⟩,⟨⟨⟨Z335,Z5077,Z335,Z335⟩,⟨(R u32 Z1535 32),Z6162,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u49 Z2682 49),(R (R Z7354 u37 37) u101 101),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3542⟩,⟨⟨Z628,(R Z5272 u100 100),Z628,Z628⟩,⟨(R (R Z1788 u3 3) u51 51),Z6564,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7618 u83 83) u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3825⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5483,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z2145,(R (R Z6848 u37 37) u101 101),Z2145,Z2145⟩,⟨Z3133,(R (R Z7817 u37 37) u101 101),Z3133,Z3133⟩,Z4159⟩,⟨⟨Z1312,Z5811,Z1312,Z1312⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7052 u74 74),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3326,Z4769⟩⟩,⟨⟨⟨Z383,Z5133,Z383,Z383⟩,⟨(R u32 Z1579 32),Z6270,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2756 u50 50),(R (R Z7445 u37 37) u101 101),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3637⟩,⟨⟨Z692,(R Z5363 u100 100),Z692,Z692⟩,⟨(R Z1946 u37 37),(R (R (R Z6612 u37 37) u101 101) u118 118),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2995,(R (R Z7733 u37 37) u101 101),Z2995,Z2995⟩,Z3859⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5537,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2203,(R (R Z6893 u37 37) u101 101),Z2203,Z2203⟩,Z3165,Z4319⟩,⟨⟨Z1380,Z5872,Z1380,Z1380⟩,⟨(R u48 Z2407 48),Z7144,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3395,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),Z4957,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R u96 Z1445 96),Z6018,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u49 Z2500 49),(R (R Z7239 u74 74) u89 89),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3451⟩,⟨⟨Z544,Z5196,Z544,Z544⟩,⟨(R u96 Z1644 96),(R (R Z6384 u82 82) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2833,(R Z7535 u82 82),Z2833,Z2833⟩,Z3716⟩,⟨⟨(R Z773 u111 111),Z5418,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u48 Z2035 48),Z6690,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3051 u115 115),(R (R Z7775 u37 37) u101 101),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z3886⟩,⟨⟨Z1167,Z5707,Z1167,Z1167⟩,⟨(R u48 Z2243 48),(R (R (R Z6963 u37 37) u83 83) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3234,Z4463⟩⟩,⟨⟨⟨(R u66 Z284 66),Z5062,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R u21 Z1486 21),(R Z6114 u82 82),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7270 u37 37) u74 74) u101 101),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3498⟩,⟨⟨Z590,Z5247,Z590,Z590⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6504 u37 37) u89 89) u101 101),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2892 u118 118),(R (R Z7579 u83 83) u89 89),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3771⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z5454 u100 100),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6785 u37 37) u101 101),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3101,(R (R Z7804 u37 37) u101 101),Z3101,Z3101⟩,(R Z4083 u100 100)⟩,⟨⟨(R u96 Z1235 96),(R Z5765 u100 100),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2292 u100 100),(R (R Z7015 u37 37) u101 101),(R Z2292 u100 100),(R Z2292 u100 100)⟩,(R u112 (R u96 Z3306 96) 112),Z4715⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5091,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1549 96),(R (R Z6180 u74 74) u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R Z7371 u37 37) u101 101),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3560⟩,⟨⟨(R Z640 u9 9),Z5303,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R Z6572 u37 37) u101 101),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115)⟩,⟨Z2978,(R (R (R Z7697 u37 37) u89 89) u101 101),Z2978,Z2978⟩,Z3831⟩,⟨⟨(R Z1040 u83 83),Z5491,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z2158,(R (R Z6857 u37 37) u101 101),Z2158,Z2158⟩,⟨Z3141,Z7842,Z3141,Z3141⟩,Z4183⟩,⟨⟨Z1327,Z5832,Z1327,Z1327⟩,⟨(R u48 Z2351 48),(R (R (R Z7087 u37 37) u82 82) u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3335,Z4785⟩⟩,⟨⟨⟨Z404,Z5142,Z404,Z404⟩,⟨(R u96 Z1600 96),Z6282,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2790,Z7455,Z2790,Z2790⟩,Z3644⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z5371,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R (R (R Z1974 u101 101) u110 110) u118 118),(R (R Z6620 u37 37) u101 101),(R (R (R Z1974 u101 101) u110 110) u118 118),(R (R (R Z1974 u101 101) u110 110) u118 118)⟩,⟨Z2999,(R (R Z7742 u37 37) u101 101),Z2999,Z2999⟩,Z3863⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R Z5548 u100 100),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2211,(R Z6908 u74 74),Z2211,Z2211⟩,Z3176,Z4355⟩,⟨⟨Z1405,Z5951,Z1405,Z1405⟩,⟨(R u48 Z2411 48),(R (R Z7148 u37 37) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3413,Z4910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4926,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R Z1411 u83 83),(R Z5978 u83 83),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u48 Z2462 48),Z7162,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3427⟩,⟨⟨Z478,Z5147,Z478,Z478⟩,⟨(R u96 Z1605 96),Z6336,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2808 u51 51),(R (R Z7465 u37 37) u101 101),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3656⟩,⟨⟨Z735,Z5393,Z735,Z735⟩,⟨Z2002,Z6646,Z2002,Z2002⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7747 u37 37) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3874⟩,⟨⟨(R u21 Z1105 21),Z5582,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2224,(R (R Z6924 u37 37) u101 101),Z2224,Z2224⟩,(R (R Z3205 u110 110) u118 118),Z4399⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4989,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1456 96),(R Z6058 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R (R Z7249 u37 37) u74 74) u101 101),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3458⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5209,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1649 96),(R Z6400 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2839 u115 115),(R (R (R Z7540 u37 37) u82 82) u101 101),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3756⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5432,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2048 48),(R (R Z6723 u37 37) u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3067,Z7793,Z3067,Z3067⟩,Z3999⟩,⟨⟨(R Z1199 u83 83),Z5738,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u48 Z2254 48),(R (R Z6993 u37 37) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3252,Z4543⟩⟩,⟨⟨⟨Z300,Z5067,Z300,Z300⟩,⟨(R u32 Z1520 32),(R (R Z6138 u37 37) u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2672,(R (R Z7284 u74 74) u118 118),Z2672,Z2672⟩,Z3506⟩,⟨⟨Z616,Z5261,Z616,Z616⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z6522 u89 89),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u113 Z2933 113),(R (R (R Z7597 u37 37) u83 83) u101 101),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3799⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5468 u100 100),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2115,(R (R (R Z6810 u37 37) u83 83) u101 101),Z2115,Z2115⟩,⟨Z3108,(R (R (R Z7809 u37 37) u101 101) u118 118),Z3108,Z3108⟩,Z4123⟩,⟨⟨(R u96 Z1245 96),(R Z5785 u100 100),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2314,Z7031,Z2314,Z2314⟩,Z3319,Z4736⟩⟩,⟨⟨⟨Z354,Z5104,Z354,Z354⟩,⟨(R u96 Z1560 96),(R Z6212 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2743,(R (R Z7376 u37 37) u101 101),Z2743,Z2743⟩,Z3615⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5323,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1834,(R (R Z6601 u37 37) u101 101),Z1834,Z1834⟩,⟨Z2986,(R (R (R Z7708 u37 37) u89 89) u101 101),Z2986,Z2986⟩,Z3849⟩,⟨⟨(R u21 Z1050 21),Z5503,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z2170,(R (R Z6862 u37 37) u101 101),Z2170,Z2170⟩,Z3153,Z4255⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5863,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2363 48),(R Z7125 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3378,Z4808⟩⟩⟩,⟨⟨⟨⟨Z158,Z4938,Z158,Z158⟩,⟨(R u32 Z1425 32),(R (R Z5999 u37 37) u101 101),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z7194 u37 37) u74 74) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3433⟩,⟨⟨Z518,Z5183,Z518,Z518⟩,⟨(R u32 Z1628 32),(R Z6366 u82 82),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2817,(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),Z2817,Z2817⟩,Z3680⟩,⟨⟨Z739,Z5410,Z739,Z739⟩,⟨Z2022,Z6662,Z2022,Z2022⟩,⟨Z3031,Z7765,Z3031,Z3031⟩,Z3878⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5643,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2231,(R Z6941 u118 118),Z2231,Z2231⟩,Z3222,Z4423⟩⟩,⟨⟨⟨Z247,Z5053,Z247,Z247⟩,⟨(R u21 Z1474 21),(R (R Z6072 u37 37) u101 101),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z7262 u74 74),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z3464⟩,⟨⟨Z567,Z5217,Z567,Z567⟩,⟨(R u96 Z1653 96),(R Z6422 u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2865,(R (R (R Z7544 u37 37) u82 82) u101 101),Z2865,Z2865⟩,Z3761⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5436,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u112 Z2065 112),(R (R Z6740 u37 37) u101 101),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3078,(R (R Z7797 u37 37) u101 101),Z3078,Z3078⟩,Z4039⟩,⟨⟨(R u32 Z1210 32),Z5745,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2261 48),(R Z7004 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3262 u111 111),(R Z4583 u100 100)⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5071,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1531 32),(R Z6150 u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2678 u100 100) u115 115),(R Z7311 u82 82),(R (R Z2678 u100 100) u115 115),(R (R Z2678 u100 100) u115 115)⟩,Z3522⟩,⟨⟨Z621,Z5265,Z621,Z621⟩,⟨(R (R Z1759 u97 97) u100 100),Z6542,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨Z2959,(R (R (R (R Z7607 u37 37) u83 83) u101 101) u118 118),Z2959,Z2959⟩,Z3821⟩,⟨⟨Z993,Z5477,Z993,Z993⟩,⟨(R (R Z2134 u73 73) u97 97),Z6844,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3121,(R (R Z7813 u37 37) u101 101),Z3121,Z3121⟩,Z4139⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5794,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2340,(R (R (R Z7045 u37 37) u74 74) u101 101),Z2340,Z2340⟩,Z3323,Z4751⟩⟩,⟨⟨⟨Z377,Z5122,Z377,Z377⟩,⟨(R u32 Z1575 32),(R Z6224 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2750,(R (R Z7406 u82 82) u118 118),Z2750,Z2750⟩,Z3619⟩,⟨⟨Z676,Z5337,Z676,Z676⟩,⟨Z1924,(R (R Z6606 u37 37) u101 101),Z1924,Z1924⟩,⟨Z2991,(R (R Z7718 u89 89) u118 118),Z2991,Z2991⟩,Z3855⟩,⟨⟨(R u21 Z1057 21),Z5508,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6881,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3157,Z4299⟩,⟨⟨Z1374,Z5869,Z1374,Z1374⟩,⟨(R u48 Z2404 48),Z7136,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3388,(R Z4816 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4946,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1432 32),Z6008,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2484 112),(R (R (R Z7210 u74 74) u82 82) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3439⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5189,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1638 32),(R Z6378 u82 82),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2827,(R (R (R Z7531 u37 37) u82 82) u101 101),Z2827,Z2827⟩,Z3706⟩,⟨⟨Z749,Z5414,Z749,Z749⟩,⟨(R Z2028 u111 111),(R Z6678 u118 118),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z3046 u115 115),(R (R Z7772 u37 37) u101 101),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3883⟩,⟨⟨(R u21 Z1160 21),Z5681,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2238 u111 111),(R Z6952 u82 82),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3228,Z4447⟩⟩,⟨⟨⟨Z267,Z5059,Z267,Z267⟩,⟨(R u21 Z1483 21),(R Z6102 u74 74),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2647,(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),Z2647,Z2647⟩,Z3493⟩,⟨⟨Z581,Z5236,Z581,Z581⟩,⟨(R u96 Z1657 96),(R Z6446 u83 83),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2887 u118 118),(R Z7556 u82 82),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3765⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5440,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z2083,(R (R Z6771 u37 37) u101 101),Z2083,Z2083⟩,⟨Z3087,(R (R Z7801 u37 37) u101 101),Z3087,Z3087⟩,Z4063⟩,⟨⟨(R u32 Z1221 32),Z5750,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2280 112),(R (R Z7012 u37 37) u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3283 32) 48),Z4663⟩⟩,⟨⟨⟨Z336,Z5083,Z336,Z336⟩,⟨(R u96 Z1546 96),Z6166,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u49 Z2686 49),(R (R Z7362 u37 37) u101 101),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3553⟩,⟨⟨Z633,Z5286,Z633,Z633⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z6569 u37 37) u101 101),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7623 u83 83) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3828⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5484,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z2146,Z6853,Z2146,Z2146⟩,⟨Z3134,Z7837,Z3134,Z3134⟩,Z4167⟩,⟨⟨Z1315,Z5813,Z1315,Z1315⟩,⟨(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R Z7060 u37 37) u101 101),(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R (R Z2345 u101 101) u110 110) u111 111)⟩,Z3327,Z4773⟩⟩,⟨⟨⟨Z386,(R Z5138 u100 100),Z386,Z386⟩,⟨(R u32 Z1580 32),Z6272,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2757 u50 50),Z7447,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3639⟩,⟨⟨Z694,Z5368,Z694,Z694⟩,⟨Z1963,(R (R Z6614 u37 37) u101 101),Z1963,Z1963⟩,⟨Z2996,Z7737,Z2996,Z2996⟩,Z3860⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5540,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z2204,Z6900,Z2204,Z2204⟩,Z3166,Z4323⟩,⟨⟨Z1383,Z5883,Z1383,Z1383⟩,⟨(R u48 Z2408 48),(R (R Z7145 u37 37) u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3397,Z4904⟩⟩⟩,⟨⟨⟨⟨Z184,Z4959,Z184,Z184⟩,⟨(R u96 Z1446 96),Z6026,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3452⟩,⟨⟨Z545,Z5197,Z545,Z545⟩,⟨(R u96 Z1645 96),(R Z6386 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2834 u115 115),(R Z7536 u82 82),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3719⟩,⟨⟨(R Z774 u111 111),Z5423,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u48 Z2038 48),Z6698,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3052,Z7785,Z3052,Z3052⟩,Z3975⟩,⟨⟨Z1173,(R Z5712 u100 100),Z1173,Z1173⟩,⟨(R u48 Z2247 48),(R (R (R Z6984 u37 37) u89 89) u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3235,(R Z4475 u100 100)⟩⟩,⟨⟨⟨(R u66 Z286 66),(R Z5063 u100 100),(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6118 u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7271 u37 37) u74 74) u101 101),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3500⟩,⟨⟨Z591,Z5250,Z591,Z591⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6510 u89 89),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2921 113),(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3773⟩,⟨⟨Z941,Z5456,Z941,Z941⟩,⟨(R (R Z2108 u9 9) u57 57),Z6787,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3103,(R (R Z7805 u37 37) u101 101),Z3103,Z3103⟩,Z4107⟩,⟨⟨(R u96 Z1236 96),(R Z5779 u100 100),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2295,(R Z7017 u118 118),Z2295,Z2295⟩,(R u112 (R u96 Z3309 96) 112),Z4719⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5093,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1556 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R (R Z7372 u37 37) u101 101) u118 118),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3561⟩,⟨⟨Z647,Z5304,Z647,Z647⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),Z6574,(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115)⟩,⟨Z2979,(R Z7702 u89 89),Z2979,Z2979⟩,Z3832⟩,⟨⟨(R Z1041 u82 82),Z5492,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2159,(R (R (R Z6858 u37 37) u101 101) u118 118),Z2159,Z2159⟩,⟨Z3145,(R Z7847 u118 118),Z3145,Z3145⟩,Z4211⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5833,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2352 48),(R Z7097 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3337,Z4800⟩⟩,⟨⟨⟨Z405,Z5143,Z405,Z405⟩,⟨(R u96 Z1601 96),Z6290,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2795,(R (R Z7461 u37 37) u101 101),Z2795,Z2795⟩,Z3647⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z5372,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R (R (R Z1975 u101 101) u110 110) u118 118),(R (R Z6624 u37 37) u101 101),(R (R (R Z1975 u101 101) u110 110) u118 118),(R (R (R Z1975 u101 101) u110 110) u118 118)⟩,⟨Z3005,(R (R (R Z7743 u37 37) u101 101) u118 118),Z3005,Z3005⟩,Z3864⟩,⟨⟨Z1095,Z5557,Z1095,Z1095⟩,⟨Z2212,(R (R (R Z6909 u37 37) u74 74) u101 101),Z2212,Z2212⟩,Z3181,Z4359⟩,⟨⟨(R (R Z1407 u83 83) u89 89),Z5958,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2456 48),(R (R Z7149 u37 37) u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3417,Z4912⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22262 ok22262)
