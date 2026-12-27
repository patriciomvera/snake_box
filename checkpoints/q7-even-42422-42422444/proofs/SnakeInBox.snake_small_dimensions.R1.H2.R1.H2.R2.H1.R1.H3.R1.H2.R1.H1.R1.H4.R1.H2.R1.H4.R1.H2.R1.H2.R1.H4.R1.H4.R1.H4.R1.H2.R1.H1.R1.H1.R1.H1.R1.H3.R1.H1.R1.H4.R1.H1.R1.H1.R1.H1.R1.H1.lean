import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s35552 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3506557) (lf 1108000964973576228) (lf 1204363)) (node (lf 3288703017) (lf 9297870667660967264284) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300615) (lf 1157562552583929868) (lf 114912858300615) (lf 114912858300615)) (node (lf 1675407238955171892) (lf 9529769998) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1187857) (lf 756694358199435294) (lf 1107996566926999602) (lf 1187857)) (node (lf 8120639513) (lf 8043618172535514284062) (lf 8120639513) (lf 8120639513)) (node (lf 134154915848388) (lf 1318948) (lf 134154915848388) (lf 134154915848388)) (node (lf 68727732019293) (lf 108856349081620) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 50031738724379) (lf 918833290969448500) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 900815591039369262) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357895706) (lf 1157560358258262098) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293467) (lf 945838390623109142) (lf 3293467) (lf 3293467))) (node (node (lf 270365) (lf 981902377450422358) (lf 270365) (lf 270365)) (node (lf 12101460473106039095364) (lf 9372026955618059157562) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 132506789404841) (lf 909804095509250060) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375437) (lf 1062934181702942746) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13423018128) (lf 837759150552727568) (lf 134148203626534) (lf 13423018128)) (node (lf 32439284441139) (lf 6863008536317934354460) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 107762944606228) (lf 5436448785) (lf 5436448785)) (node (lf 1684415537855774774) (lf 9076689875064563744782) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7674638256168252850316) (lf 89620801847326) (lf 1126035154961088562) (lf 7674638256168252850316)) (node (lf 8254906427) (lf 7379481348182792060968) (lf 8254906427) (lf 8254906427)) (node (lf 103367511432038939215151126) (lf 107762944606258) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827243728991) (lf 135247849472020) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 120409073901723) (lf 1080963977066709046) (lf 120409073901723) (lf 120409073901723)) (node (lf 96718788214909369626001440) (lf 9371765743541136310324) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 17248993398) (lf 6241820701) (lf 6241820701)) (node (lf 3260711) (lf 945838390623223830) (lf 3260711) (lf 3260711))) (node (node (lf 161631833538599) (lf 139648916504696) (lf 161631833538599) (lf 161631833538599)) (node (lf 15638077641) (lf 1080976068808933452) (lf 15638077641) (lf 15638077641)) (node (lf 15906726091) (lf 8707809035685718540300) (lf 15906726091) (lf 15906726091)) (node (lf 3391835) (lf 127553684439066) (lf 3391835) (lf 3391835)))) (node (node (node (lf 95117487743115) (lf 878297595049787416) (lf 1126010965704917030) (lf 95117487743115)) (node (lf 134153036562613) (lf 9298077833243826683932) (lf 134153036562613) (lf 134153036562613)) (node (lf 50033618231379) (lf 882787998994300950) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950812216) (lf 82465922400276) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 47832447000599) (lf 1134999476013858856) (lf 9224281872839343685702) (lf 47832447000599)) (node (lf 4094124077) (lf 9372026945722454507560) (lf 4094124077) (lf 4094124077)) (node (lf 1108004270018969750) (lf 1044942874347372612) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1056881) (lf 1107994367903711252) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736280084) (lf 918844286085726280) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9445588753034933305504) (lf 9371873831031705026614) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 882782497342128140) (lf 761937) (lf 761937)) (node (lf 3375413) (lf 9224263832052555104278) (lf 3375413) (lf 3375413))) (node (node (lf 1417261) (lf 8043618164838932889616) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1080983765390327898) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 945833992576466958) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211625) (lf 108856349179940) (lf 3211625) (lf 3211625)))) (node (node (node (lf 43433863667727) (lf 756694358065217564) (lf 909834881834975282) (lf 43433863667727)) (node (lf 135802102669463) (lf 8043555122140730982430) (lf 135802102669463) (lf 135802102669463)) (node (lf 1744981) (lf 1157536165243994138) (lf 1744981) (lf 1744981)) (node (lf 13946306040904549089338) (lf 1044919782924828692) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 963870386017198226) (lf 810743601377476654) (lf 137452510462026) (lf 963870386017198226)) (node (lf 12684992669) (lf 8855419034664868462636) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 13288874054) (lf 14564368585) (lf 14564368585)) (node (lf 3375377) (lf 1099008059235991572) (lf 3375377) (lf 3375377))) (node (node (lf 52231030431767) (lf 1135019267223158860) (lf 52231030431767) (lf 52231030431767)) (node (lf 47834058006599) (lf 9298077849736501100602) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 76968364376076) (lf 1925283) (lf 1925283)) (node (lf 3211591) (lf 909811792090529818) (lf 3211591) (lf 3211591))) (node (node (lf 1433647) (lf 9372026936926361485336) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 141303619682337) (lf 130305886871693) (lf 130305886871693)) (node (lf 1153054011597390000) (lf 8559982882616152113166) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3277175) (lf 1107993268392067108) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 106663500726410) (lf 3441023) (lf 1099008059235991588) (lf 106663500726410)) (node (lf 7583703081) (lf 6641602571436743295004) (lf 7583703081) (lf 7583703081)) (node (lf 114363102478534) (lf 141296773939214) (lf 114363102478534) (lf 114363102478534)) (node (lf 138554908754100) (lf 1044913185855258638) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 82209907429036952849072140) (lf 819744752982736926) (lf 1098993765584617522) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 9371783745845017919518) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254343) (lf 135247849357345) (lf 65426915254343) (lf 65426915254343)) (node (lf 114852675792889672658419772) (lf 311316) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1270064576834289691) (lf 981883685752750132) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819292319) (lf 8855364992568851546158) (lf 12819292319) (lf 12819292319)) (node (lf 138003407790235) (lf 1157559260223012968) (lf 138003407790235) (lf 138003407790235)) (node (lf 3440925) (lf 1107967979624366102) (lf 3440925) (lf 3440925))) (node (node (lf 1319069) (lf 1144031964036055126) (lf 1319069) (lf 1319069)) (node (lf 119310502125765) (lf 8855355999663247949896) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957033582760) (lf 1107962482066341900) (lf 131957033582760) (lf 131957033582760)) (node (lf 3359055) (lf 7748515301152875118618) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10403029131) (lf 954852740864573456) (lf 945863679390810150) (lf 10403029131)) (node (lf 168229171806259) (lf 7527109337371195686940) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448525) (lf 141303082745876) (lf 14027448525) (lf 14027448525)) (node (lf 140204310323383) (lf 115458251046926) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 115459056910483) (lf 783718705078321192) (lf 9076689904751377694788) (lf 115459056910483)) (node (lf 8254873627) (lf 783718702192640040) (lf 8254873627) (lf 8254873627)) (node (lf 135804250415315) (lf 141300800766002) (lf 135804250415315) (lf 135804250415315)) (node (lf 115457138711704186634616894) (lf 945863679390810132) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8043618172539944263826) (lf 1144021519950659638) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1564833) (lf 9298113875234985246772) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 1157562559697469558) (lf 6376087639) (lf 6376087639)) (node (lf 3522857) (lf 1107967979624480790) (lf 3522857) (lf 3522857))) (node (node (lf 57727112241189) (lf 6862891436130552741904) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 9372081008709192351820) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 129751768203276) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440993) (lf 137449289236506) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112710479126669) (lf 878304192119652376) (lf 1126015363751493670) (lf 112710479126669)) (node (lf 134153036562613) (lf 8043744272225569259548) (lf 134153036562613) (lf 134153036562613)) (node (lf 185823505596499) (lf 10805755926) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827377979499) (lf 909809593067159572) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 87421443301523) (lf 819749701120606252) (lf 127556637229126) (lf 87421443301523)) (node (lf 4094074909) (lf 7822230229749414133804) (lf 4094074909) (lf 4094074909)) (node (lf 5973401673) (lf 13154656324) (lf 5973401673) (lf 5973401673)) (node (lf 3219847) (lf 1062960569982205972) (lf 3219847) (lf 3219847))) (node (node (lf 87971467575436) (lf 963880282359513160) (lf 87971467575436) (lf 87971467575436)) (node (lf 1728707) (lf 981884782378696758) (lf 1728707) (lf 1728707)) (node (lf 2105561) (lf 1062926485121302540) (lf 2105561) (lf 2105561)) (node (lf 3359035) (lf 9002956946363166375958) (lf 3359035) (lf 3359035))) (node (node (lf 3020201997) (lf 5829873772398985314328) (lf 3020201997) (lf 3020201997)) (node (lf 42336231399437) (lf 1144034160576233562) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399415980) (lf 1098956382188765198) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3285391) (lf 129749620244516) (lf 3285391) (lf 3285391)))) (node (node (node (lf 96217938927759) (lf 819744752848519196) (lf 1098986069003108402) (lf 96217938927759)) (node (lf 135252279746710) (lf 7895990176750040891422) (lf 135252279746710) (lf 135252279746710)) (node (lf 64327672045589) (lf 10805788698) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204713140411) (lf 2550431764) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10330428900450345598996) (lf 918829992434565166) (lf 137453047332946) (lf 10330428900450345598996)) (node (lf 1564735) (lf 6863008546213539004462) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 1157540566511796298) (lf 1794139) (lf 1794139)) (node (lf 3490065) (lf 1126034055449444372) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614550798350) (lf 963883580894396494) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179226167279687) (lf 9371873833230728282170) (lf 179226167279687) (lf 179226167279687)) (node (lf 16577798375) (lf 909804095509135372) (lf 16577798375) (lf 16577798375)) (node (lf 3375433) (lf 1125984577425539098) (lf 3375433) (lf 3375433))) (node (node (lf 3154436111) (lf 6346391615862070296604) (lf 3154436111) (lf 3154436111)) (node (lf 130305886822541) (lf 1157509776025010188) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846332147) (lf 78067876003854) (lf 16846332147) (lf 16846332147)) (node (lf 3449251) (lf 13288128548) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 303125) (lf 734170311808974864) (lf 16778215460) (lf 303125)) (node (lf 11879702673) (lf 9297933718055750565916) (lf 11879702673) (lf 11879702673)) (node (lf 113813011087502) (lf 1157562552718147598) (lf 113813011087502) (lf 113813011087502)) (node (lf 2023543) (lf 8560172033800502018062) (lf 2023543) (lf 2023543))) (node (node (lf 97316511015053) (lf 900827138461597726) (lf 1099005860212703282) (lf 97316511015053)) (node (lf 1531963) (lf 9298077834343338311710) (lf 1531963) (lf 1531963)) (node (lf 65427317907539) (lf 115459526115366) (lf 65427317907539) (lf 65427317907539)) (node (lf 139105067245805) (lf 107756703334420) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 102814874558611) (lf 1144013272338382900) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325151) (lf 8855401021365870575662) (lf 17114325151) (lf 17114325151)) (node (lf 137453651968154) (lf 17248911468) (lf 137453651968154) (lf 137453651968154)) (node (lf 3408159) (lf 891795194289373206) (lf 3408159) (lf 3408159))) (node (node (lf 3020234789) (lf 1144034163059310682) (lf 3020234789) (lf 3020234789)) (node (lf 128107668906183) (lf 9372026963314640552008) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925227) (lf 107761535320076) (lf 1925227) (lf 1925227)) (node (lf 3277139) (lf 7453376403172240179226) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13624369291) (lf 89619862323216) (lf 1107993268392067110) (lf 13624369291)) (node (lf 33538661834789) (lf 8855274910680699322396) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432137) (lf 141303619682324) (lf 14027432137) (lf 14027432137)) (node (lf 1144050111280365750) (lf 127552879132686) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3556974613) (lf 900812295390167080) (lf 9224317900536851087428) (lf 3556974613)) (node (lf 104466222637210) (lf 9371765736944066543656) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804250415255) (lf 134151224066098) (lf 135804250415255) (lf 135804250415255)) (node (lf 140754603163894) (lf 1107993268392067092) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 1286173) (lf 954865386523361338) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 8043618185729653817398) (lf 1548449) (lf 1548449)) (node (lf 6376054863) (lf 7305550241306580729868) (lf 6376054863) (lf 6376054863)) (node (lf 3309867) (lf 107762206408726) (lf 3309867) (lf 3309867))) (node (node (lf 15637815465) (lf 8043492064049366286352) (lf 15637815465) (lf 15637815465)) (node (lf 1486246157188972619) (lf 9372081009808703979598) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 13429788193594314408012) (lf 135249326424076) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3539297) (lf 111055640772644) (lf 3539297) (lf 3539297)))) (node (node (node (lf 918820095555379338) (lf 954852741401444376) (lf 15838576678) (lf 918820095555379338)) (node (lf 34638307680295) (lf 9298140883638609985564) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410819158163) (lf 1107967980363235350) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727732002875) (lf 1098960780235292692) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 118208171548823) (lf 927836092177694764) (lf 9224480031222948347974) (lf 118208171548823)) (node (lf 8389107741) (lf 9297996777246626889772) (lf 8389107741) (lf 8389107741)) (node (lf 8120901717) (lf 1107993268392067105) (lf 8120901717) (lf 8120901717)) (node (lf 3416479) (lf 1044950569250865172) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 1135017068199903304) (lf 1302559) (lf 1302559)) (node (lf 5704884293) (lf 9372026953419035902006) (lf 5704884293) (lf 5704884293)) (node (lf 140751985574048) (lf 1125976880844013580) (lf 140751985574048) (lf 140751985574048)) (node (lf 3375425) (lf 9076861016248450646038) (lf 3375425) (lf 3375425))) (node (node (lf 59926403915789) (lf 6862900447727854010392) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 9372081028500401651824) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1974385) (lf 675618012786769934) (lf 1974385) (lf 1974385)) (node (lf 3457393) (lf 137447141163044) (lf 3457393) (lf 3457393)))) (node (node (node (lf 113810124955787) (lf 918823944650850332) (lf 945864778902454322) (lf 113810124955787)) (node (lf 3825655861) (lf 8043591150937750011934) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 17247289380) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372081034555501134042) (lf 115454224138260) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 10330573028833030774804) (lf 981880387217866798) (lf 134155988795496) (lf 10330573028833030774804)) (node (lf 8523341883) (lf 9297978763947629002798) (lf 8523341883) (lf 8523341883)) (node (lf 52232909905995) (lf 13557309514) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293463) (lf 7231817313704694988822) (lf 3293463) (lf 3293463))) (node (node (lf 105014032031887) (lf 1135020366734786638) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023060679) (lf 9298122885732774887482) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1098955282677268492) (lf 1908841) (lf 1908841)) (node (lf 3490121) (lf 1044919782924927002) (lf 3490121) (lf 3490121))) (node (node (lf 104465417232526) (lf 7379409283991684235292) (lf 104465417232526) (lf 104465417232526)) (node (lf 1062962225558880396) (lf 882794047046451212) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846315731) (lf 1044913185855143950) (lf 16846315731) (lf 16846315731)) (node (lf 3187075) (lf 1044946171204288548) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 13490135185) (lf 774708755769425936) (lf 108856349179942) (lf 13490135185)) (node (lf 16174686381) (lf 8043564128240474112028) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 17247272980) (lf 7583965263) (lf 7583965263)) (node (lf 69826975031351) (lf 7748524301755060109326) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11879456909) (lf 954870333990141982) (lf 16375513138) (lf 11879456909)) (node (lf 67624059232283) (lf 9298140884738121613342) (lf 67624059232283) (lf 67624059232283)) (node (lf 65427317907527) (lf 2105382) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153060609606975676) (lf 127550328553492) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 120409073885339) (lf 927841589735833654) (lf 120409073885339) (lf 120409073885339)) (node (lf 499769) (lf 9372026949020989390894) (lf 499769) (lf 499769)) (node (lf 8389369947) (lf 1126029660020228204) (lf 8389369947) (lf 8389369947)) (node (lf 3522847) (lf 1107967979624382486) (lf 3522847) (lf 3522847))) (node (node (lf 30239724216359) (lf 1144046257687216240) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399365) (lf 8855401037858544992332) (lf 14027399365) (lf 14027399365)) (node (lf 8255266891) (lf 8707754992490189996044) (lf 8255266891) (lf 8255266891)) (node (lf 3424597) (lf 9224263834251578359834) (lf 3424597) (lf 3424597)))) (node (node (node (lf 24740957921293) (lf 756694357796782104) (lf 1107994367903711270) (lf 24740957921293)) (node (lf 64324987412501) (lf 8043681221830785957916) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027399313) (lf 82465922490390) (lf 14027399313) (lf 14027399313)) (node (lf 9372058511608756486326) (lf 134149948997646) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5704687637) (lf 963862690173468712) (lf 135253084520516) (lf 5704687637)) (node (lf 137451571470490) (lf 9371846801737359360040) (lf 137451571470490) (lf 137451571470490)) (node (lf 135804116066455) (lf 137449758998578) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105473) (lf 1044943972181000212) (lf 2105473) (lf 2105473))) (node (node (lf 33537051025421) (lf 1080966176089964602) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105529) (lf 8855337975369133785142) (lf 2105529) (lf 2105529)) (node (lf 6375989279) (lf 693631310173995020) (lf 6375989279) (lf 6375989279)) (node (lf 3227955) (lf 7748524306153106620438) (lf 3227955) (lf 3227955))) (node (node (lf 7181033517) (lf 6715398548333900709904) (lf 7181033517) (lf 7181033517)) (node (lf 8634058124478226456770) (lf 9298140915524447191126) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132507057873101) (lf 78068681179150) (lf 132507057873101) (lf 132507057873101)) (node (lf 3260771) (lf 134148203528228) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1171471) (lf 1134996726496591896) (lf 16778215462) (lf 1171471)) (node (lf 65425170161703) (lf 6862945487022662680606) (lf 65425170161703) (lf 65425170161703)) (node (lf 8043744303020015894674) (lf 88521021210650) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69827243499579) (lf 84665750994964) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 118209782145171) (lf 1080958479508570156) (lf 129755928952906) (lf 118209782145171)) (node (lf 16980091067) (lf 918828890037256236) (lf 16980091067) (lf 16980091067)) (node (lf 8120901657) (lf 1157540566243360838) (lf 8120901657) (lf 8120901657)) (node (lf 3547567) (lf 1062977062656868372) (lf 3547567) (lf 3547567))) (node (node (lf 34636696870927) (lf 963882481382768716) (lf 34636696870927) (lf 34636696870927)) (node (lf 112163609419970) (lf 8043681238323460374586) (lf 112163609419970) (lf 112163609419970)) (node (lf 1892547) (lf 693631311784656908) (lf 1892547) (lf 1892547)) (node (lf 3506497) (lf 9076897045045469675542) (lf 3506497) (lf 3506497))) (node (node (lf 129754184654988) (lf 7896017195049270280216) (lf 129754184654988) (lf 129754184654988)) (node (lf 130306155323595) (lf 141300800765985) (lf 130306155323595) (lf 130306155323595)) (node (lf 111225898279994892218925104) (lf 82472901722126) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3178869) (lf 1044942872669356068) (lf 3178869) (lf 3178869)))) (node (node (node (lf 927828394321764490) (lf 1080953531236483100) (lf 1107994367903711282) (lf 927828394321764490)) (node (lf 3825639449) (lf 7527109338470707314718) (lf 3825639449) (lf 3825639449)) (node (lf 1098997070630109380) (lf 107762944606244) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9298289549712696230074) (lf 135247849357332) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 972878685320454294) (lf 1144009973803499566) (lf 137455463252086) (lf 972878685320454294)) (node (lf 4228243487) (lf 9297996778346138517550) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694859) (lf 1157552661676752978) (lf 67626072694859) (lf 67626072694859)) (node (lf 3473689) (lf 82466727821334) (lf 3473689) (lf 3473689))) (node (node (lf 855771900802187406) (lf 1080980469741125716) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1035945575865442498) (lf 9298140900131284402234) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500509225) (lf 882782497342275596) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244363) (lf 882790193923768346) (lf 3244363) (lf 3244363))) (node (node (lf 3288719405) (lf 7895918118056491204636) (lf 3288719405) (lf 3288719405)) (node (lf 52232104534087) (lf 10805673996) (lf 52232104534087) (lf 52232104534087)) (node (lf 66528305913909) (lf 1107963581577854990) (lf 66528305913909) (lf 66528305913909)) (node (lf 3375485) (lf 1126010965704917028) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 1335435) (lf 3539325) (lf 15570108452) (lf 1335435)) (node (lf 3288702993) (lf 9371657643955939688476) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300559) (lf 141296773791758) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664576213) (lf 1098956382188912654) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 26939175854093) (lf 774708756708950046) (lf 1126010965704917042) (lf 26939175854093)) (node (lf 12416639157) (lf 8855274911780210950174) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 1056804) (lf 1761367) (lf 1761367)) (node (lf 68727732019261) (lf 111055640772628) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 50031738740763) (lf 927840490224205876) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 9298077843139431333934) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 1126015366369067090) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326235) (lf 1044917583901655062) (lf 3326235) (lf 3326235))) (node (node (lf 270361) (lf 1080981569252753494) (lf 270361) (lf 270361)) (node (lf 12101532535098593321030) (lf 1135009369001230394) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 128108608430249) (lf 1044912086343630860) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391821) (lf 10335174682) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13423149200) (lf 900809545336029200) (lf 135247849472038) (lf 13423149200)) (node (lf 1378133375436881971) (lf 8043600157037493141532) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965257) (lf 115454224113684) (lf 7583965257) (lf 7583965257)) (node (lf 140204310421719) (lf 7748542316153569624078) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10403111059) (lf 1134996726899245086) (lf 7453376426261984362564) (lf 10403111059)) (node (lf 3959840795) (lf 7600842277067709333544) (lf 3959840795) (lf 3959840795)) (node (lf 103367511405016791359471638) (lf 141300398063666) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69827243728959) (lf 137447141163028) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 120409073868947) (lf 100066497855542) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564861) (lf 7822257255745224917044) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 16778535034) (lf 8389369933) (lf 8389369933)) (node (lf 3309863) (lf 1044917583901769750) (lf 3309863) (lf 3309863))) (node (node (lf 1384489) (lf 1144052854756982908) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 9372026965513663807564) (lf 15638143177) (lf 15638143177)) (node (lf 16846250187) (lf 115458116829196) (lf 16846250187) (lf 16846250187)) (node (lf 3318163) (lf 9224434971037418749978) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112709673787531) (lf 810737553325326360) (lf 14093533222) (lf 112709673787531)) (node (lf 134153036562613) (lf 9371864809538799108124) (lf 134153036562613) (lf 134153036562613)) (node (lf 1522266157846528083) (lf 1157532866440626198) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 113643749955258445145505848) (lf 82466727706644) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47832447049751) (lf 1144006675268616232) (lf 8707809067571555745862) (lf 47832447049751)) (node (lf 4094124061) (lf 9372080988917983051816) (lf 4094124061) (lf 4094124061)) (node (lf 1108003719927611542) (lf 1157552660737228868) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105599) (lf 1126008766681628692) (lf 2105599) (lf 2105599))) (node (node (lf 85837127663781805736280076) (lf 918844288233209928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 9371900852629469298742) (lf 1614019) (lf 1614019)) (node (lf 1056849) (lf 909804095509004300) (lf 1056849) (lf 1056849)) (node (lf 3359031) (lf 111060741341206) (lf 3359031) (lf 3359031))) (node (node (lf 3288703013) (lf 9371864802941729341456) (lf 3288703013) (lf 3288703013)) (node (lf 59928820162635) (lf 9298239996915272777818) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057627309) (lf 1044913185855012878) (lf 132507057627309) (lf 132507057627309)) (node (lf 3309929) (lf 111055640870948) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1216014783430656015) (lf 774708756574732316) (lf 945863679390810162) (lf 1216014783430656015)) (node (lf 104465954168982) (lf 6715398556030482104350) (lf 104465954168982) (lf 104465954168982)) (node (lf 64327135158341) (lf 1157552657918656538) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204713140467) (lf 10334978068) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 963870386419859607) (lf 819750800632234030) (lf 9224480033421971603530) (lf 963870386419859607)) (node (lf 16980091053) (lf 9298140892434703007788) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 17248600134) (lf 14564368537) (lf 14564368537)) (node (lf 3408145) (lf 16375513108) (lf 3408145) (lf 3408145))) (node (node (lf 86440483642843358226989070) (lf 1144026466477916236) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1468220762757857351) (lf 9371864826031473524794) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1990819) (lf 76969169682444) (lf 1990819) (lf 1990819)) (node (lf 3227975) (lf 1062934181702828058) (lf 3227975) (lf 3227975))) (node (node (lf 3288719399) (lf 1143997876692516888) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323589) (lf 137449759055994) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153054011328954544) (lf 84671925010446) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3375481) (lf 1126007667169984548) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 172045) (lf 3473791) (lf 1126029657402867748) (lf 172045)) (node (lf 7583703057) (lf 6862963500321660567580) (lf 7583703057) (lf 7583703057)) (node (lf 936862535504150670) (lf 1157554856136638478) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 134706416484532) (lf 1062927584633176078) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 10035389090458612408334) (lf 837759151492251678) (lf 1108000964973576242) (lf 10035389090458612408334)) (node (lf 12416622745) (lf 8043681222930297585694) (lf 12416622745) (lf 12416622745)) (node (lf 48934106488855) (lf 10804936742) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852675792889672658288700) (lf 134148203528212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87421711769747) (lf 1080962877555081268) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325175) (lf 927837188803641390) (lf 17114325175) (lf 17114325175)) (node (lf 137453652033738) (lf 1157560359734657128) (lf 137453652033738) (lf 137453652033738)) (node (lf 3473693) (lf 1125982378402283542) (lf 3473693) (lf 3473693))) (node (node (lf 1319065) (lf 1080983768276009050) (lf 1319065) (lf 1319065)) (node (lf 128106595147973) (lf 9298077857433082495048) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110232232) (lf 1125976880844259340) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3457359) (lf 107762474844186) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13624254603) (lf 963859940119330832) (lf 1044942872669356070) (lf 13624254603)) (node (lf 1482805) (lf 7822257242551085383708) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 1318932) (lf 14027448521) (lf 14027448521)) (node (lf 140204310192311) (lf 9002956941965119864846) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1946361877) (lf 810740302842593320) (lf 8707773037675025088580) (lf 1946361877)) (node (lf 94905178124558541550665754) (lf 7379517376979811090472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748119) (lf 141302814277682) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093889002893577273406) (lf 1044942872669356052) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 8043618172539944263818) (lf 900822190994817082) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2105535) (lf 8855419039062914973748) (lf 2105535) (lf 2105535)) (node (lf 6376087631) (lf 639588114242846732) (lf 6376087631) (lf 6376087631)) (node (lf 3195179) (lf 7305793441184017317910) (lf 3195179) (lf 3195179))) (node (node (lf 57727649128487) (lf 8043483056850111528976) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979623499) (lf 9298140911126400680014) (lf 58829979623499) (lf 58829979623499)) (node (lf 68727060930605) (lf 9003074034455920082956) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473761) (lf 3355754532) (lf 3473761) (lf 3473761)))) (node (node (node (lf 112711552868493) (lf 900809545872900120) (lf 15570108454) (lf 112711552868493)) (node (lf 1499191) (lf 8855401011470265925660) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 17248206870) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827377979483) (lf 945838390622994452) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 100615582834835) (lf 837764099630121004) (lf 129755660517446) (lf 100615582834835)) (node (lf 8389107765) (lf 9371765739143089799212) (lf 8389107765) (lf 8389107765)) (node (lf 8120901719) (lf 17248583748) (lf 8120901719) (lf 8120901719)) (node (lf 3252619) (lf 13556596756) (lf 3252619) (lf 3252619))) (node (node (lf 103364831715482) (lf 981894680869027912) (lf 103364831715482) (lf 103364831715482)) (node (lf 1613893) (lf 9298140897932261146678) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 9395404812) (lf 1777825) (lf 1777825)) (node (lf 3391803) (lf 9076743922658138800150) (lf 3391803) (lf 3391803))) (node (node (lf 7315234853) (lf 6862891440528599253016) (lf 7315234853) (lf 7315234853)) (node (lf 59928551710733) (lf 9372081016405773746266) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080994218401956012) (lf 1125977980355641358) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3375473) (lf 409636) (lf 3375473) (lf 3375473)))) (node (node (node (lf 113810124972175) (lf 837759151358033948) (lf 1107993268392067122) (lf 113810124972175)) (node (lf 1107989974287310998) (lf 8043564129339985739806) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327135043605) (lf 17248239642) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067032763) (lf 3355738132) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10330573015638421454868) (lf 927837191689322542) (lf 9076897078030818508882) (lf 10330573015638421454868)) (node (lf 4228341815) (lf 7600878309163263246382) (lf 4228341815) (lf 4228341815)) (node (lf 51133398278171) (lf 1044946175029739594) (lf 51133398278171) (lf 51133398278171)) (node (lf 3522833) (lf 1126035154961088532) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614550765582) (lf 981897979403911246) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 179226167328839) (lf 8855392020763685584954) (lf 179226167328839) (lf 179226167328839)) (node (lf 15638257863) (lf 945832893064970252) (lf 15638257863) (lf 15638257863)) (node (lf 3408201) (lf 84665751093274) (lf 3408201) (lf 3408201))) (node (node (lf 104465417232526) (lf 6641539521041959993372) (lf 104465417232526) (lf 104465417232526)) (node (lf 1062963875027697860) (lf 88520081571852) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16443662547) (lf 78068681310222) (lf 16443662547) (lf 16443662547)) (node (lf 3473785) (lf 1098987168514752548) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 565269) (lf 734172510832263184) (lf 1126034055449444388) (lf 565269)) (node (lf 16174686383) (lf 9371720694350722990108) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 141297310679060) (lf 1712209) (lf 1712209)) (node (lf 69827109511255) (lf 8707745986390446866446) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114908697059469) (lf 918823944785068062) (lf 1108013059601662002) (lf 114908697059469)) (node (lf 4094124083) (lf 8043735266125826129950) (lf 4094124083) (lf 4094124083)) (node (lf 65426781003847) (lf 141302814277670) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067245757) (lf 108856349179924) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 120407060603027) (lf 837769597188259894) (lf 120407060603027) (lf 120407060603027)) (node (lf 9371806279240076607646) (lf 963865985822670894) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1126020317460381850) (lf 1157559260491448428) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440927) (lf 909809593067290646) (lf 3440927) (lf 3440927))) (node (node (lf 3557105701) (lf 131952335061104) (lf 3557105701) (lf 3557105701)) (node (lf 14564270279) (lf 9372081006510169096264) (lf 14564270279) (lf 14564270279)) (node (lf 8255283307) (lf 9076680866765797359628) (lf 8255283307) (lf 8255283307)) (node (lf 3293523) (lf 7748524308352129875994) (lf 3293523) (lf 3293523)))) (node (node (node (lf 909811796654784651) (lf 1144003925214478352) (lf 1126007667169984550) (lf 909811796654784651)) (node (lf 64325524299827) (lf 837755300651417628) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948557) (lf 137449758998548) (lf 16174948557) (lf 16174948557)) (node (lf 1144050111280234678) (lf 9003056021156922195982) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 5704458261) (lf 918826693899681832) (lf 127556503011396) (lf 5704458261)) (node (lf 137451705696443) (lf 8043618178033072422952) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804116164807) (lf 141303619682354) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153061709118619838) (lf 1126007667169984532) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 15944730714125) (lf 963872585778118714) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105533) (lf 837769594302578742) (lf 2105533) (lf 2105533)) (node (lf 8523604055) (lf 8707502790911056789516) (lf 8523604055) (lf 8523604055)) (node (lf 3326251) (lf 9002893895968383074326) (lf 3326251) (lf 3326251))) (node (node (lf 15637881001) (lf 6862963493724590800912) (lf 15637881001) (lf 15637881001)) (node (lf 120410416455883) (lf 9372026969911710318676) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788193594314407980) (lf 675618010907705358) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162467) (lf 115454224154660) (lf 3162467) (lf 3162467)))) (node (node (node (lf 918828891648401546) (lf 963859940656201752) (lf 1108015258624950310) (lf 918828891648401546)) (node (lf 30239992635415) (lf 9371927859933582409756) (lf 30239992635415) (lf 30239992635415)) (node (lf 133605361377491) (lf 1157560354231730198) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727731871803) (lf 1107967979624251412) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 118209782161559) (lf 954857689941966892) (lf 115462277578826) (lf 118209782161559)) (node (lf 12685107381) (lf 7600977387255553949740) (lf 12685107381) (lf 12685107381)) (node (lf 5973385241) (lf 1157560357318737988) (lf 5973385241) (lf 5973385241)) (node (lf 3449251) (lf 1062964968028782612) (lf 3449251) (lf 3449251))) (node (node (lf 17044242358287) (lf 1144024267454660680) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459212463857270853) (lf 1135007169977974838) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2900074) (lf 8707538819708075819020) (lf 2900074) (lf 2900074)) (node (lf 3408193) (lf 134150485868566) (lf 3408193) (lf 3408193))) (node (node (lf 130304007577741) (lf 8043492068447412797464) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947084) (lf 1144052852273938552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722695729) (lf 7231799294908138962958) (lf 62129722695729) (lf 62129722695729)) (node (lf 3482023) (lf 891820483057057828) (lf 3482023) (lf 3482023)))) (node (node (node (lf 113811198697611) (lf 927831143905607708) (lf 1044943972181000242) (lf 113811198697611)) (node (lf 3825655833) (lf 6863008537417445982238) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771155) (lf 3355738145) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372081034555501134010) (lf 129749620129812) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12416393367) (lf 1080959579020197934) (lf 135255500439656) (lf 12416393367)) (node (lf 4228309039) (lf 7600896323561772761134) (lf 4228309039) (lf 4228309039)) (node (lf 52232909905947) (lf 17248632906) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375385) (lf 84672461881366) (lf 3375385) (lf 3375385))) (node (node (lf 105014031999119) (lf 1144027565989544014) (lf 105014031999119) (lf 105014031999119)) (node (lf 963883583378350274) (lf 9371909862027747311674) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 66528037642313) (lf 1107962482066227212) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539273) (lf 10335076378) (lf 3539273) (lf 3539273))) (node (node (lf 104465417232526) (lf 7526983236581629083676) (lf 104465417232526) (lf 104465417232526)) (node (lf 1062963875027648652) (lf 1157532865769537548) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007157) (lf 1062927584633061390) (lf 2007157) (lf 2007157)) (node (lf 3219847) (lf 1062960569982205988) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 13490266257) (lf 783715955024183312) (lf 111055640870950) (lf 13490266257)) (node (lf 11879653521) (lf 6862999529118679597084) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 10804936724) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537923154006) (lf 8560181040999756775438) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14026940557) (lf 963859941058854942) (lf 16509747250) (lf 14026940557)) (node (lf 4228341811) (lf 9371927861033094037534) (lf 4228341811) (lf 4228341811)) (node (lf 65427317907479) (lf 141303619682342) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153060609606910140) (lf 129749620244500) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 120407194820755) (lf 954863187500105782) (lf 120407194820755) (lf 120407194820755)) (node (lf 499761) (lf 1144009971320422446) (lf 499761) (lf 499761)) (node (lf 6241869853) (lf 1157562559026380908) (lf 6241869853) (lf 6241869853)) (node (lf 3178789) (lf 882787994900512790) (lf 3178789) (lf 3178789))) (node (node (lf 1324087980348211239) (lf 1144046259834699888) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107668906181) (lf 8855419052257054507084) (lf 128107668906181) (lf 128107668906181)) (node (lf 1007723) (lf 8707773006888699510796) (lf 1007723) (lf 1007723)) (node (lf 3359063) (lf 111061009776666) (lf 3359063) (lf 3359063)))) (node (node (node (lf 42333143965709) (lf 774708756306296856) (lf 945866977925742630) (lf 42333143965709)) (node (lf 64324987297813) (lf 7822338307344378200092) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 82472029437974) (lf 16174948497) (lf 16174948497)) (node (lf 66528440393833) (lf 135249460641806) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237015) (lf 981877088682983464) (lf 9224480030123436720196) (lf 1237015)) (node (lf 137451705688218) (lf 9371864816135868874792) (lf 137451705688218) (lf 137451705688218)) (node (lf 1108004270019068102) (lf 141304022384690) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1056895) (lf 1062958370958917652) (lf 1056895) (lf 1056895))) (node (node (lf 51129237069837) (lf 102265521111098) (lf 51129237069837) (lf 51129237069837)) (node (lf 1450145) (lf 900819989085880374) (lf 1450145) (lf 1450145)) (node (lf 8523603999) (lf 76968230027276) (lf 8523603999) (lf 8523603999)) (node (lf 3277107) (lf 108861718052886) (lf 3277107) (lf 3277107))) (node (node (lf 163834346455084) (lf 7895990169053459496976) (lf 163834346455084) (lf 163834346455084)) (node (lf 8634004080183119200394) (lf 9371927891819419615318) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057873069) (lf 882783596853755918) (lf 132507057873069) (lf 132507057873069)) (node (lf 3309923) (lf 135247849373732) (lf 3309923) (lf 3309923)))) (node (node (node (lf 25840603766799) (lf 1144003925751349272) (lf 1108019656671526950) (lf 25840603766799)) (node (lf 65424633159703) (lf 8043537107742221467678) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 141297579343898) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 67627146502203) (lf 891797393312530452) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 118209782210711) (lf 94568939716652) (lf 9224434997425697816650) (lf 118209782210711)) (node (lf 12685058221) (lf 9298077842039919706156) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 1157552660871446598) (lf 14564384981) (lf 14564384981)) (node (lf 3383707) (lf 15570108436) (lf 3383707) (lf 3383707))) (node (node (lf 52228882915343) (lf 981896879892283468) (lf 52228882915343) (lf 52228882915343)) (node (lf 116561655931074) (lf 8043699252721969889338) (lf 116561655931074) (lf 116561655931074)) (node (lf 1892515) (lf 8707556834106585333772) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 9224480004834669281302) (lf 3522881) (lf 3522881))) (node (node (lf 1062952877965025420) (lf 9371765728147973521432) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912724082829) (lf 141302814277665) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057856721) (lf 9076473702282449567758) (lf 132507057856721) (lf 132507057856721)) (node (lf 3277173) (lf 1062957271447273508) (lf 3277173) (lf 3277173)))) (node (node (node (lf 927837190414786698) (lf 89620667629596) (lf 1126008766681628722) (lf 927837190414786698)) (node (lf 8120639541) (lf 7600896314765679738910) (lf 8120639541) (lf 8120639541)) (node (lf 118761551708356) (lf 141302814277668) (lf 118761551708356) (lf 118761551708356)) (node (lf 9372076526007534436538) (lf 137447141048340) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1269787) (lf 819754099167117364) (lf 9224480056511715786868) (lf 1269787)) (node (lf 8523341871) (lf 9371783754641110941742) (lf 8523341871) (lf 8523341871)) (node (lf 50033349713947) (lf 1157554860700041298) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490073) (lf 882787994900398102) (lf 3490073) (lf 3490073))) (node (node (lf 855771900802154638) (lf 116559172272212) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1646665) (lf 9371927876426256826426) (lf 1646665) (lf 1646665)) (node (lf 1621361844068098088) (lf 1062926485121449996) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3260747) (lf 891797393312727066) (lf 3260747) (lf 3260747))) (node (node (lf 3288719401) (lf 8043492070646436053020) (lf 3288719401) (lf 3288719401)) (node (lf 43435743043599) (lf 17248124940) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727329169461) (lf 1125977980355772430) (lf 68727329169461) (lf 68727329169461)) (node (lf 3391869) (lf 1062964968028782628) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 1335443) (lf 3359103) (lf 1108013059601661988) (lf 1335443)) (node (lf 7583703085) (lf 6862945485923151052828) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 1157509776159227918) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664330421) (lf 1107963581577871374) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361898509) (lf 783715955963707422) (lf 1062964968028782642) (lf 44531361898509)) (node (lf 12416639145) (lf 837756400163045406) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587207) (lf 2105380) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329366109) (lf 115454224154644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1270064574955225115) (lf 954862087988478004) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 17114325179) (lf 9371864819434403758126) (lf 17114325179) (lf 17114325179)) (node (lf 120410684874907) (lf 1157554862176436328) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 10066624534) (lf 3375389) (lf 3375389))) (node (node (lf 270353) (lf 117658683899990) (lf 270353) (lf 270353)) (node (lf 12101532535098593321028) (lf 1144016568390189114) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 132506789159081) (lf 1062926485121548300) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457357) (lf 1098962979258777626) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13423149208) (lf 918823943845543952) (lf 137447141163046) (lf 13423149208)) (node (lf 168228903354419) (lf 9371765730346996776988) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436416017) (lf 141301337702420) (lf 5436416017) (lf 5436416017)) (node (lf 135805995245751) (lf 8707773007988211138574) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14161207443) (lf 1144003926154002462) (lf 7748524331441874059332) (lf 14161207443)) (node (lf 8254873651) (lf 7895990182247599030312) (lf 8254873651) (lf 8254873651)) (node (lf 103367511432038939215052822) (lf 108862456250418) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14093889002893577470046) (lf 891820483057057812) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 6862900449933387776138) (lf 1135007172595253302) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564857) (lf 8043618184630142189620) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 17249026170) (lf 6241755165) (lf 6241755165)) (node (lf 3326247) (lf 10066739222) (lf 3326247) (lf 3326247))) (node (node (lf 26940786663461) (lf 1144052856904466556) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769540) (lf 1135019264605880396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 137454793089226) (lf 127552744914956) (lf 137454793089226) (lf 137454793089226)) (node (lf 3375457) (lf 134150754304026) (lf 3375457) (lf 3375457)))) (node (node (node (lf 112710479093899) (lf 819744752580083736) (lf 1098993765584617510) (lf 112710479093899)) (node (lf 16376070325) (lf 8043735265026314502172) (lf 16376070325) (lf 16376070325)) (node (lf 185823237144659) (lf 1157540563022135318) (lf 185823237144659) (lf 185823237144659)) (node (lf 113643749955257345633878072) (lf 882787994900283412) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1252030385236410391) (lf 783720904101576748) (lf 9076743949046417866822) (lf 1252030385236410391)) (node (lf 8389107771) (lf 7527055302971760164908) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 1157554859760517188) (lf 1777753) (lf 1777753)) (node (lf 2105597) (lf 945866977925742612) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736230924) (lf 927851485340483656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 9371909859828724056118) (lf 1630403) (lf 1630403)) (node (lf 106390194915959185433296928) (lf 945832893064839180) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424567) (lf 9076707893861119770646) (lf 3424567) (lf 3424567))) (node (node (lf 7315267629) (lf 9372026932528314974224) (lf 7315267629) (lf 7315267629)) (node (lf 51132458688581) (lf 9372026973210245202010) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104127393965) (lf 1062927584632930318) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178861) (lf 115454224252964) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1216014783430770703) (lf 783715955829489692) (lf 1044942872669356082) (lf 1216014783430770703)) (node (lf 135252682408119) (lf 6862972508620426952734) (lf 135252682408119) (lf 135252682408119)) (node (lf 46734814781461) (lf 1157554856941944858) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204713140459) (lf 1098962979258581012) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 963870386419851410) (lf 837765199141748782) (lf 127557442535506) (lf 963870386419851410)) (node (lf 16980091037) (lf 9372026947921477763116) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 1126008769299300422) (lf 14564270233) (lf 14564270233)) (node (lf 3440913) (lf 16509747220) (lf 3440913) (lf 3440913))) (node (node (lf 86441664234464075638292494) (lf 1144026468625399884) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1468220762757857351) (lf 8043708259921224646714) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1597603) (lf 882782497342259212) (lf 1597603) (lf 1597603)) (node (lf 3293511) (lf 10335059994) (lf 3293511) (lf 3293511))) (node (node (lf 3288719375) (lf 9372080980121890029592) (lf 3288719375) (lf 3288719375)) (node (lf 114912724033677) (lf 141296639574028) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445818463007429755056) (lf 9076491716680959082510) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3408249) (lf 945864778902454308) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 303117) (lf 3506559) (lf 16375513124) (lf 303117)) (node (lf 11879702701) (lf 7527046286976412385308) (lf 11879702701) (lf 11879702701)) (node (lf 114363102478478) (lf 10805690382) (lf 114363102478478) (lf 114363102478478)) (node (lf 1135041812513849524) (lf 9529868302) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10035389090458612408332) (lf 878304192522305566) (lf 1126015363751493682) (lf 10035389090458612408332)) (node (lf 12416524441) (lf 8043699237328807100446) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254295) (lf 17247387686) (lf 65426915254295) (lf 65426915254295)) (node (lf 114852675792889672121417788) (lf 135247849373716) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 102815008792731) (lf 98966986227764) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 9298086850338686091310) (lf 12819226783) (lf 12819226783)) (node (lf 120410617757850) (lf 1126027460996972648) (lf 120410617757850) (lf 120410617757850)) (node (lf 3490077) (lf 82466727837718) (lf 3490077) (lf 3490077))) (node (node (lf 1319057) (lf 119857707155546) (lf 1319057) (lf 1319057)) (node (lf 13490512069) (lf 9371864833728054919240) (lf 13490512069) (lf 13490512069)) (node (lf 128108541313192) (lf 7453367388276404027404) (lf 128108541313192) (lf 128108541313192)) (node (lf 3195219) (lf 9076680874462378754074) (lf 3195219) (lf 3195219)))) (node (node (node (lf 10403045515) (lf 981874338628845584) (lf 13153894438) (lf 10403045515)) (node (lf 31339638579237) (lf 7896044218846057807900) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948559) (lf 2105364) (lf 16174948559) (lf 16174948559)) (node (lf 135805189939383) (lf 9224317870850037137422) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 29139004497941) (lf 819747502097350696) (lf 115461874925636) (lf 29139004497941)) (node (lf 138001394393243) (lf 8855256902879259574312) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804250415303) (lf 141303082745906) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093889002893308837950) (lf 13153894420) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 8043618171440365453450) (lf 918836589504331834) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548473) (lf 9372026952319524274228) (lf 1548473) (lf 1548473)) (node (lf 8523604059) (lf 639588115316588556) (lf 8523604059) (lf 8523604059)) (node (lf 3244331) (lf 7748515298953851863062) (lf 3244331) (lf 3244331))) (node (node (lf 10920940896786848227366) (lf 9371648630159615164432) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1486246156383649867) (lf 9371927887421373104206) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 62129722466349) (lf 9076861010750892507148) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490145) (lf 107756703236132) (lf 3490145) (lf 3490145)))) (node (node (node (lf 112711552966797) (lf 918823944382414872) (lf 1108013059601661990) (lf 112711552966797)) (node (lf 31339772796967) (lf 8855419025868775440412) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211795902611) (lf 1157559254720086038) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827377979451) (lf 1044917583901540372) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118207768879251) (lf 900814494413422636) (lf 135253218738246) (lf 118207768879251)) (node (lf 4094009373) (lf 7527109346167288709164) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 1098986069003108385) (lf 5973401625) (lf 5973401625)) (node (lf 3285391) (lf 1098989367538040852) (lf 3285391) (lf 3285391))) (node (node (lf 846764701413228684) (lf 1080973872671359048) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 46734412161093) (lf 9371927874227233570870) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 1098955282677137420) (lf 2105553) (lf 2105553)) (node (lf 3522875) (lf 127553416003606) (lf 3522875) (lf 3522875))) (node (node (lf 7315365933) (lf 8043483061248158040088) (lf 7315365933) (lf 7315365933)) (node (lf 44535388872717) (lf 1135039055815180400) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930401964) (lf 5682272792713718054926) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3408241) (lf 134148203626532) (lf 3408241) (lf 3408241)))) (node (node (node (lf 113811198713999) (lf 878304192388087836) (lf 1126007667169984562) (lf 113811198713999)) (node (lf 135252682399894) (lf 6715425577628246376478) (lf 135252682399894) (lf 135252682399894)) (node (lf 102762974726248130400632852) (lf 1157560354500165658) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204578660539) (lf 107756703219732) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84628054252200188107210772) (lf 954858789453594670) (lf 9224480037820018114642) (lf 84628054252200188107210772)) (node (lf 4228341807) (lf 7896026214343152943150) (lf 4228341807) (lf 4228341807)) (node (lf 51133398212635) (lf 1157552661139882058) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211543) (lf 693636808537489430) (lf 3211543) (lf 3211543))) (node (node (lf 87421577519247) (lf 1080977171206242382) (lf 87421577519247) (lf 87421577519247)) (node (lf 118211393167559) (lf 8043744288718243676218) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 1062926485121433612) (lf 16577781959) (lf 16577781959)) (node (lf 3424585) (lf 909811792090546202) (lf 3424585) (lf 3424585))) (node (node (lf 12752126127) (lf 6715326497336932417564) (lf 12752126127) (lf 12752126127)) (node (lf 936861435992506508) (lf 141296639705100) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16846348531) (lf 882783596853886990) (lf 16846348531) (lf 16846348531)) (node (lf 3506553) (lf 1107994367903711268) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 565285) (lf 734173610343907344) (lf 1126035154961088548) (lf 565285)) (node (lf 11879686313) (lf 6862972507520915324956) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 88521021014036) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511223) (lf 107761669537806) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11879456911) (lf 927831144039825438) (lf 1099008059235991602) (lf 11879456911)) (node (lf 4094124059) (lf 8855419026968287068190) (lf 4094124059) (lf 4094124059)) (node (lf 47834326425623) (lf 141303082745894) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067180221) (lf 111055640870932) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 102814874558603) (lf 900819991971561526) (lf 102814874558603) (lf 102814874558603)) (node (lf 516157) (lf 9371909855430677545006) (lf 516157) (lf 516157)) (node (lf 6241869909) (lf 1108015261510713452) (lf 6241869909) (lf 6241869909)) (node (lf 3473695) (lf 945838390623125526) (lf 3473695) (lf 3473695))) (node (node (lf 3557138469) (lf 1135039058432458864) (lf 3557138469) (lf 3557138469)) (node (lf 15638012103) (lf 9371873843126332932172) (lf 15638012103) (lf 15638012103)) (node (lf 7315742795) (lf 9224254819355742208012) (lf 7315742795) (lf 7315742795)) (node (lf 3342675) (lf 108861986488346) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1155085) (lf 734172511369134104) (lf 945864778902454310) (lf 1155085)) (node (lf 29140480991253) (lf 9297996768450533867548) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 141304022384660) (lf 14027432081) (lf 14027432081)) (node (lf 1112522164304265398) (lf 9076842997451894620174) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 46732801155093) (lf 927833893154439208) (lf 9076843027138708570180) (lf 46732801155093)) (node (lf 1126004373065261210) (lf 9297996775047603634216) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 118211661586583) (lf 135247849472033) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754603163838) (lf 909835981346619412) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 33537051025429) (lf 981886984287633466) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515697) (lf 9297996782744185028662) (lf 1515697) (lf 1515697)) (node (lf 6376054815) (lf 78074720927756) (lf 6376054815) (lf 6376054815)) (node (lf 3162419) (lf 9076680872263355498518) (lf 3162419) (lf 3162419))) (node (node (lf 127555698294953) (lf 7527046280379342618640) (lf 127555698294953) (lf 127555698294953)) (node (lf 113813212455051) (lf 9372081013107238862932) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429734148749316948012) (lf 78067741655054) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3195235) (lf 127550328455204) (lf 3195235) (lf 3195235)))) (node (node (node (lf 918828892453707914) (lf 1080953530968047640) (lf 16375513126) (lf 918828892453707914)) (node (lf 65424633258023) (lf 9372026939125384740892) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410953375891) (lf 1157562553255018518) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827243630683) (lf 84664811470868) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 100615985488019) (lf 963864889196724268) (lf 9076743951245441122378) (lf 100615985488019)) (node (lf 12685107373) (lf 8043699245025388494892) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 1157536168196784198) (lf 8120901705) (lf 8120901705)) (node (lf 3482023) (lf 14093533204) (lf 3482023) (lf 3482023))) (node (node (lf 34636696870935) (lf 927853684363739212) (lf 34636696870935) (lf 34636696870935)) (node (lf 117111747322053) (lf 1144014369366933558) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 9076473701182937939980) (lf 1925351) (lf 1925351)) (node (lf 3440961) (lf 135249997512726) (lf 3440961) (lf 3440961))) (node (node (lf 103365905588364) (lf 7600842268271616311320) (lf 103365905588364) (lf 103365905588364)) (node (lf 100344827939109294114897932) (lf 88520082333708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577380161132188794928) (lf 7305586271203111387150) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3506545) (lf 909834881834975268) (lf 3506545) (lf 3506545)))) (node (node (node (lf 113811198828687) (lf 954852741669879836) (lf 13288128562) (lf 113811198828687)) (node (lf 8120639543) (lf 9371765731446508404766) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319301) (lf 10804936740) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372081034555501002938) (lf 294932) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 14563877015) (lf 95668451344430) (lf 137454792163436) (lf 14563877015)) (node (lf 4228309023) (lf 8043618181331607306286) (lf 4228309023) (lf 4228309023)) (node (lf 52232909840411) (lf 1157559258209747018) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 9076491721079005593622) (lf 3408153) (lf 3408153))) (node (node (lf 720663361889681550) (lf 963886879429279828) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1035941177416278210) (lf 8855419042361449857082) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 66528037642281) (lf 1125976880844144652) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162443) (lf 1107970178647638042) (lf 3162443) (lf 3162443))) (node (node (lf 12752117902) (lf 7600770212876601507868) (lf 12752117902) (lf 12752117902)) (node (lf 1695823) (lf 1157552656979132428) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 9529753614) (lf 68727597867093) (lf 68727597867093)) (node (lf 3244411) (lf 13556596772) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 13490266265) (lf 810737552788455440) (lf 129749620244518) (lf 13490266265)) (node (lf 16174686377) (lf 8043591149838238384156) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 17247387668) (lf 5436448841) (lf 5436448841)) (node (lf 1684415537923153974) (lf 8707754993589701623822) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 114910844559501) (lf 981874339568369694) (lf 16778215474) (lf 114910844559501)) (node (lf 34638576115739) (lf 9372026940224896368670) (lf 34638576115739) (lf 34638576115739)) (node (lf 65426780905495) (lf 141303753916454) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153060609204256956) (lf 409620) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 102815008776331) (lf 963870386754863158) (lf 102815008776331) (lf 102815008776331)) (node (lf 499745) (lf 9372080992216517935150) (lf 499745) (lf 499745)) (node (lf 6241820749) (lf 17248977012) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 891795194289471510) (lf 3211559) (lf 3211559))) (node (node (lf 161631296618535) (lf 138549404860536) (lf 161631296618535) (lf 161631296618535)) (node (lf 14564270277) (lf 9298140910026889052236) (lf 14564270277) (lf 14564270277)) (node (lf 876619) (lf 111060070252556) (lf 876619) (lf 876619)) (node (lf 3424599) (lf 9076707896060143026202) (lf 3424599) (lf 3424599)))) (node (node (node (lf 42334217707533) (lf 878296495538143256) (lf 13556596774) (lf 42334217707533)) (node (lf 93091568025198314593337364) (lf 8043699236229295472668) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855378520966094717072) (lf 141297310810134) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 66528306077785) (lf 137448483930126) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 30238650343447) (lf 1080956280485314600) (lf 7748542346939895201862) (lf 30238650343447)) (node (lf 1548349) (lf 9298140890235679752232) (lf 1548349) (lf 1548349)) (node (lf 972895731106496662) (lf 1157536168062566468) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1056893) (lf 13288128532) (lf 1056893) (lf 1056893))) (node (node (lf 85835946946058649289785356) (lf 1135009371618508858) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105521) (lf 9371846809433940754486) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 76968364245004) (lf 778333) (lf 778333)) (node (lf 3309875) (lf 9002902903167637831702) (lf 3309875) (lf 3309875))) (node (node (lf 163834346553388) (lf 9371765723749927010320) (lf 163834346553388) (lf 163834346553388)) (node (lf 8634058123378647646346) (lf 9372026971011221946454) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104127639725) (lf 891790796242714638) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342691) (lf 137447141064740) (lf 3342691) (lf 3342691)))) (node (node (node (lf 43432789811215) (lf 734173611149213724) (lf 1126035154961088550) (lf 43432789811215)) (node (lf 93696104730989123407855638) (lf 6862963501421172195358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929206032956583854226) (lf 1157532866709061658) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13946306041455445884986) (lf 909811792090447892) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 819742003801809042) (lf 1135001675037114412) (lf 134153975529546) (lf 819742003801809042)) (node (lf 12685058205) (lf 9371864818334892130348) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 1062958374515998790) (lf 14564384969) (lf 14564384969)) (node (lf 3244303) (lf 1099005860212703252) (lf 3244303) (lf 3244303))) (node (node (lf 52231030431771) (lf 1080976071694614604) (lf 52231030431771) (lf 52231030431771)) (node (lf 116561924366530) (lf 8855355991966666555450) (lf 116561924366530) (lf 116561924366530)) (node (lf 1990891) (lf 84671790792716) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 84665751076890) (lf 3547567) (lf 3547567))) (node (node (lf 129754989961356) (lf 8043618169236979400728) (lf 129754989961356) (lf 129754989961356)) (node (lf 130305886871749) (lf 141303082745889) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057660081) (lf 9224047654872394416142) (lf 132507057660081) (lf 132507057660081)) (node (lf 3211639) (lf 13153894436) (lf 3211639) (lf 3211639)))) (node (node (node (lf 927837191354318991) (lf 1134996726765027356) (lf 945866977925742642) (lf 927837191354318991)) (node (lf 3825541145) (lf 7822257243650597011486) (lf 3825541145) (lf 3825541145)) (node (lf 134154915848402) (lf 141303082745892) (lf 134154915848402) (lf 134154915848402)) (node (lf 2072701) (lf 3355754516) (lf 2072701) (lf 2072701))) (node (node (lf 32437673631771) (lf 837768497676632116) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341855) (lf 7896107279136445759534) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694811) (lf 17248698450) (lf 67626072694811) (lf 67626072694811)) (node (lf 3522841) (lf 891795194289356822) (lf 3522841) (lf 3522841))) (node (node (lf 1318945) (lf 1135023665269669972) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 1080966173204283450) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551554600) (lf 9395552268) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3293515) (lf 909811792090644506) (lf 3293515) (lf 3293515))) (node (node (lf 3288719377) (lf 8855148809891132719132) (lf 3288719377) (lf 3288719377)) (node (lf 12322848423588720623630) (lf 1157560353560641548) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1675407239156768852) (lf 78068681326606) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3416479) (lf 14093533220) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1597587) (lf 3383707) (lf 15838576676) (lf 1597587)) (node (lf 3288670225) (lf 8043537106642709839900) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 141296773922830) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554908754132) (lf 1125977980355788814) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 10035389081661512728588) (lf 810737553727979550) (lf 14093533234) (lf 10035389081661512728588)) (node (lf 12416639129) (lf 9297996769550045495326) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254355) (lf 141303619682340) (lf 65426915254355) (lf 65426915254355)) (node (lf 114852675792889672658419804) (lf 129749620146196) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1270064576834273307) (lf 963869287243235380) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819292335) (lf 7896134300734210031662) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855771) (lf 17248878696) (lf 138003407855771) (lf 138003407855771)) (node (lf 3391773) (lf 1098960780235407382) (lf 3391773) (lf 3391773))) (node (node (lf 1319071) (lf 1135024764781297750) (lf 1319071) (lf 1319071)) (node (lf 114912455614661) (lf 9372080998813587701818) (lf 114912455614661) (lf 114912455614661)) (node (lf 131957033582792) (lf 1098955282677383180) (lf 131957033582792) (lf 131957033582792)) (node (lf 3490125) (lf 1107970178647736346) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9597722763) (lf 927831143100301328) (lf 909834881834975270) (lf 9597722763)) (node (lf 168229171789875) (lf 7379535384781250838556) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965201) (lf 141302814277652) (lf 7583965201) (lf 7583965201)) (node (lf 140204310323415) (lf 111060204470286) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14161240211) (lf 774711505823563816) (lf 108864805060676) (lf 14161240211)) (node (lf 67623924949019) (lf 8855220874082240544808) (lf 67623924949019) (lf 67623924949019)) (node (lf 119311441748167) (lf 141300532297778) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093889002893577470014) (lf 909834881834975252) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 8043492070650799079562) (lf 1144014371850010678) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564849) (lf 9371864822732938641460) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 1157560360539963508) (lf 8389369885) (lf 8389369885)) (node (lf 3424553) (lf 1098960780235522070) (lf 3424553) (lf 3424553))) (node (node (lf 31338833174565) (lf 5829873768000938803216) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 1144026463994839116) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 9076842996352382992396) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 135250265948186) (lf 3408225) (lf 3408225)))) (node (node (node (lf 95118293082253) (lf 837759151089598488) (lf 1108000964973576230) (lf 95118293082253)) (node (lf 16376103093) (lf 9298113862040845713436) (lf 16376103093) (lf 16376103093)) (node (lf 185823505580115) (lf 1157554856673509398) (lf 185823505580115) (lf 185823505580115)) (node (lf 2056315) (lf 891795194289242132) (lf 2056315) (lf 2056315))) (node (node (lf 1252047979033067543) (lf 810742501865848876) (lf 9224317901636362715206) (lf 1252047979033067543)) (node (lf 4094074925) (lf 6862999537914772619308) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 13153894433) (lf 5973401685) (lf 5973401685)) (node (lf 2105585) (lf 1044946171204288532) (lf 2105585) (lf 2105585))) (node (node (lf 103914386186381) (lf 954873083104755784) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663171) (lf 8855419040162426601526) (lf 1663171) (lf 1663171)) (node (lf 1777873) (lf 1044912086343385100) (lf 1777873) (lf 1777873)) (node (lf 3522871) (lf 8560235088593331830806) (lf 3522871) (lf 3522871))) (node (node (lf 4094009381) (lf 9372080975723843518480) (lf 4094009381) (lf 4094009381)) (node (lf 59928551710789) (lf 1135026961187274842) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399416012) (lf 9529622542) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3244397) (lf 127550328553508) (lf 3244397) (lf 3244397)))) (node (node (node (lf 113809185431691) (lf 810737553593761820) (lf 13153894450) (lf 113809185431691)) (node (lf 1107989974287310998) (lf 7600842271570151194654) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327135158293) (lf 10335035418) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204713140443) (lf 1125984577425457172) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1253401) (lf 900815593925050414) (lf 135254024044626) (lf 1253401)) (node (lf 9298010295745849426076) (lf 9372080991117006307372) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 977398781112287384) (lf 945866983227408458) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3457297) (lf 1108019656671526932) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614550798358) (lf 954876381639639118) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 179225630408775) (lf 9298086856935755857978) (lf 179225630408775) (lf 179225630408775)) (node (lf 1089999768120737954) (lf 891789696731217932) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3342663) (lf 1098962979258662938) (lf 3342663) (lf 3342663))) (node (node (lf 4228243495) (lf 6198817663272125448220) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323533) (lf 675616918576742412) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577896691) (lf 9224065669270903930894) (lf 16577896691) (lf 16577896691)) (node (lf 3424633) (lf 1062958370958917668) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 565261) (lf 3539327) (lf 16509747236) (lf 565261)) (node (lf 11879702697) (lf 8043555121041219354652) (lf 11879702697) (lf 11879702697)) (node (lf 114363102445710) (lf 17248141326) (lf 114363102445710) (lf 114363102445710)) (node (lf 138554908508340) (lf 1098956382189010958) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 9731956877) (lf 900809546275553310) (lf 15570108466) (lf 9731956877)) (node (lf 833265998702641304) (lf 8855355976573503766558) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 52232641470535) (lf 141300398063654) (lf 52232641470535) (lf 52232641470535)) (node (lf 114852675792886373586534460) (lf 137447141064724) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 120407194837147) (lf 1135006073083625524) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325167) (lf 9371873826633658515502) (lf 17114325167) (lf 17114325167)) (node (lf 137453652033690) (lf 1157562558757945448) (lf 137453652033690) (lf 137453652033690)) (node (lf 3359007) (lf 882787994900414486) (lf 3359007) (lf 3359007))) (node (node (lf 29140078370853) (lf 1135026963804553306) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399367) (lf 9298239987019668127816) (lf 14027399367) (lf 14027399367)) (node (lf 131957033337000) (lf 8707745985290935238668) (lf 131957033337000) (lf 131957033337000)) (node (lf 3227987) (lf 9224254827052323602458) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13624270987) (lf 1080953530431176720) (lf 1098986069003108390) (lf 13624270987)) (node (lf 64325255864371) (lf 8043618171436002656284) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027448465) (lf 134148203487252) (lf 14027448465) (lf 14027448465)) (node (lf 1144050111280365782) (lf 8707908115977032499214) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 46731190542357) (lf 837761900606865448) (lf 9076743947946906239044) (lf 46731190542357)) (node (lf 138001528610971) (lf 819747499211669544) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311441649815) (lf 2105394) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204578889919) (lf 1098986069003108372) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8043618172539877081226) (lf 927843788759089210) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548465) (lf 9372080995515052818484) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 639588116256112652) (lf 6376087583) (lf 6376087583)) (node (lf 3260715) (lf 8560172038198548529174) (lf 3260715) (lf 3260715))) (node (node (lf 10920940896786848227364) (lf 6862900443329807499280) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1486246157188956235) (lf 9372026966613175435342) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 68726792233005) (lf 9224434963340837355532) (lf 68726792233005) (lf 68726792233005)) (node (lf 3514795) (lf 108856349081636) (lf 3514795) (lf 3514795)))) (node (node (node (lf 774704907479523466) (lf 927831143637172248) (lf 1126027458379579430) (lf 774704907479523466)) (node (lf 65424767508519) (lf 981870488727535644) (lf 65424767508519) (lf 65424767508519)) (node (lf 133605361361107) (lf 1107967979624341526) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727732002907) (lf 10066509844) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 100615985504407) (lf 918828892922937388) (lf 9076897071433748742214) (lf 100615985504407)) (node (lf 8389107757) (lf 8043618180232095678508) (lf 8389107757) (lf 8389107757)) (node (lf 5973385289) (lf 1157559257807093828) (lf 5973385289) (lf 5973385289)) (node (lf 3350935) (lf 1126010965704917012) (lf 3350935) (lf 3350935))) (node (node (lf 103364831715468) (lf 109962102505544) (lf 103364831715468) (lf 103364831715468)) (node (lf 5167980613) (lf 1080963974181027894) (lf 5167980613) (lf 5167980613)) (node (lf 1712289) (lf 1107962482066096140) (lf 1712289) (lf 1712289)) (node (lf 3350935) (lf 9076843001849941131286) (lf 3350935) (lf 3350935))) (node (node (lf 7315234829) (lf 6641539518842936737816) (lf 7315234829) (lf 7315234829)) (node (lf 59928551661581) (lf 1144046255204139120) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399170220) (lf 675618011981463566) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3441009) (lf 135247849472036) (lf 3441009) (lf 3441009)))) (node (node (node (lf 96217938911371) (lf 900809546141335580) (lf 909835981346619442) (lf 96217938911371)) (node (lf 1515577) (lf 7896017198347805163550) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400518164) (lf 1157562553523453978) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 138004481663163) (lf 108856349065236) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10330573028833030774806) (lf 963865988708352046) (lf 129757942218856) (lf 10330573028833030774806)) (node (lf 4228341791) (lf 819750797746552878) (lf 4228341791) (lf 4228341791)) (node (lf 67626206978075) (lf 13556596769) (lf 67626206978075) (lf 67626206978075)) (node (lf 3277079) (lf 693636809342795798) (lf 3277079) (lf 3277079))) (node (node (lf 105014032031895) (lf 113260637388878) (lf 105014032031895) (lf 105014032031895)) (node (lf 127007486189767) (lf 8855401027962940342330) (lf 127007486189767) (lf 127007486189767)) (node (lf 135255501365446) (lf 9395535884) (lf 135255501365446) (lf 135255501365446)) (node (lf 3457353) (lf 945840589646381082) (lf 3457353) (lf 3457353))) (node (node (lf 11812593806) (lf 6862900449926877265948) (lf 11812593806) (lf 11812593806)) (node (lf 1062963875027697804) (lf 88520081686540) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577880275) (lf 909805195020763150) (lf 16577880275) (lf 16577880275)) (node (lf 3539321) (lf 945866977925742628) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 11342651537) (lf 756694357259911184) (lf 107756703334438) (lf 11342651537)) (node (lf 11879686289) (lf 7600842270470639566876) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 141297579147284) (lf 5436465225) (lf 5436465225)) (node (lf 66528440148023) (lf 7453376396575170412558) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14026940559) (lf 954852741804097566) (lf 1126029657402867762) (lf 14026940559)) (node (lf 8254890043) (lf 981871588239163422) (lf 8254890043) (lf 8254890043)) (node (lf 65426781003799) (lf 1318950) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664527037) (lf 115454224252948) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 120407060603019) (lf 918834390481076278) (lf 120407060603019) (lf 120407060603019)) (node (lf 516145) (lf 1080959576134516782) (lf 516145) (lf 516145)) (node (lf 6241869901) (lf 1157560360003092588) (lf 6241869901) (lf 6241869901)) (node (lf 3490079) (lf 10066640918) (lf 3490079) (lf 3490079))) (node (node (lf 1315079681447624741) (lf 1135039060579942512) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128107132035269) (lf 9298113888429124780108) (lf 128107132035269) (lf 128107132035269)) (node (lf 893035) (lf 7453376395475658784780) (lf 893035) (lf 893035)) (node (lf 3391829) (lf 9076689881661633511450) (lf 3391829) (lf 3391829)))) (node (node (node (lf 3020038157) (lf 734173610880778264) (lf 13288128550) (lf 3020038157)) (node (lf 64324987412517) (lf 9371783744745506291740) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948553) (lf 141297310793750) (lf 16174948553) (lf 16174948553)) (node (lf 1144050110474928310) (lf 129751902421006) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 46732801187861) (lf 954855490918711336) (lf 134153572876356) (lf 46732801187861)) (node (lf 1126004373065261210) (lf 9371783751342576058408) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804116164759) (lf 141303753916466) (lf 135804116164759) (lf 135804116164759)) (node (lf 140754603131070) (lf 945864778902454292) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 51129237069845) (lf 981891933633462330) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515681) (lf 9371783759039157452854) (lf 1515681) (lf 1515681)) (node (lf 8523604047) (lf 675616911396077580) (lf 8523604047) (lf 8523604047)) (node (lf 3195187) (lf 9224254824853300346902) (lf 3195187) (lf 3195187))) (node (node (lf 3959808045) (lf 9371720687753653223440) (lf 3959808045) (lf 3959808045)) (node (lf 120410282221707) (lf 8855419057754612645974) (lf 120410282221707) (lf 120410282221707)) (node (lf 13429788191944845393964) (lf 78067875872782) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3228003) (lf 311332) (lf 3228003) (lf 3228003)))) (node (node (node (lf 918828892453732493) (lf 89620399194136) (lf 16509747238) (lf 918828892453732493)) (node (lf 65424633258007) (lf 9372080982320913285148) (lf 65424633258007) (lf 65424633258007)) (node (lf 8929206034056162730178) (lf 88521021112346) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69827243630651) (lf 84664945688596) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 118208171532435) (lf 981879287706239020) (lf 127556905664586) (lf 118208171532435)) (node (lf 12685107357) (lf 8855355984270085161004) (lf 12685107357) (lf 12685107357)) (node (lf 5973286937) (lf 945864784204152902) (lf 5973286937) (lf 5973286937)) (node (lf 3514795) (lf 1098993765584617492) (lf 3514795) (lf 3514795))) (node (node (lf 52228882915351) (lf 954875282128011340) (lf 52228882915351) (lf 52228882915351)) (node (lf 954875284611965122) (lf 9372080996614564446262) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1990887) (lf 693631310845132812) (lf 1990887) (lf 1990887)) (node (lf 3473729) (lf 137449020801046) (lf 3473729) (lf 3473729))) (node (node (lf 129754989985965) (lf 6715425574329711493144) (lf 129754989985965) (lf 129754989985965)) (node (lf 114912724082885) (lf 141300398063649) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577380161131920359472) (lf 7748308128972945932302) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3539313) (lf 945863679390810148) (lf 3539313) (lf 3539313)))) (node (node (node (lf 783713206245908618) (lf 963859940924637212) (lf 1098987168514752562) (lf 783713206245908618)) (node (lf 3825639465) (lf 7379535385880762466334) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771141) (lf 8657453092) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372081034554964132026) (lf 134148203511828) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14564139161) (lf 1135002774548742190) (lf 135256305746036) (lf 14564139161)) (node (lf 8523341879) (lf 837765196256067630) (lf 8523341879) (lf 8523341879)) (node (lf 67626341195803) (lf 1157560357721391178) (lf 67626341195803) (lf 67626341195803)) (node (lf 3424537) (lf 82465922514966) (lf 3424537) (lf 3424537))) (node (node (lf 855771900802187414) (lf 981901277938794580) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1035945575462789314) (lf 981886981401952314) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129453998121) (lf 76969169698828) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195211) (lf 1125984577425555482) (lf 3195211) (lf 3195211))) (node (node (lf 1450033) (lf 7822131141761518780444) (lf 1450033) (lf 1450033)) (node (lf 44535523139655) (lf 1157554856002420748) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867061) (lf 1098956382188896270) (lf 68727597867061) (lf 68727597867061)) (node (lf 3277179) (lf 1107996566926999588) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 11275534480) (lf 819744752043212816) (lf 409638) (lf 11275534480)) (node (lf 16174686353) (lf 9371756723147742019612) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 107756703195156) (lf 7583965261) (lf 7583965261)) (node (lf 1684412239320891446) (lf 108861181181966) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14027202705) (lf 1080953531370700830) (lf 1108019656671526962) (lf 14027202705)) (node (lf 4228341787) (lf 9372080983420424912926) (lf 4228341787) (lf 4228341787)) (node (lf 103366625961301253300994070) (lf 141304022384678) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2089087) (lf 134148203626516) (lf 2089087) (lf 2089087))) (node (node (lf 120407194820747) (lf 981884785264377910) (lf 120407194820747) (lf 120407194820747)) (node (lf 466993) (lf 7896026217641687826484) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 16510099574) (lf 8389369941) (lf 8389369941)) (node (lf 3227943) (lf 909809593067388950) (lf 3227943) (lf 3227943))) (node (node (lf 161631833489447) (lf 138551552344184) (lf 161631833489447) (lf 161631833489447)) (node (lf 15638012101) (lf 9371927886321861476428) (lf 15638012101) (lf 15638012101)) (node (lf 16846266603) (lf 9224281840953506480140) (lf 16846266603) (lf 16846266603)) (node (lf 3359067) (lf 115459056353306) (lf 3359067) (lf 3359067)))) (node (node (node (lf 42334217805837) (lf 783715955561054232) (lf 1107996566926999590) (lf 42334217805837)) (node (lf 12617973941) (lf 8855355975473992138780) (lf 12617973941) (lf 12617973941)) (node (lf 1728595) (lf 141297310908438) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950943320) (lf 82465788182548) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 47830836387863) (lf 92369916461096) (lf 8707773038774536716358) (lf 47830836387863)) (node (lf 4094124085) (lf 9371927866530652176424) (lf 4094124085) (lf 4094124085)) (node (lf 1108004270019068054) (lf 945863679390810145) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1056889) (lf 1098987168514752532) (lf 1056889) (lf 1056889))) (node (node (lf 85837127537679366701088780) (lf 1144016570873266234) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 2105505) (lf 9371864823832450269238) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 76969169551372) (lf 778329) (lf 778329)) (node (lf 3326259) (lf 9076689879462610255894) (lf 3326259) (lf 3326259))) (node (node (lf 163834346553390) (lf 7527109330774125920272) (lf 163834346553390) (lf 163834346553390)) (node (lf 8634058124478159274122) (lf 9372081014206750490710) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091597) (lf 909805195020632078) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178857) (lf 107756703334436) (lf 3178857) (lf 3178857)))) (node (node (node (lf 43433863553039) (lf 878288799225069596) (lf 891820483057057842) (lf 43433863553039)) (node (lf 93696104730989123407757334) (lf 7527046288075924013086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929206034056095482002) (lf 891797397272313882) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13946297033705294348346) (lf 945840589646282772) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 963857191877664914) (lf 1144008874291871788) (lf 135253487173706) (lf 963857191877664914)) (node (lf 16980091061) (lf 9298113870836938735660) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 1157554859894734918) (lf 14564384921) (lf 14564384921)) (node (lf 3293455) (lf 1108013059601661972) (lf 3293455) (lf 3293455))) (node (node (lf 52228882882575) (lf 112161125761100) (lf 52228882882575) (lf 52228882882575)) (node (lf 1630279) (lf 918836586618650682) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 9224065668171392303116) (lf 1925315) (lf 1925315)) (node (lf 3293509) (lf 891797393312612378) (lf 3293509) (lf 3293509))) (node (node (lf 1062952877965025420) (lf 9298122867041077215256) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 112713566560397) (lf 2105377) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153054011597586640) (lf 693632411296284686) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3252619) (lf 1098986069003108388) (lf 3252619) (lf 3252619)))) (node (node (node (lf 927837191354310794) (lf 1144003926019784732) (lf 13556596786) (lf 927837191354310794)) (node (lf 8120639529) (lf 7896044219945569435678) (lf 8120639529) (lf 8120639529)) (node (lf 134154714497220) (lf 294945) (lf 134154714497220) (lf 134154714497220)) (node (lf 68727732084845) (lf 107756703236116) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 50029859676187) (lf 900818892459933748) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325111) (lf 8855337970971087274030) (lf 12819325111) (lf 12819325111)) (node (lf 67626072629275) (lf 1098993765584617505) (lf 67626072629275) (lf 67626072629275)) (node (lf 3244315) (lf 909809593067274262) (lf 3244315) (lf 3244315))) (node (node (lf 270367) (lf 1144030864524427348) (lf 270367) (lf 270367)) (node (lf 57730333745221) (lf 9298239979323086733370) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621361843598065704) (lf 1107962482066243596) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3342667) (lf 1044919782925025306) (lf 3342667) (lf 3342667))) (node (node (lf 7583703087) (lf 711654511084814364) (lf 7583703087) (lf 7583703087)) (node (lf 12322848423588720590862) (lf 1125988426924900364) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1675405039931916340) (lf 1044913185855160334) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3441021) (lf 1098993765584617508) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p35552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7c36186c716a2489c5a087cf0da61f9c5aa86b90a9219142f984809683482c36186c716a21ae42a685d9083e10642138b3f168226f41f9808f081d489e104820b1562006c4de5225a4161b0c3638b510d8a2d5c1aa8b3f0b520e7c682522381f6482c3618b550d8e2d443628b570d7215342a4833f066612040a585f3144a191490e81330fce16ac2d486d315962cfc37283f3009626f4907c20b241b109c046520ba41a1b0c5aa86c70d8a15242e3920b241e134426a8b43167a0d5423d52218416109c2ec521f85961a3a907d20b0d8e1b1490685c70b921b0c19f83332306483c512804d029d483e90785a70d862d543638b510d8a2d5c35c852705a21a3c90e87fb063e09fc14086d11562276c3e685d9003a108c59e51838d862d543628b570a9217cc2fa9182a43b0b4429386450d1e486e3f292198ffa1fea3cbc5f509a2147c322846d0f2e1f92905c6c506720ccc90585eb229d485e63d8011184d1d7e3d1875ea42b0924590520f8d862d543638b510ae215d49078ab0a42701640f852118db21bf2907c33d067206d2906c6c506720ccc2ae914f2415343e65582a51a1d482e3618b550d8a2d5c19c833304922c84904c5f7190e30c411a8cb2a40f2fdc0e48c7ca40b0cfc199814ea407029c004520186660cac5a982b4a31b17c48c651ff854a45b28fec02d025d47ee88b878ea3f345cc0d0518d8d8a1b0c338850716a51c96392918d06d147de12986c8a3eb12d41bc51f3814e00b400451f18d86154208ec303023a05e2508d1f1058a0b0450851f194160b3c51a51ef8d7e132c2948544a3db0c8432191eba37a1d521bcc34506f147a61958178822b04540888008a3cf00a402951e58312052a8dbc545236e11ba8f0c6bb0a2a19642a291e10d51478e2a2919723c346c43d251df85ba0624089814aa3bb0c1c8edc20f03e5476640288070ff1116622c850ca3930cd419281ea8257138423e4129825600040944bf3868610ac8e48551076613841ae4bf197e22fcc1a051d78bda099a8eac35507d9179636385e4a3a70ecc20551d18ea60c82883c553220e06ea8e7c1e90339472621591c90aa1116622c845b0be214428e6c3b307dd472e1a1835aa36746cc19051c98712102a31bc5a50acd18ce31985570c6d471e1298e8ca38b00a402751c38bda18ba4f1c6bb0d7e278a8e0c2a5045146fe36c87b0a2cf459c37651bd8da61f9a8ddc5450e0e1ff43d351b9831201340a651b78f4e1e5e3fe87968f5b1b5c3d68544a36b3fb424a90008f0f1ebc3c351b38ea246c64038804a35f1fcc37651ad8f1e1bfe3ef86fea357167c2e64beb97da2fac1a051a9842a0b6c0ea51a78b460faa8d2c5ed0acd468e16d8240a3430b6c10a8340a33f167c2b3478d8f1a1bb2397c7c90e5d46762ce81baa337165c0de471f8ef21e3a356c6bb0a661ab236ec8070e910f461d483d08d971b74365871f0339466635d85370d59465e35d86aca32b1ff4383513b8d82175c377c3210fa21f4c3ab46cd84a61b322d9c6bd0d8216ca366c0c50dde1b34390819e8f37201c3cd47c58fe21f1232dd13b075d195e8b9819c8cab1ed42a9411b867e0cac08d850f014a05da328c33d065607b2327c6c50d86193c32886570cb62f2a327c6c50d8619545bd864f170d195632a864916f11d963d187648e6707a40df46cf8d9e1cca8c9c3b1227606fa8c8c6cf0e49463e392836b231b1b3c3b3518b896a0392891c3fb22451b2636481a0a3131b1c2c3858906f6068c1b3819d0eca1e8c3914b4f8d8e15dc2bc8b4ea30f0dac8c2c7610f1b1fcc3c651238b2a44f23bcc7df0ef12d4e36286c306660cac8918b53056219da8c1c47d16852d4e5a98caea2e31b1c3629170a3030d1c1ef835ca2ff04cc083517d8bee17d48bdc22722d6111a8b4c7a30f2544962a984470f721e463e4879096a745a489191250bd217b45a98cfca2df0e2c2c34b539a3a14348b7832b067209942748b530d9a1ee42a9917b0b2e34428bdc6c70d8a171c8bcc3dd22ef0f84665800f17f52d4e362873b0f2208945a98446a2eb0a8c8a351738aa61c743f987b4a2e30f742e3516f84aa3482892d1230d8a1b0c892516d889208a48b5c7930f461cf28b4d1230d8a1b0c2f89125a24a19ca8b3c7f30e6d45960d4819ea2c709548a3c553228e08a25a9c5f90bf62d4a8b0c19f0d931c7436487370451457e87f8736a2bb067438e86c90e6e089a8adc25318a5456612a8228a2af1ee42a951558fe21c6a8a9d14d22a3451c2a9514f847e18228a6c237044d44168828778a29708e48a4c553044e451e3dc91458f921cea8a1d10903794506013807aa27f0f0489b4b1b8c322c6a89ed12b076144ee39891398f461df289bd12b075d44c600a8c84a257444c3bc51238aba155489187b90d9a1cec895913118d544d61b58777a2321dda899c6c3096618ba898ccaf054608a2897c027225b023c03d512b8d86092c31891299a420954657512786aa0faa892c33306560ac2891c5910aa5157e2b0855f223d44860e58c84a23f009c004511d8aa60dac88dc7b522331fcc3b051178fbe1cb288acc6b19e613ec67e51138d9644463db8552a21f073c1e58ad4a21b157c2ae84b508bd442e2d685af178544262a991078e5a44163ef87b6a207023c1f751018e5643fe3f9871ca1fb108c10485770bad) (ReplayFast.packedGroup 6 0x3f48be8b810c8248043f7825f0db21d1a521d20d017600d436386c31332266c19f83330656002401380290056290c8f48a55153a487c912804501a62ef429a92230d8a1b0c3638bd105a2149c0c086b906660cac0a187050e1a1b6c36b870f1002059c34582ef0c8e489e15b8b80a44b1b1436186c717a20b4429381810d720bd491281430e0a1c3436d86d70e1e20040b3868b0a5e191c2888bc4a44b1b0c36383330656488a3a1c8070e85488e07e82b11701487e36186c70d8a2f445e783390666485e2f985f704862cb290ac33f06664834051814a94870cfc1998a42a41b0cfc19c854901f146ee8dd8142980b1b1c361854d067e0cf419983ed076e00bc01883b5178a02840a691e9175e271452a8a9d00ba03fc602520b8502190407892098fda481e3d786fa9967338c1be8d0699370b440a24b558bee487a59fccb319360ce41958c4d04c62cfa55cc6c70d862ae42b98b5495731b1c3618ab91721477e2a280890daa1eaa8c1cd0f0f49456e2a291058dee1fa43d446d58daa1b9a3e5c7cb1a1f201c3874c7d81e22c140a24c478fe61f725f0c6c50d86179c31786310c12120c125822b174f11148b58224972b1b0c5ca4ba3988e32b419c832b04ce345c12b8044973f1b0c2b68630972b12e43174b8d8d8a158c3044b638b0e06d25a2ccdf19f6124c68b4add8d8e1b143618add168a2f425aac57915812d4666983c719ed2ae62ba8ab8969b1b143618bd30c2e2efa5a2c5ad15cd2b7636386c315b92d0e65b915b19392b762d485af15c90a8615086c30d8e2e8c3628ba9168616ac4ed8adc96870a8463e801118512d061cf8358967f094c0224b2785421b1c3618ba30d8a2ea4199833d03be2b742d5920696431b64375436386c62b2e88d855295771b142a486090c1e17ac23d4a438052052a4e1c7b30aa525962a9910507590a863618ba70d8e2e8c36283330656173c15089650b8e15542cf91a90b122aec15985751a1e2d8a4b2c6c50d862e9c5d48b27167a4822150c6c50d8e169c361896512c62e9c5d48ba30d720cfc199803516422b2c59b8b27059609ec59e8d0917c215cc2ba8b8d1576006c4e1820b084e023437186e70da21b543fd87570d1e1a2419085270542290c0a5811516c52cf636386c50c1215742e34b3786720ccc11f4b218d862e9c3628ba906720ccc2f985f704922c9a582c7070ffa1bd2565c6c50d8e173c01a85a70d862e8c35c854d067a0cac2b885c70b3e16845658a43008e270c0c2820b084e17643ea86d70dd2022402c81f1081a2c1402f8b9495971b0c3628ba90d720ccc19581810a4e0b4434788010dae1c340a180fb056e14445b18101173d2ac636a87d094eb0ce41998a258be6092250fc339066609224dec131038216ac01c805717ed24a63638589003a161a3b6c645070a045e3f587d30edd044605a80af143d011636386c50d861ae42a48b5716a22d540228b3d084613542b98111022e29d456582050b5617643e786d30eda0e141a584808f9b1b6439441178d861b1c5a88b55008a2cf42b984230d8a2d5c49389290d720cfc19985f3137a161c2ab860914ea2b2c10285ab059e17643e686d10ff61a3c2938519144a2d340a591df022e002253ad20b13b70cf419981d6937b1b0c3638b5116aa011459e87278ae6485a088c6c3008a24a41ad86c50d862d5c5aa8b430bea1b1c5a88045167a15cc905854d06720ccc3938b3f07e600d453a89db1a2616ac565804b009a26f4512811104f6485253ac54d24161b0c3628b570d8e2d440228b3d0e4e2cfc1f9803516aa15cc19c83331a0a16ac565804b009a26f4512811104f608fc59049db8d8e1b1430385570b0d1c9e2d4834d19890586051800882231b143618b5705a2149c3638b51084e082c0c28b550d720cfc2fa84d10c8a1f943f386d10da61c1c37287a9028602242a280fb02b601648f48a74808b1b0c3638b5116aa1c9c2ba8ab10d8a2d5c35c9227003a006c4ed89bd0306109c0228b3f0b52044401a808d0dd21b5c3ea85d482231b0c3638b510d8a2d5c2d4920b17ee00ec59b40458d861b1c5a88b550e4e15d4558801b137a00744ed922b244e01140888161159600e459bd20514490586905833d0666077a088c6c50d862d5c90586c716a20cf41998bf70b56077c56540458d861b1c5a8842716aa13640c1920b0d8a2d5c49389290d720cfc1998035011a1b8c37286e70da21b4c36a87070ff61bdc3ab87ab01de0584512804d008a052c5658009014e04442d582cf230632b459b82a50d11058605d86c50d862d5c35c833f0656149c168854502860c840b080fb02ee29d2393d20b0d862d543638b510d8a2d5c49389290a9a152439385ab0b522b2c59f9229241a48941f583f3005600d4025804d137a28940c2820b0a4e0b445a086e30da21c1c0a18145244611ec2658b45089a0022914c6c324562d52906c6c316aa2d0c26886c516ae17d435c86450fce1b4c37286c716a21c9c2d48b3f0b562b2c905833d0666489c0ef8b41806a012c4de818524191c9e90586c316aa1b1c5a886c516ae1ae46828395073e489c5a087cf0da61f9c9158727168617d426886448e4f1b0c5aa920b245634141ca839f0d8e2d449138b410f9e1b4c3938cc5245213644ed801d156200540d7522b84fe0a04558801d13b548a69058d05072a)) (q (ReplayFast.packedGroup 6 0xcfc19c832b02ee2a740408bc501fe047c4f080bd008a058463785a323ae19c20b0c6c50d861b1c5e883330656191c3299226823b149c043c181010b050438386d10dea03c2040c06f01761b0c3638549067e0ce406580870d861b1c195806f01760cfc0bb8a9d0d8a152405f80bd177a0114040811d1766112c28784bf0b46189433940818d861b1c043808501022ecc08ec0af182d021e36186c7065601bc05d833f02ee2a74199815701fa2e0408e8bb3023e278405780870c8e0ada08fc06f0176483208ec6c30d8e0cac03780bb067e05dc54e80fd170202142a48339019b0204065c0f913c1020636186c7065601bc05d833f02ee2a744cc899b0a9202fc05e8bbd008a112c25f862d0101032616885270d16486c32040878d8a1b0c3638bd105a2149c0c08041179e1ae42fa84d10d161fec3ff88010da21b4c36b86f50f4e1e64386854508de326c1e68b2707662ebc20d8417138a2e4400d80191582278413f80f0810b0ccc19585a3056d0206312856680df1b1436186c717a20b442938bcf0d720ce4199806f0da21fec04085a716aa1a3c5128b2c8103010436386c3067a0ce4199832b03be2b94042808103962faa040c0850d861b1c0208333067a077c04040858d861b1c03786d10ff61b145e882d10a4e2f3c35c8b550d1e29d45964083805a0582040c1cf15c901be36186c703022f3c37a806f13c2136414080ee80df152419f833901f21f9402086c30d8e2f3c35c8087177a132c03789c502ca005c00c8ac10b1e09fc5fa8c270c8604cc042406f8d861b1c5e78087177a020c59680cd00de09fc0648ac080df1b0c3638083165a021c5de875303021b1436186c717a20b4435c87e5019a0c843d380c90672020436186c7179e132c4cc899b0d720ccc011806f0012032c12185f30c8101be36186c7179e132c3628bd10a4e060402086b90a9a01bc54e853505f2151458c842108362c9c5d78c0500e60ed41c6840a80df1b1c361833f019e011417582f317022c64037811c81930cfc36186c7179e132c3d386e30d8a2f4429381811332266c35c801d172210942a291ef011614d45e28059153a03248f4811f0011021e36186c70ea61b145e882d103022f3c35c80d101a62a74022827505ea0c8436186c701062cb4388818100822f3c2a6833f067a021c06689c5002e02840b2858f00b2309c5fa813302c5033602086c70d86081c1018ac123522b92043c6c70d86006400e89c5040e2b02041c7530e221bd436286c30d8e2f44168818100822f3c35c854d067e0cf413d8c6d13c2020c29f84cb09aa2ef45c8920d01a2034c54e804505ea0c840b580590142271436386c3040e007456040838d861b1c5e786f518da278413d86c517a217dc3f286e3030226644cd86b90a920cfc19c86410c8a033405b80f91766032c004808302ca27143b5808701191dae02086c70d8610842128b2717220d5460240878d8e1b0c19e832b040e07f45608b19003a2e442129213010d059600b80191571020e19f83390d861b1c5e786f518da27842a480cd01f209ec3628bd10bee1ae43f286410ea61c4416881810082153419e8133010a2ef406880d3153a011417a816306420164041876a810b1e9c38886c50d861b1c5e88527030201045e786b90a9a0cfc19e8617008a033c54e85350a8a059402c80850ed702844e240cb8d861b1c0658bce819b1b0c3638bcf04f61b145e885f70d721f9432086450dea31b44f0822b17ca1dac61840cb819a032c5de861700891dae362860f0a9218443d3876b0d861b1c5e8852703022f3c35c8abb069611d46128c7d06aa2e4455c8017138a10942a2838109220d7c25d8bbc98fb1b0c363899b05420d6401d801913892f960208be498db09ec0c084d9015a03b2608c18318f930263628475167f17ac3034a4381461d5601480088e8f0c84077875502231fa437b410b8eaa0c8206bc33f0666042c0a540418d8e1b0c4cc899b179e290c02080090146044454e80d501ae01145de86330c2e31b464e8cb716a6480469482a71701044636186c714861d1c4f080bb179e0a0426c818302221b4437a80ee82231b1436186c717a20ccc521899b1332010400480a3067e052c52a82d10a4e1d1c4f081110be602940c180350d721c1c3fd81430d1603fc323850f1789010636386c50d860cfc19e832b004e00a460481eb23d22c6454e805b138a010c02082a10b9e2b749128c9482231b1436186c717a22f3c2a4833f06720ccc05280a3048611f40a58b2d176604442fb8c3094871b0c363874713c226644cd83390666312c90f8c0900122cfc12186c70d8a1b0c2a483390656290c1318607008a03045de844d097a2e7c25f4b3f8d8e1b143618b2d18221b1436186c717a22f3c2fb8b3e98231824521c6c70d86152419c832b0bce17ac13584bf1485302636286c30d8e2f44199832b004e00a40158c0916a60adc2888c111702194c5e2521f98961b0c363874713c20cfc19c832b00b205ec90f8a9ca4530e542c352258d8e1b0c19e832b00b248928f5d1eb064148960f581e91631488e02f8c0ea43f02f41318044a42b060c078808d22fb1bdc3f486e494872ef406080448e8f483452180bb0d8e1b0c3628bd1179e1ae40649215019a032c05280a3153a29545de80450c66132c30b827505ea31b46808cb701fe) (ReplayFast.packedGroup 6 0xe1436286c317a60ce419987d10fae1f4c3ae87290b1e279400e8ac304fe06bc377cc27049208ec597458f8df21fac5ed8cdb0d8a1b0c5e986b90a920a0426c864301de184424e80bb13590e1602086c50d8608241058ac30036271a0afc0cb0d8a1b0c5e980410d722e4c21184d502be27942c78d09184e19741c287710f5e1f542eb90fd04162b0c00b89c68cbb032c36286c30a920d2c23587088b1f1b0c362815f13ca1b1c2c7801708d3271c2a6833d06561bba0afc15f01761b143618bd31726135402084230d72060c14080ef0df61bf43d7875d0fda1dcc32283850696032c36286c317a6152419c83330492120459785f91769057e36186c5241a27945c9815f0d8a1b0c5e982810196010435c854906720ccc1248b2f08d21974618834b016a1c220afc6c30d8a48344f2832b067e05ec54f8b930196321c61b815f180d11a636286c306560cfc0bd8a9f0476304c601815f82be05fc36286c317a6135402085730846032c35c8549050202fc5df84c10c22190c3f387eb0fda1fa43e987af0f521dbc37d8545070a03c4234834b0e1312045da46ef881e07cc36286c31762488c58e46e98faa1b4e3d786e8853b082c213808881970a742b885f30d8a1b0c5e986c70d720cfc2a4833906660cac3b6839513c2053c52b81810196279414084d90c8a1f9c3f687e90f5e1b943e786fb01de02ec369801b0b1215a426086ee8da706042b880410d8a1b0c35c833d0666271c105842724421c2404640cb8d8a1b0c199833f13c2053c52b8181053a1db41cf8571134626942a68549067203e449480190aaa155c4e3860708f6029400480cb00762ea436991d481970104213820b0d72153419e8333011a1ba43d787d52442169c0ef83f30195278614e876d0ae21b1436180410d7200d44f089e50032271c0c2820b084e023437487af0faa175a4f0c035053a15c42f986c50d862f4c02086b903060a0426c86450fce1fa437289e1241e271a4f0c6c50d862f4c26c8281030617cc14e85710d7219143f687af0df603bc05d876d072a1b1c19f85490656023c00d817b0b122a7c2b480bf135b13045df476d853a1b1436383390666161c2ab914e8e1300e42d381df15cd1c1e2f3862e8ba71b14361833906561bba1e8c51707a10a76199833f053a053c0a5802901f617cc36286c317a6268c4d280410d72152419c8009022a029c06b811301462e1c54f8bcb01f226b4177817f0a5e279430885e70502136432086070fc611ec403834b0e1e19740b38b93017e0e342e9429d8d861b1414e8b37165d1bde61380131985174e25e8bbe853b1b143618a570be62f4c02086b9045609ec55d860f06960a744f2865d17260d5459e85d28cbb108c2b984d50ed9174e55d86c50c1e1b0c52b835500322ea44e3803b13b6015c065429d8d8a08ac30485e70bd22aec604860f05921b0c5e9827b0302010435c84d9015a309c60e8c350ae62e4c1aa8ba9167a14943838c290176174c2c980ed0aa61bec37b87b70f5e1fa43ef87590e121fd41908141053a1972377c2670dde2d5a369c6c50d860cfc199832b005e0edc01882b102f205345c386770da6295a4e2c5e70ad2159a2c1c5830acd26de2a6840c935b1b143618bd30a920ce419584bf04ce2efc02286170186314a065c6c70d8a032c150499b86720ccc11f8b8c93330d141c683588ddf1b143618b4d0dde2efa3fdc5e717c21184303479983060a0426c80ed241219123b5c52705a21a3c0a0875390021c363d7870c8e330e34012470780821b143618549067e0ce419584bf174603e413385a9008a2d345df89e50ddf0304629446d88da294c51b8103140511b62368a8901fe2dea36dcbf518c604cc61346d18da20aa41518cba819b1b1436180cc8db31b1436185110a1a167c2f886728daf1b6438c46d38d8611b4368cc6f054a316a0b0c6c70d8a0a842e78add02c118b637785d88c4b0e34011453f80821b0c5c28575156d11b608080fd1535059615481bc82c31b0c19e833317ee076c0b089ad007e26da0b0c03b007a284a08fcc931a160954655406f868a0e341ad40418d8e1b0c19f8333008201bc0a78a54819b167c33b40cb8b9e2b745fb406f8d861b1c0658bb3023e27843628bd10a4e0b440378bcf09b20a040558086810331841e58be880df020403780bb0d8e1b0c2a4833f06720cac07d8177153a03f407f8b81178a144433780cc8197020403780bb0d8a1b0c3638bd105a2149c5e786b90a920cfc19c832b0bea13440b080fb02ee2a7407f8bc50a221434323843f0d161ffc369879908da02bc06541618d861b1c5e786c517a201bc05d82d10a4e152419f8339019602162688181050202bc042408181021b1c3618161178a00c403781650d8e1b0c4cc899b0011059628480bb0d8e1b0c2a4833f0672046c07c8a9d13c202f41da804482c30204018806f01761b0c36389991336152419f832b02c214ac2978529175e2a745de817b080e480c25e41618d8a1b0c3638bd102c22e04329816482c305841e6446f83aa17221e6c33306560aca1dac3390656098a0b2c08101f60e9c36286c30d8e2f441688527179e1ae419c83330a021e7c36d87f9242e1a2a0b0c4e900de02ec36286c30d8e152419f83390656168c33885ed0be2099c25f8045177a0304065408180de02ec36386c50d86))) (q (q (ReplayFast.packedGroup 6 0x34444f28acf16ea16ac5bc49b38ab20d6232dc6c50d862d945b4864b16cd193e2ce81c10da2450a1dbc59d14ad05861e38c5c80cf1b1c36285550d86155c0338671136e0edc2e3802b0ce60a446888a9f0b2e450a033c06702c200c467941618cb6155436386c502c217244db8333067e00ac02c832b056e47a432783b706660cfc0a68c6b0da22a7c5058a5d01fe2b3a327c333067e016419e854d01420cac15b8333067e05343688bfb153e2b34505803b136505860b081c106660cac15b8d250da2193c8a149b780ce33ca0b0c5550d8e1b1419e83330a220edc01585c703b5019e03381c10cb6167464c80cd83d2441a040c54d074e0fbc53a8ad280cf019c014854d074e155436386c50b920fbc19e865b00b20cac0f88c9914ea2a7c0f48ac480cf196c033816100e70cf402c832b03e20e9c19982b70a221b4403989e516c901ce1d38511067e01648f489e51502018457a406787ea155436386c5074e26dc013802d00ce01c403980cd0b9202040b0cb53193103362ce83a70aaa1b1c362833d066607040ed85c707820eb43be87a30e6206f414880cd0da102061d38333067e05340b0854d07de1b1c362832b056e144452a8a53146e02044df8a2916ba26f45b04081874e020427f8a12946f1b1c3628a3694a729542a683a707de1b140db8a9d160619345294a55874e14443628a550102284c27f8a1e94ab0e9c288854d07de29545294a9d874e02041548a1294af0f044b2465b8cb6303c0178cf28cb7155c2aa86c70d8a1b0c2ce865b0b92303c0138a570ce619c414884e9153a0ebc3be87a30e6206f454fcbfb039e344254ec5550d8e1b142e48a7597f60f2c6884a578666009c01685550d8e1b142e4854d074e0fbc19582b70a22295c4f286d116b5295e1d3851106660cfc0a68a1301020aa427f8a2f159e00fc5fd4a55959a196456a4a53874e14442a683ef180231bc68d910f039e2b340818a5e946f2dd45178b79137a2702040c08118c9287e567864d15c5284e60083cb1a35196e32d8027181d196e0e0859d0aae155436386c50d860cf419981db0b8e0f046078a130ce619c414884e90cb606f2509c02d06661b1c3628555067a076c2e383c103821674501877d0f461cc40de8a1300162fa41548c009427305c1548c34940716741d789e598d613fc69249e189fe271e2cc9136935b2e745cd85ab15a926962a9911b06cd20161f485c68dfb1aec3798807100a1aaa37dc0f107061bec37e46038c06159a494c21701411f9e5778b1b16251f46172869a8f9f10a48e9470f82d21c3c40386e10e0a022418d81428edf10c42a845d78d82175a3b6c18b01a205ea392c43901411bbe3028698829f06240a746eb85a21a32373cd0f0de51b6e2f68569233d1b66069828701ad197626e842b0aa1174e1a6841d07a911462a2918302d50e160c082cd007205120afc6bd0a3e17ec347414b846e08ec749411585021364089c545220a03b206bc4df01f1032e1c2815f004e016436286c313462694020833f0666023c00489c70196061410584270116295c370814b022a035c089880701f62e1c54f8bcb0e1e0bbc2978168870b1b1436192050196295a0d7c5ed0ce5032e0d780cb0d8a1b0c2a48339066612045da865d016e1db20d7c15f0d8a1b0c4d286c70a9a0cf419981af070a009c017845082c3153419e833303b60fbc0b04451873e0d642c383ef0aaa11ba1c2c6c50d86268c4d283850011107e392819e870b06bc1cf81af01961b1436189a50d8e0cfc2a4833906b6161c23e8569089a02942e980f913c906be0af805901961b143618bd300820ce419981af176a134420f85730aea2e4c561801b003a0e144e389e5030a109c04582810dce1f4c37c80f1016a1db220fc6c30d8a06bc5da8bd301961dbc68441af8dde06bc0af805901961b143618bd31346269402085490ae615d45c98ac306aa006c1c28ba90012271c20f818501161bac3ae87b108fa11342288bbf1796145c8f741af82be016436286c317a6010419f8333004e00b40a68a5703021b642b9857517262b0c00d8385003a271c4f284270502136404586e70fa61be40d780f08db31b14361815f004e0ccc19f802d029a1b6c52b40cd8db203323b9c6c70ad645ba394c56d0e511dc60ea83ed0b9d057e0af8771072a1dc40af80cb0d8a1b0c5e980410a920ce419982490dde2cbc2ba8ac3071a007432e848113ca02d45da47718d8a1b0c5e98041172615cc3b886ef8196342463d86c50d860ce419986ee8ee3057c363856b0b0d1dbe19c83330bf21db61218b2e8e5317bc899470987be00ac02846fb8eba1dca234c0a70ea9057e36186c500822f4c0af8573172615d4561801b08d1197606586c50d860ce41998c31049230645978237183906be06586c50d860cfc19c8333029e092452b80ad165d057e36186c508d2057c0d7839f01961b143618bd3067e153419e80a10036006401a8ac313ca09fc26c86fb0e122ed432e8ae7008e295c2c782c9143e2cba32ec6c30d8a2ea406580410d8e07042d685cf1a26331432e8c288e13032c2a484808df71b143618bd309b200d40658549009601245738a57059a1c242c7c0af0a4230420d7c15f070a010436286c30d720cfc2a68549067a0e940d785d7084e106420f89c717622ea405083df081506be0af80cb1a12) (ReplayFast.packedGroup 6 0x1c6c0de8625049e06640cb801500223a6415f8381089213c427d82ab0e9a1d243ae8807101e1d0411e863b0af6186c36086aa8703124424984870c2e15fc2bd842307021da440387890e920ffc15584fb076118960f481e122ca067c70481a3002a00348328d83004e023c03d862500460fd4839837b06cd2abe3a88320955b09543dc4aab86421d743ad4aa384aa2a860d48aba8e7708a40df872f8e5e1cea376c2550f721bb47fe4a9d82da01e2376c5530f6a1fcc38e825522c61bb40db81a09427009c04780528ddb458c151829104aa154c3db87df0e5a1eec3d187930efa1ed43f986ed0f7206ec0f081e91bea3d9450984e914063c1424b80c7088a02cc73a4a1388920ec424b83f503ea3c12501c0a302da47f23dcc5530f6a1ee43f987c90e3a1cec0cf819304491fd62a991470f761edc3d187df0f261fd45098448936f023c03b41f5805a2a720f7c1ef064e07d23bbd12919311b7e3bb83b08cb7005466541af8d8a1b0c0d7456f8cb626f42acc6c50d8626da22ac5931a210ed636286c30a1217b4338433f80ce4622091c2a72295046e3d186de81b312741b54067867a0ce4199832b0ab2156c033811b00b20364091856d03e611541328aad0012029c2b78b1d05621b4457441238246068c06c811b00b2019c2ac85550a9a0cf4199832b03d615bc1598455076a103c58e8a03154e3264557833f0339280e36286c315e62c3c5868aeb0c9a2bb464f445581b20294501412381b2046c02c833d06720cac0f581230ade11542b5856d15562c741328adc8adf03642ab85550d8a1b0c199832b0ce619c428382b088ab046c58e854d00b2103c19e832b03d6036403385590aaa1b14361833906660acc5618aaf154e2c3c5868af31a0e19342b48d2904ca2a8a19fc71d0fe61cac692833306560adc3688b1d067a0cac02c81eb0d8a1b0c57c8afb0c9206fa091c33d0656046c02c81eb01b2155419c833315422c74091856d193a099465b918d05660cfc6944123867a0cac08d805903d62c742b880d900ce15642aa854d081e15bc0918aa7077e11545014aa1867a0cac08d805903d60ce4308826515a62c7455083710fcd2b4e30885710add2ade31d861e955f14141df4aa395d61b0c5878615161526ee36286c30a0619c23f0c7c90fc11fde00a8c8e8e4f1f243fb433f854a2aba091c6c715462c2c2ba8b0881b3046c0918b1d01b2120c02c832b067a07cc2b683391a4209943f340d982360164091832b067a07cc2b680670ab615642ab85550d8a1b0c2a48333163a002419f8727097e036405182b10ce61b44557472782362c7402c832b067a07cc2b5872713750cfe19f832b02f2028c0bd472782360164195833d03e62c7458986c7162215ac1b7872715f92aa62848b52954b2c6c69041238aae155436286c306660cac55286730ce20ac40918a02954b2a945738ab706660cac159811b163a016419e81f30a9a103c03385590aaa1b442878af3077e2a9a552c11b00b2152419e8339065612ec13281f3163a1f9c6904a698346195a4ddc6c7160e2c445898a6900ba341c4dd8aa50ae6006c57e4aa79632338a550caa715a62aa42b98aa0963b07a464c4b1b99c6124c67e4b1987f633ca555c56d06560ce4132856b06e212d45568aab1a0d2c5e5bb857515652afe3618041179215d455f49bf8a22029c2854045937e26f43628045137e19345a54b1586560ce413283331a4a32646908caf19e6095458a8cfd014e0ad463582a7137d2c5602286c509f22d2c5a4864d0c2645b2581c6c70d8a01045e1864d16e911563618454946f1b143618a37137a2dcc3258b709603318c6768aff8b3213fc1d84a378d8a1b0c51b8b6c95ef444c3fa4ae78d8615245734aa78d8e2a9a57acc99195e094c6254aed9976094c62a4ae7876a12f43194ae588f6181a08dc6c30aae1554362811b0ce219cc19580670ab6156419982b10246002256ec7e71a152ab65568c3d1686095c6464aa58d8e2a92569c5750aee2c02553cb17154e15e457f4ab9814605b4072411b823634942cd8ab715712a965898aa50aea2c4222ac455014a0ed4319411b8da234942cd811b0496193e8a38cae8237046c2b68ce31a4a193c36186330906166c03385590aaa31ac55c84b70a1e33f41df84fd08920fd48c3411b867a0cac0f68ac30ae2193c2b78c0f00ce156c2ac8555080e0efc03f811b00112b0e56185691a0d2b0e3688d251932166c6909163195d2abe3618afb15ee2ba430a8d2095571b1c5558b4f167215d459d4aad9686095412d8c3e95571b1c5568aaf0ae62aaa55dd173033d295e2ad80088c9f33cc3278a571576303a560c59d0d8a1b0c5878b0d0c9a192c8c94abb80ce0cf419581ed0a9a15b42048a9d0d8615241da8633097a029c5014ab99932312c65782a504a6451a55bc0a314051f9e36187e694af295c32747e78fce2adc30a861315d92ade36187e7008a185c58a4a9d82da01fa52bcd211a4a019c2ad85590012029c0518cfd09f232646258caf04b6125c8ff4a55a31e0682529cd271a0230246694a37977219345dd47bd8f7a154a509c6190cc1280e033855b0ab200224dfc6c5008a2cc43258b34937b196432980ca936f196c5d6864d1755193e2aa86c70d8a33cc2ce864f0b8e0f048958a028c9f1444199832b056e193c36886c70d8a)) (q (ReplayFast.packedGroup 6 0x444488b87790eba0e043da8b4e87172d540e580b316d22d2425a838b205a3cc412d87b920cd0e2e1c5837507ea1ed41d687750f8a16d42e88586969342b41c5837522220fd45a44b69a2221de45a78b4b871a2d2a5b3c7c513852d263bc8b4896ab2d542aa85570ad6444488b87790eba0e045a18b4e96ab0ddc1ca8b5496af2d34002856696ab0ddc1c68b4fa0ce40b455190b2969b17c422f4af9872a0dd2048c091009d1fc63f884488f9310b42f0471f8e3e111a36ec235228a089a08dc11b0e6107161cf91ca816702cc0e2824e8b670e541bb424f9fba079e0098e74838b1f240598647039619542a99111188e44e488b875d037606f42d981e703c60a4457c83af0b6e13a427d867d058a07d434f81c50c42095412782ab0dba00546638aae838b1f242a9913915f20eb41fa80b3087e120c2498015214e07142b5837895f3072c3e49111222e06ec0f481e10aa644e4059843f0b4e0f041e583c71b223854013808f00f601dc029805107ea0b841d881d709f60cd410a8f8b038a008c00f816d074603e23e4cfb701661bf23d5c0111cfd1bf600a902c816702cc3e046778d9e06ea33ac38706e907d633b855d0ce902ce0fa8647169a02cc7f4461f885e1022059c4930aa645a422484930caa44641b583fb1bea154c8b487ab1eca0fd48889117188e43fc8d784e90f923c1412d80c70342188430f819f088a134c05981e704fe1bf20fac43f0aa645a40fa81c5073e2be20fac1cb169a444488b81bb03d207842a99139087e124c24b8e1f1e76071424383c1075a0ebc1fa84fb03ea3e525a6c553227210fc0e2856b07162d2e1ba83f516931ed41d641c58b4e0e9c32381c496870f044cc438183960e025a0c38d06ed2cf60098e689677096c0d04b398e2e0c8259bc1e90341096612c824f04792cc68e58461160d2cbe5658368965b0f1c4b24b27a396136c2a847af8f5e3eba58dc1d711bd2c66132828701bd2be657c91ca9627073c1e58381870213a41d74381837a16dc1488380962345a489c8b0f89f61ad422383c108c20d72585c38d06e917fe31d85fe960f1eec2a94afd87f644d41d64afb86b20d741bd846106d246142224af988c21112579c2ad055e0d02576c6630acd2ba6172814e95cf1f9490c868a95bb1d6c39a4ad38456182a561c493092e3bf2501c46308ce39b2494cfdf08ca39da403c7ab0762120c1fa83788ffb13ec1ba837707ea120c1d8871f0f551fce0088eda8fe31c7c35a47df80221f7a3f4c2e30d391f7e00a8eaa8fbb119c11c8ba68fb700a41a180088fb318ec3e9c655188e187a37ec6fd01e11f463d6880c8f9307d450181e1052206fa3e3c1cf079616da3e0c7a51f6d1efe1fa83ac8f7745a422247b7875a0dec3dac3c106b102e605c80b3044a459c06347b3868a290a3d8c38d00411ebe0088e808f5713ec22447a987f60daa3d3cab10ead1e960088e888dfb14dc37e470f83021c3a37dc4d70df51e8e17891e081931af40644115830604523d0c6bd24391e7e35f920a8b1f134c2c740858a4202123b5c1810ed51e5e35e87968f331afc3cc45d38a3a174a375c6bd0dd51e7635f8b548f270a248d0474f850a098a322c6bf0c89190e35f86428c7f1afc31f41438302050a0a0c181028104f60c0813c827f060409f414583020512354c6bb0d511aae35d86aa8d4b1aec35246a78d761a9a320c6bf0c811a2635e8688811b06140464089830a02222ecc6c10bb103c60c180f081d7060c07540ed830603b2074c18301d103be0c180ee8d171af4345468f8d7a1a3a343c6bd0d0d1a3635e868c8bab1b042ea47178f5e1c5a39fc74f0e7d1c0e3a787028e031e8c38046f18f461bc23c5c7d30f151e163e987848f131fa43ce47458fd21d123c1c7fd0f411df63fe87828e971ff43a54769900e1e7a3b0c7c90fb51d763ef87c68eb71fc43ec47598fe21efa2a9c7bb0aa515163d885448eaf1eac2a247518f5215123a6c7a70a891d263d2854486431d6419047418eae0c82396c343223d059e0bf816682d305fc0b4416382fe058a045c185011505ae0bf816a876b168c1da46ef8d8a1bba392c6c50fa11c760c689288e37063439240d78316035a0afc2cb02bd0a760c2829c8ddb1b0491046d980ce2e5235bc28923450d661a18358814306340504149831205220a6c18902990eee1a383ba82f7061c0bd4177830e05da2f1c6c70bc5178636385e08bbf1b1c2ef435d86860d7222dc34908b5115e1a484568d6b16741d7435786860d5a1bbc34506ed0dce1a2837286eb0d141ba445d8692117222fc34908bd0ee61a383b8877f0d1c1df40f9831603e21dec34707791ace2d091708d3b1b1434e46b18d861ada34dc0a5221905d60c3817482f3061c0bc46998d861ad2312c6c30d6515ee36186b089e31b1434d44918d8a1a62243c34316810ffe0c586d887870b848dc43818cfa19e211ec3210a8a46fc3ad41c5838a08f47e180111d2908f65568ff4838b1bb40e28fc900223a6a0e2c1c5039b3f140088e96838b08f40e281cb220d07166398c770aa61eec3db87a30fbe1df43c9872d037606fc0e281cd23f2096412783210ea21d6c403875d0e921ec415584fb0892111c1d78491090e14741e18544847b079c0f48fcb0396154c3da87bb0f6e1ecc3f987a30fbe1fc43b0871d0f821f743be87930e5a) (q (ReplayFast.packedGroup 6 0x2c5e323803300ce17bc31b4b158c8e00cc3628cfb0a1613e45e345b78b322c545b385b6962b0f041e38b0b86b2332a57ac75b13852b060d4819c957f03e40104abd836a008a55ac06716152ace3638067245126ee225850a8cef167433b83ac8a7f26ec29f89bd157d26ee36386c5137626f43258b7f170615d455a49bb8d8a2c0c1da8575157a193455943b58d8a2f1c3268b76835f1b0c5e489bd17090356199832b035e0ed415840458be226ea019c651008a168406a8033068a019c36386c50ace171c1f08bda93cb118c583480587922592022c04517951f86047804e8da30a9465746b3868a153419e875501410ede90c874c80e71bb4374829c808b0ce419586d10c2209943f086d10d6600cc1a280d500ce01cc2b3859f06660cac15983b7195e0114152850b1666302431d8d1c8fc300cc1a280d500ce01cc2b3859f1a491b46019834501aa019c03985670b3e0ce419586d11a522e7c36c82628da33484019834501aa019c03985670b2203540198b9f04961b446548771854a451a368c0d500662e7c03386c30c5e120c125872919fa13e48ff8cae8d6700cc3b98d068c3b18743f091568cb74544112456f8766142a2acc64b0191035636286c70aba171c06a917919e511be152859b22c50ede64c824b0d8644a457a84b90c65035606a854d074e1034019806706ea11bc64240d5874e03541fa86c70d8a15741db85c688df00cc1c6865a81ab00cc03383750d8a1b1c2ae85c7071a153489783ec80671b1c03380330b0e1acc23786b30066338c64c80d5181e1534204912e81ab2a9c06a446f873e1dc206acb1d067d00ce3598bcb00e600cc67940738d8e1b142b0880517b500ce5e583430a9a1acc20480d50002156460780330eaa1acc553854d081201cc6928b1d158101ce36386c5067a0ccc2cf846e80671b1c36280730066167c402455981aa00046838ce31796153435984090d8a1ae419980590e5a00b45fd814d18d615bc58a801b003a32645a992011a4a279436885110ab228bc5bb8b7913ba27041fc83f70a4e04cc26c8bbc962b1b1c64c8b53240227943688511162e2dd22b7c6b319321b1c5a9920113ca1b442888b7516ee15cc5ac40d597960d0c35980d5181e0024553854d08120ccc1958be51a4a26fc159856e81ab2f2c2a686b3081244bc2a686b3081201fc1a180670d86152419c832b00122f945f4855d162a035413381770c5e2e0425e4b15937e019c361863116292fa619e86c70d8a0ccc2374be58b3a0d0c03386c70d8a1b0c2cf85c70b92159c1e081c10be217b467e8aa522121fc40de84e9052207d25edc6c70d8a0cf4199856108dd0f563be83d497a3192c89e4bcf99da33541be8cbc979744c466547718d8e1b142a6833d06661dc25e2c5a100560f841dd46b38d66168436386c522ee171a5dfc5a107752ef60c287570ea21b54088808b063e03c25ddc0a104360092548ca9101fa29025dcc30d02f12ed61c491ca976717c428380a708b92ec61838baf850e09925d6d21923a12eae80f81e91c192ea618182b09747004c74e4b9d83d240b25cace31172707a48254b918a0e029c5a64b8d84b637425c3c257045111a61a4846897030d248f9419b84aa066a5bdc25504492dce2318e8a96e3138c07c4b69843217825abd1110aa61de43b281a08e431f843904b55886a008a5a7ce151627004c6e34b1189260da2551d1b30d5526ce88885530ef245a41d6844507ea120c1b948079622154a3e3c4fb2222154c3bc9169100d1ede10f807a8cef19dc3bf47b58be2116c25385508eeb0c1c0f8475d8ce60c2c358472f8cf619c416c869c8c432d3c028461b814a39320d0c3fb034116d600a837180223aa21b2c0111da109b6397822684d324740f3c26d064a09a20d0c7b706cd03661519158816703640f380d901663f742f885b50aa61d94888875d0ef2445c4d980d91fd20d941b881a11bea15542ad872d162635ba1b2c0a7014a3d9478287751f9506862da80d913663fa463f8c830caa311c2a9876522221d743bc911706e237d40d085610e5a35bc0e783cb0f8e06f40dd83ad075e19f428c82c50522078c1fb83f909d207d45a6869f0906186c1b4862109aa09620d0c0d90b6a26cc7f485530eca0dc46fa8c85190217c432a90ff22221d743bc9117162635bc7e58255034207841b28b5515460d621b2c5f106f60d941b483f50906450422d80930f692d5622e835709d20f0435a4b4f85c2075a3bac25b22e902ce06c80b286cb0dec1b283b109061dd24d9c0d903ce03644d94b4b88ea472a4d9c0b30be2444488b87790eba3f746408c85169615545898d6f071a26cc8e58aa387ca1ed623885508eeb13a43ba40b381663ff22dacfb701b3005406c438184b609546e8437187f6448c1b584e909062d3206cc0b306e22a8c3da81cb0c221e948888553222e1de43ae8765037607840f4800d0702364470a90a7225e0fd41b583b101b2120c2748f31014a2d3222bc0ad01e10e060e585f1090e0f041d785b5070213a42e8855508ae0d542c347bf87820d723dad0ad0396444488b81bb03c21de482181e91c5200341cf8da30f6a1efc8974aa395461e925a4c0111c9d115e22e8457014a2d248e54aa380223b6c5518e9c9693137426047758be20d245ab438b80223a121b8cb55071615542ab856b06e2) (ReplayFast.packedGroup 6 0x6c2c3433f8e7633cc2a6840b0d721d7c19e832b03d600cc36386c50b6e0cfc5848b0d19be16ac33b475f954e303a39dc16119261b1c033858718e20e7c3fb472984a60892383d1e500a119de33b85a916111ae60b08d068d4b00b454e46a394d21622341c4b904c91a065bc80fd14a1197e57b865e8c7b0a9439d45fd896a117a2d2c6c70d8a26b22afc33d06720ccc195855f07962fc41e3855f806633141e48bf6823746f43a84041808216a40654065837e046c032444f94fe29cc06089d087f3192c54443f780560f7c1dd43b58b5a16ac5b043638b2a2592040c033067a0ccc0ed844f01010d4e19e83330066076c54f89b500be2b12150cd210e5233f20b0c35306c633cc019854d02c20fbc671833d066600cc0ed85950d8a1ae45fd8a7517be25940e782a107ee0fe456d855f15b105862a6840919e60d8c0b083b48abf19fc342863b0c7a1f4435243b599c60cf419583b50b2a26921dac3fb07690d4e1a98d1c86c700cc1a98d1319e616740b08cad0f7a0d8c39f8c29090600cc36286c304720894113824b05220a9415186331a3631945a2850703e90d8e019859d165e337a1a9ccf300660d4c66f83631812157c2d2803300ce1b0c2418707168916960198c0919f61b1457d83c106aa1fc430384f90bd2346a2afc35306c63024679859d239611840198cad006633ec0338be10aa62d143dd436380660d4c662801318510d4e0b0857100661b1c362854d0a920d4c1b18c0907d60e942af85ad0b5e2e3a2afc6c70d8a2e242d58b8a86c71b140b08cf306c6181c230859500ce1b0c2af862f09062b2c03385a517c20da466c45a586d2329a2afccf306c61b1430384610b2a33f45528b0686c70ccc19585e70bd217ac159850b0a9212ec1b143538a920ccc19583530bce17a42f584bb0a160acc1b1caa5146e34921a9c35318122f2a1a9c6c50c0e1184679859502c233f48888553222e1d7c8b481bd05220d8c66583c706a50d8e362860708c200cc03386c30686266c2b385a50abe111a0d7c61306c505862a681af081205841bd85710066338c6598d1119e6332c2ca835907820fbc2fe8637816634822fec0331a22165403386c3067a0cac2f6862f09062bf41dacc0f03da44ba0b0c1611a4906be679837f035e0dec1da8965165a0f0458545b7963a303a2d8c2570fa5157e27481f488a717b425f444f8396073c5f644438666009c016814c879b053c09243b587ea019c1ba42b7878e332a0d7c59519e505861bd80330d8e1b142a68647035e01041bf8593076a192c33f8161056e0f341f58b9b0a16110c89b8b3f19e9110e363854d00660fac5cd850b0082019c361844f137618bc5cc8613226e33da1e6d1cb08a60f348ab879108c20d2c604855f0906110c89b8ce88abf010403386c70d862edc3098707088e294a229c6470a1630241e6d13719e90ade01986c70a9a2f044c98ba1137e14441f787db07d505861da81af0082193432386c702c20f345be4161876a06bc020864b0c8e0ccc195816101f6144415b8b0282c30dec0d783c1076a0dfc1ac85930082058429b845300822f4465e445386fe15c41bd81af07820ed41ac804102c21a845a8867f0d8a15241e38bcf19ea1ca42f38ae482c30dfc1bd83c1076a0d640b085b109aa107434086b90e9a114c8ca855e8b632f5c1e38bd882c30584630455f8c8e0dec0d7837f00820ed432586810d06157c285867f0ae2019c36285b1078e2f3c67a85eb0c0e26ec1bb45b18a16010403386c70d8a1b0c65e8ccf079617ac3038143137618bc525861316a1157e1e086c7149a0d640a183cf079632f2229c37f076a1a0426a86b9083a1d2468787ad078219fc0d780410c961934323837b0d8e15242af84530a162c0c1ac810d16a22a54351861302ce2edc05d84be88a70ed41bf83c1035e0104325837b0d8e0ce41958453021a046454a82fd02ce0d6405d8b510c2a09ac5a3445387820dfc1da867f035e0104325864d0c8e0dec36386c516060d645a8861316de114c4dd860716d60d34667455f8fda191c01980670d8e1844320827b0abe142c08c83490bde24e431b455f8d8e0ce4199823f16550ed60d786470d8e1b14199832b076a142c5e189bd05662dfa226c181059a00fc8dd43c582ce1b5c2a243b58d8a1b1c0d78bcd132e0dec4ca837f0b26019c1da83c50ace17ac4e187c50b620f041ac8b510c7633d41e38cce878b157436286c7035e265c4ca80670ace191c01985a4876b1b143638997132a2c5a1bfc0331a2106be1bf80331a2215cc33f85a9035e19343258d1d0c8e0ccc19582b30c8e00cc2a68b5f076a0fac604850a835f191c019854d06660cac15083eb1a3a3024159850b035d0dfe67985730c8e0dec01986c50a9a16dc1bf85ad174a0fac8e583c50a162f1c27c8cfc878b11842a680330d8a2e941f585991812270c3ad85fd1a390dfe3628573133e2674679859906f600cc03386c3162a2d9c1bf8d170e5217bc66f85670c5e0df42418cc5239611341ac855f07822bf4605437f86f615cc6798b67006a2c542db82050d8a1b0c5e98599084600cc2a686a122ae17543b087d506fe2e941f591cb181211842fe8d1286ff1e1c0198bdd0d72174c2fe8d13181233141bf83c50f592d9e01986c50a9a0fbc5fb8b67174916de01985b71a212d9e1ac83c91989))))) (q (q (q (ReplayFast.packedGroup 6 0x111a3bfc4e109b60dda3bbc30b0c561ac2377c2df0ddd1dce017840707751dc634d85e30876008a3b7ce0d20fe0fec83a4761862205e23afc5f71e4d1c0e108806d01411b6633686248da30c3c35846c783ea19ec2f4869c86b7047c26e84db06b51b161ae835909c210ac08f46c386ea19bc1bc46b38e061dfa351c02f0b420eec2e483d90bc51a6e21b85e28d0310a420646778a062d32337c4dd048d197616b811923c919461c4811e8c9f085416a80d48c6f10b410985e28c67136c08f45e78b361dc22dbc50307791696181812102ed164e013808f142601442afc2e123c9154605284b70bde116a2a6c0ad099a03b22a4c2eb04e2474222ac5272432465434682a90285110e293803f0b5e050c3a9868c876b033c07c43b184f617dc320437f861618ac312434187ba2efa19ec2e30b8a13c219cc4dd09ca0382199c55b0b110cae28185f1077a000422e42bb87d20d6215ccf2108c63c6a019c033164d0ade01987b4854300cc579424780661dba122c0330cb9066e0198bf282c300cc3c9411f8066154206ac0330681032e15282a91cb1020615c83230575019e123832d0489010607a86b8806700cc04085e900823472022c0310561010602080330b46035419c832b04ca0114033811f0c76010401985a301aa19443bb8aee80cf047c02080330b4616dc0178067080e0efc5548c9880cf032c1bf8597008200cc2d180d50caa311c67184930eee2ada022c37f0b2e195488c80670d8e01142db8d070b0e0dec08f8c99008200bc06580330b462aa458883bf080e338a08fc0410066168c06a8d20808b0dfc2cb80410066168c06a80670d8e011464e86a31a15011602080330b46011406a80cb06fe165c8ab91450aa645a436285490ca21f9c24184bb02c232ac649811f088a2dec2fd8af082c3032c1bf85970caa43fc03386c70b121dcc0d189e51946066c64740cb808200cc2d1804519f9020602080330b461b143618333065619c43398509056100ce0408d250066115406585e71a4232bc15291631931032e6928161019600cc1508d1082c30ccc195808102c20acc2f382b71a4a00cc22a86c51a223474657867f054a2e0c36191470f7a092c39f8633044e120c2fc8b0682c334840b08615067a00cc69284550c9d058619e86c506660cac159816117050cf63688d2482c30adc692864b02c10ade040803319fa17ac68e8d111a4a32bc152867f06660cac0408cfd056617bc362833904ca1ddc59a42a18cfe34720edc6811531058601984551a421fd465740b381fe28d2040c37f1a4a020433f8d1d195e1b14304822b1a4a0a942c991488103349465782a506660cac159912100661b1419e81d715a101c61529148808301041bf816119e600cc19e83330542169403880030ac61d840eb86d90ebe015454f88cf079602ca038c5a5056e05841a28cf300120204013855f02c20d1403382b700120204016854d0ace0cf41998033004e076c221837f0b4a0a841d891f50d3601c433783b518d50ec60b082b7068a0024040802d067a0ccc019802703b60dfc2d2850d222a0ec22a6c6c50d860ccc19587ba816733cc1bf859501662ff2040c2b7054215340b08cf300661ecc3598a75010115360b080670542153420691f506561b1436183330f2116962a6803307de0a8415b86370cee169401387610ebe1f823e9c8c1117a16ac453463782c21534679837f0b2a019c2068379097218da150c2a118950ade1508cf306fe1654019854d0a921f4c1f787db0fd630fc0538c450fe20d7423e82b70fb91fc61508c130026310a3e9c7db000a0a8461f87d30fd70a845a98c3c8fbb02cc62947d3854233cc1bf859500ce1b0c2348c45182602cc62985ed0c621f4c15b824b09061f7462647db8d8a1b0c199832b014a028c3c842a199e60dfc15083c7078205844cc8cca88a70bf435542a18082058415084530906019c1bc83f519e60d8c1bf47d380ce1b0c8e142a1887e0a82229c0410176019c36185490fb6114c25f863104961f4a3edc0330a9a1f6c1f5816100ce2d02229c5490be2114a3edc16113322f2a020c0411a491f4e67e8c2d195e0adc3ee8d1c86a728f454680fd16b5020619e854d065610340f88c0f006615341f7837f19e60d4c04047d18b2a02ca1dac6c70d8a1f443e983b516b91f4e36386c5152216ac54780fd147d1f465668a0d01fa297a2afc9990abd1f164f48a61020229723ddc5f10f23143415881f48f0f112c28642a199e60dfc2ca816101660a823b0c6c50d8615842b186708ebf1b143618333065615842b1867302320ac237bc5610ac619c409086728d73023c0104677806615341f7872d07d5169601989da8a7f1b5438543b18d8e1b141d88ad515c616a457043b183821b1c362910b0b4901060b08ab300810eb62eb8ab10fd50ade03386c50ff5010602082b709d2191c19e833906660cac15981b50a7d0ade6798599226e33cc1d682b706fd0eb60b08b43138e33ca020c04107ea1bdc55a8160808300cc6828cf30b32191c3628333065619dc1d683b1160201041e584f9137a192c5fa8cf908d20acc49e46778ef233cc2cc9110867f0aa40df4161867e0ccc19e803303ae058467980670d8e153402c86510d72161c33b839f07d6284c2af8a9f158a26d456b873b83fe109c2eb86e9011519de03386c70b12) (ReplayFast.packedGroup 6 0x28c4297818702b211b435d818d1352109c4e584d906da05f43d6880d08a51a160be8ceb0c8a13b408d4603831a06244d48a31084e05f42a785710b0e19143f687ad08af145c28a8a29224e28aa0f9c15906da077e0fa8d2282b306240ae80ff0a9e0cec0ac85e1146105660ae80ff0312056450a818d135214bc4e5833106521ac434c861113a2136422b8519146a1a7433285f303be1e4c31386290fc628b45108d0f01861ed20acc15902ba14bc07f89cb03120cc419d83290d621a6430889d109b2115c28c8a350d3a19942f981df0f26189c0f986290fc628b402c8a211a1e030c0b5445782ba272c26c8281031a062407f89a9084e082c36081590a5e05f4198833b047a1eb43f686410be61a740eb8a1083bf0624436886b0662146428a8a351456180c34e4159831a06240ae80ff1352272c18b815902aa298451889d1084e1eea0aec1df0a9e0cec0ae845688a714ec229429d95ce19120aec18b03be27745bb84d905021a140c48a2f031a27040c38a8102fa082c213815d026e04d409c921482bb062c4ee818d1382061c540813b82b205543dd413782ba109c105823d064204dc09d86d3240e0a740a980ec82bb082c0ae815b02ae0c84369920714251a160ef854f06761b0422bc5e116e909f690386d309ae29120efc1870c921a1407e81df09b22a5a0efc1870d0a03f40c689b10c920cdc198845714b6081c13e8a61152a109c54b857503be485404680ad0dca29c48de8a250c89077e0c3818906620cec01a803903be1f1233fc27d040e0c843f886d31439115e0c3868501fa192422b8281152d115e34280fd030e115c1768a5314d5115e34280fd031a061c4d8854f0676115c10585e11529115e34280fd030e115c5388649031a26c40be89c50586042c08883210da629145458a4f152a2aac40183310cfe1a743028a511525115e0be868501fa2714161810b0222115c3244a51815e03c233fc68501fa0db40c3818906620cec33f8a990dd616ac0eb87c4949f153c19d85850bc929162128a3981e22876099808c938b061c35f8a968fe3081c3f880f08d0b0cc40c4868514a21a740c389fb05de19242a7833b149e0a0426c89c50bca293450e8a39058229145074a69806a0232522c3310676075a51cc189031a26ac10584d905021afc2f9817d06522aac3f78a72943b06240c689ab0676153c3428a510c92293c14084d9138a1794526820b0d7e061c4fd82ef06da05f4236853b052a2a8a4e2c189149e1afc198869d0be6061c4fd82ef031a26ac0be854f067615c432285e10fde29341058aab0582075c50746b7865219944e286b08d0b061c0c489fb05de06344d586490a9e0b14527828109b21adc3428571143a19f40fa84d905021af40be832915561fbc51c46858cfa0a0426c86b703ea1af40c4818d135605f42a7833b06521794526820b15560c843f786d3240e1a1451cca690c851a1640181890676153c2f28a4d0cfa07d41b681870ae628e434286890d1a18ec2fa85231a2a29141a985ed06aa469c33c468583120cec2a785e5149a1fbc0c689ab084e136414086bd030e27ec0be86850a8a056c0ab829d001603b2342c4d906521a14539c79314d3184435846b78d7a06240c689ab030e27ec1b6817d0a9e0cec1948d190d6e1894236853b14d215c42f28a4d04162a8a534c187031227ec29d86bd031a26ac0be8a61149a082c2138aab047a1fbc342864494c3153c19d85e08d6f1af40c4818d135605f42a786110d6e15c432187ef15562876101820b141e2da452646b78c220db468c86bd031206344d5817d0a9e0cec2f28d0d149a082c2ba85ab1556281c50787ef0c820ec42f986b71439297e0c6818b00410db619486470d320db2519c7510f12128250fc18d030e26bc1058a8293a3061c0c48a8501fe28ca059c187031202ca4e5c1870312062c4e580ff13a1284e14e813301d9274e52780fd152d19fe07e8527153119260c381890316274c07e89cc86db0cc432384f1031a061c0c4854f08da284c50189c106da080c1058a1f16d22dd21b6c189145e0cc432384f116f2149c1688187150214ec17e86bb02fa153c19d8a5d06422aac40787ef232e297c5ba85e50ae22ddc0c48a2f0662191c2788b790a4e19240c38a810a76062c4ee818d13821aec0be861309b22db43d68645084a106c33f8b59035e2d941b68cdc94bf05f40c589dd031a2704213823d09b22dda52ec18b13ba0a045bb4a5386760ca40f64a4b811628fe36a8740946f02f41398b3902d5284e0c381890cb219340ed4a03830e062432580b381662a1a0f9c30f03e507760ee8e3e9253280c4944a0d996a08dc64449e981b605da4f2c04d029d276e23b811e938f0f741de49bf86ee10ac1bc49bd85b608fa4ddc2e3041a07524dac5ed0b3e19ea4d6c3bd08520efa4d2c59f0bd21a4433c499f885a178a4cdc1d9119d0d6e8e5843106b51cbe2d1872e932f10a42f88b4d0c661172341c337030e0ca40c580dd0d06037a3fdc49504a645b23fbc18d030e101c03c47f586f600823f8c11102151fae29d82fd02d11f9e168868a8a7f050c29f80888e0710bc381455d8aba0b6c16f85cc83bb36d40a98e5483b3076419781dc8fbb009400f84dd0872047a3edc20b084e175a3ddc28109b203bc8be808a8f6b016c17c816a8f270a04320479189fa)) (q (ReplayFast.packedGroup 6 0xca42c086b104861a6218fc187031227bc0c689af0a9e0cec18f85e315050c7e0be8299884e092634285448273061c446888b026a0564194852914fe1ac434c86230c4e167c09c41db8a9e0cec2f1413b826a04a40c3813b01fe0404542413b826a04ec09441458492286a09dc1870312274408189fe826b1b1c09a8145031206344d58207140e0c7c0c389fb0316273419484d9027603bc05d80bd0e9e288a09dc135028a27140ed8189031a26ac1018a0f02b204a4517820b0e0a170c51e85230636169c37a921902761a320adc15302b6456c0774145831204d40a28059030e27ec0c689ab00b613cc50c427d89b20a043a34157822203ba0a2c145031204d45178129030e27ec177818b139a06344d5817d02ae191c14c836d08da1aec13e415782ae1b1c0c4818d026a26ac0a2818713f6062c4e6833706521eec05d80bd04ce288a0abc189031a04d44d5814501161b848d88a2f030e27ec177818b139a04a430886c70f7602f405f815714462924354862b08d909f63638281149504ee3238329030e062409481db026a04ec5174145831204d4517818713f60bbc0c589cd031a26ac09481590b4e05f42a185410842109c1a987050b8616fc0ed8a1104fa1a344018145155509f6094818703120ca4323813b8c9a04de34c846c826b04a409a813b04fa0a7c09b427d831a061c094813501fa26c40ac81890d821af43828a990b7e1704546805700762f5209dc18d030e04a409a80fd136205640c483290406082c3e287050b76170409d86990d6205762f68678827706340c38129026a03f44d8820b0e0a05640c482030f8a17040ed81f502ba0a8c65c4137825204d432489eb025204d43248145031a061c094813501fa26c4161864902fa1d048e88321156209f409b867f025204d407e818714b62a2c0ac85a70a9e0cec2ea87050b0a178a09cc6290cf104de0c68187025204d407e89b1058605642d381890842109c1a987050b7e170c0ed87c50072115209ac18b13ba1b1c26c86bf14ba04d40c689c1030e2a04094817d02722dd41058427027604da09cc187150224d449b812902b206242a7833b065204e417e846d0bc61a6436d86b0848717b48cf41398316277436384d914ba04e409a818d138205640be854f0676090c385c5710bc5090e35f85a70f4219145bc87ef0b822aac1018ace8273062c4ee8139028b0a043634139866217cc0c589dd066e04e405681448273062c4ee89eb031a270409c8acf0072080c0c589dd0486150490a4243831a27040c589dd02722b3c01c8135182104e62f98337066204e40ed86c70bee05161218b24827304d40c689c1031627740ac85c10b8a2dd45ad803b0a4a04e4385814513ea02b459249f5866e0cc41214139831a2704213820b02b2169c55885d4826b04a40ac831906360b3409c813505a22b3c5bc85c116ea06344e084270316277490a89eb89b21b1a4e9c68f08420eda316c20b084e18b24e2c189031a26ac517812902b2080c1058a0f0b821c12436c5bf14051e9e21387a70dd91fc6210803b0e9a1df41e94705830e062452680fd15291b1e09486c716ed076e09481870312076a372c54b066e0cc405780ad048611f459146c7830e06244e946b780560ef2332c3e9133118a62cf8aec8c0717bc259845e89eb185452a44f386760ca40f84457841617521fcc5a100560f841de436d86521a6214ac7690e0907ce28c86530a01077e14084d923d905760ae86530c9a2a6a0aec3f9150104a60c38189025231a20acc187031204a46348187031205740ac81030202062c4e4832903be07cc35886270c52038c4fc89ed018231220f9c1df0aaa0db419886c71a45077e1b68331052a1a740ef818902ba0564081818702020cc434e8a01058a14640f9818d134e29844fe842704161b041b6817d0a9e0ca4358869908ae17b433c874d0eae168c90c86d50d1a16a44f98a6907dd115e0c481870316115c4e4429583e606240ae8159020606340c38101134e29844fe84270d82062c4e4836d02fa17cc14a8a010a320b1434588010f5a115e26c89fe852b07cc0c4815d02b2040c0c681870202269c53089fd084e082c360885f0316272442e817d066213c42f484570c0a27fc4fb85670502136428a86650f5a11b417882950641115e0f9818902ba0564081818d030e04044d38a6113fa082c360818b13920db40be89eb057e09e422b846d05e22a8a22bc189030e0cc427885e910be2174332856683e705740ac81030312061c080885f10ba0ca4294852d09ea13cc29589f908da115c4fa4159831a061c2a7833b02b226bc0f984270bc22a0a0f9c54f067617840ae89cb13a213640be8187031205644f7851b03e6180c236852d0dc9180e0ae89cb13a2136414081f3030e06240ac89ef0a3606344d7817d0a9e0cec30185450bc21ada372c545050206344d786b7943e1a169088b211471180e0ae818702b214a427a84f30a5629fc53d81871116223419484578d621a64313862308ae168c2b344578a9e10242598ce683e7061c0ac888b111a0db40c483310a9e0cec36086bb0d7a2f8c541846d150e179435b869c82b305744e8833103e613c40ac86c70b46155434e85f3031a06240ae80ff135229845188427030e11b435d852f1396153c14084d90c061a142b98a2708ae06240ae80ff14c2) (q (ReplayFast.packedGroup 6 0x4ee21380890dd2115a09cc20d03d504de0ff85d6826b0cd4197823e825303bc12f87430de504561eb835908560eea059c2810c8500de0c3818906520564094811508da00dc34c86b10b3e057201bc187031204a408a846d026a00dc081810102b204dc059852913f204e442e885f0c520db209cc3290c4e1ac209bc64706d902ce0948037053e061c0c48129022a11b409d8135006e04040c5810313920a0426c885d031a269c42f86bf02b2169c2a5817d0a9e0ca409b81390f8a0b0405985190a2e145450089f313ee16fc4fe862d0ae215cc4f886990d620d54314856d074902ce40185a7030e05f40c485450d1a02cc5004139831206340c389a702fa04e42a28421084e27cc2e189fc8273061c0c48144826f04ec0948135006e04040c3818b0312040c4e48281031a269c35f815902fa04e43e28137028b146428b8a010b8a27ca09bc1290312061c09a8037020605f409d86bf020206344d3818b13920a0409c87c509b205642d38337067604dc50080b30eae2ac42e089fd0f4e090c2b881b513cd04e61608203155504de09d8129026a00dc08081870316062408189c9050213640c689a70d7e05642d3817d058a1a3455588010416080c3d689fd0f8a10842e189f2822b04ec0948135006e04040c3818b0312040c4e4828109b206344d386bf02b2169c0be86590a5a0bc408a8a010a320b14346880110061eb45558421084e080c4f989fd0b861f1208ac03705e204d42968659027604a408081870316062408189c9050206344d386bf02b205f408a851713e616fc2e289fd0f8a082c1608aa2822b05640948135006e040408180b305e214b432c813b030e062c0c489c90502136435f833702fa0ca43a485452362484435486110c2a27b407780bb04cd02ce0c4818d030e269c210842713e616fc4fe403782761afc09a812902b2169c0c6818702fa06244e584d9050200dc2f989a5022a03fc28d89af06da11b42968139084a092409b87ad0636080c400868f0f8a17040594139826a061c0c4812902b200dc4d2811501fe222c446836d08da14b40c689af0a3617cc09d89cb09b21afc2d3817d14ee04e41e0842100761fc43d684ff09f60ea41d587ed10022ffc6818a7b0f261a1c02b85eb035e02cc2de856706de339209cc1350252045407f81870312056401b89a506da11b4296851b0be604ec4e5828109b21afc2d3854f067629e409b85bf01661c2c3d04137830e06344d7817d1506287c14c4115830e06240948159006e26941b6846d026a27bc297818d135217cc09d89cb0502136435f85a702fa045409b8a3102720c6c1018a0b0b86170451489d3016504e60c4817d139606344d4818713de14bc09b8a3105fa056c210813910da28a209bc20b084e056a08ac1890252056401b89a5026a272c28c851509de02cc5158605143602c46194037827604a409a89cb0502136435f8159031a05f40c481150a5e03fc4d481371462082c21380371416056c28c851701661714514403782b204a409a8145022a03fc0c4851714521454515818d135204dc5188427041604ec4e5828109b2169c0aa815301de1be436a8037011905560c681891352109c105854b01161b4c3ea86ed0ae612041aa8a26828b06340c481350252045407f89a9026e28c4213820b0a5e04ec4e5828109b21afc0be815a826f062409a8129022a03fc297813b1396136435f8159030e05f4194831f02aa15143d68b211002051450581f5145216fc0ed81370165051618f81890b4e0cdc19885c101661e740a241f5831a06244d48203007a02320edc31f0b4e06242e185bf14221a340594155826a04a408a80ff03120554502818d13521094513858503b505560ac8129026a03fc18f818d031226a4297813b13960a0426c86bf030e05f419481f5084228a42df80b302aa04de323864b026d055607f8189031a26a40be89cb0a5e0c7c0fa8421145216fc05985c31422081c2d381390d1a05540ab87fe863f062428c8517016616fc51441f5840e056e0ad85451642022a09cc18d031226a42d3817d0a82108451485c30b7e28440598aab10061a3208ac13b025204d44e5828102b2152c0c68187031226bc4f7813908da04541a98421084e29e454185c30b7e1f140fa82cd00722ffc2c783e9090229f209cc187027229640c689af027604d4094815906520c7c210842714f22a0c35886990b7216fc0ae431f9396061c0c689af040e06244f7851b111a222c14084d90d7e169c0be833106521a1440187d70a8a13dc37580b30922198c1218a8303b6467c2b486b0848715d43764139830e2234445818d135e04a40ac81890a9e0cec09c8a1f04061f142e18a790842045412185e2827304d40c3818913de146c0c689af027604a44e5828109b21afc0ac85a702fa04e4236852d049229dc18f8353022a1084213841b14f22a0c53d85c30b7e18dc3e280b314ca0b3434682fb175904560948135030e062423683530a5a27bc28d813b1396136435f81590b4e152c19b817d06620ca40c587ad10021bac05984910b3e26d433d85f10dca045405d8267097e113a1a9c3310c8e1244501431f830e06344d7817d0ae216141a94249884a092209cc135030e06244f7851b111a222c0c689af027604a44e5828109b21afc0ac85a702fa04e418f857104860d4e3d38a828487) (ReplayFast.packedGroup 6 0x124c4cb46858d0a1b1a57cd1b51e112bde82c8f7309fe40f2530ca6120923dbc27f903a94c3298427e84f91ed929865308f7695e70ecc2884af19ee6054c78b4aef95de40a481784671cfd2bbe5778b731d092bbe2358465208912fe26184bf09ba0dd2576c17700ed2b8615f8ae095cb10ec2f14ae38c2e3c22570c277155d2b7610f80a095b7136c36d4ad9885e0dd256bc96113362b562d5895c95a30c2413249c78c1218d416e89c6959f02041598303024d2b36169823e9597019c47d48ff91fe240c1b08906958b07444664ab78ab6161a55ac3df06b12ace0f49042955323cc46285ab11ed153617a854c939f167486c49cb9396273a18fc5a3063d0d6e1ad835c82cb166c0b2471f8b2e1c7a532c59714c928762b68a1c93d3003c4f4433f8b360cfa09bc419026d287e0188a1e939300c44e445b38ad616ca52bc347005e295a553c28b04812a960f388e2953f0d1488f4a9d802634f23b9c3470ee52a6e16a82b094af295c3614a9989f6438a54bc015201d2a56203837895271a448d54a918d221722547c59d1d95287e2d18a1e9393168c4e44a8d86fa06a420f4a8b89b618d2062c17f03060312543c433150d2a262c68a87843a1782542ce5b0146391a541c0131cf516862d085e086a3167427d835122492a0627e90c094ff1a442e3435186a244da53ec599213929ce0098a7294f70a141324a7986221ac253bc0250042086c0da4a7584ae125c5d34a73802a39d2538d1ad22fd29ae1518a6a94df0e4c1b94a6b84aa2862534c50d006d29962cd90f48e3f166c2ce90da8c4713ec38f86228b7315b450944a58f36129215ac32906620ad42dc4a6189f6410252ecf570b323d0a52dc59d1e8529668f586409463095c5184a539e2e028c7b94a51846e196a527ced5014e398a526c60705be08fa525c5a3077d1d3e24b874f170d29268cb8a4582d628f636b880e8ee7168c8d24249849219bc3b9463d83d218f251cc47b0c1528de1528f76942718d4509862e946b0c1435847a38b461e8a518cef504a63dd2517c0111ebd1d6e11c8fea8e6b1cd43ad85fe84fb1afc13e49f9802a27e2516ced5014a393a1c1c25b1d41045e3218117070528ae11c865a87cf0f9c08f4a29839606ea513c4b306f128562cb8a14944b101408f46b58a120fe2359c6b50d6604224ebc9d7045106be0d7802294470c9c0eb4a2183d22b0250fc509077928762568a1b87260dda2d8c63b092e16c2361c773080e09243614a1983d21b2250ac1cb1351284e1858698942316545834a0f9e3602948314a0b802a41824f7c01313dd1ea618181768dbf0fec36f87a8940f3f5c0528efa940b3bfc0518f60940739140528ea88c37186c76846ed8b3a1bb2500c0b313ff482407749fd9d8a029472449fb9d8a029c72e49f99c7e029473849f7802a279a4f9c0e713e527d60088d4493e70dec01249f1801a004469f49ed801a27b24f7cd6513d300344f449ed802235024f5c23b212927a60058e6c82bb086c0ae49e7801e004c69d49e5a422200a4eecd37014634e24ecc2351a99175e2eb915f1349275e08487010e79274e27084e30d711b9611c86e493a307a48fb49c193823efa4e7ceaf00223f7a4e6c0151679272e00a80131ced0dc61b88fd6939314241df49c7850608fa4e2c0151383004474849b58b2e072c151914293633e3c151906c934b06a44d249af8b2e1bb24d5ce43014639624d4c2a30379269e0518e54934b094c0cf499784aa107a49bce4d01463982436cf0501463d9242fc0151d4d1fde04787f68fff075c3d347f78d7205f60be80228fe31a7433c47e78cfa19c23ebc30d02ed1f1600a87c482b7056c6f647c5802236ea3ddc4db08f51e9e8f2804e8f4700ac390811f08020eea3cfc219043e014a3c9c2db03ad1e360c4818d009d120626d84808ed70b4c120474fa2d611123a3c09b00a51d0e1d080228e530bfc06a472187b6047a385c38f00411c16192817a8df70b5c8f246ed8546454a375c59d1c4d1b9615182268db726b408f46d98a8e1202363cb1f14da02fc4eb46c58a461eb2342c68514de02f44ec468f9ba20a8c6e64685818603044e7467f80a20b8402946638902116a330c30d02f5194611b8e388c5b18b46e482351c1d192618786988c6f1b5c3f7462d846e08ec6dc460195ba1802314c4df0049189e27d82a322f5188e27d83ae8bfb1e3406345b78352096c0cf8721156d16062db85811c5516de23185b68bdb08dc5bd431f8a060c7c4cb83be8baf08dc39445bd84521984125869f0c7116ee15384fd22d916e628780368b6f11ac6e0458f8262070402a458188c611946e4454d830628da13ec18304f9077e0c181de889b1494226454983061bea2a1c52d0f450d6e1a1835a8a830afc2a4451b870e194227bc6c5077513ce0c1879e82ab10a40aa413b841604ea277c2790a99110e167844288db1af43b543d1882a0f42059c4d90165115e213845688ab15a42c3444f8ad216221dac5270fcd0eae2d089c686db13643c94353814a17f2195c28707690c7e2d185b68637168c195429f8a4e1baa14cc3070e9d099e18489e884bf0b844f24249805e1fda121c56b15f1081e188862483eb0c440bd41db860a1b620d7c0090042028c0bec28d01f1057621780a082b7004c6da415987ba26620aac42b06b10516193833504c5)))) (q (q (ReplayFast.packedGroup 6 0xb540ea4b7d8006005c0284b7996f208d411d909096f33b7411b8e9896ef02d40784b1184f61e742fb8b108b830b8c2e08b758432075a4f5cb75046a27aa5bace9b046e3b825b9cea3046e3ba25b7c1ed11c12b3e0028003159d2db610681ec96d707246bd460d8ac6183474547e180061f823a9c75307692da6002800305a62b3a5b3cb671b160a8c6af4b6785520a946ac4b65839635941e38d6896bf0a8c6c24b5d925a258c326870d039e2d7a386cb5d0392402a190c3210e1a05025b0c93d0b5e24b25afc1cb1ae92d766d782a51b092c0e49e893b0bea24c2575c875069a21c256dc1c90396356a56cc8d3007e255a534c0390076233a533c56103b2171c10c81d494c701ac2064a5f8a56289620a8b26942f07247ed83c91fe528266c780151ad9276e7288e8b04a63a7a361c5630ab61dfc46989d509ba137c25784ad11b60dd441d81e70d86232427b8021043606d4192828902f6231c30588830bf202d405e8e5093ab156c50d46c3880a047c2ad877f176a234c2b086c3048a137c25784ad119a236c41d81e7119213dc01086b9043601ac1f685e31106233c46c80bd069a15cc79749cf84fe15d432149b9881a0fe43e449438416022a4a0c16d01bd1fd609382d705651f7617291e4872f10a41cb83588f470d6421480328f1b144422f45eb8bd61dce23a86da8e5307a40324721907e1e6447a470b8ab60e3c56c870a8e13168c36146db86b6116a0ced18f03391b2e4a089430acd00de01b8ada8d0700dc36d4633806e18ca337c0370e51193e01b8b0287cf00dc1f34583806e28922b4c0370f450c7e01b831e8a9f00dc390451b806e276a27bc0370fb90dbe01b866e86b700dc1ad433b806e193a19bc0370a350ca601b84f6806700dc01942b7806e0ada150c0370541091e01b8246848b00dc122419b806e066a0ddc03723e1058601b8160823f00dc08f40d5806e03520cbc387031b0f5c1ac418b806e18cc1b9418984321a6a0c3c037071a12d41b98377030e472c2148471023d061e1b7835881571934064407d8b2e273a01bc58316ca06240c6870900fa1e340138c0d192e2d940cb8583031a0624384807d0f1a471401381bb030e153c19d8329031607ac01b840d03d20cdc5b58a6713aa285c0a980ab18290cde5b2826b8ada12cc5a0403786760ca42c18b6503120634384807d0f1a009c0f581bb006e0cdc2a7826b081a07a42b4825b1a3d065e5b28189031a160c384807d238a065a2c1cc2b00162fe2198c1e9118906ee01b8c4882c71b9c0b14197831a06243848a6881c706a40cb4037806e2bac0718c8b0d0606ec65241338d621cba022c6910c1100de0998037030e06241988329056201145b34569831a061c4dc42b596d21cca099c13301460ad403e80e318ea06340c491c5001a2fba15ac5050a122d72099c0e3031a062415a8a6902661c245af8ca08267038c5f782b50a1e04cc0e48c748267038c63a80e317de29a42d1834706620cec0ea80e318b20cdc0c48331183608fc0998a0910c608ec65885e9066e063419d818b003e297c2c181b481c7038c15ac0a5066e061c194818b01ba0ad406f404586620ca402243a587ba0d6215ac4b704c9018e36580628377061c0c580dd01be092c24181ba81c7038c53181870316028c06e80df0906092c0dd8c9681c7038c19b818d0676062c00f8021073e06d2071c2b5030e062c07183a516c203722a5c5750f310e960c58187056a038c06f848301ba092c531833106520ac401b84e90fea06ec8b682a318ad038e531835f074a038c2b4877281c7152c19b81870652062c25d826501c50e962a58a6306be06342a7818b074a00823b9c0050ee5298e5318ce096c30cdc194826496bb0ad40c3818906620ca45b082b3006204923fac1870316037406f824b090612e46488cd7037706340c581bb003d1dce3b98aea883f07a432b41bb831a062c0d187f5083d01f653181c100fa1674678407d80fa2dac6708b5d031a062c0dd872b22321fd41b34b6b99c20fec6784b69a2022cda03ec18d030e153c204833b065207b403e8c0c96cf028c0934aeb814a2d9a531c18d031630ac00987b1199126e657589b900ba298a534c331065229a25b0c50b16c12d9e1988329014629a25b2cb5f18f200446104a69856229a25b0c03706620ca41594b5f802a32025aec1e9192d2d6e14680d696b32d4407c4b53805e01fa5a8c4df09c6116a5a3c35d07492d1615482a51eb92d0e1928323047d2cfe18480e102e92cf616f8490967303840bb4b358cd2081a596c28b01f12cae299864d0d5247643454a8186b211ea27cc4f91f222a0485e44f989f2431c27f8f9289f313ec27c8f98964f0ea428b874d0f061402420c30703d920f618487ef819e05ea3e6c849107a210400441ad835a1f343f74b25850e033c1314b23841e07b2420c83b036e20fa41ec83d036e2102424c84710920022590c2e103a92c7e21a83ec963b085c0ea48999132225c0044891911e2244004488d9116223400441f1842207c258bc2d705611c76023871c962b01240a64b11a4361912082c4fb02092c3634c862e95bb10ec56e4b0b961632fc611846b19fd2c2e5858c1f08ce3332585c46308ca30ba584c2dd047d2c0e17080d5042a085c00f4b0185ba053a4cbc2f902d11ca6141872884db0a8c13689a88d8f) (ReplayFast.packedGroup 6 0x13841ae4ccf93b208e411b8d3a94e300cc1bb479189fa29c43c84ccd85162dc24e6c9cd0f571eac7d64027804e023c5764841841e2102665c69107dd06263488359152606242e347d780f21f5c03d45eb800217aa664cfff04723f124f2ce4713ca394a235c46b1ca23ccc2328f4888d72ca4725846b1e592e5e7838ef9047238fa594c46708c6391256fc79b0de51ab630c86ac95932b2456f82c716512b2616782cb15912dde1b0805d1c4127962498e4a82bf2ddc4f2815e948f0b2452349df88da0b2405b89df148f09e4043446d8bf602dc2364a418a6632fa51dca471476147c2908a409477291c51d8527172d291e28e85230a4a291a663c2ad0ce5331610f8ae4998708d411d8f26997f1aec8f147cb85f21f2a056c0ad015e241265ec21d036932ee44187b5103132e66058e4296ef134c5bb4c65865e053a551c41d0a3a31923c2c6bb15451d5e28e84cf0eae1e142e94cb7a1e23b6c23390e499673a5c74f84631d2132c67388ed7046e3a5a356c2f70d59321664284a093b335c44ec8d86995f366c0e58d6898eb0bf435447538ea631d2656c54709791a5e219811e8c1f0f5c08f455d8d2e181c2ae860e868300bc28d840306812bd631883050d3117fe57a85fe805700ac1a380090abe158421783ba8abf01442af8052995704d42774ca9885610e403c4ca788060eea652c0f501c104160c0817f0209328e271811e994310d44cc4c9f8ab60ddc4df8339023d01c62cd807080af015c2e691e70fb9327621a85ca8123009c0484c9b8b3a451a64cc547081506863b291390341325e2b684b308b61d2e4df877f023d150611a908908ca41a2155c2bf044215043a582aa960b1394271854723960fb2337c301067515a634c86b1081e1034256856889df0b4c3374141815a0b242778b050281325633391c28b6710a408f43978b66071412184db072e047a5bdc3df13311cd611c873516f5324e1f4848699230c8c19781ea991f17bc22d84a9023d3236097812705ae053a645cbc507c20e940aa835d1913138408f4c87850609941918240990b1e244044c8384c218d2640c3a1004131fe0938c47025931f61978335048131ee2578a1a86c70fec1b14037806e117263cc9bf037531de188817698af14cc62b4c458a663112089c1830a4202bc0894c618bf23182524c06b03e906b62ba81ad139d1f2e29d8061149104de09b806105f21f2a63ac52705a2050a639c0af0a4204fa638c2f50a7205aa637cc0b185e3902636c30f0c4931ae11a82391ecd31a62e389bb0b951f6e16c80d48b431f6c3748942876f16841d985cc853f060429383b7053d161610e85850d353196267834d236d318e1728b1487370e6c8e54c6184f6191262ec32f06461a6434a85e098b70bbc0b44c598b7e178262bc6130d512b6e56d8d57039e3d8a045c05b03fa022a62ac0bd17ef09cc07744d189a22fda626c17f083601746264c53888214a45194c4d8a721142625c0fd0a6a1132624c22b08c217e4307834d016e3aba623c30302f514fe0678176862f0c5c18a853e988b18643544943884e250a621cc431fce073c6b34c43839607246cc4b7784f22dda61fc6e7186930f626f811e986f10a48e64c35817e03ba2e7c3c10b5e0d342e783571b1d0eae1a083ab03360e92619c471023d0ca61ef8328986310ac08f4c2f84ae471a616cc2b03522de2615d055046e407a60cc56100060efc4b58c190edd1f3600280030f9930a615f82cb12791f2e3e5816a984f007c21c8024984b017c7004c239e4a3c5c12a8c1c9843095460fcf1d09263c8260ecf291e1208dc7ac4c1b928a10e44134b5d919e2d744b04c19923e24241108934982f0ea40f9413d859204f260ac4d309ae251a609cae50b8d303e07e8eee981b22a40c788c49817094c12a8e52981323441b088d4980f301c48e80bd1135301e05f80c1111121ce437887706c221ca602c0b5015a21d2601ca731d4930067888f1909263c525ffc0bd1e2d2ff6464804710d12b1e16182cd05922b1a14dc29b0a760a8c1528a3d82ce28f43544bfb8d8208245574bf98a6a14ec4c44bf78bf209ec3204bf581ca2fce06f8bf185fe2eba5f7c49521cd1fd6002800301020c043fa4bed8dc63c225f5ca3d232d2f762b1800517b92fa62ad8377095e160a5f2c135168607b25f1c287061609925f0c4db09562ecc0bb4bdf923a0d8448a4bdd89c2137422d4bdb87d20d725d8c00501be2ec40724bd99e12004472946e3802a3cd2346c4210a46022434692190dc52f5e0f4813a97ab000c00b828d01ea06d408f82150852014a5e9c5c3009607625e8c0b7016a20d25e7c0030ac20f6c1dd842f00a12e3e5c788c6979b26744be85f9121d29362b18067051629325e5c55b086210cc2c34bc994e639b2571c00501c225ec4ba8851123603045714bc7917a22fc2b988b0978725bc1b0894e967f2cfc0bc4bc185b20aca5dfcfc9201208e47394bbd840e0c4425b8176976f24a44ab4bb59ce6073c69d4b45968a2ed2494c9291fae3ffc2358e70976b3f441518f689713000c0ec82d517112e9615182a5174300447334b9f847634fa5cdc5a703a20f2c4cd4b9989fe2e2a5c7c8d3016e218a5c5c2a912692e26028821703ad2e1e3988701020d2e16001835d00aa363c6d5846b1a911e8626982810bea1e825c1c21516ff)) (q (ReplayFast.packedGroup 6 0x1433542098386342c00282090c0219ae06f81e320e9122e78e825b203108264c481c31a160014104848b0c022ec407280df11de0a1c671826512660c8c193811f036e23540eb81d5178a100c5d5460184ee2622245c277055f001415742099312070c6858005041209dc157c0f501bd09de0f3891d0c2a2612134cb8d1bf9082610481ef041226240e181a517f2342c323827705fa37f4229880d0e2e05ac05d825b04d109de0d2820911de0d7c030841112d108260e18d0b023e000c654894904120fd403c843506b225641a790668413000c654894912d20dac214842f0ece0d644ac807723220d3c0f08bb11e362cec80b41c39a16070c10442299f9e0054006906b156a3622104cfcf00223a820f1c55b0411070e68581c303c508261bb84e51a29078e1048e790026078c7f04209802a004475881e386ba472c1ce8246838706945fc8563000a158432381c3045219cc0f180e5124e247463a880d101e46c438b89130536338466688fb057e0bf435d817f05461fac02c8b7104de0a348e48aab03ca0822116c2370c81078e2b08563045219ec2748673038611840d28d0b000a191c0f380bb1762037c143826505d20c8c19381e3045a0a8c49f88e503d22912116c67d1f760a8c66a905b0d22414c0eb81cb1195078e5fc817f147a059c4c488f9127e26843898d0f0d7e132c8de87890942111c3ca873f044a0afc13d8aaf0c82078c11b8fba8453342c0028bf50522070c0d28bf902fe342c32381e7124e247435d82fd18ea203440787170916338466688fb04521fac50c80591f763dd41168231055e2aac0fb81e503d6238a114c1c31a16079c0d2891d19c2333447d82291f7608d47464229834a054c68581e7124e0bf45fc817f0c8e1b240f081e303ce08a439b90ff033e000c13b81930f0a37e415e82c9058e01dc4648bfd1639122e5fc81e7124e31d4406871705fa3c6451e816b01f601640f486b311c5070e0d2817f1a16001412582f501ca19ac4c480c31e320934362860101f626dc46f81c3183a122c48841c39e12072c0e18c510c8e17cc3f389a3059e2eb434449b79e32000c16a8a9b064e0c040ea88f903d226dc6ed47e79e120b6434882b11ea20c9c0e58b1a8c030a444c4846117f23bd40b38b910e263d2c8de86010be628344d046019e12158c2b08f59183a45ec30084e90fcd1b162b185610ce624fc1108bf3122119ae2308bf90ac615843238c75101246f43358f191e1228f4362824d053619cc499867d19aa24ec506c4cb0c8119ae05e80c304a6214c7dd8ccd0cd6241a362cbf918ea203438b82f51e323c2451e816b01f601640f4848b0d6619ac47046b386023244158448b85a60ac4192823e834b342c323889b114a28340f3888905ee31144048111034a20dc60384cd17ed069668588a517e2225c5068c570916226c32381e711120bdc622880f0c321aec66688870d66079c4448271189e3c6478482311556078c0e181a5110a220c440828d0cdd1ace44d81e7111218641298fbb0cd708d4637448b8522226c32381e711120bdc622880d0c321aec2998005196a3ca4603883709c6345483c84950916344c5c88677169a047c7c3908109d219ac20986b30d8a228a62bc89b0c8e22946858a0d03ce222417b8c45101e18645f888970d76158c00280030ac219cc4468c57180e20dc6668887057e09c41108cb520463f3c55581c3034a220c44085c1002e227c10588149a2b156c688c9bf023d315e0028003111a079c4448f290442221c5f9c60500cd28365f888a50d76226c2998d0b0ac6001400185610c8e02ec5d880e501be2214125828705f6338c33d888d09d2228430984cb18ae202440791bd0f12128484d84470f2a1cfc112827b057e190450682371556078c7dd4bf1914a226c6858563000a1584230845b17e2344433d889d0882344c5f981e69a27226c00280e511121864845904704a63d2a5f8c8a51a16158c2b086731146118444d8563000a181c45085f50c26344c68a8bf101c9345684f905b03ce3d6412988889a27001406f883703ce301c7ac4d11800a158c230845b1136131c4528d0b0006191c335888d05e222843098c57101246f408884d1110e344406f883703ce301c1b682811e96119c0764d1188c22932686c1b71105342e2ad91c29a130d6436c4d07880607ba267c4c7099e2522570c377081d082647088a915c2082410088f30b822312570c8e515c222a2682c8df1a0706dc47c4b1782322c5a680c89b112a33fc447435586aa071267fc4c906c2105c252c4a50e9128f65fc82fd14792efe2d685af132927ae4f58bbe99fb10bc01143cf9c6e34d41e78e148f97205441987cb183533ee1cc811e99f327b47ee44cf899e13244ba4cf78a46149443e4cf58d821afc4c94cf3949a182a678c6ab08a614cc44d4ced861e0c043394ceb860604840bc4ce980ba31c2673c1991c0133960258b1c99c70bfc1324ce182a2120c60380c31089337e2a383ec948b14ec52286a6954714ec551474d8d7a1074291874d24321a1a3dbc2130f6d337617f826299b7125c12d891c99b300548544c858bd21a4430346ad8c32321435645d98a62105c35e829e8847081421185d8816702cc26c920901d9289e2b68a268773168c28183b899af34b40e78df299ab0a8c300c2370c024532669c3dd074a) (q (ReplayFast.packedGroup 6 0x2cc31a808b0516001407281a505860c643438c1f04aa22244228923115a14d42668281186a006c37382ae8d0f156c1c98c7886332f7408f42c38166069c15f808b0516001407280250042086c0da82890e7e09544228923122a23ec11a82370f3215cc5728920857f156c2b1863501160a2c00280e5034a3c2477c8f0304aa22244228923115a14d42668281186a18ec3798f071a1e0abc10d801b036a0ddc1448ac30c123c043338b4c855f222440f87b50da2238a0d3c55b0ac602cc31a808b0516001407281a3003e009414981a71e123be47818255124615d4490821f0ee1069e00280e50516156c2b186350352069c7a78f2304aa22244228923099a30d490387ed0c8a17cc11b8aca8527001405980e50116047c1c98bdd18010a2e6708c07106d02ce045800505160cd4137828505060a1c06f81e70c22047c0598bdd004902ce2ad80b307461632059c5630bc602cc012839d09c2182c14982af15de32dc0d48928855f225c05f88508527158c305846b120a25ec4bc8b970aea2de2059c881107202fc7828839115622fc2b180b3178e138430588b7198617e472840b39e4608d4059428b834a0c2c002826301be078e07a811e8117078c04582af023d08262ad858d086e0cca045c1a5000a078c072830b03ca23bc0458bab0387000c104408b9136069400281e301ca0c2c06f828703ca23bc17c89850c8e022c49986690cda32ac4c38981120e146416585f70a5e0c6413d81c28117104c4c286bf113605fc14882ef05460a4c0db88d5137a241c13d828b01aa07dc04f874110561b54045428b920e26142b1800500060b8c17089870c1204942fb8c6b1cc907960f281ec84bb07bc47741e3834a158c2ad825d03c609f635782630c69082604b807683cb027c00181ef041e32a401141e3930a079c48e825d03c624cc44d81a5000a000c13e82090cce260409781e5020628c2104c1e7123a24cc2b189870516241c30482210bee0822145c9871136079c48e80bd10a624cc2b180050006333458489750c0e049443b85f501fa28c47c2427d84ba078c499889b034a001400182bf0cce09f41458b09024a303c43b428b930e158c145890684fb079c48e8933113600140018221120e2c24092887701fa09f215fc1e7123a24cc44d80050006260409781e5020609f677682551de9097644d81e312660bbc1928335065a261412e8853057e241c1418289180e22e4343827d05860b0443b88d503aa1a6e023801e8d0f07ec0f688ee857f097442989850d7e0cd4192889b03c624cc17782bf0d0e079c1428611117207b447781fb03be15c42ba857913061a6c4a4468784560974429898503c624cc0d285630ab624746038635044207943338987051718243af425d930a078c49981a50ac6156c143828b123a18d4483822103ca199c4c386090bee3c9c104d02104b6427a0f2c933113600140018981025e040c7c38eef04b63daa0f1c1a50cd2261c0f181e504ba301c429868705160822343c1e3034a19a44c381e504ba301c42985f30ed6241c2fd82cf96e225d20f2c98503c6226c0d283050cda260418c852f0cd2261c28c8647059e247460382f504ea214c34381c3057a0b2c11f890683871af40bf868b0ff2200c6878aab02d207dc02c81e503851a1e35e817f05160a3448388b905961a2c3fc88031a1e2aac0b481fb04020164477813911a90b3e33489870d7a0c140bf81e7028a098c142861109de07b413782871172241c477885305960be40fd91eb06d909760a284ef041326142fb890683c7226c0d283050cda260418c8669130e0824167891d0be6078c12e431981f603fc15882d710ed097617a852f0a32191c0b387110e2648643c187450d161a1c28083190fa20972167c1a51136082448e81e304ee019c48342779df2330c72142098cd2261c2b1814509de261448386090bee3d4a0f1c2f50cda260433483050c8e078c03389071ea608dc78241e38a5e261c28c82910be6078c48382d3056203ec0b382270e221ce490c91170d161a1c167919a83c7158c11586088387035464888ee834b342c0e181e3131209dc0d281e313120bf41048bf91a16001432380bb01ca037c1438ce30d5624ca3cac8f90c2623d2362c93f0c2624ea0f1c1c31a161b140e18d0b0ac600142b08bb101ca037c1438ce304ca19cc191832703c61a440eb87948d570a8c0b38717101a1aaa3d3cd05127d1e563f386630c26340c49f4663927606dc47a41e38386342c00280df01ca321c4db828704ca0c8c2b0856319c619cc34e81e30412198c30084930eb71d6c11a82371d7d1d6e3ad8e6e8cc7001406f80f50cc518066588cc9046a32c2104c1c31a160014104860109261e5407287a7190e268c7e290891d2e08ec4dbc9110c2624324d1c0051a16070c10486010f2a03943d380df050e099419185610ac6338c339869d16a2198e08f8563000a037c5a8866313430e641f183588f4f342c0e182090c021e5400280df01ca0a1c671826506460c9c2b085630ce6124c34881d70fce001406f8563000626847e4908503922e445a8811f0f4e36124d0c00501be158c00181cb039e3f146b18b9116a2047c3d3c09b0f4d1f9e46f861311b51e5624e87679df21cfe0088e428c0308240e18d0b0c021b160f3866b0d67184c30b89268cd7268430c89228c03) (ReplayFast.packedGroup 6 0xbe4626413782fe15cc09b88ed11d60ed628f8cfe826f05fc17c813712ce209c28f805b08a10c76451899d12a225c44ca88f7062b15cc09b402b8736001407280df050e104c01588a312fa21f44ce896102fe14d428e8b090d7e1d4448791bd09a100ae1cd800501ca037c1438367005614d41c888a110ba224c216842b1612227c44788870b5215cc588402b8ac6181c00280e501be0a1c05d84130006158418a80fb0a1a0eec216822d063a0ed4002802b02910ed6438886710f216a44f5431d800a293406f43158ac6181c00280030ac20c5458491a3024a173402a8adb10c50c561b3831502fe0c744508897110e0ec42fa8ae68737132c263897a872314d42988894862b1af41b385450ea21eb436b91bd10020c5445083b1110d0c560b3831505de2c0c34543678a3e148c4ab41158a8e158c00280030ab604542868125138e11f208ac5470006158408a847a816706943368667000a039418580df050e099405d809300c6022c323843f172219dc2a880b306ce0e4442e887d02fe14d443d86bf0a8e104c250879b0fc60ec43a488670a4604d44388247086a2f2c55e43918ac6000c2ad89c702921b6404d83e50abd0d9e00184cb099221ec4a784390862157c0a440b38176156c4df841301660d9c29a80fd05de059c388871324321e2425084cb099226744a783b50be60e6436c43678302104c45088a30d7e132c2938a330a622254214842d085610bc2088893113e223c40a80590b5215cc01d807281670604445893b127a14d435f84cb0a4e28ca049c1a5000a184404980e517c6037a049c6110ab6018c4df8413011606942b1800503ce024c21f8b910cee2d3422d84e90cce19b4059828b093a126c24683670722122c7bd8889122603f443443918c8e095c444892512261af443480fd053e1f447c84367a3ca0cb45b840b38c22104c32380b306ce3c447898eed18763c3424484990b3a1f442a982a30e0224f414f810686cf0954792422d8ac210a421685c68167079c0018889122602cc48c86d1085e238c40f807700b61a3a059c88905de02cc3478061072102ce444853500060164654816b122a1c4c26483610f12127a049c61103ce156c03189bf0116069400185610526093444480b3045a124c1b38919073601e403f84350876024c6348c4303b223221cdcdd503d20e4602e88e3103e0c3c0f8436783ce000c368842f11c601dc0f48dd4845b0a4c0f380031e7208b448a836112321b4421788e300ee07a46eb422d9112000c6548439085608b46eb40b39112156c03189bf0116000c66d849d1fca005485280b306b232a421c842b1c3208b640f805d123102ce1eb83e3217a1f448614063811606942b180050ab602cc0728063045a0ddc08f8b5109c618d48e5829305720b0c66d849d1fca005485242c38ac600145a88293049a138c8e582c31e0200444f242c39236158c24984411e56247c23186670c0e3cf215cc55b0ac618d40028b5106ee138c8e582b91e523c247a58f3513ca2934232823512090ae627191cb057233647f642b989c6472c2b1800516a212548008015215d0a4e6008293207212548234293892e127481a424d84aa096c60f422d80c6069e272811e82af30046108bd880c706942ad81a700c60ddc1c88c7880c7069405981a7045a15c4045828b000a03942ad824d0b1a055c14984cb00c50a4e0ab824d016608b4045828b000a0394161829318020ae478842c3849a02cc116808b051600140728f291e3a307c15ccbc30cee1022149c2551ea9018e0d1861704ea3ca478c8f3f0c8609443f18d0f140220dc425853506c205ac37381e900c5055e059884512460a0404584cd111214d41268915034e0694116857105160014072829312321b44471840f05f201640b581570e250a4e1408361082e3bf40088548849b069405981a7045a15c4045828b000a03943238319049a199c336811f098a13841cd8293108a248c48d892512260a04162851f055f17d414e42938ac6181c60082bf055e0a4c15c846304aa3cd215fcf2704aa3d62126c08b01660a2c0d3822d000a039418c824c855f25ec57186170dc509366008bd9183e0954126891e85273d2c12a8f20849b047c270839b1236110478080151e59084600181ed03de084403c422d8ac6156c31a41a78ab6158c059863501160a2c00280e5034a191c0d38c391e323c3477b829306ee30047888b910cee2d3424484991dda3c4c27486670cda0a8c2ce87d1226e24f4376874d1255069e0d3855b0ac602cc31a808b0516001407282bf05863ca412680250042086c0da832504de0a241b384cd01de481c3f68485055e248c11688fa890b2284116888686cf3ca442182351ca50abe29a8251099a30d43798d0f02d601640f486ab03d623d2126c55b0ac602cc31a800501ca022c14582c31e9e3ca40d382bf034a0c643438f4b1e7e121424782af115a220445f8839049a1aac61a42af891e12141bd801b055e09341b388a1106e03bc90387ed0c8217cc11b873f110d0d9e126848f090a1d042bf885710621f0c61a87650de60d9c6878ce88e8309343558c3510221b9c38991bd0c8217cc11b88430e7f0a2463e81b48dcf1ed4368883e8d57093412886f3240e343c3f6816b02ce19040f482a3046e4572157c889108a248c1578281187d0b0e0d3855b0ac6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe842c3432b800a000c35542eb86560bac24d844300560c442e784290862114413180cf00411aae33386690259173e1cc835886570bac221849b090a00ac188854700061584323832b085610c42288263019e309c42081b500f60cbc10a87610b9603ec5c885cf18fa1a7418e848b0d1f0f144f545cf8ac616be09a8a38891f00e424788628aff389470983c91a650cae175849b0056151c195802085d7121424d855b0872161c01585470656309c1428a768557236446488631196206446388d70d82082c175818102020aaa24cc5610b96000c0278005025a2b6c01c8caf093213ec6d08551839635aa24cc95b126a262c2d68b5e8073154401c84988aa3204c01e88708a8b004c6c84529976a07240e58d4889db207c1108820862b209c0c2831489d710444b689211272242c110876e893f10c401043e38ac6158408783e28937156c2b18635088512662478824878b2efc1e2448f94d200fc40c448d88622d52245c5610b8e000c02881d9104a25744b08871133616ac5348da88913023410581fd11e51216221802b0ab6158c31a8003087610b4188821300f61fbc231447b8ac6156c6414465843a018a1d6c8b9114e22d41d688b088c710ec22bc4370041084e10981ec88a30c44001833504c207b403d81f4888729e401543fd807a16b409d43e3821a19e21e5c28d00410f1646c85a911b906b62b08003077606b446688d1118a302402f8e211c3a1f4470b41ad86b2158400183bb0ac6156c62181ad0d960d844aa41ad807a2d940d643b5905620644138823075b0d8462141578182055a1cdc3ad0c890bbe48b895d125a0bbc4804391800a000c59a866702590c764878901118e110c4334315923225b4497890305df1b0417582aa835b36b42498da0834b1b543c58ab101120ff41e58456826f04dc81c903f209a16742bc8b2e826f094c7e781a9212504c683c8495211502ce059888500be205208ac431077502ce030805d1035024e70081a91be9022e44488850332022c21c842b102a309444a408b913e156c447858b0aee2e4c6ff4063887610dc011402b8056156c03181a50ac602cc09881150056024c2ad8063137e022c0d281e7051606b4146801d002e04dc0618915103e0bbc2168b7712310bbe48a89230ab6161c49081b50ae6083c82681fb9c6a07a44714137826e156c44488a1111e09d40fd8587113e15cc18e904c83f7104c2168cbd112a15c408bc361022d06b60f3820905de0c5444488a104ea132c0f78885033207ec0d6904d113e15e421b888e863b094c84943158412030c49184cb062a07bc471431584fe07ec35883270ee224842ba81ad03d238d2098c02b00c604c40d242ef915a030c44041158056018c0d281150263070c1878130822b07bc08a802b0126018c2a3808b05de079c79481e511c6239444288f505ea09d411082a30a6a132c47081670e262cb408880ef107d0bbe0158063034a158c2ad80b38d5e02ca0f2cf1903d2376a098c5630ab61ac40f681450c69045603181a50ac60c14015855b0d6202ce31a803b84c60a141438c268057024c2ad8063137e151c209808b034a158c00285610c8e02ec07280df06160a1c015845f016619e401d8acd0d7a182408a889d131a24240bf853509960ec43f687ad0a3e11f44bb41158a8e104c28c811503ca132c263813083cb05fc28c85290d7a1d4462991bd02620ec423e8904826311f44bd41159142221c26582cb076217dc57340b38ac2000c4d6830b0c8e19a4059842f0822079403b40b38262000c002812f0ac226b4209821100fe02cc21d84370b82014c08a889d12d6252c416895b11ae0d8402e803d1a610456001807f072204544508893111e225440a86bf0a2e061467f4115826e045435f893b1786040c62f40b38722000c002812f0ac226b420980b308720bbc265898d114224ec4b7895f02060ea47cd42ef99ea000c03f8005025e0c5444e893512d620b44ad82ef00ba313471486eb0a3a449218ac00300fe04544498895102a22141d4805f1c4d02ce67a800300fe0e44002812f026e0c5405981151126223c44a8517075233bc67f411582fe0454497895502060bbc28b83c4822b05fc08a88e511d2040c5934315800601fc4c688a111ea04544b741318ac2000c4d68413085210c42198435179608440988137899613244a7413199ea000c03f8391000a04bc09b898d114204c44b74137800601fc1c88005025e02cc09b888f112a227c40a88850ae60d8402f8e1a826f04c4497882711d625b44a2810300b615cc6f04131822a239440d810300ba378a08ac17f05f201842288de309da13ac71140b3913a25ac4a5898b062a23c201dc5470826158c2b08679131e267456685290d7e132c304803b085210c42198211063900ee451817f12c2145c629847d12f900ae0d2800501ca0c2c06f828704ca02ec04980630826022c00185610c8e199c33680b3022a0e6c09b802b0262049428683bb1a0e2f3c216842b085e08b40ec8cf50076228c49e89611896237201dc13114760ed429a88971126223c40a88830076173a1dac1810a8a0a7c36b8aa9197616bc56a41378736151c2098247085210cc21a8211072233d418e846302fe0f8c09b897b076a25ba231c897102a147c0c28d00826f05fc1f1813712f20ed44b643e3928e239c4a288230a3e) (ReplayFast.packedGroup 6 0x3a42d385c10b860f8c51d8789028225d448389df10ed1e264218851106a11b442c414184de03bc37a9219232a05044338c73120905060a0887b0f3a21f23aec52700491cfe29886bf144901162b180448dcf18d43584527972203a4192802b000a0a1414480e10a4e1e0c309866b0d2216ac095817b079601ac10445ab800a03842ad85630c6a152c2d588571086214442285f9053e276a2d5c5ab124623ec48d85f9016a3b9a2d5c0c11e3232e460e80ad10cd152e00280e1130a24744ba89070bf22f444ed4527850a156c2b18635064a1ac224ec157124623ec48d85f9016a3afc728849d1dcd0afe00280e10ab6158c31a885310ae210c4288845052617e430b90cf21d6125415f43919e7e307447f42af9246247c48b86bf14be2462130c55b06f20a4c12680c11e7e3c2479486e3197104f635f8a5e81d303a4196802b027a1a741f191e4827b03a4192802b000a04f414282610c262ce2130c5630512182c002828501c20cb401d802b03ea047c27081ad8d72053a09ec0e9065a0c9401585630ab604f4141863523ca1ac4309413d8ac6182c012803b191103a6196803b0056158c0d683910506047c373826107220a0c0d68335007600ac32385270f92047c01284e1065a1a74262833503ae09bc07488c7121a219c455890f120a242c1668575055d03a6196869d066a075c13789eb0fa60a7c00f806b149202843b080bb006a03ec2d580e90dea465409e887b10f221f42fb854a8b57215441d85ab10b1149e015839105060c942b18609065611ee0bb847b0d6109861c88283035a00ec2b182610c161146232811e84c300ac196826117520e442b185610d3a1e0c63b847b0eb90abe29082ae853b09bc43a897d12f6149c2fb829c853f2f44602885084c30e4414181ad065a0cd40eb803b0056158c2ad864701f62e444e4811f098a1cfc8e1826108a207d419585e10c1233d43c4878b120e231c48188671216243c29884190b560a7a3c5c9eb078a023c012839d07de13845db4789a2060ccc2b18609063a27ac5bc83c512be25742ba88b28e7f0c94358803b00560e4408f8283035a0cb42b186e78f061a74232860a872306b401d811f07221196270802487230014192802b167206b4147855b0ac618d4033860707220eb6335900f00223b920d6c02b007600140d683ad050a0384192808f02f50ff65cb83fd1f56336c7e243fd972e18041fe8cdb1cd1118e48388fb049a0a4a1feccc9172e08e466d8fb8875b156c2b182850c6a0a2419a83250142006c03586b10413156c1bb85630c6a19ac37341ad800a0a2414280e10ab6158c31a832d066a075c01d802b0006013c10483ad007206b43358d730022353a1d6c3250ac630dc1f983ef0d621cbc28d860a8413000c196833503ae013c192803b005608241f789c902ed08262ad8003065a0cd40eb804f0ac618d401d802b007206b43c1866b0d3a35cc305851b002a364a0d6c5630c8e31dc07d8391063a182408acccf13b22e7c6b1403b87fa10ec21b802107fa11942318433086e0d6421d842d0076156c4df85470056158c00181150412170434e805306460b941da803903da01ec3f781790c722e4423c81ad0cd625244ac8975069a364a104c3fd087610b401d8751005504561fe842d087600ec015875104120ff4232803b00561a4c21d842d0ab6158c06a8309061a18e433581148413118c1fe8437087610cc216803b0ab626fc015856300060cd41968287051a075c317866b0412014c1d687830d3a1cfc01c8d731afe06a46d34783865a0c942b185610ce619c409082b088c70ff42318783051a018a3c1c3fd0bb632f403147518ac6158433983030ea1118e23183fc8ebf184c3ee47518ac6000c2b086730ce204846758ba900f60cbc0f6474d8ac21b4454885630ac2171433986710606048454d47458ac6158419d82150ce60b8c06a47418646288a247cd6f039636a201cc039091e233a39fc5630ac2184c0a6869305ae19ca368c56114fd184e2b18561021e043433d43fd807600ac2ad85630c5e1b44359866b0c260ff2388c96f0aea25b2382c07503dd0ff680783fd022a10a42158359002a42e21fed057201e0c340f78b6d090a016419990f30352205c45e8bc7114e10c41fe88b2822b000c03d81148d670c245d741158ab626fc00185611c76433482b81e911de23ac1b083fb11ce045486f466b8d6619ac4c246e7a136403c8668ee50dc708d447f4613802e15840018435085e0eec21c83590ab6161c4df8613012e026c22186d7a1ae42cc8648e311b4a16741fd88048c27156c2c385630c5e184a368c55b0ac600ec317802b0da210e42c386d7184d184e46188bf11722f1c30990f28daf001424d821b01c206d404b87048da3156c2b1803b0c5e00ac0028c270936038401083a1090a1b440bd8325064e06d2359c6b31312185448e449b861229ea242c30d1645110e22189930aee253a221c5750af2253201dc02b0622110c242849b007631dc3b0853f08f6309c2ad88410da210e410d8b628da3000c03d842b00410bae215809d885e008201dc49b00560c4404e816d00750276175802b0886126c18881f50fde11ec32782eb00560f8c1728311088607d423d80d51722151c2b186d1013a479c1f383e50d3a08fc51c46d185d600ac355cae907c50bae242855b05d6)) (q (ReplayFast.packedGroup 6 0x1a401d811f01d200ac2b1855b0c260f8c09b831102ae1394271823f06ee182c34e81ad057d0b3623183fd04b6336c658823b0a82246a0d6c16d08161ad40a741578056184c03481ad059a1a1c0ab42cd8056184c18880e9083108763598292830306140c041ad805604dc034855b06ee06b40ab4181830620420abc03b081d04de17283e28123000c10b820d00f501a6015821d02e203a40b6826313922e4407d803b023e1314323813702ae1274309818101aa024437b8691199601a44c28877131225a446a86e712b106062b185610d26331a0abc55b0ac600ac10e817101d205b413186350d6204dc015821d02e203a400181810e9a2db489681d8826f156c2b1802b043a05c4074816d04c618d44e48379172200ec08f84c50c8e127433581570e8a468c09b90cd17de3d520c0c5630ac2170410c82a10ce504de2ad85630c6a19ac1bc8985123a26244b488b9120e09d417b8537183a1aa44048137237a15c43214157805608740b880e902da098c24e866b0c2600ec08f84c50c8e055c4c2891d10ee26244b488d50d7e09d40c082f70a6e0b343548809101e46f4555864303ee08142b883ef0bbe260a0abc49d005608740b880e9000615840ab83ef0e7e1edc2e5473f843a00ac24e861301d205c40ab83ef012231f40b682630cd6156c2b189c90076047c2b08b050b56138439f85a50d2a19c239fc55b043a03a4015817107de158c309803b023e27240488b050ac219cc34ac5bf08fd0fbe2b185610542035434a867282af00ac24e8613043a05c4074816d04c627245c880fb0076047c32380690fc20fba034c55b06f2158c31a82930cd6131400180550e7e152c01c806902ae236c43d803f12bd055e00180550ab60de4149854b098a1afc13a815711a2218c46288cf11be14dc0c082f3082a14948f141578ab60de4621875d10e613940ab88348ebb0604166803f12aa23a44b1853705e607e43c2473f9246246449388691192245c373c6bf0a6e105422646b3849a152e6aa82531b110c860fc83208a4f094c098449d81d2087401581710833156c2b1816d057f098c37342b58ab6158c31a82bf093a152a10ec03b023e00ac15a81f501ea00ac15a81f50622272407d803b023e131407480050c8e0384132861103de087420c80670be6149c2b88135047e32ac4de85e1057a317416e85a7190a2a4c28d8cdf006a1a6c31f87e524321a2446e88f7036e24f234dc99d0ea621ea293c03b026a178a20cc21d00ce0ad4074821d0076158c20c860706560b9411f4419823e156c270847e843b0ad4074802b062227242ad803b023e158c001821d0c16011428d86090d2613841f5832b15d203543cf847e843b0ad4074802b062200140fa80e104ca184405d89c90ab60de45c8803b023e131410e84e10a4e106430089670ede1f0c11b82391ce91806300896f0c0b17e43e146018ede18043e18467046e39d220cccf5120e243442189051206242c14081830a6210640898867021e242428a8c528a4f161400f83a319890876074855b043a11fe2c38a7688f722ac3e989ea843b2e44074803b023e139c23f8025043a32f42f08c930142008215ac55b23860ad2056c29f015a210a15ac2b50056184c01d811f01d2158c2b08ad1063205ec62382e9064619cc23d85270d361814120469b8076047c27082088a4f158c11f860b0b5511ee26284e509c60ae44a4897510ee26244b481810a42105c29b8cbe8633001465242b5805603a43088ad10cd5047630886b30cd503de03e8e891b8e3a7412a82b481d303a401d80f7023d03a6192802b000a047459c8285004a03a408e802b064a00141968b3905060114142803b023e0c6427091e508f61e0c33e839d0b021eb43e1829f1cea3a7466a8e6288f70474015832508f50506577893111a606dc476413d921a210c48789050f42219a08ec0e900761d7408e8c8919090476033875d01f60cd4192803b0056047c2708141023a231c34d810d11fa06dc5b7411d81d21f9c35a803b0a4e1d74015811f02820e7427084c5172203ec0018647023a043c3c5805314c61cfc428897b12ae259c4bb818302791cfe2628b0b0f3a22fc45c88bb11661cfc45a478b8092007a08ec7e7007603a4293875d023e05041ce8b9101f6000c02a87e109c20a7c26285a704de0cd419281eb0f320e8c2df878b159225f43c4811d10e91f9e01d80e90a4e1d74015828f023e05041ce84e101f60cb419a85630ac2156c0a7869b053e1f9c1f685cd065618bc0f3816d0e3600e46678d3e8fcf2e44270829f196214243f388b9116e110445d47e789c20a7c3ce88d3031e2f2234dc90d1086231c4828867059a02120a0c75d0076047c27080e9065a0cd40ea8bdb065a0cd42ad81d50eba00ec0158527051e047c27084c5172209bc323814103ce18448e185810f5a25ec34d83e312fa21d42fb80c88d371a6c19547c39dc642643dac23520191eb63ce8839117e02d42fc8ee28f3b2bbc49481a907462de22c0c4e1115624144948aef03520e8c65b41418eba00ec0158527023e13845c88335064a05b40f5814106661e6448688ab12162384482857515de07a42c08e108f330ccc3c588b712f623b44bc857516f23ed40f48df08f1724a45778b790c5a06a40f488a8828300ac05d832d066a075401a875d0076047c27084c501f6) (q (ReplayFast.packedGroup 6 0xaae40e80731215063626d818c851f0244010427d8ac6181c033418d88961e1c0c6847884f310b421983ba830339a400a8e7e82af00ac2b08691190a2a4c2e484db0d2d052e69f81c91cd503be12982551401024601580050006158426e811f086e10c407780d10122060413c814b025a055c2e58b8309ed055e077814b02da00ac13c809109ba047c21881d900720824077814b02da07ba0a5c2790302024401584dd023e10dc0a580ef01a21584001824508620eec02085630c8e055c5d486790cf61d8403d89bb0556126425b8a7882af0cbc196815684f30244115c6ab02910606048814b005603bc068856109ba047c21884370ac6060433385c70c1208ac0878148845707642b08003048a0eec01c81d306ba02b42948d431a8235241e388ce83a7112c09541818122052c01584dd023e10c421b82450082158c2b0855b0c621d440c085cb04560cbc34e860b089628e41c384ba830300ac1228751012203bc06882e303aa085427b40918056158400184dd023e10c421b80510122171c3af80030056137408f843100a602440e984370ac2171c2d3805105c200d40a580ef01a2104c12280410c8e0c44334866701aa0a3c0c08179090a01ea0c0c31101a206042b08003077603ec0b681390d6212e460c84eb04f60bbc18a83a904f109ee0ff820b103509e617783150a2e14ac13c83d28123000c01584dd023e10c4029805105c200d40a580ef01a2060421b82450082158c323874103ae07dc048817901f6184c087810d07c61ac417783150fd212dc25c8a3918320d2c29583a90a2e0f4413cc5010ed21e02115c1d90056137408f8431048a000c074875100f6082401c861305ca0532104c1d91a6a123c1988d7c82af137408f84f7074206d20a5c14b0056000c122815717ca01ea0abcb4302f1052e077816f01f600ac06885610006091426e811f08620eec21b84130082158c3238067026a17cc368879300a62c0401c81570dee181c34d814b0d620a0426c8611096e19043dd848b0fca0d2c1e28cf707a9055e2ad8563065618c46d88d9d0fa236a2056c29f015a219a077c003005603bc122832702f601ec242833501ae13da0a5c8590ea620d2077c02b09ba047c21882450ac6000c2b080e900f605d40fa817b188e184c191867b00a2141c0ea8cad00720e1c2a28d4a81d30c340f640418056036c1848263050e00ee14284f6805700ec08f84c501d200ac2b180050ab6191c0ab80bb04121844020843f0cee2d3422d8b5117ba11cc238877f00ce18bc64a84090cda01a40778985121a2f0c08bc75b029641da077c06701de261c483893307620b142fb87e524321a2434585a70a460fac4ac40ef8502019c08b822b11fe03bc56f84a2845717dc4a8897106c21d6c0a5c14b1f81045e1b687e30fca1e6c90c84a3094223fc29e853118521a2c4b8406980ce214c42b88431096216442785f706c21d6c83b4041805609f418880690ab6158c074803b023e055c10486350a7e1d8430884c5057e0104429885704f608ac425802114ee01ac2b8884f082e045a115c8570456158c27088510c161812020c22b00560c44034855b0ac6191c074803b023e055c10486350a7e1d8402c86110176131413c804109ce182c16683a3073a007c0778095240e1dc43d687ed12f225ec4e788b6859b161413c84c500360e8c07781b50dea1be4903832f042a465436a87ed23ca0a7c16684d112f2250c41442cd92f621ec41888db0a420e12020c2790622156c2b1811f041218d429f87610c2202ec26284e1004a00840208a77036203bc03581490ae2161c06a92070bc231743f685a70c860ff215fc02b04fa0c44034855b0ac603a401d811f02ae082431a853f0c2202ec26282bf059a13841f7890d10860a0407792070fda190c2b88a7687df00ec08f84e100560c44034855b0ac6191c0748157041218d429f87610c2202ec262823f00ce04d415e82dd05be17cc012855b036a15c42c380210bc201ac2d383fd0c7e0fbc3f2885924321a221fec98512de253c43d85d913390fbe31f828113fd0b3608e8904857f00ac13e831100d2156c2b180e90076047c0ab82090c6a14fc230811d09ce0afc42088e1074606d4197821517520b0e46381b711f90afe074802b0076047c0348157041209f408e83110ab6158c31a853f09ce182c1ce858084fb00ac074803b023e055c6858209800a2b446524157800a082433b81570ac2158c015806918ee1ea433d84e90ab605dc184863904fa19ac7d39057219a3d5487382a30ff50ad65398eac84fb426c792908719b6407a104c157005601a463b856302ee0c242b087a90cf60c8c01d811f01d21594002850d081211645ee8473048208220abc5610ac600ac0348c770f5219ec0ba803b023e1594002855b0efe1c2422c40b782da103a034c02b016e05b401d8069081e00ec4ea811e816f00ec08f855b143602da08ec56304f902de0ab803b023e03a42b180b709ca138408e827d80ce08fc3498606823b03a4015811d02e2098c5c885630c160ad205bc02b02ae0474034806b016e008208ec06900760014001840b0a1231fa05bc157172202dc07485630ab609f48e140b78076047c2718563149a182c8e580e900562b4405b829305720b34161811c816f158c3058985123a21dc4ba8907016e06b62fc89da82af) (ReplayFast.packedGroup 6 0x7dc19a8215041a2c2413f42cb8ac615843388b170ce509fe1f3800300ee158c199860907d60fbc13f83e312be24042ba83fc84ff33d444f8993105e242c4ca817f05f209fc04482cb147d0f8e2b1860907c6243c48685a90aea38ba1f1c3fd0aea20c41f1899c87fb38246f882371c650fbe47088f311ee206c1f188e887d7158c30480b3026f0ccc0118245026d0f9e44088171152230445988bd1156016c1f1c2cb0b521a321eac56107ce171a1e9c36f00550f462148387881e0e16256811e843300cc1f640f784320e1407b8247070e008c0ec80f70b86156c146821516c50e1e11680f6870b03dc10c82db848e0084116c435023d08660ec80f70b8600ac2ad84df09ba161c53b8021065a2c7207bc1d9005603dc2e0821914ce2dfc5908323065a0b6c5b6822d0876047c31984df06630d74195c0ad056908b62b085630ce619e4020802b000601dc19583bb045a047c20784ad0d610cae0208003000a0494015850d0d6212a425b811f01ae115a18ecb4f062b02cc44a882700b623aa07bc1d90ac2171c1c2802b01ee047c07ec4df09ba008207bc1d90da215842e382e303aa31f410a832718d20e1407b8a9b029a03f20d2c88b1042016c47240fd8082000c03b802b004609141cc83a1034a220440b88b5115e218402e80fd1bc50b9e6f18e391c4e1bb46fa41a58082000c03b813701662d3a07bc41303b21b442b085c705c6075463e821503ee01046348003070a01dc01586470122008c12280f7074204dc0bcc0b3012638c209bc9030e2230b480140f79102205c45a88a9118622cc45e853b08a601840d2880a812b279c7ee40918082001400186690cce04ba020c02b0ac2024404a82e715ba0abc21a8041013307641c285c6808315840018137012200ac04a82e7055e10d41dd855b08720dd42a38add0132158c32385cb01ee03ec283810f097a0344020832b0639010604880950056026409b82e701ee0abc2a3855b08720dd428384bb0082158c31840f78ac2000c1578435077605d40bc850d0f0e03441918325096e052411f80ad1cc63a7415180f685cf02441c3813701320254020802b0ac6000c2ad84db09be13748e58375062a141c087833102de12c4173805509ee058405686b107a104fe37a9207232a1fb409f886710f6318443a40eb947602b43c480eb0dea46543be813f10de21c42e9887487a3068c04c85070e8a06cc7448ee51db63ab475e8e9d1daa0df43634331897e07d431842e7812a0c5401584dd09b6472c09b89c90132043c2ad837509be0b9a18ac02b09ba137c2a38137012a02646758563000615842ad817502f21d842558325064e19cc28683bb14ee31642c34137812a0244015842f023e04dc0ba822b895e103a09bc091012a10bc04c85090819026604c802b0122025409b842f055e047c11585610c26012452486b7095e326204cc02b0122025409b842f055e026418a811f09be13dc26d822b0ac600140018c7f025a12bc16c82a108160a241fc860b0d390c560158091026e10bc08f822b0dee0c4418a8a48853b251c4bc8ac9120a25ec2b9829c855f047c26f8330826f08ac07d8095012200ac2b18005000615842ad8647077e04dc1f186f70cf231fc06882af023e10e421a843b06ea171c53c8b89096e0c762c384f714ee0a24304831d150227ac30083c512ad0abe04a822b026e1bdc188802b000a000c1f1831518fd04de11582af065604dc0a7802b055e024404a81f514f212c41c3c09b023d0abe2b080910ac619ec157811f0136024404a830303e210ec21c843506b215841c285cb13d2082207bc0f71dc90abe04880950ac2158c33d830300561db42a382af0663028410d84f6855f08ac3098095005615842b1867b06061db426d84dd0a8e00cc62384af0962131400183bf01f6010432382e700aa0abc27b8161015a3a7477282551d110b9e01584db0a8e120c1e083eb190a019c0568dc71d963af4147c59d15f908ae04a85630ac205e43b083030cf50326129846b120a0884498409580560a3c26f84dd0d7200ac147809506222f8426e84df09b61314048806b0082158c00185610ab60cc430380c9163a076410b8b2116fe13dc19682db0b4e19e40da80ad0ae2161c09e8bd314f20eec51d84b10a1a03ec3c48a4710d221f443d85f713b50326015828f09b6158c1988607012a13742a3803309be024403580030ac20324033822b015a0b9c33683bf163e1734294899b119a234c46d88631892231a064c02b051e136c2b183310c0e02541888be109ba151c01984df098a010432383d104fa0e1c1e9883b1192237446988db10c6231c13985f715de095406443d380560a3c26d84dd0a8e00cc04a83110662137c1e8827d015a024403585610a5217242e6821f163e035427b81b30d45057e0af88c687a30f8c0a643878ac6181c13e80ad02950e161718b1c855f21140c182ae86630254015828f062208ac1958c77062b12c43584095812201ac2ad802b051e13741ba85470066137c26d80410906158c31884f7011e02542c38a77065a0a240a780ad1db63b9474e8e891cea3af475682ef84aa2a320afc83b11ba057c469414b829632cc4694095812200ac14784db012a151c2f08c8509be019c047822b015a0b3673a800d1a950a3e0488097023d02460158091051e034415fcb5b0045)))) (q (q (ReplayFast.packedGroup 6 0xfec81b810b81660dd2081c0450082220c18a864704360a84137828d0512228441b80f70d7e060c26c82c7155e042c8d891bd05f2229451a86690c220ec4451401b8082012c18a8051008a0184468810312da0474150813712de001400d80170366251406e884f0ae602f47a641378ab622d42c481990e22412a08ec315043631f445a80f70332063c7db4103808200142ad843b043e178c15081b30b1a22d400c819901ba2ffc42740d7826e222a028c003008201fc015855b01ae01440818315009610ec10f8add0166047c2f085e3178a0dd426d808b0b1a06cc08e80f70442222c472813780c224ba081c05101ae000c020807f008a00ac002855b026e37ac5d58ddf118a22144728103039607244788e0b1a5e2f1404587870a1a0dd421b82b6826f035c001804100fe01140a6405181ae000c020807f008a014409b814d9bc637d471c82a3046e089c46588e5228a06e48ab41378006010403f8e0c81fb088403388e080a304dc2ad802b01ae010418a80b306ea012c001807f008a00142b0858701fa086c0da80170512037407b814d0d3a172c6318435014218cc5e2829f01160884028414d808200ac02280d7062a02cc09b80fd0436156c2c381b5051203dc002801701ba0c941ba804b000601fc24185630ac2191c2e486790ce613a43588217086a026c0c683bb029a022c03e829f0eb61b7c7654217823e00cc31984c5095247940a0829d053e032465940fd8ab6161c025807301fa04ee03380f6826f156c0158041062a02cc1ba800300fe01142b0832f065a04ec16f85c90b0e06d40398137086a05e6314811e826f000c2b083bb026e022a09dc02b01ae010418a80b30096011407b832d065e156c2c381b500e603f65c988e5181a08847e340d78006010403f802b0ac600142b0855b01ae03f418f83bf0cda04e408f843507b20c5471b8de31c1a37d44d78e388273137c31880dd097d03f606b83c10ab603f41ba82910006010403f802b0906001404582e7062a10d409d811f0432136c26f804904fa04e209dc00300fe156c1ba808b05ce0c540bc82d90d3a0ac419283270ed603dc09d82bb014105e67f4828f1fe904ee11b8015216d03de470890300c2221a06bc55b01fa0dd4001804100fe01142b083bb011604ec06b869d0b961bec02a8add01ed035e001804100fe03f42b083bb0ab60dd4045813b05620c943b583050522011401585630b9a19c43c386fb06b20014001855b00aa035c10480dd0072005c56e858b00e61b5a09dc291008a01040158005000615842ad832f065a0b6416982d70b9a0154104803901422b7468480d701ba005c2c5847b088604de8788fa1200626bc87740d781ae04da07ec045008204ec19782d707a603f209dc02b00820114158832709ba479412380fc8273037409bc0ad00a103f6001807f00aa1c6c07bc315007234d2028ce9d1d12393c4e88dc6808b00ac02880450167137421c811e8123095412b8f168097222448c806111c5011607b80510096085c0158359012202cc53b8025065a0a240eb80fd008a120207ec0b3012229dc0288217065a075c07b804b0ac2304c2b1855b016600940488a77050a03dc028804700960d6404d802b0906001402080dd051202b40e0826f023e131407e860b13b604dc31884ad0952085c19681d7011e47243338669081e0fe404580c9139904de6378ea11d3239ac72185b71cf903f601a8bfd122e211447d852505923042059c0f700a2026c61e802a8123156c2c380f700a2026c0258359008e00ac2e0811f09b6137c13e832a81171dbc5d588ea80a300ac07e805080e7110c5e34051805601442e080730ab6022c1228586811701cc2b8805105c61704020800300f207bc18a8e011c1a022c3a081d7066a085422782651c76095440f85a11241022e020800300f207bc18a80510b8238346fa80730ae203dc01a85a70d2238e411b8067055501ce02882e30b8203dc01a80410056158c00280030ab601cc10a81b5050a075c19283cb051a0a242d3869106f6091406e8079178a04e418a808b0c6219a408f838f09d604ec1f3408b890638c46fa8e011c7237642db8e3a80e701442e0802b00e6022c19287410d22468c13f80410056000c03c81ef02f204da045c02b00460dbc0398333023e000c07b8b6d00a217041718023003e02441bd804100ee00d4015864708260e641f183eb07fe1b6404586d103ae0cd406b80bb07aa1b84244881b1836207c0cc80b31c010fae0018bb30abd0f9e40e8c1b09da1dba1f1c023071e104c1bd801f000601dc65684bb07fe02ec308808b07aa1b8424487cb10350f568d88d0f08a6249c4b980b318e102460018091023e10c4383433384fe00aa17cc4530d4e228430a888880e7014417185c101ee00d440b82f9041a01cc0eb42f9917a109c10580411102191c454805b01121b848d88d0f05f219a433388af117614bc081899685f3114c461407380a2170445e88170082220407b80350056000c2d382f9115207bc02c807900e609145e342f9917a205c02d813a84ff0914011405181ee000c08f827f08661e7c21b805105c2075c2ed82f907961dc217cc27f01ee000c08f843300a20b843cf81d70bb606d43b8427f823e09fc1e98bcb004608541e581b484ff03dc1ea811f082600d4020802b0006191c02882e103ae) (ReplayFast.packedGroup 6 0x15842ad83f5077610c421a837510360c5425e80bb0042250c1ff86e111c6343c63841df808a06b4462801b0082156c08f81570386077c21c8435087610bc47488f311d60dd42d68217842e432c1fd90d8842f07dc6f941df838623140ef8681040b0c54100cdf503ef072c71b41df90362314001805311d2173c0e9c03d16ca28220d6c01b0082158c00185610ab607bc10781ed064a33b40da8691023e32a404b80790f92161a0c6c01113dd05a6463883b016a234a0a5c17f030620da027c04f179a17d448640d38602476a02bc45d097d013e2fd8bcc807f231416388e0803700fc00d8287050a13dc015403f8056006c3bb803f049601142418563000615840278327065e051413280d3096212dc08f80570522063434e82cb0ce213a423e80ad02d23b5402a835d22da052a0c6c5610bba014424f85ca80af006c0158777009e0c9c13281450962047c069832f008a158c2b086730d3a0144010836f086e172a027c04f0ac2158c00d80d505fe19cc34e867b060e00fc0158045008206348f2814f0a12141c0d685cb00ae10ec5728633011e1034121808b037218044768967112e071c0308dc6838f08e43da41b9858623820d6c55b06de16fc024819d8b0e2af20c6c3ff000a000c2ad8125031a06741b78694831b074c0c68632833b0ffc198415f8a7605aa027c01b005601042b1800500061584191826304ca034c25884b7023e057c16c82e50cf604942868169009d057e00d832304ca00ac13184b1023e12dc06985630ac219c433982ad0a1a057c0b4c435093d057e00d82650056098c258811f01a6000c2b0804f8776091404e403f8056158c2b08c7d0506321c27782410c560b7c339401b808a000c00d804f007e014c02a842f02be103450f802b23ca1f7419185690595057e015801b008a000c027803f00a610bc08f84df048a1ae20a6c23b0a8104e646988ed112e246c428897b12fe0b1c0fc82f50c2a1afc0ef4133800a037444388fb120a210c05e846a823b01b40f7403f8056011400d804f023a00fc3818039048a0d642b080670266120405684df023e04e42168d07120a172c5c2890116ca2e3a09ccccf13b208ec6b141338072352a01fc11d0056006c122804f008a01040028133023e136c26f80dd00ce02b46a583591d5a04e456c814d069a00fc466414d80ce240448b81ad12bd04e6575886e82671584217842d038600e42e58208823b00ac08e801b048a156c2b08045009e04cc2168ab7027104f60f48fb68277220c02d881882730474015801b048a156c2b08045009e04cc2178021051a31940da4137918a206c01e88e88267091408f84df0042086c09981b5065a053a099c5870bc22ba42e6411d8056006c122802309ee10bc61e4103823e12b4204404f8056006c1228041000a000c2148033009e040c0a483ed07663232081c04f0056006c214811f09be091407ec0490041013e00280410056006c214811f09be0914001804f024e0ecc20686b90431013e015801b048a10a408f80050082137c06e80d70346136c03380ad00660fd402284830ac6000c2ad804f07da0fcc18f8bc90b4e052c010821b055e1c0c38484c3180618c435780fd056219a4196815f036a07242b88ccf027903f603381410192040c0ce404f805609140228003009e03f4192808f0056158c34083d107660f8409940fd843610a42ad81b5011e161c34089b90bc231641db40d789be13da00dc045008200ac2b18005000615842ad801b03de084403c8323064a0c041878ced048219ec34e80b300a2047c019863302720c7c28391e501ae023c58f40d7823e137c056800300aa0b32028c43b1939006e0228041000601fc02880fb0036035c07e88c5110a23ac471881b05ea14e420d820302d21c5436a8089039237d207ec01b00a22724020804501fa0a44001807f037237d207ec00300fe37d409b8e39000a049408182c301fa1f3406e8dd9029a02f468640fd85ba2a9a06bc01b00a22724001804100fe0114015855b01ae02cc1ba808b01fa04746fa40fd91c603f4472411d82063804059800504a6376406e84df023e10d41ac87c4820723240db891281af000c020807f00a2272400d80fb05220ab406b826f0276040c5538df5023a06e671c814d800601fc5d586eb22a50476001804100fe37d402288c5110a23ac471811d11ea20fc29c86bf038e153209dc003008201fc00d8df501ae006c0288003008201fc0228137118a221447588e3023a23d460682c70a721afc146854d107d04de3288baa8207000c020807f008a2384481888711f6231c4868df502fe0bd429c81f90d7e265c68781c7155d035e00d805101f6000c020807f008a1dac150821b043e035c0818e391bea08dc47d8ce71155040e462888511d6238c47088a911e605fc17a853904e20b1c5fd8d0f02d1035e6f58bab181a238200dc0511392000c020807f0056156c18a801b0216022a00dc0410096006c110813a80370104025831500a2011400d888511d6239417a811d0206035c13782710ed603da08ec045118a07dc1008205054222a447981b315c9040e46282c70275035e02088850a7205fc01586470f0a23e4334866d016623dc47888f511ce1af428c841709aa08f200dc04100960c5402889c9008a00ac2ad82f301ae006c44a888303f2040c4408199207a)) (q (ReplayFast.packedGroup 6 0xdc165801b01023dec0f9907109fa24d201bc563000a000c2b0803708bd0b16165801b0102158c002841b06d60b141a984190f1a11645cc8f7a88b3158c002845d09b6006c3018583083f15ec5d581ef11f223c432c88e486a7006c28842c586d6006c162851106a50dae20d801b0ac6001420c878d048a144420f845d09b6047c21483591416106c2b18005003610643c682450a22117426d811f08520d6420f848307ea0b2c1b587630ef22bfc00a8f78858b006c28980811efa1164162893486a7006c0408563000a406c837845906a6180c78f81e72102096c489445985960aa47be445585960aa47bf444f925e25cc326897088372e8c20d90668197114c16582a9089e032a229c01b168909de0338005000623f44468933109202fc13b444f84763e12221c067003602040f98427822e23f2211c0111d39107e165801b01023d745cc8fc28837006c2b180050006156c28884190db6117c319867507320d642198435004600841468b5b01a201e455b81b5041e022a20cc01b0a220b2c04084191efa0b145c5441988323d740088e5888330b2c00d808117310b2e00d82cb1fa10ca6001856106510ffe2b1800516a212ac15bcb3f01bd083610682a505463e8a106d09705523e020f6c2b71d49075e10681ed0646075a1fec2a7044d0fce201811e85a30b441f94389887601ea1abc0a523150b46238838906ad0a560eb867f03b107ce0f982a3055241ea0f9cf7b054a3e620a1c06b004104061688519020207cc14a814287e7065c08f43f187e236840e48ffa87e3073c2a8410b805e042c3eb42498b46065c124818b00dd0ee630783b918620d621f7c02f194d0fb61a984b50aae0de21f5c3d9023d0f8e4d883d585520a947bc43d3854a27421a0c3dd19a60d741a0847c873715cc26a839a879f11f48e543b7832a45221d8c1a9083d0cce2cd8b068663166c12a863c86570c043ed431f8c76187218bc2070a1604ba17cd18119122ad2173ce690016358216ecfdd072e400a166ca2b1b690b2e0088ea28593004473e42c780223a0a162c2c5211a13fc83e42c589f613f484142c3802224da15bc0111fa50ac60088eb081af094c06b42ad8782188a155c0111d650a862c68a870b0d0a7e5448586853b2e7470a415596820e34019c03302aa19d2089c4d3022504a6139812885230b14595408b8822022a147c5330d5909fe2958c1684f3119c39a418b880e062a027c461009d09be2cb8a2882bf0bf40af424788c2133a121c0a3128109062708246847b0c5c38742238146037a10bc2a3044504760ec82150c41035e12b9030808308d46fa402b823a008200dc01b0ac600ac02084db0c0e1a4c30580d7040b0a2411f4201829620dc425885113c6216c551884c83ff09cc140892281af00ac06b804083ef0a8c5c381be82af472411f413b92aa224c02e88248113220c468805d10310106044802b00820914022ccfd023d01060fb813b0112006c0228041023e055c246800303fe025c03c41ff8ac2000c1dd855b03de231447588e911e616b4120821683ef0224031811e83bf335c0e481cb1a6504ee09d811e83a708fc305413b800601040f081d300fe04ec044801b008a055c24680030ac20eec3a380b283a704ec0f0801b008a01040158483000a000c2b0811f02ae070c217842900a62eac6fa80b3063e1a0c50f84e903a504ee0f4813d00360114020811f02ae41440e588830276018421788d0835b04f40f49051207a40dc0e583fb11a102260d681e100360114020802b090600140018561023e055c0e18bab01120c7c34184e90a12077c6fa81d39c6e38a40e98de283bf0014001831f175600ac241813d03d22acc7b9905103a711248fd8a14811301040d681e1023e070c00d804502ae000c044842f0852014c059813b091e07240e79006816707840e94089808206b40f0811f0386006c02281570056000c04480b308620c5402981d39bea38dc7138b9b041102260e98041035a078408f81c3003601140ab802b0906156c1ba81df0112085c2d6820103c20c5403084351125022601584830082011400d81ad023e055c0e981df03c2022418a843512aa16b40f49050811300ac2418041008a006c0d6811f02ae074c0ef81e10386022421a89550b5a38da044c041035a078408f81c31bea00ac00d804502ae074c24181df03ee07fc2e88413087a209c1f8803501121b4c3ea8205128a15c40e58422840b2514718857312dd07de0f0811f03860d6421a820483bf156c1ba807d03c2070c44188cd11a201847138e371c3e077c21a881903ee38548e58b4b08c22c1c71441f786fa16820efc359119e0f1c70a41d3808206b40f0811f0386006c02281570056000c0ef823d03a61614216843b06b20c540298df503ee0f3c46741d383c2070c001889f11b225741218245085e0d6402981d3105d090e4b68061040109061c78374847b07840e18681086610d410288d883bf006c0228157023e06b4020802b0ac60014001855b063e077c21985b3086210d41eb8375097611541e585af0369077e0f081c3000615841dd8245085e10b41ac8053113e20bc4ae805b079d06b600d8045008200ac00280030ac206b40ef831f023e055c11e827911e508f608f8003118a08f447582450b6610bc1ac88e91036014c2d6803d141108f608f88850006) (q (ReplayFast.packedGroup 6 0x2314297833d078623dc432800d02010dbe00d808111ca07a47b9428f84ee378a0d2c2771bc607bc00d808103ba03f40d2842f051d0dae15281e91bcd0b6e039801b146d09de00d808100e60a8c13b80fd06a624d4147842f085a24e4215842906b224b416d8821003607bc47281a5053a389c1e483c709fe2f5c70342db81fa09dc0028175107a034464f841084ef01cc15180fd003602042b1800505b610fc5a88037023e2bcc2158d0706b224b449588e5053a0d34498844b1266132413b80730546006c04080fd0ac6001416d8b51023e10ac01b8af306b2341c472829d085e069458942db81fa156c0e0811f09be1394570427780e60a8c00d80810ec205d441e893f017609da165c34f07c50a3e2ad811f0816137c27283768383006c00185610a1e26b20abcc9102ad03f60ee80fd003602040018561125e0a3c1dd83bf03de239416d829707b60f640e082ca852f006c2b180050a1e2d4408f41c18382156c1bc80030ac20eec1ed843507b210c414b83b485b730f426f83eb07b610d40ec882111960a5e02f81de851f0d4c00d8081000a000c147888d03de0a5a147c175003602041a9893501fa0a3c3b0893f125e158c2ad80d1019e0de44998639122613e430c836b05b62a64876436b9bca0fec7ce42db973213f486a428f8ac600140ba80d108bd03f600d808101fa07bc0ee88e506a624d457b801b010207a414742c586fe037214bc01b010224bc4728061051f378c7138b991c7909de1478912848301cc116c01b054a3d5a106c1450ee90776039801b05460a945d08b44826b006c28980730102298449a82a3146d03f600d80030ac20efc287856100060eec16d8bdd0a8e006c2b180fd08e6182c303813505be13c411f8bc50512028401140fd8ab62f741ba801b07fe05dc0f980730ac6019c07e88ff044205240f3862f0616098c0e8c285004905265ef891881fb019c2b08003077e0ffc0ba8bdd0776112c25481d1015a03f40a441d183ce019c00d807318de222447d81dd0bce2dca0bbc55b17ba0dd42b08003077e01cc00d8081000a24ac424892f02ee019c22188fd06c224cc22584a91262079c05a8c6f122505de2a38073003602042b1800508e6323c49881e70c0e244c3ee8c6f019702bc4354073841a2eac1b582c50036158c002850f02ee0fcc5a8807306d6006c2878177000a158c22d846b028601cc1b5801b0a1e0b140bb83f3000a158c22d847300ce156c509857b0102037c0f382770cd6032c3428f2882ef01cc002856306d6006c10681e10a1e116c162856114ae020400183bb00f607441208435125624bc499811f06c211cc2214073841a07841b582c50036000c287844b00e60ecc1b7807f00f610d41168c3d095605dc1918325162a08fc14b436f975608320b4c16903c206dc3e6833f926202d447e4073858a0dac00d850f089600141068229191e047c25581e7094e158c5a880030ac20eec12281e10102156c207857b00e60cfc4cf85e10b1a00840358313004e06cc0a480d50aba019c14b433f80060c9c10f8aec80e70b141b5801b0a1e112c002820d0452323c2bd80030ac20eec08f84a7081e12ac0f3856316a209140f080810ab6161c010806b0626423c039802714ee05241448297815a3a72114c56107de2eaa106c20d0036020414b8003058a15841ea83bb06de24ac49d822907d6047c2a784331796076449c88cb0ae60cfc7e3422987aa0dac14b8003058a15841dd836f0036143c040820d11ca12a42558c6d03ce24fc489861504510f5600d8081041a0dac14b850f089624c42b180050db6120c47282c507ea2bcc32482451a0e24b449f892b023e323c1a684a7202e417c83584f512750d565d19066867f072c0e48d848597076446542978036020410688e50c92006c040820d126623941b582c50596158c002855b0c5e1b147c3833f0e5643fc14b8d070a1e047c5ee83d4852f408c7e78933000615842ad83bb06f224bc83c8361158224ac00a909306aa41aa106c2c500061584106829703a20eea14bc20d083e083447782970596158c2ad862f0f2a0aa47c3441f80360dac16280050ac6143c22d846b1a0e047c1eacb5100550a862ad85870b7e0a82106c01b06d6114c16585630a1e001422586db04190a5e229836b058a0b2c00d8563000a000c2b0855b0a1e116422586db07aa11e41dd836f06ea07cc14b8c6d191e12a420f8bcb06fa115214bc2cb0ac60dac00d850f000a116422586db07aa11e400182c50ac20eec5de8b5311da0aa414b8ddf062a10d41578049187a23d44328085107d11e600d850f08962bcc324824511d223b41a688e688b30dac00d850f058a158c00280030ac2116c0e883bb08b211ae2158c8888b3074422982cb06b2083600a83d483a3006c2ad836b0a1e00142b1845b0e9607cc22982c50766090422c83eb0a9e107c1068b6703b2074460444598036156c002856308b61d2c0f9847300ce032c47f441f80360fac2a7820d16ce0764562436b8036020420f893508a60b142b08003077a0b2c20d88d7067a263c326836b1321107e162803705963e0c27e90868837006c0e481cb16ce0fe4106436b86d6106600d85630ab6284c2bd436b858a000c2b089ad0596006c040800508320dac52b8385083d10662b08003058a0efc24183f50596166c88e436b858a) (ReplayFast.packedGroup 6 0x4a20afc547080a1302094c6990c61040e6058383197103be07e8cdc80db01b44738059006e03ec0818143107e221426b80bd01de238a05ec2f5017a058c62a410389be047c21782be81ff129c2c140fd803603f2036c06d057e008207ec325065a0aca077c14503ce03b4308801b06fe016401b80fb028600940108299050a06d4217863311ea20fc47c88850ae2305414087eb0c6e190a076c55b09be0a1c08f8097085a067204ec09d023d037e00d8f1d054a3d02039c4df004100de00d8037168a2e9403940cb85be09f201dc003085a0e2201bc03700360204002803b1266032c06f80ed0af624fc07e80ef1226039430c8f5481fb006c04080ed0af600ec49986c502a203b400d80731f4e43e4807859b002a154c8a990b90e0243dc07e810909fa439a06fc03b0036158c2ad8a130036020406f891301fe006c17482f70d3224fa07fc01b0102037c49d80ff108e00ec49989130c2e09d4265803700e6001408180e500ea01ac4728821030a403c09481fd026a0fcc0af88fc8253006c0408353025224d20afc4e3149904d635f823704622962081c01b010200ec49980df1226185c0658f5481ff006c040803b1266244c30b80cb000a039c0708f5481bf00ec01b80df00d60c2407f80cf01da29ec00f40ed803603b206fc0cb0036020401d8933006e01640028003111a14d406f8699127e0bf40af8717101a040c088c0051632079a06fc01b010200ec49980050006223429a80cb006e01642b182e906160c1c0b5893f03861c5c406811103ce037c14b845f126a03d401b801b07e6160c27c8129092633c47cf84ff21a5044649f89330a6a040e30891968203284c0f340ff83ce158c2ad8c770c5d03be001807f060e0842065c0bb0036020403980cb04a6244c0f380ed8076158c2ad8a12819702ec01d80370ac600140018561019603b422f80ef07761f5c21a811f052e05da077c03b000a158c05d80cb01da006c0408933006e000c2ad83f316a2212450980c103ce244a076c0370076006c0408933000a158452b85630ab6284c14940cb803600ec2b180050f1a04d201dc0370076047c04b801b010203b406588e5006e000c3eb8079090a034427b40ed8076047c209801b0102032c4728649127e1aec01b8059000a000c1f98245085e10b421487050a2224ac4108939125a223449a81850416145c29d80ed23be135449d40ed925a158401a803d18d2075c465403b8036020406588e509be1374015801b0102000c00284df1092032c4728649127e00ec48982f701de158c2ad863109b612fc22e81770a2100ee00d808101962394183803a819700dc02c801b01020014001856103c204041bf8267127e01fc0e18077111a066412284c509be136c424893112760a0401d832301fe079c05d8be90956057c204850f0e260ef40888b15019603b207fc101006e0784001826700fe066401d83250646006c040800509be212449d828109b624c4446817f06fe24fc17d86bb00ee070c2b084a90206143c1de8935162a339428a886b119608fc07f80af158e0c8201dc4df02e600ec131417389be12c453d84f68203006c0408101108e137c0b981c1023d06660e1811e82e7006c0408101108e244c0f0803700e6000c1298199017e22bc068801700ed040600d808112260bcc0f0803700e6158c002855b01ce040406e81730d3224fc077811f034a07042888255126a18c4094c01b21be43e427f8fa681df02ec039801b0102131425784b10956136c26e850f06b624ec49589350c2a04a40f980ef1f1a42ec27e90ae83e73e5c86884fd218903be139837d01dd040600d8081122601cc0028003017e02f41298257111a04040e0811f09b612a41ad81dda06200547dd41c1803602040f08037034a144457b8934834b000c2b083ef080610d403d410198ee00dc2b180050ac2156c09a8a570c62130a07ec563000a1dca05fcb491e0900de00d8081000a000c080822b02ea02fc424888d006e244c05e81ef11ca37640f48af0806f02fc00d80810456083447281e701fa00dc122892b034a000c2b083d1077a0d64496850f08960a741a68930817f00dc241822b034a03f41fa807300360904151827705b6094c52a81f308020e140f78aa4806f08ac0d2810101fa01cc00d80810ac600140018b3f0296070421f803708b613a4579846b06b202fc4248933111a24b40ee892b099a14d420e834f1e6e3bc47878dd31882166c0f481f714d6149451940bf834a03f400285630382116c235801b006e2bcc1ac8101167e000c1f1828f017e224c1a78890817f006c07e81a5006e2bcc1ac83e30456090408080bf109a0d3c425428f800a069407e85630382116c235801b006e2bcc1ac83e312b20d3c4a4427780e6006c151827683bb0014001828f1091070607e81dd034a070420742b7980e0a2c42941dd800a040459f822b003602042b1800303de16e42bd81e70cd6077442488e5180e0792115c101000a0adc07e82450202027407e822b023d0b2e8c7819e851f24cc05f888c834b03f40d2840c84ef0dac16d41a582020bac07e410182022ee413b828f1ee6006c04081e903ba2392080c1ef034a09dc07e80730036158c002828f06de0b6c1b5888502022d4401b811f15e610ac1ac88e90596239a080c01b168a0e9c001856103820a5c1de841b11e2))))) (q (q (q (ReplayFast.packedGroup 6 0x43c49982b711360a6c794403d806e03ec03680f102d2011400b815f02f201dc5c1811b06b2030c4a4882b1312256446a8421007a05fc0908119113621dc5fc8525047a016402d825c82ff0a3400b882b12b200f435d8421030a000c2b083bd13022d942968757059d030e5c185630ab618e400b8377000a05fc493896312a620cc46f841d099200f4061845f0439030e01b80fb02420464452887f0a6a030c5f3844c82ff2e0c2b1855b0c720a3400b8377006e066430c817f023200e42a58d7e82ff158c002845f02fd066629986bb06b200dc07d80030ac2245440f89171192132420e8185007a1134434819902321d5c1de8b6482370114078828d023505fe14986190a4e3d5203bc0f1008a0a3403b811b81f2057c0788045002e05a4036801b0ac600142628b5109c619ac2b78a4d057225244158989130a25d44838981084a061435d84d10a2a14b408d407782f203c4022828d002e156c0368377006e000c2b08b7d23ce043408c866f00ee0ef464c80f882f3057c0788045051a005c0b4806d006e006c2b1800302fe05e433f91e7047e085408e80f916e2182c0da85a7098a19ac24885710572261c4c2890706ce2c420bfc15f01e2011400b816900da006c2b180050852047c2628b5109c619ac2b791cb149a0ae44c0860b129220ac4c4893312ea2c2c212854282f305a42b1806d0ab6057c31c80f1008a005c1bb800506b205e40bf8461048e116c0ce851d03820694411881f083a0d3430c82f719a229020e0c293124e254c126834d20d6094c79a41a5848e070448982f70349070612382f1034b10840c2851d0cd629020cec1690ac601b42ad815f0c720ddc002846108b60a4c12380f1008a005c00d85610d96245c412892d12c6109430c81850a860ae44ad811f0a160fcc68388e903ca094c114417f81e20114146816902fe2dc44bf417f82be03c4022828d02fe06665b8891a82ff05e4036815f01e201141468619057203e20bcc1690ac601b42ad815f0c7203c4022828d002e24744c48933059e05ae4158949084a25641ac803701f6000c123851d069a05ac46a8215023a46a40ea8b2105c6169c483887708da261a0b5c6bb030a006c01e82030582364c6bc8d950d4209620afc1690ab601b42b1815d8c5e079a022c06d01e205a4022814d8ac600142ad8b5109c6163431791cb03ce19ac15c88b9130a25244ba8a4d0af2182c4839005029a3b7a0a1c6350af503c60788143060a058a0a1c0f101de158c036855b0c720094010842f06ee050c623840b02ba0adc194866b17d9050e07880ef0ac601b42ad86390d72050c15b81398cd63c240068d5481e304e40128021043606d421780f100da00dc00d8005000615842ad816902f2079c0b580d502be050c09781250ade193c17285cd053d057e10d817b02ba07ac0af41798ac6156c317416b82d20084217855b00da0ddc01b81e700560c4c0b8840e82d301b420c416380361a6209cc06d004a04fc2ad83770272103a09fc42f079504e607e832d006e0014001816281e30014036856308be00dc282855b06ee187c010406d80da05e467e806d96b601b2076ca170d1e231a04ec5610b960f1456b4087803636bc6c28d331af60f4c6a9406d813a03b426d84c50a8e021c03687a3006e03ec00d8563000a000c2ad816b14ee008401585710b0e0abc01a8139188e05ec191823f0c1612440b48c7f015a05fc02a8a3b16ea04fc2d380f10f1105a62b1860b006e0014087871d00921174261814106be066405ac1690f9a23b405a88e08333040c3e68915122e07fc20e85488273006c076816b14ee15ec036854700420abc01a81b10ae200ac26d80870f46158c002815f033a0c8c11f860b0922066432e871d08ba04cc09c804f1395066626d84c5006e03ec00d80050006049c056817f1476066409f80f183fe03c20cec0370036001400180d506760b5c093805502ff1f3c253856e82bf00dc0028003024a0c4c0af416b810e01b4192817b065a006c26d85630512182c2488003000a00dc07e8125029e472419a85470f46158401081b30e3a01242e685e5081e129c361813313d62aa41e28b611756088448b40ed8a8e01b4256840e810f01b42ad81e7028a0a140da8587085a0e1a036c037000a000c036814501de03b4043828504c6050c35c817e810f01b40a280ed004901b6043806d03c200dc00d8563000a000c2ad816b0076047c31884df0d32050c35c8af502ff0c8c1e641778f9a13cc33188da82d705ac2ad8177023e137c23f417782d6151c2178abe82e7032c11f415f828e0352043c15f023e137c0b5806d03c2006c0a1808702e615ec18941738646047c26f8a770ae21ae4182823f023e136c26f84c500b200dc07d801b0ac60014001860b029e124409380ad02e610fc2828219033207fc07881770de602f468787eb124d021e0af811f09be00940b58a77036215c435c814309b6131402c803700360014001862501aa0af40bf82d305b20b5c09380ad02e610fc28282191476021c0ccc851009e0802043c03701f607fc0bb8087017a21a20bfc15f023e137c0a18037000a47f40b980ff0a0a10220bbc005000622844438899114602d43cb4173803600142b084c314ae142a0b5c037000a000c192832d01fa04a40af811f09be058e0a186b9079904a600d85630ab6) (ReplayFast.packedGroup 6 0x50c794908b214204c41994143803a156c1bc8c6f044208d457c8932827f3cfc81c825320f1046e00e855b06f223ec0a48ec120f208d47f6405d8096015408d8285050e114402e411b8ac6156c132826301b618ba02ec01b0ac60cb4141860b0921012e02a8121006e006c2b18005000604941728491023e04fc319860b00960a0c13284b104c5012e00d8003000a00dc090812505ca124409f835b09be1374262801d0236012c0a1805d12de18544b9405d80ba016403081ef01d5050e4508615114902f649d8615127d017601b80fb00ba02f442b405d806e03ec30a80bd10b5012e0a5801b0006001401b8121024a0b9424885f30e4a007407d8919108a248c48989271112246c48a853703fe1afc20b804b18b61c4c68791bd0e92191428e857302bd012e444801d1232016402e804b03e2207a08dc00501ba158c2ad86310036000c01b8121024a0b94248801d0be6046c274867d03ba050c48c88451246244c493836d05e21f8c8d8919882bf245c2df89208287426c00d82531eb6166c152865e827f17cc00e803701f6006c2b180050006156c317811101ca19ac05b82b71eb63ca478c82a51276211c4998913111a24bc1b6853104a218dc0b3412180362f0208dc037003600140018127025e0b94159405580aa047a080c26904ae3762020c01d000601fc47d804b008103ae47c88f50c2a238a061c23511f5015602a80c300360c8c24884f1064e0c9400e80370ac60014001855b01d61dfc27084db0dde11cc1118101178a142c097832b05fe0c1403f808b15160adc3358f091e7e1b8c72941018186015401b80eb09b6088c1918327064a00742b180050006156c0a7812506560bfc182807f15160adc33580a1062a376a075c01b06461244192856303a5015600d832309220c942b1811f01d60c2418881010cd600742ad837900360c8c278830d006e047c2b1863102de0c0c0b880c309220c9c192800309ce008453b86ef08e602842c382a1178a17042858055183200743e687a700da098448c89170752437a080c01b0646124419285630c66074a075c4e103a5030e00d83230922047c05bc56309c633ca039c037003600140018305062d01060208dc680571ba4046401d8242046c039821f020213142a380c3003a02ec01b80fb0036158c002855b004a31ec015832d050a0a240d980dd01c217940b684db055e169c64c860b006a0f841fc8491021e03aa015c101003a156c63d8547006e02dc015404f809e02bc48241358e4237240f48e8a805701cc00e80c3004a00ac0d181010ab631ec1fa80370ac60014001822301ba120c3d184db096212ac1258a7b19c60c8c092823f0c16053c023814103720b2c08b40738202030c03981010a8e030c00e80370ab60ddc0908243081d048608080f50039046e061811b0202007407a80248237156c06185870202151c00e8037000a03d463d8a77050a02dc06e41018186047c217802100460a3400e855b018600dc080811f085a161c2178021085203442b180cf0c6a05bc00d86990cd6008c5ea811b036a085401c8db08203030c080811f085e04fc0114101818600dc00280030ab60404092811f085a10bc2c380230237030c00e81b514ee0cbc5ea814e8203030c00d855b023e10b42178587004606d4078c327065e0aca061c42b023e0074002833909c2030c141817281870914002801d067200dc2728243044605bc078801b0ac6156c06180fd1426338a078c01b0ac6156c32491c90c5e0992061c4e10ac6182c00e8037048a1394111816f000a0ce4121801b0ab61a643178ad1065a1244035c01f00d602be0278bcd0bee25ea035c55b0ac618bc30580af007a01ac3ca88ee815f156c2b1862f0c1624cc3628847067e3b9a035c06b204207a4707406b80360116152901300223ba201ec01b213e0a9487d401f920e23f448288e1136e2444487804f05da147c148401d8036158c2ad803d048a040401e82450ac6156c31a803d048a006c00e857b0cd50076022801d007a007c0358bdd015e3c6478481a907463d3a035cc310079007e01e842b023e01140d1803d09ca2f741d18393003e2f6400e8293008a00f4122828b236a01ac0d4866103f501d632c844121d9016e15b8bd8808b00f4215811f007a091402d88ad018619ac5ec8927003a248c26584e517ba0114422828b030607fc0bd805900d601d440f88e303fa0bec1d18393052646d4098813511f608941448737197a43fc49091650e75030e215801b03760114312405b803a00f421582450036016c103811f0cd62f645ee80af872601de293829280b7007401e842b048a006c08f84e505162f6433586170c4a22fc022c325064e011200ec03d048a006c2b1855b003a050c4c44045874606d200ec03d048a1a7c335803d048a007445c80450ac6156c34f86390856016c0d3806c80b7260401b801b000a000c0968b69159e241c16a82d911aa261c0c7864b20290076022803d048a1a7c02d866b003a01b64c085630ab61a7c31c891d003601b44998659214241741298f5a80db2604296891d05ee00dc07d810d056e226c5f5816680b710ac01b801b000a000c0968acf01fa0cbc0da83a3023d01162b1803d048a156c34f8639123a10ac08f866b09ca13844298975008a21dc0578ea118163a32022c5630ab61a7c31c80370232)) (q (ReplayFast.packedGroup 6 0x6c001807f00f60c0c00b811f008e012c103404781fa00dc2b1855b0c5e338c55c814c808b010400e830101d20842020c01b01e1007e0128041003e0c2402280ef03ce098c1428283023e011c232804e808f13142b186090c220154232804680ab006c74f8ee9054a24ec2798846808f01d4008801b1f9a0a9480940458036010400f83090ab6158c06d8b0d006e010408f801f01b605b4012801b040e126c56881ef01fa0a0c232806a803f0104012801d006e006c2b180050006158400f80bb02da038408f848309b612c4257860706b6019c0f7804f008e043c08683bf01160154022807480ab006c7458ee91b920cc477340478ac6181c033804f015a183475f8e771d3e3abc77382ef0269007e0208025006e006c2b1855b003e13a4087811f008e182402a8635151612a4241804f015a3ba44ed8e9f23fe3b5a02ac0470082007c08f8037021e1694012801b040e015c31980ad00a9015e2b18609003a156c1bc866b0b561384034805d023603044998985130e013648385f70079011e020801f023e131401b810f0b4a009400d85630ab6019c13e85f30a3611cc319877f1516081c335804717da052c00d807704a624cc4c389890c9a4282023c84512462494493891310d207fc055401f804a00dc00d8563000a000c00f80670c0e047c270804716d204b2023c15f1611007e020801f061a00942b1801d006e006c002855b023e04a41038057008e0de422f866b021a01b40268bd909c201dc09891b50186015200fc0250ac61824020855b003e047c02386351516013c1ad89ca808f13142b18609003a006c002855b040e015c1bc845f0cd616ac0958069009a07fc4c28987131221dc48389810bee156200fc041006e043401285630c120074001855b023e131400f86110c622a2c0fa804f00f6011c0428176808f0b840238b1c803f00dc086801d0036158c002855b040e015c1bc845f0cd601b40268bd909c204c48da801f046a0152026c01d0ab60de42b1860900d2098408d4041804a00dc00d8563000a000c2ad804d024e04bc3fa80fd05ae2c241598609060a0bfc31880dd0082047c02b805a80830074001807f01d62eac020810104aa03dc615813c810b019c05a404d804a013431985630c0e0d6c033804f139501d619f884680ab158c2ad86310c0e019c00d80550206248c4928913124e23ec2fb864d1dd101562b1860700363a2c73e8e8f054a2c0a026c0370ac6156c111804d00aa0adc31a81390ab6158c31a80370036001400181db024a1a64191814e80ab00dc2b180050006156c03a404d804a013401b82230ab6158c002800300aa03bc0f38145024a18bc0a3830b1912074406a4055804a013401b8223003a156c1bc8563000a000c15b863500aa049407e81db0cd6047c79f8e531e523c242708235159a23fa02ac55b0ac618d415b8025009a00dc111801d06f2006c08c814700aa322434c8325047e182404280df084d021600e8149184623fa02ec01d0ab60de41c840558ab6158c31a82b7006e088c00e8379004a006c335811f1e7e3d6c79484e1054a113c49583611265013601b82230036158c002855b0c0e116c0338055009a0adc31a805d010a19ac2858f4b183a3d648c08b291209021601b811900ce007400d80050006158418b8c6d0776460403f804902660c543168b96809b158c3038067000a116c00e80370036000c2b0855b01de079c0a281250c5e051c185850b01aa0eec026804900f2472418a81b9015e18b46fb4055806e088c2b180050006156c02a807581de079c092862f029e0c2c196826280ab00dc111801b0ac6156c15b863500ba053c08c832305c2015202ec55b0ac618d40338037000a000c09285ab03b619aa02ac0550c4a19aa02bc01d0ac600142ad84db00ad015600d8f5b1e523c246aa82a50392232a025c5630ab6137c5928634804b01540b18055024200dc2b1855b00960174318814300ea0d6c08f84dd09be009405d816d03de021485c85630ab6017431880750096047c26f803700aa050c26e802502da07bc1ad812101762a5c042c01b01d62eac14e8085017a0954065c2a520b1021600e801b1232211449189271236245420b81ff0d7e14dc089834d10d2245c17287250b8a16fc24888c9124217cc0fc839a804b156c00e835b0ac618c401b8005097e11740878167010a032c01240858ab6158c318803701f6006c30580ad0922040c15e88451246246c042886882cf009406580ad0301032e065820482bf0a24012407582be01743358143000a158c22d801d0ab60de4318804b00aa048401b801b023e05ec262816702d217cc305816b021e2f6403680771226249c48d8075123d01b6036898882d7006c06584f1003a00dc00280030ac204b428583bb068217145f28177002642e20b4c01b09222cf417285aa82cf19ac2b1855b0c62006c05b84e50922053415c832f065a0b9417181b5002e1f84499891d12ea2624150816a82bf017418c811e8287017400286330286328c070414380ba18cc335855b0ac618c45ec805d0c6619ac00e855b06f2006c37785630c620154090811f0286138408d813f11fe057c8118fbb046e416a0afc10304a6427c11d8fce829700742ad837900360a4c811905d054a24ca0a1c01d0ab60de4230801b000a047c270847309c6038408d813f11fe) (q (ReplayFast.packedGroup 6 0x116001911e8083000c521403f800611a201dc003170100e60018082806f000c3d9403380061cb2004c003001100ae0018566804b167455d401b80360dda011c49507d22bea010c56d02a9007e2b6803306ed007623a806e803703fc1ba4019873a33ea00bc5970199001627184e10041000e00f8003086210d401080170a8e05f2001c025000a007c00e801b0006158400c81ef012e01e418680e916da0cbc02985cb09e202746d44019806e00940028019002e007c2a38413003a000c4798039103601ec13d808d0da61f54011802b0baa03e42d383350095008e00f8025003a10f41cc800300f6006447485610776001400b80530b96008a01cc0250ac2001400f809b012e01140288208806f0094001801d0ac20eec0028019002e007c1d08487087a026c04b804500a2021c0f788c516ca23a2012c003003a15841dd80050032005c00f84370876018c02385db00920d6408e803b11d2014c011c8c516ca021a002c019003e00d40118025000a10ec2ed804903b204da012c01f0046009400e8003086a00dc03d80e900f100de0f7801f00460e8421a8021086600942b880350032005c2a388f3006e0ba419181d5165a238401f80191036061413d801f082600742d0913b062a09c441e88e2806f007400f8433086a006440d88f3002e05ec18a85a08047006400b801f003a006c0018047000a10c421a802100460a340da83270082083c472807b02f60c5470682a51c79001602780350032007c2b0800511d231a401b809703dd00de01a899b03b2007401b801b000600e4392896100aa01e4086810f125a256c329870c80ab266c00c88e9002e0074330813b03bd013e01a8019002e007c00e80030ac20f041dd804f008a076421e85c718d20e3c171807b011607541938041028a05ec47288e3062a08b41298e00809f0f040028003003a15841dd8035003e00dc07d801b0b96013c21e803907321c9450b88dd11a2206446c805500b201e44a1810d021e1b8446588d70ed209fa02ac019118a000c00e856107820eec00b857f0cc20222027c5610782172c0028003003a0eec00c801f0872025c1ac8a1703de2312002c035002e007c01b801b000a000c2d381d9013a13c439282d9064600e4092809702f5012e00182948093007c21d801d006e000c0f7821302e201e200cc01f003a000c0f08019012e01ea00cc01f00920e8400c843b00c600840d180e7003a07845d580170036012c18a8151188e0154116804f0195015600e892f00be2082027c6cd1755012e5d58017003637647008e3d04a60a948b040498032011e00f84370876018c010828d1979006600b801f0a8e00642188435007b05f40104019803a007c00c843d07320a7458980150279006600e801f000615841dd855b0872026c1ba804500a206b40594017803e006421d801708ad006600f803d0032026c0224019807a007c04d801f002e309c00f803d0ac2014400c80470006007421a83bb08720d6400d8563043606d404b832d01fa0a248e484f10c122d74104809d01d9011e00f855b0872161a022c01f086a158404c403d802e007c00e80370d4a0114640802b8042000c00e8561003e10c41dd837b0826309c385803d02c2085408e81b50b4e0cb407e828503aa13ac1f38035041600ac2ea4045803a00dc35281ef002e007c00d8561004210c48f385cb041200e4392809d001a401a01ec01f064a0c9c64081b48033006c34c8311002e00dc00d8005058a088a00bc01f002e10d401e801d000601e40f78315169e007c00b8431086a008c00e8003007a01e401b801b000a472c4d083d707ca0764646850b08962d2c072806723ba0c546fa81df0c5a231a00bc01f0b9e00f407980450006007400f8017195200640f7831c802f000c00e85610776007c21e8097002e156c2c5801d00920a74023896d128a22d42bb8b94808f01242ad858b003a0dd4023804b116222041be80611c3d012e2ad801d06ea012c44780610125012e1be85771c3e018444f404983de156c2c5801d06ea23ac47988e7115215dc023ce3121ae0fec8644045800600742b083bb003e00dc031843b197a01e42ed81ef023a0c548f3804a807b156c068803702de033c2b181630c720eb2012c01f013e06c43a1401f803e078c022801d0ab6011c1bc803d003e00dc00d8563000a000c2b0863500aa013c0fa811f0c4a2d4427184e5016e0094191830500e629348e58463024a0eec08b814f04be01240a48141062a0e02027c047008a19ac08f8025808e156c2b18045003e18d401284e309ca02dc526804f00ba046c82d8253213d0156023855b0ac6011400f8635007a009400d80052392055c07c8b7116b21824272804f18da05348e5866b01a6052c08d80c9213d013612a82531e89011602385630ab601140ae81e3003d0116022801e8097077c05988c4808f30f400f403d803e30f400f81a7003e158c2ad803d0c6a18bc022c2870616078c131403d803a00dc0018045007a05c403f403d808a0c1c187803c808b007c022803d050e2b44088403d8cd600f2022c01b0c4900f601280371572011c022801f0ac6012c4998985009a333430389750bea00f2026c9850ac61824026404b806e2ae400f82b9023d011e00e855b06f225c44c38951124a012c4ce4045808a011a025c3610c2e04fa023c01f003a) (ReplayFast.packedGroup 6 0x16c6e88ddd1bb611bc6e7405b80da01e400e839700b6021401f804b0b3a02546f58dfb1bee048c6da40958022030c6dc4085872e00740428011018627c202dce071c0a37a46fe8e030b32016a03cc06d02b601b43e24077801e2a72036c06d0ece01dc03c8f0b06623c2203cc3a714ba00445568e5280ef2d2477b406d80da01dc7e5807714fa01d203bc07707a64042036d01f00da3ef404180b51f7501b60368011012a3bac1d3800d002235441c682bb0e3e01e204ac011001a025482b80b584ae02d401f804a812b16646a7801d072e01bc2308d4d022a17fc6a3406d80da02545418fe2812b025401f804b016a095c807406d802a0044759801500da00fc02580d7016b054c15380b4816f0ac47f040b589fe275a021c345071a26643d88009086a010c5dd40b3838e39d2058c2cd1bed02ae27f8aff054e1dec8a287270b79027623883b8813717bc64b40998b3e062203cc2570cb608d4747405f84aa196c8a387d9063e2aec119822f05e214cc0d5878480a7054c1fd872880a3001c0348ff5000e39d453980071fba009402f800700a20954029804b01463c1424b803480a301440038021201d017e0288a73000e39c47eb800b1ad600844cc900107d21f447fd4051800e39d40038029004a0144127886d00a713ec02985710106401c02f900d038e119c3134051805200940038e7504a6001c01a84951fd100d605c8ba7088a02c42fe4029800e3ff2012c0071f95005e2ce8098800f01a40038011006a3b1c01a8011001a108c0128007002e0d941a4802906ca00440068015014e186c7558d4704a6164c1f480aa806b00440068015004a005c03480791d8a0144053803480a301a400b802508460054006801100f200d400a800d00223b1405289fd1d4e350c2eb8ecd0b2601441f2839d023d01e603c8422805301146a340258052108c059800704a61fcc0d48024805300a404d8079016500a604d80b30052001c05b82c2813702cc01489c5002226ac049c59d100d017e2cf805e805300a404e809b002e02dc049409d8136001c03480ad0fbe01e60d480788137005c4e28343008a27c2049c04b004700b406e40078126004400684230166008c00b859d016e012c00382530f71001e003800113ba023c0e2839f13a6011a049c011002a108c0598023016e012c0518e4500ef094c2ce87b880370e5400d4023802e008c01680dd00f5008e008800d002a008c034804b002e01dc1a485f101261b6c23a8035008a35343768d3e8127005c00a800d0022008c03b8349008a350203bc011001a16d41a180451a89006e2b5801a8047012c01480b7004500a6008800d002a01a401a8016804701a40258017002a0034011859d0052271201acea70066350a014c1c50126121a011d0610066360200bc069015e012c014801700460324051859d002245cc0654023802e01a4057804b0052028c0538015001a00446958dc11b6636fc6dd80c1038a125405e84611421005e03480af009600a405380770046005400880171d52038474b40178146026c06d8011002a00d400b80d1019d008e03b8069015e012c01480a7002a00440118ea913f60e5c2438c931d6e0f041b18ed28047028c04d839701b6005e0088eb5002e008a04dc011002a0272014c0110052371a03cc59d00aa195c4e18abb044206dc8aa80e2805301e403480af0096026c06980df005202d4070c3430022036c0208ec51d8e39245d984750bae3b3205ac011001a02d46a140df81a601a4057804b005201d42ce8597012e0d0c008804100473b240118e48812f00346ce4029802201a4057804b012e036c01440978022003406d8d42805300a404b409b802201a404d80d31d9602d60f4859d034202d2069c011002a01a404ec0750b3a3a9a04dc00d002a01a406980750b3a165c04e809a81a7003400a8069015e012c06980db8b3a01d60f4807481a7428c06d8d8c81830e5c6de4097812e3ad203cc0111b7201a4057804b138a00440068e951a7e167401480971d2601e406980c080f3167464981a100f23a6a03fc34300fd03761a1800881b700a404b40d59c923ad47638ea70bae007476640d383421c8a057c069015e004405b8e9c815702ac76c40d19a86199475340cf802e3b22065cdb31b7226946e140c9802236fa061cdc91b86175c6d940c194423a62029c59500a502f66e280231b6502de2ce82a300a902d63918731239e06448ce407580ea195a059c069015f004476540ad8022217a055c5950f71027e2ce83950ad61ff204ec3971926365a04dd0bf072e42aa04cc999012601ba04bc3450011024e23082ac811b17b4252408b83362ad203fc0a30011018e50f89c9066e0f7421485090b4629c400f91cb0aae146c031872e80d3022c034807f0105022e03f824e8107020c6b740898b2e073c066408788c20712042cd2d001636d2041c00b1ce901fe03b806900f700540088eac80f307a4398826e80ef00340088d4a80eb06440664073880e092419b837280db00544f6406b87be0fbc17c406980322ad200bc1cb002d018e3588323060a1fc2030c00d13e9017e1f4818880bb0a9402a405b84ae294202bc3e300ab1ef436783b70379013e0278d5c80a74494230913f06b901468e584770fed013e0228de280973d940088e628007000c3aa404980062a7a023c003035d)))) (q (q (ReplayFast.packedGroup 6 0x140c81683f900ed00f604a80368077004474389b51cad00c60cb851b00dd00961298030800b0094002400180d6000201cc039001e3ff201cc0231fd200e47fa824f16f6020a01cc04f049d009e4d083a519a60f74013812b168d000600083f707be022c1de4035a2ae0a8c36e400f801e00a2004c22722f61cf42309139001100c624a8034805f000415481650b1e041a016c00d00223542015c0231fc900a60118fe8804f0f7404c4025871a01bc0cb818a800b00c41a3819700fe0e345bd91cb06b2001401e80a1079e086c27187188047093c0348ff50b3a008c0128001014e02947e5804b1e0a0a8c7db825300a61b246fa81e10106023c013859306460c9c1f487fe804b008c0348fcb1fea009402582a301ba17ac8068ff50b3a0d0c73a80830dca011439c8df5222e1ccc7db402580760092011c0691fea16747fe80231e0a006624a80191661008e7fe80691fea167401180bb100e21b2011cffd00d23fd42ce8023100e3d92011c023004b37d42ce8b56803f0f7404e831a803b00041a083aa802f166c80840098f7e0eba001c00320fe005c0278008802f000c007908680130d54001c017004a003c014838d072e00740158fef1fe2000c8e5801f00a228142308ff71ff20a943a74003871a005c7cd8345000600246b4802d1bde02247f989a106b2010c582811e80570074014838d002e00947cd800700da00ac051801f009a179c01f402b868a000c006800700ba367a00ec0251f6200a41c68017004a3e6c015802f2396028c00e402f868a000c04b402b801e40ea00ec01f08c240fc00e8a751e2500a6012802914e63f52014c0ad004b00a40278024805300bc012859d0052003c1c68345002e015c01c80410146472c02180f5079e146c4d083f1019a38a2014c025005e005c02b802b001e0e5c2ce80290092094c3de9191008d01267808f470762375a023cb370bce38b2015c00f005201241a2838d23962664016802b0782003c4b283f506e6136c28d83ce800b00140234057801e3e7a017c025071a00bc8e5835908c20f042ce89b2809f16741c6835923961184027403d871a11dc01e843500b5013e1e089b28057151c21a8046804b29cc4e6802500560d1403c859d00820194152805500b23bea012cf8b002f005c012907e807f001c03d402580ae009400b803f00420e341cb804f21be01f44d091cb0a36435c02f90dc809f0e348e58ff5000e118489284fd00f5009602780170049017e13c8eca809f005c7fa8017009e015c003806c80af005c81e404f94e6013c00b8fd4809f005407d804f000e015a027c015002e409a01fc017001e434a00bc04f002e00fa027c03f071a003c027835907822784874404f801e013a01fc05f007e2e8a02fd067007f00fc1a8803f013e16743e3856d0f5613ec1af91252222154c89e91370a3a1bfc8b483f5082a04142248483098e14c41b9837b00be455c8a28cc11fb242d400885ed236d017e7ee84c70caa43fc4e1875922ae451400881a9134a15f4360808d236d013e0149042807f29cc01f40498b3243a201fc00f06e100be007904280573f74003902c801f00ac0078187014a0122007c02b001e289c50e8582804b3a540099060803b019c7d8401b84ae2b4c32d400f801e006c015400f805600ec017800f03ce0094040801d203e3c94847909b1f06427484c825b0c760aa45994025805e009480f402f805600ec01f800f013600bc042804f1eaa43e402cc2530bcd013e048804e805f003c01f8007003a403c04d8091005e191c02f8f9b18ce3e8402c8fa480bf001c32380d90e6e46bc0628ff5201a0164801403f805600ec00790571ee60244151803f005601cc64d903c801f003c1aa402f84aa3bcc2f382a31eae458c0178a5a80b3167402f403f8bce4162007c02b007600fc055802b00b20d1404880b1001e0214027c5e722c60a8c7d4400f800e10fc7ee8013001e013c1518a8f22c5013e527804e81633dcc81e82a3193500be015802f080e140c52540ab81561554015802f080e0eec3eb8435023e129c53740ab8056101c0858a94810b16740364049809201e2036c59b21c100ae036809b010a00ac7fa408580da021404dc197071a30cc8e5408580da0e5c042806d0056061c1a5835f0022035474a4085810a01b404d82d107be0b9a04dc08500563ec2042c06d010a0b441ef800d1af902562cd805c810b00ac163407b80223b3a036c07b049d019e11a8e82807f2a5c85c402b805612cc2b68a1d1a2100ae01580379d3a00447e5402b805600dc01f818700ce004478240679c7e001c720403f806e00fc0c3838d00de11c401e8ca1030e016e050833504362dc438c403f805600dc0c381e7003a00fc03381750096016c1298257185e00447dd405b80b616740368007016101b66db80111bd1016e0a98a6d00b6001c059405b80b6004411c8fb880b739a411b8e8a806f00dc5d19067006f00dc4fb8cf9006f00fc015804b139a001c0ad8037002629ac73c403794d602da015c345006e15b425985ef04d6026c1bc802b07ea164405385ef0096016c4e080ab00cb0aac7f1405b802a004c5d180ab1cf500de02d8187169e016c0c3806d00f200dc025859d06aa07a415186c9037e092c39883570e020544084806509d20fd41f64079831a27dc4f48d4080db061c4e6405b80da) (ReplayFast.packedGroup 5 0x3c0008257092e16ec7b88a732056002c21f8004802700040078497006e0124230801a8017002c81b80098026004400480288027005c01b800104a6010a004c00f087e000405d8009002602a200bc00f087e000405d80090152002c0038e750352004c75c4009801200dc0008253000e29cc00b80551d55005e5e48009806e002411a824e8013002401b400b802e0004007843f017600d44e640078016003c000801900160e5c00387ae80172734003c00700160ad200bc0370002094c00b819f007e068c000800f092a00dc12987650de20da44f980c6802f43fc020400b802e001c01b800104a615c402c8a7305ba3f4a003c039006e00040058087072e0114000801d000e00dc12991c0803b000402b800e800f39bc0038ec2802f00dc00780250001004e0028002801f00dc009800f002e0004129801d0046085c39b873921fe445c0cf81910099008e129819503260134880819e803b293c0088038802f004c3d2800e8027073476a80010026094c02c8ffc80270e2c7d9400b84a60162004c00104a6012a000c009000202fc05180a50016017c7c4400b802e002400080bf014a002c5078a03140e001c11a805b2161002e000801313f100260048001017e0294005802a802f000405f80a52085002e00880011459002600180bf000202945bd80611ff9000600080690005000600b803d14a6008c00b803d000240f4005801d0e62002200ed13922d22c3c4e64009854613ec01e804d139a0654004400b802e00f416480228003008c00b803d00161bf400091810b46118400e8e7d005e409200ec0bf002e00f401186fd014a0074051803a8017008c00b803d139a00f405f80a5003a011c005901d1d0e08d4013400b807a26d40058e7c805f0aa427e84470f221e3c6bb86ff222e0f7c017400b801635da011c023002d00f601e80af004500f605f80a300ba269c003803d1ccd005e53981ed00ce019401b801701263ad2033c065006e02fc0528017180639bc00e89b51d75005e00b802880cb02fc0518a2f1509017e0098e5e80bb0044011405b808a0ff202cc2350095015e24a8048806b3c5c00c9042802f005c01a4009802e002202ac0171541006e00b801a80a7005c03a4051802e0152027c0170b61013600b89a88097005c32d4049802e2c1a023c1cb16d5006600b8018808b005c8a84043802e2aea020c0170ca900fe00b8552804f005c136401f800e00e200bc01f002e01a4003859d1fe9005e0428a650072166c00b8027191600b2013c59b0555005e00a8016803f273400f859720a2167481e859b20b205641ee8487004d007e2ce903d0b2e41442cd9059003e)) (q (ReplayFast.packedGroup 2 0x244e6800b004200040049056800300240028037001e0004027905504ae29cc00185e7002617a481940038012001401b800f0002013c82a800b0062000a002c009000e002c539902b000a00848264005800a002c004800714e640ac82780030016003c21f80010176018c05440058016000c0048007006e) (q (ReplayFast.packedGroup 1 0xdc0038071007200140164007807200dc0028007046a00241528d50801300dc0288038800f003401c4005803e1f02000c0010065000e00f8dca8003) (ReplayFast.packedGroup 0 0x380370f8200e400a805100220a9402987c1000a000c0008eb2800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35552 : (runProg 6 (evenMask 217) (s35552,get4 s35552 0) p35552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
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
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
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
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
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
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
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
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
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
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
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
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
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
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h67 h68 h74 h82 h83 h85 h89 h110 h111 h114 h119 h124
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35552 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R Z7550 u82 82),(R u65 Z28 65)⟩,⟨(R u32 Z1212 32),Z5071,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2004,Z6100,Z2004,Z2004⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7103 u55 55) u83 83) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z353,Z4190,(R Z7710 u89 89),Z353⟩,⟨(R u32 Z1432 32),Z5263,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R (R Z6386 u55 55) u82 82) u119 119),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3166,(R (R Z7218 u74 74) u83 83),Z3166,Z3166⟩⟩,⟨⟨Z628,Z4434,Z628,Z628⟩,⟨(R u96 Z1600 96),(R Z5548 u124 124),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2319,Z6648,Z2319,Z2319⟩,⟨Z3447,(R Z7313 u82 82),Z3447,Z3447⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4674,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1840 u4 4),Z5749,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2661,(R Z6984 u89 89),Z2661,Z2661⟩,⟨Z3671,(R Z7439 u89 89),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4006,(R (R Z7585 u83 83) u89 89),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1255,Z5127,Z1255,Z1255⟩,⟨(R u48 Z2045 48),(R Z6194 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7143,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z403,(R Z4242 u124 124),(R Z7732 u89 89),Z403⟩,⟨(R u21 Z1481 21),Z5330,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2212,(R Z6494 u89 89),Z2212,Z2212⟩,⟨Z3223,(R (R Z7246 u74 74) u89 89),Z3223,Z3223⟩⟩,⟨⟨Z660,Z4498,Z660,Z660⟩,⟨(R u32 Z1642 32),Z5597,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),(R (R Z6696 u55 55) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3503,(R Z7346 u89 89),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z4726 u124 124),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u68 Z1863 68),(R Z5811 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2713 113),Z7017,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3735,(R (R Z7475 u55 55) u119 119),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z276,Z4068,(R Z7611 u83 83),Z276⟩,⟨(R (R Z1355 u82 82) u89 89),Z5163,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2084,Z6255,Z2084,Z2084⟩,⟨Z3075,(R (R Z7175 u74 74) u83 83),Z3075,Z3075⟩⟩,⟨⟨Z522,Z4306,Z7775,Z522⟩,⟨(R u32 Z1521 32),Z5414,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2240 u111 111),Z6547,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7263 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z694,Z4554,Z694,Z694⟩,⟨(R u96 Z1658 96),Z5686,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),(R Z6907 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3563,Z7369,Z3563,Z3563⟩⟩,⟨⟨Z1095,Z4854,Z1095,Z1095⟩,⟨Z1924,(R Z5863 u124 124),Z1924,Z1924⟩,⟨Z2775,(R Z7046 u74 74),Z2775,Z2775⟩,⟨Z3794,(R (R Z7513 u82 82) u89 89),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z320,Z4126,(R Z7689 u89 89),Z320⟩,⟨Z1396,Z5217,Z1396,Z1396⟩,⟨Z2136,Z6320,Z2136,Z2136⟩,⟨(R Z3131 u57 57),(R Z7196 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z562 u67 67),Z4370,(R (R Z7814 u55 55) u119 119),(R Z562 u67 67)⟩,⟨(R u96 Z1559 96),Z5499,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),(R (R Z6586 u55 55) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3392,(R Z7284 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z743,Z4614,Z743,Z743⟩,⟨Z1770,Z5723,Z1770,Z1770⟩,⟨(R u113 Z2517 113),(R (R Z6946 u82 82) u83 83),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3644,(R Z7403 u82 82),Z3644,Z3644⟩⟩,⟨⟨Z1148,Z5053,Z1148,Z1148⟩,⟨Z1960,Z5942,Z1960,Z1960⟩,⟨(R Z2890 u119 119),Z7076,(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3855,(R Z7529 u82 82),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3883,(R Z7558 u82 82),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u32 Z1219 32),Z5089,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z6120 u83 83),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R (R Z2994 u114 114) u124 124),(R Z7122 u89 89),(R (R Z2994 u114 114) u124 124),(R (R Z2994 u114 114) u124 124)⟩⟩,⟨⟨Z377,Z4206,(R Z7715 u89 89),Z377⟩,⟨(R u96 Z1450 96),Z5267,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2197,(R Z6393 u82 82),Z2197,Z2197⟩,⟨Z3180,(R (R (R (R Z7223 u55 55) u74 74) u83 83) u119 119),Z3180,Z3180⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4450,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),Z5562,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2341,Z6664,Z2341,Z2341⟩,⟨Z3454,(R Z7318 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4690,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1846,Z5757,Z1846,Z1846⟩,⟨(R (R Z2676 u114 114) u124 124),(R Z6990 u89 89),(R (R Z2676 u114 114) u124 124),(R (R Z2676 u114 114) u124 124)⟩,⟨Z3680,Z7446,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4022,(R Z7590 u83 83),(R u65 Z225 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5139,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),(R Z6216 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3043,(R (R Z7154 u55 55) u119 119),Z3043,Z3043⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4258,Z7739,(R (R Z455 u74 74) u89 89)⟩,⟨(R u21 Z1486 21),(R Z5337 u124 124),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2218,(R Z6504 u89 89),Z2218,Z2218⟩,⟨Z3234,(R Z7250 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z667,Z4512,Z667,Z667⟩,⟨(R u96 Z1646 96),Z5636,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2402 48),Z6712,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3515,(R Z7351 u89 89),Z3515,Z3515⟩⟩,⟨⟨Z993,Z4757,Z993,Z993⟩,⟨Z1873,Z5816,Z1873,Z1873⟩,⟨Z2748,(R (R Z7027 u55 55) u119 119),Z2748,Z2748⟩,⟨Z3760,(R (R Z7485 u55 55) u119 119),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z288,Z4080,(R Z7617 u83 83),Z288⟩,⟨(R (R Z1359 u74 74) u82 82),Z5178,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6278 u55 55) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3107,(R Z7180 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z539,Z4322,(R (R Z7783 u55 55) u119 119),Z539⟩,⟨(R u32 Z1531 32),Z5436,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2247 48),(R (R Z6554 u55 55) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3320,(R Z7267 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4566,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5699 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2482 112),(R Z6912 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3589,Z7380,Z3589,Z3589⟩⟩,⟨⟨(R u21 Z1101 21),Z4904,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1931,(R Z5867 u124 124),Z1931,Z1931⟩,⟨(R Z2782 u114 114),(R Z7050 u74 74),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3823,(R (R Z7517 u82 82) u89 89),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z334,Z4142,(R Z7694 u89 89),Z334⟩,⟨(R (R Z1410 u83 83) u89 89),Z5229,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2155,(R (R Z6334 u55 55) u119 119),Z2155,Z2155⟩,⟨Z3135,(R (R (R Z7202 u74 74) u82 82) u83 83),Z3135,Z3135⟩⟩,⟨⟨(R Z586 u4 4),Z4386,(R (R Z7829 u55 55) u119 119),(R Z586 u4 4)⟩,⟨Z1572,Z5521,Z1572,Z1572⟩,⟨Z2295,Z6604,Z2295,Z2295⟩,⟨Z3397,(R Z7291 u74 74),Z3397,Z3397⟩⟩,⟨⟨Z748,Z4626,Z748,Z748⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5731,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2603 113),(R Z6951 u82 82),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3652,(R Z7410 u82 82),Z3652,Z3652⟩⟩,⟨⟨(R u21 Z1160 21),Z5058,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1969,Z6044,Z1969,Z1969⟩,⟨(R u113 Z2924 113),(R (R Z7082 u82 82) u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3861,(R (R (R Z7535 u55 55) u82 82) u119 119),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3974,(R (R (R Z7563 u55 55) u82 82) u119 119),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u96 Z1235 96),Z5100,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2029 u111 111) u119 119),Z6168,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z2999,Z7131,Z2999,Z2999⟩⟩,⟨⟨Z382,Z4216,(R Z7720 u89 89),Z382⟩,⟨Z1466,Z5283,Z1466,Z1466⟩,⟨Z2201,(R Z6422 u83 83),Z2201,Z2201⟩,⟨Z3189,(R (R Z7238 u74 74) u89 89),Z3189,Z3189⟩⟩,⟨⟨Z650,Z4466,Z650,Z650⟩,⟨(R u96 Z1608 96),Z5573,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z6676 u55 55) u119 119),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3462,(R Z7323 u83 83),Z3462,Z3462⟩⟩,⟨⟨(R u2 Z895 2),Z4706,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1852,Z5785,Z1852,Z1852⟩,⟨Z2681,(R (R Z6997 u55 55) u119 119),Z2681,Z2681⟩,⟨Z3703,Z7453,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4038 u124 124),(R Z7595 u83 83),(R u65 Z238 65)⟩,⟨Z1312,Z5144,Z1312,Z1312⟩,⟨(R u112 Z2067 112),(R Z6224 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3047 u124 124),(R (R Z7159 u55 55) u119 119),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u2 Z473 2),Z4274,Z7753,(R u2 Z473 2)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5362,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2225,(R Z6522 u89 89),Z2225,Z2225⟩,⟨(R (R Z3258 u111 111) u119 119),(R Z7255 u74 74),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z671,Z4526,Z671,Z671⟩,⟨(R u96 Z1650 96),Z5658,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2406 48),Z6892,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3524,(R (R Z7358 u55 55) u119 119),Z3524,Z3524⟩⟩,⟨⟨(R u68 Z1034 68),Z4779,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5837,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2755 u50 50),(R (R Z7032 u55 55) u119 119),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3764,(R (R Z7493 u82 82) u83 83),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4094,(R (R (R Z7623 u55 55) u83 83) u119 119),(R Z295 u66 66)⟩,⟨Z1371,Z5185,Z1371,Z1371⟩,⟨Z2116,Z6287,Z2116,Z2116⟩,⟨Z3114,(R Z7185 u74 74),Z3114,Z3114⟩⟩,⟨⟨Z545,Z4338,Z7796,Z545⟩,⟨(R u32 Z1535 32),Z5462,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2254 48),Z6561,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3331,(R Z7272 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z724,Z4582,Z724,Z724⟩,⟨(R u2 Z1730 2),Z5704,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R Z6916 u74 74),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3614,Z7390,Z3614,Z3614⟩⟩,⟨⟨Z1114,Z4926,Z1114,Z1114⟩,⟨Z1946,Z5871,Z1946,Z1946⟩,⟨Z2840,(R Z7057 u89 89),Z2840,Z2840⟩,⟨Z3829,(R (R Z7521 u82 82) u89 89),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z341,Z4154,(R Z7698 u89 89),Z341⟩,⟨(R u32 Z1414 32),Z5242,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2164,(R (R Z6352 u82 82) u83 83),Z2164,Z2164⟩,⟨Z3152,(R (R Z7208 u74 74) u82 82),Z3152,Z3152⟩⟩,⟨⟨(R Z591 u4 4),Z4402,(R (R Z7837 u55 55) u119 119),(R Z591 u4 4)⟩,⟨(R u32 Z1576 32),Z5530,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2306,(R (R Z6614 u55 55) u119 119),Z2306,Z2306⟩,⟨Z3428,Z7297,Z3428,Z3428⟩⟩,⟨⟨Z764,Z4642,Z764,Z764⟩,⟨Z1799,Z5741,Z1799,Z1799⟩,⟨Z2628,(R Z6956 u82 82),Z2628,Z2628⟩,⟨Z3658,(R Z7417 u83 83),Z3658,Z3658⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5063,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z1975 u110 110),Z6062,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2936 113),(R Z7089 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3866,(R Z7540 u82 82),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3990,(R (R Z7579 u83 83) u89 89),(R u68 Z185 68)⟩,⟨(R u96 Z1242 96),Z5110,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),(R (R Z6180 u74 74) u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3018,Z7138,Z3018,Z3018⟩⟩,⟨⟨(R u68 Z391 68),Z4228,(R (R (R Z7727 u55 55) u89 89) u119 119),(R u68 Z391 68)⟩,⟨Z1476,Z5305,Z1476,Z1476⟩,⟨Z2206,(R (R (R Z6436 u55 55) u83 83) u119 119),Z2206,Z2206⟩,⟨(R Z3207 u110 110),(R (R Z7242 u74 74) u89 89),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z654,Z4482,Z654,Z654⟩,⟨(R u32 Z1632 32),Z5583,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2351 48),Z6686,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3467,(R Z7330 u83 83),Z3467,Z3467⟩⟩,⟨⟨Z941,Z4718,Z941,Z941⟩,⟨(R u68 Z1857 68),Z5803,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u49 Z2698 49),Z7004,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3710,Z7460,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z261,Z4058,(R Z7603 u83 83),Z261⟩,⟨Z1317,Z5152,Z1317,Z1317⟩,⟨(R u112 Z2074 112),(R Z6241 u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3051,(R (R Z7167 u55 55) u119 119),Z3051,Z3051⟩⟩,⟨⟨(R u2 Z479 2),Z4290,(R (R Z7764 u55 55) u119 119),(R u2 Z479 2)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5381,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2235,(R Z6530 u89 89),Z2235,Z2235⟩,⟨Z3264,(R Z7259 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z679,Z4538,Z679,Z679⟩,⟨(R u96 Z1654 96),Z5668,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2410 48),(R Z6902 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3557,Z7363,Z3557,Z3557⟩⟩,⟨⟨(R u21 Z1046 21),Z4814,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1918,Z5855,Z1918,Z1918⟩,⟨Z2763,(R (R Z7042 u74 74) u89 89),Z2763,Z2763⟩,⟨Z3771,(R (R Z7498 u82 82) u83 83),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z300,Z4114,(R (R (R Z7629 u55 55) u83 83) u119 119),Z300⟩,⟨Z1378,Z5197,Z1378,Z1378⟩,⟨Z2131,(R Z6306 u89 89),Z2131,Z2131⟩,⟨Z3121,(R (R Z7191 u74 74) u89 89),Z3121,Z3121⟩⟩,⟨⟨Z554,Z4354,(R (R Z7808 u55 55) u119 119),Z554⟩,⟨(R u96 Z1549 96),(R Z5478 u124 124),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2261 48),Z6576,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3339,(R Z7278 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z738,Z4598,Z738,Z738⟩,⟨(R (R Z1761 u66 66) u114 114),Z5712,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u113 Z2513 113),(R Z6935 u89 89),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3618,Z7395,Z3618,Z3618⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4985,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1953,Z5922,Z1953,Z1953⟩,⟨Z2866,(R (R Z7064 u55 55) u119 119),Z2866,Z2866⟩,⟨Z3842,(R Z7525 u82 82),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4174,(R Z7703 u89 89),(R Z348 u67 67)⟩,⟨(R u32 Z1425 32),Z5259,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2183 u110 110),(R Z6362 u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3156,(R (R Z7213 u74 74) u82 82),Z3156,Z3156⟩⟩,⟨⟨(R Z614 u74 74),Z4418,(R (R Z7851 u55 55) u119 119),(R Z614 u74 74)⟩,⟨(R u32 Z1580 32),Z5540,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2312,Z6632,Z2312,Z2312⟩,⟨Z3436,(R (R Z7309 u82 82) u89 89),Z3436,Z3436⟩⟩,⟨⟨(R Z774 u111 111),Z4658,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1817 u67 67),Z5745,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2648,(R Z6961 u83 83),Z2648,Z2648⟩,⟨Z3665,(R Z7434 u89 89),Z3665,Z3665⟩⟩,⟨⟨(R u32 Z1203 32),Z5067,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1988,(R (R Z6086 u55 55) u119 119),Z1988,Z1988⟩,⟨Z2962,(R Z7093 u82 82),Z2962,Z2962⟩,⟨Z3873,(R Z7545 u82 82),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3879,(R (R (R Z7553 u55 55) u82 82) u119 119),(R u65 Z29 65)⟩,⟨(R u32 Z1215 32),Z5072,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2007,(R Z6104 u74 74),Z2007,Z2007⟩,⟨Z2978,(R Z7104 u83 83),Z2978,Z2978⟩⟩,⟨⟨Z356,Z4194,(R Z7711 u89 89),Z356⟩,⟨(R u96 Z1440 96),Z5264,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,(R (R (R Z6387 u55 55) u82 82) u119 119),Z2189,Z2189⟩,⟨Z3167,(R (R Z7219 u74 74) u83 83),Z3167,Z3167⟩⟩,⟨⟨Z634,Z4438,Z634,Z634⟩,⟨(R u96 Z1601 96),Z5557,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,Z6650,Z2338,Z2338⟩,⟨Z3449,(R Z7314 u82 82),Z3449,Z3449⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4678,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1843 u4 4),(R Z5750 u124 124),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2664,(R Z6986 u89 89),Z2664,Z2664⟩,⟨Z3672,(R (R (R Z7440 u55 55) u89 89) u119 119),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4010,(R (R Z7586 u83 83) u89 89),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5133,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2047 48),(R Z6205 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3037,Z7145,Z3037,Z3037⟩⟩,⟨⟨(R u65 Z443 65),Z4246,Z7733,(R u65 Z443 65)⟩,⟨(R u21 Z1483 21),Z5332,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2213,(R Z6496 u89 89),Z2213,Z2213⟩,⟨Z3224,(R (R Z7247 u74 74) u89 89),Z3224,Z3224⟩⟩,⟨⟨Z663,(R Z4502 u124 124),Z663,Z663⟩,⟨(R u96 Z1643 96),Z5601,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),(R (R Z6698 u55 55) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3505,(R Z7347 u89 89),Z3505,Z3505⟩⟩,⟨⟨Z989,Z4730,Z989,Z989⟩,⟨(R u68 Z1864 68),Z5813,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u113 Z2724 113),(R (R Z7018 u55 55) u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3756,Z7482,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z277,Z4070,(R (R (R Z7614 u55 55) u83 83) u119 119),Z277⟩,⟨(R (R Z1356 u74 74) u89 89),Z5164,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6256,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3077,(R (R Z7177 u74 74) u89 89),Z3077,Z3077⟩⟩,⟨⟨Z531,Z4310,Z7777,Z531⟩,⟨(R u32 Z1522 32),Z5417,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2241 u111 111),Z6548,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7264 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z695,Z4556,Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5692,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2468 48),(R Z6909 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3572,(R (R Z7373 u55 55) u119 119),Z3572,Z3572⟩⟩,⟨⟨(R u21 Z1096 21),Z4875,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1927,Z5864,Z1927,Z1927⟩,⟨Z2776,(R Z7047 u74 74),Z2776,Z2776⟩,⟨Z3799,(R (R Z7514 u82 82) u89 89),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4130,(R Z7690 u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5223,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2144,Z6328,Z2144,Z2144⟩,⟨Z3132,(R (R (R Z7198 u55 55) u74 74) u119 119),Z3132,Z3132⟩⟩,⟨⟨(R Z563 u67 67),Z4374,Z7817,(R Z563 u67 67)⟩,⟨(R u96 Z1560 96),Z5501,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2281 112),(R (R Z6588 u55 55) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3393,(R (R (R Z7287 u55 55) u74 74) u119 119),Z3393,Z3393⟩⟩,⟨⟨Z745,Z4618,Z745,Z745⟩,⟨(R (R Z1786 u33 33) u51 51),Z5724,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2519 113),(R (R Z6948 u82 82) u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3645,(R Z7406 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R u21 Z1149 21),(R Z5055 u124 124),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1962,Z5951,Z1962,Z1962⟩,⟨(R Z2891 u119 119),(R (R Z7078 u55 55) u119 119),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3858,(R Z7530 u82 82),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3884,(R Z7560 u82 82),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u32 Z1221 32),Z5091,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2025 u111 111),Z6152,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z2996 u114 114) u124 124),(R Z7123 u89 89),(R (R Z2996 u114 114) u124 124),(R (R Z2996 u114 114) u124 124)⟩⟩,⟨⟨(R Z378 u4 4),Z4210,(R Z7716 u89 89),(R Z378 u4 4)⟩,⟨(R u96 Z1451 96),Z5272,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2198,(R (R Z6406 u83 83) u89 89),Z2198,Z2198⟩,⟨Z3181,(R (R Z7224 u74 74) u83 83),Z3181,Z3181⟩⟩,⟨⟨Z645,Z4454,Z645,Z645⟩,⟨(R u96 Z1605 96),(R Z5563 u124 124),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6668,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3455,(R Z7319 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4694,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1847,Z5759,Z1847,Z1847⟩,⟨(R Z2677 u114 114),(R Z6991 u89 89),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3684,(R (R Z7449 u55 55) u119 119),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4026,(R Z7591 u83 83),(R u65 Z227 65)⟩,⟨Z1307,Z5141,Z1307,Z1307⟩,⟨(R u112 Z2061 112),(R (R (R Z6218 u55 55) u74 74) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3044,Z7155,Z3044,Z3044⟩⟩,⟨⟨(R u2 Z470 2),Z4262,Z7743,(R u2 Z470 2)⟩,⟨Z1489,Z5353,Z1489,Z1489⟩,⟨Z2219,(R Z6512 u89 89),Z2219,Z2219⟩,⟨(R Z3235 u55 55),(R Z7251 u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z668,Z4514,Z668,Z668⟩,⟨(R u96 Z1647 96),Z5643,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2403 48),(R Z6884 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3519,Z7353,Z3519,Z3519⟩⟩,⟨⟨Z996,Z4763,Z996,Z996⟩,⟨Z1879,Z5830,Z1879,Z1879⟩,⟨Z2749,Z7028,Z2749,Z2749⟩,⟨Z3761,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z289,Z4082,(R (R (R Z7619 u55 55) u83 83) u119 119),Z289⟩,⟨Z1360,Z5179,Z1360,Z1360⟩,⟨Z2110,(R (R Z6280 u55 55) u119 119),Z2110,Z2110⟩,⟨Z3108,(R Z7181 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z541,Z4326,(R (R Z7787 u55 55) u119 119),Z541⟩,⟨(R u32 Z1532 32),Z5453,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2248 48),(R (R Z6556 u55 55) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3322,(R (R (R Z7268 u55 55) u74 74) u119 119),Z3322,Z3322⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4570,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1712,Z5700,Z1712,Z1712⟩,⟨(R u112 Z2483 112),(R (R (R Z6913 u55 55) u74 74) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3591,Z7381,Z3591,Z3591⟩⟩,⟨⟨(R u21 Z1102 21),Z4910,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1934,Z5868,Z1934,Z1934⟩,⟨(R Z2783 u114 114),(R Z7052 u74 74),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3826,(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z335,Z4146,(R Z7695 u89 89),Z335⟩,⟨(R Z1411 u83 83),Z5230,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2156,(R (R Z6336 u55 55) u119 119),Z2156,Z2156⟩,⟨Z3141,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3141,Z3141⟩⟩,⟨⟨(R Z587 u4 4),Z4390,Z7830,(R Z587 u4 4)⟩,⟨(R u32 Z1573 32),Z5524,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2302,Z6606,Z2302,Z2302⟩,⟨Z3399,(R Z7292 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z749,Z4630,Z749,Z749⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5734,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2604 113),(R Z6952 u82 82),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3653,(R (R Z7412 u83 83) u89 89),Z3653,Z3653⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5060,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z1971 u110 110),(R Z6046 u82 82),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u113 Z2927 113),(R (R Z7084 u82 82) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3862,(R Z7536 u82 82),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3978,(R Z7565 u82 82),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u96 Z1236 96),Z5101,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2030,(R Z6172 u74 74),Z2030,Z2030⟩,⟨Z3005,Z7132,Z3005,Z3005⟩⟩,⟨⟨Z383,Z4218,(R Z7721 u89 89),Z383⟩,⟨(R u21 Z1471 21),Z5293,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2203,(R Z6428 u83 83),Z2203,Z2203⟩,⟨Z3191,(R (R Z7239 u74 74) u89 89),Z3191,Z3191⟩⟩,⟨⟨Z651,Z4470,Z651,Z651⟩,⟨Z1624,(R Z5574 u124 124),Z1624,Z1624⟩,⟨(R Z2346 u110 110),Z6680,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3463,(R Z7324 u83 83),Z3463,Z3463⟩⟩,⟨⟨(R u2 Z897 2),(R Z4710 u124 124),(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u68 Z1853 68),Z5788,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u49 Z2686 49),Z6999,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3704,Z7454,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4046,(R Z7596 u83 83),(R Z244 u85 85)⟩,⟨Z1314,(R Z5145 u124 124),Z1314,Z1314⟩,⟨(R u112 Z2070 112),(R Z6230 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3048 u124 124),Z7160,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u2 Z474 2),Z4278,(R (R Z7755 u55 55) u119 119),(R u2 Z474 2)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5368,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2229,(R Z6524 u89 89),Z2229,Z2229⟩,⟨(R Z3260 u111 111),(R Z7256 u74 74),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z676,Z4530,Z676,Z676⟩,⟨(R u96 Z1651 96),(R Z5660 u124 124),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2407 48),Z6896,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3525,Z7359,Z3525,Z3525⟩⟩,⟨⟨(R u68 Z1035 68),Z4802,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1899,Z5849,Z1899,Z1899⟩,⟨(R Z2756 u50 50),(R Z7037 u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3765,(R (R Z7494 u82 82) u83 83),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4098,(R Z7625 u83 83),(R Z296 u66 66)⟩,⟨Z1374,Z5186,Z1374,Z1374⟩,⟨Z2121,Z6288,Z2121,Z2121⟩,⟨Z3115,(R Z7186 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z548,Z4342,(R (R Z7799 u55 55) u119 119),Z548⟩,⟨(R u96 Z1546 96),Z5473,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2255 48),Z6564,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3333,(R Z7273 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z735,Z4586,Z735,Z735⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5705 u124 124),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6927,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3615,(R (R Z7392 u55 55) u119 119),Z3615,Z3615⟩⟩,⟨⟨Z1137,Z4932,Z1137,Z1137⟩,⟨Z1948,(R Z5872 u124 124),Z1948,Z1948⟩,⟨Z2853,Z7058,Z2853,Z2853⟩,⟨Z3830,(R Z7522 u82 82),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z342,Z4158,(R Z7699 u89 89),Z342⟩,⟨(R u32 Z1419 32),Z5247,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2165,(R (R Z6357 u82 82) u89 89),Z2165,Z2165⟩,⟨Z3153,(R (R Z7210 u74 74) u82 82),Z3153,Z3153⟩⟩,⟨⟨(R u68 Z599 68),Z4406,(R (R Z7838 u55 55) u119 119),(R u68 Z599 68)⟩,⟨(R u32 Z1577 32),Z5534,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2308,(R (R Z6616 u55 55) u119 119),Z2308,Z2308⟩,⟨Z3432,(R (R Z7303 u55 55) u119 119),Z3432,Z3432⟩⟩,⟨⟨Z767,Z4646,Z767,Z767⟩,⟨(R Z1813 u67 67),Z5742,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2645,(R Z6957 u82 82),Z2645,Z2645⟩,⟨Z3660,(R (R (R Z7419 u55 55) u83 83) u119 119),Z3660,Z3660⟩⟩,⟨⟨(R (R Z1199 u83 83) u119 119),Z5064,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R Z1976 u110 110),Z6064,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2946,(R Z7090 u82 82),Z2946,Z2946⟩,⟨Z3868,(R Z7541 u82 82),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3994,(R (R Z7580 u83 83) u89 89),(R u68 Z186 68)⟩,⟨(R u96 Z1244 96),Z5116,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),(R (R Z6190 u74 74) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7139,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u68 Z392 68),Z4230,(R (R (R Z7728 u55 55) u89 89) u119 119),(R u68 Z392 68)⟩,⟨(R u21 Z1477 21),Z5306,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2208,(R Z6440 u83 83),Z2208,Z2208⟩,⟨(R Z3208 u110 110),(R (R Z7243 u74 74) u89 89),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z657,Z4486,Z657,Z657⟩,⟨(R u32 Z1633 32),(R Z5585 u124 124),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2352 48),Z6688,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3488,(R Z7343 u89 89),Z3488,Z3488⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4720,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1858,Z5807,Z1858,Z1858⟩,⟨(R u49 (R u21 Z2699 21) 49),Z7011,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3716,(R (R Z7464 u55 55) u119 119),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z262,Z4062,(R Z7605 u83 83),Z262⟩,⟨Z1327,Z5158,Z1327,Z1327⟩,⟨(R u112 Z2076 112),(R Z6243 u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3054,(R (R Z7168 u55 55) u119 119),Z3054,Z3054⟩⟩,⟨⟨Z512,Z4294,Z7768,Z512⟩,⟨(R (R Z1518 u85 85) u89 89),Z5389,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R Z2236 u111 111),(R Z6532 u89 89),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7260 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z680,(R Z4542 u124 124),Z680,Z680⟩,⟨(R u96 Z1655 96),(R Z5669 u124 124),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2411 48),(R (R Z6903 u74 74) u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3559,(R (R Z7366 u55 55) u119 119),Z3559,Z3559⟩⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4820,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1920,Z5856,Z1920,Z1920⟩,⟨Z2764,(R Z7043 u74 74),Z2764,Z2764⟩,⟨Z3773,(R (R Z7499 u82 82) u83 83),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z308,Z4118,(R Z7630 u83 83),Z308⟩,⟨Z1380,Z5203,Z1380,Z1380⟩,⟨Z2133,(R Z6308 u89 89),Z2133,Z2133⟩,⟨Z3125,(R Z7193 u74 74),Z3125,Z3125⟩⟩,⟨⟨Z557,(R Z4358 u124 124),Z7811,Z557⟩,⟨(R u96 Z1556 96),Z5479,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),Z6580,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3341,(R (R (R Z7279 u55 55) u74 74) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z739,Z4602,Z739,Z739⟩,⟨(R (R Z1762 u66 66) u114 114),Z5720,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u113 Z2514 113),Z6941,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3619,Z7397,Z3619,Z3619⟩⟩,⟨⟨(R Z1145 u85 85),Z5001,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1954,Z5930,Z1954,Z1954⟩,⟨Z2878,Z7066,Z2878,Z2878⟩,⟨Z3847,(R Z7526 u82 82),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z4178 u124 124),(R Z7704 u89 89),(R Z349 u67 67)⟩,⟨(R u32 Z1426 32),Z5260,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6380 u82 82),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3157,(R (R Z7214 u74 74) u82 82),Z3157,Z3157⟩⟩,⟨⟨Z618,Z4422,Z7852,Z618⟩,⟨(R u32 Z1581 32),Z5541,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2313,Z6636,Z2313,Z2313⟩,⟨Z3437,(R Z7310 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R Z775 u111 111),(R Z4662 u124 124),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1818,Z5746,Z1818,Z1818⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6966 u83 83),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3666,(R Z7435 u89 89),Z3666,Z3666⟩⟩,⟨⟨(R u32 Z1206 32),Z5068,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1990,(R (R Z6088 u55 55) u119 119),Z1990,Z1990⟩,⟨Z2965,(R Z7094 u82 82),Z2965,Z2965⟩,⟨Z3874,(R Z7547 u82 82),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R Z7555 u82 82),(R u65 Z31 65)⟩,⟨(R u32 Z1216 32),Z5077,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,Z6112,Z2010,Z2010⟩,⟨Z2991,(R Z7105 u83 83),Z2991,Z2991⟩⟩,⟨⟨Z357,Z4198,(R Z7713 u89 89),Z357⟩,⟨(R u96 Z1444 96),(R Z5265 u124 124),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2191,(R (R (R Z6388 u55 55) u82 82) u119 119),Z2191,Z2191⟩,⟨Z3175,(R (R Z7220 u74 74) u83 83),Z3175,Z3175⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4442,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),Z5558,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2339,Z6656,Z2339,Z2339⟩,⟨Z3451,(R (R (R Z7316 u55 55) u82 82) u119 119),Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4682 u124 124),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1844 u4 4),(R Z5751 u124 124),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2673,(R Z6987 u89 89),Z2673,Z2673⟩,⟨Z3675,(R Z7441 u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4014,(R (R Z7587 u83 83) u89 89),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5137,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),(R Z6208 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3041,Z7147,Z3041,Z3041⟩⟩,⟨⟨(R u65 Z447 65),Z4250,Z7734,(R u65 Z447 65)⟩,⟨(R u21 Z1484 21),Z5334,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2214,(R Z6498 u89 89),Z2214,Z2214⟩,⟨(R Z3232 u55 55),(R Z7248 u74 74),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z665,Z4506,Z665,Z665⟩,⟨(R u96 Z1644 96),Z5603,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),(R (R Z6700 u55 55) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3506,(R (R (R Z7349 u55 55) u89 89) u119 119),Z3506,Z3506⟩⟩,⟨⟨Z990,Z4732,Z990,Z990⟩,⟨Z1865,(R Z5814 u124 124),Z1865,Z1865⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R Z7023 u55 55) u119 119),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3758,(R (R Z7483 u55 55) u119 119),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z282,Z4074,(R Z7615 u83 83),Z282⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5173,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6268,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3078,(R Z7178 u74 74),Z3078,Z3078⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4314,Z7780,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5422,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2242,Z6552,Z2242,Z2242⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7265 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z697,Z4558,Z697,Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5697,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2471 48),(R Z6910 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3575,Z7375,Z3575,Z3575⟩⟩,⟨⟨(R u21 Z1099 21),Z4900,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1929,Z5865,Z1929,Z1929⟩,⟨Z2780,(R Z7048 u74 74),Z2780,Z2780⟩,⟨Z3810,(R (R Z7515 u82 82) u89 89),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4134,(R Z7691 u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5224,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2145,Z6332,Z2145,Z2145⟩,⟨Z3133,(R Z7199 u74 74),Z3133,Z3133⟩⟩,⟨⟨(R Z564 u67 67),Z4378,(R (R Z7819 u55 55) u119 119),(R Z564 u67 67)⟩,⟨(R u96 Z1561 96),Z5505,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),Z6598,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3394,(R (R (R Z7288 u55 55) u74 74) u119 119),Z3394,Z3394⟩⟩,⟨⟨Z746,Z4620,Z746,Z746⟩,⟨(R (R Z1787 u3 3) u33 33),Z5727,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2520 113),(R Z6949 u82 82),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3649,(R (R (R Z7407 u55 55) u82 82) u119 119),Z3649,Z3649⟩⟩,⟨⟨(R u21 Z1151 21),Z5056,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1963,(R Z6036 u74 74),Z1963,Z1963⟩,⟨Z2892,Z7080,Z2892,Z2892⟩,⟨Z3859,(R Z7532 u82 82),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3885,(R (R (R Z7561 u55 55) u82 82) u119 119),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u96 Z1229 96),Z5093,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2027 u111 111) u119 119),(R (R Z6154 u55 55) u119 119),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R Z2997 u114 114),(R (R (R Z7124 u55 55) u89 89) u119 119),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z379 u4 4),Z4212,(R Z7717 u89 89),(R Z379 u4 4)⟩,⟨(R u96 Z1456 96),Z5280,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2199,(R (R Z6408 u83 83) u89 89),Z2199,Z2199⟩,⟨Z3182,(R (R Z7225 u74 74) u83 83),Z3182,Z3182⟩⟩,⟨⟨Z647,(R Z4458 u124 124),Z647,Z647⟩,⟨(R u96 Z1606 96),Z5564,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2343 u110 110) u111 111),Z6670,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3456,(R (R Z7321 u83 83) u89 89),Z3456,Z3456⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4698 u124 124),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u68 Z1848 68),Z5760,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2678 u114 114) u124 124),Z6993,(R (R Z2678 u114 114) u124 124),(R (R Z2678 u114 114) u124 124)⟩,⟨Z3699,Z7451,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4030,(R (R (R Z7593 u55 55) u83 83) u119 119),(R u65 Z231 65)⟩,⟨Z1309,Z5142,Z1309,Z1309⟩,⟨(R u112 Z2064 112),(R (R (R Z6220 u55 55) u74 74) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3045,Z7157,Z3045,Z3045⟩⟩,⟨⟨Z471,Z4266,(R (R Z7750 u55 55) u119 119),Z471⟩,⟨Z1502,Z5359,Z1502,Z1502⟩,⟨Z2223,(R Z6516 u89 89),Z2223,Z2223⟩,⟨(R Z3236 u55 55),(R (R (R Z7253 u55 55) u74 74) u119 119),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z669,Z4518,Z669,Z669⟩,⟨(R u96 Z1648 96),Z5649,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2404 48),(R Z6887 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3521,Z7355,Z3521,Z3521⟩⟩,⟨⟨(R Z1014 u4 4),Z4767,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5831,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2750,Z7029,Z2750,Z2750⟩,⟨Z3762,(R (R Z7491 u82 82) u83 83),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z293,Z4086,(R Z7621 u83 83),Z293⟩,⟨Z1362,Z5183,Z1362,Z1362⟩,⟨Z2113,Z6284,Z2113,Z2113⟩,⟨Z3109,(R Z7182 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z542,Z4330,(R (R Z7792 u55 55) u119 119),Z542⟩,⟨(R u32 Z1533 32),Z5455,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2249 48),Z6557,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3324,(R Z7269 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R Z721 u110 110),Z4574,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1723,Z5701,Z1723,Z1723⟩,⟨(R u112 Z2484 112),(R Z6914 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3596,(R (R Z7384 u55 55) u119 119),Z3596,Z3596⟩⟩,⟨⟨(R u21 Z1104 21),Z4916,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1937,(R Z5869 u124 124),Z1937,Z1937⟩,⟨(R Z2785 u114 114),Z7053,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3827,(R (R Z7519 u82 82) u89 89),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z336,Z4148,(R Z7696 u89 89),Z336⟩,⟨(R (R Z1412 u83 83) u89 89),Z5235,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2159,Z6344,Z2159,Z2159⟩,⟨Z3147,(R (R Z7205 u74 74) u82 82),Z3147,Z3147⟩⟩,⟨⟨Z588,Z4394,Z7832,Z588⟩,⟨(R u32 Z1574 32),Z5526,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2304,Z6608,Z2304,Z2304⟩,⟨Z3424,(R Z7294 u83 83),Z3424,Z3424⟩⟩,⟨⟨Z761,Z4634,Z761,Z761⟩,⟨Z1796,Z5738,Z1796,Z1796⟩,⟨(R u113 Z2615 113),(R Z6954 u82 82),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3654,(R Z7415 u83 83),Z3654,Z3654⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5061,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R Z1972 u110 110),(R Z6048 u82 82),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u113 Z2930 113),(R Z7085 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3863,(R Z7537 u82 82),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3982,(R Z7566 u82 82),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u96 Z1238 96),Z5104,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),(R Z6174 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3006,(R (R Z7133 u55 55) u119 119),Z3006,Z3006⟩⟩,⟨⟨(R u68 Z385 68),Z4222,(R Z7724 u89 89),(R u68 Z385 68)⟩,⟨(R u21 Z1474 21),Z5303,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2204,(R Z6432 u83 83),Z2204,Z2204⟩,⟨Z3193,(R (R Z7240 u74 74) u89 89),Z3193,Z3193⟩⟩,⟨⟨Z652,Z4474,Z652,Z652⟩,⟨(R u32 Z1627 32),Z5576,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2349 48),Z6682,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3464,(R Z7325 u83 83),Z3464,Z3464⟩⟩,⟨⟨(R u2 Z900 2),Z4714,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R u68 Z1854 68),Z5795,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u49 Z2687 49),Z7000,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3706,(R (R Z7457 u55 55) u119 119),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z247,Z4050,(R Z7598 u83 83),Z247⟩,⟨Z1315,Z5146,Z1315,Z1315⟩,⟨(R u112 Z2071 112),(R Z6232 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3049 u124 124),Z7161,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z475,Z4282,Z7757,Z475⟩,⟨(R Z1515 u89 89),Z5371,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2230,(R Z6525 u89 89),Z2230,Z2230⟩,⟨(R (R Z3261 u111 111) u119 119),(R Z7257 u74 74),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z677,Z4534,Z677,Z677⟩,⟨(R u96 Z1652 96),Z5661,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2408 48),(R (R Z6897 u55 55) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3553,Z7360,Z3553,Z3553⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4804,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1901,Z5852,Z1901,Z1901⟩,⟨(R Z2757 u50 50),(R (R Z7039 u74 74) u82 82),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3767,(R (R Z7495 u82 82) u83 83),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4106,(R (R (R Z7627 u55 55) u83 83) u119 119),(R Z298 u66 66)⟩,⟨Z1375,Z5189,Z1375,Z1375⟩,⟨Z2122,Z6292,Z2122,Z2122⟩,⟨Z3119,(R (R Z7188 u74 74) u82 82),Z3119,Z3119⟩⟩,⟨⟨Z550,Z4346,Z7801,Z550⟩,⟨(R u96 Z1547 96),Z5476,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2259 48),Z6572,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3335,(R (R (R Z7274 u55 55) u74 74) u119 119),Z3335,Z3335⟩⟩,⟨⟨Z736,Z4590,Z736,Z736⟩,⟨Z1749,(R Z5706 u124 124),Z1749,Z1749⟩,⟨(R u113 Z2511 113),Z6930,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3616,(R (R Z7393 u55 55) u119 119),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4971,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1950,Z5879,Z1950,Z1950⟩,⟨(R Z2864 u55 55),Z7059,(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3831,(R Z7523 u82 82),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z346,Z4162,(R (R (R Z7701 u55 55) u89 89) u119 119),Z346⟩,⟨(R u32 Z1420 32),Z5257,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2170,(R (R Z6358 u82 82) u89 89),Z2170,Z2170⟩,⟨Z3154,(R (R (R (R Z7211 u55 55) u74 74) u82 82) u119 119),Z3154,Z3154⟩⟩,⟨⟨(R u68 Z600 68),(R Z4410 u124 124),(R (R Z7845 u55 55) u119 119),(R u68 Z600 68)⟩,⟨(R u32 Z1578 32),Z5537,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2310,Z6620,Z2310,Z2310⟩,⟨Z3433,Z7305,Z3433,Z3433⟩⟩,⟨⟨(R Z772 u111 111),Z4650,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1814 u67 67),Z5743,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2646,(R Z6958 u82 82),Z2646,Z2646⟩,⟨Z3661,(R Z7421 u83 83),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5065,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z1977,Z6080,Z1977,Z1977⟩,⟨Z2958,(R (R (R Z7091 u55 55) u82 82) u119 119),Z2958,Z2958⟩,⟨Z3869,(R (R (R Z7542 u55 55) u82 82) u119 119),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3998,(R (R Z7583 u83 83) u89 89),(R u68 Z187 68)⟩,⟨(R u96 Z1245 96),Z5122,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),(R (R Z6192 u74 74) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7140,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z395,Z4234,(R (R (R Z7729 u55 55) u89 89) u119 119),Z395⟩,⟨Z1478,Z5309,Z1478,Z1478⟩,⟨Z2209,(R Z6444 u83 83),Z2209,Z2209⟩,⟨(R Z3210 u110 110),(R (R (R (R Z7244 u55 55) u74 74) u89 89) u119 119),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z658,Z4490,Z658,Z658⟩,⟨(R u32 Z1634 32),Z5586,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2359 48),(R (R Z6692 u55 55) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3500,(R Z7344 u89 89),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z4722 u124 124),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u68 Z1859 68),Z5809,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u49 (R u21 Z2700 21) 49),(R (R Z7012 u55 55) u119 119),(R u49 (R u21 Z2700 21) 49),(R u49 (R u21 Z2700 21) 49)⟩,⟨Z3719,Z7466,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z263,Z4064,(R (R (R Z7608 u55 55) u83 83) u119 119),Z263⟩,⟨Z1330,Z5160,Z1330,Z1330⟩,⟨Z2079,(R Z6244 u83 83),Z2079,Z2079⟩,⟨Z3066,(R (R Z7169 u55 55) u119 119),Z3066,Z3066⟩⟩,⟨⟨Z518,Z4298,Z7769,Z518⟩,⟨Z1519,Z5410,Z1519,Z1519⟩,⟨(R Z2237 u111 111),Z6540,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7261 u55 55) u74 74) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z692,Z4546,Z692,Z692⟩,⟨(R u96 Z1656 96),Z5671,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),(R (R Z6904 u74 74) u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3560,Z7367,Z3560,Z3560⟩⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4848,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z1922,Z5859,Z1922,Z1922⟩,⟨Z2769,(R Z7044 u74 74),Z2769,Z2769⟩,⟨Z3774,(R (R Z7500 u82 82) u83 83),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z309,Z4122,(R Z7632 u83 83),Z309⟩,⟨Z1383,Z5211,Z1383,Z1383⟩,⟨Z2134,Z6312,Z2134,Z2134⟩,⟨(R Z3127 u57 57),(R Z7194 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z559 u67 67),Z4362,(R (R Z7812 u55 55) u119 119),(R Z559 u67 67)⟩,⟨(R u96 Z1557 96),Z5480,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),Z6582,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3385,(R Z7280 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z740,Z4606,Z740,Z740⟩,⟨(R (R Z1763 u66 66) u114 114),Z5721,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u113 Z2515 113),(R (R Z6942 u55 55) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3620,(R (R Z7400 u82 82) u89 89),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5007,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1956,Z5934,Z1956,Z1956⟩,⟨Z2882,Z7067,Z2882,Z2882⟩,⟨Z3852,(R (R (R Z7527 u55 55) u82 82) u119 119),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4182,(R Z7705 u89 89),(R Z351 u67 67)⟩,⟨(R u32 Z1430 32),Z5261,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6384 u82 82),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3158,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3158,Z3158⟩⟩,⟨⟨Z621,Z4426,Z621,Z621⟩,⟨(R u32 Z1582 32),Z5545,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2314,(R (R Z6640 u55 55) u119 119),Z2314,Z2314⟩,⟨Z3439,(R Z7311 u82 82),Z3439,Z3439⟩⟩,⟨⟨Z777,Z4666,Z777,Z777⟩,⟨Z1821,(R Z5747 u124 124),Z1821,Z1821⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z6967 u55 55) u83 83) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3668,(R Z7436 u89 89),Z3668,Z3668⟩⟩,⟨⟨(R u32 Z1209 32),Z5069,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2001 u55 55),Z6096,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7096 u83 83) u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3875,(R (R (R Z7548 u55 55) u82 82) u119 119),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R (R (R Z7557 u55 55) u82 82) u119 119),(R u65 Z32 65)⟩,⟨(R u32 Z1218 32),Z5083,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,(R Z6116 u82 82),Z2016,Z2016⟩,⟨(R (R Z2993 u114 114) u124 124),(R Z7106 u83 83),(R (R Z2993 u114 114) u124 124),(R (R Z2993 u114 114) u124 124)⟩⟩,⟨⟨(R Z375 u4 4),Z4202,(R (R (R Z7714 u55 55) u89 89) u119 119),(R Z375 u4 4)⟩,⟨(R u96 Z1445 96),Z5266,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2192,(R Z6392 u82 82),Z2192,Z2192⟩,⟨Z3179,(R (R Z7222 u74 74) u83 83),Z3179,Z3179⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4446,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),Z5560,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2340,(R (R Z6660 u55 55) u119 119),Z2340,Z2340⟩,⟨Z3452,(R Z7317 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4686,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1845,Z5752,Z1845,Z1845⟩,⟨(R (R Z2675 u114 114) u124 124),(R Z6989 u89 89),(R (R Z2675 u114 114) u124 124),(R (R Z2675 u114 114) u124 124)⟩,⟨Z3677,(R Z7442 u89 89),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4018,(R Z7589 u83 83),(R u65 Z221 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5138,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),(R Z6212 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3042,(R (R Z7148 u55 55) u119 119),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z450 65),Z4254,(R (R Z7737 u55 55) u119 119),(R u65 Z450 65)⟩,⟨Z1485,Z5336,Z1485,Z1485⟩,⟨Z2217,(R Z6500 u89 89),Z2217,Z2217⟩,⟨(R Z3233 u55 55),(R Z7249 u74 74),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z666,Z4510,Z666,Z666⟩,⟨(R u96 Z1645 96),Z5624,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),Z6704,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3510,(R Z7350 u89 89),Z3510,Z3510⟩⟩,⟨⟨Z991,Z4751,Z991,Z991⟩,⟨Z1871,(R Z5815 u124 124),Z1871,Z1871⟩,⟨Z2734,Z7025,Z2734,Z2734⟩,⟨Z3759,(R (R Z7484 u55 55) u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z287,Z4078,(R Z7616 u83 83),Z287⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5176,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6276,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3105,(R Z7179 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4318,Z7781,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z5432,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2243 48),(R (R Z6553 u55 55) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7266 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z705,Z4562,Z705,Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5698,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2481 112),(R Z6911 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3579,Z7377,Z3579,Z3579⟩⟩,⟨⟨(R u21 Z1100 21),Z4903,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1930,(R Z5866 u124 124),Z1930,Z1930⟩,⟨(R Z2781 u114 114),(R (R (R Z7049 u55 55) u74 74) u119 119),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3813,(R (R Z7516 u82 82) u89 89),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z330,Z4138,(R (R (R Z7693 u55 55) u89 89) u119 119),Z330⟩,⟨(R Z1409 u89 89),Z5227,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2146,(R (R Z6333 u55 55) u119 119),Z2146,Z2146⟩,⟨Z3134,(R Z7201 u74 74),Z3134,Z3134⟩⟩,⟨⟨Z565,Z4382,(R (R Z7828 u55 55) u119 119),Z565⟩,⟨Z1570,Z5508,Z1570,Z1570⟩,⟨(R Z2292 u124 124),Z6602,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3395,(R Z7290 u74 74),Z3395,Z3395⟩⟩,⟨⟨Z747,Z4622,Z747,Z747⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5730,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R u113 Z2521 113) u114 114),(R Z6950 u82 82),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,⟨Z3651,(R Z7408 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R u21 Z1159 21),Z5057,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1966,Z6039,Z1966,Z1966⟩,⟨(R u113 Z2921 113),Z7081,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3860,(R Z7534 u82 82),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3886,(R (R (R Z7562 u55 55) u82 82) u119 119),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u96 Z1232 96),Z5097,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2028 u111 111) u119 119),(R (R Z6156 u55 55) u119 119),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R (R Z2998 u114 114) u124 124),(R Z7125 u89 89),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z380 68),Z4214,(R (R (R Z7719 u55 55) u89 89) u119 119),(R u68 Z380 68)⟩,⟨(R Z1463 u124 124),Z5281,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2200,(R Z6412 u83 83),Z2200,Z2200⟩,⟨Z3184,(R (R Z7226 u74 74) u83 83),Z3184,Z3184⟩⟩,⟨⟨Z648,Z4462,Z648,Z648⟩,⟨(R u96 Z1607 96),Z5565,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6672,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3460,(R Z7322 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z894,Z4702,Z894,Z894⟩,⟨(R u68 Z1851 68),Z5784,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2680 u114 114) u124 124),Z6996,(R (R Z2680 u114 114) u124 124),(R (R Z2680 u114 114) u124 124)⟩,⟨Z3701,Z7452,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4034,(R Z7594 u83 83),(R u65 Z233 65)⟩,⟨Z1311,Z5143,Z1311,Z1311⟩,⟨(R u112 Z2065 112),(R Z6221 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3046 u124 124),Z7158,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z472,Z4270,Z7752,Z472⟩,⟨Z1508,(R Z5360 u124 124),Z1508,Z1508⟩,⟨Z2224,(R (R (R Z6520 u55 55) u89 89) u119 119),Z2224,Z2224⟩,⟨Z3250,(R Z7254 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z670,Z4522,Z670,Z670⟩,⟨(R u96 Z1649 96),Z5652,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),(R Z6890 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3522,Z7356,Z3522,Z3522⟩⟩,⟨⟨(R Z1015 u4 4),Z4773,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5834,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2754,Z7030,Z2754,Z2754⟩,⟨Z3763,(R (R Z7492 u82 82) u83 83),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4090,(R Z7622 u83 83),(R Z294 u66 66)⟩,⟨Z1369,(R Z5184 u124 124),Z1369,Z1369⟩,⟨Z2115,Z6285,Z2115,Z2115⟩,⟨Z3113,(R (R (R Z7184 u55 55) u74 74) u119 119),Z3113,Z3113⟩⟩,⟨⟨Z544,Z4334,Z7794,Z544⟩,⟨(R u32 Z1534 32),Z5459,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2253 48),Z6560,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3328,(R Z7271 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z4578 u124 124),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u2 Z1725 2),(R Z5702 u124 124),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2485 112),(R Z6915 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3613,Z7386,Z3613,Z3613⟩⟩,⟨⟨(R u21 Z1105 21),Z4924,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1943,(R Z5870 u124 124),Z1943,Z1943⟩,⟨(R Z2786 u114 114),(R Z7055 u83 83),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3828,(R (R Z7520 u82 82) u89 89),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z340,Z4150,(R Z7697 u89 89),Z340⟩,⟨Z1413,Z5241,Z1413,Z1413⟩,⟨Z2162,Z6348,Z2162,Z2162⟩,⟨Z3151,(R (R Z7206 u74 74) u82 82),Z3151,Z3151⟩⟩,⟨⟨(R Z590 u4 4),Z4398,(R (R Z7833 u55 55) u119 119),(R Z590 u4 4)⟩,⟨(R u32 Z1575 32),(R Z5529 u124 124),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2305,(R (R Z6613 u55 55) u119 119),Z2305,Z2305⟩,⟨Z3427,(R Z7296 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z762,(R Z4638 u124 124),Z762,Z762⟩,⟨Z1797,Z5739,Z1797,Z1797⟩,⟨(R (R Z2626 u83 83) u119 119),(R (R (R Z6955 u55 55) u82 82) u119 119),(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩,⟨Z3656,(R Z7416 u83 83),Z3656,Z3656⟩⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5062,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R Z1974 u110 110),(R Z6058 u89 89),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u113 Z2933 113),(R Z7087 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3864,(R Z7539 u82 82),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3986,(R (R Z7578 u83 83) u89 89),(R u68 Z184 68)⟩,⟨(R u96 Z1241 96),Z5107,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),(R Z6176 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3009,Z7137,Z3009,Z3009⟩⟩,⟨⟨(R u68 Z386 68),Z4226,(R Z7726 u89 89),(R u68 Z386 68)⟩,⟨(R u21 Z1475 21),(R Z5304 u124 124),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2205,(R (R (R Z6434 u55 55) u83 83) u119 119),Z2205,Z2205⟩,⟨Z3202,(R (R Z7241 u74 74) u89 89),Z3202,Z3202⟩⟩,⟨⟨Z653,Z4478,Z653,Z653⟩,⟨(R u32 Z1629 32),(R Z5581 u124 124),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2350 48),Z6684,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3465,(R (R (R Z7328 u55 55) u83 83) u119 119),Z3465,Z3465⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4716,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1856,Z5800,Z1856,Z1856⟩,⟨(R u49 (R u21 Z2688 21) 49),Z7001,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3708,Z7459,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4054,(R (R (R Z7601 u55 55) u83 83) u119 119),(R u2 Z259 2)⟩,⟨Z1316,Z5147,Z1316,Z1316⟩,⟨(R u112 Z2073 112),(R Z6240 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3050 u124 124),(R (R Z7163 u55 55) u119 119),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z478,Z4286,(R (R Z7763 u55 55) u119 119),Z478⟩,⟨(R Z1516 u85 85),Z5372,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2231,(R Z6528 u89 89),Z2231,Z2231⟩,⟨(R (R Z3262 u111 111) u119 119),(R Z7258 u74 74),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z678,Z4536,Z678,Z678⟩,⟨(R u96 Z1653 96),Z5662,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2409 48),(R Z6901 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3555,Z7361,Z3555,Z3555⟩⟩,⟨⟨(R u21 Z1044 21),Z4812,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1906,Z5853,Z1906,Z1906⟩,⟨(R Z2759 u50 50),(R (R Z7040 u74 74) u83 83),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3769,(R (R (R (R Z7497 u55 55) u82 82) u83 83) u119 119),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4110 u124 124),(R (R (R Z7628 u55 55) u83 83) u119 119),(R Z299 u66 66)⟩,⟨Z1376,Z5192,Z1376,Z1376⟩,⟨Z2130,(R Z6298 u83 83),Z2130,Z2130⟩,⟨Z3120,(R (R Z7189 u74 74) u83 83),Z3120,Z3120⟩⟩,⟨⟨Z551,Z4350,(R (R Z7804 u55 55) u119 119),Z551⟩,⟨(R u96 Z1548 96),Z5477,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2260 48),Z6574,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3337,(R Z7275 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z737,Z4594,Z737,Z737⟩,⟨(R Z1759 u114 114),Z5707,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u113 Z2512 113),(R Z6932 u82 82),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3617,(R (R Z7394 u55 55) u119 119),Z3617,Z3617⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4979,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1951,Z5914,Z1951,Z1951⟩,⟨(R Z2865 u55 55),Z7061,(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3832,(R Z7524 u82 82),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4166,(R Z7702 u89 89),(R Z347 u67 67)⟩,⟨(R u32 Z1424 32),Z5258,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2176,(R (R Z6359 u82 82) u89 89),Z2176,Z2176⟩,⟨Z3155,(R (R Z7212 u74 74) u82 82),Z3155,Z3155⟩⟩,⟨⟨(R u68 Z611 68),Z4414,(R (R Z7849 u55 55) u119 119),(R u68 Z611 68)⟩,⟨(R u32 Z1579 32),(R Z5539 u124 124),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2311,Z6624,Z2311,Z2311⟩,⟨Z3434,(R (R Z7307 u82 82) u83 83),Z3434,Z3434⟩⟩,⟨⟨(R Z773 u111 111),Z4654,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z1815 u67 67),(R Z5744 u124 124),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2647,(R (R Z6960 u83 83) u89 89),Z2647,Z2647⟩,⟨Z3663,(R Z7422 u83 83),Z3663,Z3663⟩⟩,⟨⟨Z1201,Z5066,Z1201,Z1201⟩,⟨Z1978,Z6084,Z1978,Z1978⟩,⟨Z2959,(R Z7092 u82 82),Z2959,Z2959⟩,⟨Z3870,(R Z7544 u82 82),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4002,(R (R (R (R Z7584 u55 55) u83 83) u89 89) u119 119),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u96 Z1247 96),Z5126,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),(R Z6193 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7141 u55 55) u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u68 Z398 68),Z4238,(R Z7730 u89 89),(R u68 Z398 68)⟩,⟨(R u21 Z1480 21),Z5312,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2211,(R Z6448 u83 83),Z2211,Z2211⟩,⟨Z3211,(R (R Z7245 u74 74) u89 89),Z3211,Z3211⟩⟩,⟨⟨Z659,Z4494,Z659,Z659⟩,⟨(R u32 Z1636 32),Z5592,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),(R (R Z6694 u55 55) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3501,(R Z7345 u89 89),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z4724 u124 124),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u68 Z1860 68),Z5810,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2712 113),Z7015,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3733,(R (R Z7470 u55 55) u119 119),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z267,Z4066,(R Z7610 u83 83),Z267⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5161,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2083,(R Z6252 u89 89),Z2083,Z2083⟩,⟨Z3073,(R (R Z7174 u74 74) u82 82),Z3073,Z3073⟩⟩,⟨⟨Z519,(R Z4302 u124 124),Z7771,Z519⟩,⟨(R u32 Z1520 32),Z5411,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2238 u111 111),Z6541,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7262 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z693,Z4550,Z693,Z693⟩,⟨(R u96 Z1657 96),Z5679,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),(R (R Z6906 u74 74) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3561,Z7368,Z3561,Z3561⟩⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z4850,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1923,Z5862,Z1923,Z1923⟩,⟨Z2774,(R Z7045 u74 74),Z2774,Z2774⟩,⟨Z3793,(R (R Z7512 u82 82) u89 89),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z310,Z4124,(R Z7688 u89 89),Z310⟩,⟨Z1385,Z5213,Z1385,Z1385⟩,⟨Z2135,Z6315,Z2135,Z2135⟩,⟨(R Z3130 u57 57),(R Z7195 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z560 u67 67),Z4366,(R (R Z7813 u55 55) u119 119),(R Z560 u67 67)⟩,⟨(R u96 Z1558 96),Z5492,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),Z6584,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3388,(R Z7281 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z742,(R Z4610 u124 124),Z742,Z742⟩,⟨Z1765,(R Z5722 u124 124),Z1765,Z1765⟩,⟨(R u113 Z2516 113),Z6945,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3639,(R Z7402 u82 82),Z3639,Z3639⟩⟩,⟨⟨(R Z1147 u82 82),Z5045,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1957,(R (R Z5938 u55 55) u119 119),Z1957,Z1957⟩,⟨(R Z2887 u119 119),(R Z7071 u89 89),(R Z2887 u119 119),(R Z2887 u119 119)⟩,⟨Z3854,(R Z7528 u82 82),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4186,(R (R (R Z7708 u55 55) u89 89) u119 119),(R Z352 u67 67)⟩,⟨(R u32 Z1431 32),Z5262,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R (R Z6385 u55 55) u82 82) u119 119),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3163,(R (R Z7217 u74 74) u83 83),Z3163,Z3163⟩⟩,⟨⟨Z622,Z4430,Z622,Z622⟩,⟨(R u96 Z1599 96),Z5547,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2315,Z6641,Z2315,Z2315⟩,⟨Z3445,(R Z7312 u82 82),Z3445,Z3445⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4670,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1832,Z5748,Z1832,Z1832⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6969 u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3670,(R Z7438 u89 89),Z3670,Z3670⟩⟩,⟨⟨(R u32 Z1210 32),(R Z5070 u124 124),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2002 u55 55),Z6098,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7101 u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3876,(R Z7549 u82 82),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35552 ok35552)
